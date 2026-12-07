-- Prototype: compiles the models of a `.dppl` file to compute graphs
-- (see `mexpr/compute-graph/{peval,compile}.mc`), then the whole
-- program to an executable.
--
--   main <input.dppl> <output> [--inline none|all] [--dump-peval] [--dump-program] [--observe-as-weight]
--
-- `modelGraph : all x. (() -> x) -> () -> GraphStep x` turns a model
-- into a graph, where running the graph runs the model, emitting a
-- `GraphStep` per event (see `./distributions.mc` for the events). An
-- event is answered by calling its continuation, and the graph is
-- updated by `startUpdate` in the final `GraphDone`. Drivers that
-- answer events are ordinary code in the program (see
-- `./example.dppl`).
--
-- Each `modelGraph m` is compiled separately:
-- * `m` may only refer to top-level definitions after lambda lifting
--   (i.e., it may be defined locally, but not capture local
--   variables), and `infer` is not supported anywhere in the
--   program.
-- * `assume`, `observe`, and `weight` become events (`Assume`,
--   `LogObserve`, and `LogWeight`, without delete), and distributions
--   become values of the `GraphDist` type in `./distributions.mc`.
-- * The result is partially evaluated (`--inline` decides whether
--   function calls are inlined or become blocks), compiled, and put in
--   place of `modelGraph m`.
-- The resulting program is then type-checked again (after printing a
-- marker, so it's clear which phase an error comes from), since the
-- generated code is untyped.
--
-- Requires `MCORE_LIBS` to contain `coreppl=<path to coreppl/src>`.
--
-- Findings and workarounds, to address when moving beyond the
-- prototype:
-- * miking-dppl had to be ported to the bidirectional type checker
--   (`typeCheckExpr env ty tm`, `typeInferExpr`, `_checkInferred`),
--   since it didn't build against the current stdlib at all.
-- * The old `mi compile` pipeline runs `typeAnnot` before
--   `compileMCore`, which re-types constants from `tyConst` without
--   instantiating them. A record update whose target is an application
--   of a polymorphic constant (e.g., `{foldl f x xs with ...}`) then
--   fails in OCaml generation ("Expected type to be a TyCon"). Worked
--   around at the single occurrence in `compute-graph/compile.mc`, the
--   real fix is in `typeAnnot` (or dropping it from the pipeline).
-- * `MExprResymbolize` (used by `PEvalGraphOpaque`) and cppl's
--   `DPPLResymbolizeModel` can't be composed (both add a catch-all
--   case to the same sems), so `TmOpaque` isn't supported here.
-- * Includes aren't transitive in the loader, every file must include
--   what it uses directly (e.g., `./distributions.mc` needed
--   `seq.mc` and `float.mc`).
-- * In `.dppl` files, cppl's builtin constants (e.g., `sample`,
--   `logObserve`) shadow names brought in by `use`, hence the
--   `graph` prefixes in `./distributions.mc`.
-- * `prepareCPPLBuiltinEnv` defines `type Dist ty = TyDist ty`; since
--   it's rewritten to refer to `./distributions.mc`, that file must be
--   loaded first.
-- * `./peval.mc` translates everything it's given up front, so all of
--   it must be supported, even code that's never evaluated. Deadcode
--   elimination keeps too much for this (e.g., all of
--   `runtime-dists.mc`, and side-effecting top-level code that isn't
--   part of the model), so models are extracted with `extractAst`
--   instead.
-- * `./peval.mc` requires match targets to be variables. `lowerAll`
--   binds the targets of the matches it lowers, but introduces new
--   ones through `tupleproj_` (a match) on `splitAt` when lowering
--   sequence patterns (`shallow-patterns.mc`, `SPatSeqTot` and
--   `SPatSeqGE`). Worked around by `mgNameMatchTargets`.
-- * `./peval.mc` rejects unsymbolized binders, which appear, e.g., in
--   thunks created by `lowerAll` (`nameNoSym ""`,
--   `shallow-patterns.mc`) and in `let _ = ...`. Worked around by
--   `mgSymbolizeBinders`.
-- * `./peval.mc` doesn't support sequence patterns, which `lowerAll`
--   keeps (in shallow form). Worked around by `mgLowerSeqPats`, which
--   needs the lowered model to be type-checked again.
-- * `./peval.mc` doesn't support record updates. Worked around by
--   `mgLowerRecordUpdates`.
-- * Plain `liftLambdas` turns every top-level value that isn't a
--   lambda (e.g., `withTyEq = unsafeCoerce`) into an extra parameter of
--   the lifted functions that use it. `./peval.mc` then generalizes
--   such a function-valued argument in recursive calls (two `VConstF`s
--   always "embed"), residualizing it, and fails when applying it,
--   breaking the "functions are never residual" assumption. We use
--   `liftLambdasWithSolutionsAllowSpineCapture` instead, but
--   generalization residualizing functions is worth fixing in
--   `./peval.mc` itself.
-- * `cmpPEGValH` in `./peval.mc` has no cases for `VConst`, `VConstF`,
--   or `VExtF`, which shows up in practice (e.g., `withTyEq` is
--   `unsafeCoerce`, a `VConstF`). Worked around by
--   `PEvalGraphCmpConsts`, which considers all `VConstF` equal since
--   they carry no identity. That may merge blocks specialized to
--   different higher-order constants.
-- * Residual code from `./peval.mc` contains `CResidualIdentity`, which
--   has no runtime implementation. Worked around by
--   `mgRemoveResidualIdentity`.
-- * `./peval.mc` has no case for `TmNever` (which `lowerAll`
--   introduces). Worked around by `PEvalGraphNever`, treating it as
--   `error`.

include "optparse-applicative.mc"
include "set.mc"
include "../coreppl-to-mexpr/compile.mc"
include "mexpr/compute-graph/peval.mc"
include "mexpr/compute-graph/compile.mc"
include "mexpr/free-vars.mc"
include "mexpr/deadcode.mc"
include "mexpr/side-effect.mc"
include "mexpr/const-arity.mc"
include "mexpr/instantiated-vars.mc"
include "mexpr/shallow-patterns.mc"
include "mexpr/pprint.mc"
include "mexpr/generate-utest.mc"
include "mexpr/lamlift.mc"
include "mexpr/extract.mc"
include "mexpr/cmp.mc"
include "ocaml/mcore.mc"

type ModelGraphOptions =
  { input : String
  , output : String
  , inlineAll : Bool
  , dumpPeval : Bool
  , dumpProgram : Bool
  , observeAsWeight : Bool
  }

let modelGraphOptions : OptParser ModelGraphOptions =
  let mk = lam inlineAll. lam dumpPeval. lam dumpProgram. lam observeAsWeight. lam input. lam output.
    { input = input
    , output = output
    , inlineAll = inlineAll
    , dumpPeval = dumpPeval
    , dumpProgram = dumpProgram
    , observeAsWeight = observeAsWeight
    } in
  let inline =
    let opt = optArg
      { optArgDef with long = "inline"
      , arg = "none|all"
      , description = "Whether partial evaluation inlines function calls or turns functions into blocks. Default: none"
      , parse = lam str.
        switch str
        case "none" then Right false
        case "all" then Right true
        case _ then Left (concat "Expected 'none' or 'all', got " str)
        end
      } in
    optOr opt (optPure false) in
  let dumpPeval = optFlag
    { optFlagDef with long = "dump-peval"
    , description = "Print the result of partial evaluation for each model."
    } in
  let dumpProgram = optFlag
    { optFlagDef with long = "dump-program"
    , description = "Print the program right before it is type-checked the second time."
    } in
  let observeAsWeight = optFlag
    { optFlagDef with long = "observe-as-weight"
    , description = "Compile `observe` to a `LogWeight` event (computing the weight with `graphLogObserve`) rather than a `LogObserve` event."
    } in
  let input = optPos
    { optPosDefString with arg = "<program>"
    , description = "The CorePPL program to compile."
    } in
  let output = optPos
    { optPosDefString with arg = "<output>"
    , description = "Where to put the compiled executable."
    } in
  optApply (optApply (optMap4 mk inline dumpPeval dumpProgram observeAsWeight) input) output

-- `event` and `modelGraph` as constants
lang ModelGraphConsts =
  PEvalGraphConst + GraphEventInstruction + AppTypeAst + ConTypeAst +
  ConstSideEffectBase + ConstArity
  syn Const +=
  | CGraphEvent {tyConGraphEvent : Name}
  | CModelGraph {tyConGraphStep : Name}

  sem tyConstBase d +=
  | CGraphEvent x ->
    tyall_ "s" (tyall_ "r"
      (tyarrow_
        (tyapp_ (tyapp_ (ntycon_ x.tyConGraphEvent) (tyvar_ "s")) (tyvar_ "r"))
        (tyvar_ "r")))
  | CModelGraph x ->
    tyall_ "x"
      (tyarrows_
        [ tyarrow_ tyunit_ (tyvar_ "x")
        , tyunit_
        , tyapp_ (ntycon_ x.tyConGraphStep) (tyvar_ "x")
        ])

  sem mkDeltaF += | CGraphEvent x -> VConstF (lam env. lam st. lam ty. lam args.
    match args with [event] then
      let localStateTy =
        match unwrapType (pegValTy event) with TyApp {lhs = lhs} then
          match unwrapType lhs with TyApp {rhs = stateTy} then stateTy else tyunknown_
        else tyunknown_ in
      pegEmit ty st (IEvent
        { localStateTy = localStateTy
        , returnTy = ty
        , event = event
        , hasDelete = false
        })
    else error "Wrong number of arguments to an event constant")

  sem getConstStringCode indent +=
  | CGraphEvent _ -> "event"
  | CModelGraph _ -> "modelGraph"

  sem constHasSideEffect +=
  | CGraphEvent _ -> true
  | CModelGraph _ -> false

  sem constArity +=
  | CGraphEvent _ -> 1
  | CModelGraph _ -> 1
end

-- `./peval.mc` doesn't handle `never` (which, e.g., pattern lowering
-- introduces), so we treat it as a call to `error`, which is
-- residualized
lang PEvalGraphNever = PEvalGraphSys + PEvalGraphSeq + PEvalGraphChar + NeverAst
  sem mkEvalF += | TmNever x ->
    let msg = withType tystr_ (str_ (concat "never reached at " (info2str x.info))) in
    let err = withType (tyarrow_ tystr_ x.ty) (uconst_ (CError ())) in
    mkEvalF (withInfo x.info (withType x.ty (app_ err msg)))
end

-- `./peval.mc` can't compare constants or externals used as values
-- (e.g., as arguments in block keys)
lang PEvalGraphCmpConsts = PEvalGraphConst + PEvalGraphExt + MExprCmp
  sem cmpPEGValH +=
  | (VConst a, VConst b) -> cmpConst a.const b.const
  | (VExtF a, VExtF b) -> nameCmp a.ident b.ident
  -- NOTE: Higher-order constants (e.g., `unsafeCoerce`, `map`) carry no
  -- identity, so they're all considered equal
  | (VConstF _, VConstF _) -> 0
end

-- NOTE: `PEvalGraphOpaque` (and thus `ComputeGraphCompileIOpaque`) is
-- left out, since its `MExprResymbolize` can't be composed with
-- `DPPLResymbolizeModel` from cppl. Models thus cannot reach a
-- `TmOpaque`.
lang ModelGraphLang =
  CorePPLFileTypeLoader + CorePPL + DistAll +
  MExprAst + StripUtestLoader + MExprLowerNestedPatterns + MCoreCompileLang +
  UnboundErrorAttr + DefinedAttr + WithoutInfoAttr +
  MLangTypeAlias + MLangSyn + MLangSem + TyUseSym + MExprPatAnalysis +
  IncludeLoader + MCoreKeywordMaker + MCoreLoader +
  MExprDeadcodeElimination + MExprSym + DeclUseSym + RemoveMetaVar +
  MExprFreeVars + MExprFindInstantiatedVars + MExprPrettyPrint + MExprLambdaLiftAllowSpineCapture + MExprExtract +

  PEvalGraphDecl + PEvalGraphLam + PEvalGraphLet + PEvalGraphRecLets +
  PEvalGraphType + PEvalGraphVar + PEvalGraphInstantiatedVar + PEvalGraphApp +
  PEvalGraphConst +
  PEvalGraphExt +
  PEvalGraphMatch + PEvalGraphInt + PEvalGraphIntPat +
  PEvalGraphChar + PEvalGraphCharPat + PEvalGraphFloat + PEvalGraphBool +
  PEvalGraphBoolPat + PEvalGraphData + PEvalGraphDataPat +
  PEvalGraphRecord + PEvalGraphRecordPat + PEvalGraphSeq + PEvalGraphArith +
  PEvalGraphIO + PEvalGraphSymb + PEvalGraphShiftInt + PEvalGraphBitwiseInt + PEvalGraphArithFloat +
  PEvalGraphFloatIntConversion + PEvalGraphIntCharConversion +
  PEvalGraphFloatStringConversion + PEvalGraphCmpInt + PEvalGraphCmpFloat +
  PEvalGraphCmpChar + PEvalGraphCmpSymb + PEvalGraphSeqOp +
  PEvalGraphSeqHigherOrderOp +
  PEvalGraphFileOp + PEvalGraphSys + PEvalGraphTime +
  PEvalGraphRandomNumberGenerator + PEvalGraphConTag +
  PEvalGraphUnsafeCoerce +

  ComputeGraphCompileIConstCall + ComputeGraphCompileIEvent + ComputeGraphCompileIExtCall +
  ComputeGraphCompileIBlockCall + ComputeGraphCompileIMatch +
  ModelGraphConsts + PEvalGraphNever + PEvalGraphCmpConsts

  -- Names used by the generated code
  type MGEnv =
    { cg : CGCEnv
    , tyConDist : Name
    , conAssume : Name
    , conLogObserve : Name
    , conLogWeight : Name
    , dists : {path : String, env : SymEnv}
    , varWithTyEq : Name
    , varGraphDone : Name
    , varGraphLogObserve : Name
    , observeAsWeight : Bool
    }

  -- === Replacing probabilistic constructs ===

  sem mgEvent : MGEnv -> Name -> [(String, Expr)] -> Expr
  sem mgEvent env conName = | fields ->
    app_
      (uconst_ (CGraphEvent {tyConGraphEvent = env.cg.names.tyConGraphEvent}))
      (nconapp_ conName (urecord_ fields))

  sem mgWithTyEq : MGEnv -> Expr -> Expr
  sem mgWithTyEq env = | tm -> app_ (nvar_ env.varWithTyEq) tm

  sem mgDist : MGEnv -> Info -> Dist -> Expr
  sem mgDist env info = | dist ->
    let mk = lam name. lam fields.
      match fields with [(field, first)] ++ rest in
      nconapp_ (_getConExn name env.dists)
        (urecord_ (cons (field, mgWithTyEq env first) rest)) in
    switch dist
    case DBernoulli x then mk "Bernoulli" [("p", x.p)]
    case DBeta x then mk "Beta" [("a", x.a), ("b", x.b)]
    case DBinomial x then mk "Binomial" [("n", x.n), ("p", x.p)]
    case DCategorical x then mk "Categorical" [("p", x.p)]
    case DChi2 x then mk "Chi2" [("df", x.df)]
    case DDirichlet x then mk "Dirichlet" [("a", x.a)]
    case DExponential x then mk "Exponential" [("rate", x.rate)]
    case DGamma x then mk "Gamma" [("shape", x.k), ("scale", x.theta)]
    case DGaussian x then mk "Gaussian" [("mu", x.mu), ("sigma", x.sigma)]
    case DGeometric x then mk "Geometric" [("p", x.p)]
    case DMultinomial x then mk "Multinomial" [("n", x.n), ("p", x.p)]
    case DPoisson x then mk "Poisson" [("lambda", x.lambda)]
    case DTreeInferenceCategorical x then
      mk "TreeInferenceCategorical" [("p", x.p), ("pairSets", x.pairSets)]
    case DUniform x then mk "Uniform" [("a", x.a), ("b", x.b)]
    case DUniformDiscrete x then mk "UniformDiscrete" [("a", x.a), ("b", x.b)]
    case DReciprocal x then mk "Reciprocal" [("a", x.a), ("b", x.b)]
    case _ then
      errorSingle [info] (join
        ["The ", distName dist, " distribution is not supported by modelGraph"])
    end

  sem mgReplaceType : MGEnv -> Type -> Type
  sem mgReplaceType env =
  | TyDist x -> tyapp_ (ntycon_ env.tyConDist) (mgReplaceType env x.ty)
  | ty -> smap_Type_Type (mgReplaceType env) ty

  -- Replaces distributions and their types, as well as `assume`,
  -- `observe`, and `weight` if `events` is true (they're errors
  -- otherwise)
  sem mgReplace : MGEnv -> Bool -> Expr -> Expr
  sem mgReplace env events =
  | TmDecl x -> TmDecl
    { x with decl = smap_Decl_Type (mgReplaceType env)
      (smap_Decl_Expr (mgReplace env events) x.decl)
    , inexpr = mgReplace env events x.inexpr
    , ty = mgReplaceType env x.ty
    }
  | TmDist x ->
    mgDist env x.info (smap_Dist_Expr (mgReplace env events) x.dist)
  | (TmAssume {info = info} | TmObserve {info = info} | TmWeight {info = info}) & tm ->
    if not events then
      errorSingle [info] "assume, observe, and weight may only be used in models given to modelGraph"
    else
    switch smap_Expr_Expr (mgReplace env events) tm
    case TmAssume x then
      mgEvent env env.conAssume [("dist", mgWithTyEq env x.dist)]
    case TmObserve x then
      if env.observeAsWeight then
        let w = appSeq_ (nvar_ env.varGraphLogObserve) [x.value, x.dist] in
        mgEvent env env.conLogWeight [("w", mgWithTyEq env w)]
      else
        mgEvent env env.conLogObserve [("dist", mgWithTyEq env x.dist), ("value", x.value)]
    case TmWeight x then
      mgEvent env env.conLogWeight [("w", mgWithTyEq env x.weight)]
    end
  | TmInfer x -> errorSingle [x.info] "infer is not supported by this prototype, use modelGraph"
  | tm ->
    smap_Expr_Type (mgReplaceType env) (smap_Expr_Expr (mgReplace env events) tm)

  -- `./peval.mc` requires the target of a match to be a variable, and
  -- `lowerAll` doesn't ensure that everywhere (see the findings at the
  -- top of the file)
  sem mgNameMatchTargets : Expr -> Expr
  sem mgNameMatchTargets =
  | TmMatch x ->
    let x = {x with target = mgNameMatchTargets x.target
            , thn = mgNameMatchTargets x.thn
            , els = mgNameMatchTargets x.els} in
    match x.target with TmVar _ then TmMatch x else
    let n = nameSym "target" in
    let ty = tyTm x.target in
    withType x.ty
      (bind_ (nlet_ n ty x.target) (TmMatch {x with target = withType ty (nvar_ n)}))
  | tm -> smap_Expr_Expr mgNameMatchTargets tm

  -- `./peval.mc` doesn't support sequence patterns, so the shallow ones
  -- `lowerAll` produces (with variable or wildcard elements) are
  -- replaced by checks on the length. Must run after
  -- `mgNameMatchTargets`.
  sem mgLowerSeqPats : Expr -> Expr
  sem mgLowerSeqPats =
  | TmMatch (x & {target = target & TmVar _, pat = PatSeqTot p}) ->
    let thn = mgLowerSeqPats x.thn in
    let els = mgLowerSeqPats x.els in
    let binds = mapi (lam i. lam pat. (pat, get_ target (int_ i))) p.pats in
    mgSeqCheck (eqi_ (length_ target) (int_ (length p.pats))) binds x.pat thn els
  | TmMatch (x & {target = target & TmVar _, pat = PatSeqEdge p}) ->
    let thn = mgLowerSeqPats x.thn in
    let els = mgLowerSeqPats x.els in
    let pre = length p.prefix in
    let post = length p.postfix in
    let len = length_ target in
    let binds = join
      [ mapi (lam i. lam pat. (pat, get_ target (int_ i))) p.prefix
      , mapi (lam i. lam pat. (pat, get_ target (subi_ len (int_ (subi post i))))) p.postfix
      , match p.middle with PName n
        then [(npvar_ n, subsequence_ target (int_ pre) (subi_ len (int_ (addi pre post))))]
        else []
      ] in
    mgSeqCheck (geqi_ len (int_ (addi pre post))) binds x.pat thn els
  | tm -> smap_Expr_Expr mgLowerSeqPats tm

  sem mgSeqCheck : Expr -> [(Pat, Expr)] -> Pat -> Expr -> Expr -> Expr
  sem mgSeqCheck cond binds pat thn = | els ->
    let bindOne = lam acc. lam b.
      match acc with Some acc then
        switch b
        case (PatNamed {ident = PName n}, e) then Some (snoc acc (nulet_ n e))
        case (PatNamed {ident = PWildcard _}, _) then Some acc
        case _ then None ()
        end
      else None () in
    match foldl bindOne (Some []) binds with Some decls then
      let c = nameSym "lengthOk" in
      bind_ (nulet_ c cond) (if_ (nvar_ c) (bindall_ decls thn) els)
    else errorSingle [infoPat pat] "Unsupported sequence pattern in modelGraph"

  -- `./peval.mc` doesn't support record updates, so they're replaced
  -- by a new record built from the fields of the old one. Needs types,
  -- i.e., must run after type checking.
  sem mgLowerRecordUpdates : Expr -> Expr
  sem mgLowerRecordUpdates =
  | TmRecordUpdate x ->
    let rec = mgLowerRecordUpdates x.rec in
    let value = mgLowerRecordUpdates x.value in
    match unwrapType (tyTm rec) with TyRecord r then
      let n = nameSym "rec" in
      let field = lam key. lam ty.
        if eqSID key x.key then value else
        let v = nameSym "field" in
        match_ (withType (tyTm rec) (nvar_ n))
          (PatRecord {bindings = mapInsert key (npvar_ v) (mapEmpty cmpSID), info = x.info, ty = tyTm rec})
          (withType ty (nvar_ v))
          never_ in
      bind_ (nulet_ n rec)
        (TmRecord {bindings = mapMapWithKey field r.fields, ty = tyTm rec, info = x.info})
    else errorSingle [x.info] "Record update on a value of unknown record type in modelGraph"
  | tm -> smap_Expr_Expr mgLowerRecordUpdates tm

  sem mgRemoveResidualIdentity : Expr -> Expr
  sem mgRemoveResidualIdentity =
  | TmApp {lhs = TmConst {val = CResidualIdentity _}, rhs = rhs} ->
    mgRemoveResidualIdentity rhs
  | tm -> smap_Expr_Expr mgRemoveResidualIdentity tm

  -- Gives a symbol to unsymbolized (and thus unused) binders, e.g.,
  -- the thunks `lowerAll` creates and `let _ = ...`, which `./peval.mc`
  -- doesn't accept
  sem mgSymbolizeBinders : Expr -> Expr
  sem mgSymbolizeBinders =
  | TmLam x ->
    let ident = if nameHasSym x.ident then x.ident else nameSetNewSym x.ident in
    TmLam {x with ident = ident, body = mgSymbolizeBinders x.body}
  | TmDecl (x & {decl = DeclLet d}) ->
    let ident = if nameHasSym d.ident then d.ident else nameSetNewSym d.ident in
    TmDecl
    { x with decl = DeclLet {d with ident = ident, body = mgSymbolizeBinders d.body}
    , inexpr = mgSymbolizeBinders x.inexpr
    }
  | tm -> smap_Expr_Expr mgSymbolizeBinders tm

  -- === Compiling models ===

  sem mgDeclNames : Decl -> [Name]
  sem mgDeclNames =
  | DeclLet x -> [x.ident]
  | DeclRecLets x -> map (lam b. b.ident) x.bindings
  | DeclExt x -> [x.ident]
  | _ -> []

  sem mgContainsModelGraph : Bool -> Expr -> Bool
  sem mgContainsModelGraph acc =
  | TmConst {val = CModelGraph _} -> true
  | tm -> sfold_Expr_Expr mgContainsModelGraph acc tm

  sem mgCompileModel : ModelGraphOptions -> MGEnv -> [Decl] -> Info -> Expr -> Expr
  sem mgCompileModel options env prefix info = | model ->
    if mgContainsModelGraph false model then
      errorSingle [info] "modelGraph cannot be used inside a model given to modelGraph"
    else
    let topNames = setOfSeq nameCmp (join (map mgDeclNames prefix)) in
    let local = setFilter (lam n. not (setMem n topNames)) (freeVars model) in
    (if setIsEmpty local then () else
      errorSingle [info] (concat
        "A model given to modelGraph may only refer to top-level definitions (after lambda lifting), this one refers to the local variable(s): "
        (strJoin ", " (map nameGetStr (setToSeq local)))));

    -- Extract the model and what it depends on, then run it
    let modelName = nameSym "model" in
    let modelDecl = DeclLet
      { ident = modelName, tyAnnot = tyunknown_, tyBody = tyunknown_
      , body = model, info = info
      } in
    let ast = foldr
      (lam decl. lam inexpr. TmDecl {decl = decl, inexpr = inexpr, ty = tyunknown_, info = NoInfo ()})
      unit_
      (snoc prefix modelDecl) in
    let ast = mgReplace env true ast in
    let ast = (extractAstExpr (setOfSeq nameCmp [modelName]) (app_ (nvar_ modelName) unit_) ast).1 in
    printLn (concat "=== Type-checking the model at " (info2str info));
    let ast = typeCheck ast in
    -- NOTE: Lowering also binds match targets to variables, which
    -- `peval.mc` requires
    let ast = mgLowerSeqPats (mgNameMatchTargets (mgLowerRecordUpdates (lowerAll ast))) in
    printLn (concat "=== Type-checking the lowered model at " (info2str info));
    let ast = typeCheck ast in
    -- `./peval.mc` assumes that all functions are named and only close
    -- over global values
    let ast = mgSymbolizeBinders (liftLambdasWithSolutionsAllowSpineCapture ast).1 in
    let ast = findInstantiatedVars (mapEmpty nameCmp) ast in

    let finalBlocks = mkThunk (lazy (lam. "finalBlocks")) in
    let pegEnv : PEGEnv =
      { values = listEmpty
      , tyValues = mapEmpty nameCmp
      , finalBlocks = finalBlocks
      , inline = if options.inlineAll then lam. true else lam. false
      } in
    let pegSt : PEGState =
      { computedBlocks = mapEmpty cmpPEGBlockKey
      , requestedBlocks = mapEmpty cmpPEGBlockKey
      , instructions = []
      , nextVRef = 0
      , callStack = []
      } in
    match mkTopEvalF ast pegEnv pegSt with (pegSt, retVal) in
    let pegSt = forceAllBlocks pegSt in
    finalBlocks.write
      (mapFromSeq nameCmp
        (map (lam b. (b.name, b)) (mapValues pegSt.computedBlocks)));

    (if options.dumpPeval then
      printLn (concat "=== Partial evaluation of the model at " (info2str info));
      mapFoldWithKey (lam. lam. lam b. print (pegBlockToString b)) () pegSt.computedBlocks;
      printLn "  top:";
      print (pegInstrsToString "    " 0 pegSt.instructions);
      printLn (concat "    value " (pegValToString retVal))
     else ());

    let cg = {env.cg with blockComplexity = computeBlockComplexity pegSt} in
    match liveScopeForParams cg 0 with (scope, _) in
    let top = collectAndGen cg (collectSeedForParams 0) scope
      { instructions = pegSt.instructions
      , ret = [retVal]
      , rebind = []
      , mkReturn = BECreateUpdate (lam x.
        appSeq_ (nvar_ env.varGraphDone) (concat [x.update] (snoc (map nvar_ x.ret) true_)))
      } in
    let top = ssaFinalize (ssaFinalizeOptsUntyped ()) (lazyForce top) never_ in
    let blocks = map (compileBlock cg) (mapValues pegSt.computedBlocks) in
    let body =
      if null blocks then top else
      TmDecl
      { decl = DeclRecLets {bindings = blocks, info = NoInfo ()}
      , inexpr = top
      , ty = tyunknown_
      , info = NoInfo ()
      } in
    ulam_ "" (mgRemoveResidualIdentity body)

  -- Moves declarations at the start of the body of a top-level `let`
  -- to the top level, e.g., the `let`s directly in `mexpr`, which
  -- become the body of a single top-level `let`. Evaluation order is
  -- unchanged, and names are unique, so their scopes can be extended.
  sem mgHoistSpine : Expr -> Expr
  sem mgHoistSpine =
  | TmDecl (x & {decl = DeclLet (d & {body = TmDecl inner})}) ->
    mgHoistSpine (TmDecl
      { inner with inexpr = TmDecl {x with decl = DeclLet {d with body = inner.inexpr}} })
  | TmDecl x -> TmDecl {x with inexpr = mgHoistSpine x.inexpr}
  | tm -> tm

  -- Replaces each `modelGraph m` in `tm`, given the top-level
  -- declarations preceding it
  sem mgReplaceModels : ModelGraphOptions -> MGEnv -> [Decl] -> Expr -> Expr
  sem mgReplaceModels options env prefix =
  | TmApp {lhs = TmConst {val = CModelGraph _}, rhs = model, info = info} ->
    mgCompileModel options env prefix info model
  | TmConst (x & {val = CModelGraph _}) ->
    errorSingle [x.info] "modelGraph must be applied to a model"
  | tm -> smap_Expr_Expr (mgReplaceModels options env prefix) tm

  sem mgCompileProgram : ModelGraphOptions -> MGEnv -> Expr -> Expr
  sem mgCompileProgram options env = | ast ->
    recursive let work = lam prefix. lam tm.
      match tm with TmDecl x then
        let decl = smap_Decl_Expr (mgReplaceModels options env prefix) x.decl in
        TmDecl {x with decl = decl, inexpr = work (snoc prefix x.decl) x.inexpr}
      else mgReplaceModels options env prefix tm in
    work [] ast
end

mexpr

use ModelGraphLang in

let options = optParseWithHelp
  {optParserHelpDef "main" with description = "Compiles the models of a CorePPL program to compute graphs."}
  modelGraphOptions (tail argv) in
let filename = stdlibResolveFileOr (lam x. error x) "." options.input in

-- === Loading ===

let transformationOptions : TransformationOptions =
  { extractSimplification = "none"
  , staticDelay = false
  , debugDumpPhases = setEmpty cmpString
  , debugPhases = false
  , printModel = false
  , seed = None ()
  , invariantsToCheck = lam. []
  } in
let fileOptions : CPPLFileOptions =
  { dpplTypeCheck = false
  , printSamples = false
  , printAcceptanceRate = false
  , defaultParticles = 1
  } in

let loader = mkLoader typcheckEnvDefault [StripUtestHook ()] in
let loader = addHook loader
  (CorePPLFileHook {options = fileOptions, method = Default {runs = int_ 1}}) in
match includeFileExn "." "stdlib::mexpr/compute-graph/runtime.mc" loader with (rt, loader) in
match includeFileExn "." "stdlib::gadt.mc" loader with (gadt, loader) in
match includeFileExn "." "coreppl::graph-experiment/distributions.mc" loader with (dists, loader) in
match includeFileExn "." "coreppl::graph-experiment/graph-runtime.mc" loader with (graphRuntime, loader) in
-- NOTE: `prepareCPPLBuiltinEnv` defines `type Dist ty = TyDist ty`,
-- which is rewritten to refer to `GraphDist` of `./distributions.mc`,
-- so the latter must be loaded first.
match prepareCPPLBuiltinEnv transformationOptions loader with (cpplEnvs, builtinEnv, loader) in
let loader = addHook loader (CorePPLBuiltinEnvHook {builtinEnv = builtinEnv}) in

let distsLang = _getLangEnvExn "Distributions" dists in
let distsImplLang = _getLangEnvExn "DistributionsImpl" dists in

let tyConGraphStep = _getTyConExn "GraphStep" rt in
let loader = addHook loader (ConstTransformerHook
  { consts = ref (_ctBuiltinEnv [("modelGraph", CModelGraph {tyConGraphStep = tyConGraphStep})])
  }) in
let loader = (includeFileTypeExn (FCorePPL {mode = CPPLMain ()}) "." filename loader).1 in

let ast = buildFullAst loader in
let ast = removeMetaVarExpr ast in
let ast = forceLazyExpr ast in
-- Replace elementary functions (e.g., `log`), which are constants in
-- CorePPL, with their definitions
let ast = elementaryFunctionsTransformExpr
  (lam str. _getVarExn str cpplEnvs.externalMathEnv) ast in

-- === Compiling models ===

let env : MGEnv =
  { cg =
    { names =
      { tyConUpdate = _getTyConExn "Update" rt
      , conUpdate = _getConExn "Update" rt
      , conKeep = _getConExn "Keep" rt
      , tyConGraphEvent = _getTyConExn "GraphEvent" rt
      , tyConGraphStep = tyConGraphStep
      , conCreateEvent = _getConExn "GraphCreateEvent" rt
      , conUpdateEvent = _getConExn "GraphUpdateEvent" rt
      , conDeleteEvent = _getConExn "GraphDeleteEvent" rt
      , conDone = _getConExn "GraphDone" rt
      , varWrapGraphStep = nameSym "wrapGraphStep"
      , tyConBackAndForth = _getTyConExn "BackAndForth" rt
      , conBAF = _getConExn "BAF" rt
      , varCallBAF = _getVarExn "callBAF" rt
      }
    , blockComplexity = mapEmpty nameCmp
    , bitSetWidth = 63
    }
  , tyConDist = _getTyConExn "GraphDist" distsLang
  , conAssume = _getConExn "Assume" dists
  , conLogObserve = _getConExn "LogObserve" dists
  , conLogWeight = _getConExn "LogWeight" dists
  , dists = distsImplLang
  , varWithTyEq = _getVarExn "withTyEq" gadt
  , varGraphDone = _getVarExn "graphDone" graphRuntime
  , varGraphLogObserve = _getVarExn "graphLogObserve" distsImplLang
  , observeAsWeight = options.observeAsWeight
  } in

-- Hoisting and lambda lifting lets models be defined locally (e.g.,
-- in a `let`), and refer to values defined directly in `mexpr`, as
-- long as they don't capture other local variables
let ast = (liftLambdasWithSolutionsAllowSpineCapture (mgHoistSpine ast)).1 in
let ast = mgCompileProgram options env ast in
let ast = deadcodeElimination ast in
let ast = mgReplace env false ast in

-- === Compiling the program ===

printLn "=== Type-checking the final program";
(if options.dumpProgram then printLn (expr2str ast) else ());
let ast = typeCheck ast in
printLn "=== Compiling the final program";

let ocamlCompile : [String] -> [String] -> String -> String = lam libs. lam clibs. lam prog.
  let opts =
    { defaultCompileOptions
    with libraries = libs
    , cLibraries = clibs
    } in
  let res = ocamlCompileWithConfig opts prog in
  sysMoveFile res.binaryPath options.output;
  sysChmodWriteAccessFile options.output;
  res.cleanup ();
  options.output in
let ast = lowerAll ast in
let ast = removeOpaqueExpr ast in
compileMCore ast (mkEmptyHooks ocamlCompile);
()
