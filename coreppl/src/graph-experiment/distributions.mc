include "gadt.mc"
include "ext/dist-ext.mc"
include "seq.mc"
include "float.mc"
include "mexpr/compute-graph/runtime.mc"

lang Distributions
  syn GraphDist a =
  sem graphSample : all a. GraphDist a -> a
  sem graphLogObserve : all a. a -> GraphDist a -> Float
end

con Assume
  : all localState. all return.
  { dist : WithTyEq localState Float (use Distributions in GraphDist return)
  } -> GraphEvent localState return

con LogObserve
  : all localState. all return. all a.
  { dist : WithTyEq (localState, return) ((), ()) (use Distributions in GraphDist a)
  , value : a
  } -> GraphEvent localState return

con LogWeight
  : all localState. all return.
  { w : WithTyEq (localState, return) ((), ()) Float
  } -> GraphEvent localState return

lang DistributionsImpl = Distributions
  syn GraphDist a +=
  | Bernoulli {p : WithTyEq Bool a Float}
  | Beta {a : WithTyEq Float a Float, b : Float}
  | Betabin {n : WithTyEq Int a Int, a : Float, b : Float}
  | Binomial {n : WithTyEq Int a Int, p : Float}
  | Categorical {p : WithTyEq Int a [Float]}
  | Chi2 {df : WithTyEq Float a Int}
  | Dirichlet {a : WithTyEq [Float] a [Float]}
  | Exponential {rate : WithTyEq Float a Float}
  | Gamma {shape : WithTyEq Float a Float, scale : Float}
  | Gaussian {mu : WithTyEq Float a Float, sigma : Float}
  | Geometric {p : WithTyEq Int a Float}
  | Lomax {scale : WithTyEq Float a Float, shape : Float}
  | Multinomial {n : WithTyEq [Int] a Int, p : [Float]}
  | NegativeBinomial {n : WithTyEq Int a Int, p : Float}
  | Poisson {lambda : WithTyEq Int a Float}
  | TreeInferenceCategorical {p : WithTyEq [Int] a [Float], pairSets : [[Int]]}
  | Uniform {a : WithTyEq Float a Float, b : Float}
  | UniformDiscrete {a : WithTyEq Int a Int, b : Int}
  | Reciprocal {a : WithTyEq Float a Float, b : Float}

  sem graphSample +=
  | Bernoulli {p = p} ->
    let eq = tyEqUnpackEq p in
    let p = tyEqUnpackVal p in
    coerce eq (bernoulliSample p)
  | Beta {a = a, b = b} ->
    let eq = tyEqUnpackEq a in
    let a = tyEqUnpackVal a in
    coerce eq (betaSample a b)
  | Betabin {n = n, a = a, b = b} ->
    let eq = tyEqUnpackEq n in
    let n = tyEqUnpackVal n in
    coerce eq (betabinSample n a b)
  | Binomial {n = n, p = p} ->
    let eq = tyEqUnpackEq n in
    let n = tyEqUnpackVal n in
    coerce eq (binomialSample p n)
  | Categorical {p = p} ->
    let eq = tyEqUnpackEq p in
    let p = tyEqUnpackVal p in
    coerce eq (categoricalSample p)
  | Chi2 {df = df} ->
    let eq = tyEqUnpackEq df in
    let df = tyEqUnpackVal df in
    coerce eq (chi2Sample df)
  | Dirichlet {a = a} ->
    let eq = tyEqUnpackEq a in
    let a = tyEqUnpackVal a in
    coerce eq (dirichletSample a)
  | Exponential {rate = rate} ->
    let eq = tyEqUnpackEq rate in
    let rate = tyEqUnpackVal rate in
    coerce eq (exponentialSample rate)
  | Gamma {shape = shape, scale = scale} ->
    let eq = tyEqUnpackEq shape in
    let shape = tyEqUnpackVal shape in
    coerce eq (gammaSample shape scale)
  | Gaussian {mu = mu, sigma = sigma} ->
    let eq = tyEqUnpackEq mu in
    let mu = tyEqUnpackVal mu in
    coerce eq (gaussianSample mu sigma)
  | Geometric {p = p} ->
    let eq = tyEqUnpackEq p in
    let p = tyEqUnpackVal p in
    coerce eq (geometricSample p)
  | Lomax {scale = scale, shape = shape} ->
    let eq = tyEqUnpackEq scale in
    let scale = tyEqUnpackVal scale in
    coerce eq (lomaxSample shape scale)
  | Multinomial {n = n, p = p} ->
    let eq = tyEqUnpackEq n in
    let n = tyEqUnpackVal n in
    coerce eq (multinomialSample p n)
  | NegativeBinomial {n = n, p = p} ->
    let eq = tyEqUnpackEq n in
    let n = tyEqUnpackVal n in
    coerce eq (negativeBinomialSample n p)
  | Poisson {lambda = lambda} ->
    let eq = tyEqUnpackEq lambda in
    let lambda = tyEqUnpackVal lambda in
    coerce eq (poissonSample lambda)
  | TreeInferenceCategorical {p = p, pairSets = pairSets} ->
    let eq = tyEqUnpackEq p in
    let p = tyEqUnpackVal p in
    coerce eq (treeInferenceCategoricalSample p pairSets)
  | Uniform {a = a, b = b} ->
    let eq = tyEqUnpackEq a in
    let a = tyEqUnpackVal a in
    coerce eq (uniformContinuousSample a b)
  | UniformDiscrete {a = a, b = b} ->
    let eq = tyEqUnpackEq a in
    let a = tyEqUnpackVal a in
    coerce eq (uniformDiscreteSample a b)
  | Reciprocal {a = a, b = b} ->
    let eq = tyEqUnpackEq a in
    let a = tyEqUnpackVal a in
    coerce eq (reciprocalSample a b)

  sem graphLogObserve x +=
  | Bernoulli {p = p} ->
    let eq = tyEqFlip (tyEqUnpackEq p) in
    let p = tyEqUnpackVal p in
    bernoulliLogPmf p (coerce eq x)
  | Beta {a = a, b = b} ->
    let eq = tyEqFlip (tyEqUnpackEq a) in
    let a = tyEqUnpackVal a in
    betaLogPdf a b (coerce eq x)
  | Betabin {n = n, a = a, b = b} ->
    let eq = tyEqFlip (tyEqUnpackEq n) in
    let n = tyEqUnpackVal n in
    betabinLogPmf n a b (coerce eq x)
  | Binomial {n = n, p = p} ->
    let eq = tyEqFlip (tyEqUnpackEq n) in
    let n = tyEqUnpackVal n in
    binomialLogPmf p n (coerce eq x)
  | Categorical {p = p} ->
    let eq = tyEqFlip (tyEqUnpackEq p) in
    let p = tyEqUnpackVal p in
    categoricalLogPmf p (coerce eq x)
  | Chi2 {df = df} ->
    let eq = tyEqFlip (tyEqUnpackEq df) in
    let df = tyEqUnpackVal df in
    chi2LogPdf df (coerce eq x)
  | Dirichlet {a = a} ->
    let eq = tyEqFlip (tyEqUnpackEq a) in
    let a = tyEqUnpackVal a in
    dirichletLogPdf a (coerce eq x)
  | Exponential {rate = rate} ->
    let eq = tyEqFlip (tyEqUnpackEq rate) in
    let rate = tyEqUnpackVal rate in
    exponentialLogPdf rate (coerce eq x)
  | Gamma {shape = shape, scale = scale} ->
    let eq = tyEqFlip (tyEqUnpackEq shape) in
    let shape = tyEqUnpackVal shape in
    gammaLogPdf shape scale (coerce eq x)
  | Gaussian {mu = mu, sigma = sigma} ->
    let eq = tyEqFlip (tyEqUnpackEq mu) in
    let mu = tyEqUnpackVal mu in
    gaussianLogPdf mu sigma (coerce eq x)
  | Geometric {p = p} ->
    let eq = tyEqFlip (tyEqUnpackEq p) in
    let p = tyEqUnpackVal p in
    geometricLogPmf p (coerce eq x)
  | Lomax {scale = scale, shape = shape} ->
    let eq = tyEqFlip (tyEqUnpackEq scale) in
    let scale = tyEqUnpackVal scale in
    lomaxLogPdf shape scale (coerce eq x)
  | Multinomial {n = n, p = p} ->
    let eq = tyEqFlip (tyEqUnpackEq n) in
    let n = tyEqUnpackVal n in
    let x = coerce eq x in
    if eqi n (foldl1 addi x) then multinomialLogPmf p x else negf inf
  | NegativeBinomial {n = n, p = p} ->
    let eq = tyEqFlip (tyEqUnpackEq n) in
    let n = tyEqUnpackVal n in
    negativeBinomialLogPmf n p (coerce eq x)
  | Poisson {lambda = lambda} ->
    let eq = tyEqFlip (tyEqUnpackEq lambda) in
    let lambda = tyEqUnpackVal lambda in
    poissonLogPmf lambda (coerce eq x)
  | TreeInferenceCategorical {p = p, pairSets = pairSets} ->
    let eq = tyEqFlip (tyEqUnpackEq p) in
    let p = tyEqUnpackVal p in
    treeInferenceCategoricalLogPmf p pairSets (coerce eq x)
  | Uniform {a = a, b = b} ->
    let eq = tyEqFlip (tyEqUnpackEq a) in
    let a = tyEqUnpackVal a in
    uniformContinuousLogPdf a b (coerce eq x)
  | UniformDiscrete {a = a, b = b} ->
    let eq = tyEqFlip (tyEqUnpackEq a) in
    let a = tyEqUnpackVal a in
    uniformDiscreteLogPdf a b (coerce eq x)
  | Reciprocal {a = a, b = b} ->
    let eq = tyEqFlip (tyEqUnpackEq a) in
    let a = tyEqUnpackVal a in
    reciprocalLogPdf a b (coerce eq x)
end
