# Where the graph prototype's time goes

Measurements from 2026-11-25. All the code and data live in the scratchpad,
`bench/walk/` (generators, `v/measure.py`, `v/profile.py`, `v/*.jsonl`,
`ref/ref-synth.mc`), so they may not survive. Nothing in the repositories was
changed for these experiments.

## Setup

- **Models.** The tree walk is unrolled, so each of the 106 branches of the
  Alcedinidae tree has its own straight-line block, and each branch's code is
  a call to a shared function. Splitting into blocks matters, see "Side
  findings".
  - `synth-D`: each branch has an aligned `x_b ~ N(x_parent, 1)`, followed by
    an unaligned chain of `Exponential 1` draws until the sum exceeds `D`
    (about `D` draws), and then an observe. D is 1, 10 or 100.
  - `crbd-unrolled`: crbd with the walk unrolled.
  - `clads`: `crbd-unrolled` plus a per-branch rate multiplier inherited down
    the tree.
- **Driver.** `simpleTraceMcmc` from `./example.dppl`, with prior proposals.
- **Modes.**
  - Single-site, accept-all: every step redraws one uniformly chosen
    `assume`, and every proposal is accepted, so the chain explores a range
    of states.
  - Global: `globalProb = 1` with normal acceptance.
  - Empty: a step that changes nothing. The driver answers every event with
    `Keep`.
- **Metrics.** Median of 5 runs; minor, promoted and major words from
  `OCAMLRUNPARAM=v=0x400`; `perf` profiles grouped into GC, allocation,
  generated graph code, generic calls (`caml_apply*`), driver, and so on.
- **Variants.** I saved the generated OCaml and compiled it in four ways:
  - the default compiler (OCaml 5.4.0, `-O3`, which is a no-op without
    flambda);
  - with `BAF` unboxed, by adding `[@@unboxed]` to its one-constructor type;
  - flambda `-O3`;
  - flambda `-O3` with `BAF` unboxed.

## Main results

1. **A step costs about the same as visiting the whole graph, and the change
   itself is negligible.** An empty step costs almost as much as a real
   single-site step:

   | model | empty step | single-site step |
   |---|---|---|
   | synth-10 | 103 µs | 113 µs |
   | synth-100 | 1,752 µs | 1,757 µs |

   Both visit about 1,370 events (synth-10) or 10,900 events (synth-100) per
   step, of which about one actually changes. A hand-written incremental
   implementation of the same proposal, `ref/ref-synth.mc`, needs 0.5–5 µs
   per step.

2. **About 60–70 words are allocated per visited event, and GC plus
   allocation take 50–75% of the time.** In the `perf` profiles, GC (marking,
   sweeping, promotion) is 46–59% of all samples, major-heap allocation
   (`caml_shared_try_alloc`) another 10–18%, the generated graph code 6–23%,
   generic calls 2–12%, and the driver 5–10% (of which about 2% is my event
   counting). The share of allocation that survives into the major heap grows
   with model size: about 2.5 words per visited event for synth-1, 12 for
   synth-10 and 21 for synth-100. Time per visited event grows along with it:
   49, 82 and 161 ns. A synth-100 step allocates about 780k words, more than
   the 256k-word minor heap, so the state under construction is still live at
   each minor collection and gets promoted. A larger minor heap doesn't help:
   it is faster at 8M words for synth-100, but slower for synth-10, and much
   slower for both at 64M words.

3. **Where the words come from.** Looking at the generated OCaml, each visit
   to an event's update path allocates:
   - the `GraphUpdateEvent` constructor box and its record (`cont`, `event`,
     `prevReturn`, `localState`, `updated`), plus boxed floats;
   - the `cont` closure, which captures the block's live state;
   - inside `cont`, a fresh closure for each join point, which captures much
     of the same state again;
   - a new `BAF` box and the closure for the next update, which captures the
     stored values once more. This is the state that persists to the next
     step.

   So persistence is implemented by re-capturing every block's live state in
   new closures at every event, on every step, whether or not anything
   changed.

4. **Returning unchanged events to the driver is 15–60% of an empty step.**
   I made a variant of `compute-graph/compile.mc` (scratch only) where an
   event whose inputs didn't change continues internally with its stored
   state, instead of emitting `GraphUpdateEvent`. That breaks single-site
   moves, since the driver can no longer redraw an unchanged event, so I only
   measured it on empty steps:

   | model | default compiler | flambda + unboxed |
   |---|---|---|
   | synth-1 | 17.9 → 7.1 µs | 12.2 → 5.1 µs |
   | synth-10 | 90.3 → 64.1 µs | 54.7 → 32.1 µs |
   | synth-100 | 1,404 → 1,220 µs | 876 → 749 µs |
   | clads | 95.3 → 33.7 µs | 35.2 → 27.1 µs |

   It removes about a third of the allocation. What remains is walking the
   nested block calls (one per chain level for the deep unaligned part) and
   rebuilding their continuation and `BAF` closures. That is mostly GC
   (31–51%) and generated code (21–40%).

5. **Compiler options help, but don't change the picture.** Unboxing `BAF`
   gives 10–30%, flambda 10–30%, and both together 25–45%. Allocation per
   visited event only drops from about 70 to about 60 words. Time per step:

   | model | mode | default | unboxed | flambda | flambda + unboxed |
   |---|---|---|---|---|---|
   | synth-1 | single-site | 21.6 | 17.0 | 14.0 | 12.8 |
   | synth-10 | single-site | 93.0 | 65.1 | 78.3 | 52.3 |
   | synth-10 | global | 111.9 | 92.7 | 95.2 | 70.0 |
   | synth-100 | single-site | 1,543 | 1,143 | 1,341 | 923 |
   | synth-100 | global | 1,959 | 1,572 | 1,421 | 1,152 |
   | clads | global | 761 | 660 | 490 | 425 |

   The single-site and empty rows for `crbd-unrolled` and `clads` vary too
   much between runs to compare: the accept-all walks visit very differently
   sized states. Full data is in `v/variants.jsonl`.

6. **Keeping the new state alive costs part of the GC time.** In an
   "empty-reject" mode, the driver always keeps the old state, so each step's
   new closures become garbage immediately. On the synth models that roughly
   halves promotion and cuts time by 10–30%: synth-10 with flambda and
   unboxed `BAF` goes from 53.1 to 37.3 µs, with promoted words from 9,089 to
   3,016 per step. Redoing a step from the same state thousands of times also
   works, which confirms that the states are truly persistent. On
   `crbd-unrolled` and `clads`, though, redoing from the creation-time state
   is slower and allocates more than stepping forward, so continuations built
   by creation apparently capture more than those built by updates. I didn't
   investigate that.

7. **Persistence itself isn't the problem.** In the hand-written reference,
   a persistent version (immutable sequences, a new state value per step) is
   as fast as a mutable one. Per single-site step, accept-all:

   | model | reference, mutable | reference, persistent | graph (flambda + unboxed) | `lw-cps-partial` |
   |---|---|---|---|---|
   | synth-1 | 0.53 µs | 0.56 µs | 12.8 µs | 23 µs |
   | synth-10 | 1.16 µs | 1.17 µs | 52.3 µs | 72 µs |
   | synth-100 | 5.2 µs | 4.1 µs | 923 µs | 666 µs |

## Breakdown

For a single-site step on synth-10 (flambda + unboxed `BAF`, about 52 µs),
roughly:
- about 1 µs of necessary incremental work (reference implementation);
- about 23 µs of returning every unchanged event to the driver: records,
  continuation closures, driver dispatch (result 4);
- about 30 µs of walking the graph and rebuilding all continuation and `BAF`
  closures, of which about 40% is GC and allocation, 40% generated code, and
  12% generic calls (result 4 and its profile);
- another 25–45% on top of that with the default compiler and boxed `BAF`
  (result 5).

For synth-100, the rebuilding of the per-chain-level block state dominates,
and its cost is mostly GC driven by promotion (results 2 and 6).

## What this suggests

- **The main cost is the design choice of visiting every event and rebuilding
  every closure on every step,** not persistence as such, and not the
  back-and-forth of control in itself (result 4 bounds that). A protocol that
  reuses the continuations or state of unchanged subgraphs, i.e. structural
  sharing, and only visits events whose inputs changed (or that the driver
  asks about) would remove most of results 2–4. The driver would then need
  another way to pick single-site targets, for example by addressing events
  directly.
- **Cheaper options, short of that:**
  - unboxed `BAF` and flambda (25–45%);
  - letting unchanged events continue without involving the driver, when
    the driver doesn't need to see them (15–60% of empty-step cost);
  - capturing less state per closure, e.g. one shared per-block environment
    rather than many separate captures, to reduce words per event.

## Side findings

- **The prototype's `bitSetWidth = 63` is a bug.** OCaml integers are 63 bits,
  so bit 62 is the sign bit and the mask `1 lsl 62` is `min_int`. The stdlib's
  `int2string` then prints `min_int` with corrupt characters, and writing the
  generated OCaml file fails with `char_of_int`. This only happens with more
  than 62 live sources. The benchmarks used `bitSetWidth = 62`. Both the
  prototype setting and `int2string` need fixing.
- **A single scope with hundreds of events is catastrophically slow:** 3–100×
  slower than the same model split into one block per branch. Each event's
  continuation captures the whole scope's live state, and once a closure
  exceeds OCaml's 256-word limit for small allocations it goes straight to
  the major heap. The generated OCaml for such scopes is also huge, because
  pretty-printer indentation grows with nesting depth. The 106-branch
  unsplit models compile in 2–7 minutes, against 3–13 s split.
- **cppl's alignment analysis treats everything inside a recursive function
  as unaligned,** including `walk` over a fixed tree. Unrolling the walk in
  the generated models gives the intended aligned tree portion.
- **Building owl 1.2 in the flambda switch** needs
  `OWL_CFLAGS="... -std=gnu17"`, because the system gcc defaults to C23.
