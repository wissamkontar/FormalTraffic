# Contributing to FormalTraffic

FormalTraffic is meant to be corrected and extended. This page gives the rules for a
contribution. They hold whether the Lean code is written by a person or with an AI assistant.

## What is welcome

- **A correction**: a definition that departs from the literature, a missing condition, a wrong
  source or a wrong scope.
- **A theorem** about concepts that the library already holds.
- **A concept** in a layer that exists: another fundamental diagram, another car-following
  model, or another formulation of a model that is already here.
- **A new layer**, for a part of the theory that the library does not yet hold, such as
  networks with merges and diverges, or stochastic traffic.

For a new concept or a new layer, please open an issue first and say which definition of the
literature you mean to state.

## A definition must meet three requirements

1. **It is the definition that the literature uses, with the scope that the literature gives it.**
   Name the source by author and title, and say in the pull request whether you have read it and
   compared the definition with it. If the literature has more than one convention, say which one
   you follow. A source that is new to the library is added, with its full reference, to the list
   at the head of `FormalTraffic.lean`.
2. **It states the physical conditions that the concept must satisfy.** For example, a density is
   nonnegative. Any further condition is stated in words with the definition, or in the results
   that need it.
3. **Known results about the concept are proved from it.** If a known result cannot be proved, the
   definition is wrong or incomplete. Correct it, or say in its description what it does not cover.

## A relation is a theorem or a hypothesis

A relation that follows from the definitions is a theorem. An example is `q = k v`.

A relation that describes how drivers behave is a hypothesis. Examples are that traffic obeys a
fundamental diagram (`TrafficState.IsEquilibrium`) and that a driver obeys a car-following rule
(`Newell.IsFollower`). The library gives such a relation a name, and every theorem that needs it
states it as a hypothesis.

## The code

- Definitions go in `FormalTraffic.lean` and theorems in `FormalTraffic/Theorems.lean`, in the
  section of their layer and before the last line, `end FormalTraffic`. `FormalTraffic/Theorems.lean`
  also holds a few further definitions that its theorems use, such as
  `Triangular.toFundamentalDiagram`, which is built with theorems. A new layer is a new section at
  the end of both files and a new row in the table of the README.
- Each definition and each theorem opens with one description of its traffic meaning, its scope and,
  where it has one, its source.
- Names and symbols are those of the literature: flow `q`, density `k`, speed `v`, jam density
  `k_j`, critical density `k_c`, capacity `q_max`, free-flow speed `v_f`, wave speed `w`.
- No `sorry` (a proof left unfinished) and no `axiom` (a statement accepted without proof).
- `lake build` passes. On every pull request, GitHub runs it, checks that every proof is complete
  and uses only the three standard axioms of Lean, and checks the examples. For a first
  contribution, the checks start after the maintainer approves the run.

## How a contribution is checked

Keep a pull request small: one definition with the theorems that test it, or a few theorems on
one concept. Say which source each definition follows.

Lean checks the proofs. Lean cannot check that a definition says what traffic researchers mean
by the concept, so a person compares each new definition with its source before it enters the
library.

## License

The Lean code is released under the [Apache 2.0 license](LICENSE). You keep the copyright of what
you contribute, and by opening a pull request you agree to release it under the same license.
