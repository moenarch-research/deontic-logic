# deontic-logic

[![CI](https://github.com/moenarch-research/deontic-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/deontic-logic/actions/workflows/ci.yml)

Deontic logic and the logic of agency in Lean 4, on top of [modal-logic](https://github.com/moenarch-research/modal-logic).

**[Tour with examples](https://moenarch-research.github.io/deontic-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/deontic-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`DeonticLogic.Monadic`](DeonticLogic/Monadic.lean) | obligation over ideal alternatives, ability over available ones, and when ought implies can |
| [`DeonticLogic.Dyadic`](DeonticLogic/Dyadic.lean) | conditional obligation from an ideality standard; strengthening the antecedent; the monadic reduction |
| [`DeonticLogic.Chisholm`](DeonticLogic/Chisholm.lean) | Chisholm’s paradox: inconsistent as a monadic theory, satisfiable as a dyadic one |
| [`DeonticLogic.Stit`](DeonticLogic/Stit.lean) | “seeing to it that”: Chellas and deliberative operators, independence of agents, ability to ensure |

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "DeonticLogic"
git = "https://github.com/moenarch-research/deontic-logic"
rev = "v0.1.0"
```

Then `import DeonticLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The library is semantic and has no proof calculus. The STIT part covers the choices at a single moment; the order of moments enters only as a separate condition.

## Related work

* [formal-papers-2024](https://github.com/google-deepmind/formal-papers-2024) contains *LEGO-like Small-Model Constructions for Åqvist’s Logics* (arXiv 2404.18205): formulas and preference models for four logics of conditional obligation, small countermodels, and coNP-completeness.
* [bjoernkjoshanssen/deontic](https://github.com/bjoernkjoshanssen/deontic) studies the axioms of Carmo and Jones for conditional obligation, and which models of contrary-to-duty obligations they allow.
* [chapmanbe/gamen-lean](https://github.com/chapmanbe/gamen-lean) has programs for STIT and deontic STIT logics, which evaluate formulas in given models, for use in clinical guidelines.

This library treats obligation as a condition on sets of worlds, without a formal language. It has the exact condition under which ought implies can and a sufficient one for strengthening a context, and it proves laws of the STIT operators for arbitrary frames.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## Origin

The library started from material in [formal-logos](https://github.com/moritzbrantner/formal-logos) and is developed independently of it.

## Licence

[Apache 2.0](LICENSE)
