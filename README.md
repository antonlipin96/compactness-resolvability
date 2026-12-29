# Resolvability of feebly compact and countably compact spaces

A Lean 4 formalization of the four main theorems of Anton E. Lipin's paper, the consistency corollary at the end of Section 6, and the final reductions of the maximal-resolvability problem.

## Check the proofs

With [Elan](https://github.com/leanprover/elan) installed, run the following in the project root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The project pins Lean and mathlib to v4.33.1. The main module is large. Allow time for compilation and expect extensive output from the embedded `#print axioms` commands.

## Read the statements

Open [the main module](LeanProofs/Problems/CompactnessLikeResolvability.lean) locally in a Lean editor and search for the declaration names below. [ArticleSupport.lean](LeanProofs/ArticleSupport.lean) contains the elementary auxiliary facts. All names below are relative to `LeanProofs.CompactnessLikeResolvability`. In the table, `BF` abbreviates `ExtensionFormula.BoundedFormula`.

| Result | Declaration | External inputs beyond the stated hypotheses |
| --- | --- | --- |
| 1.1 · Continuum resolvability | `ClassicalInputs.article_theorem_1_1` | SH-01, SH-02, SH-03, PCF-01 |
| 1.2 · Relative consistency of sharpness | `BF.article_theorem_1_2` | BM-01, RE-01, LP-01 |
| End of §6 · No provable dispersion threshold | `BF.section_six_corollary` | BM-01, RE-01, LP-01 |
| 1.3 · Cofinality bound | `article_theorem_1_3` | None |
| 1.4 · Maximal resolvability under GCH | `article_theorem_1_4` | None. GCH is a hypothesis of the theorem. |

[External results](EXTERNAL_RESULTS.md) describes the seven explicit premises. The proof of 1.2 transfers syntactic consistency. It does not assume the existence of a transitive model. The singular case of uncountable cofinality in ZFC remains open.

## What the audit checks

[Audit.lean](Audit.lean) checks constants in both proof modules for axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also compares the registered premises in 25 theorem statements with those reachable through their local definitions and proofs. It prints the main types and the definitions of the seven inputs.

Lean checks the formal implications. Identifying their hypotheses and conclusions with the mathematical texts requires reading the definitions. In particular, an axiom report alone does not display the explicit premises of a theorem.
