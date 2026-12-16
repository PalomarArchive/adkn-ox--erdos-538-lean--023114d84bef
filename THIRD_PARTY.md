# Sources and licence notices

## Preprint and extension

Adam Henriksson, [*A solution to the asymptotic form of Erdős problem 538*](https://doi.org/10.5281/zenodo.25267794), version 2, 16 December 2026. [ORCID](https://orcid.org/0009-0008-9510-3630)

The mathematical source is the [v2 deposit](https://zenodo.org/records/25267794). The accompanying archive, `Erdos538-v2-Lean.zip`, contains the Lean 4.33.1 project and its verification records. Original material in this repository is available under [CC BY 4.0](LICENSE). The following notices apply to material incorporated from earlier projects.

## Base formalization

[Christopher Hamilton, *erdos538-lean*](https://github.com/hamiltoneyeinc/erdos538-lean/tree/b2d7fe02521c39dc0fd34e1c9990607acd16785f), commit `b2d7fe02521c39dc0fd34e1c9990607acd16785f`. [MIT licence](licenses/LICENSE-HAMILTON) · [Original credits](https://github.com/hamiltoneyeinc/erdos538-lean/blob/b2d7fe02521c39dc0fd34e1c9990607acd16785f/AUTHORS.md)

Hamilton independently formalized the main asymptotic result of [v1.1](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/47a81628bd5b3e09309c3fa13199d28c908edf21/erdos-538/Erdos-538-reciprocal-mass.pdf). The base consists of [Erdos538.lean](Erdos538.lean) and the modules `Defs`, `Mertens`, `SimplexTuran`, `HarmonicTransfer`, `CentralWindow`, `FirstLoss`, `Theorem1` and `Main` in [Erdos538](Erdos538/). [Audit/Base.lean](Audit/Base.lean) derives from `AxiomAudit.lean`. The module interfaces, declaration visibility and several Mathlib lemma names have been updated for Lean 4.35.0.

[Revision.lean](Erdos538/Revision.lean) also adapts Hamilton’s labelling, permutation, harmonic transfer and symmetric sum arguments. The restricted-prime proof, revised estimates and comparison of extremal limits are part of the v2 extension. Hamilton's original verification record concerns the earlier sources.

## Arithmetic definitions and statement

[The Formal Conjectures Authors, *FormalConjectures/ErdosProblems/538.lean*](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/538.lean), commit `d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`. [Apache License 2.0](licenses/LICENSE-APACHE)

The definitions `representations`, `Admissible`, `reciprocalMass` and `maxMass` occur in [Defs.lean](Erdos538/Defs.lean) and [Challenge.lean](Challenge.lean). The answer left open in the source is the exponential generating function evaluated at the iterated logarithm. [Theorem1.lean](Erdos538/Theorem1.lean) retains the original target under `Erdos538`. The corresponding selected result, `Erdos538.Results.asymptotic`, follows from the sharper uniform estimate of v2. The imports, namespace and annotations are adapted to the present project.

## Finite field construction

[Colin Snyder, construction for problem 538](https://www.erdosproblems.com/forum/thread/538/proof-claims), 15 July 2026. [William J. Blair, *lean-proofs*](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-538/Research/AsymptoticPalette.lean), commit `4f915a323443bfb1709a6805a013812016dca88a`. [MIT licence](licenses/LICENSE-BLAIR)

The fifteen labelled source sections under `IsotropicKernel` in [Revision.lean](Erdos538/Revision.lean) combine `AsymptoticPalette.lean` and its dependencies. Blair's proof supplies the finite family for multiplicity two. The v2 argument transfers the construction to a density bound and extends it to larger multiplicities. [FinalMatchingOrder.lean](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-538/Research/FinalMatchingOrder.lean) is the related proof of the order of growth. The notice about problem 154 in Blair's original licence concerns a different part of that repository.

## Other work

[Wijaya’s formula](https://github.com/deetilya/erdos-538-prime-representations/blob/481d6f46d86199b1c59c30f66bfdf91c319df8a7/README.md), [the argument for growing multiplicity](https://github.com/1337isnot1337/solved-conjectures/blob/8665717c8f4ea2c19a1f4ca0f8054e251ef8dad4/results/turan-growing-facets/PROOF.md) and [the collision sum approach](https://github.com/asieke/open-math-agents/blob/585e5906e5da6a6addfb48f9a2d2bee4526c82ba/proofs/Erdos538.erdos_538.lean) are cited for comparison. No source code from those projects is included. The [metadata](formalization.yaml) lists their relationships to the selected results.

The base project records assistance from Google Gemini, Anthropic Claude and OpenAI Codex. The disclosure for the preprint and the extension appears in Section 11 of v2 and in the [README](README.md). The earlier formalizations are credited for their respective contributions. Their authors are not represented as reviewers of v2.
