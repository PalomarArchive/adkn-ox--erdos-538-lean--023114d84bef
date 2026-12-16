# Verification of the reciprocal sum estimates

[Statement](Challenge.lean) · [Proof](Solution.lean) · [Comparator configuration](comparator.json) · [Preprint and original sources](https://zenodo.org/records/25267794)

## Reproduction

The project uses Lean [4.35.0](https://github.com/leanprover/lean4/commit/eb6cafb7290e8bd5f2937522d8d804f58f02bafc) and Mathlib [4.35.0](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). The [Lake manifest](lake-manifest.json) fixes all nine dependencies. Run the following commands at the repository root with Git, Elan and Bash installed.

```sh
lake exe cache get
bash audit.sh
lake build Challenge
lake comparator --config comparator.json
```

The last command requires Linux and a working Bubblewrap installation. For a separate replay of the project modules against their imports, run

```sh
LEAN_NUM_THREADS=1 lake env leanchecker -v Erdos538 Solution
```

The [audit script](audit.sh) builds `Solution` with warnings treated as errors. It then runs three clients.

| File | Check |
| --- | --- |
| [Results.lean](Audit/Results.lean) | The eight selected theorems, the series with its coefficients displayed, the leading constant criterion and equality of the two cutoff definitions. |
| [Base.lean](Audit/Base.lean) | The original statement and 34 axiom checks from Hamilton’s development. |
| [Extension.lean](Audit/Extension.lean) | Expanded statements from the v2 extension and 52 axiom checks. |

The eight occurrences of `sorry` in the separate Challenge mark the statements to be compared. Each has a proof in the solution. The solution does not import it. Every definition used to specify the answer is given in the Challenge. No unspecified definitions are supplied by the solution.

## Local verification on 16 December 2026

| Check | Result |
| --- | --- |
| Lake | The 11 development modules and `Solution` built without warnings. |
| Challenge | 207 lines. The eight expected proof obligations were the only warnings. |
| Axioms | All 94 guarded checks passed. The eight results use only `propext`, `Classical.choice` and `Quot.sound`. |
| Comparator | All eight theorem statements and their definitions matched. Lean’s kernel accepted the exported solution. |
| Second kernel | `con-ron --jobs=2 --verified` accepted all 52,918 declarations in the solution export, including dependencies. |
| Advisory check | NanoDa completed on the same export with exit status 0. |

The local build used dependency archives checked against the Git tree hashes at the manifest revisions, with local Lake path overrides and Mathlib cache artifacts. The submitted manifest uses the canonical Git repositories.

Bubblewrap could not initialize its network namespace in the local environment. The local comparison used `lake comparator` on explicit exports with the nested sandbox disabled, a writable temporary directory and absolute paths. The selected declarations, permitted axioms and primitive targets followed the [Palomar export procedure](https://github.com/PalomarRegistry/PalomarSubmission/blob/371b10270cd842146ac1d535cfa756092da526ff/scripts/verify_submission.py). The second kernel matched the [published binary hash](https://github.com/PalomarRegistry/PalomarSubmission/blob/371b10270cd842146ac1d535cfa756092da526ff/checker-revisions.json) for the selected toolchain. These results concern the local files. The [manual GitHub workflow](.github/workflows/palomar.yml) and the registry’s own verification run separately on a public commit.

The SHA-256 digests of the local `leanexport` files were

```text
265b027b062685bac557977086f473ddde0b9e95197d061835ffc41a295a1c63  Challenge.ndjson
dbe162b83d7dfdee4df12b08ab1d7730ba7947a0bcb0ae55a6ca7f0a62c9a9a9  Solution.ndjson
```

## Correspondence with the preprint

The [v2 Lean archive](https://zenodo.org/records/25267794/files/Erdos538-v2-Lean.zip?download=1) has SHA-256 `e929c99e7e16519803059e854a36d8e5a9a461b9f1b8f97d757748fac24d4baf`. The archive manifest was checked before the port. The 21 files of the original Hamilton repository in that archive matched the pinned Git blobs. The four arithmetic definitions in both the Challenge and [Defs.lean](Erdos538/Defs.lean) agree verbatim with the [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/538.lean).

The earlier theorem `Erdos538.erdos_538` remains in [Theorem1.lean](Erdos538/Theorem1.lean). The selected `asymptotic` follows from the sharper uniform estimate via `erdos_538_v12` in [Companion.lean](Erdos538/Companion.lean). The suffix is the identifier retained in the v2 archive. The other seven proofs use [Revision.lean](Erdos538/Revision.lean).

| Preprint | Declarations relative to `Erdos538.Revision` |
| --- | --- |
| Theorem 1 | `Allowed.sharp_all_primes`, `Allowed.eta_zero`, `Allowed.sharp_finite` |
| Theorem 2 | `Allowed.arbitrary_primes`, `Growing.growing_caps` |
| Theorem 5 | `extreme_limits`, `leading_constant_iff`, `leading_constant_exists_iff` |

The code treats 0 as a possible product. Its representation count is zero for admissible sets. At $j=1$ the ground set has one vertex and the density is one. The restriction $N\ge3$ in Theorem 2 is automatic for large $\lambda$. In the second assertion of Theorem 2 the tolerance is fixed first. One constant $B$ then suffices for all sufficiently large $\lambda$ and every $r\ge B\log\lambda$ with $r\ge2$.

The proof of Theorem 5 uses a small fixed relative displacement on either side of the Poisson mean for each tolerance, where the paper uses a displacement of order $j^{2/3}$. Both arguments recover the lower and upper limits by monotonicity and concentration. Positivity in the convergence criterion follows from a separate finite construction.

[Attribution and licence notices](THIRD_PARTY.md) · [Scope and sources](formalization.yaml)
