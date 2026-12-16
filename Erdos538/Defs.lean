module

/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Christopher Hamilton.
Module adaptation 2026 Adam Henriksson.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
public import Mathlib

@[expose] public section


/-!
# Erdős problem 538 and its finite coefficients

The four arithmetic definitions follow the Formal Conjectures Authors,
FormalConjectures/ErdosProblems/538.lean at d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af.
Christopher Hamilton formalized the finite coefficients and the proposed answer.
This version restores the module interface and uses Mathlib directly.
See licenses/LICENSE-APACHE and licenses/LICENSE-HAMILTON.
-/

open Asymptotics Filter

namespace Erdos538

open scoped Classical in
/-- The representations `m = p * a` with `p` prime and `a ∈ A`. -/
def representations (A : Finset ℕ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ A).filter (fun pa => Nat.Prime pa.1 ∧ m = pa.1 * pa.2)

/-- `A ⊆ {1, …, N}` and every `m` has at most `r` representations `m = p a`. -/
def Admissible (r N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ ∀ m : ℕ, (representations A m).card ≤ r

/-- The reciprocal sum `∑_{n ∈ A} 1/n` of the problem. -/
def reciprocalMass (A : Finset ℕ) : ℚ := ∑ a ∈ A, (1 : ℚ) / a

/-- The largest reciprocal sum `∑_{n ∈ A} 1/n` over admissible `A ⊆ {1, …, N}`. -/
noncomputable def maxMass (r N : ℕ) : ℝ :=
  sSup ((fun A => (reciprocalMass A : ℝ)) '' {A : Finset ℕ | Admissible r N A})

/-! ### Prime-free finite combinatorial coefficients and entire function (Section 1, equation 1) -/

/-- A family `H` of `j`-subsets of `Fin m` is `r`-admissible if every `(j + 1)`-subset of `Fin m`
contains at most `r` members of `H`. -/
def IsSimplexAdmissible (r j m : ℕ) (H : Finset (Finset (Fin m))) : Prop :=
  (∀ e ∈ H, e.card = j) ∧ ∀ T : Finset (Fin m), T.card = j + 1 →
    (H.filter (fun e => e ⊆ T)).card ≤ r

instance (r j m : ℕ) (H : Finset (Finset (Fin m))) : Decidable (IsSimplexAdmissible r j m H) := by
  unfold IsSimplexAdmissible
  infer_instance

/-- The finite Turán density `d_{r,j}(m)`: maximum density of an `r`-admissible `j`-uniform
family on `Fin m`. -/
def turanDensityFinite (r j m : ℕ) : ℚ :=
  ((((Finset.univ.filter (fun H : Finset (Finset (Fin m)) =>
    IsSimplexAdmissible r j m H)).sup Finset.card : ℕ) : ℚ) / (Nat.choose m j : ℚ))

/-- The prime-free rational Taylor coefficients `c_{r,j}` of equation (1):
`c_{r,0} = c_{r,1} = 1`, and `c_{r,j} = d_{r,j}(j^3)` for `j ≥ 2` (proved equal to
`deg(I_{r,j}) / C(j^3, j)` in `Erdos538.SimplexTuran`). -/
def cCoeff (r j : ℕ) : ℚ :=
  if j ≤ 1 then 1 else turanDensityFinite r j (j ^ 3)

/-- The entire function `F_r(z) = ∑_{j=0}^∞ c_{r,j} z^j / j!` (equation 1). -/
noncomputable def entireF (r : ℕ) (z : ℝ) : ℝ :=
  ∑' j : ℕ, (cCoeff r j : ℝ) * z ^ j / (Nat.factorial j : ℝ)

/-- The explicit prime-free asymptotic equivalent `F_r(log log N)` for `Erdos538.erdos_538`
(Theorem 1, equations 1–2). -/
noncomputable def erdos_538.answer (r N : ℕ) : ℝ :=
  entireF r (Real.log (Real.log (N : ℝ)))

end Erdos538
