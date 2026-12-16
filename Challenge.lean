module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup

/-
Arithmetic definitions and problem statement from the Formal Conjectures Authors
(Apache-2.0). Finite coefficient definitions adapted from Christopher Hamilton
(MIT). The answer, additional statements and presentation follow preprint v2.
See README.md and licenses/ for the sources and notices.
-/

/-!
# Maximal reciprocal sums with restricted prime multiples

For each positive integer m, count the representations m = pa with p prime
and a in a chosen subset of [1,N]. The restriction applies even for m > N.
The comparison function is defined entirely by finite families of sets.

Theorems 1, 2 and 5 of preprint v2, DOI 10.5281/zenodo.25267794.
-/

@[expose] public section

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

/-! ## Finite extremal problem -/

/-- A family `H` of `j`-subsets of `Fin m` is `r`-admissible if every `(j + 1)`-subset of `Fin m`
contains at most `r` members of `H`. -/
def IsSimplexAdmissible (r j m : ℕ) (H : Finset (Finset (Fin m))) : Prop :=
  (∀ e ∈ H, e.card = j) ∧ ∀ T : Finset (Fin m), T.card = j + 1 →
    (H.filter (fun e => e ⊆ T)).card ≤ r

instance (r j m : ℕ) (H : Finset (Finset (Fin m))) : Decidable (IsSimplexAdmissible r j m H) := by
  unfold IsSimplexAdmissible
  infer_instance

/-- The finite Turán density `d_{r,j}(m)`: for m ≥ j, the maximum density of an `r`-admissible `j`-uniform
family on `Fin m`. -/
def turanDensityFinite (r j m : ℕ) : ℚ :=
  ((((Finset.univ.filter (fun H : Finset (Finset (Fin m)) =>
    IsSimplexAdmissible r j m H)).sup Finset.card : ℕ) : ℚ) / (Nat.choose m j : ℚ))

/-- The coefficient of order j, obtained on j³ vertices for j ≥ 2. -/
def cCoeff (r j : ℕ) : ℚ :=
  if j ≤ 1 then 1 else turanDensityFinite r j (j ^ 3)

/-- The entire function `F_r(z) = ∑_{j=0}^∞ c_{r,j} z^j / j!`. -/
noncomputable def entireF (r : ℕ) (z : ℝ) : ℝ :=
  ∑' j : ℕ, (cCoeff r j : ℝ) * z ^ j / (Nat.factorial j : ℝ)

/-- The proposed equivalent evaluated at the iterated natural logarithm. -/
noncomputable def erdos_538.answer (r N : ℕ) : ℝ :=
  entireF r (Real.log (Real.log (N : ℝ)))

noncomputable section
open Real Finset
open scoped Topology

/-- The harmonic sum from 1 to N. -/
def harmonicReal (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ)

/-- The infimum of the finite densities over all ground sets of size at least j. -/
def turanLim (r j : ℕ) : ℝ :=
  ⨅ m : {m : ℕ // j ≤ m}, (turanDensityFinite r j m : ℝ)

namespace Revision

/-- The parameter L = log log N. -/
def scale (N : ℕ) : ℝ := log (log N)

/-- The normalized reciprocal maximum Q_N. -/
def normalizedMass (r N : ℕ) : ℝ := scale N * maxMass r N / log N

/-- The limiting density multiplied by the uniformity j. -/
def normalizedDensity (r j : ℕ) : ℝ := (j : ℝ) * turanLim r j

/-- The finite coefficient multiplied by j. -/
def normalizedCoeff (r j : ℕ) : ℝ := (j : ℝ) * (cCoeff r j : ℝ)

/-- The factor min(1,r/t) for positive t. -/
def capScale (r : ℕ) (t : ℝ) := min 1 ((r : ℝ) / t)

namespace Allowed
open scoped Classical

/-- The representations for which the prime belongs to P. -/
def reps (P : Set ℕ) (A : Finset ℕ) (m : ℕ) :=
  (representations A m).filter (fun x => x.1 ∈ P)

/-- Admissibility with the restriction imposed only on primes in P. -/
def feasible (P : Set ℕ) (r N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ ∀ m : ℕ, (reps P A m).card ≤ r

/-- Maximum reciprocal sum for the restricted problem. -/
def mass (P : Set ℕ) (r N : ℕ) : ℝ :=
  sSup ((fun A => (reciprocalMass A : ℝ)) '' {A : Finset ℕ | feasible P r N A})

/-- The primes up to N in P. Composite elements of P play no role. -/
def primes (P : Set ℕ) (N : ℕ) := (Icc 1 N).filter (fun p => p.Prime ∧ p ∈ P)

/-- The sum of the reciprocals of those primes. -/
def intensity (P : Set ℕ) (N : ℕ) := ∑ p ∈ primes P N, (1 : ℝ) / p

/-- The relative error scale for large t. -/
def eta (t : ℝ) := (1 + log (log t)) / √t

end Allowed
end Revision
end
end Erdos538

namespace Erdos538.Results

open Filter Real Asymptotics Revision Revision.Allowed
open scoped Topology

/-! ## Theorem 1 -/

/-- The series through order floor(2u), inclusive. -/
noncomputable def truncated (r : ℕ) (u : ℝ) :=
  ∑ j ∈ Finset.range (⌊2 * u⌋₊ + 1), (cCoeff r j : ℝ) * u ^ j / (j.factorial : ℝ)

/-- The fixed-multiplicity formulation of Erdős problem 538. -/
theorem asymptotic : ∀ r : ℕ, 2 ≤ r → maxMass r ~[atTop] erdos_538.answer r := by
  sorry

/-- One error bound works for every multiplicity, and its relative scale tends to zero. -/
theorem uniform_estimate :
    Tendsto eta atTop (𝓝 0) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
      |maxMass r N - erdos_538.answer r N| ≤
        K * eta (scale N) * erdos_538.answer r N := by
  sorry

/-- The same uniform estimate with the sum stopped at floor(2 log log N). -/
theorem finite_estimate :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
      |maxMass r N - truncated r (scale N)| ≤
        K * eta (scale N) * truncated r (scale N) := by
  sorry

/-! ## Theorem 2 -/

/-- The error is uniform in the allowed primes, the cutoff and the multiplicity. -/
theorem restricted_primes :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in atTop, ∀ (P : Set ℕ) (N r : ℕ),
      3 ≤ N → 2 ≤ r → intensity P N = t →
        |mass P r N / harmonicReal N - exp (-t) * entireF r t| ≤
          K * eta t * (exp (-t) * entireF r t) := by
  sorry

/-- As t tends to infinity, r / log t tending to infinity suffices for this simpler formula. -/
theorem growing_multiplicity (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℝ in atTop, ∀ (P : Set ℕ) (N r : ℕ),
      3 ≤ N → 2 ≤ r → intensity P N = t → B * log t ≤ r →
        |mass P r N - harmonicReal N * capScale r t| ≤
          ε * (harmonicReal N * capScale r t) := by
  sorry

/-! ## Theorem 5 -/

/-- For fixed r, both extremal limits agree for the three normalized sequences. -/
theorem extremal_limits {r : ℕ} (hr : 2 ≤ r) :
    (liminf (normalizedMass r) atTop = liminf (normalizedDensity r) atTop ∧
     limsup (normalizedMass r) atTop = limsup (normalizedDensity r) atTop) ∧
    (liminf (normalizedMass r) atTop = liminf (normalizedCoeff r) atTop ∧
     limsup (normalizedMass r) atTop = limsup (normalizedCoeff r) atTop) := by
  sorry

/-- A positive number C is the leading constant precisely when j times the coefficient tends to C. -/
theorem constant_iff {r : ℕ} (hr : 2 ≤ r) {C : ℝ} (hC : 0 < C) :
    maxMass r ~[atTop] (fun N => C * log (N : ℝ) / scale N) ↔
      Tendsto (normalizedCoeff r) atTop (𝓝 C) := by
  sorry

/-- Convergence alone suffices. Positivity of the limit follows from the proof. -/
theorem existence_iff {r : ℕ} (hr : 2 ≤ r) :
    (∃ C : ℝ, 0 < C ∧ maxMass r ~[atTop] (fun N => C * log (N : ℝ) / scale N)) ↔
    (∃ C : ℝ, Tendsto (normalizedCoeff r) atTop (𝓝 C)) := by
  sorry

end Erdos538.Results
