module

public import Erdos538.Companion

/-!
# Proofs of the asymptotic formula and the criterion for a leading constant

The arithmetic definitions are in Erdos538.Defs. The estimates and the
limit comparison are in Erdos538.Revision. The companion module deduces
the fixed-multiplicity equivalent from the uniform estimate.
-/

@[expose] public section

namespace Erdos538.Results

open Filter Real Asymptotics Revision Revision.Allowed
open scoped Topology

/-! ## Theorem 1 -/

/-- The series through order floor(2u), inclusive. -/
noncomputable def truncated (r : ℕ) (u : ℝ) :=
  ∑ j ∈ Finset.range (⌊2 * u⌋₊ + 1), (cCoeff r j : ℝ) * u ^ j / (j.factorial : ℝ)

/-- The fixed-multiplicity formulation of Erdős problem 538. -/
theorem asymptotic : ∀ r : ℕ, 2 ≤ r → maxMass r ~[atTop] erdos_538.answer r :=
  Revision.erdos_538_v12

/-- One error bound works for every multiplicity, and its relative scale tends to zero. -/
theorem uniform_estimate :
    Tendsto eta atTop (𝓝 0) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
      |maxMass r N - erdos_538.answer r N| ≤
        K * eta (scale N) * erdos_538.answer r N :=
  ⟨eta_zero, sharp_all_primes⟩

/-- The same uniform estimate with the sum stopped at floor(2 log log N). -/
theorem finite_estimate :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
      |maxMass r N - truncated r (scale N)| ≤
        K * eta (scale N) * truncated r (scale N) :=
  sharp_finite

/-! ## Theorem 2 -/

/-- The error is uniform in the allowed primes, the cutoff and the multiplicity. -/
theorem restricted_primes :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in atTop, ∀ (P : Set ℕ) (N r : ℕ),
      3 ≤ N → 2 ≤ r → intensity P N = t →
        |mass P r N / harmonicReal N - exp (-t) * entireF r t| ≤
          K * eta t * (exp (-t) * entireF r t) :=
  arbitrary_primes

/-- As t tends to infinity, r / log t tending to infinity suffices for this simpler formula. -/
theorem growing_multiplicity (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℝ in atTop, ∀ (P : Set ℕ) (N r : ℕ),
      3 ≤ N → 2 ≤ r → intensity P N = t → B * log t ≤ r →
        |mass P r N - harmonicReal N * capScale r t| ≤
          ε * (harmonicReal N * capScale r t) :=
  Growing.growing_caps ε hε

/-! ## Theorem 5 -/

/-- For fixed r, both extremal limits agree for the three normalized sequences. -/
theorem extremal_limits {r : ℕ} (hr : 2 ≤ r) :
    (liminf (normalizedMass r) atTop = liminf (normalizedDensity r) atTop ∧
     limsup (normalizedMass r) atTop = limsup (normalizedDensity r) atTop) ∧
    (liminf (normalizedMass r) atTop = liminf (normalizedCoeff r) atTop ∧
     limsup (normalizedMass r) atTop = limsup (normalizedCoeff r) atTop) :=
  extreme_limits hr

/-- A positive number C is the leading constant precisely when j times the coefficient tends to C. -/
theorem constant_iff {r : ℕ} (hr : 2 ≤ r) {C : ℝ} (hC : 0 < C) :
    maxMass r ~[atTop] (fun N => C * log (N : ℝ) / scale N) ↔
      Tendsto (normalizedCoeff r) atTop (𝓝 C) :=
  leading_constant_iff hr hC

/-- Convergence alone suffices. Positivity of the limit follows from the proof. -/
theorem existence_iff {r : ℕ} (hr : 2 ≤ r) :
    (∃ C : ℝ, 0 < C ∧ maxMass r ~[atTop] (fun N => C * log (N : ℝ) / scale N)) ↔
    (∃ C : ℝ, Tendsto (normalizedCoeff r) atTop (𝓝 C)) :=
  leading_constant_exists_iff hr

end Erdos538.Results
