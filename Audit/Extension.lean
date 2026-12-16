module

import Erdos538.Companion

/- External statements expand the scale, the two types of density and the
   finite cutoff. The guarded checks below reject extra axioms. -/

open Filter Asymptotics Real Erdos538 Erdos538.Revision
open scoped Topology

example : ∀ r : ℕ, 2 ≤ r →
    maxMass r ~[atTop] (fun N => entireF r (log (log (N : ℝ)))) := erdos_538

example : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
    |maxMass r N - entireF r (log (log N))| ≤
      C * (log (log (log N)) / √(log (log N))) * entireF r (log (log N)) :=
  erdos_538_improved

example {r : ℕ} (hr : 2 ≤ r) :
    (∃ C : ℝ, 0 < C ∧ maxMass r ~[atTop]
      (fun N => C * log (N : ℝ) / log (log N))) ↔
    (∃ C : ℝ, Tendsto (fun j : ℕ => (j : ℝ) * (cCoeff r j : ℝ)) atTop (𝓝 C)) :=
  leading_constant_exists_iff hr

example {r : ℕ} (hr : 2 ≤ r) (C : ℝ) :
    Tendsto (fun N : ℕ => log (log N) * maxMass r N / log N) atTop (𝓝 C) ↔
    Tendsto (fun j : ℕ => (j : ℝ) * (cCoeff r j : ℝ)) atTop (𝓝 C) :=
  leading_limit_iff hr C

example {r : ℕ} (hr : 2 ≤ r) :
    liminf (fun N : ℕ => log (log N) * maxMass r N / log N) atTop =
      liminf (fun j : ℕ => (j : ℝ) * turanLim r j) atTop ∧
    limsup (fun N : ℕ => log (log N) * maxMass r N / log N) atTop =
      limsup (fun j : ℕ => (j : ℝ) * turanLim r j) atTop :=
  (extreme_limits hr).1

example {r : ℕ} (hr : 2 ≤ r) :
    1/128 ≤ liminf (fun N : ℕ => log (log N) * maxMass r N / log N) atTop :=
  mass_liminf_pos hr

example {r : ℕ} (hr : 2 ≤ r) :
    (fun N : ℕ => entireF r (log (log N))) ~[atTop] (fun N : ℕ =>
      let k := ⌊log (log (N : ℝ))⌋₊
      log (N : ℝ) * ∑ j ∈ Finset.range (2*k+1),
        (turanDensityFinite r j (k^3) : ℝ) *
          (exp (-(k : ℝ)) * (k : ℝ)^j / (j.factorial : ℝ))) :=
  answers_equivalent hr

example {t v : ℝ} (ht : 0 < t) (hv : t/2 ≤ v) (r h : ℕ) :
    |smoothedTuranShift r h v - smoothedTuran r t| ≤
      8 * min 1 ((r : ℝ) / t) * ((|v-t| + h) / √t) + 2 * exp (-t/16) :=
  poisson_stability ht hv r h

/-- info: 'IsotropicKernel.exists_balanced_linear_density_capTwo_palette' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IsotropicKernel.exists_balanced_linear_density_capTwo_palette
/-- info: 'Erdos538.Revision.extreme_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.extreme_limits
/-- info: 'Erdos538.Revision.leading_limit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.leading_limit_iff
/-- info: 'Erdos538.Revision.leading_constant_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.leading_constant_iff
/-- info: 'Erdos538.Revision.mass_liminf_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.mass_liminf_pos
/-- info: 'Erdos538.Revision.leading_constant_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.leading_constant_exists_iff
/-- info: 'Erdos538.Revision.finite_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.finite_comparison
/-- info: 'Erdos538.Revision.finite_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.finite_bounds
/-- info: 'Erdos538.Revision.answers_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.answers_equivalent
/-- info: 'Erdos538.Revision.finite_answer_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.finite_answer_correct
/-- info: 'Erdos538.Revision.poisson_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.poisson_stability
/-- info: 'Erdos538.Revision.cap_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.cap_density
/-- info: 'Erdos538.Revision.relative_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.relative_stability
/-- info: 'Erdos538.Revision.rate_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.rate_zero
/-- info: 'Erdos538.Revision.erdos_538_improved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.erdos_538_improved


open Erdos538.Revision.Allowed
open scoped Classical

example : ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
    |maxMass r N - entireF r (log (log N))| ≤
      K * ((1+log (log (log (log N)))) / √(log (log N))) * entireF r (log (log N)) :=
  sharp_all_primes

example : ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
    let t := log (log (N:ℝ))
    let A := ∑ j ∈ Finset.range (⌊2*t⌋₊+1), (cCoeff r j:ℝ)*t^j/(j.factorial:ℝ)
    |maxMass r N - A| ≤ K * ((1 + log (log t))/√t) * A :=
  sharp_finite

example : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in atTop,
    ∀ (P : Set ℕ) (N r : ℕ), 3 ≤ N → 2 ≤ r →
      (∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ∈ P), (1:ℝ)/p) = t →
      |mass P r N / harmonicReal N - exp (-t) * entireF r t| ≤
        K * ((1 + log (log t))/√t) * (exp (-t) * entireF r t) :=
  arbitrary_primes

example (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (P : Set ℕ) (N r : ℕ), 3 ≤ N → 2 ≤ r → intensity P N = t →
        B * log t ≤ (r:ℝ) →
          |mass P r N - harmonicReal N * min 1 ((r:ℝ)/t)| ≤
            ε * (harmonicReal N * min 1 ((r:ℝ)/t)) :=
  Growing.growing_caps ε hε

example {r : ℕ} (hr : 2 ≤ r) :
    (r:ℝ)/768 ≤ liminf (fun N : ℕ => log (log N) * maxMass r N / log N) atTop ∧
    limsup (fun N : ℕ => log (log N) * maxMass r N / log N) atTop ≤ (r:ℝ)-1 :=
  ⟨Codegree.lower_mass hr,Codegree.upper_mass hr⟩

example {G : Type} [AddCommGroup G] [Fintype G] {C : ℝ} (hc : 0 < C)
    (h : CharacterEstimate G C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ), 1 ≤ q →
      log (2*(q:ℝ)) ≤ exp (scale N ^2) →
      ∀ χ : (ZMod q)ˣ →* Multiplicative G, Function.Surjective χ →
      ∀ (S : Finset G), S.Nonempty → ∀ r : ℕ, 2 ≤ r →
        let β := (S.card:ℝ)/Fintype.card G
        let A := (log (N:ℝ))^(1-β) * entireF r (β*scale N)
        |mass (select (residue χ) S) r N - A| ≤ B * (log (scale N)/√(scale N)) * A :=
  prime_classes hc h

/-- info: 'Erdos538.Revision.palette_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.palette_density
/-- info: 'Erdos538.Revision.density_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.density_floor
/-- info: 'Erdos538.Revision.amplified_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.amplified_density
/-- info: 'Erdos538.Revision.average_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.average_cap
/-- info: 'Erdos538.Revision.Allowed.mass_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.mass_univ
/-- info: 'Erdos538.Revision.Allowed.occurrence_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.occurrence_lower
/-- info: 'Erdos538.Revision.Allowed.one_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.one_prime
/-- info: 'Erdos538.Revision.Allowed.switch_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.switch_all
/-- info: 'Erdos538.Revision.Allowed.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.lower_bound
/-- info: 'Erdos538.Revision.Allowed.Window.conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.Window.conditional
/-- info: 'Erdos538.Revision.Allowed.stopped_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.stopped_bound
/-- info: 'Erdos538.Revision.Allowed.survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.survival
/-- info: 'Erdos538.Revision.Allowed.band_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.band_mass
/-- info: 'Erdos538.Revision.Allowed.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.upper_bound
/-- info: 'Erdos538.Revision.Allowed.eta_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.eta_zero
/-- info: 'Erdos538.Revision.Allowed.arbitrary_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.arbitrary_primes
/-- info: 'Erdos538.Revision.Allowed.translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.translate
/-- info: 'Erdos538.Revision.Allowed.sharp_all_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.sharp_all_primes
/-- info: 'Erdos538.Revision.Allowed.sharp_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.sharp_finite
/-- info: 'Erdos538.Revision.Allowed.density_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.density_transfer
/-- info: 'Erdos538.Revision.Allowed.abel_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.abel_bound
/-- info: 'Erdos538.Revision.Allowed.class_intensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.class_intensity
/-- info: 'Erdos538.Revision.Allowed.fourier_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.fourier_identity
/-- info: 'Erdos538.Revision.Allowed.prime_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Allowed.prime_classes
/-- info: 'Erdos538.Revision.Growing.density_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Growing.density_low
/-- info: 'Erdos538.Revision.Growing.growing_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Growing.growing_caps
/-- info: 'Erdos538.Revision.Dense.sharp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Dense.sharp_bound
/-- info: 'Erdos538.Revision.Codegree.upper_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Codegree.upper_density
/-- info: 'Erdos538.Revision.Codegree.lower_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Codegree.lower_mass
/-- info: 'Erdos538.Revision.Codegree.upper_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Codegree.upper_mass
/-- info: 'Erdos538.Revision.Codegree.lower_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Codegree.lower_transfer


example : ∀ r : ℕ, 2 ≤ r → maxMass r ~[atTop] erdos_538.answer r := erdos_538_v12
example (r : ℕ) : AnalyticOnNhd ℂ (complexF r) Set.univ := entire_complexF r
example : cCoeff 2 2 = 4/7 := Dense.coeff_two

/-- info: 'Erdos538.Revision.erdos_538_v12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.erdos_538_v12
/-- info: 'Erdos538.Revision.entire_complexF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.entire_complexF
/-- info: 'Erdos538.Revision.complexF_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.complexF_real
/-- info: 'Erdos538.Revision.profile_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.profile_comparison
/-- info: 'Erdos538.Revision.Dense.coeff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Dense.coeff_two
/-- info: 'Erdos538.Revision.Codegree.endpoints_of_density_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Erdos538.Revision.Codegree.endpoints_of_density_inputs
