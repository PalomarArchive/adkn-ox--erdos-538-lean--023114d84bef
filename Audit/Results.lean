module

import Solution

/-!
The answer in the arithmetic formulation must unfold to the specified
exponential series. Each result must use only Lean's three standard axioms.
-/

open Filter Asymptotics Erdos538
open scoped Topology

example (r : ℕ) (u : ℝ) :
    Results.truncated r u = Revision.Allowed.polynomialCut r u := rfl

example : ∀ r : ℕ, 2 ≤ r → maxMass r ~[atTop]
    (fun N => ∑' j : ℕ, (cCoeff r j : ℝ) *
      (Real.log (Real.log (N : ℝ))) ^ j / (Nat.factorial j : ℝ)) :=
  Results.asymptotic

example {r : ℕ} (hr : 2 ≤ r) :
    (∃ C : ℝ, 0 < C ∧ maxMass r ~[atTop]
      (fun N => C * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) ↔
    (∃ C : ℝ, Tendsto (fun j : ℕ => (j : ℝ) * (cCoeff r j : ℝ)) atTop (𝓝 C)) :=
  Results.existence_iff hr

/-- info: 'Erdos538.Results.asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.Results.asymptotic
/-- info: 'Erdos538.Results.uniform_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.Results.uniform_estimate
/-- info: 'Erdos538.Results.finite_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.Results.finite_estimate
/-- info: 'Erdos538.Results.restricted_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.Results.restricted_primes
/-- info: 'Erdos538.Results.growing_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.Results.growing_multiplicity
/-- info: 'Erdos538.Results.extremal_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.Results.extremal_limits
/-- info: 'Erdos538.Results.constant_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.Results.constant_iff
/-- info: 'Erdos538.Results.existence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.Results.existence_iff
