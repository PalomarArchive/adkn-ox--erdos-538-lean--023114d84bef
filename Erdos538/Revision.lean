module

public import Erdos538

@[expose] public section


set_option Elab.async false

/-!
# Uniform estimates, restricted primes and the leading constant

This extension adapts the harmonic transfer of Christopher Hamilton and
the finite construction formalized by Will Blair. The original source
sections are identified below. See README.md and the notices in licenses/.
-/

/-!
# The normalized mass and the two extremal limits (Theorem 5)

These arguments use the all-prime equivalent and the two Poisson tails from
Christopher Hamilton's formalization. They do not assume convergence of the
Turán densities multiplied by the uniformity.
-/

namespace Erdos538.Revision

open Filter Real Asymptotics
open scoped Topology
noncomputable section

def scale (N : ℕ) : ℝ := log (log N)
def normalizedMass (r N : ℕ) : ℝ := scale N * maxMass r N / log N
def normalizedDensity (r j : ℕ) : ℝ := (j : ℝ) * turanLim r j
def normalizedCoeff (r j : ℕ) : ℝ := (j : ℝ) * (cCoeff r j : ℝ)
def normalizedAverage (r N : ℕ) : ℝ := scale N * smoothedTuran r (scale N)

theorem scale_atTop : Tendsto scale atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem normalizedDensity_nonneg (r j : ℕ) : 0 ≤ normalizedDensity r j :=
  mul_nonneg (Nat.cast_nonneg _) (turanLim_nonneg ..)

theorem normalizedDensity_le (r j : ℕ) : normalizedDensity r j ≤ r := by
  by_cases hj : 1 ≤ j
  · have h := (le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mp
      (turanLim_le_div (r := r) hj)
    unfold normalizedDensity
    nlinarith only [h, turanLim_nonneg r j]
  · have : j = 0 := by omega
    simp [normalizedDensity, this]

/-- Every sufficiently late term of f is squeezed, up to arbitrary error,
between two arbitrarily late terms of g. The two indices may differ. -/
def Enclosed (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∀ᶠ n in atTop,
    (∃ i ≥ k, f n ≤ g i + ε) ∧ (∃ j ≥ k, g j ≤ f n + ε)

def TwoSided (f : ℕ → ℝ) : Prop :=
  atTop.IsBoundedUnder (· ≤ ·) f ∧ atTop.IsBoundedUnder (· ≥ ·) f

theorem Enclosed.trans {f g h : ℕ → ℝ} (a : Enclosed f g) (b : Enclosed g h) :
    Enclosed f h := by
  intro ε hε k
  obtain ⟨m, hm⟩ := eventually_atTop.1 (b (ε/2) (by linarith) k)
  filter_upwards [a (ε/2) (by linarith) m] with n hn
  obtain ⟨⟨i, hi, hui⟩, j, hj, hlj⟩ := hn
  obtain ⟨u, hu, hgu⟩ := (hm i hi).1
  obtain ⟨v, hv, hgv⟩ := (hm j hj).2
  exact ⟨⟨u, hu, by linarith⟩, ⟨v, hv, by linarith⟩⟩

theorem Enclosed.bounded {f g : ℕ → ℝ} (h : Enclosed f g) (hg : TwoSided g) :
    TwoSided f := by
  rcases hg with ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
  change ∀ᶠ n in atTop, g n ≤ b at hb
  change ∀ᶠ n in atTop, a ≤ g n at ha
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hb.and ha)
  have he := h 1 zero_lt_one k
  constructor
  · refine ⟨b + 1, ?_⟩
    change ∀ᶠ n in atTop, f n ≤ b + 1
    filter_upwards [he] with n hn
    obtain ⟨i, hi, hu⟩ := hn.1
    exact hu.trans (add_le_add_left (hk i hi).1 _)
  · refine ⟨a - 1, ?_⟩
    change ∀ᶠ n in atTop, a - 1 ≤ f n
    filter_upwards [he] with n hn
    obtain ⟨i, hi, hu⟩ := hn.2
    linarith [(hk i hi).2]

theorem Enclosed.ends {f g : ℕ → ℝ} (h : Enclosed f g) (hg : TwoSided g) :
    limsup f atTop ≤ limsup g atTop ∧ liminf g atTop ≤ liminf f atTop := by
  have hf := h.bounded hg
  constructor
  · refine (limsup_le_iff hf.2.isCoboundedUnder_le hf.1).2 ?_
    intro y hy
    obtain ⟨x, hx, hxy⟩ := exists_between hy
    obtain ⟨k, hk⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hx hg.1)
    filter_upwards [h (y-x) (by linarith) k] with n hn
    obtain ⟨i, hi, hu⟩ := hn.1
    linarith [hk i hi]
  · refine (le_liminf_iff hf.1.isCoboundedUnder_ge hf.2).2 ?_
    intro y hy
    obtain ⟨x, hx, hxy⟩ := exists_between hy
    obtain ⟨k, hk⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hxy hg.2)
    filter_upwards [h (x-y) (by linarith) k] with n hn
    obtain ⟨i, hi, hu⟩ := hn.2
    linarith [hk i hi]

theorem enclosed_of_close {f g : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |f n - g n| ≤ ε) :
    Enclosed f g ∧ Enclosed g f := by
  constructor <;> intro ε hε k <;>
    filter_upwards [h ε hε, eventually_ge_atTop k] with n hn hnk <;>
    obtain ⟨hp, hm⟩ := abs_le.mp hn <;>
    exact ⟨⟨n, hnk, by linarith⟩, ⟨n, hnk, by linarith⟩⟩

theorem enclosed_of_equiv {f g : ℕ → ℝ} (h : f ~[atTop] g) (hg : TwoSided g) :
    Enclosed f g ∧ Enclosed g f := by
  obtain ⟨b, hb⟩ := hg.1
  obtain ⟨a, ha⟩ := hg.2
  change ∀ᶠ n in atTop, g n ≤ b at hb
  change ∀ᶠ n in atTop, a ≤ g n at ha
  apply enclosed_of_close
  intro ε hε
  let D := |a| + |b| + 1
  have hd : 0 < D := by unfold D; positivity
  filter_upwards [ha, hb, h.isLittleO.bound (div_pos hε hd)] with n hn hm ht
  simp only [Pi.sub_apply, Real.norm_eq_abs] at ht
  have hh : |g n| ≤ D := by
    unfold D
    rw [abs_le]
    constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  exact ht.trans ((mul_le_mul_of_nonneg_left hh (div_pos hε hd).le).trans_eq
    (div_mul_cancel₀ _ hd.ne'))

theorem density_bounded (r : ℕ) : TwoSided (normalizedDensity r) :=
  ⟨⟨r, by change ∀ᶠ j in atTop, normalizedDensity r j ≤ r; exact Eventually.of_forall (normalizedDensity_le r)⟩,
   ⟨0, by change ∀ᶠ j in atTop, 0 ≤ normalizedDensity r j; exact Eventually.of_forall (normalizedDensity_nonneg r)⟩⟩

theorem coeff_equiv {r : ℕ} (hr : 2 ≤ r) :
    normalizedCoeff r ~[atTop] normalizedDensity r := by
  have he : (fun j => (cCoeff r j : ℝ)) ~[atTop] turanLim r := by
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/ε)] with j hj hjε
    have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have hj0 : (0 : ℝ) < j := by linarith
    have hc : (Nat.choose j 2 : ℝ) ≤ (j : ℝ)^2 := by exact_mod_cast Nat.choose_le_pow j 2
    have ha : (Nat.choose j 2 : ℝ) / (j : ℝ)^3 ≤ 1 / j := by
      field_simp
      nlinarith
    have hb : 1/(j : ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hj2
    have hs := cCoeff_mul_le_turanLim hr hj
    have hn := cCoeff_nonneg r j
    have hc' : (cCoeff r j : ℝ) - turanLim r j ≤ (cCoeff r j : ℝ) * (1/j) := by
      linarith [mul_le_mul_of_nonneg_left ha hn]
    have hm : (cCoeff r j : ℝ) ≤ 2 * turanLim r j := by
      linarith [mul_le_mul_of_nonneg_left hb hn]
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (turanLim_nonneg r j),
      abs_of_nonneg (sub_nonneg.mpr (turanLim_le_cCoeff hr j))]
    have hεj : 2/(j : ℝ) ≤ ε := (div_le_iff₀ hj0).2 (by
      linarith [(div_le_iff₀ hε).1 hjε])
    calc
      _ ≤ _ := hc'
      _ ≤ (2 * turanLim r j) * (1 / j) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (2 / j : ℝ) * turanLim r j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hεj (turanLim_nonneg r j)
  exact (IsEquivalent.refl (u := fun j : ℕ => (j : ℝ)) (l := atTop)).mul he

theorem entire_equiv_average {r : ℕ} (hr : 2 ≤ r) : (fun N => exp (-scale N) * entireF r (scale N)) ~[atTop]
      (fun N => smoothedTuran r (scale N)) := by
    obtain ⟨C, t₀, hC, ht₀, h⟩ := exp_neg_mul_entireF_approx
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [scale_atTop.eventually_ge_atTop t₀,
      scale_atTop.eventually_ge_atTop (C/ε)] with N hN hN'
    have hpos : 0 < scale N := by linarith
    have hl : C / scale N ≤ ε := (div_le_iff₀ hpos).2 (by
      linarith [(div_le_iff₀ hε).1 hN'])
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (smoothedTuran_nonneg r hpos.le)]
    exact (h _ hN r hr).trans (mul_le_mul_of_nonneg_right hl (smoothedTuran_nonneg r hpos.le))

theorem mass_equiv_average {r : ℕ} (hr : 2 ≤ r) :
    normalizedMass r ~[atTop] normalizedAverage r := by
  have he := entire_equiv_average hr
  have hm := (IsEquivalent.refl (u := fun N : ℕ => exp (-scale N)) (l := atTop)).mul
    (erdos_538 r hr)
  have hx := (IsEquivalent.refl (u := scale) (l := atTop)).mul (hm.trans he)
  apply IsEquivalent.trans _ hx
  apply EventuallyEq.isEquivalent
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hp := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  simp only [Pi.mul_apply, normalizedMass, scale, exp_neg, exp_log hp]
  ring

end
end Erdos538.Revision

namespace Erdos538.Revision
open Filter Real
open scoped Topology
noncomputable section

theorem prob_nonneg {t : ℝ} (ht : 0 ≤ t) (j : ℕ) : 0 ≤ poissonWeight t j := by
  unfold poissonWeight
  positivity

theorem prob_sum (t : ℝ) : HasSum (poissonWeight t) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp t).mul_left (exp (-t))
  rw [← exp_eq_exp_ℝ, ← exp_add, neg_add_cancel, exp_zero] at h
  simp only [← mul_div_assoc] at h
  exact h

theorem prob_cut {t : ℝ} (ht : 0 ≤ t) (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun j => if P j then poissonWeight t j else 0) := by
  apply (prob_sum t).summable.of_nonneg_of_le
  · intro j; split <;> simp [prob_nonneg ht]
  · intro j; split <;> simp [prob_nonneg ht]

theorem avg_sum (r : ℕ) (t : ℝ) :
    HasSum (fun j => turanLim r j * poissonWeight t j) (smoothedTuran r t) := by
  have h := (summable_turanLim_poisson r 0 t).hasSum.mul_left (exp (-t))
  unfold smoothedTuran
  convert h using 1
  funext j
  simp only [poissonWeight, Nat.add_zero]
  ring

/-- Move a comparison out of the expectation, paying for the exceptional tail. -/
theorem avg_upper {r j : ℕ} (hr : 2 ≤ r) {t w : ℝ}
    (hw : 0 < w) (hwt : w ≤ t / 2) (hj : (j : ℝ) ≤ t - w) :
    smoothedTuran r t ≤ turanLim r j + exp (-w^2 / (4*t)) := by
  have ht : 0 < t := by linarith
  let P (k : ℕ) := (k : ℝ) ≤ t - w
  have hs := (prob_sum t).mul_left (turanLim r j)
  rw [mul_one] at hs
  have hu := hs.add (prob_cut ht.le P).hasSum
  refine (hasSum_le ?_ (avg_sum r t) hu).trans (add_le_add_right
    ((poisson_lower_tail hw hwt).trans (exp_le_exp.2 ?_)) _)
  · intro k
    by_cases h : P k
    · simp only [h, ite_true]
      exact (mul_le_of_le_one_left (prob_nonneg ht.le k) (turanLim_le_one r k)).trans
        (le_add_of_nonneg_left (mul_nonneg (turanLim_nonneg ..) (prob_nonneg ht.le k)))
    · simp only [h, ite_false, add_zero]
      have h' : j ≤ k := by
        exact_mod_cast hj.trans (le_of_not_ge h)
      exact mul_le_mul_of_nonneg_right (turanLim_antitone hr h') (prob_nonneg ht.le k)
  · field_simp
    nlinarith

theorem avg_lower {r j : ℕ} (hr : 2 ≤ r) {t w : ℝ}
    (hw : 0 < w) (hwt : w ≤ t / 2) (hj : t + w ≤ (j : ℝ)) :
    turanLim r j ≤ smoothedTuran r t + exp (-w^2 / (4*t)) := by
  have ht : 0 < t := by linarith
  let P (k : ℕ) := t + w ≤ (k : ℝ)
  have hs := (prob_sum t).mul_left (turanLim r j)
  rw [mul_one] at hs
  have hu := (avg_sum r t).add (prob_cut ht.le P).hasSum
  refine (hasSum_le ?_ hs hu).trans (add_le_add_right (poisson_upper_tail hw hwt) _)
  intro k
  by_cases h : P k
  · simp only [h, ite_true]
    exact (mul_le_of_le_one_left (prob_nonneg ht.le k) (turanLim_le_one r j)).trans
      (le_add_of_nonneg_left (mul_nonneg (turanLim_nonneg ..) (prob_nonneg ht.le k)))
  · simp only [h, ite_false, add_zero]
    have h' : k ≤ j := by
      exact_mod_cast (le_of_not_ge h).trans hj
    exact mul_le_mul_of_nonneg_right (turanLim_antitone hr h') (prob_nonneg ht.le k)

private theorem comparison_cost {r j : ℕ} {t d : ℝ}
    (ht : 0 < t) (hd : 0 < d) (hd' : d ≤ 1/8)
    (hlo : (1-3*d)*t ≤ j) (hhi : (j : ℝ) ≤ (1+3*d)*t) :
    |t * turanLim r j - normalizedDensity r j| ≤ 6*d*r := by
  have hτ := turanLim_nonneg r j
  have hb : (t/2) * turanLim r j ≤ r := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hτ) (normalizedDensity_le r j)
    nlinarith
  unfold normalizedDensity
  rw [← sub_mul, abs_mul, abs_of_nonneg hτ]
  have ha : |t - j| ≤ 3*d*t := by rw [abs_le]; constructor <;> linarith
  calc
    _ ≤ 3*d*t * turanLim r j := mul_le_mul_of_nonneg_right ha hτ
    _ = 6*d*((t/2)*turanLim r j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-- Both one-sided comparisons hold on macroscopic intervals of layer indices. -/
theorem sandwich {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/8 ∧ ∀ᶠ N in atTop,
     (∀ j : ℕ, (1-3*d)*scale N ≤ j → (j : ℝ) ≤ (1-d)*scale N →
         normalizedAverage r N ≤ normalizedDensity r j + ε) ∧
     (∀ j : ℕ, (1+d)*scale N ≤ j → (j : ℝ) ≤ (1+3*d)*scale N →
         normalizedDensity r j ≤ normalizedAverage r N + ε) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let d : ℝ := min (1/8) (ε/(12*r))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/8 := min_le_left ..
  have hdε := (le_div_iff₀ (by positivity : 0 < 12*(r : ℝ))).1
    (show d ≤ ε/(12*r) from min_le_right ..)
  have he : Tendsto (fun t : ℝ => t * exp (-(d^2/4)*t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (d^2/4) (by positivity)
  refine ⟨d, hd, hd', ?_⟩
  filter_upwards [scale_atTop.eventually (eventually_gt_atTop 0),
    (he.comp scale_atTop).eventually (gt_mem_nhds (half_pos hε))] with N hN htail
  let t := scale N
  have ht : 0 < t := hN
  change t * exp (-(d^2/4)*t) < ε/2 at htail
  rw [show -(d^2/4)*t = -(d*t)^2/(4*t) by field_simp] at htail
  have hw : 0 < d*t := by positivity
  have hw' : d*t ≤ t/2 := by nlinarith
  constructor
  · intro j h1 h2
    change (1-3*d)*t ≤ (j : ℝ) at h1
    change (j : ℝ) ≤ (1-d)*t at h2
    have hu := mul_le_mul_of_nonneg_left (avg_upper (j := j) hr hw hw' (by linarith)) ht.le
    have hc := (abs_le.mp (comparison_cost (r := r) ht hd hd' h1 (by nlinarith))).2
    change t * smoothedTuran r t ≤ normalizedDensity r j + ε
    linarith only [hu, hc, htail, hdε]
  · intro j h1 h2
    change (1+d)*t ≤ (j : ℝ) at h1
    change (j : ℝ) ≤ (1+3*d)*t at h2
    have hl := mul_le_mul_of_nonneg_left (avg_lower (j := j) hr hw hw' (by linarith)) ht.le
    have hc := (abs_le.mp (comparison_cost (r := r) ht hd hd' (by nlinarith) h2)).1
    change normalizedDensity r j ≤ t * smoothedTuran r t + ε
    linarith only [hl, hc, htail, hdε]

end
end Erdos538.Revision

namespace Erdos538.Revision
open Filter Real Asymptotics
open scoped Topology
noncomputable section

/-- The arithmetic scale can be sampled to within one unit, arbitrarily late. -/
theorem exists_scale (k : ℕ) {x : ℝ} (hx : (k : ℝ) ≤ x) :
    ∃ n ≥ k, x ≤ scale n ∧ scale n ≤ x + 1 := by
  let n := ⌈exp (exp x)⌉₊
  have hn : exp (exp x) ≤ (n : ℝ) := Nat.le_ceil _
  have hn' : (n : ℝ) < exp (exp x) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hk : (k : ℝ) ≤ n := by linarith [add_one_le_exp x, add_one_le_exp (exp x)]
  have hl : exp x ≤ log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (exp_pos _) hn
  have hx0 : 1 ≤ exp x := Real.one_le_exp_iff.2 ((Nat.cast_nonneg k).trans hx)
  have he : ∀ a : ℝ, 1 ≤ exp a → exp a + 1 ≤ exp (a + 1) := by
    intro a ha
    rw [exp_add]
    nlinarith [add_one_le_exp 1]
  have hhi : (n : ℝ) ≤ exp (exp (x+1)) :=
    hn'.le.trans ((he (exp x) (Real.one_le_exp_iff.2 (exp_pos x).le)).trans
      (exp_le_exp.2 (he x hx0)))
  have hp := (exp_pos _).trans_le hn
  have hlog := (exp_pos _).trans_le hl
  refine ⟨n, by exact_mod_cast hk, ?_, ?_⟩
  · simpa only [scale, log_exp] using log_le_log (exp_pos _) hl
  · simpa only [scale, log_exp] using log_le_log hlog (log_le_log hp hhi)

theorem average_in_density {r : ℕ} (hr : 2 ≤ r) :
    Enclosed (normalizedAverage r) (normalizedDensity r) := by
  intro ε hε k
  obtain ⟨d,hd,hd',hs⟩ := sandwich hr hε
  filter_upwards [hs, scale_atTop.eventually_ge_atTop (2*(k : ℝ)+2),
    scale_atTop.eventually_ge_atTop (1/d)] with N hN h1 h2
  let t := scale N
  have ht : 2*(k : ℝ)+2 ≤ t := h1
  have ht0 : 0 < t := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdt : 1 ≤ t*d := (div_le_iff₀ hd).mp h2
  let i := ⌈(1-3*d)*t⌉₊
  let j := ⌈(1+d)*t⌉₊
  have hi : (1-3*d)*t ≤ i := Nat.le_ceil _
  have hj : (1+d)*t ≤ j := Nat.le_ceil _
  have hi' : (i : ℝ) < (1-3*d)*t + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) ht0.le)
  have hj' : (j : ℝ) < (1+d)*t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hik : (k : ℝ) ≤ i := by nlinarith
  have hjk : (k : ℝ) ≤ j := by nlinarith
  refine ⟨⟨i, by exact_mod_cast hik, hN.1 i hi ?_⟩, ⟨j, by exact_mod_cast hjk, hN.2 j hj ?_⟩⟩
  · change (i : ℝ) ≤ (1-d)*t
    linarith
  · change (j : ℝ) ≤ (1+3*d)*t
    linarith

theorem density_in_average {r : ℕ} (hr : 2 ≤ r) :
    Enclosed (normalizedDensity r) (normalizedAverage r) := by
  intro ε hε k
  obtain ⟨d,hd,hd',hs⟩ := sandwich hr hε
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hs.and (eventually_ge_atTop k))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*(m : ℝ)+2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4/d)] with j h1 h2
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hdj : 4 ≤ (j : ℝ) * d := (div_le_iff₀ hd).mp h2
  have hsmall : d * (j : ℝ) ≤ (j : ℝ)/8 := by nlinarith
  have ha : (m : ℝ) ≤ (1-2*d)*(j : ℝ) := by linarith
  have hb : (m : ℝ) ≤ (1+2*d)*(j : ℝ) := by linarith
  obtain ⟨a, hma, ha1, ha2⟩ := exists_scale m ha
  obtain ⟨b, hmb, hb1, hb2⟩ := exists_scale m hb
  obtain ⟨ha', hka⟩ := hm a hma
  obtain ⟨hb', hkb⟩ := hm b hmb
  have hd2 : 0 ≤ d^2 * (j : ℝ) := by positivity
  have hd3 := mul_le_mul_of_nonneg_left hsmall hd.le
  refine ⟨⟨a,hka,ha'.2 j ?_ ?_⟩, ⟨b,hkb,hb'.1 j ?_ ?_⟩⟩
  · have h := mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ 1+d)
    linarith only [h,hdj,hd2,hd']
  · have h := mul_le_mul_of_nonneg_left ha1 (by positivity : 0 ≤ 1+3*d)
    linarith only [h,hd3,hdj]
  · have h := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ 1-3*d by linarith)
    linarith only [h,hdj,hd2,hd]
  · have h := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ 1-d by linarith)
    linarith only [h,hd3,hdj]

theorem mass_density_comparison {r : ℕ} (hr : 2 ≤ r) :
    Enclosed (normalizedMass r) (normalizedDensity r) ∧
    Enclosed (normalizedDensity r) (normalizedMass r) := by
  have ha := average_in_density hr
  obtain ⟨h₁,h₂⟩ := enclosed_of_equiv (mass_equiv_average hr) (ha.bounded (density_bounded r))
  exact ⟨h₁.trans ha, (density_in_average hr).trans h₂⟩

theorem mass_coeff_comparison {r : ℕ} (hr : 2 ≤ r) :
    Enclosed (normalizedMass r) (normalizedCoeff r) ∧
    Enclosed (normalizedCoeff r) (normalizedMass r) := by
  obtain ⟨h₁,h₂⟩ := enclosed_of_equiv (coeff_equiv hr) (density_bounded r)
  obtain ⟨hf,hg⟩ := mass_density_comparison hr
  exact ⟨hf.trans h₂, h₁.trans hg⟩

theorem same_ends {f g : ℕ → ℝ} (h : Enclosed f g ∧ Enclosed g f) (hg : TwoSided g) :
    liminf f atTop = liminf g atTop ∧ limsup f atTop = limsup g atTop := by
  have a := h.1.ends hg
  have b := h.2.ends (h.1.bounded hg)
  exact ⟨le_antisymm b.2 a.2, le_antisymm a.1 b.1⟩

theorem coeff_bounded {r : ℕ} (hr : 2 ≤ r) : TwoSided (normalizedCoeff r) :=
  (enclosed_of_equiv (coeff_equiv hr) (density_bounded r)).1.bounded (density_bounded r)

/-- Equation (11) in v2. No convergence premise. -/
theorem extreme_limits {r : ℕ} (hr : 2 ≤ r) :
    (liminf (normalizedMass r) atTop = liminf (normalizedDensity r) atTop ∧
     limsup (normalizedMass r) atTop = limsup (normalizedDensity r) atTop) ∧
    (liminf (normalizedMass r) atTop = liminf (normalizedCoeff r) atTop ∧
     limsup (normalizedMass r) atTop = limsup (normalizedCoeff r) atTop) :=
  ⟨same_ends (mass_density_comparison hr) (density_bounded r),
   same_ends (mass_coeff_comparison hr) (coeff_bounded hr)⟩

theorem leading_limit_iff {r : ℕ} (hr : 2 ≤ r) (C : ℝ) :
    Tendsto (normalizedMass r) atTop (𝓝 C) ↔
    Tendsto (normalizedCoeff r) atTop (𝓝 C) := by
  have hc := coeff_bounded hr
  have hm := (mass_coeff_comparison hr).1.bounded hc
  obtain ⟨hi,hs⟩ := (extreme_limits hr).2
  constructor
  · intro h
    exact tendsto_of_liminf_eq_limsup (hi.symm.trans h.liminf_eq)
      (hs.symm.trans h.limsup_eq) hc.1 hc.2
  · intro h
    exact tendsto_of_liminf_eq_limsup (hi.trans h.liminf_eq)
      (hs.trans h.limsup_eq) hm.1 hm.2


/-- Leading constant formulation at every specified positive value. -/
theorem leading_constant_iff {r : ℕ} (hr : 2 ≤ r) {C : ℝ} (hC : 0 < C) :
    maxMass r ~[atTop] (fun N => C * log (N : ℝ) / scale N) ↔
      Tendsto (normalizedCoeff r) atTop (𝓝 C) := by
  rw [← leading_limit_iff hr C, ← isEquivalent_const_iff_tendsto hC.ne']
  have he := (scale_atTop.eventually (eventually_gt_atTop 0)).and
    (eventually_ge_atTop (2 : ℕ))
  constructor
  · intro h
    have hu := (IsEquivalent.refl (u := fun N => scale N / log (N : ℝ))
      (l := atTop)).mul h
    refine IsEquivalent.trans (EventuallyEq.isEquivalent ?_)
      (hu.trans (EventuallyEq.isEquivalent ?_))
    · filter_upwards with n
      simp only [normalizedMass, Pi.mul_apply]
      ring
    · filter_upwards [he] with n hn
      have hl := log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n from hn.2))
      simp only [Pi.mul_apply, Function.const_apply]
      field_simp [hn.1.ne', hl.ne']
  · intro h
    have hu := h.mul (IsEquivalent.refl (u := fun N : ℕ => log (N : ℝ) / scale N)
      (l := atTop))
    refine IsEquivalent.trans (EventuallyEq.isEquivalent ?_)
      (hu.trans (EventuallyEq.isEquivalent ?_))
    · filter_upwards [he] with n hn
      have hl := log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n from hn.2))
      simp only [Pi.mul_apply, normalizedMass]
      field_simp [hn.1.ne', hl.ne']
    · filter_upwards with n
      simp only [Pi.mul_apply, Function.const_apply]
      ring

end
end Erdos538.Revision

/-!
# Poisson stability with a cap-dependent bound

We use the Hellinger affinity for a change of mean, and the second centered
moment for translation by one. This avoids differentiation of an infinite sum.
-/

namespace Erdos538.Revision
open Real Filter
noncomputable section

/-- A summable majorant for the difference between two atomic laws. -/
def Cost (p q : ℕ → ℝ) (D : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, ∃ d : ℝ, HasSum e d ∧ d ≤ D ∧ ∀ j, |p j - q j| ≤ e j

theorem Cost.test {p q : ℕ → ℝ} {D : ℝ} (h : Cost p q D) {f : ℕ → ℝ}
    {B a b : ℝ} (hB : 0 ≤ B) (hf : ∀ j, |f j| ≤ B)
    (ha : HasSum (fun j => f j * p j) a) (hb : HasSum (fun j => f j * q j) b) :
    |a - b| ≤ B * D := by
  obtain ⟨e,d,he,hd,hj⟩ := h
  have hh (j : ℕ) : |f j * p j - f j * q j| ≤ B * e j := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hf _) (hj _) (abs_nonneg _) hB
  have hu := mul_le_mul_of_nonneg_left hd hB
  rw [abs_le]
  exact ⟨(neg_le_neg hu).trans (hasSum_le (fun j => (abs_le.mp (hh j)).1)
    (he.mul_left B).neg (ha.sub hb)),
    (hasSum_le (fun j => (abs_le.mp (hh j)).2) (ha.sub hb) (he.mul_left B)).trans hu⟩

private theorem atomic_bound {u v w δ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (he : w^2 = u*v) (hδ : 0 < δ) :
    |u-v| ≤ ((u+v-2*w) + (δ^2/2)*(u+v))/δ := by
  have hw' : w = √u * √v := by
    rw [← sqrt_mul hu, ← he, sqrt_sq hw]
  have hh (s t : ℝ) : |s^2-t^2| * δ ≤
      s^2+t^2-2*(s*t) + (δ^2/2)*(s^2+t^2) := by
    rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, abs_le]
    constructor <;> linarith only [sq_nonneg (δ*(s-t)), sq_nonneg (2*(s-t)+δ*(s+t)),
      sq_nonneg (2*(s-t)-δ*(s+t))]
  rw [le_div_iff₀ hδ, hw']
  simpa only [sq_sqrt hu, sq_sqrt hv] using hh (√u) (√v)

/-- Changing the Poisson parameter costs at most twice the standardized change. -/
theorem mean_cost {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    Cost (poissonWeight v) (poissonWeight t) (2 * (|v-t|/√t)) := by
  by_cases he : v = t
  · subst v
    exact ⟨_, _, hasSum_zero, by simp, fun j => by simp⟩
  let δ := |v-t| / √t
  have hδ : 0 < δ := div_pos (abs_pos.2 (sub_ne_zero.2 he)) (sqrt_pos.2 ht)
  let a := √v * √t
  let z := -((√v-√t)^2)/2
  have hzt : z + (-a) = -(v+t)/2 := by
    dsimp [z, a]
    linarith [sq_sqrt ht.le, sq_sqrt hv.le]
  have ha : a^2 = v*t := by simp [a, mul_pow, sq_sqrt ht.le, sq_sqrt hv.le]
  have ha0 : 0 ≤ a := by unfold a; positivity
  have hp (j : ℕ) : (exp z * poissonWeight a j)^2 = poissonWeight v j * poissonWeight t j := by
    unfold poissonWeight
    rw [← mul_div_assoc, ← mul_assoc, ← exp_add, hzt, div_pow, mul_pow,
      ← exp_nat_mul, ← pow_mul, mul_comm j, pow_mul, ha, mul_pow]
    push_cast
    rw [show (2 : ℝ) * (-(v+t)/2) = -v + -t by ring, exp_add]
    ring
  have hd : (√v-√t)^2 ≤ δ^2 := by
    dsimp [δ]
    rw [div_pow, sq_abs, sq_sqrt ht.le, le_div_iff₀ ht]
    have heq : v-t = (√v-√t)*(√v+√t) := by linarith [sq_sqrt ht.le, sq_sqrt hv.le]
    rw [heq, mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_sqrt ht.le, sq_sqrt hv.le, mul_nonneg (sqrt_nonneg v) (sqrt_nonneg t)]) (sq_nonneg _)
  have h := (prob_sum v).add (prob_sum t)
  have hh := ((h.sub (((prob_sum a).mul_left (exp z)).mul_left 2)).add
    (h.mul_left (δ^2/2))).div_const δ
  refine ⟨_, _, hh, ?_, fun j => atomic_bound (prob_nonneg hv.le j)
    (prob_nonneg ht.le j) (mul_nonneg (exp_pos z).le (prob_nonneg ha0 j)) (hp j) hδ⟩
  change _ ≤ 2*δ
  rw [div_le_iff₀ hδ]
  have hz := add_one_le_exp z
  unfold z at hz
  linarith only [hz, hd]


theorem prob_succ (t : ℝ) (j : ℕ) :
    (↑(j+1 : ℕ) : ℝ) * poissonWeight t (j+1) = t * poissonWeight t j := by
  unfold poissonWeight
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h : (0 : ℝ) < ↑(j+1 : ℕ) := by positivity
  field_simp

theorem prob_variance (t : ℝ) :
    HasSum (fun j : ℕ => ((j : ℝ)-t)^2 * poissonWeight t j) t := by
  have h₁ : HasSum (fun j : ℕ => (j : ℝ) * poissonWeight t j) t := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, prob_succ,
      mul_one] using (prob_sum t).mul_left t
  have h₂ : HasSum (fun j : ℕ => ((j : ℝ)-1) * ((j : ℝ) * poissonWeight t j)) (t*t) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero,
      prob_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    simpa only [mul_left_comm t] using h₁.mul_left t
  convert (h₂.add (h₁.mul_left (1-2*t))).add ((prob_sum t).mul_left (t^2)) using 1
  · funext j
    ring
  · ring

def moved (v : ℝ) (j : ℕ) : ℝ := (j : ℝ) * poissonWeight v j / v

theorem shift_cost {v : ℝ} (hv : 0 < v) :
    Cost (moved v) (poissonWeight v) (1/√v) := by
  have h := ((prob_variance v).add ((prob_sum v).mul_left v)).div_const (2*v*√v)
  refine ⟨_, _, h, ?_, ?_⟩
  · field_simp
    linarith
  intro j
  have hp := prob_nonneg hv.le j
  change |(j : ℝ) * poissonWeight v j / v - poissonWeight v j| ≤
    (((j : ℝ)-v)^2 * poissonWeight v j + v * poissonWeight v j)/(2*v*√v)
  rw [abs_le]
  have hs := sq_sqrt hv.le
  have hh (a : ℝ) : -((a^2+v)) ≤ 2*a*√v ∧ 2*a*√v ≤ a^2+v := by
    constructor <;> linarith [sq_nonneg (a+√v), sq_nonneg (a-√v)]
  obtain ⟨hl,hu⟩ := hh ((j : ℝ)-v)
  constructor <;> field_simp <;>
    linarith only [mul_le_mul_of_nonneg_right hl hp, mul_le_mul_of_nonneg_right hu hp]

def testAvg (f : ℕ → ℝ) (h : ℕ) (v : ℝ) := ∑' j, f (j+h) * poissonWeight v j

theorem test_sum {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hf' : ∀ j, f j ≤ 1) (h : ℕ)
    {v : ℝ} (hv : 0 ≤ v) :
    HasSum (fun j => f (j+h) * poissonWeight v j) (testAvg f h v) :=
  ((prob_sum v).summable.of_nonneg_of_le
    (fun j => mul_nonneg (hf _) (prob_nonneg hv j))
    (fun j => mul_le_of_le_one_left (prob_nonneg hv j) (hf' _))).hasSum

theorem shift_bound {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, 0 ≤ f j) (hf' : ∀ j, f j ≤ 1) (hb : ∀ j, f j ≤ B)
    (h : ℕ) {v : ℝ} (hv : 0 < v) :
    |testAvg f h v - testAvg f 0 v| ≤ B * (h / √v) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hm : HasSum (fun j => f (j+h) * moved v j) (testAvg f (h+1) v) := by
      apply (hasSum_nat_add_iff' 1).mp
      simp only [Finset.sum_range_one, moved, Nat.cast_zero, zero_mul, zero_div,
        mul_zero, sub_zero, prob_succ, mul_div_cancel_left₀ _ hv.ne', Nat.add_right_comm _ 1 h,
        Nat.add_assoc]
      exact test_sum hf hf' _ hv.le
    have hu := (shift_cost hv).test hB (fun j => by
      rw [abs_of_nonneg (hf _)]; exact hb _) hm (test_sum hf hf' h hv.le)
    refine (abs_sub_le _ (testAvg f h v) _).trans ((add_le_add hu ih).trans_eq ?_)
    push_cast
    ring


def capScale (r : ℕ) (t : ℝ) := min 1 ((r : ℝ) / t)

def clipped (r : ℕ) (t : ℝ) (j : ℕ) := min (turanLim r j) (4 * capScale r t)

theorem clip_error {t v : ℝ} (ht : 0 < t) (hv : t/2 ≤ v) (r h : ℕ) :
    |smoothedTuranShift r h v - testAvg (clipped r t) h v| ≤ exp (-t/16) := by
  have hv' : 0 < v := by linarith
  have hB : 0 ≤ 4 * capScale r t := by unfold capScale; positivity
  have hf (j : ℕ) : 0 ≤ clipped r t j := le_min (turanLim_nonneg ..) hB
  have hle (j : ℕ) : clipped r t j ≤ turanLim r j := min_le_left ..
  have hf' (j : ℕ) : clipped r t j ≤ 1 := (hle j).trans (turanLim_le_one ..)
  have he (j : ℕ) (hj : t/4 ≤ (j : ℝ)) : clipped r t j = turanLim r j := by
    refine min_eq_left ?_
    unfold capScale
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    refine le_min (by linarith [turanLim_le_one r j]) ?_
    rw [← mul_div_assoc, le_div_iff₀ ht]
    have hn := mul_le_mul_of_nonneg_right hj (turanLim_nonneg r j)
    have hu := normalizedDensity_le r j
    unfold normalizedDensity at hu
    linarith
  have ha : HasSum (fun j => turanLim r (j+h) * poissonWeight v j)
      (smoothedTuranShift r h v) := by
    have hu := (summable_turanLim_poisson r h v).hasSum.mul_left (exp (-v))
    unfold smoothedTuranShift
    convert hu using 1
    funext j
    unfold poissonWeight
    ring
  have hb := test_sum hf hf' h hv'.le
  have hlo := hasSum_le (fun j => mul_le_mul_of_nonneg_right (hle (j+h))
    (prob_nonneg hv'.le j)) hb ha
  rw [abs_of_nonneg (sub_nonneg.2 hlo)]
  have hw : 0 < v/2 := by positivity
  refine (hasSum_le ?_ (ha.sub hb) (prob_cut hv'.le
    (fun j => (j : ℝ) ≤ v-v/2)).hasSum).trans
    ((poisson_lower_tail hw le_rfl).trans (exp_le_exp.2 ?_))
  · intro j
    split
    · exact (sub_le_self _ (mul_nonneg (hf _) (prob_nonneg hv'.le j))).trans
        (mul_le_of_le_one_left (prob_nonneg hv'.le j) (turanLim_le_one ..))
    · rename_i hj
      rw [he (j+h) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) h]), sub_self]
  · field_simp
    nlinarith

/-- v2, Lemma 4, with explicit constants. The upper bound on v
from the paper is unnecessary. -/
theorem poisson_stability {t v : ℝ} (ht : 0 < t) (hv : t/2 ≤ v) (r h : ℕ) :
    |smoothedTuranShift r h v - smoothedTuran r t| ≤
      8 * capScale r t * ((|v-t| + h) / √t) + 2 * exp (-t/16) := by
  have hv' : 0 < v := by linarith
  have hB : 0 ≤ 4 * capScale r t := by unfold capScale; positivity
  have hf (j : ℕ) : 0 ≤ clipped r t j := le_min (turanLim_nonneg ..) hB
  have hf' (j : ℕ) : clipped r t j ≤ 1 :=
    (min_le_left _ _).trans (turanLim_le_one ..)
  have hb (j : ℕ) : clipped r t j ≤ 4 * capScale r t := min_le_right ..
  have hg := (mean_cost ht hv').test hB (fun j => by
    rw [abs_of_nonneg (hf _)]; exact hb _) (test_sum hf hf' 0 hv'.le) (test_sum hf hf' 0 ht.le)
  have hs := shift_bound hB hf hf' hb h hv'
  have he : (h : ℝ) / √v ≤ 2 * ((h : ℝ)/√t) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (sqrt_pos.2 hv') (sqrt_pos.2 ht)]
    have hh : √t ≤ 2*√v := by nlinarith [sq_sqrt ht.le, sq_sqrt hv'.le, sqrt_nonneg v]
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) h)]
  have hx := hs.trans (mul_le_mul_of_nonneg_left he hB)
  have h₁ := clip_error ht hv r h
  have h₂ := clip_error ht (show t/2 ≤ t by linarith) r 0
  change |smoothedTuran r t - _| ≤ _ at h₂
  rw [add_div, abs_le]
  obtain ⟨a,b⟩ := abs_le.mp h₁
  obtain ⟨c,d⟩ := abs_le.mp h₂
  obtain ⟨e,f⟩ := abs_le.mp hg
  obtain ⟨g,i⟩ := abs_le.mp hx
  constructor <;> linarith only [a,b,c,d,e,f,g,i]

end
end Erdos538.Revision

/-!
# Finite fixed-ground-set profile

Uniform labeling lemmas below are adapted from Christopher Hamilton,
Erdos538/SimplexTuran.lean (MIT). Here the ground size may be chosen
independently of the uniformity.
-/

namespace Erdos538.Revision
open Finset Filter Real Asymptotics
open scoped Topology
noncomputable section

private theorem uniform_weight_mass {α : Type*} {j : ℕ} (E : Finset (Finset α))
    (hE : ∀ a ∈ E, a.card = j) (n : ℝ) :
    (j.factorial : ℝ) * (∑ e ∈ E, ∏ _x ∈ e, n⁻¹) = (j.factorial : ℝ) * E.card / n ^ j := by
  have h (e : Finset α) (he : e ∈ E) : (∏ _x ∈ e, n⁻¹) = (n ^ j)⁻¹ := by
    rw [prod_const, hE e he, inv_pow]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]

private theorem uniform_weight_sum (α : Type*) [Fintype α] (hn : 0 < Fintype.card α) :
    (∑ _x : α, (Fintype.card α : ℝ)⁻¹) = 1 := by
  rw [sum_const, nsmul_eq_mul, card_univ, mul_inv_cancel₀ (by exact_mod_cast hn.ne')]

private theorem one_sub_choose_div_le {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    1 - (j.choose 2 : ℝ) / n ≤ (n.descFactorial j : ℝ) / (n : ℝ) ^ j := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hprod (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ n) :
      1 - (∑ i ∈ s, (i : ℝ) / n) ≤ ∏ i ∈ s, (1 - (i : ℝ) / n) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha]
      have ha' : 0 ≤ 1 - (a : ℝ) / n :=
        sub_nonneg.mpr ((div_le_one hn').mpr (by exact_mod_cast hs a (mem_insert_self _ _)))
      have h := mul_le_mul_of_nonneg_left (ih fun i hi ↦ hs i (mem_insert_of_mem hi)) ha'
      have hcross := mul_nonneg (show 0 ≤ (a : ℝ) / n by positivity)
        (show 0 ≤ ∑ i ∈ s, (i : ℝ) / n from sum_nonneg fun i _ ↦ by positivity)
      nlinarith
  have h := hprod (range j) fun i hi ↦ (Nat.le_of_lt (mem_range.mp hi)).trans hj
  rw [← sum_div, ← Nat.cast_sum, sum_range_id, ← Nat.choose_two_right] at h
  refine h.trans_eq ?_
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    show (n : ℝ) ^ j = ∏ _i ∈ range j, (n : ℝ) by simp, ← prod_div_distrib]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_sub ((Nat.le_of_lt (mem_range.mp hi)).trans hj), sub_div, div_self hn'.ne']

theorem finite_comparison {r j n : ℕ} (hr : 2 ≤ r) (hn : 0 < n) (hjn : j ≤ n) :
    (turanDensityFinite r j n : ℝ) * (1 - (Nat.choose j 2 : ℝ) / n) ≤ turanLim r j := by
  by_cases hj : j = 0
  · subst j
    rw [turanLim_zero (by omega : 1 ≤ r)]
    simpa using turanDensityFinite_le_one r 0 n
  obtain ⟨H, hH, hc⟩ := exists_simplexAdmissible_attainer r j n
  have hw := weighted_simplex_sum_le_turanLim hr (by omega : 1 ≤ j) univ
    (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun _ _ ↦ by positivity)
    (by simpa using uniform_weight_sum (Fin n) (by simpa using hn)) H
    (fun e he ↦ ⟨subset_univ _, hH.1 e he⟩) (fun T _ ↦ hH.2 T)
  rw [uniform_weight_mass H hH.1, hc, ← mul_assoc, mul_right_comm, ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose, mul_comm (↑(n.descFactorial j) : ℝ), mul_div_assoc] at hw
  have h := mul_le_mul_of_nonneg_left (one_sub_choose_div_le hn hjn) (turanDensityFinite_nonneg r j n)
  exact h.trans hw

/-- The finite formula with a common ground of size k³ and cutoff 2k. -/
def finiteProfile (r k : ℕ) : ℝ :=
  ∑ j ∈ range (2*k+1), (turanDensityFinite r j (k^3) : ℝ) * poissonWeight k j

def finiteAnswer (r N : ℕ) : ℝ :=
  log (N : ℝ) * finiteProfile r ⌊scale N⌋₊

theorem finite_bounds {r k : ℕ} (hr : 2 ≤ r) (hk : 8 ≤ k) :
    smoothedTuran r k ≤ finiteProfile r k + exp (-(k : ℝ)/16) ∧
    finiteProfile r k * (1 - 4/(k : ℝ)) ≤ smoothedTuran r k := by
  have hk0 : 0 < (k : ℝ) := by positivity
  have hk' : (8 : ℝ) ≤ k := by exact_mod_cast hk
  let S := range (2*k+1)
  let a := fun j => (turanDensityFinite r j (k^3) : ℝ) * poissonWeight k j
  have ha : HasSum (fun j => if j ∈ S then a j else 0) (finiteProfile r k) := by
    rw [show finiteProfile r k = ∑ j ∈ S, (if j ∈ S then a j else 0) from
      sum_congr rfl fun j hj => (ite_eq_left hj).symm]
    exact hasSum_sum_of_ne_finset_zero (fun j hj => ite_eq_right hj)
  have hkn : 2*k ≤ k^3 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hjk (j : ℕ) (hj : j ∈ S) : j ≤ 2*k := Nat.le_of_lt_succ (mem_range.mp hj)
  constructor
  · have hw : 0 < (k : ℝ)/2 := by positivity
    have hs := ha.add (prob_cut hk0.le (fun j => (k : ℝ)+k/2 ≤ (j : ℝ))).hasSum
    refine (hasSum_le ?_ (avg_sum r k) hs).trans (add_le_add_right
      ((poisson_upper_tail hw le_rfl).trans (exp_le_exp.2 ?_)) _)
    · intro j
      by_cases hj : j ∈ S
      · simp only [hj, ite_true]
        refine (mul_le_mul_of_nonneg_right (turanLim_le_finite r j _ ((hjk j hj).trans hkn))
          (prob_nonneg hk0.le j)).trans (le_add_of_nonneg_right ?_)
        split <;> simp [prob_nonneg hk0.le]
      · have hk2 : 2*k < j := by simpa [S] using hj
        have hkh : (k : ℝ) + k/2 ≤ (j : ℝ) := by
          have h : 2*(k : ℝ) < j := by exact_mod_cast hk2
          linarith
        simp only [hj, ite_false, hkh, ite_true, zero_add]
        exact mul_le_of_le_one_left (prob_nonneg hk0.le j) (turanLim_le_one ..)
    · field_simp
      linarith
  · refine hasSum_le ?_ (ha.mul_right _) (avg_sum r k)
    intro j
    by_cases hj : j ∈ S
    · simp only [hj, ite_true, a]
      rw [mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ (prob_nonneg hk0.le j)
      have hh := finite_comparison hr (by positivity : 0 < k^3) ((hjk _ hj).trans hkn)
      refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1)
        (turanDensityFinite_nonneg ..)) hh
      have hhj : (j.choose 2 : ℝ) ≤ (2*(k : ℝ))^2 := by
        exact_mod_cast (Nat.choose_le_pow j 2).trans (Nat.pow_le_pow_left (hjk j hj) 2)
      rw [Nat.cast_pow]
      field_simp
      linarith
    · simp only [hj, ite_false, zero_mul]
      exact mul_nonneg (turanLim_nonneg ..) (prob_nonneg hk0.le j)


theorem finite_equiv_average {r : ℕ} (hr : 2 ≤ r) :
    finiteProfile r ~[atTop] (fun k : ℕ => smoothedTuran r k) := by
  obtain ⟨t₀,_,hlo⟩ := smoothedTuran_lower_bound
  have hex : Tendsto (fun t : ℝ => t^2 * exp (-(1/16)*t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/16) (by norm_num)
  apply IsLittleO.of_bound
  intro ε hε
  have ht : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (8 : ℕ), ht.eventually_ge_atTop t₀,
    ht.eventually_ge_atTop (8/ε), (hex.comp ht).eventually
      (gt_mem_nhds (show (0 : ℝ) < ε/16 by positivity))] with k hk ht₀ hkε htail
  obtain ⟨hl,hu⟩ := finite_bounds hr hk
  have hp : (0 : ℝ) < k := by positivity
  have hz := smoothedTuran_nonneg r hp.le
  have he : exp (-(k : ℝ)/16) ≤ ε * smoothedTuran r k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hlo _ ht₀ r hr) hε.le)
    change (k : ℝ)^2 * exp (-(1/16)*(k : ℝ)) < ε/16 at htail
    rw [show -(1/16)*(k : ℝ) = -((k : ℝ)/16) by ring] at htail
    field_simp
    linarith
  have hh : 4/(k : ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hp]
    linarith [show (8 : ℝ) ≤ k by exact_mod_cast hk]
  have hk' : 8/(k : ℝ) ≤ ε := (div_le_iff₀ hp).2 (by linarith [(div_le_iff₀ hε).1 hkε])
  have hf : 0 ≤ finiteProfile r k := sum_nonneg fun j _ =>
    mul_nonneg (turanDensityFinite_nonneg ..) (prob_nonneg hp.le j)
  have hc : finiteProfile r k ≤ 2 * smoothedTuran r k := by
    linarith [mul_le_mul_of_nonneg_left hh hf]
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hz, abs_le]
  constructor
  · linarith
  · have hq := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4/(k : ℝ))
    rw [show 8/(k : ℝ) = 2*(4/(k : ℝ)) by ring] at hk'
    linarith [mul_le_mul_of_nonneg_right hk' hz]

theorem floor_equiv_average {r : ℕ} (hr : 2 ≤ r) :
    (fun N => smoothedTuran r ⌊scale N⌋₊) ~[atTop] (fun N => smoothedTuran r (scale N)) := by
  obtain ⟨C,t₀,hC,ht₀,h⟩ := smoothedTuranShift_approx 1 0 zero_le_one le_rfl
  apply IsLittleO.of_bound
  intro ε hε
  have he := (deltaErr_tendsto_zero.comp scale_atTop).const_mul C
  rw [mul_zero] at he
  filter_upwards [scale_atTop.eventually_ge_atTop t₀, he.eventually (gt_mem_nhds hε),
    (tendsto_log_atTop.comp scale_atTop).eventually_ge_atTop 1] with N hN hδ hlog
  have hp : 0 ≤ scale N := by linarith
  have hh : |(⌊scale N⌋₊ : ℝ) - scale N| ≤ 1 * log (scale N) := by
    change 1 ≤ log (scale N) at hlog
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le hp, Nat.lt_floor_add_one (scale N)]
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (smoothedTuran_nonneg r hp)]
  exact (h _ hN _ hh 0 (by simp) r hr).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hδ) (smoothedTuran_nonneg r hp))

/-- Comparison of the two proposed answers, independent of maxMass. -/
theorem answers_equivalent {r : ℕ} (hr : 2 ≤ r) :
    erdos_538.answer r ~[atTop] finiteAnswer r := by
  have ht : Tendsto (fun N => ⌊scale N⌋₊) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [scale_atTop.eventually_ge_atTop (k : ℝ)] with N hN
    exact Nat.le_floor hN
  have ha := ((finite_equiv_average hr).comp_tendsto ht).trans (floor_equiv_average hr)
  have hb := (entire_equiv_average hr).trans ha.symm
  have hc := (IsEquivalent.refl (u := fun N : ℕ => log (N : ℝ)) (l := atTop)).mul hb
  refine IsEquivalent.trans (EventuallyEq.isEquivalent ?_) hc
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hp := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N from hN))
  simp only [Pi.mul_apply, erdos_538.answer, scale, exp_neg, exp_log hp]
  field_simp

theorem finite_answer_correct {r : ℕ} (hr : 2 ≤ r) :
    maxMass r ~[atTop] finiteAnswer r :=
  (erdos_538 r hr).trans (answers_equivalent hr)

end
end Erdos538.Revision

/-!
# Finite cap-two construction

Copyright (c) 2026 Will Blair. MIT, see licenses/LICENSE-BLAIR.
Adapted from williamjblair/lean-proofs, 4f915a323443bfb1709a6805a013812016dca88a,
starfleet/erdos-538/Research. Files are combined in dependency order and
ported to Lean 4.35.0.
-/

/- Research/IsotropicKernel.lean -/
section
namespace IsotropicKernel

open LinearMap

/-- Three distinct isotropic lines in a two-dimensional symmetric bilinear
space force the cross term of a basis to vanish.  This is the algebraic core
of the safe-kernel cap-two construction. -/
theorem cross_zero_of_three_isotropic
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hsym : B.IsSymm)
    (u v w : V) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (htwo : (2 : K) ≠ 0)
    (hu : B u u = 0) (hv : B v v = 0) (hw : B w w = 0)
    (hwcomb : w = a • u + b • v) :
    B u v = 0 := by
  have huv_sym : B v u = B u v := hsym.eq v u
  have hcalc : B (a • u + b • v) (a • u + b • v) = 0 := by
    simpa [hwcomb] using hw
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul] at hcalc
  rw [hu, hv, huv_sym] at hcalc
  have hprod : 2 * a * b * B u v = 0 := by
    linear_combination hcalc
  have hcoef : 2 * a * b ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero htwo ha) hb
  exact (mul_eq_zero.mp hprod).resolve_left hcoef

/-- In a two-generated space, three pairwise-distinct isotropic lines force a
symmetric bilinear form to vanish identically.  The nonzero coefficients say
that the third line differs from each of the two basis lines. -/
theorem total_zero_of_three_isotropic
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hsym : B.IsSymm)
    (u v w : V) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (htwo : (2 : K) ≠ 0)
    (hu : B u u = 0) (hv : B v v = 0) (hw : B w w = 0)
    (hwcomb : w = a • u + b • v)
    (hgen : ∀ x : V, ∃ r s : K, x = r • u + s • v) :
    ∀ x y : V, B x y = 0 := by
  have huv := cross_zero_of_three_isotropic B hsym u v w a b ha hb htwo
    hu hv hw hwcomb
  have hvu : B v u = 0 := by simpa [hsym.eq v u] using huv
  intro x y
  rcases hgen x with ⟨r, s, rfl⟩
  rcases hgen y with ⟨t, z, rfl⟩
  simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hu, hv, huv, hvu]

/-- Two vectors with complementary nonzero coordinates generate any vector
space of finrank two. -/
theorem generate_of_two_cross_coordinates
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq ι]
    (coord : ι → V →ₗ[K] K) (u v : V) (x y : ι) (_hxy : x ≠ y)
    (hu0 : coord x u = 0) (hv0 : coord y v = 0)
    (huy : coord y u ≠ 0) (hvx : coord x v ≠ 0)
    (hfin : Module.finrank K V = 2) :
    ∀ r : V, ∃ a b : K, r = a • u + b • v := by
  let pair : Fin 2 → V := ![u, v]
  have hli : LinearIndependent K pair := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have habx := congrArg (coord x) hab
    have haby := congrArg (coord y) hab
    simp [hu0] at habx
    simp [hv0] at haby
    have hb : b = 0 := habx.resolve_right hvx
    have ha : a = 0 := haby.resolve_right huy
    exact ⟨ha, hb⟩
  have hcard : Fintype.card (Fin 2) = Module.finrank K V := by simp [hfin]
  let bas : Module.Basis (Fin 2) K V :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hbas : (bas : Fin 2 → V) = pair :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  intro r
  refine ⟨bas.repr r 0, bas.repr r 1, ?_⟩
  have hr := bas.sum_repr r
  rw [Fin.sum_univ_two] at hr
  simpa [hbas, pair] using hr.symm

/-- Coordinate version of the safe-kernel cap mechanism.  If three isotropic
vectors generate three lines whose unique zero coordinates are distinct, then
on their two-generated relation space the form is totally isotropic. -/
theorem total_zero_of_three_unique_zero_vectors
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq ι]
    (B : LinearMap.BilinForm K V) (hsym : B.IsSymm)
    (coord : ι → V →ₗ[K] K)
    (u v w : V) (x y z : ι)
    (_hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hu0 : coord x u = 0) (hv0 : coord y v = 0)
    (_hu_full : ∀ t, t ≠ x → coord t u ≠ 0)
    (_hv_full : ∀ t, t ≠ y → coord t v ≠ 0)
    (hw_full : ∀ t, t ≠ z → coord t w ≠ 0)
    (htwo : (2 : K) ≠ 0)
    (hu : B u u = 0) (hv : B v v = 0) (hw : B w w = 0)
    (hgen : ∀ r : V, ∃ a b : K, r = a • u + b • v) :
    ∀ r s : V, B r s = 0 := by
  rcases hgen w with ⟨a, b, hwcomb⟩
  have ha : a ≠ 0 := by
    intro ha
    have hwy : coord y w ≠ 0 := hw_full y hyz
    rw [hwcomb, ha] at hwy
    simp [hv0] at hwy
  have hb : b ≠ 0 := by
    intro hb
    have hwx : coord x w ≠ 0 := hw_full x hxz
    rw [hwcomb, hb] at hwx
    simp [hu0] at hwx
  exact total_zero_of_three_isotropic B hsym u v w a b ha hb htwo
    hu hv hw hwcomb hgen

/-- Final deterministic kernel lemma: in a two-dimensional relation space,
three isotropic vectors with three distinct unique-zero coordinates force total
isotropy. -/
theorem finrank_two_total_zero_of_three_unique_zero_vectors
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq ι]
    (B : LinearMap.BilinForm K V) (hsym : B.IsSymm)
    (coord : ι → V →ₗ[K] K)
    (u v w : V) (x y z : ι)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hu0 : coord x u = 0) (hv0 : coord y v = 0)
    (hu_full : ∀ t, t ≠ x → coord t u ≠ 0)
    (hv_full : ∀ t, t ≠ y → coord t v ≠ 0)
    (hw_full : ∀ t, t ≠ z → coord t w ≠ 0)
    (hfin : Module.finrank K V = 2) (htwo : (2 : K) ≠ 0)
    (hu : B u u = 0) (hv : B v v = 0) (hw : B w w = 0) :
    ∀ r s : V, B r s = 0 := by
  have hgen := generate_of_two_cross_coordinates coord u v x y hxy hu0 hv0
    (hu_full y hxy.symm) (hv_full x hxy) hfin
  exact total_zero_of_three_unique_zero_vectors B hsym coord u v w x y z
    hxy hxz hyz hu0 hv0 hu_full hv_full hw_full htwo hu hv hw hgen

end IsotropicKernel
end

/- Research/AbstractKernelCap.lean -/
section
namespace IsotropicKernel

/-- Abstract cap-two mechanism for the safe isotropic-kernel palette.  In a
common two-dimensional relation space on a parent, every selected facet gives
an isotropic vector whose unique zero coordinate is the omitted parent point.
If the restricted form is not totally isotropic, there are at most two such
facets. -/
theorem uniqueZeroIsotropic_selected_card_le_two
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq ι]
    (B : LinearMap.BilinForm K V) (hsym : B.IsSymm)
    (coord : ι → V →ₗ[K] K)
    (selected : Finset ι) (rel : ι → V)
    (hzero : ∀ x ∈ selected, coord x (rel x) = 0)
    (hfull : ∀ x ∈ selected, ∀ y, y ≠ x → coord y (rel x) ≠ 0)
    (hiso : ∀ x ∈ selected, B (rel x) (rel x) = 0)
    (hfin : Module.finrank K V = 2) (htwo : (2 : K) ≠ 0)
    (hnontotal : ¬ ∀ u v : V, B u v = 0) :
    selected.card ≤ 2 := by
  by_contra hcard
  have hthree : 2 < selected.card := by omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
    Finset.two_lt_card.mp hthree
  have htotal := finrank_two_total_zero_of_three_unique_zero_vectors
    B hsym coord (rel x) (rel y) (rel z) x y z hxy hxz hyz
    (hzero x hx) (hzero y hy)
    (hfull x hx) (hfull y hy) (hfull z hz)
    hfin htwo (hiso x hx) (hiso y hy) (hiso z hz)
  exact hnontotal htotal

end IsotropicKernel
end

/- Research/FiniteFieldCounts.lean -/
section
namespace IsotropicKernel

open LinearMap Module

/-- The dot-product functional associated to a nonzero finite vector is a
nonzero, hence surjective, linear functional. -/
theorem dotProductEquiv_ne_zero
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {v : ι → K} (hv : v ≠ 0) :
    (dotProductEquiv K ι) v ≠ 0 := by
  exact (dotProductEquiv K ι).map_ne_zero_iff.mpr hv

/-- The kernel of a nonzero functional on a finite vector space has
`q^(finrank-1)` elements. -/
theorem natCard_ker_functional
    {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [Fintype W] (f : W →ₗ[K] K) (hf : f ≠ 0) :
    Nat.card (LinearMap.ker f) =
      Nat.card K ^ (Module.finrank K W - 1) := by
  have hsurj : Function.Surjective f := LinearMap.surjective hf
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hcod : Module.finrank K K = 1 := Module.finrank_self K
  have hker : Module.finrank K (LinearMap.ker f) = Module.finrank K W - 1 := by
    rw [hrange, finrank_top, hcod] at hrank
    omega
  have hcardker : Nat.card (LinearMap.ker f) =
      Nat.card K ^ Module.finrank K (LinearMap.ker f) :=
    Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker f)
  rw [hcardker, hker]

/-- Over a finite field, the kernel of one nonzero linear equation in `n`
variables has exactly `q^(n-1)` elements. -/
theorem natCard_ker_dotProduct
    {K ι : Type*} [Field K] [Fintype K] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {v : ι → K} (hv : v ≠ 0) :
    Nat.card (LinearMap.ker ((dotProductEquiv K ι) v)) =
      Nat.card K ^ (Fintype.card ι - 1) := by
  let f : (ι → K) →ₗ[K] K := (dotProductEquiv K ι) v
  have hf : f ≠ 0 := dotProductEquiv_ne_zero hv
  have h := natCard_ker_functional f hf
  rw [Module.finrank_fintype_fun_eq_card K] at h
  exact h

/-- A finite type with a decidable zero has one fewer nonzero elements than
total elements. -/
theorem natCard_ne_zero {X : Type*} [Finite X] [Zero X] [DecidableEq X] :
    Nat.card {x : X // x ≠ 0} = Nat.card X - 1 := by
  change Nat.card (Set.Elem {x : X | x ≠ 0}) = Nat.card X - 1
  rw [Nat.card_coe_set_eq]
  have h := Set.ncard_sdiff_singleton_of_mem
    (s := (Set.univ : Set X)) (a := (0 : X)) (Set.mem_univ 0)
  have heq : (Set.univ : Set X) \ {0} = {x : X | x ≠ 0} := by
    ext x
    simp
  rw [heq, Set.ncard_univ] at h
  exact h

/-- Excluding the single zero vector from the kernel count leaves
`q^(n-1)-1`; the subtraction form avoids choosing a particular finite-type
instance on the kernel subtype. -/
theorem natCard_ker_dotProduct_sub_one
    {K ι : Type*} [Field K] [Fintype K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {v : ι → K} (hv : v ≠ 0) :
    Nat.card (LinearMap.ker ((dotProductEquiv K ι) v)) - 1 =
      Nat.card K ^ (Fintype.card ι - 1) - 1 := by
  rw [natCard_ker_dotProduct hv]

/-- Pairs satisfying a nonzero linear equation in the first coordinate and a
uniquely determined second coordinate are parametrized by the kernel. -/
def badPairEquivKer
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (f : W →ₗ[K] K) (g : W → K) :
    {p : W × K // f p.1 = 0 ∧ p.2 = g p.1} ≃ LinearMap.ker f where
  toFun p := ⟨p.1.1, p.2.1⟩
  invFun x := ⟨(x.1, g x.1), x.2, rfl⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl p.2.2.symm
  right_inv x := rfl

/-- Exact count underlying the `1/q²` one-extension danger estimate: among
`W × K`, imposing one nonzero linear equation on `W` and then determining the
`K` coordinate leaves `q^(finrank W-1)` pairs. -/
theorem natCard_bad_pairs
    {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [Fintype W] (f : W →ₗ[K] K) (hf : f ≠ 0) (g : W → K) :
    Nat.card {p : W × K // f p.1 = 0 ∧ p.2 = g p.1} =
      Nat.card K ^ (Module.finrank K W - 1) := by
  rw [Nat.card_congr (badPairEquivKer f g)]
  exact natCard_ker_functional f hf

end IsotropicKernel
end

/- Research/FiniteUnionBound.lean -/
section
namespace IsotropicKernel

open scoped BigOperators

/-- Functions whose value at one fixed coordinate lies in a prescribed set are
parametrized by that value and the function on the remaining coordinates. -/
noncomputable def evalEventEquiv
    {I L : Type*} [DecidableEq I] (B : Set L) (i : I) :
    {f : I → L // f i ∈ B} ≃ B × ({j : I // j ≠ i} → L) where
  toFun f := (⟨f.1 i, f.2⟩, fun j => f.1 j.1)
  invFun p := ⟨fun j => if h : j = i then p.1.1 else p.2 ⟨j, h⟩, by simp⟩
  left_inv f := by
    apply Subtype.ext
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      simp
    · funext j
      simp [j.2]

/-- Removing one point from a finite type lowers its natural cardinality by
one. -/
theorem natCard_ne_point {I : Type*} [Finite I] [DecidableEq I] (i : I) :
    Nat.card {j : I // j ≠ i} = Nat.card I - 1 := by
  change Nat.card (Set.Elem {j : I | j ≠ i}) = Nat.card I - 1
  rw [Nat.card_coe_set_eq]
  have h := Set.ncard_sdiff_singleton_of_mem
    (s := (Set.univ : Set I)) (a := i) (Set.mem_univ i)
  have heq : (Set.univ : Set I) \ {i} = {j : I | j ≠ i} := by
    ext j
    simp
  rw [heq, Set.ncard_univ] at h
  exact h

/-- Exact cardinality of one coordinate event. -/
theorem natCard_evalEvent
    {I L : Type*} [Finite I] [DecidableEq I] [Finite L]
    (B : Set L) (i : I) :
    Nat.card {f : I → L // f i ∈ B} =
      Nat.card B * Nat.card L ^ (Nat.card I - 1) := by
  rw [Nat.card_congr (evalEventEquiv B i), Nat.card_prod, Nat.card_fun,
    natCard_ne_point]

/-- Finite union bound for coordinatewise bad labels. -/
theorem ncard_exists_bad_le
    {I L : Type*} [Fintype I] [DecidableEq I] [Finite L]
    (B : Set L) :
    {f : I → L | ∃ i, f i ∈ B}.ncard ≤
      Nat.card I * Nat.card B * Nat.card L ^ (Nat.card I - 1) := by
  let E : I → Set (I → L) := fun i => {f | f i ∈ B}
  have hU : {f : I → L | ∃ i, f i ∈ B} = ⋃ i, E i := by
    ext f
    simp [E]
  rw [hU]
  calc
    (⋃ i, E i).ncard ≤ ∑ i, (E i).ncard := Set.ncard_iUnion_le_of_fintype E
    _ = ∑ _i : I, (Nat.card B * Nat.card L ^ (Nat.card I - 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Nat.card_coe_set_eq]
      exact natCard_evalEvent B i
    _ = Nat.card I * Nat.card B * Nat.card L ^ (Nat.card I - 1) := by
      simp [Nat.card_eq_fintype_card, Nat.mul_assoc]

end IsotropicKernel
end

/- Research/GeneratedGood.lean -/
section
namespace IsotropicKernel

open scoped BigOperators

/-- Normalize a prospective full-support relation by setting its distinguished
`none` coordinate to one. -/
def normalizedNull {K ι : Type*} [One K] (tail : ι → K) : Option ι → K
  | none => 1
  | some i => tail i

/-- Given a basis-sized row family, define the last row so that
`normalizedNull tail` is a relation. -/
def generatedRows {K D ι : Type*} [Field K] [AddCommGroup D] [Module K D]
    [Fintype ι] (tail : ι → K) (basis : ι → D) : Option ι → D
  | none => -Fintype.linearCombination K basis tail
  | some i => basis i

/-- The generated rows have the advertised normalized relation. -/
theorem normalizedNull_generatedRows_relation
    {K D ι : Type*} [Field K] [AddCommGroup D] [Module K D]
    [Fintype ι] (tail : ι → K) (basis : ι → D) :
    ∑ o : Option ι, normalizedNull tail o • generatedRows tail basis o = 0 := by
  rw [Fintype.sum_option]
  simp [normalizedNull, generatedRows, Fintype.linearCombination_apply]

/-- If the tail is coordinatewise nonzero, the normalized relation has full
support. -/
theorem normalizedNull_fullSupport
    {K ι : Type*} [One K] [Zero K] (hone : (1 : K) ≠ 0)
    (tail : ι → K) (htail : ∀ i, tail i ≠ 0) :
    ∀ o : Option ι, normalizedNull tail o ≠ 0 := by
  intro o
  cases o with
  | none => simpa [normalizedNull] using hone
  | some i => simpa [normalizedNull] using htail i

/-- A linearly independent family indexed by `ι` spans the coordinate space
`ι → K`; hence the generated `Option ι` rows span as well. -/
theorem generatedRows_surjective
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (tail : ι → K) (basis : ι → (ι → K))
    (hli : LinearIndependent K basis) :
    Function.Surjective (Fintype.linearCombination K (generatedRows tail basis)) := by
  have hcard : Fintype.card ι = Module.finrank K (ι → K) :=
    (Module.finrank_fintype_fun_eq_card K).symm
  let bas : Module.Basis ι K (ι → K) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hbas : (bas : ι → (ι → K)) = basis :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  intro y
  let a : Option ι → K
    | none => 0
    | some i => bas.repr y i
  refine ⟨a, ?_⟩
  rw [Fintype.linearCombination_apply, Fintype.sum_option]
  simp only [a, zero_smul, zero_add, generatedRows]
  simpa [hbas] using bas.sum_repr y

/-- The generated child rows determine both the basis rows and the normalized
relation tail.  This injectivity prevents overcounting in the favorable-sample
enumeration. -/
theorem generatedRows_pair_injective
    {K D ι : Type*} [Field K] [AddCommGroup D] [Module K D]
    [Fintype ι]
    {tail₁ tail₂ : ι → K} {basis₁ basis₂ : ι → D}
    (hli : LinearIndependent K basis₁)
    (hrows : generatedRows tail₁ basis₁ = generatedRows tail₂ basis₂) :
    tail₁ = tail₂ ∧ basis₁ = basis₂ := by
  have hbasis : basis₁ = basis₂ := by
    funext i
    have h := congrFun hrows (some i)
    simpa [generatedRows] using h
  subst basis₂
  have hnone := congrFun hrows none
  simp only [generatedRows, neg_inj] at hnone
  have hinj := hli.fintypeLinearCombination_injective
  exact ⟨hinj hnone, rfl⟩

end IsotropicKernel
end

/- Research/GoodParameterCount.lean -/
section
namespace IsotropicKernel

/-- The coefficient vector of the normalized relation enters the diagonal
isotropy equation through its coordinatewise square. -/
def squaredNormalizedNull {K ι : Type*} [Monoid K]
    (tail : ι → Kˣ) : Option ι → K :=
  fun o => (normalizedNull (fun i => (tail i : K)) o) ^ 2

/-- The squared normalized relation is nonzero (its `none` coordinate is one). -/
theorem squaredNormalizedNull_ne_zero
    {K ι : Type*} [MonoidWithZero K] [Nontrivial K] (tail : ι → Kˣ) :
    squaredNormalizedNull tail ≠ 0 := by
  intro h
  have := congrFun h none
  simp [squaredNormalizedNull, normalizedNull] at this

/-- Nonzero diagonal coefficient vectors satisfying isotropy for one
normalized relation. -/
abbrev IsotropicCoeffParam {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (tail : ι → Kˣ) :=
  {c : LinearMap.ker ((dotProductEquiv K (Option ι))
      (squaredNormalizedNull tail)) // c ≠ 0}

/-- For a `d+1`-coordinate normalized full-support relation, the admissible
nonzero diagonal coefficient vectors number `q^d-1`. -/
theorem natCard_isotropicCoeffParam
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (d : ℕ) (tail : Fin d → Kˣ) :
    Nat.card (IsotropicCoeffParam tail) = Nat.card K ^ d - 1 := by
  rw [natCard_ne_zero]
  rw [natCard_ker_dotProduct (squaredNormalizedNull_ne_zero tail)]
  simp

/-- Independent basis rows, indexed by `Fin d`. -/
abbrev BasisParam (K : Type*) [Field K] (d : ℕ) :=
  {b : Fin d → (Fin d → K) // LinearIndependent K b}

/-- The favorable fixed-child parameter space: a nonzero normalized tail, an
independent basis row family, and a nonzero isotropic diagonal coefficient
vector. -/
abbrev GoodParam (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :=
  Σ tail : Fin d → Kˣ, BasisParam K d × IsotropicCoeffParam tail

/-- Exact count of independent basis row families. -/
theorem natCard_basisParam
    {K : Type*} [Field K] [Fintype K] (d : ℕ) :
    Nat.card (BasisParam K d) =
      ∏ i : Fin d, (Fintype.card K ^ d - Fintype.card K ^ i.val) := by
  simpa [BasisParam, Module.finrank_fintype_fun_eq_card] using
    (card_linearIndependent (K := K) (V := Fin d → K) (k := d) (by simp))

/-- There are `(q-1)^d` normalized full-support tails. -/
theorem natCard_unit_tails
    {K : Type*} [Field K] [Fintype K] (d : ℕ) :
    Nat.card (Fin d → Kˣ) = (Nat.card K - 1) ^ d := by
  rw [Nat.card_fun, Nat.card_units]
  simp

/-- Exact favorable-parameter count for one ordered child. -/
theorem natCard_goodParam
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    Nat.card (GoodParam K d) =
      (Nat.card K - 1) ^ d *
        (∏ i : Fin d, (Fintype.card K ^ d - Fintype.card K ^ i.val)) *
        (Nat.card K ^ d - 1) := by
  rw [Nat.card_sigma]
  simp_rw [Nat.card_prod, natCard_basisParam, natCard_isotropicCoeffParam]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    natCard_unit_tails]
  simp [Nat.mul_assoc]

/-- Cross-term coefficient vector controlling whether an outside row extends
the child null line orthogonally. -/
def crossVector
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) : Fin d → K :=
  fun i => p.2.2.1.1 (some i) * (p.1 i : K)

/-- The cross-term functional is nonzero.  Otherwise every `some` coefficient
vanishes (the tail is full support), and isotropy then forces the `none`
coefficient to vanish too, contradicting the nonzero coefficient condition. -/
theorem crossVector_ne_zero
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) : crossVector p ≠ 0 := by
  intro hcross
  have hsome : ∀ i, p.2.2.1.1 (some i) = 0 := by
    intro i
    have hi := congrFun hcross i
    simp only [crossVector, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_right (p.1 i).ne_zero
  have hiso := p.2.2.1.2
  change ((dotProductEquiv K (Option (Fin d))) (squaredNormalizedNull p.1))
    p.2.2.1.1 = 0 at hiso
  rw [dotProductEquiv_apply_apply] at hiso
  simp only [dotProduct, Fintype.sum_option, squaredNormalizedNull,
    normalizedNull, one_pow, one_mul] at hiso
  have hnone : p.2.2.1.1 none = 0 := by
    simpa [hsome] using hiso
  apply p.2.2.2
  apply Subtype.ext
  funext o
  cases o with
  | none => exact hnone
  | some i => exact hsome i

/-- Quadratic self-term in basis coordinates for an outside row. -/
def outsideQuad
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) (a : Fin d → K) : K :=
  ∑ i, p.2.2.1.1 (some i) * a i ^ 2

/-- Exact coordinate count of outside labels making the generated child's
parent relation plane totally isotropic. -/
theorem natCard_badOutsideCoords
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) :
    Nat.card {z : (Fin d → K) × K //
      (dotProductEquiv K (Fin d)) (crossVector p) z.1 = 0 ∧
      z.2 = -outsideQuad p z.1} = Nat.card K ^ (d - 1) := by
  simpa [Module.finrank_fintype_fun_eq_card] using
    natCard_bad_pairs ((dotProductEquiv K (Fin d)) (crossVector p))
      (dotProductEquiv_ne_zero (crossVector_ne_zero p))
      (fun a => -outsideQuad p a)

/-- All row/coefficient data on one ordered `d+1`-point child. -/
abbrev ChildSample (K : Type*) (d : ℕ) :=
  (Option (Fin d) → (Fin d → K)) × (Option (Fin d) → K)

/-- Forget a favorable parameterization to its generated row/coefficient
sample. -/
def goodParamToSample
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ} :
    GoodParam K d → ChildSample K d := fun p =>
  (generatedRows (fun i => (p.1 i : K)) p.2.1.1, p.2.2.1.1)

/-- Favorable parameterizations never overcount a child sample. -/
theorem goodParamToSample_injective
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ} :
    Function.Injective (@goodParamToSample K _ _ _ d) := by
  rintro ⟨pt, pb, pc⟩ ⟨qt, qb, qc⟩ hpq
  have hrows : generatedRows (fun i => (pt i : K)) pb.1 =
      generatedRows (fun i => (qt i : K)) qb.1 := congrArg Prod.fst hpq
  have htb := generatedRows_pair_injective pb.2 hrows
  have htail : pt = qt := by
    funext i
    apply Units.ext
    exact congrFun htb.1 i
  subst qt
  have hbasis : pb = qb := by
    apply Subtype.ext
    exact htb.2
  subst qb
  have hcoeff : pc = qc := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Prod.snd hpq
  subst qc
  rfl

/-- The image of a favorable parameter has a spanning row family, a
full-support isotropic relation, and a nonzero coefficient vector. -/
theorem goodParamToSample_properties
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (hd : 0 < d) (p : GoodParam K d) :
    let sample := goodParamToSample p
    let lam := normalizedNull (fun i => (p.1 i : K))
    (∀ o, lam o ≠ 0) ∧
    (∑ o, lam o • sample.1 o = 0) ∧
    Function.Surjective (Fintype.linearCombination K sample.1) ∧
    (dotProductEquiv K (Option (Fin d))) (fun o => lam o ^ 2) sample.2 = 0 ∧
    sample.2 ≠ 0 := by
  dsimp [goodParamToSample]
  have hcne : p.2.2.1.1 ≠ 0 := by
    intro h
    apply p.2.2.2
    apply Subtype.ext
    exact h
  refine ⟨normalizedNull_fullSupport one_ne_zero _ (fun i => (p.1 i).ne_zero),
    normalizedNull_generatedRows_relation _ _, ?_, ?_, hcne⟩
  · let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    exact generatedRows_surjective _ _ p.2.1.2
  · exact p.2.2.1.2

/-- Intrinsic good-child predicate on row/coefficient samples. -/
def IsGoodChildSample
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (sample : ChildSample K d) : Prop :=
  ∃ lam : Option (Fin d) → K,
    (∀ o, lam o ≠ 0) ∧
    (∑ o, lam o • sample.1 o = 0) ∧
    Function.Surjective (Fintype.linearCombination K sample.1) ∧
    (dotProductEquiv K (Option (Fin d))) (fun o => lam o ^ 2) sample.2 = 0 ∧
    sample.2 ≠ 0

/-- Every favorable parameter gives a distinct intrinsically good child
sample, so the exact parameter count is a rigorous lower bound. -/
theorem goodParam_card_le_goodSamples
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} (hd : 0 < d) :
    Nat.card (GoodParam K d) ≤
      Nat.card {sample : ChildSample K d // IsGoodChildSample sample} := by
  let f : GoodParam K d → {sample : ChildSample K d // IsGoodChildSample sample} :=
    fun p => ⟨goodParamToSample p,
      ⟨normalizedNull (fun i => (p.1 i : K)), goodParamToSample_properties hd p⟩⟩
  apply Nat.card_le_card_of_injective f
  intro p q hpq
  apply goodParamToSample_injective
  exact congrArg Subtype.val hpq

/-- Exact total number of child row/coefficient samples. -/
theorem natCard_childSample
    {K : Type*} [Field K] [Fintype K] (d : ℕ) :
    Nat.card (ChildSample K d) = Nat.card K ^ ((d + 1) * (d + 1)) := by
  simp only [ChildSample, Nat.card_prod, Nat.card_fun]
  simp
  ring_nf

end IsotropicKernel
end

/- Research/SafeOutsideCount.lean -/
section
namespace IsotropicKernel

/-- Bad outside coordinate/coefficient labels for a favorable child. -/
def BadOutside
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) : Set ((Fin d → K) × K) :=
  {z | (dotProductEquiv K (Fin d)) (crossVector p) z.1 = 0 ∧
    z.2 = -outsideQuad p z.1}

/-- Outside assignments avoiding every bad extension coordinate. -/
def SafeOutside
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) (t : ℕ) :=
  {f : Fin t → ((Fin d → K) × K) // ∀ i, f i ∉ BadOutside p}

@[simp] theorem natCard_outsideLabel
    {K : Type*} [Field K] [Fintype K] (d : ℕ) :
    Nat.card ((Fin d → K) × K) = Nat.card K ^ (d + 1) := by
  rw [Nat.card_prod, Nat.card_fun]
  simp
  rw [pow_succ]

/-- The bad outside-label set has exactly `q^(d-1)` elements. -/
theorem natCard_badOutside
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) :
    Nat.card (BadOutside p) = Nat.card K ^ (d - 1) := by
  exact natCard_badOutsideCoords p

/-- If `2t ≤ q²`, at least half of all `t`-tuples of outside labels avoid the
bad set. -/
theorem half_outside_assignments_safe
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d t : ℕ} (p : GoodParam K d) (hd : 0 < d)
    (hq : 2 * t ≤ (Nat.card K) ^ 2) :
    Nat.card (((Fin d → K) × K)) ^ t ≤ 2 * Nat.card (SafeOutside p t) := by
  let L := (Fin d → K) × K
  let B : Set L := BadOutside p
  let U : Set (Fin t → L) := {f | ∃ i, f i ∈ B}
  have hU := ncard_exists_bad_le (I := Fin t) B
  have hI : Nat.card (Fin t) = t := by simp
  have hB : Nat.card B = Nat.card K ^ (d - 1) := natCard_badOutside p
  have hL : Nat.card L = Nat.card K ^ (d + 1) := natCard_outsideLabel d
  rw [hI, hB, hL] at hU
  have hUU : U.ncard ≤ t * Nat.card K ^ (d - 1) *
      (Nat.card K ^ (d + 1)) ^ (t - 1) := by
    simpa [U] using hU
  have htotal : Nat.card (Fin t → L) = (Nat.card K ^ (d + 1)) ^ t := by
    rw [Nat.card_fun, hI, hL]
  have hsafe : Nat.card (SafeOutside p t) = Nat.card (Fin t → L) - U.ncard := by
    change Nat.card (Set.Elem {f : Fin t → L | ∀ i, f i ∉ B}) = _
    rw [Nat.card_coe_set_eq]
    have hcompl : (Uᶜ : Set (Fin t → L)) =
        {f | ∀ i, f i ∉ B} := by
      ext f
      simp [U]
    rw [← hcompl, Set.ncard_compl U]
  have hbadhalf : 2 * U.ncard ≤ Nat.card (Fin t → L) := by
    calc
      2 * U.ncard ≤ 2 * (t * Nat.card K ^ (d - 1) *
          (Nat.card K ^ (d + 1)) ^ (t - 1)) := Nat.mul_le_mul_left 2 hUU
      _ ≤ (Nat.card K ^ (d + 1)) ^ t := by
        by_cases ht : t = 0
        · subst t
          simp
        · have htpos : 0 < t := Nat.pos_of_ne_zero ht
          have hexp : d + 1 = 2 + (d - 1) := by omega
          have hsplit : Nat.card K ^ (d + 1) =
              Nat.card K ^ 2 * Nat.card K ^ (d - 1) := by rw [hexp, pow_add]
          let P := (Nat.card K ^ (d + 1)) ^ (t - 1)
          have htpow : (Nat.card K ^ (d + 1)) ^ t =
              Nat.card K ^ (d + 1) * P := by
            calc
              (Nat.card K ^ (d + 1)) ^ t =
                  (Nat.card K ^ (d + 1)) ^ ((t - 1) + 1) :=
                congrArg ((Nat.card K ^ (d + 1)) ^ ·) (by omega)
              _ = P * Nat.card K ^ (d + 1) := by rw [pow_succ]
              _ = Nat.card K ^ (d + 1) * P := Nat.mul_comm _ _
          calc
            2 * (t * Nat.card K ^ (d - 1) * P) =
                (2 * t) * Nat.card K ^ (d - 1) * P := by ring
            _ ≤ Nat.card K ^ 2 * Nat.card K ^ (d - 1) * P := by
              gcongr
            _ = Nat.card K ^ (d + 1) * P := by rw [hsplit]
            _ = (Nat.card K ^ (d + 1)) ^ t := htpow.symm
      _ = Nat.card (Fin t → L) := htotal.symm
  have hUle : U.ncard ≤ Nat.card (Fin t → L) := by omega
  have hadd : U.ncard + Nat.card (SafeOutside p t) = Nat.card (Fin t → L) := by
    rw [hsafe, Nat.add_comm, Nat.sub_add_cancel hUle]
  have hlabel : Nat.card (((Fin d → K) × K)) ^ t = Nat.card (Fin t → L) := by
    rw [Nat.card_fun, hI]
  rw [hlabel]
  omega

end IsotropicKernel
end

/- Research/KernelDensityBounds.lean -/
section
namespace IsotropicKernel

open scoped BigOperators

/-- If `q` is at least twice the exponent, the birthday-free factor
`(1-1/q)^d` is at least one half, in integer-cleared form. -/
theorem pow_le_two_mul_pred_pow (q d : ℕ) (hq0 : 0 < q) (hqd : 2 * d ≤ q) :
    q ^ d ≤ 2 * (q - 1) ^ d := by
  let a : ℝ := (q - 1 : ℕ) / (q : ℝ)
  have hqR : 0 < (q : ℝ) := by positivity
  have hbern := one_add_mul_sub_le_pow (a := a) (by
    dsimp [a]
    have : (0 : ℝ) ≤ (q - 1 : ℕ) / q := by positivity
    linarith) d
  have hcast : (2 : ℝ) * d ≤ q := by exact_mod_cast hqd
  have hdq : (d : ℝ) / q ≤ 1 / 2 := by
    apply (div_le_iff₀ hqR).2
    nlinarith
  have ha_sub : a - 1 = -(1 / (q : ℝ)) := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    field_simp
    ring
  rw [ha_sub] at hbern
  have hleft : 1 + (d : ℝ) * -(1 / (q : ℝ)) = 1 - (d : ℝ) / q := by
    ring
  rw [hleft] at hbern
  have hhalf : (1 / 2 : ℝ) ≤ a ^ d := by linarith
  have ha_pow : a ^ d = ((q - 1 : ℕ) : ℝ) ^ d / (q : ℝ) ^ d := by
    dsimp [a]
    rw [div_pow]
  rw [ha_pow] at hhalf
  have hqpow : 0 < (q : ℝ) ^ d := by positivity
  have hmul := (le_div_iff₀ hqpow).mp hhalf
  exact_mod_cast (by nlinarith : (q : ℝ) ^ d ≤ 2 * ((q - 1 : ℕ) : ℝ) ^ d)

/-- Every factor in the independent-basis count is bounded below by the last
codimension-one factor. -/
theorem basis_factor_lower (q d : ℕ) (hq0 : 0 < q) {i : ℕ} (hi : i < d) :
    (q - 1) * q ^ (d - 1) ≤ q ^ d - q ^ i := by
  have hpow : q ^ i ≤ q ^ (d - 1) :=
    Nat.pow_le_pow_right hq0 (by omega)
  have hd : d = (d - 1) + 1 := by omega
  have hsplit : q ^ d = q ^ (d - 1) * q := by
    calc
      q ^ d = q ^ ((d - 1) + 1) := congrArg (q ^ ·) hd
      _ = q ^ (d - 1) * q := pow_succ _ _
  have hA : q ^ (d - 1) ≤ q * q ^ (d - 1) := by
    simpa [Nat.mul_comm] using Nat.le_mul_of_pos_left (q ^ (d - 1)) hq0
  have hbase : (q - 1) * q ^ (d - 1) + q ^ (d - 1) =
      q * q ^ (d - 1) := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hA]
  apply Nat.le_sub_of_add_le
  calc
    (q - 1) * q ^ (d - 1) + q ^ i ≤
        (q - 1) * q ^ (d - 1) + q ^ (d - 1) :=
      Nat.add_le_add_left hpow _
    _ = q * q ^ (d - 1) := hbase
    _ = q ^ d := by rw [hsplit, Nat.mul_comm]

/-- The exact favorable fixed-child parameter count is at least one eighth of
all child samples divided by `q`, under `q ≥ 2(d+1)`. -/
theorem eight_q_mul_goodParam_ge_childSample
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (d : ℕ) (hd : 0 < d)
    (hq : 2 * (d + 1) ≤ Fintype.card K) :
    Nat.card (ChildSample K d) ≤
      8 * Fintype.card K * Nat.card (GoodParam K d) := by
  let q := Fintype.card K
  have hq0 : 0 < q := Fintype.card_pos
  have hqd : 2 * d ≤ q := by omega
  have htail : q ^ d ≤ 2 * (q - 1) ^ d :=
    pow_le_two_mul_pred_pow q d hq0 hqd
  have hcoeff : q ^ d ≤ 2 * (q ^ d - 1) := by
    have hq2 : 2 ≤ q := by omega
    have htwo : 2 ≤ q ^ d := by
      calc 2 ≤ q := hq2
           _ ≤ q ^ d := Nat.le_pow hd
    omega
  have hfac : ∀ i : Fin d,
      (q - 1) * q ^ (d - 1) ≤ q ^ d - q ^ i.val := by
    intro i
    exact basis_factor_lower q d hq0 i.isLt
  have hprod : ((q - 1) * q ^ (d - 1)) ^ d ≤
      ∏ i : Fin d, (q ^ d - q ^ i.val) := by
    calc
      ((q - 1) * q ^ (d - 1)) ^ d =
          ∏ _i : Fin d, ((q - 1) * q ^ (d - 1)) := by simp
      _ ≤ ∏ i : Fin d, (q ^ d - q ^ i.val) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => hfac i)
  have hdd : d ≤ d * d := by
    simpa using Nat.le_mul_of_pos_right d hd
  have hexp : d * d = d + d * (d - 1) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hGLclear : q ^ (d * d) ≤
      2 * (((q - 1) * q ^ (d - 1)) ^ d) := by
    calc
      q ^ (d * d) = q ^ d * q ^ (d * (d - 1)) := by
        rw [hexp, pow_add]
      _ ≤ (2 * (q - 1) ^ d) * q ^ (d * (d - 1)) :=
        Nat.mul_le_mul_right _ htail
      _ = 2 * ((q - 1) ^ d * q ^ (d * (d - 1))) := by ring
      _ = 2 * ((q - 1) ^ d * q ^ ((d - 1) * d)) := by
        congr 3
        ring
      _ = 2 * (((q - 1) * q ^ (d - 1)) ^ d) := by
        rw [mul_pow, pow_mul]
  have hqcard : Nat.card K = q := Nat.card_eq_fintype_card
  rw [natCard_childSample, natCard_goodParam, hqcard]
  change q ^ ((d + 1) * (d + 1)) ≤
    8 * q * ((q - 1) ^ d * (∏ i : Fin d, (q ^ d - q ^ i.val)) *
      (q ^ d - 1))
  calc
    q ^ ((d + 1) * (d + 1)) = q * q ^ d * q ^ (d * d) * q ^ d := by
      calc
        q ^ ((d + 1) * (d + 1)) = q ^ (1 + d + d * d + d) := by
          congr 1
          ring
        _ = q ^ 1 * q ^ d * q ^ (d * d) * q ^ d := by
          rw [pow_add, pow_add, pow_add]
        _ = q * q ^ d * q ^ (d * d) * q ^ d := by simp
    _ ≤ q * (2 * (q - 1) ^ d) *
          (2 * (((q - 1) * q ^ (d - 1)) ^ d)) *
          (2 * (q ^ d - 1)) := by
      gcongr
    _ = 8 * q * ((q - 1) ^ d *
          (((q - 1) * q ^ (d - 1)) ^ d) * (q ^ d - 1)) := by ring
    _ ≤ 8 * q * ((q - 1) ^ d *
          (∏ i : Fin d, (q ^ d - q ^ i.val)) * (q ^ d - 1)) := by
      gcongr

end IsotropicKernel
end

/- Research/FixedChildGlobalCount.lean -/
section
namespace IsotropicKernel

/-- Convert outside basis coordinates to the actual row/coefficient label. -/
def outsideActual
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) (z : (Fin d → K) × K) : (Fin d → K) × K :=
  (Fintype.linearCombination K p.2.1.1 z.1, z.2)

/-- Favorable child parameters together with safe assignments on `t` outside
vertices. -/
abbrev SafeGlobalParam
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d t : ℕ) :=
  Σ p : GoodParam K d, SafeOutside p t

/-- Forget the favorable parameterization to the actual fixed-child and
outside labels. -/
def safeGlobalParamToSample
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d t : ℕ} :
    SafeGlobalParam K d t →
      ChildSample K d × (Fin t → ((Fin d → K) × K)) := fun z =>
  (goodParamToSample z.1, fun i => outsideActual z.1 (z.2.1 i))

/-- The fixed-child safe parameterization does not overcount global label
assignments. -/
theorem safeGlobalParamToSample_injective
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d t : ℕ} :
    Function.Injective (@safeGlobalParamToSample K _ _ _ d t) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
  have hpq : p = q := goodParamToSample_injective (congrArg Prod.fst heq)
  subst q
  have hh : hp = hq := by
    apply Subtype.ext
    funext i
    have hi := congrFun (congrArg Prod.snd heq) i
    apply Prod.ext
    · exact p.2.1.2.fintypeLinearCombination_injective (congrArg Prod.fst hi)
    · simpa [safeGlobalParamToSample, outsideActual] using congrArg Prod.snd hi
  subst hq
  rfl

/-- At least half of the outside assignments survive for every favorable
child, hence the safe global parameter space retains the same factor after
summing over all favorable children. -/
theorem safeGlobalParam_half
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d t : ℕ} (hd : 0 < d) (hq : 2 * t ≤ (Nat.card K) ^ 2) :
    Nat.card (GoodParam K d) * Nat.card (((Fin d → K) × K)) ^ t ≤
      2 * Nat.card (SafeGlobalParam K d t) := by
  let : Fintype (GoodParam K d) := Fintype.ofFinite _
  let safeFinite (p : GoodParam K d) : Finite (SafeOutside p t) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have hsig : Nat.card (SafeGlobalParam K d t) =
      ∑ p : GoodParam K d, Nat.card (SafeOutside p t) := Nat.card_sigma
  calc
    Nat.card (GoodParam K d) * Nat.card (((Fin d → K) × K)) ^ t =
        ∑ _p : GoodParam K d, Nat.card (((Fin d → K) × K)) ^ t := by
      simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ p : GoodParam K d, 2 * Nat.card (SafeOutside p t) := by
      apply Finset.sum_le_sum
      intro p _
      exact half_outside_assignments_safe p hd hq
    _ = 2 * ∑ p : GoodParam K d, Nat.card (SafeOutside p t) := by
      rw [Finset.mul_sum]
    _ = 2 * Nat.card (SafeGlobalParam K d t) := by rw [hsig]

/-- Combining the `1/(8q)` favorable-child count and the one-half safety
survival gives a fixed-child safe density at least `1/(16q)`. -/
theorem sixteen_q_mul_safeGlobal_ge_all
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d t : ℕ} (hd : 0 < d)
    (hqsize : 2 * (d + 1) ≤ Fintype.card K)
    (houtside : 2 * t ≤ (Nat.card K) ^ 2) :
    Nat.card (ChildSample K d) * Nat.card (((Fin d → K) × K)) ^ t ≤
      16 * Fintype.card K * Nat.card (SafeGlobalParam K d t) := by
  have hgood := eight_q_mul_goodParam_ge_childSample d hd hqsize
  have hsafe := safeGlobalParam_half (K := K) hd houtside
  calc
    Nat.card (ChildSample K d) * Nat.card (((Fin d → K) × K)) ^ t ≤
        (8 * Fintype.card K * Nat.card (GoodParam K d)) *
          Nat.card (((Fin d → K) × K)) ^ t := Nat.mul_le_mul_right _ hgood
    _ ≤ 8 * Fintype.card K *
          (2 * Nat.card (SafeGlobalParam K d t)) := by
      calc
        (8 * Fintype.card K * Nat.card (GoodParam K d)) *
            Nat.card (((Fin d → K) × K)) ^ t =
          8 * Fintype.card K *
            (Nat.card (GoodParam K d) *
              Nat.card (((Fin d → K) × K)) ^ t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hsafe
    _ = 16 * Fintype.card K * Nat.card (SafeGlobalParam K d t) := by ring

end IsotropicKernel
end

/- Research/LocalParentSafety.lean -/
section
namespace IsotropicKernel

open scoped BigOperators

/-- Add one outside point (`none`) to the ordered child coordinates
`Option (Fin d)`. -/
abbrev LocalParentIndex (d : ℕ) := Option (Option (Fin d))

/-- Actual rows of the child generated by `p`, together with one outside label
whose row is given in the favorable basis coordinates `z.1`. -/
def localParentRows
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) (z : (Fin d → K) × K) :
    LocalParentIndex d → (Fin d → K)
  | none => (outsideActual p z).1
  | some o => (goodParamToSample p).1 o

/-- Diagonal coefficients on the same local parent. -/
def localParentCoeff
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) (z : (Fin d → K) × K) :
    LocalParentIndex d → K
  | none => z.2
  | some o => (goodParamToSample p).2 o

/-- The child's full-support isotropic relation, extended by zero at the
outside point. -/
def localChildRelation
    {K : Type*} [MonoidWithZero K] {d : ℕ} (p : Fin d → Kˣ) :
    LocalParentIndex d → K
  | none => 0
  | some o => normalizedNull (fun i => (p i : K)) o

/-- The second parent relation associated to outside basis coordinates `a`.
It has outside coordinate one and child-basis coordinates `-a`. -/
def localOutsideRelation
    {K : Type*} [Ring K] {d : ℕ} (a : Fin d → K) :
    LocalParentIndex d → K
  | none => 1
  | some none => 0
  | some (some i) => -a i

/-- Row-relation predicate for the generated local parent. -/
def IsLocalParentRelation
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) (z : (Fin d → K) × K)
    (u : LocalParentIndex d → K) : Prop :=
  ∑ i, u i • localParentRows p z i = 0

/-- Diagonal bilinear pairing on the generated local parent. -/
def localParentPair
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) (z : (Fin d → K) × K)
    (u v : LocalParentIndex d → K) : K :=
  ∑ i, localParentCoeff p z i * u i * v i

/-- Total isotropy restricted to the local parent's relation space. -/
def LocalParentTotallyIsotropic
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) (z : (Fin d → K) × K) : Prop :=
  ∀ u v, IsLocalParentRelation p z u → IsLocalParentRelation p z v →
    localParentPair p z u v = 0

/-- The extended child null vector is a relation of the generated parent. -/
theorem localChildRelation_is_relation
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) (z : (Fin d → K) × K) :
    IsLocalParentRelation p z (localChildRelation p.1) := by
  simp only [IsLocalParentRelation, Fintype.sum_option, localChildRelation,
    localParentRows, zero_smul, zero_add]
  simpa [goodParamToSample] using
    (normalizedNull_generatedRows_relation
      (fun i => (p.1 i : K)) p.2.1.1)

/-- The outside vector is the second advertised parent relation. -/
theorem localOutsideRelation_is_relation
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) (z : (Fin d → K) × K) :
    IsLocalParentRelation p z (localOutsideRelation z.1) := by
  simp only [IsLocalParentRelation, Fintype.sum_option, localOutsideRelation,
    localParentRows, one_smul, goodParamToSample, generatedRows, zero_smul,
    zero_add, neg_smul]
  simp [outsideActual, Fintype.linearCombination_apply]

/-- If the full local parent relation plane were totally isotropic, the
outside coordinate label would satisfy exactly the two equations defining
`BadOutside`. -/
theorem badOutside_of_localParentTotallyIsotropic
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) (z : (Fin d → K) × K)
    (htotal : LocalParentTotallyIsotropic p z) :
    z ∈ BadOutside p := by
  have hcross := htotal (localChildRelation p.1) (localOutsideRelation z.1)
    (localChildRelation_is_relation p z) (localOutsideRelation_is_relation p z)
  have hself := htotal (localOutsideRelation z.1) (localOutsideRelation z.1)
    (localOutsideRelation_is_relation p z) (localOutsideRelation_is_relation p z)
  constructor
  · simp only [localParentPair, Fintype.sum_option, localParentCoeff,
      localChildRelation, localOutsideRelation, mul_zero, zero_add,
      goodParamToSample, normalizedNull, mul_one] at hcross
    rw [dotProductEquiv_apply_apply]
    simp only [dotProduct, crossVector]
    have hneg : -∑ i, p.2.2.1.1 (some i) * (p.1 i : K) * z.1 i = 0 := by
      simpa [mul_assoc] using hcross
    simpa [mul_assoc] using neg_eq_zero.mp hneg
  · simp only [localParentPair, Fintype.sum_option, localParentCoeff,
      localOutsideRelation, goodParamToSample, mul_one, mul_zero,
      zero_add, neg_mul, mul_neg, neg_neg] at hself
    have hsum : z.2 + ∑ i, p.2.2.1.1 (some i) * z.1 i ^ 2 = 0 := by
      simpa [pow_two, mul_assoc] using hself
    exact eq_neg_of_add_eq_zero_left hsum

/-- Avoiding the exact `BadOutside` equations certifies that the corresponding
parent relation space is not totally isotropic. -/
theorem not_localParentTotallyIsotropic_of_not_badOutside
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
    (p : GoodParam K d) (z : (Fin d → K) × K)
    (hsafe : z ∉ BadOutside p) :
    ¬ LocalParentTotallyIsotropic p z :=
  fun htotal => hsafe (badOutside_of_localParentTotallyIsotropic p z htotal)

end IsotropicKernel
end

/- Research/FiniteAveraging.lean -/
section
namespace IsotropicKernel

/-- Finite double-counting: if every object is selected by at least a `1/Q`
fraction of samples (in cleared cardinal form), then some sample selects at
least a `1/Q` fraction of all objects. -/
theorem exists_sample_many
    {Ω C : Type*} [Fintype Ω] [Nonempty Ω] [Fintype C]
    (Sel : Ω → C → Prop) [DecidableRel Sel]
    (Q : ℕ)
    (hcol : ∀ c : C,
      Fintype.card Ω ≤ Q * (Finset.univ.filter fun ω => Sel ω c).card) :
    ∃ ω : Ω, Fintype.card C ≤
      Q * (Finset.univ.filter fun c => Sel ω c).card := by
  classical
  have hdouble :
      ∑ c : C, (Finset.univ.filter fun ω => Sel ω c).card =
        ∑ ω : Ω, (Finset.univ.filter fun c => Sel ω c).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hlower : Fintype.card C * Fintype.card Ω ≤
      Q * ∑ c : C, (Finset.univ.filter fun ω => Sel ω c).card := by
    calc
      Fintype.card C * Fintype.card Ω = ∑ _c : C, Fintype.card Ω := by simp
      _ ≤ ∑ c : C, Q * (Finset.univ.filter fun ω => Sel ω c).card := by
        exact Finset.sum_le_sum fun c _ => hcol c
      _ = Q * ∑ c : C, (Finset.univ.filter fun ω => Sel ω c).card := by
        rw [Finset.mul_sum]
  by_contra h
  push Not at h
  have hupper : Q * ∑ ω : Ω, (Finset.univ.filter fun c => Sel ω c).card <
      Fintype.card Ω * Fintype.card C := by
    calc
      Q * ∑ ω : Ω, (Finset.univ.filter fun c => Sel ω c).card =
          ∑ ω : Ω, Q * (Finset.univ.filter fun c => Sel ω c).card := by
        rw [Finset.mul_sum]
      _ < ∑ _ω : Ω, Fintype.card C := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro ω _
        exact h ω
      _ = Fintype.card Ω * Fintype.card C := by simp
  rw [hdouble, Nat.mul_comm (Fintype.card C) (Fintype.card Ω)] at hlower
  omega

/-- Range form of finite averaging: uniform embeddings of a parameter type
into the sample space, one for each object, produce one sample lying in many
ranges. -/
theorem exists_sample_in_many_ranges
    {Ω C P : Type*} [Fintype Ω] [Nonempty Ω] [Fintype C] [Fintype P]
    [DecidableEq Ω]
    (e : C → P ↪ Ω) (Q : ℕ)
    (hcard : Fintype.card Ω ≤ Q * Fintype.card P) :
    ∃ ω : Ω, Fintype.card C ≤
      Q * (Finset.univ.filter fun c => ω ∈ Set.range (e c)).card := by
  classical
  let Sel : Ω → C → Prop := fun ω c => ω ∈ Set.range (e c)
  have hevent : ∀ c : C,
      (Finset.univ.filter fun ω => Sel ω c).card = Fintype.card P := by
    intro c
    let image := Finset.univ.image (e c)
    have himage : image = Finset.univ.filter fun ω => Sel ω c := by
      ext ω
      simp [image, Sel, Set.mem_range]
    rw [← himage, Finset.card_image_of_injective Finset.univ (e c).injective]
    simp
  apply exists_sample_many Sel Q
  intro c
  rw [hevent c]
  exact hcard

end IsotropicKernel
end

/- Research/GlobalAssembly.lean -/
section
namespace IsotropicKernel

noncomputable section

/-- Canonical equivalence between the normalized-child coordinates and a
`d+1` element finite type. -/
def optionFinEquiv (d : ℕ) : Option (Fin d) ≃ Fin (d + 1) where
  toFun
    | none => 0
    | some i => i.succ
  invFun := Fin.cases none (fun i => some i)
  left_inv x := by cases x <;> rfl
  right_inv x := Fin.cases rfl (fun _ => rfl) x

/-- The type of `(d+1)`-subsets of an `m`-point ground set. -/
abbrev UniformChildren (m d : ℕ) :=
  {S : Finset (Fin m) // S.card = d + 1}

/-- A deterministic ordering of one child. -/
def childEquiv {m d : ℕ} (S : UniformChildren m d) :
    Option (Fin d) ≃ S.1 :=
  (optionFinEquiv d).trans (Finset.equivFinOfCardEq S.2).symm

/-- A deterministic ordering of the complement of one child. -/
def outsideEquiv {m d : ℕ} (S : UniformChildren m d) :
    Fin (m - (d + 1)) ≃ {v : Fin m // v ∉ S.1} := by
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin, Fintype.card_subtype_compl]
  simp [S.2]

/-- One row/coefficient label. -/
abbrev VertexLabel (K : Type*) (d : ℕ) := (Fin d → K) × K

/-- All labels on an `m`-point ground set. -/
abbrev GlobalSample (K : Type*) (m d : ℕ) := Fin m → VertexLabel K d

/-- Combine a child sample and its outside labels into a global assignment. -/
def assembleGlobal
    {K : Type*} {m d : ℕ} (S : UniformChildren m d)
    (a : ChildSample K d ×
      (Fin (m - (d + 1)) → VertexLabel K d)) :
    GlobalSample K m d := fun v =>
  if hv : v ∈ S.1 then
    let o := (childEquiv S).symm ⟨v, hv⟩
    (a.1.1 o, a.1.2 o)
  else
    a.2 ((outsideEquiv S).symm ⟨v, by simpa using hv⟩)

/-- Recover the child and outside parts of a global assignment. -/
def disassembleGlobal
    {K : Type*} {m d : ℕ} (S : UniformChildren m d)
    (ω : GlobalSample K m d) :
    ChildSample K d × (Fin (m - (d + 1)) → VertexLabel K d) :=
  ((fun o => (ω ((childEquiv S o).1)).1,
    fun o => (ω ((childEquiv S o).1)).2),
   fun i => ω ((outsideEquiv S i).1))

@[simp] theorem assembleGlobal_child
    {K : Type*} {m d : ℕ} (S : UniformChildren m d)
    (a : ChildSample K d ×
      (Fin (m - (d + 1)) → VertexLabel K d))
    (o : Option (Fin d)) :
    assembleGlobal S a (childEquiv S o).1 = (a.1.1 o, a.1.2 o) := by
  simp [assembleGlobal, (childEquiv S o).2]

@[simp] theorem assembleGlobal_outside
    {K : Type*} {m d : ℕ} (S : UniformChildren m d)
    (a : ChildSample K d ×
      (Fin (m - (d + 1)) → VertexLabel K d))
    (i : Fin (m - (d + 1))) :
    assembleGlobal S a (outsideEquiv S i).1 = a.2 i := by
  have hi : (outsideEquiv S i).1 ∉ S.1 := (outsideEquiv S i).2
  rw [assembleGlobal, dite_eq_right hi]

  have hx : (⟨(outsideEquiv S i).1, hi⟩ : {v : Fin m // v ∉ S.1}) =
      outsideEquiv S i := Subtype.ext (by rfl)
  rw [hx, (outsideEquiv S).symm_apply_apply]

@[simp] theorem disassemble_assembleGlobal
    {K : Type*} {m d : ℕ} (S : UniformChildren m d)
    (a : ChildSample K d ×
      (Fin (m - (d + 1)) → VertexLabel K d)) :
    disassembleGlobal S (assembleGlobal S a) = a := by
  apply Prod.ext
  · apply Prod.ext <;> funext o
    · exact congrArg Prod.fst (assembleGlobal_child S a o)
    · exact congrArg Prod.snd (assembleGlobal_child S a o)
  · funext i
    exact assembleGlobal_outside S a i

@[simp] theorem assemble_disassembleGlobal
    {K : Type*} {m d : ℕ} (S : UniformChildren m d)
    (ω : GlobalSample K m d) :
    assembleGlobal S (disassembleGlobal S ω) = ω := by
  funext v
  by_cases hv : v ∈ S.1




  · simp [assembleGlobal, disassembleGlobal, hv]




  · simp [assembleGlobal, disassembleGlobal, hv]

/-- Child/outside decomposition is an actual equivalence, so no sample mass is
lost when the fixed-child count is transported to the common global space. -/
def globalDecompositionEquiv
    {K : Type*} {m d : ℕ} (S : UniformChildren m d) :
    (ChildSample K d ×
      (Fin (m - (d + 1)) → VertexLabel K d)) ≃
      GlobalSample K m d where
  toFun := assembleGlobal S
  invFun := disassembleGlobal S
  left_inv := disassemble_assembleGlobal S
  right_inv := assemble_disassembleGlobal S

/-- Embed the safe favorable fixed-child parameters into common global label
assignments. -/
def safeGlobalEmbedding
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m d : ℕ} (S : UniformChildren m d) :
    SafeGlobalParam K d (m - (d + 1)) ↪ GlobalSample K m d where
  toFun z := assembleGlobal S (safeGlobalParamToSample z)
  inj' := (globalDecompositionEquiv S).injective.comp
    safeGlobalParamToSample_injective

/-- Under the fixed-child density hypotheses, every child embeds at least a
`1/(16q)` share of the common global sample space. -/
theorem globalSample_le_sixteen_q_safeParams
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m d : ℕ} (S : UniformChildren m d) (hd : 0 < d)
    (hqsize : 2 * (d + 1) ≤ Fintype.card K)
    (houtside : 2 * (m - (d + 1)) ≤ (Nat.card K) ^ 2) :
    Nat.card (GlobalSample K m d) ≤
      16 * Fintype.card K *
        Nat.card (SafeGlobalParam K d (m - (d + 1))) := by
  rw [← Nat.card_congr (globalDecompositionEquiv S)]
  rw [Nat.card_prod, Nat.card_fun]
  simpa using sixteen_q_mul_safeGlobal_ge_all hd hqsize houtside

/-- Every safe outside subtype is finite by its injection into the finite
function space. -/
instance safeOutsideFinite
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d t : ℕ} (p : GoodParam K d) : Finite (SafeOutside p t) :=
  Finite.of_injective Subtype.val Subtype.val_injective

noncomputable instance goodParamFintype
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d : ℕ} :
    Fintype (GoodParam K d) := Fintype.ofFinite _

noncomputable instance safeOutsideFintype
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d t : ℕ} (p : GoodParam K d) : Fintype (SafeOutside p t) :=
  Fintype.ofFinite _

noncomputable instance safeGlobalParamFintype
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {d t : ℕ} :
    Fintype (SafeGlobalParam K d t) := Fintype.ofFinite _

/-- Finite averaging supplies one global label assignment that lies in the
safe parameter range for at least a `1/(16q)` fraction of all children. -/
theorem exists_globalSample_many_safe_children
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m d : ℕ} (hd : 0 < d)
    (hqsize : 2 * (d + 1) ≤ Fintype.card K)
    (houtside : 2 * (m - (d + 1)) ≤ (Nat.card K) ^ 2) :
    ∃ ω : GlobalSample K m d,
      Fintype.card (UniformChildren m d) ≤
        (16 * Fintype.card K) *
          (Finset.univ.filter fun S =>
            ω ∈ Set.range (safeGlobalEmbedding S)).card := by
  classical
  let Sel : GlobalSample K m d → UniformChildren m d → Prop :=
    fun ω S => ω ∈ Set.range (safeGlobalEmbedding S)
  apply exists_sample_many Sel (16 * Fintype.card K)
  intro S
  have hcard := globalSample_le_sixteen_q_safeParams S hd hqsize houtside
  let emb : SafeGlobalParam K d (m - (d + 1)) ↪ GlobalSample K m d :=
    safeGlobalEmbedding S
  let image : Finset (GlobalSample K m d) := Finset.univ.image emb
  have himage : image = Finset.univ.filter fun ω => Sel ω S := by
    ext ω
    simp only [image, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, Sel, Set.mem_range]
    exact ⟨fun ⟨p, hp⟩ => ⟨p, by simpa [emb] using hp⟩,
      fun ⟨p, hp⟩ => ⟨p, by simpa [emb] using hp⟩⟩
  rw [← himage, Finset.card_image_of_injective Finset.univ emb.injective]
  simpa [Nat.card_eq_fintype_card] using hcard

end

end IsotropicKernel
end

/- Research/ReindexedKernelCap.lean -/
section
namespace IsotropicKernel

noncomputable section
open scoped BigOperators

/-- Certificate carried by one selected facet in an abstract ordered parent.
The child coordinates are reindexed onto all parent points except the omitted
point `x`; the omitted point's actual label is expressed in the favorable
basis coordinates and is certified safe. -/
structure SelectedCertificate
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (d : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (ω : I → VertexLabel K d) (x : I) where
  param : GoodParam K d
  childIndex : Option (Fin d) ≃ {y : I // y ≠ x}
  outsideCoord : VertexLabel K d
  child_label : ∀ o, ω (childIndex o).1 =
    ((goodParamToSample param).1 o, (goodParamToSample param).2 o)
  outside_label : ω x = outsideActual param outsideCoord
  safe : outsideCoord ∉ BadOutside param

/-- Split a finite sum into the distinguished point and its complement. -/
theorem sum_eq_value_add_sum_ne
    {I M : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid M]
    (f : I → M) (x : I) :
    ∑ i, f i = f x + ∑ y : {y : I // y ≠ x}, f y.1 := by
  have hmem : x ∈ (Finset.univ : Finset I) := Finset.mem_univ x
  have herase := Finset.sum_erase_add (Finset.univ : Finset I) f hmem
  have hsub : ∑ y : {y : I // y ≠ x}, f y.1 =
      ∑ y ∈ (Finset.univ.erase x), f y := by
    symm
    exact Finset.sum_subtype (Finset.univ.erase x) (by simp) f
  rw [← hsub] at herase
  rw [← herase]
  ac_rfl

/-- Extend child coordinates by zero at the omitted parent point. -/
def extendChild
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x)
    (a : Option (Fin d) → K) : I → K := fun y =>
  if h : y = x then 0 else a (c.childIndex.symm ⟨y, h⟩)

@[simp] theorem extendChild_at_omitted
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x)
    (a : Option (Fin d) → K) : extendChild c a x = 0 := by
  simp [extendChild]

@[simp] theorem extendChild_at_child
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x)
    (a : Option (Fin d) → K) (o : Option (Fin d)) :
    extendChild c a (c.childIndex o).1 = a o := by
  have hne : (c.childIndex o).1 ≠ x := (c.childIndex o).2
  simp [extendChild, hne]

/-- Transporting a child-coordinate sum to the parent adds only the omitted
zero coordinate. -/
theorem sum_extendChild
    {K M : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommMonoid M]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x)
    (a : Option (Fin d) → K) (g : I → K → M)
    (hzero : g x 0 = 0) :
    ∑ y, g y (extendChild c a y) =
      ∑ o, g (c.childIndex o).1 (a o) := by
  rw [sum_eq_value_add_sum_ne]
  rw [extendChild_at_omitted, hzero, zero_add]
  rw [← c.childIndex.sum_comp]
  apply Finset.sum_congr rfl
  intro o _
  rw [extendChild_at_child]

/-- Parent row map for an arbitrary common labeling. -/
def globalParentRowMap
    {K : Type*} [Field K] {d : ℕ} {I : Type*} [Fintype I]
    (ω : I → VertexLabel K d) : (I → K) →ₗ[K] (Fin d → K) :=
  Fintype.linearCombination K (fun i => (ω i).1)

/-- Parent diagonal form for an arbitrary common labeling. -/
def globalParentForm
    {K : Type*} [Field K] {d : ℕ} {I : Type*} [Fintype I]
    (ω : I → VertexLabel K d) : LinearMap.BilinForm K (I → K) :=
  LinearMap.mk₂ K
    (fun u v => ∑ i, (ω i).2 * u i * v i)
    (by
      intro u v w
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring)
    (by
      intro a u v
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring)
    (by
      intro u v w
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring)
    (by
      intro a u v
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring)

/-- The global diagonal form is symmetric. -/
theorem globalParentForm_isSymm
    {K : Type*} [Field K] {d : ℕ} {I : Type*} [Fintype I]
    (ω : I → VertexLabel K d) : (globalParentForm ω).IsSymm := by
  constructor
  intro u v
  simp only [globalParentForm, LinearMap.mk₂_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A favorable child certificate transports every child linear combination
to the same combination of the common parent rows. -/
theorem globalParentRowMap_extendChild
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x)
    (a : Option (Fin d) → K) :
    globalParentRowMap ω (extendChild c a) =
      Fintype.linearCombination K (goodParamToSample c.param).1 a := by
  change (∑ y, extendChild c a y • (ω y).1) =
    ∑ o, a o • (goodParamToSample c.param).1 o
  rw [sum_extendChild c a (fun y t => t • (ω y).1) (by simp)]
  apply Finset.sum_congr rfl
  intro o _
  rw [c.child_label o]

/-- Hence one selected certificate makes the common parent row map
surjective. -/
theorem globalParentRowMap_surjective
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (hd : 0 < d) (c : SelectedCertificate K d ω x) :
    Function.Surjective (globalParentRowMap ω) := by
  have hprops := goodParamToSample_properties hd c.param
  intro v
  obtain ⟨a, ha⟩ := hprops.2.2.1 v
  exact ⟨extendChild c a, (globalParentRowMap_extendChild c a).trans ha⟩

/-- The transported normalized null vector. -/
def certificateRelation
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x) : I → K :=
  extendChild c (normalizedNull fun i => (c.param.1 i : K))

/-- It is a parent row relation. -/
theorem certificateRelation_mem_ker
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x) :
    certificateRelation c ∈ LinearMap.ker (globalParentRowMap ω) := by
  rw [LinearMap.mem_ker, certificateRelation,
    globalParentRowMap_extendChild]
  simpa [goodParamToSample, Fintype.linearCombination_apply] using
    (normalizedNull_generatedRows_relation
      (fun i => (c.param.1 i : K)) c.param.2.1.1)

/-- Its omitted coordinate is zero and every other parent coordinate is
nonzero. -/
theorem certificateRelation_unique_zero
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x) :
    certificateRelation c x = 0 ∧
      ∀ y, y ≠ x → certificateRelation c y ≠ 0 := by
  constructor
  · exact extendChild_at_omitted _ _
  · intro y hy
    rw [certificateRelation]
    simp only [extendChild, dite_eq_right hy]
    exact normalizedNull_fullSupport one_ne_zero _
      (fun i => (c.param.1 i).ne_zero) _

/-- The transported relation is isotropic for the common parent form. -/
theorem certificateRelation_isotropic
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x) :
    globalParentForm ω (certificateRelation c) (certificateRelation c) = 0 := by
  simp only [globalParentForm, LinearMap.mk₂_apply]
  rw [certificateRelation]
  rw [sum_extendChild c _
    (fun y t => (ω y).2 * t * t) (by simp)]
  have hiso := c.param.2.2.1.2
  change ((dotProductEquiv K (Option (Fin d)))
    (squaredNormalizedNull c.param.1)) c.param.2.2.1.1 = 0 at hiso
  rw [dotProductEquiv_apply_apply] at hiso
  simp only [dotProduct] at hiso
  simp_rw [c.child_label]
  simpa [squaredNormalizedNull, goodParamToSample, pow_two, mul_assoc,
    mul_comm, mul_left_comm] using hiso

/-- The common parent relation space has dimension two whenever one selected
child supplies surjectivity and the parent has `d+2` coordinates. -/
theorem globalParentKernel_finrank_two
    {K : Type*} [Field K] [Fintype K]
    {d : ℕ} {I : Type*} [Fintype I]
    (ω : I → VertexLabel K d) (hcard : Fintype.card I = d + 2)
    (hsurj : Function.Surjective (globalParentRowMap ω)) :
    Module.finrank K (LinearMap.ker (globalParentRowMap ω)) = 2 := by
  have hrange : LinearMap.range (globalParentRowMap ω) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (globalParentRowMap ω)
  rw [hrange, finrank_top,
    Module.finrank_fintype_fun_eq_card K,
    Module.finrank_fintype_fun_eq_card K, hcard] at hrank
  simp only [Fintype.card_fin] at hrank
  omega

/-- Restriction of the common diagonal form to the parent relation space. -/
def globalKernelForm
    {K : Type*} [Field K] {d : ℕ} {I : Type*} [Fintype I]
    (ω : I → VertexLabel K d) :
    LinearMap.BilinForm K (LinearMap.ker (globalParentRowMap ω)) :=
  (globalParentForm ω).restrict (LinearMap.ker (globalParentRowMap ω))

/-- Coordinate evaluation on the common parent relation space. -/
def globalKernelCoord
    {K : Type*} [Field K] {d : ℕ} {I : Type*} [Fintype I]
    (ω : I → VertexLabel K d) (i : I) :
    LinearMap.ker (globalParentRowMap ω) →ₗ[K] K :=
  (LinearMap.proj i).comp (LinearMap.ker (globalParentRowMap ω)).subtype

/-- The restricted global form remains symmetric. -/
theorem globalKernelForm_isSymm
    {K : Type*} [Field K] {d : ℕ} {I : Type*} [Fintype I]
    (ω : I → VertexLabel K d) : (globalKernelForm ω).IsSymm := by
  constructor
  intro u v
  exact (globalParentForm_isSymm ω).eq u.1 v.1

/-- Transport a full local-parent coordinate vector through a selected
certificate's reindexing. -/
def transportLocalParent
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x)
    (u : LocalParentIndex d → K) : I → K := fun y =>
  if h : y = x then u none else
    u (some (c.childIndex.symm ⟨y, h⟩))

@[simp] theorem transportLocalParent_at_omitted
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x)
    (u : LocalParentIndex d → K) :
    transportLocalParent c u x = u none := by
  simp [transportLocalParent]

@[simp] theorem transportLocalParent_at_child
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x)
    (u : LocalParentIndex d → K) (o : Option (Fin d)) :
    transportLocalParent c u (c.childIndex o).1 = u (some o) := by
  have hne : (c.childIndex o).1 ≠ x := (c.childIndex o).2
  simp [transportLocalParent, hne]

/-- Sum transport for a full local-parent vector. -/
theorem sum_transportLocalParent
    {K M : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommMonoid M]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x)
    (u : LocalParentIndex d → K) (g : I → K → M) :
    ∑ y, g y (transportLocalParent c u y) =
      g x (u none) + ∑ o, g (c.childIndex o).1 (u (some o)) := by
  rw [sum_eq_value_add_sum_ne]
  rw [transportLocalParent_at_omitted]
  rw [← c.childIndex.sum_comp]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  rw [transportLocalParent_at_child]

/-- A local row relation transports to a relation for the common global parent
rows. -/
theorem transportLocalParent_mem_ker
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x)
    (u : LocalParentIndex d → K)
    (hu : IsLocalParentRelation c.param c.outsideCoord u) :
    transportLocalParent c u ∈ LinearMap.ker (globalParentRowMap ω) := by
  rw [LinearMap.mem_ker]
  change (∑ y, transportLocalParent c u y • (ω y).1) = 0
  rw [sum_transportLocalParent c u (fun y t => t • (ω y).1)]
  rw [c.outside_label]
  simp_rw [c.child_label]
  simpa [IsLocalParentRelation, localParentRows, Fintype.sum_option]
    using hu

/-- The common global pairing of transported vectors equals the original
local-parent pairing. -/
theorem globalParentForm_transportLocalParent
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x)
    (u v : LocalParentIndex d → K) :
    globalParentForm ω (transportLocalParent c u)
        (transportLocalParent c v) =
      localParentPair c.param c.outsideCoord u v := by
  simp only [globalParentForm, LinearMap.mk₂_apply]
  rw [sum_transportLocalParent c u
    (fun y t => (ω y).2 * t * transportLocalParent c v y)]
  rw [transportLocalParent_at_omitted]
  simp_rw [transportLocalParent_at_child]
  rw [c.outside_label]
  simp_rw [c.child_label]
  simp [localParentPair, localParentCoeff, outsideActual,
    Fintype.sum_option]

/-- A selected certificate's exact safety condition makes the restricted
common parent form nonzero. -/
theorem globalKernelForm_not_total_of_certificate
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ω : I → VertexLabel K d} {x : I}
    (c : SelectedCertificate K d ω x) :
    ¬ ∀ u v : LinearMap.ker (globalParentRowMap ω),
      globalKernelForm ω u v = 0 := by
  intro htotal
  apply not_localParentTotallyIsotropic_of_not_badOutside
    c.param c.outsideCoord c.safe
  intro u v hu hv
  let gu : LinearMap.ker (globalParentRowMap ω) :=
    ⟨transportLocalParent c u, transportLocalParent_mem_ker c u hu⟩
  let gv : LinearMap.ker (globalParentRowMap ω) :=
    ⟨transportLocalParent c v, transportLocalParent_mem_ker c v hv⟩
  have h := htotal gu gv
  simpa [globalKernelForm, gu, gv,
    globalParentForm_transportLocalParent] using h

/-- Abstract reindexed safe-kernel cap theorem: any collection of parent
facets carrying compatible favorable safe certificates has cardinality at
most two. -/
theorem selectedCertificates_card_le_two
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (ω : I → VertexLabel K d) (selected : Finset I)
    (cert : ∀ x ∈ selected, SelectedCertificate K d ω x)
    (hd : 0 < d) (hcard : Fintype.card I = d + 2)
    (htwo : (2 : K) ≠ 0) :
    selected.card ≤ 2 := by
  by_cases hempty : selected = ∅
  · simp [hempty]
  · have hne : selected.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨x, hx⟩ := hne
    let cx := cert x hx
    let W := LinearMap.ker (globalParentRowMap ω)
    let rel : I → W := fun y =>
      if hy : y ∈ selected then
        ⟨certificateRelation (cert y hy), certificateRelation_mem_ker (cert y hy)⟩
      else 0
    have hfin : Module.finrank K W = 2 := by
      exact globalParentKernel_finrank_two ω hcard
        (globalParentRowMap_surjective hd cx)
    apply uniqueZeroIsotropic_selected_card_le_two
      (globalKernelForm ω) (globalKernelForm_isSymm ω)
      (globalKernelCoord ω) selected rel
    · intro y hy
      simp only [rel, dite_eq_left hy, globalKernelCoord,
        LinearMap.comp_apply, Submodule.coe_subtype]
      exact (certificateRelation_unique_zero (cert y hy)).1
    · intro y hy z hzy
      simp only [rel, dite_eq_left hy, globalKernelCoord,
        LinearMap.comp_apply, Submodule.coe_subtype]
      exact (certificateRelation_unique_zero (cert y hy)).2 z hzy
    · intro y hy
      simp only [rel, dite_eq_left hy, globalKernelForm,
        LinearMap.BilinForm.restrict_apply]
      exact certificateRelation_isotropic (cert y hy)
    · exact hfin
    · exact htwo
    · exact globalKernelForm_not_total_of_certificate cx

end

end IsotropicKernel
end

/- Research/GlobalPaletteCap.lean -/
section
namespace IsotropicKernel

noncomputable section

/-- The `(d+1)`-facet of a `(d+2)`-parent obtained by omitting `x`. -/
def parentFacet {m d : ℕ} (T : Finset (Fin m))
    (hT : T.card = d + 2) (x : T) : UniformChildren m d := by
  refine ⟨T.erase x.1, ?_⟩
  rw [Finset.card_erase_of_mem x.2, hT]
  omega

/-- The subtype of an erased parent is canonically the set of parent points
other than the omitted point. -/
def eraseSubtypeEquiv {α : Type*} [DecidableEq α]
    (T : Finset α) (x : T) :
    (T.erase x.1 : Set α) ≃ {y : T // y ≠ x} where
  toFun y :=
    ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩, by
      intro h
      have := congrArg (fun z : T => z.1) h
      exact (Finset.mem_erase.mp y.2).1 this⟩
  invFun y :=
    ⟨y.1.1, Finset.mem_erase.mpr ⟨by
      intro h
      apply y.2
      exact Subtype.ext h, y.1.2⟩⟩
  left_inv y := Subtype.ext rfl
  right_inv y := Subtype.ext (Subtype.ext rfl)

/-- A child is selected by a global labeling when that labeling lies in the
safe favorable range embedded for the child. -/
def IsRangeSelected
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m d : ℕ} (ω : GlobalSample K m d) (S : UniformChildren m d) : Prop :=
  ω ∈ Set.range (safeGlobalEmbedding S)

/-- Omitted points whose facets are range-selected in one parent. -/
def selectedOmissions
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m d : ℕ} (ω : GlobalSample K m d)
    (T : Finset (Fin m)) (hT : T.card = d + 2) : Finset T := by
  classical
  exact Finset.univ.filter fun x =>
    IsRangeSelected ω (parentFacet T hT x)

/-- A safe global-range witness for one facet produces exactly the abstract
selected certificate required by the reindexed kernel cap theorem. -/
def rangeSelectedCertificate
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m d : ℕ} (ω : GlobalSample K m d)
    (T : Finset (Fin m)) (hT : T.card = d + 2) (x : T)
    (hx : IsRangeSelected ω (parentFacet T hT x)) :
    SelectedCertificate K d (fun y : T => ω y.1) x := by
  let S := parentFacet T hT x
  let gp : SafeGlobalParam K d (m - (d + 1)) := Classical.choose hx
  have hgp : safeGlobalEmbedding S gp = ω := Classical.choose_spec hx
  let ix : Fin (m - (d + 1)) :=
    (outsideEquiv S).symm ⟨x.1, by
      simp [S, parentFacet]⟩
  refine
    { param := gp.1
      childIndex := (childEquiv S).trans (eraseSubtypeEquiv T x)
      outsideCoord := gp.2.1 ix
      child_label := ?_
      outside_label := ?_
      safe := gp.2.2 ix }
  · intro o
    have h := congrFun hgp (childEquiv S o).1
    have hchild := assembleGlobal_child S (safeGlobalParamToSample gp) o
    have hval : (((childEquiv S).trans (eraseSubtypeEquiv T x)) o).1.1 =
        (childEquiv S o).1 := rfl
    change ω (childEquiv S o).1 =
      ((goodParamToSample gp.1).1 o, (goodParamToSample gp.1).2 o)
    rw [← h]
    exact hchild
  · have h := congrFun hgp x.1
    have hix : (outsideEquiv S ix).1 = x.1 := by
      exact congrArg Subtype.val ((outsideEquiv S).apply_symm_apply
        ⟨x.1, by simp [S, parentFacet]⟩)
    have hout := assembleGlobal_outside S (safeGlobalParamToSample gp) ix
    change ω x.1 = outsideActual gp.1 (gp.2.1 ix)
    rw [← h]
    rw [← hix]
    change assembleGlobal S (safeGlobalParamToSample gp)
      (outsideEquiv S ix).1 = outsideActual gp.1 (gp.2.1 ix)
    rw [hout]
    rfl

/-- Every `(d+2)`-parent contains at most two range-selected facets. -/
theorem selectedOmissions_card_le_two
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m d : ℕ} (ω : GlobalSample K m d)
    (T : Finset (Fin m)) (hT : T.card = d + 2)
    (hd : 0 < d) (htwo : (2 : K) ≠ 0) :
    (selectedOmissions ω T hT).card ≤ 2 := by
  classical
  let selected := selectedOmissions ω T hT
  have hcard : Fintype.card T = d + 2 := by simpa using hT
  let cert : ∀ x ∈ selected,
      SelectedCertificate K d (fun y : T => ω y.1) x := by
    intro x hx
    have hx' : x ∈ selectedOmissions ω T hT := hx
    exact rangeSelectedCertificate ω T hT x
      (Finset.mem_filter.mp hx').2
  exact selectedCertificates_card_le_two
    (fun y : T => ω y.1) selected cert hd hcard htwo

/-- The actual finite family of range-selected children. -/
def rangeSelectedFamily
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m d : ℕ} (ω : GlobalSample K m d) : Finset (UniformChildren m d) := by
  classical
  exact Finset.univ.filter (IsRangeSelected ω)

/-- The range-selected family obeys the multiplicity-aware facet cap two in
every parent. -/
theorem rangeSelectedFamily_cap_two
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m d : ℕ} (ω : GlobalSample K m d)
    (hd : 0 < d) (htwo : (2 : K) ≠ 0)
    (T : Finset (Fin m)) (hT : T.card = d + 2) :
    (Finset.univ.filter fun x : T =>
      parentFacet T hT x ∈ rangeSelectedFamily ω).card ≤ 2 := by
  classical
  have heq : (Finset.univ.filter fun x : T =>
      parentFacet T hT x ∈ rangeSelectedFamily ω) =
      selectedOmissions ω T hT := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      rangeSelectedFamily, selectedOmissions]
  rw [heq]
  exact selectedOmissions_card_le_two ω T hT hd htwo

/-- Density and cap combine: one safe-kernel palette retains at least a
`1/(16q)` share of all children and has at most two facets in every parent. -/
theorem exists_dense_rangeSelectedFamily
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {m d : ℕ} (hd : 0 < d) (htwo : (2 : K) ≠ 0)
    (hqsize : 2 * (d + 1) ≤ Fintype.card K)
    (houtside : 2 * (m - (d + 1)) ≤ (Nat.card K) ^ 2) :
    ∃ F : Finset (UniformChildren m d),
      Fintype.card (UniformChildren m d) ≤
        (16 * Fintype.card K) * F.card ∧
      ∀ T : Finset (Fin m), ∀ hT : T.card = d + 2,
        (Finset.univ.filter fun x : T => parentFacet T hT x ∈ F).card ≤ 2 := by
  classical
  obtain ⟨ω, hmass⟩ := exists_globalSample_many_safe_children
    hd hqsize houtside
  refine ⟨rangeSelectedFamily ω, ?_, ?_⟩
  · have hF : rangeSelectedFamily ω =
        Finset.univ.filter fun S =>
          ω ∈ Set.range (safeGlobalEmbedding S) := by
      ext S
      simp only [rangeSelectedFamily, Finset.mem_filter, IsRangeSelected]
    rw [hF]
    exact hmass
  · intro T hT
    exact rangeSelectedFamily_cap_two ω hd htwo T hT

end

end IsotropicKernel
end

/- Research/AsymptoticPalette.lean -/
section
namespace IsotropicKernel

noncomputable section

/-- Bertrand supplies an odd prime field of size at most `4k`; choosing a
quadratic-size ground set turns the general safe-kernel theorem into an
explicit `Omega(1/k)` cap-two daisy palette. -/
theorem exists_linear_density_capTwo_palette
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ (p m : ℕ) (F : Finset (UniformChildren m (k - 1))),
      p.Prime ∧ 2 * k < p ∧ p ≤ 4 * k ∧
      m = p ^ 2 / 2 ∧
      Nat.choose m k ≤ 64 * k * F.card ∧
      ∀ T : Finset (Fin m), ∀ hT : T.card = (k - 1) + 2,
        (Finset.univ.filter fun x : T =>
          parentFacet T hT x ∈ F).card ≤ 2 := by
  obtain ⟨p, hp, hpgt, hple⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * k) (by omega)
  have hp4 : p ≤ 4 * k := by
    calc
      p ≤ 2 * (2 * k) := hple
      _ = 4 * k := by ring
  let : Fact p.Prime := ⟨hp⟩
  let m := p ^ 2 / 2
  have hd : 0 < k - 1 := by omega
  have hqsize : 2 * ((k - 1) + 1) ≤ Fintype.card (ZMod p) := by
    rw [ZMod.card]
    omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hple2 : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have houtside : 2 * (m - ((k - 1) + 1)) ≤
      (Nat.card (ZMod p)) ^ 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    calc
      2 * (m - ((k - 1) + 1)) ≤ 2 * m := by gcongr; omega
      _ ≤ p ^ 2 := by
        exact Nat.mul_div_le (p ^ 2) 2
  obtain ⟨F, hmass, hcap⟩ :=
    exists_dense_rangeSelectedFamily (K := ZMod p) (m := m) (d := k - 1)
      hd htwo hqsize houtside
  refine ⟨p, m, F, hp, hpgt, hp4, rfl, ?_, hcap⟩
  have hcard : Fintype.card (UniformChildren m (k - 1)) = Nat.choose m k := by
    rw [Fintype.card_finset_len]
    simp
    congr 1
    omega
  rw [hcard] at hmass
  calc
    Nat.choose m k ≤ 16 * Fintype.card (ZMod p) * F.card := hmass
    _ = 16 * p * F.card := by rw [ZMod.card]
    _ ≤ 64 * k * F.card := by
      have hcoef : 16 * p ≤ 64 * k := by omega
      exact Nat.mul_le_mul_right F.card hcoef

/-- A version on exactly `2k²` colors, aligned with the existing weighted
half-rainbow coloring theorem. -/
theorem exists_balanced_linear_density_capTwo_palette
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ (p : ℕ) (F : Finset (UniformChildren (2 * k * k) (k - 1))),
      p.Prime ∧ 2 * k < p ∧ p ≤ 4 * k ∧
      Nat.choose (2 * k * k) k ≤ 64 * k * F.card ∧
      ∀ T : Finset (Fin (2 * k * k)), ∀ hT : T.card = (k - 1) + 2,
        (Finset.univ.filter fun x : T =>
          parentFacet T hT x ∈ F).card ≤ 2 := by
  obtain ⟨p, hp, hpgt, hple⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * k) (by omega)
  have hp4 : p ≤ 4 * k := by
    calc
      p ≤ 2 * (2 * k) := hple
      _ = 4 * k := by ring
  let : Fact p.Prime := ⟨hp⟩
  have hd : 0 < k - 1 := by omega
  have hqsize : 2 * ((k - 1) + 1) ≤ Fintype.card (ZMod p) := by
    rw [ZMod.card]
    omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hple2 : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have houtside : 2 * ((2 * k * k) - ((k - 1) + 1)) ≤
      (Nat.card (ZMod p)) ^ 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    have hsquare : (2 * k) * (2 * k) < p * p :=
      Nat.mul_self_lt_mul_self hpgt
    calc
      2 * ((2 * k * k) - ((k - 1) + 1)) ≤ 2 * (2 * k * k) := by
        gcongr
        omega
      _ = (2 * k) * (2 * k) := by ring
      _ ≤ p ^ 2 := by simpa [pow_two] using hsquare.le
  obtain ⟨F, hmass, hcap⟩ :=
    exists_dense_rangeSelectedFamily (K := ZMod p)
      (m := 2 * k * k) (d := k - 1) hd htwo hqsize houtside
  refine ⟨p, F, hp, hpgt, hp4, ?_, hcap⟩
  have hcard : Fintype.card (UniformChildren (2 * k * k) (k - 1)) =
      Nat.choose (2 * k * k) k := by
    rw [Fintype.card_finset_len]
    simp
    congr 1
    omega
  rw [hcard] at hmass
  calc
    Nat.choose (2 * k * k) k ≤ 16 * Fintype.card (ZMod p) * F.card := hmass
    _ = 16 * p * F.card := by rw [ZMod.card]
    _ ≤ 64 * k * F.card := by
      have hcoef : 16 * p ≤ 64 * k := by omega
      exact Nat.mul_le_mul_right F.card hcoef

end

end IsotropicKernel
end

/-!
# From Blair's palette to a positive lower bound

Convert the construction on 2j² colors to Hamilton's simplex families.
The loss from repeated colors in the independent labeling is at most 1/2.
-/

namespace Erdos538.Revision
open IsotropicKernel Finset Filter Real Asymptotics
open scoped Topology
noncomputable section
private theorem exists_erase_eq {ι : Type*} [DecidableEq ι] {e T : Finset ι}
    (he : e ⊆ T) (hc : e.card + 1 = T.card) : ∃ v ∈ T, T.erase v = e := by
  obtain ⟨v, hv, rfl⟩ := exists_eq_insert_iff.mpr ⟨he, hc⟩
  exact ⟨v, mem_insert_self _ _, erase_insert hv⟩


theorem palette_density {r j : ℕ} (hr : 2 ≤ r) (hj : 2 ≤ j) :
    1 ≤ 64 * (j : ℝ) * (turanDensityFinite r j (2*j*j) : ℝ) := by
  obtain ⟨_,F,_,_,_,hc,hcap⟩ := exists_balanced_linear_density_capTwo_palette j hj
  let m := 2*j*j
  let H : Finset (Finset (Fin m)) := F.image Subtype.val
  have hcard : H.card = F.card := card_image_of_injective F Subtype.val_injective
  have hadm : IsSimplexAdmissible r j m H := by
    constructor
    · intro e he
      obtain ⟨s,_,rfl⟩ := mem_image.mp he
      exact s.2.trans (by omega)
    · intro T hT
      have hT' : T.card = (j-1)+2 := by omega
      let S := univ.filter (fun x : T => parentFacet T hT' x ∈ F)
      have hs : S.card ≤ 2 := hcap T hT'
      have hsub : H.filter (· ⊆ T) ⊆ S.image (fun x => T.erase x.1) := by
        intro e he
        obtain ⟨he,hsub⟩ := mem_filter.mp he
        obtain ⟨s,hsF,rfl⟩ := mem_image.mp he
        obtain ⟨x,hx,hxs⟩ := exists_erase_eq hsub (by rw [hT,s.2]; omega)
        have heq : parentFacet T hT' ⟨x,hx⟩ = s := Subtype.ext hxs
        exact mem_image.mpr ⟨⟨x,hx⟩, mem_filter.mpr
          ⟨mem_univ _, heq.symm ▸ hsF⟩, hxs⟩
      exact (card_le_card hsub).trans (card_image_le.trans (hs.trans hr))
  have hm : j ≤ m := by unfold m; nlinarith
  have hn := card_le_turanDensityFinite_mul hadm hm
  rw [hcard] at hn
  have hc' : (m.choose j : ℝ) ≤ 64 * (j : ℝ) * (F.card : ℝ) := by exact_mod_cast hc
  have hp : (0 : ℝ) < m.choose j := by exact_mod_cast Nat.choose_pos hm
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul, mul_assoc (64 * (j : ℝ))]
  exact hc'.trans (mul_le_mul_of_nonneg_left hn (by positivity))

theorem density_floor {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) :
    1/128 ≤ normalizedDensity r j := by
  by_cases hj' : j = 1
  · subst j
    norm_num [normalizedDensity, turanLim_one hr]
  have hm : j ≤ 2*j*j := by nlinarith
  have hj0 : (0 : ℝ) < j := by positivity
  have h := finite_comparison hr (by positivity : 0 < 2*j*j) hm
  have hb : (j.choose 2 : ℝ) / ↑(2*j*j : ℕ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [show (j.choose 2 : ℝ) ≤ (j : ℝ)^2 by exact_mod_cast Nat.choose_le_pow j 2]
  have hd : (turanDensityFinite r j (2*j*j) : ℝ) * (1/2) ≤ turanLim r j :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (turanDensityFinite_nonneg ..)) h
  unfold normalizedDensity
  linarith [palette_density hr (show 2 ≤ j by omega), mul_le_mul_of_nonneg_left hd hj0.le]

theorem mass_liminf_pos {r : ℕ} (hr : 2 ≤ r) :
    1/128 ≤ liminf (normalizedMass r) atTop := by
  rw [(extreme_limits hr).1.1]
  apply le_liminf_of_le (density_bounded r).1.isCoboundedUnder_ge
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  exact density_floor hr hj

/-- The convergence premise may be stated without any positivity assumption. -/
theorem leading_constant_exists_iff {r : ℕ} (hr : 2 ≤ r) :
    (∃ C : ℝ, 0 < C ∧ maxMass r ~[atTop] (fun N => C * log (N : ℝ) / scale N)) ↔
    (∃ C : ℝ, Tendsto (normalizedCoeff r) atTop (𝓝 C)) := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨C, (leading_constant_iff hr hC).mp h⟩
  · rintro ⟨C,h⟩
    have hc := mass_liminf_pos hr
    rw [((leading_limit_iff hr C).mpr h).liminf_eq] at hc
    have hp : 0 < C := by linarith
    exact ⟨C,hp,(leading_constant_iff hr hp).mpr h⟩

end
end Erdos538.Revision

/-!
# Amplification by permutation and a uniform lower bound

The permutation count below comes from Hamilton, HarmonicTransfer.lean.
-/
namespace Erdos538.Revision
open Finset Filter Real Asymptotics
open scoped Topology
noncomputable section

/-- Each target of the same size has equally many permutation preimages. -/
private theorem atomPermCount {m : ℕ} (s : Finset (Fin m)) (H : Finset (Finset (Fin m)))
    (hH : ∀ t ∈ H, t.card = s.card) (d : ℝ)
    (hd : (H.card : ℝ) = d * (m.choose s.card : ℝ)) :
    ((univ.filter (fun σ : Equiv.Perm (Fin m) => s.map σ.toEmbedding ∈ H)).card : ℝ) =
      d * Fintype.card (Equiv.Perm (Fin m)) := by
  classical
  let f (σ : Equiv.Perm (Fin m)) := s.map σ.toEmbedding
  let k := (univ.filter (fun σ => f σ = s)).card
  have hfiber (t : Finset (Fin m)) (ht : t.card = s.card) :
      (univ.filter (fun σ => f σ = t)).card = k := by
    let e := Finset.equivOfCardEq ht
    let τ := e.extendSubtype
    have hts : t.map τ.toEmbedding = s := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
        exact e.extendSubtype_mem y hy
      · simp [ht]
    apply card_equiv (Equiv.mulLeft τ)
    intro σ
    change (σ ∈ univ.filter (fun g => f g = t)) ↔
      τ * σ ∈ univ.filter (fun g => f g = s)
    simp only [mem_filter, mem_univ, true_and]
    have hcomp : f (τ * σ) = (f σ).map τ.toEmbedding := by
      change s.map _ = (s.map _).map _
      rw [Finset.map_map]
      rfl
    rw [hcomp, ← hts, Finset.map_inj]
  have hcount (G : Finset (Finset (Fin m))) (hG : ∀ t ∈ G, t.card = s.card) :
      (univ.filter (fun σ => f σ ∈ G)).card = G.card * k := by
    rw [← sum_card_fiberwise_eq_card_filter]
    exact sum_const_nat fun t ht => hfiber t (hG t ht)
  let J := (univ : Finset (Fin m)).powersetCard s.card
  have hall := hcount J fun t ht => (mem_powersetCard.mp ht).2
  have hfull : univ.filter (fun σ => f σ ∈ J) = univ := by ext; simp [J, f]
  rw [hfull, card_univ] at hall
  have htotal : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) = (m.choose s.card : ℝ) * k := by
    exact_mod_cast (by simpa [J] using hall : Fintype.card (Equiv.Perm (Fin m)) = m.choose s.card * k)
  change ((univ.filter (fun σ => f σ ∈ H)).card : ℝ) = _
  rw [hcount H hH, Nat.cast_mul, hd, htotal, mul_assoc]

private theorem le_turanLim {r j : ℕ} {a : ℝ}
    (h : ∀ m : ℕ, j ≤ m → a ≤ (turanDensityFinite r j m : ℝ)) : a ≤ turanLim r j := by
  let : Nonempty {m : ℕ // j ≤ m} := ⟨⟨j, le_rfl⟩⟩
  exact le_ciInf fun m ↦ h m m.2


private theorem perm_select {j m : ℕ} (T H : Finset (Finset (Fin m)))
    (hT : ∀ s ∈ T, s.card = j) (hH : ∀ s ∈ H, s.card = j)
    (d : ℝ) (hd : (H.card : ℝ) = d * (m.choose j : ℝ)) :
    ∃ σ : Equiv.Perm (Fin m),
      (T.card : ℝ) * d ≤ ((T.filter fun s => s.map σ.toEmbedding ∈ H).card : ℝ) := by
  classical
  by_contra! h
  have hh := sum_lt_sum_of_nonempty (univ_nonempty (α := Equiv.Perm (Fin m)))
    (fun σ _ => h σ)
  have he (σ : Equiv.Perm (Fin m)) :
      ((T.filter fun s => s.map σ.toEmbedding ∈ H).card : ℝ) =
      ∑ s ∈ T, if s.map σ.toEmbedding ∈ H then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [he] at hh
  rw [sum_comm] at hh
  have hc (s : Finset (Fin m)) (hs : s ∈ T) :
      (∑ σ : Equiv.Perm (Fin m), if s.map σ.toEmbedding ∈ H then (1 : ℝ) else 0) =
      d * Fintype.card (Equiv.Perm (Fin m)) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact atomPermCount s H (by simpa only [hT _ hs] using hH) d (by rwa [hT _ hs])
  rw [sum_congr rfl hc, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at hh
  linarith

theorem finite_boost {r j m : ℕ} (hm : j ≤ m) :
    let a : ℝ := turanDensityFinite r j m
    a + (1-a) * (turanDensityFinite 2 j m : ℝ) ≤ (turanDensityFinite (r+2) j m : ℝ) := by
  classical
  obtain ⟨A,hA,hca⟩ := exists_simplexAdmissible_attainer r j m
  obtain ⟨B,hB,hcb⟩ := exists_simplexAdmissible_attainer 2 j m
  let J := (univ : Finset (Fin m)).powersetCard j
  have hs : A ⊆ J := fun s h => mem_powersetCard.mpr ⟨subset_univ _, hA.1 s h⟩
  let T := J \ A
  have hT (s) (h : s ∈ T) : s.card = j :=
    (mem_powersetCard.mp (mem_sdiff.mp h).1).2
  obtain ⟨σ,hσ⟩ := perm_select T B hT hB.1 _ hcb
  let C := T.filter fun s => s.map σ.toEmbedding ∈ B
  have hdis : Disjoint A C := disjoint_left.2 fun _ ha hc =>
    (mem_sdiff.mp (mem_filter.mp hc).1).2 ha
  have hadm : IsSimplexAdmissible (r+2) j m (A ∪ C) := by
    constructor
    · intro s h
      rcases mem_union.mp h with ha|hc
      · exact hA.1 s ha
      · exact hT s (mem_filter.mp hc).1
    · intro U hU
      rw [filter_union]
      refine (card_union_le _ _).trans (Nat.add_le_add (hA.2 U hU) ?_)
      refine (card_le_card_of_injOn (fun s => s.map σ.toEmbedding) ?_ ?_).trans
        (hB.2 (U.map σ.toEmbedding) (by rwa [card_map]))
      · intro s h
        obtain ⟨hc,hu⟩ := mem_filter.mp (mem_coe.mp h)
        exact mem_filter.mpr ⟨(mem_filter.mp hc).2, map_subset_map.mpr hu⟩
      · exact fun _ _ _ _ he => map_inj.mp he
  have hu := card_le_turanDensityFinite_mul hadm hm
  rw [card_union_of_disjoint hdis, Nat.cast_add, hca] at hu
  have ht : (T.card : ℝ) = (m.choose j : ℝ) - (A.card : ℝ) := by
    rw [show T = J \ A from rfl, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
    simp [J]
  rw [ht, hca] at hσ
  change _ ≤ (C.card : ℝ) at hσ
  dsimp only
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < m.choose j by exact_mod_cast Nat.choose_pos hm)
  linarith only [hu,hσ]

theorem amplified_density {j m : ℕ} (hj : 1 ≤ j) (hm : j ≤ m) (k s : ℕ) :
    min (1/2 : ℝ) ((k : ℝ)/(256*j)) ≤ (turanDensityFinite (s+2*k) j m : ℝ) := by
  have hp : (0 : ℝ) < j := by positivity
  induction k with
  | zero => simpa using turanDensityFinite_nonneg s j m
  | succ k ih =>
    let a : ℝ := turanDensityFinite (s+2*k) j m
    let b : ℝ := turanDensityFinite 2 j m
    have hu : a + (1-a)*b ≤ (turanDensityFinite (s+2*(k+1)) j m : ℝ) := by
      rw [show s + 2*(k+1) = s + 2*k + 2 by omega]
      exact finite_boost hm
    have hb : (1 : ℝ)/(256*j) ≤ b/2 := by
      have hh := density_floor (r := 2) le_rfl hj
      unfold normalizedDensity at hh
      have hh' : turanLim 2 j ≤ b := turanLim_le_finite _ _ _ hm
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hh' hp.le]
    refine le_trans ?_ hu
    by_cases h : 1/2 ≤ a
    · have ha : a ≤ 1 := turanDensityFinite_le_one ..
      have hn : 0 ≤ b := turanDensityFinite_nonneg ..
      exact (min_le_left ..).trans (h.trans
        (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha) hn)))
    · have ih' : (k : ℝ)/(256*j) ≤ a := (min_le_iff.mp ih).resolve_left h
      refine (min_le_right ..).trans ?_
      rw [Nat.cast_add, Nat.cast_one, add_div]
      have hn : 0 ≤ b := turanDensityFinite_nonneg ..
      nlinarith only [ih',hb,mul_le_mul_of_nonneg_right (le_of_not_ge h) hn]

theorem cap_density {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) :
    capScale r j ≤ 768 * turanLim r j := by
  rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 768)]
  apply le_turanLim
  intro m hm
  have hb := amplified_density hj hm (r/2) (r%2)
  rw [Nat.mod_add_div] at hb
  refine le_trans (le_min ?_ ?_) hb
  · have hh : capScale r j ≤ 1 := min_le_left ..
    linarith
  · have hh : capScale r j ≤ (r : ℝ)/j := min_le_right ..
    have hc : (r : ℝ) ≤ 3 * (↑(r/2 : ℕ) : ℝ) := by
      exact_mod_cast (show r ≤ 3*(r/2) by omega)
    refine le_trans (div_le_div_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 768)) ?_
    have hp : (0 : ℝ) < j := by positivity
    field_simp
    linarith


theorem average_cap : ∀ᶠ t : ℝ in atTop, ∀ r : ℕ, 2 ≤ r →
    exp (-t/16) ≤ (1/t) * smoothedTuran r t ∧
    capScale r t ≤ 3072 * smoothedTuran r t := by
  obtain ⟨t₀,ht₀,hlo⟩ := smoothedTuran_lower_bound
  have he : Tendsto (fun t : ℝ => t^3 * exp (-(1/16)*t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (1/16) (by norm_num)
  filter_upwards [eventually_ge_atTop t₀, he.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/16 by norm_num))] with t ht ht'
  intro r hr
  have hp : 0 < t := by linarith
  have hx : exp (-t/16) ≤ (1/t) * smoothedTuran r t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hlo _ ht r hr) (by positivity))
    change t^3 * exp (-(1/16)*t) < 1/16 at ht'
    rw [show -(1/16)*t = -(t/16) by ring] at ht'
    field_simp
    linarith
  refine ⟨hx, ?_⟩
  have hex : exp (-t/16) ≤ smoothedTuran r t :=
    hx.trans (mul_le_of_le_one_left (smoothedTuran_nonneg r hp.le)
      ((div_le_one hp).2 (by linarith)))
  let j := ⌈t+t/2⌉₊
  have hj : t+t/2 ≤ (j : ℝ) := Nat.le_ceil _
  have hj' : (j : ℝ) < t+t/2+1 := Nat.ceil_lt_add_one (by positivity)
  have hjp : (0 : ℝ) < j := by linarith
  have hj1 : 1 ≤ j := Nat.succ_le_of_lt (by exact_mod_cast hjp)
  have hh := avg_lower (j := j) hr (show 0 < t/2 by positivity) le_rfl hj
  rw [show -(t/2)^2/(4*t) = -t/16 by field_simp; ring] at hh
  have hb : capScale r t ≤ 2 * capScale r j := by
    unfold capScale
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    refine le_min ((min_le_left ..).trans (by norm_num)) ((min_le_right ..).trans ?_)
    rw [← mul_div_assoc, div_le_div_iff₀ hp hjp]
    linarith [mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ 2*t by linarith)
      (Nat.cast_nonneg (α := ℝ) r)]
  linarith only [hb, cap_density hr hj1, hh, hex]

/-- A relative error rate smaller than Hamilton's by a factor √(log t). -/
def rate (t : ℝ) := log t / √t

theorem rate_zero : Tendsto rate atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop 1
    (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero
  exact h.congr fun t => by simp [rate, sqrt_eq_rpow]

theorem inv_le_rate {t : ℝ} (ht : 1 ≤ t) (hl : 1 ≤ log t) : 1/t ≤ rate t := by
  have hs : √t ≤ t := (sqrt_le_left (by linarith)).2 (by nlinarith)
  exact (one_div_le_one_div_of_le (sqrt_pos.2 (by linarith)) hs).trans
    (div_le_div_of_nonneg_right hl (sqrt_nonneg _))

theorem relative_stability (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ∃ C t₀ : ℝ, 0 < C ∧ 4 ≤ t₀ ∧
      ∀ t ≥ t₀, ∀ v : ℝ, |v-t| ≤ A * log t →
        ∀ h : ℕ, (h : ℝ) ≤ B * log t →
          ∀ r : ℕ, 2 ≤ r →
            |smoothedTuranShift r h v - smoothedTuran r t| ≤
              C * rate t * smoothedTuran r t := by
  have h := isLittleO_log_id_atTop.bound (show 0 < (2*A+1)⁻¹ by positivity)
  obtain ⟨t₀,h₀⟩ := eventually_atTop.1
    (average_cap.and (h.and (tendsto_log_atTop.eventually_ge_atTop 1)))
  refine ⟨8*3072*(A+B)+2,max 4 t₀,by positivity,le_max_left ..,?_⟩
  intro t ht v hv k hk r hr
  obtain ⟨hbase,hlog,hl⟩ := h₀ t ((le_max_right ..).trans ht)
  have ht4 : 4 ≤ t := (le_max_left ..).trans ht
  have hp : 0 < t := by linarith
  have hl0 : 0 ≤ log t := by linarith
  change ‖log t‖ ≤ (2*A+1)⁻¹ * ‖t‖ at hlog
  rw [norm_of_nonneg hl0, norm_of_nonneg hp.le, inv_mul_eq_div,
    le_div_iff₀ (show 0 < 2*A+1 by positivity)] at hlog
  have hv' : t/2 ≤ v := by linarith [(abs_le.mp hv).1]
  obtain ⟨hex,hcap⟩ := hbase r hr
  have he := hex.trans (mul_le_mul_of_nonneg_right (inv_le_rate (by linarith) hl)
    (smoothedTuran_nonneg r hp.le))
  have hs : (|v-t| + k) / √t ≤ (A+B)*rate t := by
    rw [rate, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sqrt_nonneg _)
  have hh := mul_le_mul hcap hs (by positivity) (by
    exact mul_nonneg (by norm_num) (smoothedTuran_nonneg r hp.le))
  exact (poisson_stability hp hv' r k).trans (by linarith only [he,hh])

end
end Erdos538.Revision

/-!
# Uniform all-prime quantitative theorem

This step adapts Christopher Hamilton's Theorem1.lean (MIT). The harmonic
estimates and factorization are unchanged. The new relative_stability bound
uses the cap-two construction and the explicit change-of-law estimates.
-/
namespace Erdos538.Revision
open Real Asymptotics Filter
open scoped Topology
private theorem harmonic_pos {N : ℕ} (hN : 1 ≤ N) : 0 < harmonicReal N := by
  have h : (1 : ℝ) / (1 : ℕ) ≤ harmonicReal N :=
    Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
      (fun _ _ => by positivity) (Finset.mem_Icc.2 ⟨le_rfl, hN⟩)
  norm_num at h
  linarith

theorem erdos_538_improved :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ r : ℕ, 2 ≤ r →
      |maxMass r N - erdos_538.answer r N| ≤
        C * rate (Real.log (Real.log (N : ℝ))) * erdos_538.answer r N := by
  obtain ⟨C_v, hCv, hv⟩ := middleMass_sub_log_log_le
  obtain ⟨C_u, hCu, hu⟩ := maxMass_div_harmonic_le
  obtain ⟨C_h, C_l, hCh, hCl, hlow⟩ := smoothedTuranShift_le_maxMass_div_harmonic
  obtain ⟨C_w, t_w, hCw, _, hwin⟩ := relative_stability C_v C_h hCv.le hCh.le
  obtain ⟨C_f, t_f, hCf, _, hent⟩ := exp_neg_mul_entireF_approx
  obtain ⟨t_b, ht_b, hbase⟩ := smoothedTuran_lower_bound
  obtain ⟨C_m, hCm, hharm⟩ := harmonicReal_sub_log_bounded
  let K := C_w + 16 * (C_u + C_l)
  refine ⟨2 * (2 * K + C_m + C_f), by unfold K; positivity, ?_⟩
  have hsmall := (rate_zero.comp scale_atTop).const_mul C_f
  rw [mul_zero] at hsmall
  filter_upwards [hv, hu, hlow, eventually_ge_atTop (2 : ℕ),
    scale_atTop.eventually_ge_atTop (max t_b (max t_w t_f)),
    (tendsto_log_atTop.comp scale_atTop).eventually_ge_atTop 1,
    hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    harmonicReal_mul_exp_neg_log_log_tendsto.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))]
    with N hvN huN ⟨h, hhN, hlN⟩ hN ht hl hs hA2
  intro r hr
  let t := log (log (N : ℝ))
  let H := harmonicReal N
  let E := erdos_538.answer r N
  let U := smoothedTuran r t
  let X := maxMass r N / H
  let Z := exp (-t) * E
  let B := H * exp (-t)
  change 1 ≤ log t at hl
  have htb : t_b ≤ t := (le_max_left ..).trans ht
  have htw : t_w ≤ t := (le_max_left ..).trans ((le_max_right ..).trans ht)
  have htf : t_f ≤ t := (le_max_right ..).trans ((le_max_right ..).trans ht)
  have ht4 : 4 ≤ t := ht_b.trans htb
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hH : 0 < H := harmonic_pos (by omega)
  have hU : 0 ≤ U := smoothedTuran_nonneg r ht0.le
  have hld : 0 ≤ rate t := le_trans (by positivity) (inv_le_rate ht1 hl)
  have hpos : 0 ≤ rate t * U := mul_nonneg hld hU
  have he (c : ℝ) (hc : 0 ≤ c) : c / t ^ 8 ≤ (16 * c) * (rate t * U) := by
    calc
      _ ≤ c / t ^ 3 := div_le_div_of_nonneg_left hc (by positivity)
        (pow_le_pow_right₀ ht1 (by decide))
      _ = (16 * c) * ((1 / t) * (1 / (16 * t ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (inv_le_rate ht1 hl) (hbase t htb r hr) (by positivity) hld)
        (by positivity)
  have hup := hwin t htw (middleMass N) hvN 0
    (by simpa using mul_nonneg hCh.le (show 0 ≤ log t by linarith only [hl])) r hr
  change |smoothedTuran r (middleMass N) - U| ≤ _ at hup
  have hdn := hwin t htw (middleMass N) hvN h hhN r hr
  have hx : |X - U| ≤ K * (rate t * U) := by
    have hupperN := huN r hr
    change X ≤ smoothedTuran r (middleMass N) + C_u / t ^ 8 at hupperN
    have hlowN := hlN r hr
    change smoothedTuranShift r h (middleMass N) - C_l / t ^ 8 ≤ X at hlowN
    rw [abs_le] at hup hdn ⊢
    constructor <;> dsimp only [K] <;> linarith only
      [hupperN, hlowN, hup.1, hup.2, hdn.1, hdn.2, he C_u hCu.le, he C_l hCl.le,
       mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hCu.le) hpos,
       mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hCl.le) hpos]
  have hz : |Z - U| ≤ C_f * (rate t * U) := by
    refine (hent t htf r hr).trans ?_
    rw [show C_f / t = C_f * (1 / t) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (inv_le_rate ht1 hl) hU) hCf.le
  have hzlo : U ≤ 2 * Z := by
    have hp := mul_le_mul_of_nonneg_right (le_of_lt hs) hU
    have hh := (abs_le.mp hz).1
    change (C_f * rate t) * U ≤ (1 / 2) * U at hp
    linarith only [hp, hh]
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hb : |B - 1| ≤ C_m * rate t := by
    have hEq : B - 1 = (H - log (N : ℝ)) * exp (-t) := by
      have hh : log (N : ℝ) * exp (-t) = 1 := by
        rw [exp_neg, show t = log (log (N : ℝ)) from rfl, exp_log hlog, mul_inv_cancel₀ hlog.ne']
      linarith only [hh, show B = H * exp (-t) from rfl,
        sub_mul H (log (N : ℝ)) (exp (-t))]
    have hd : exp (-t) ≤ rate t := (calc
      exp (-t) = 1 / exp t := by rw [exp_neg, one_div]
      _ ≤ 1 / t := one_div_le_one_div_of_le ht0 (by linarith [add_one_le_exp t])
      _ ≤ _ := inv_le_rate ht1 hl)
    rw [hEq, abs_mul, abs_of_nonneg (exp_nonneg _)]
    exact mul_le_mul (hharm N (by omega)) hd (exp_nonneg _) hCm.le
  have hB : 0 ≤ B := mul_nonneg hH.le (exp_nonneg _)
  have hBX : B * X = exp (-t) * maxMass r N := by
    dsimp [B, X]
    field_simp [hH.ne']
  have hb2 : B ≤ 2 := le_of_lt hA2
  have hdiff : |B * X - Z| ≤ (2 * K + C_m + C_f) * (rate t * U) := calc
    _ ≤ |B * X - B * U| + |B * U - U| + |U - Z| :=
      (abs_sub_le _ U _).trans (add_le_add (abs_sub_le _ (B * U) _) le_rfl)
    _ = B * |X - U| + |B - 1| * U + |Z - U| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hB, ← sub_one_mul, abs_mul, abs_of_nonneg hU, abs_sub_comm U Z]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hb hU
      have hx' := mul_le_mul hb2 hx (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [hh, hx', hz]
  have hres := hdiff.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hzlo hld) (show 0 ≤ 2 * K + C_m + C_f by unfold K; positivity))
  rw [hBX, show Z = exp (-t) * E from rfl, ← mul_sub, abs_mul, abs_of_pos (exp_pos _)] at hres
  change _ ≤ (2 * (2 * K + C_m + C_f)) * rate t * E
  apply le_of_mul_le_mul_left _ (exp_pos (-t))
  convert hres using 1
  ring

end Erdos538.Revision

/-!
# Restricted prime multipliers

This development generalizes the occurrence-set and averaging arguments
from Christopher Hamilton's HarmonicTransfer.lean (MIT).
-/

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

def reps (P : Set ℕ) (A : Finset ℕ) (m : ℕ) :=
  (representations A m).filter (fun x => x.1 ∈ P)

def feasible (P : Set ℕ) (r N : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧ ∀ m : ℕ, (reps P A m).card ≤ r

def mass (P : Set ℕ) (r N : ℕ) : ℝ :=
  sSup ((fun A => (reciprocalMass A : ℝ)) '' {A : Finset ℕ | feasible P r N A})

theorem mass_univ (r N : ℕ) : mass Set.univ r N = maxMass r N := by
  simp [mass, feasible, reps, maxMass, Admissible]

def primes (P : Set ℕ) (N : ℕ) := (Icc 1 N).filter (fun p => p.Prime ∧ p ∈ P)

def intensity (P : Set ℕ) (N : ℕ) := ∑ p ∈ primes P N, (1 : ℝ) / p

variable (P : Set ℕ)

def omega (n : ℕ) : ℕ := ∑ p ∈ (n.primeFactors.filter (· ∈ P)), n.factorization p

private def atomSet (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.primeFactors.filter (· ∈ P)).biUnion fun p => (Icc 1 (n.factorization p)).image (Prod.mk p)

private theorem atomMem {n p k : ℕ} :
    (p, k) ∈ atomSet P n ↔ p ∈ P ∧ 1 ≤ k ∧ k ≤ n.factorization p := by
  simp only [atomSet, mem_biUnion, mem_filter, mem_image, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨_,hp⟩, _, hk, rfl, rfl⟩
    exact ⟨hp,hk⟩
  · intro hk
    have hp : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
    exact ⟨p, ⟨hp,hk.1⟩, k, hk.2, rfl, rfl⟩

private theorem atomCard (n : ℕ) : (atomSet P n).card = omega P n := by
  unfold atomSet omega
  rw [card_biUnion]
  · apply sum_congr rfl
    intro p _
    rw [card_image_of_injective _ (Prod.mk_right_injective p), Nat.card_Icc]
    omega
  · intro p _ q _ hpq
    apply disjoint_left.mpr
    rintro _ hx hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    obtain ⟨l, _, h⟩ := mem_image.mp hy
    exact hpq (congrArg Prod.fst h).symm

private theorem atomDelete {p a m : ℕ} (hp : p.Prime) (hP : p ∈ P) (ha : 1 ≤ a) (hm : m = p * a) :
    (p, m.factorization p) ∈ atomSet P m ∧
      atomSet P a = (atomSet P m).erase (p, m.factorization p) := by
  have hf := Nat.factorization_mul hp.ne_zero (show a ≠ 0 by omega)
  rw [← hm, hp.factorization] at hf
  have ht : m.factorization p = 1 + a.factorization p := by simp [hf]
  refine ⟨(atomMem P).mpr ⟨hP,by omega, le_rfl⟩, ?_⟩
  ext ⟨q, k⟩
  simp only [mem_erase, atomMem, ne_eq, Prod.mk.injEq]
  by_cases h : q = p
  · subst q
    simp only [true_and, ht,hP]
    omega
  · simp [h, hf, Finsupp.single_eq_of_ne h]

private def atomUniverse (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 (N ^ 2)).filter Nat.Prime) ×ˢ Icc 1 (Nat.log 2 (N ^ 2) + 1)

private theorem atomSubset {n N : ℕ} (hn : n ≤ N ^ 2) : atomSet P n ⊆ atomUniverse N := by
  rintro ⟨p, k⟩ hk
  obtain ⟨_,hk₁, hk₂⟩ := (atomMem P).mp hk
  have hp : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpow : 2 ^ n.factorization p ≤ N ^ 2 :=
    (Nat.pow_le_pow_left hprime.two_le _).trans ((Nat.ordProj_le p
      (Nat.mem_primeFactors.mp hp).2.2).trans hn)
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨hprime.pos, (Nat.le_of_mem_primeFactors hp).trans hn⟩, hprime⟩,
    mem_Icc.mpr ⟨hk₁, (hk₂.trans (Nat.le_log_of_pow_le (by decide) hpow)).trans (Nat.le_succ _)⟩⟩

private def atomFin (N n : ℕ) : Finset (Fin (atomUniverse N).card) :=
  ((atomSet P n).subtype (· ∈ atomUniverse N)).map (atomUniverse N).equivFin.toEmbedding

private theorem atomFinCard {n N : ℕ} (hn : n ≤ N ^ 2) :
    (atomFin P N n).card = (atomSet P n).card := by
  simpa only [atomFin, card_map] using congrArg card (subtype_map_of_mem (atomSubset P hn))

private theorem atomFinFaithful {a b N : ℕ} (ha : a ≤ N ^ 2) (hb : b ≤ N ^ 2)
    (h : atomFin P N a = atomFin P N b) : atomSet P a = atomSet P b := by
  have hs := (map_injective _ h)
  rw [← subtype_map_of_mem (atomSubset P ha), ← subtype_map_of_mem (atomSubset P hb), hs]

private theorem atomRep {A : Finset ℕ} {m : ℕ} {x : ℕ × ℕ} (hx : x ∈ reps P A m) :
    x.2 ∈ A ∧ x.1.Prime ∧ m = x.1 * x.2 := by
  have hy := mem_filter.mp (mem_filter.mp hx).1
  exact ⟨(mem_product.mp hy.1).2,hy.2⟩

private theorem atomBound {A : Finset ℕ} {N m : ℕ} (hA : A ⊆ Icc 1 N)
    (htwo : 1 < (reps P A m).card) : m ≤ N ^ 2 := by
  obtain ⟨⟨p, a⟩, hx, ⟨q, b⟩, hy, hne⟩ := one_lt_card.mp htwo
  obtain ⟨ha, hp, hm⟩ := atomRep P hx
  obtain ⟨hb, hq, hm'⟩ := atomRep P hy
  change m = p * a at hm
  change m = q * b at hm'
  have he := hm.symm.trans hm'
  have hpq : p ≠ q := by
    rintro rfl
    exact hne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos he))
  have hd : p ∣ q * b := he ▸ dvd_mul_right p a
  have hpb := (hp.dvd_mul.mp hd).resolve_left (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  have hb' := mem_Icc.mp (hA hb)
  simpa [hm, pow_two] using Nat.mul_le_mul ((Nat.le_of_dvd hb'.1 hpb).trans hb'.2)
    (mem_Icc.mp (hA ha)).2

private def atomFamily (N : ℕ) (H : ℕ → Finset (Finset (Fin (atomUniverse N).card)))
    (σ : Equiv.Perm (Fin (atomUniverse N).card)) : Finset ℕ :=
  (Icc 1 N).filter fun n => (atomFin P N n).map σ.toEmbedding ∈ H (atomFin P N n).card

private theorem atomAdmissible {r N : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N)
    (H : ℕ → Finset (Finset (Fin (atomUniverse N).card)))
    (hH : ∀ j, IsSimplexAdmissible r j (atomUniverse N).card (H j))
    (σ : Equiv.Perm (Fin (atomUniverse N).card)) : feasible P r N (atomFamily P N H σ) := by
  let A := atomFamily P N H σ
  let face (n : ℕ) := (atomFin P N n).map σ.toEmbedding
  have hA : A ⊆ Icc 1 N := filter_subset _ _
  refine ⟨fun a ha => mem_Icc.mp (hA ha), fun m => ?_⟩
  by_cases htwo : 1 < (reps P A m).card
  swap
  · change (reps P A m).card ≤ r
    omega
  have hm := atomBound P hA htwo
  have hNs : N ≤ N ^ 2 := by nlinarith
  have hinterval {x : ℕ × ℕ} (hx : x ∈ reps P A m) :=
    mem_Icc.mp (hA (atomRep P hx).1)
  have hdel {x : ℕ × ℕ} (hx : x ∈ reps P A m) :=
    atomDelete P (atomRep P hx).2.1 (mem_filter.mp hx).2 (hinterval hx).1 (atomRep P hx).2.2
  have hshape {x : ℕ × ℕ} (hx : x ∈ reps P A m) :
      face x.2 ⊆ face m ∧ (face x.2).card + 1 = (face m).card := by
    obtain ⟨htop, he⟩ := hdel hx
    refine ⟨map_subset_map.mpr (map_subset_map.mpr (subtype_mono ?_)), ?_⟩
    · exact he ▸ erase_subset _ _
    · simp only [face, card_map, atomFinCard P ((hinterval hx).2.trans hNs), atomFinCard P hm,
        he, card_erase_add_one htop]
  let j := (face m).card - 1
  obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (reps P A m).card)
  have hc : (face m).card = j + 1 := by
    have := (hshape hz).2
    dsimp [j]
    omega
  apply le_trans _ ((hH j).2 (face m) hc)
  apply card_le_card_of_injOn (fun x : ℕ × ℕ => face x.2)
  · intro x hx
    obtain ⟨hsub, hcard⟩ := hshape hx
    have hj : (atomFin P N x.2).card = j := by simpa [face, hc] using hcard
    exact mem_filter.mpr ⟨hj ▸ (mem_filter.mp (atomRep P hx).1).2, hsub⟩
  · intro x hx y hy he
    have hab := atomFinFaithful P ((hinterval hx).2.trans hNs) ((hinterval hy).2.trans hNs)
      (map_injective σ.toEmbedding he)
    rw [(hdel hx).2, (hdel hy).2] at hab
    have hp := congrArg Prod.fst ((erase_inj _ (hdel hx).1).mp hab)
    change x.1 = y.1 at hp
    apply Prod.ext hp
    apply Nat.eq_of_mul_eq_mul_left (atomRep P hx).2.1.pos
    rw [← (atomRep P hx).2.2, hp, ← (atomRep P hy).2.2]

private theorem atomMassLe {r N : ℕ} {A : Finset ℕ} (hA : feasible P r N A) :
    (reciprocalMass A : ℝ) ≤ mass P r N := by
  unfold mass
  refine le_csSup ?_ ⟨A, hA, rfl⟩
  refine ⟨(reciprocalMass (Icc 1 N) : ℝ), ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  apply Rat.cast_le.mpr
  apply sum_le_sum_of_subset_of_nonneg (fun b hb => mem_Icc.mpr (hB.1 b hb))
  intros
  positivity

/-- The finite permutation average of admissible reciprocal masses gives Eq. (8). -/
theorem occurrence_lower {r N : ℕ} (hr : 2 ≤ r) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((1 : ℝ) / (n : ℝ)) * turanLim r (omega P n) ≤ mass P r N := by
  classical
  let m := (atomUniverse N).card
  choose H hH hsize using fun j => exists_simplexAdmissible_attainer r j m
  let c : ℝ := Fintype.card (Equiv.Perm (Fin m))
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin m))
  let accepted (n : ℕ) (σ : Equiv.Perm (Fin m)) :=
    (atomFin P N n).map σ.toEmbedding ∈ H (atomFin P N n).card
  have hmass (σ : Equiv.Perm (Fin m)) :
      (reciprocalMass (atomFamily P N H σ) : ℝ) =
        ∑ n ∈ Icc 1 N, if accepted n σ then (1 : ℝ) / n else 0 := by
    simp only [reciprocalMass, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    rw [atomFamily, sum_filter]
  have hrow (n : ℕ) :
      (∑ σ, if accepted n σ then (1 : ℝ) / n else 0) =
        ((1 : ℝ) / n) * (turanDensityFinite r (atomFin P N n).card m : ℝ) * c := by
    have hcount := Erdos538.Revision.atomPermCount (atomFin P N n) _ (hH _).1 _ (hsize _)
    change ((univ.filter (accepted n)).card : ℝ) = _ at hcount
    rw [← sum_filter, sum_const, nsmul_eq_mul, hcount]
    ring
  apply le_of_mul_le_mul_right ?_ hc
  rw [sum_mul]
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ σ, if accepted n σ then (1 : ℝ) / n else 0 := by
      apply sum_le_sum
      intro n hn
      have hNs : N ≤ N ^ 2 := by nlinarith
      have hj := (atomFinCard P ((mem_Icc.mp hn).2.trans hNs)).trans (atomCard P n)
      rw [hrow, ← hj]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (turanLim_le_finite r _ m (by simpa [m] using (atomFin P N n).card_le_univ)) (by positivity)) hc.le
    _ = ∑ σ, (reciprocalMass (atomFamily P N H σ) : ℝ) := by
      rw [sum_comm]
      exact sum_congr rfl fun σ _ => (hmass σ).symm
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), mass P r N :=
      sum_le_sum fun σ _ => atomMassLe P (atomAdmissible P hr hN H hH σ)
    _ = mass P r N * c := by simp [c, mul_comm]


end
end Erdos538.Revision.Allowed

/-! # Squarefree fibers with restricted prime multipliers
Adapted from Christopher Hamilton, HarmonicTransfer.lean (MIT).
-/
namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

/-! ### Squarefree weights and the factorial series -/

abbrev symmetricWeight (p : ℕ) : ℝ := 1 / (p : ℝ)
abbrev symmetricMass (S : Finset ℕ) := ∑ p ∈ S, symmetricWeight p
abbrev symmetricSquares (S : Finset ℕ) := ∑ p ∈ S, symmetricWeight p ^ 2
abbrev symmetricElem (S : Finset ℕ) (j : ℕ) :=
  ∑ E ∈ S.powersetCard j, ∏ p ∈ E, symmetricWeight p
abbrev symmetricOrdered (S : Finset ℕ) (j : ℕ) :=
  (j.factorial : ℝ) * symmetricElem S j

private theorem symmetric_ordered_succ (S : Finset ℕ) (j : ℕ) :
    symmetricOrdered S (j + 1) = ∑ p ∈ S, symmetricWeight p * symmetricOrdered (S.erase p) j := by
  classical
  have slice (p : ℕ) (hp : p ∈ S) :
      symmetricWeight p * symmetricElem (S.erase p) j =
        ∑ E ∈ (S.powersetCard (j + 1)).filter (p ∈ ·), ∏ q ∈ E, symmetricWeight q := by
    unfold symmetricElem
    rw [mul_sum]
    have hn (E : Finset ℕ) (hE : E ∈ (S.erase p).powersetCard j) : p ∉ E :=
      fun h => notMem_erase p S ((mem_powersetCard.mp hE).1 h)
    refine sum_bij' (fun E _ => insert p E) (fun E _ => E.erase p) ?_ ?_ ?_ ?_ ?_
    · intro E hE
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hE
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hp, hsub.trans
        (erase_subset ..)⟩, by rw [card_insert_of_notMem (hn E hE), hc]⟩, mem_insert_self ..⟩
    · intro E hE
      obtain ⟨h, hpE⟩ := mem_filter.mp hE
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp h
      exact mem_powersetCard.mpr ⟨erase_subset_erase p hsub, by rw [card_erase_of_mem hpE, hc]; omega⟩
    · exact fun E h => erase_insert (hn E h)
    · exact fun E h => insert_erase (mem_filter.mp h).2
    · exact fun E h => (prod_insert (hn E h)).symm
  have faces :
      (∑ p ∈ S, symmetricWeight p * symmetricElem (S.erase p) j) =
        (j + 1 : ℝ) * symmetricElem S (j + 1) := by
    rw [sum_congr rfl slice]
    simp_rw [sum_filter]
    rw [sum_comm]
    unfold symmetricElem
    rw [mul_sum]
    refine sum_congr rfl fun E hE => ?_
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hE
    rw [sum_ite_mem, inter_eq_right.mpr hsub, sum_const, nsmul_eq_mul, hc, Nat.cast_add_one]
  simp only [symmetricOrdered, mul_left_comm (symmetricWeight _) (j.factorial : ℝ),
    ← mul_sum, faces, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  ring

private theorem symmetric_deficit_nonneg (S : Finset ℕ) (j : ℕ) :
    symmetricOrdered S j ≤ symmetricMass S ^ j := by
  induction j generalizing S with
  | zero => simp [symmetricOrdered, symmetricElem]
  | succ j ih =>
    rw [symmetric_ordered_succ, pow_succ', symmetricMass, sum_mul]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ((ih _).trans ?_) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (sum_le_sum_of_subset_of_nonneg
      (erase_subset p S) (fun _ _ _ => by positivity)) j

private theorem symmetric_step (S : Finset ℕ) (n : ℕ) (C : ℝ)
    (hC : ∀ p ∈ S, symmetricMass (S.erase p) ^ n - symmetricOrdered (S.erase p) n ≤ C) :
    symmetricMass S ^ (n + 1) - symmetricOrdered S (n + 1) ≤
      symmetricSquares S * (n * symmetricMass S ^ (n - 1)) + symmetricMass S * C := by
  have point (p : ℕ) (hp : p ∈ S) :
      symmetricMass S ^ n - symmetricOrdered (S.erase p) n ≤
        symmetricWeight p * (n * symmetricMass S ^ (n - 1)) + C := by
    have h := S.sum_erase_add symmetricWeight hp
    have hx : 0 ≤ symmetricWeight p := by positivity
    have hv : symmetricMass (S.erase p) ≤ symmetricMass S := by unfold symmetricMass; linarith
    have hd := (le_abs_self _).trans (abs_pow_sub_pow_le (symmetricMass S) (symmetricMass (S.erase p)) n)
    rw [abs_of_nonneg (sub_nonneg.mpr hv), abs_of_nonneg (by positivity : 0 ≤ symmetricMass S),
      abs_of_nonneg (by positivity : 0 ≤ symmetricMass (S.erase p)), max_eq_left hv,
      show symmetricMass S - symmetricMass (S.erase p) = symmetricWeight p by linarith,
      mul_assoc] at hd
    linarith [hC p hp]
  rw [symmetric_ordered_succ, pow_succ', symmetricMass, sum_mul, ← sum_sub_distrib,
    symmetricSquares, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := mul_le_mul_of_nonneg_left (point p hp) (by positivity : 0 ≤ symmetricWeight p)
  linarith only [h]

private theorem symmetric_ordered_deficit (S : Finset ℕ) (k : ℕ) :
    symmetricMass S ^ (k + 2) - symmetricOrdered S (k + 2) ≤
      ((k + 2 : ℝ) * (k + 1) / 2) * symmetricSquares S * symmetricMass S ^ k := by
  induction k generalizing S with
  | zero =>
    have h := symmetric_step S 1 0 (fun p _ => by
      simp only [symmetricOrdered, symmetricElem, powersetCard_one, sum_map, Function.Embedding.coeFn_mk,
        prod_singleton, Nat.factorial_one, Nat.cast_one, one_mul, pow_one, symmetricMass, sub_self, le_refl])
    simpa using h
  | succ k ih =>
    let C := ((k + 2 : ℝ) * (k + 1) / 2) * symmetricSquares S * symmetricMass S ^ k
    have h := symmetric_step S (k + 2) C (fun p _ => (ih (S.erase p)).trans (by
      dsimp only [C]
      gcongr <;> apply sum_le_sum_of_subset_of_nonneg (erase_subset p S) <;> intros <;> positivity))
    calc
      _ ≤ _ := h
      _ = _ := by dsimp [C]; push_cast; simp only [pow_succ]; ring

private theorem symmetric_collision (S : Finset ℕ) (k : ℕ) :
    0 ≤ symmetricMass S ^ (k + 2) / ((k + 2).factorial : ℝ) - symmetricElem S (k + 2) ∧
    symmetricMass S ^ (k + 2) / ((k + 2).factorial : ℝ) - symmetricElem S (k + 2) ≤
      (symmetricSquares S / 2) * (symmetricMass S ^ k / (k.factorial : ℝ)) := by
  have hf : 0 < ((k + 2).factorial : ℝ) := by positivity
  constructor
  · apply sub_nonneg.mpr
    exact (le_div_iff₀ hf).mpr (by simpa only [symmetricOrdered, mul_comm] using symmetric_deficit_nonneg S (k+2))
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hf).mpr
    refine (sub_le_iff_le_add.mp (symmetric_ordered_deficit S k)).trans_eq ?_
    unfold symmetricOrdered
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem symmetric_poisson_lower_half (S : Finset ℕ) (r h : ℕ) :
    (∑' j : ℕ, turanLim r (j + h) * symmetricMass S ^ j / (j.factorial : ℝ)) ≤
      (∑ E ∈ S.powerset, (∏ p ∈ E, symmetricWeight p) * turanLim r (E.card + h)) +
      (symmetricSquares S / 2) * Real.exp (symmetricMass S) := by
  let a (j : ℕ) := symmetricElem S j * turanLim r (j + h)
  let d : ℕ → ℝ
    | 0 | 1 => 0
    | k + 2 => (symmetricSquares S / 2) * (symmetricMass S ^ k / (k.factorial : ℝ))
  have ha : HasSum a (∑ E ∈ S.powerset, (∏ p ∈ E, symmetricWeight p) * turanLim r (E.card + h)) := by
    rw [sum_powerset]
    have layers (j : ℕ) :
        (∑ E ∈ S.powersetCard j, (∏ p ∈ E, symmetricWeight p) * turanLim r (E.card + h)) = a j := by
      unfold a symmetricElem
      rw [sum_mul]
      exact sum_congr rfl fun E hE => by rw [(mem_powersetCard.mp hE).2]
    simp_rw [layers]
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hc : S.card < j := by simp only [mem_range] at hj; omega
    simp [a, symmetricElem, powersetCard_eq_empty.mpr hc]
  have hd : HasSum d ((symmetricSquares S / 2) * Real.exp (symmetricMass S)) := by
    apply (hasSum_nat_add_iff' 2).mp
    simpa [d, sum_range_succ, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (symmetricMass S)).mul_left (symmetricSquares S / 2)
  apply hasSum_le _ (summable_turanLim_poisson r h (symmetricMass S)).hasSum (ha.add hd)
  intro j
  change _ ≤ a j + d j
  match j with
  | 0 => simp [a, d, symmetricElem]
  | 1 => simp [a, d, symmetricElem, powersetCard_one, symmetricMass, mul_comm]
  | k + 2 =>
    obtain ⟨hn, hu⟩ := symmetric_collision S k
    have ht := mul_le_of_le_one_left hn (turanLim_le_one r (k + 2 + h))
    have hb := ht.trans hu
    rw [mul_sub] at hb
    simpa only [a, d, mul_div_assoc, mul_comm (symmetricElem S (k + 2))] using
      (sub_le_iff_le_add'.mp hb)

variable {P : Set ℕ}

private theorem symmetric_faces {r N j w : ℕ} {A S : Finset ℕ}
    (hA : feasible P r N A) (hS : ∀ p ∈ S, p.Prime ∧ p ∈ P) (hw : 0 < w)
    (T : Finset ℕ) (hT : T ⊆ S) (hc : T.card = j + 1) :
    (((S.powersetCard j).filter (fun E => w * (∏ p ∈ E, p) ∈ A)).filter (· ⊆ T)).card ≤ r := by
  classical
  let K := ((S.powersetCard j).filter (fun E => w * (∏ p ∈ E, p) ∈ A)).filter (· ⊆ T)
  let m := w * ∏ p ∈ T, p
  have missing (E : K) : ∃ p ∉ E.val, insert p E.val = T := by
    obtain ⟨h, hs⟩ := mem_filter.mp E.property
    exact exists_eq_insert_iff.mpr ⟨hs, by rw [(mem_powersetCard.mp (mem_filter.mp h).1).2, hc]⟩
  choose p hp heq using missing
  have hpT (E : K) : p E ∈ T := heq E ▸ mem_insert_self ..
  have hmpos : 0 < m := Nat.mul_pos hw (prod_pos fun q hq => (hS q (hT hq)).1.pos)
  have repr (E : K) : (p E, w * ∏ a ∈ E.val, a) ∈ reps P A m := by
    have hmem := (mem_filter.mp (mem_filter.mp E.property).1).2
    have hm : m = p E * (w * ∏ a ∈ E.val, a) := by
      dsimp only [m]
      rw [← heq E, prod_insert (hp E)]
      ring
    have hle : p E ≤ m := Nat.le_of_dvd hmpos ⟨_, hm⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hmem⟩,
      (hS _ (hT (hpT E))).1, hm⟩, (hS _ (hT (hpT E))).2⟩
  refine (card_le_card_of_injective (f := fun E : K => (⟨_, repr E⟩ : reps P A m)) ?_).trans (hA.2 m)
  intro E F h
  have he : p E = p F := congrArg (fun z : reps P A m => z.val.1) h
  apply Subtype.ext
  calc
    E.val = T.erase (p E) := by rw [← heq E, erase_insert (hp E)]
    _ = F.val := by rw [he, ← heq F, erase_insert (hp F)]

theorem symmetric_turan_upper {r N : ℕ} {A : Finset ℕ} (hr : 2 ≤ r)
    (hA : feasible P r N A) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ∈ P) {w : ℕ} (hw : 0 < w) :
    (∑ E ∈ S.powerset.filter (fun E => w * (∏ p ∈ E, p) ∈ A), ∏ p ∈ E, (1 : ℝ) / (p : ℝ)) ≤
      ∑' j : ℕ, turanLim r j * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ j / (Nat.factorial j : ℝ) := by
  classical
  let F (j : ℕ) := (S.powersetCard j).filter (fun E => w * (∏ p ∈ E, p) ∈ A)
  have hc {j E} (h : E ∈ F j) := mem_powersetCard.mp (mem_filter.mp h).1
  have layer (j : ℕ) :
      (∑ E ∈ F j, ∏ p ∈ E, symmetricWeight p) ≤
        turanLim r j * symmetricMass S ^ j / (j.factorial : ℝ) := by
    cases j with
    | zero =>
      simp only [F, powersetCard_zero, turanLim_zero (by omega : 1 ≤ r), pow_zero,
        Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      by_cases hwA : w ∈ A <;> simp [sum_filter, hwA]
    | succ j =>
      rcases S.eq_empty_or_nonempty with h | hs
      · have he : S.powersetCard (j + 1) = ∅ := powersetCard_eq_empty.mpr (by simp [h])
        simp only [F, he, filter_empty, sum_empty]
        have := turanLim_nonneg r (j + 1)
        positivity
      have hv : 0 < symmetricMass S := sum_pos (fun p hp => by
        have := (hS p hp).1.pos
        exact one_div_pos.mpr (Nat.cast_pos.mpr this)) hs
      have h := weighted_simplex_sum_le_turanLim hr (Nat.succ_pos j) S
        (fun p => symmetricWeight p / symmetricMass S) (fun _ _ => by positivity)
        (by rw [← sum_div]; exact div_self hv.ne') (F (j + 1))
        (fun _ he => hc he) (symmetric_faces hA hS hw)
      have norm : (∑ E ∈ F (j + 1), ∏ p ∈ E, symmetricWeight p / symmetricMass S) =
          (∑ E ∈ F (j + 1), ∏ p ∈ E, symmetricWeight p) / symmetricMass S ^ (j + 1) := by
        rw [sum_div]
        refine sum_congr rfl fun E hE => ?_
        rw [prod_div_distrib, prod_const, (hc hE).2]
      rw [norm, ← mul_div_assoc] at h
      exact (le_div_iff₀ (by positivity)).mpr (by
        rw [mul_comm (∑ E ∈ _, _)]
        exact (div_le_iff₀ (pow_pos hv _)).mp h)
  have hs : Summable (fun j : ℕ => turanLim r j * symmetricMass S ^ j / (j.factorial : ℝ)) := by
    simpa only [Nat.add_zero] using summable_turanLim_poisson r 0 (symmetricMass S)
  rw [sum_filter, sum_powerset]
  calc
    _ ≤ ∑ j ∈ range (S.card + 1), turanLim r j * symmetricMass S ^ j / (j.factorial : ℝ) :=
      sum_le_sum fun j _ => by simpa only [F, sum_filter] using layer j
    _ ≤ _ := hs.sum_le_tsum _ (fun j _ => by
      have := turanLim_nonneg r j
      positivity)

end
end Erdos538.Revision.Allowed

/-!
# Replacing one prime at a time

A direct harmonic comparison avoids constructing an infinite family of
geometric random variables. The first occurrence is retained to first order,
and higher occurrences cost a summable second-order error.
-/

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

theorem shift_sum (r h : ℕ) (v : ℝ) :
    HasSum (fun j => turanLim r (j+h) * poissonWeight v j)
      (smoothedTuranShift r h v) := by
  have hh := (summable_turanLim_poisson r h v).hasSum.mul_left (exp (-v))
  unfold smoothedTuranShift
  convert hh using 1
  funext j
  unfold poissonWeight
  ring

theorem shift_mono {r : ℕ} (hr : 2 ≤ r) {v : ℝ} (hv : 0 ≤ v) :
    Antitone (fun h => smoothedTuranShift r h v) := by
  intro i j hij
  exact hasSum_le (fun n => mul_le_mul_of_nonneg_right
    (turanLim_antitone hr (Nat.add_le_add_left hij n)) (prob_nonneg hv n))
    (shift_sum ..) (shift_sum ..)

theorem poisson_add (v x : ℝ) (n : ℕ) :
    poissonWeight (v+x) n =
      ∑ k ∈ range (n+1), poissonWeight v k * poissonWeight x (n-k) := by
  unfold poissonWeight
  rw [add_pow, neg_add, exp_add, mul_sum, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have h : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  field_simp
  rw [← h]
  ring

def diff (r : ℕ) (v : ℝ) (h : ℕ) :=
  smoothedTuranShift r h v - smoothedTuranShift r (h+1) v

theorem diff_nn {r : ℕ} (hr : 2 ≤ r) {v : ℝ} (hv : 0 ≤ v) (h : ℕ) :
    0 ≤ diff r v h := sub_nonneg.mpr (shift_mono hr hv (Nat.le_succ h))

theorem diff_le_one (r : ℕ) {v : ℝ} (hv : 0 ≤ v) (h : ℕ) : diff r v h ≤ 1 :=
  (sub_le_self _ (smoothedTuranShift_nonneg _ _ hv)).trans (smoothedTuranShift_le_one _ _ hv)

set_option maxHeartbeats 600000 in
theorem poisson_add_upper {r : ℕ} (hr : 2 ≤ r) (h : ℕ) {v x : ℝ}
    (hv : 0 ≤ v) (hx : 0 ≤ x) :
    smoothedTuranShift r h (v+x) ≤ smoothedTuranShift r h v -
      x * diff r v h + x^2 * diff r v h := by
  have hs := shift_sum r (h+1) v
  have hp := prob_sum x
  have hm := hs.summable.mul_of_nonneg hp.summable
    (fun j => mul_nonneg (turanLim_nonneg ..) (prob_nonneg hv j)) (prob_nonneg hx)
  have hc := (summable_sum_mul_range_of_summable_mul
    (f := fun j => turanLim r (j+(h+1)) * poissonWeight v j)
    (g := poissonWeight x) hm).hasSum
  rw [← hs.summable.tsum_mul_tsum_eq_tsum_sum_range hp.summable hm,
      hs.tsum_eq, hp.tsum_eq, mul_one] at hc
  have hd := ((shift_sum r h v).sub hs).mul_left (exp (-x))
  refine (hasSum_le ?_ (shift_sum r h (v+x)) (hc.add hd)).trans ?_
  · intro j
    rw [poisson_add, mul_sum, sum_range_succ, sum_range_succ, Nat.sub_self]
    have he : poissonWeight x 0 = exp (-x) := by simp [poissonWeight]
    rw [he, add_assoc]
    refine add_le_add (sum_le_sum fun k hk => ?_) (le_of_eq (by ring))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (turanLim_antitone hr
        (show k + (h+1) ≤ j+h by have := mem_range.mp hk; omega))
        (prob_nonneg hv k)) (prob_nonneg hx _)
  · have hh : exp (-x) ≤ 1-x+x^2 := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
      have hpos : 0 ≤ 1-x+x^2 := by nlinarith [sq_nonneg (x-1/2)]
      nlinarith only [mul_le_mul_of_nonneg_right (add_one_le_exp x) hpos,
        show 0 ≤ x^3 by positivity]
    have hmul := mul_le_mul_of_nonneg_right hh (diff_nn hr hv h)
    unfold diff at hmul ⊢
    linarith only [hmul]

theorem diff_bound {v t : ℝ} (ht : 0 < t) (hv : t/2 ≤ v) (r h : ℕ) :
    diff r v h ≤ 8 * capScale r t / √t + 2 * exp (-t/16) := by
  have hv' : 0 < v := by linarith
  let f := clipped r t
  have hB : 0 ≤ 4 * capScale r t := by unfold capScale; positivity
  have hf (j : ℕ) : 0 ≤ f j := le_min (turanLim_nonneg ..) hB
  have hf' (j : ℕ) : f j ≤ 1 := (min_le_left _ _).trans (turanLim_le_one ..)
  have hb (j : ℕ) : f j ≤ 4 * capScale r t := min_le_right ..
  have hm : HasSum (fun j => f (j+h) * moved v j) (testAvg f (h+1) v) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, moved, Nat.cast_zero, zero_mul, zero_div,
      mul_zero, sub_zero, prob_succ, mul_div_cancel_left₀ _ hv'.ne', Nat.add_right_comm _ 1 h,
      Nat.add_assoc]
    exact test_sum hf hf' _ hv'.le
  have hu := (shift_cost hv').test hB (fun j => by
    rw [abs_of_nonneg (hf _)]; exact hb _) hm (test_sum hf hf' h hv'.le)
  have he : 1 / √v ≤ 2 / √t := by
    rw [div_le_div_iff₀ (sqrt_pos.2 hv') (sqrt_pos.2 ht)]
    nlinarith [sq_sqrt ht.le, sq_sqrt hv'.le, sqrt_nonneg v]
  have hs := (abs_le.mp (hu.trans (mul_le_mul_of_nonneg_left he hB))).1
  rw [show 4 * capScale r t * (2 / √t) = 8 * capScale r t / √t by ring] at hs
  unfold f at hs
  unfold diff
  linarith only [hs,(abs_le.mp (clip_error ht hv r h)).2,
    (abs_le.mp (clip_error ht hv r (h+1))).1]

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

def W (N : ℕ) (f : ℕ → ℝ) : ℝ := ∑ n ∈ Icc 1 N, (1/(n : ℝ)) * f n

theorem W_mono {N : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ Icc 1 N, f n ≤ g n) :
    W N f ≤ W N g :=
  sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h n hn) (by positivity)

theorem W_sub (N : ℕ) (f g : ℕ → ℝ) :
    W N (fun n => f n - g n) = W N f - W N g := by
  simp only [W, mul_sub, sum_sub_distrib]

theorem W_add (N : ℕ) (f g : ℕ → ℝ) :
    W N (fun n => f n + g n) = W N f + W N g := by
  simp only [W, mul_add, sum_add_distrib]

theorem W_mul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    W N (fun n => c * f n) = c * W N f := by
  simp only [W, mul_sum, mul_left_comm c]

theorem W_const (N : ℕ) (c : ℝ) : W N (fun _ => c) = c * harmonicReal N := by
  simp only [W, harmonicReal, ← sum_mul, mul_comm c]

theorem W_divisor {p N : ℕ} (hp : 0 < p) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (g : ℕ → ℝ) (h0 : ∀ n, ¬p ∣ n → g n = 0)
    (hm : ∀ n, 0 < n → g (p*n) ≤ f n) :
    W N g ≤ (1/(p : ℝ)) * W N f := by
  let T := (Icc 1 N).filter (fun n => p*n ≤ N)
  have he : ((Icc 1 N).filter (p ∣ ·)) = T.image (p * ·) := by
    ext n
    simp only [T, mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hn,hN⟩,d, rfl⟩
      have hd : 1 ≤ d := Nat.pos_of_mul_pos_left hn
      exact ⟨d,⟨⟨hd,(Nat.le_mul_of_pos_left d hp).trans hN⟩,hN⟩,rfl⟩
    · rintro ⟨d,⟨⟨hd,_⟩,hN⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hp hd,hN⟩, dvd_mul_right ..⟩
  have hh : W N g = ∑ n ∈ (Icc 1 N).filter (p ∣ ·), 1/(n : ℝ) * g n := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split
    · rfl
    · rename_i h
      rw [h0 n h,mul_zero]
  rw [hh, he, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1/(n : ℝ) * f n)
      (show T ⊆ Icc 1 N from filter_subset ..)
      (fun n _ _ => mul_nonneg (by positivity) (hf n))) (by positivity : 0 ≤ 1/(p : ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [Nat.cast_mul, show 1 / ((p : ℝ)*n) = 1/(p : ℝ) * (1/n) by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hm n (mem_Icc.mp (mem_filter.mp hn).1).1) (by positivity)) (by positivity)

def multiplicity (p n : ℕ) : ℝ := n.factorization p

theorem W_multiplicity (N : ℕ) {p : ℕ} (hp : p.Prime) :
    W N (multiplicity p) ≤ 2 * (1/(p : ℝ)) * harmonicReal N := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h := W_divisor (N := N) hp.pos (fun n => 1 + multiplicity p n)
    (fun n => by unfold multiplicity; positivity) (multiplicity p)
    (fun n h => by simp [multiplicity, Nat.factorization_eq_zero_of_not_dvd h])
    (fun n hn => by simp [multiplicity, Nat.factorization_mul hp.ne_zero hn.ne',hp.factorization])
  rw [W_add N (fun _ => 1) (multiplicity p), W_const, one_mul] at h
  have hm : 0 ≤ W N (multiplicity p) := sum_nonneg fun n _ => by
    unfold multiplicity
    positivity
  have hx : 1/(p : ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp2
  linarith [mul_le_mul_of_nonneg_right hx hm]

def count (S : Finset ℕ) (n : ℕ) := ∑ p ∈ S, n.factorization p

theorem count_mul {p n : ℕ} {S : Finset ℕ} (hp : p.Prime) (hs : p ∉ S) (hn : 0 < n) :
    count S (p*n) = count S n := by
  unfold count
  rw [Nat.factorization_mul hp.ne_zero hn.ne', hp.factorization]
  refine sum_congr rfl fun q hq => ?_
  simp [Finsupp.single_eq_of_ne (show q ≠ p by rintro rfl; contradiction)]

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

def hybrid (r N : ℕ) (v : ℝ) (S : Finset ℕ) :=
  W N (fun n => smoothedTuranShift r (count S n) v)

theorem one_prime {v D : ℝ} (hv : 0 ≤ v) {r : ℕ} (hr : 2 ≤ r) (N : ℕ)
    {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (hs : p ∉ S)
    (hd : ∀ h, diff r v h ≤ D) :
    hybrid r N (v+1/p) S ≤ hybrid r N v (insert p S) +
      (3 * D * (1/(p : ℝ)^2)) * harmonicReal N := by
  let x := 1/(p : ℝ)
  let A (n) := smoothedTuranShift r (count S n) v
  let B (n) := smoothedTuranShift r (count (insert p S) n) v
  let d (n) := diff r v (count S n)
  have hx : 0 ≤ x := by unfold x; positivity
  have hd0 : 0 ≤ D := (diff_nn hr hv 0).trans (hd _)
  have hstep (i k : ℕ) :
      smoothedTuranShift r i v - smoothedTuranShift r (i+k) v ≤ D * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Nat.cast_succ]
      have h := hd (i+k)
      unfold diff at h
      linarith
  have hm : W N (fun n => A n - B n) ≤ x * W N (fun n => d n + D * multiplicity p n) := by
    apply W_divisor hp.pos
    · intro n
      exact add_nonneg (diff_nn hr hv _) (mul_nonneg hd0 (Nat.cast_nonneg _))
    · intro n hn
      simp [A,B,count,sum_insert hs,Nat.factorization_eq_zero_of_not_dvd hn]
    · intro n hn
      have he : count (insert p S) (p*n) = count S n + 1 + n.factorization p := by
        rw [count, sum_insert hs]
        change (p*n).factorization p + count S (p*n) = _
        rw [count_mul hp hs hn, Nat.factorization_mul hp.ne_zero hn.ne', hp.factorization]
        simp only [Finsupp.add_apply,Finsupp.single_eq_same]
        omega
      dsimp only [A,B,d,diff,multiplicity]
      rw [he,count_mul hp hs hn]
      linarith only [hstep (count S n + 1) (n.factorization p)]
  rw [W_sub, W_add N d, W_mul N D] at hm
  have ha : hybrid r N (v+1/p) S ≤ W N (fun n => A n - x*d n + x^2 * D) := by
    refine W_mono fun n _ => ?_
    exact (poisson_add_upper hr _ hv hx).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hd _) (sq_nonneg _)) _)
  rw [W_add N _ (fun _ => x^2 * D), W_const, W_sub N A, W_mul N x] at ha
  have ht := mul_le_mul_of_nonneg_left (W_multiplicity N hp) (mul_nonneg hx hd0)
  rw [show 1/(p : ℝ)^2 = x^2 by unfold x; rw [div_pow,one_pow]]
  change _ ≤ W N B + _
  change x*D*_ ≤ x*D*(2*x*_) at ht
  linarith only [ht,hm,ha]

def oscillation (r : ℕ) (t : ℝ) := 8 * capScale r t / √t + 2 * exp (-t/16)

def cost (r M : ℕ) (t : ℝ) (p : ℕ) :=
  3 * (if p ≤ M then oscillation r t else 1) * (1/(p : ℝ)^2)

theorem switch_all {r : ℕ} (hr : 2 ≤ r) (N M : ℕ)
    {t : ℝ} (ht : 0 < t) (hM : harmonicReal M ≤ t/2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) {v : ℝ} (hv : 0 ≤ v) (he : v + symmetricMass S = t) :
    smoothedTuran r t * harmonicReal N ≤
      hybrid r N v S + (∑ p ∈ S, cost r M t p) * harmonicReal N := by
  induction S using Finset.strongInductionOn generalizing v with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let p := S.max' h
      have hp := S.max'_mem h
      let T := S.erase p
      have hT : T ⊂ S := erase_ssubset hp
      have hps : p ∉ T := by simp [T]
      have hin : insert p T = S := insert_erase hp
      have hp' : Nat.Prime p := hS _ hp
      have hh : ∀ q ∈ T, q.Prime := fun q hq => hS q (hT.1 hq)
      have hvs : v+1/p+symmetricMass T = t := by
        rw [← he, ← hin]
        unfold symmetricMass symmetricWeight
        rw [sum_insert hps]
        ring
      have hD (k : ℕ) : diff r v k ≤ if p ≤ M then oscillation r t else 1 := by
        split
        · rename_i hpm
          have hsub : S ⊆ Icc 1 M := fun q hq =>
            mem_Icc.mpr ⟨(hS _ hq).pos,(le_max' _ _ hq).trans hpm⟩
          have hs : symmetricMass S ≤ harmonicReal M :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold symmetricWeight; positivity)
          exact diff_bound ht (by linarith) r k
        · exact diff_le_one r hv k
      have hh' := ih T hT hh (v := v+1/p) (by positivity) hvs
      have hb := one_prime hv hr N hp' hps hD
      rw [← hin, sum_insert hps, add_mul, cost]
      linarith only [hh',hb]
    · rw [not_nonempty_iff_eq_empty.mp h] at he ⊢
      simp only [symmetricMass,sum_empty,add_zero] at he
      subst v
      simp only [hybrid,count,sum_empty,zero_mul,add_zero,W_const]
      exact le_rfl

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

theorem count_eq {P : Set ℕ} {n N : ℕ} (hn : n ≤ N) :
    count (primes P N) n = omega P n := by
  symm
  apply sum_subset
  · intro p hp
    obtain ⟨hp,hP⟩ := mem_filter.mp hp
    have h := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.pos, (Nat.le_of_mem_primeFactors hp).trans hn⟩,h,hP⟩
  · intro p hp h
    by_contra he
    have hm : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr he
    exact h (mem_filter.mpr ⟨hm,(mem_filter.mp hp).2.2⟩)

theorem shift_zero (r h : ℕ) : smoothedTuranShift r h 0 = turanLim r h := by
  rw [← (shift_sum r h 0).tsum_eq, tsum_eq_single 0]
  · simp [poissonWeight]
  · intro j hj
    simp [poissonWeight, zero_pow hj]

theorem square_sum {S : Finset ℕ} {N M : ℕ} (hM : 1 ≤ M)
    (hS : ∀ p ∈ S, p.Prime ∧ M < p ∧ p ≤ N) :
    (∑ p ∈ S, 1/(p : ℝ)^2) ≤ 1/(M : ℝ) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    (prime_recip_sq_tail_general M N hM)
  intro p h
  obtain ⟨hp,hl,hu⟩ := hS p h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,hp⟩

theorem switch_error {P : Set ℕ} {r N M : ℕ} {t : ℝ} (ht : 0 < t) (hM : 1 ≤ M) :
    ∑ p ∈ primes P N, cost r M t p ≤ 3 * oscillation r t + 3 * (1/(M : ℝ)) := by
  let S := primes P N
  let A := S.filter (· ≤ M)
  let B := S.filter (fun p => ¬ p ≤ M)
  have ha : (∑ p ∈ A, 1/(p : ℝ)^2) ≤ 1 := by
    have he := square_sum (S := A) (N := N) (M := 1) le_rfl (fun p hp => by
      obtain ⟨h,hp,_⟩ := mem_filter.mp (mem_filter.mp hp).1
      exact ⟨hp,hp.one_lt,(mem_Icc.mp h).2⟩)
    simpa using he
  have hb : (∑ p ∈ B, 1/(p : ℝ)^2) ≤ 1/(M : ℝ) := by
    apply square_sum (N := N) hM
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    obtain ⟨h,hp',_⟩ := mem_filter.mp h
    exact ⟨hp',lt_of_not_ge hp,(mem_Icc.mp h).2⟩
  rw [← sum_filter_add_sum_filter_not S (· ≤ M)]
  apply add_le_add
  · have hd : 0 ≤ oscillation r t := by unfold oscillation capScale; positivity
    refine le_trans ?_ (mul_le_of_le_one_right
      (show 0 ≤ 3 * oscillation r t by positivity) ha)
    rw [mul_sum]
    exact sum_le_sum fun p hp => by simp [cost, (mem_filter.mp hp).2]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 3))
    rw [mul_sum]
    exact sum_le_sum fun p hp => by simp [cost, (mem_filter.mp hp).2]

theorem switch_parameters : ∀ᶠ t : ℝ in atTop,
    4 ≤ t ∧ 1 ≤ ⌊t^2⌋₊ ∧ harmonicReal ⌊t^2⌋₊ ≤ t/2 ∧
    exp (-t/16) ≤ 1/t^2 ∧ t^2/2 ≤ (⌊t^2⌋₊ : ℝ) := by
  obtain ⟨C,_,hc⟩ := harmonicReal_sub_log_bounded
  have he : Tendsto (fun t : ℝ => t^2 * exp (-(1/16)*t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/16) (by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (4*C),
    isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1/8 by norm_num),
    he.eventually (gt_mem_nhds zero_lt_one)] with t ht htC hl hex
  have hp : 0 < t := by linarith
  have hM : 1 ≤ ⌊t^2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
  have hM' : (0 : ℝ) < ⌊t^2⌋₊ := by positivity
  refine ⟨ht,hM,?_,?_,by nlinarith [Nat.lt_floor_add_one (t^2)]⟩
  · have h := (abs_le.mp (hc _ hM)).2
    have hh := log_le_log hM' (Nat.floor_le (sq_nonneg t))
    rw [Real.log_pow] at hh
    push_cast at hh
    simp only [id_eq,Real.norm_eq_abs,abs_of_pos hp,abs_of_nonneg (Real.log_nonneg
      (show 1 ≤ t by linarith))] at hl
    linarith
  · change t^2 * exp (-(1/16)*t) < 1 at hex
    rw [show -(1/16)*t = -t/16 by ring] at hex
    rw [le_div_iff₀ (by positivity)]
    linarith

theorem cap_min {t : ℝ} (ht : 1 ≤ t) {r : ℕ} (hr : 2 ≤ r) :
    1/t ≤ capScale r t := by
  have ht' : 0 < t := by linarith
  exact le_min ((div_le_one ht').2 ht) (div_le_div_of_nonneg_right
    (by exact_mod_cast (show 1 ≤ r by omega)) ht'.le)

/-- Equation (9), with a uniform numerical multiplier on the error. -/
theorem lower_bound : ∃ t₀ : ℝ, 4 ≤ t₀ ∧ ∀ (P : Set ℕ) (N r : ℕ), 1 ≤ N → 2 ≤ r →
    ∀ t : ℝ, intensity P N = t → t₀ ≤ t →
    smoothedTuran r t - 36 * capScale r t / √t ≤ mass P r N / harmonicReal N := by
  obtain ⟨t₀,hh⟩ := eventually_atTop.1 switch_parameters
  refine ⟨max 4 t₀,le_max_left ..,?_⟩
  intro P N r hN hr t he ht
  obtain ⟨ht4,hM,hm,hx,hfloor⟩ := hh t ((le_max_right ..).trans ht)
  let M := ⌊t^2⌋₊
  have hp : 0 < t := by linarith
  have hs : √t ≤ t := (sqrt_le_left hp.le).2 (by nlinarith)
  have hc : 1/t^2 ≤ capScale r t / √t := by
    rw [show 1/t^2 = (1/t)/t by ring]
    exact (div_le_div_of_nonneg_right (cap_min (t := t) (by linarith) hr) hp.le).trans
      (div_le_div_of_nonneg_left (by unfold capScale; positivity) (sqrt_pos.2 hp) hs)
  have hb : 1/(M : ℝ) ≤ 2/t^2 := by
    rw [show 2/t^2 = 1/(t^2/2) by ring]
    exact one_div_le_one_div_of_le (by positivity) hfloor
  have hu : (∑ p ∈ primes P N, cost r M t p) ≤ 36 * capScale r t / √t := by
    refine (switch_error hp hM).trans ?_
    unfold oscillation
    rw [show 8 * capScale r t / √t = 8*(capScale r t / √t) by ring,
      show 36 * capScale r t / √t = 36*(capScale r t / √t) by ring]
    rw [show 2/t^2 = 2*(1/t^2) by ring] at hb
    linarith
  have hl := switch_all hr N M hp hm (primes P N)
    (fun p h => (mem_filter.mp h).2.1) (v := 0) le_rfl (by rw [zero_add]; exact he)
  have hu' : hybrid r N 0 (primes P N) ≤ mass P r N := by
    refine le_trans (W_mono ?_) (occurrence_lower P hr hN)
    intro n hn
    rw [count_eq (mem_Icc.mp hn).2, shift_zero]
  have hH := harmonic_pos hN
  rw [le_div_iff₀ hH,sub_mul]
  linarith only [hu',hl,mul_le_mul_of_nonneg_right hu hH.le]

end
end Erdos538.Revision.Allowed

/-!
# Independent exponents on a finite set of primes

These definitions and elementary finite product lemmas come from Hamilton,
HarmonicTransfer.lean (MIT). Here the set of primes is a parameter.
-/
namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

abbrev recip (n : ℕ) : ℝ := 1 / (n : ℝ)
abbrev Box (S : Finset ℕ) (N : ℕ) := S → Fin (N + 1)

def boxVal {S : Finset ℕ} {N : ℕ} (e : Box S N) : ℕ :=
  ∏ p : S, (p : ℕ) ^ (e p : ℕ)

def boxWeight {S : Finset ℕ} {N : ℕ} (e : Box S N) : ℝ :=
  ∏ p : S, recip p ^ (e p : ℕ)

def geom (M : ℕ) (x : ℝ) : ℝ := ∑ a : Fin (M + 1), x ^ (a : ℕ)

def boxZ (S : Finset ℕ) (N : ℕ) : ℝ := ∏ p : S, geom N (recip p)

def boxPairs (S : Finset ℕ) (N : ℕ) : Finset (ℕ × Box S N) :=
  coprimeSet S N ×ˢ univ

def pairVal {S : Finset ℕ} {N : ℕ} (a : ℕ × Box S N) : ℕ := a.1 * boxVal a.2

theorem boxVal_pos {S : Finset ℕ} {N : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (e : Box S N) : 0 < boxVal e :=
  prod_pos fun p _ => pow_pos (hS p p.property).pos _

theorem boxWeight_eq {S : Finset ℕ} {N : ℕ} (e : Box S N) :
    boxWeight e = recip (boxVal e) := by
  simp only [boxWeight, boxVal, Nat.cast_prod, Nat.cast_pow, one_div, inv_pow, prod_inv_distrib]

theorem boxFactor {S : Finset ℕ} {N : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (e : Box S N) (p : ℕ) :
    (boxVal e).factorization p = if hp : p ∈ S then (e ⟨p, hp⟩ : ℕ) else 0 := by
  classical
  unfold boxVal
  rw [Nat.factorization_prod_apply (S := (univ : Finset S))
    (fun q _ => pow_ne_zero _ (hS q q.property).ne_zero)]
  have hother (q : S) (h : (q : ℕ) ≠ p) : ((q : ℕ) ^ (e q : ℕ)).factorization p = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply,
      (hS q q.property).factorization, Finsupp.single_eq_of_ne h.symm, smul_zero]
  split_ifs with hp
  · rw [sum_eq_single (⟨p, hp⟩ : S) (fun q _ hq =>
      hother q (fun h => hq (Subtype.ext h))) (by simp), Nat.factorization_pow_self (hS p hp)]
  · exact sum_eq_zero fun q _ => hother q (fun h => hp (h ▸ q.property))

theorem pairVal_pos {S : Finset ℕ} {N : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {a : ℕ × Box S N} (ha : a ∈ boxPairs S N) : 0 < pairVal a :=
  Nat.mul_pos (mem_Icc.1 (mem_filter.1 (mem_product.1 ha).1).1).1 (boxVal_pos hS _)

theorem pairVal_inj {S : Finset ℕ} {N : ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Set.InjOn (@pairVal S N) (boxPairs S N : Set (ℕ × Box S N)) := by
  classical
  rintro ⟨w, e⟩ ha ⟨u, f⟩ hb heq
  have hw := mem_filter.1 (mem_product.1 ha).1
  have hu := mem_filter.1 (mem_product.1 hb).1
  have hw' : w ≠ 0 := Nat.ne_of_gt (mem_Icc.1 hw.1).1
  have hu' : u ≠ 0 := Nat.ne_of_gt (mem_Icc.1 hu.1).1
  change w * boxVal e = u * boxVal f at heq
  have hef : e = f := by
    funext p
    apply Fin.ext
    have h := congrArg (fun n : ℕ => n.factorization p) heq
    simp only [Nat.factorization_mul hw' (boxVal_pos hS e).ne',
      Nat.factorization_mul hu' (boxVal_pos hS f).ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hw.2 p p.property),
      Nat.factorization_eq_zero_of_not_dvd (hu.2 p p.property), zero_add,
      boxFactor hS, dite_eq_left p.property] at h
    exact h
  subst f
  rw [Nat.mul_right_cancel (boxVal_pos hS e) heq]

theorem pairVal_surj {S : Finset ℕ} {N n : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hn : n ∈ Icc 1 N) : ∃ a ∈ boxPairs S N, pairVal a = n := by
  classical
  have hn' := mem_Icc.1 hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn'.1
  let e : Box S N := fun p => ⟨n.factorization p, Nat.lt_succ_of_le <|
    Nat.factorization_le_of_le_pow (hn'.2.trans ((Nat.lt_two_pow_self (n := N)).le.trans
      (Nat.pow_le_pow_left (hS p p.property).two_le _)))⟩
  have hd0 := (boxVal_pos hS e).ne'
  have hd : boxVal e ∣ n := (Nat.factorization_le_iff_dvd hd0 hn0).1 <| by
    intro p
    rw [boxFactor hS]
    split_ifs <;> simp [e]
  obtain ⟨w, hw⟩ := hd
  rw [mul_comm] at hw
  have hw0 : w ≠ 0 := by
    intro h
    exact hn0 (by simp [hw, h])
  have hwN : w ≤ N := (Nat.le_mul_of_pos_right w (boxVal_pos hS e)).trans (hw ▸ hn'.2)
  refine ⟨(w, e), mem_product.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨Nat.pos_of_ne_zero hw0, hwN⟩, ?_⟩,
    mem_univ _⟩, hw.symm⟩
  intro p hp hpd
  have hf := congrArg (fun n : ℕ => n.factorization p) hw
  simp only [Nat.factorization_mul hw0 hd0, Finsupp.add_apply, boxFactor hS, dite_eq_left hp, e] at hf
  have hp0 : w.factorization p ≠ 0 := by
    simp [hw0, (hS p hp), (hS p hp).ne_one, hpd]
  omega

theorem pair_mass {S : Finset ℕ} {N : ℕ} (a : ℕ × Box S N) :
    recip (pairVal a) = recip a.1 * boxWeight a.2 := by
  simp [pairVal, boxWeight_eq, Nat.cast_mul, one_div, mul_inv_rev, mul_comm]

theorem sum_box_filter_eq {S : Finset ℕ} {N : ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (g : ℕ → ℝ) :
    ∑ a ∈ (boxPairs S N).filter (fun a => pairVal a ∈ A), g (pairVal a) = ∑ n ∈ A, g n := by
  classical
  refine sum_bij (fun a _ => pairVal a) (fun a ha => (mem_filter.1 ha).2)
    (fun a ha b hb => pairVal_inj hS (mem_filter.1 ha).1 (mem_filter.1 hb).1) ?_ (by simp)
  intro n hn
  obtain ⟨a, ha, he⟩ := pairVal_surj hS (hA hn)
  exact ⟨a, mem_filter.2 ⟨ha, he ▸ hn⟩, he⟩

theorem geom_succ (M : ℕ) (x : ℝ) :
    geom (M + 1) x = 1 + x * geom M x := by
  rw [geom, Fin.sum_univ_succ, geom, mul_sum]
  simp [pow_succ']

theorem geom_nonneg (M : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ geom M x :=
  sum_nonneg fun _ _ => by positivity

theorem geom_mono (M : ℕ) {x : ℝ} (hx : 0 ≤ x) : geom M x ≤ geom (M + 1) x := by
  unfold geom
  rw [Fin.sum_univ_castSucc (fun a : Fin (M + 1 + 1) => x ^ (a : ℕ))]
  simp only [Fin.val_castSucc]
  exact le_add_of_nonneg_right (pow_nonneg hx _)

theorem geom_ge_one (M : ℕ) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ geom M x := by
  cases M with
  | zero => simp [geom]
  | succ M =>
    rw [geom_succ]
    exact le_add_of_nonneg_right (mul_nonneg hx (geom_nonneg M hx))

theorem geom_tail_le (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ a : Fin (M + 1), if 2 ≤ (a : ℕ) then x ^ (a : ℕ) else 0) ≤ x ^ 2 * geom M x := by
  cases M with
  | zero => simpa [geom] using pow_nonneg hx 2
  | succ M =>
    cases M with
    | zero =>
      simp [Fin.sum_univ_two, geom]
      positivity
    | succ M =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.reduceLeDiff, ↓reduceIte, zero_add,
        show ∀ k : ℕ, 2 ≤ k + 1 + 1 by omega, pow_succ]
      calc
        _ = x ^ 2 * geom M x := by
          rw [geom, mul_sum]
          exact sum_congr rfl (fun a _ => by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_left ((geom_mono M hx).trans (geom_mono (M + 1) hx)) (by positivity)

theorem geom_inv_bound (M : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    geom M x ≤ (1 - x)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr h1)]
  induction M with
  | zero => simp [geom, hx]
  | succ M ih =>
    rw [geom_succ]
    have h := mul_le_mul_of_nonneg_left ih hx
    nlinarith only [h]

theorem coordinate_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) (f : ι → ℝ) (b : ℝ) :
    (∏ q : ι, if q = p then b else f q) = b * ∏ q ∈ univ.erase p, f q := by
  simpa only [Function.update_apply, sdiff_singleton_eq_erase] using
    prod_update_of_mem (mem_univ p) f b

theorem box_coordinate_sum {S : Finset ℕ} {N : ℕ} (p : S) (g : Fin (N + 1) → ℝ) :
    (∑ e : Box S N, g (e p) * ∏ q ∈ univ.erase p, recip q ^ (e q : ℕ)) =
      (∑ a, g a) * ∏ q ∈ univ.erase p, geom N (recip q) := by
  classical
  have h := Fintype.prod_sum (fun (q : S) (a : Fin (N + 1)) =>
    if q = p then g a else recip q ^ (a : ℕ))
  have hright (e : Box S N) (q : S) :
      (if q = p then g (e q) else recip q ^ (e q : ℕ)) =
        if q = p then g (e p) else recip q ^ (e q : ℕ) := by
    split_ifs with hq
    · rw [hq]
    · rfl
  have hleft (q : S) : (∑ a : Fin (N + 1), if q = p then g a else recip q ^ (a : ℕ)) =
      if q = p then ∑ a, g a else geom N (recip q) := by
    by_cases hq : q = p <;> simp only [hq, ite_true, ite_false, geom]
  simp_rw [hleft, hright, coordinate_prod] at h
  exact h.symm

theorem boxWeight_coordinate {S : Finset ℕ} {N : ℕ} (e : Box S N) (p : S) :
    boxWeight e = (recip p ^ (e p : ℕ)) * ∏ q ∈ univ.erase p, recip q ^ (e q : ℕ) := by
  rw [mul_comm]
  exact (prod_erase_mul _ _ (mem_univ p)).symm

theorem boxZ_coordinate {S : Finset ℕ} (N : ℕ) (p : S) :
    boxZ S N = geom N (recip p) * ∏ q ∈ univ.erase p, geom N (recip q) := by
  rw [mul_comm]
  exact (prod_erase_mul _ _ (mem_univ p)).symm

def boxRepeats {S : Finset ℕ} {N : ℕ} (e : Box S N) : Prop :=
  ∃ p : S, 2 ≤ (e p : ℕ)

instance {S : Finset ℕ} {N : ℕ} (e : Box S N) : Decidable (boxRepeats e) :=
  inferInstanceAs (Decidable (∃ p : S, 2 ≤ (e p : ℕ)))

theorem box_repeat_le {S : Finset ℕ} (N : ℕ) :
    (∑ e ∈ (univ : Finset (Box S N)).filter boxRepeats, boxWeight e) ≤
      boxZ S N * ∑ p ∈ S, recip p ^ 2 := by
  classical
  rw [sum_filter]
  calc
    _ ≤ ∑ e : Box S N, ∑ p : S, if 2 ≤ (e p : ℕ) then boxWeight e else 0 := by
      refine sum_le_sum fun e _ => ?_
      split_ifs with h
      · obtain ⟨p, hp⟩ := h
        simpa [hp] using (single_le_sum (f := fun q : S =>
          if 2 ≤ (e q : ℕ) then boxWeight e else 0)
          (fun q _ => by unfold boxWeight; split_ifs <;> positivity) (mem_univ p))
      · exact sum_nonneg fun _ _ => by unfold boxWeight; split_ifs <;> positivity
    _ ≤ _ := by
      rw [sum_comm, sum_subtype S (fun _ => Iff.rfl), mul_sum]
      refine sum_le_sum fun p _ => ?_
      have h (e : Box S N) : (if 2 ≤ (e p : ℕ) then boxWeight e else 0) =
          (if 2 ≤ (e p : ℕ) then recip p ^ (e p : ℕ) else 0) *
            ∏ q ∈ univ.erase p, recip q ^ (e q : ℕ) := by
        split_ifs <;> simp [boxWeight_coordinate e p]
      simp_rw [h]
      rw [box_coordinate_sum p (fun a => if 2 ≤ (a : ℕ) then recip p ^ (a : ℕ) else 0),
        boxZ_coordinate N p]
      calc
        _ ≤ (recip p ^ 2 * geom N (recip p)) * ∏ q ∈ univ.erase p, geom N (recip q) :=
          mul_le_mul_of_nonneg_right (geom_tail_le N (by positivity))
            (prod_nonneg fun _ _ => geom_nonneg _ (by positivity))
        _ = _ := by ring

theorem exp_le_inv_sub {x : ℝ} (hx : x < 1) : exp x ≤ (1 - x)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hx)]
  simpa only [mul_add, ← exp_neg, mul_comm (exp x), ← exp_add, neg_add_cancel,
    exp_zero, neg_add_eq_sub] using
    mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_nonneg x)

theorem exp_le_one_add_two_mul {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1 / 2) :
    exp x ≤ 1 + 2 * x := by
  refine (exp_le_inv_sub (by linarith)).trans ?_
  rw [← one_div, div_le_iff₀ (by linarith)]
  nlinarith only [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]

theorem geom_exp_bounds {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1 / 2) :
    exp (x - x ^ 2) ≤ geom N x ∧ geom N x ≤ exp (x + 2 * x ^ 2) := by
  constructor
  · have hpos : 0 < 1 + x := by linarith
    have he : exp (x - x ^ 2) ≤ 1 + x := by
      apply (le_log_iff_exp_le hpos).1
      refine le_trans ?_ (one_sub_inv_le_log_of_pos hpos)
      rw [← one_div, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hpos]
      nlinarith only [pow_nonneg hx 3]
    have hs : geom N x = 1 + x * geom (N - 1) x := by
      nth_rw 1 [show N = (N - 1) + 1 by omega, geom_succ]
    exact he.trans (by rw [hs]; linarith [mul_le_mul_of_nonneg_left (geom_ge_one (N - 1) hx) hx])
  · calc
      _ ≤ (1 - x)⁻¹ := geom_inv_bound N hx (by linarith)
      _ ≤ 1 + (x + 2 * x ^ 2) := by
        rw [← one_div, div_le_iff₀ (by linarith)]
        nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
      _ ≤ _ := by linarith only [add_one_le_exp (x + 2 * x ^ 2)]

theorem boxZ_exp_bounds {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    exp (symmetricMass S - symmetricSquares S) ≤ boxZ S N ∧
      boxZ S N ≤ exp (symmetricMass S + 2 * symmetricSquares S) := by
  classical
  have hg (p : S) :=
    geom_exp_bounds hN (x := recip p) (by positivity) (by
      rw [div_le_iff₀ (show (0 : ℝ) < p by exact_mod_cast (hS p p.property).pos)]
      have h : (2 : ℝ) ≤ p := by exact_mod_cast (hS p p.property).two_le
      linarith)
  have hv : symmetricMass S = ∑ p : S, recip p :=
    sum_subtype _ (fun _ => Iff.rfl) _
  have hs : symmetricSquares S = ∑ p : S, recip p ^ 2 :=
    sum_subtype _ (fun _ => Iff.rfl) _
  rw [hv, hs, ← sum_sub_distrib, mul_sum, ← sum_add_distrib, exp_sum, exp_sum, boxZ]
  exact ⟨prod_le_prod₀ (fun p _ => exp_nonneg _) (fun p _ => (hg p).1),
    prod_le_prod₀ (fun _ _ => geom_nonneg _ (by positivity)) (fun p _ => (hg p).2)⟩

def subsetBox {S : Finset ℕ} {N : ℕ} (hN : 1 ≤ N) (E : Finset ℕ) : Box S N :=
  fun p => if (p : ℕ) ∈ E then ⟨1, Nat.lt_succ_of_le hN⟩ else 0

theorem subsetBox_apply {S E : Finset ℕ} {N : ℕ} (hN : 1 ≤ N) (p : S) :
    (subsetBox (S := S) hN E p : ℕ) = if (p : ℕ) ∈ E then 1 else 0 := by
  simp [subsetBox, apply_ite]

theorem subsetBox_val {S E : Finset ℕ} {N : ℕ} (hN : 1 ≤ N) (hE : E ⊆ S) :
    boxVal (subsetBox (S := S) hN E) = ∏ p ∈ E, p := by
  classical
  rw [boxVal]
  simp_rw [subsetBox_apply, pow_ite, pow_one, pow_zero]
  rw [← prod_subtype S (fun _ => Iff.rfl) (fun p => if p ∈ E then p else 1), ← prod_filter,
    filter_mem_eq_inter, inter_eq_right.mpr hE]

theorem subsetBox_weight {S E : Finset ℕ} {N : ℕ} (hN : 1 ≤ N) (hE : E ⊆ S) :
    boxWeight (subsetBox (S := S) hN E) = ∏ p ∈ E, recip p := by
  simp only [boxWeight_eq, subsetBox_val hN hE, one_div, Nat.cast_prod, prod_inv_distrib]

theorem sum_square_box {S : Finset ℕ} {N : ℕ} (hN : 1 ≤ N) (g : Box S N → ℝ) :
    (∑ e ∈ (univ : Finset (Box S N)).filter (fun e => ¬ boxRepeats e), g e) =
      ∑ E ∈ S.powerset, g (subsetBox hN E) := by
  classical
  symm
  refine sum_bij (fun E _ => subsetBox hN E) (fun E _ => ?_) (fun E hE F hF heq => ?_)
    (fun e he => ?_) (fun _ _ => rfl)
  · simp only [mem_filter, mem_univ, true_and, boxRepeats, not_exists, subsetBox_apply]
    intro p
    split_ifs <;> decide
  · ext p
    by_cases hp : p ∈ S
    · have h := congrArg (fun e : Box S N => (e ⟨p, hp⟩ : ℕ)) heq
      simp only [subsetBox_apply] at h
      by_cases h₁ : p ∈ E <;> by_cases h₂ : p ∈ F <;> simp_all
    · exact iff_of_false (fun h => hp (mem_powerset.1 hE h)) (fun h => hp (mem_powerset.1 hF h))
  · let E := S.filter (fun p => ∃ hp : p ∈ S, (e ⟨p, hp⟩ : ℕ) = 1)
    refine ⟨E, mem_powerset.2 (filter_subset _ _), ?_⟩
    funext p
    apply Fin.ext
    rw [subsetBox_apply]
    have hmem : (p : ℕ) ∈ E ↔ (e p : ℕ) = 1 := by simp [E, p.property]
    have hp : ¬ 2 ≤ (e p : ℕ) := fun hp => (mem_filter.1 he).2 ⟨p, hp⟩
    by_cases h : (p : ℕ) ∈ E
    · simp [h, hmem.1 h]
    · simp only [h, ite_false]
      have := mt hmem.2 h
      omega

theorem exp_mul_smoothed_shift (r h : ℕ) (t : ℝ) :
    exp t * smoothedTuranShift r h t =
      ∑' j : ℕ, turanLim r (j + h) * t ^ j / (j.factorial : ℝ) := by
  simp only [smoothedTuranShift, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

def tilt (b : ℝ) (p : ℕ) := recip p * exp (log p / b)

theorem weighted_log {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {N : ℕ} (e : Box S N) :
    log (boxVal e : ℝ) = ∑ p : S, (e p : ℝ) * log (p : ℝ) := by
  simp only [boxVal, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (fun p _ => pow_ne_zero _ (by exact_mod_cast (hS p p.property).ne_zero))]
  simp only [Real.log_pow]

theorem tilt_sum {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (b : ℝ) (N : ℕ) :
    (∑ e : Box S N, boxWeight e * exp (log (boxVal e : ℝ) / b)) =
      ∏ p : S, geom N (tilt b p) := by
  unfold geom
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [weighted_log hS, sum_div, Real.exp_sum, boxWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  rw [tilt, mul_pow, ← Real.exp_nat_mul, mul_div_assoc]

structure Window (P : Set ℕ) (S : Finset ℕ) (b C : ℝ) : Prop where
  pos : 0 < b
  good : ∀ p ∈ S, p.Prime ∧ p ∈ P
  small : ∀ p ∈ S, 4 ≤ p ∧ log p ≤ b/2
  weight : (∑ p ∈ S, log (p : ℝ) / p) ≤ C * b
  squares : symmetricSquares S ≤ 1

variable {P : Set ℕ} {S : Finset ℕ} {b C : ℝ}

theorem Window.prime (H : Window P S b C) : ∀ p ∈ S, p.Prime :=
  fun p hp => (H.good p hp).1

theorem Window.tilt_bounds (H : Window P S b C) {p : ℕ} (hp : p ∈ S) :
    0 ≤ tilt b p ∧ tilt b p ≤ 1/2 ∧
    tilt b p + 2 * tilt b p ^ 2 ≤
      recip p + (2/b) * (log (p : ℝ) / p) + 8 * recip p ^ 2 := by
  have hb := H.pos
  have h4 : (4 : ℝ) ≤ p := by exact_mod_cast (H.small _ hp).1
  have hp0 : 0 < (p : ℝ) := by linarith
  have hl := log_nonneg (show (1 : ℝ) ≤ p by linarith)
  have he : log (p : ℝ) / b ≤ 1/2 := (div_le_iff₀ hb).2 (by linarith [(H.small _ hp).2])
  have ht := exp_le_one_add_two_mul (div_nonneg hl hb.le) he
  have h2 : tilt b p ≤ 2 * recip p := by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by unfold recip; positivity)
  have h0 : 0 ≤ tilt b p := by unfold tilt recip; positivity
  refine ⟨h0,h2.trans ?_,?_⟩
  · unfold recip
    field_simp
    linarith
  · have hs : tilt b p ≤ recip p + (2/b) * (log (p : ℝ) / p) := by
      exact (mul_le_mul_of_nonneg_left ht (by unfold recip; positivity : 0 ≤ recip p)).trans_eq
        (by unfold recip; ring)
    linarith [pow_le_pow_left₀ h0 h2 2]

theorem Window.moment (H : Window P S b C) {N : ℕ} (hN : 1 ≤ N) :
    (∑ e : Box S N, boxWeight e * exp (log (boxVal e : ℝ) / b)) ≤
      exp (symmetricMass S + (2*C+8)) := by
  let f (p : ℕ) := recip p + (2/b) * (log (p : ℝ) / p) + 8 * recip p ^ 2
  rw [tilt_sum H.prime]
  refine le_trans (b := ∏ p : S, exp (f p)) ?_ ?_
  · apply Finset.prod_le_prod₀
    · exact fun p _ => geom_nonneg N (H.tilt_bounds p.property).1
    intro p _
    obtain ⟨hn,hh,hu⟩ := H.tilt_bounds p.property
    exact (geom_exp_bounds hN hn hh).2.trans (exp_le_exp.2 hu)
  · rw [← Real.exp_sum, ← sum_subtype S (fun _ => Iff.rfl) f, exp_le_exp]
    unfold f
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hb := H.pos
    have hh := mul_le_mul_of_nonneg_left H.weight (show 0 ≤ 2/b by positivity)
    rw [show 2/b*(C*b) = 2*C by field_simp] at hh
    change symmetricMass S + _ + 8 * symmetricSquares S ≤ _
    linarith only [hh,H.squares]

theorem Window.tail (H : Window P S b C) {N w : ℕ} (hN : 1 ≤ N)
    (hw : 0 < w) {a : ℝ} (hstop : log w ≤ log N - a*b) :
    (∑ e ∈ (univ : Finset (Box S N)).filter (fun e => N < w * boxVal e), boxWeight e) ≤
      exp (symmetricMass S) * exp (2*C + 8 - a) := by
  have hb := H.pos
  have hf (e : Box S N) : 0 ≤ boxWeight e := by rw [boxWeight_eq]; unfold recip; positivity
  apply le_of_mul_le_mul_left _ (exp_pos a)
  rw [mul_sum]
  refine le_trans ?_ ((H.moment hN).trans_eq ?_)
  · refine (sum_le_sum (g := fun e => boxWeight e * exp (log (boxVal e : ℝ) / b)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ =>
        mul_nonneg (hf _) (exp_pos _).le))
    intro e he
    rw [mul_comm (exp a)]
    apply mul_le_mul_of_nonneg_left _ (hf e)
    rw [exp_le_exp,le_div_iff₀ hb]
    have hl := log_le_log (show (0 : ℝ) < N by positivity)
      (show (N : ℝ) ≤ ↑(w * boxVal e : ℕ) by exact_mod_cast (mem_filter.mp he).2.le)
    rw [Nat.cast_mul, Real.log_mul (by positivity)
      (by exact_mod_cast (boxVal_pos H.prime e).ne')] at hl
    linarith
  · rw [← exp_add,← exp_add]
    congr 1
    ring

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

variable {P : Set ℕ} {S A : Finset ℕ} {b C a : ℝ} {N w r : ℕ}

theorem boxZ_eq_sum (S : Finset ℕ) (N : ℕ) : boxZ S N = ∑ e : Box S N, boxWeight e :=
  Fintype.prod_sum _

def content (S : Finset ℕ) (N w : ℕ) (A : Finset ℕ) :=
  ∑ e : Box S N, if w * boxVal e ∈ A then boxWeight e else 0

theorem content_nn (S : Finset ℕ) (N w : ℕ) (A : Finset ℕ) : 0 ≤ content S N w A := by
  apply sum_nonneg
  intro e _
  rw [boxWeight_eq]
  unfold recip
  split <;> positivity

theorem content_mono (S : Finset ℕ) (N w : ℕ) {A B : Finset ℕ} (h : A ⊆ B) :
    content S N w A ≤ content S N w B := by
  apply sum_le_sum
  intro e _
  rw [boxWeight_eq]
  by_cases ha : w * boxVal e ∈ A
  · simp [ha,h ha]
  · simp only [ha, ite_false]
    unfold recip
    split <;> positivity

theorem Window.total (H : Window P S b C) (hN : 1 ≤ N) (hw : 0 < w)
    (hstop : log w ≤ log N - a*b) :
    exp (symmetricMass S) * (1 - (symmetricSquares S + exp (2*C+8-a))) ≤
      content S N w (Icc 1 N) := by
  have he := (boxZ_exp_bounds H.prime hN).1
  rw [exp_sub] at he
  have hh : exp (symmetricMass S) * (1-symmetricSquares S) ≤ boxZ S N := by
    refine le_trans ?_ he
    rw [div_eq_mul_inv, ← exp_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-symmetricSquares S)])
      (exp_pos _).le
  have hsum : content S N w (Icc 1 N) +
      (∑ e ∈ (univ : Finset (Box S N)).filter (fun e => N < w * boxVal e), boxWeight e) =
      boxZ S N := by
    unfold content
    rw [sum_filter,← sum_add_distrib,boxZ_eq_sum]
    refine sum_congr rfl fun e _ => ?_
    have hpos : 1 ≤ w * boxVal e := Nat.mul_pos hw (boxVal_pos H.prime e)
    by_cases h : w * boxVal e ≤ N
    · simp [h,hpos,not_lt.mpr h]
    · simp [h,lt_of_not_ge h]
  linarith only [hsum,hh,H.tail hN hw hstop]

theorem Window.accepted (H : Window P S b C) (hN : 1 ≤ N) (hw : 0 < w)
    (hr : 2 ≤ r) (hA : feasible P r N A) :
    content S N w A ≤ exp (symmetricMass S) * smoothedTuran r (symmetricMass S) +
      boxZ S N * symmetricSquares S := by
  let f := fun e : Box S N => if w * boxVal e ∈ A then boxWeight e else 0
  have hsplit := sum_filter_add_sum_filter_not univ boxRepeats f
  change (∑ e, f e) ≤ _
  rw [← hsplit, add_comm]
  apply add_le_add
  · rw [sum_square_box hN f]
    change _ ≤ exp (symmetricMass S) * smoothedTuranShift r 0 (symmetricMass S)
    rw [exp_mul_smoothed_shift]
    refine le_trans ?_ (symmetric_turan_upper hr hA S H.good hw)
    rw [sum_filter]
    refine sum_le_sum fun E hE => ?_
    dsimp only [f]
    rw [subsetBox_val hN (mem_powerset.mp hE), subsetBox_weight hN (mem_powerset.mp hE)]
  · refine le_trans ?_ (box_repeat_le N (S := S))
    apply sum_le_sum
    intro e _
    dsimp only [f]
    rw [boxWeight_eq]
    unfold recip
    split <;> simp

private theorem normalize {D A U E X Y : ℝ} (hd : 0 ≤ D) (ha : A ≤ D)
    (hu : 0 ≤ U) (hu' : U ≤ 1) (he : 0 ≤ E) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h₁ : E * (1-(X+Y)) ≤ D) (h₂ : A ≤ E*U + (9*E)*X) :
    A ≤ D * (U + 20*X + 2*Y) := by
  by_cases h : 1 ≤ 2*(X+Y)
  · exact ha.trans (le_mul_of_one_le_right hd (by linarith))
  · have hh : E ≤ 2*D := by
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) he]
    have h₃ : E * U ≤ D * U + E * (X+Y) := by
      linarith only [mul_le_mul_of_nonneg_right h₁ hu,
        mul_le_mul_of_nonneg_left hu' (mul_nonneg he (add_nonneg hx hy))]
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hh hx,mul_le_mul_of_nonneg_right hh hy]

theorem Window.conditional (H : Window P S b C) (hN : 1 ≤ N) (hw : 0 < w)
    (hr : 2 ≤ r) (hA : feasible P r N A) (hstop : log w ≤ log N - a*b) :
    content S N w A ≤ content S N w (Icc 1 N) *
      (smoothedTuran r (symmetricMass S) + 20*symmetricSquares S + 2*exp (2*C+8-a)) := by
  have hv : 0 ≤ symmetricMass S := sum_nonneg fun _ _ => by unfold symmetricWeight; positivity
  have hx : 0 ≤ symmetricSquares S := sum_nonneg fun _ _ => sq_nonneg _
  refine normalize (content_nn ..) (content_mono _ _ _ (fun n hn => mem_Icc.mpr (hA.1 n hn)))
    (smoothedTuran_nonneg r hv) (smoothedTuran_le_one r hv) (exp_nonneg _) hx
    (exp_nonneg _) (H.total hN hw hstop) ?_
  refine (H.accepted hN hw hr hA).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right ?_ hx) _)
  have he := (boxZ_exp_bounds H.prime hN).2
  rw [exp_add,mul_comm] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  refine (exp_le_exp.2 (show 2*symmetricSquares S ≤ 1+1 by linarith [H.squares])).trans ?_
  rw [exp_add]
  nlinarith [exp_one_lt_d9,exp_pos 1]

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

def outside (S : Finset ℕ) (n : ℕ) :=
  log (n : ℝ) - ∑ p ∈ S, (n.factorization p : ℝ) * log p

theorem outside_le (S : Finset ℕ) (n : ℕ) : outside S n ≤ log n := by
  apply sub_le_self
  apply sum_nonneg
  intro p _
  by_cases hp : p = 0
  · simp [hp]
  · exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by
      exact_mod_cast Nat.pos_of_ne_zero hp))

theorem outside_free {S : Finset ℕ} {w N : ℕ} (hw : w ∈ coprimeSet S N) :
    outside S w = log w := by
  unfold outside
  rw [sum_eq_zero (fun p hp => by
    rw [Nat.factorization_eq_zero_of_not_dvd ((mem_filter.mp hw).2 p hp)]
    simp), sub_zero]

theorem outside_eq {S T : Finset ℕ} {N w : ℕ} (hw : 0 < w)
    (hS : ∀ p ∈ S, p.Prime) (hs : S ⊆ T) (e : Box S N) :
    outside T (w*boxVal e) = outside T w := by
  have hd := (boxVal_pos hS e).ne'
  have he : (∑ p ∈ T, ((boxVal e).factorization p : ℝ) * log p) = log (boxVal e : ℝ) := by
    rw [weighted_log hS, ← sum_subset hs (fun p _ hp => by rw [boxFactor hS,dite_eq_right hp]; simp)]
    rw [sum_subtype S (fun _ => Iff.rfl)]
    apply sum_congr rfl
    intro p _
    rw [boxFactor hS, dite_eq_left p.property]
  unfold outside
  rw [Nat.cast_mul, log_mul (by positivity) (by exact_mod_cast hd), Nat.factorization_mul hw.ne' hd]
  simp only [Finsupp.add_apply,Nat.cast_add,add_mul,sum_add_distrib,he]
  ring

def cutoff (N i : ℕ) : ℝ := log N - log N / 2^i

def alive (S : ℕ → Finset ℕ) (N i n : ℕ) : Prop :=
  ∀ k < i, cutoff N k < outside (S k) n

def stop (S : ℕ → Finset ℕ) (N i n : ℕ) : Prop :=
  alive S N i n ∧ outside (S i) n ≤ cutoff N i

def wt (A : Finset ℕ) (B : ℕ → Prop) : ℝ :=
  ∑ n ∈ A.filter B, recip n

variable {S : ℕ → Finset ℕ} {P : Set ℕ} {i N w r : ℕ} {A : Finset ℕ}

theorem wt_nn (A : Finset ℕ) (B : ℕ → Prop) : 0 ≤ wt A B :=
  sum_nonneg fun _ _ => by unfold recip; positivity

theorem stopped_fiber (h : ∀ k ≤ i, S i ⊆ S k) (hS : ∀ p ∈ S i, p.Prime)
    (hw : 0 < w) (e : Box (S i) N) :
    stop S N i (w*boxVal e) ↔ stop S N i w := by
  unfold stop alive
  rw [outside_eq hw hS (h i le_rfl)]
  exact and_congr_left' (forall_congr' fun k => forall_congr' fun hk => by
    rw [outside_eq hw hS (h k hk.le)])

theorem stop_decomp (h : ∀ k ≤ i, S i ⊆ S k) (hS : ∀ p ∈ S i, p.Prime)
    (hA : A ⊆ Icc 1 N) :
    wt A (stop S N i) =
      ∑ w ∈ (coprimeSet (S i) N).filter (stop S N i), recip w * content (S i) N w A := by
  unfold wt
  rw [← sum_box_filter_eq hS ((filter_subset _ _).trans hA),sum_filter,boxPairs,
    sum_product,sum_filter]
  refine sum_congr rfl fun w hw => ?_
  have hw' := (mem_Icc.mp (mem_filter.mp hw).1).1
  rw [content, mul_sum, ite_sum_zero]
  refine sum_congr rfl fun e _ => ?_
  rw [pair_mass]
  simp only [pairVal,mem_filter,stopped_fiber h hS hw' e]
  by_cases h₁ : w*boxVal e ∈ A <;> by_cases h₂ : stop S N i w <;> simp [h₁,h₂]

theorem stopped_bound {a b C : ℝ} (h : ∀ k ≤ i, S i ⊆ S k)
    (H : Window P (S i) b C) (hN : 1 ≤ N) (hr : 2 ≤ r) (hA : feasible P r N A)
    (hcut : cutoff N i = log N - a*b) :
    wt A (stop S N i) ≤ wt (Icc 1 N) (stop S N i) *
      (smoothedTuran r (symmetricMass (S i)) + 20*symmetricSquares (S i) + 2*exp (2*C+8-a)) := by
  rw [stop_decomp h H.prime (fun n hn => mem_Icc.mpr (hA.1 n hn)),
    stop_decomp h H.prime (Subset.refl _),sum_mul]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨hw,_,hs⟩ := mem_filter.mp hw
  rw [outside_free hw,hcut] at hs
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (H.conditional hN (mem_Icc.mp (mem_filter.mp hw).1).1 hr hA hs)
    (by unfold recip; positivity)

theorem split_stop (S : ℕ → Finset ℕ) (N i : ℕ) (A : Finset ℕ) :
    wt A (alive S N i) = wt A (stop S N i) + wt A (alive S N (i+1)) := by
  have he : (A.filter (alive S N i)).filter
      (fun n => ¬outside (S i) n ≤ cutoff N i) = A.filter (alive S N (i+1)) := by
    ext n
    simp only [mem_filter,alive,not_le, Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      refine ⟨ha,fun k hk => ?_⟩
      rcases lt_or_eq_of_le hk with hl|rfl
      · exact hb _ hl
      · exact hc
    · rintro ⟨ha,hb⟩
      exact ⟨⟨ha,fun k hk => hb k hk.le⟩,hb i le_rfl⟩
  have hh := sum_filter_add_sum_filter_not (A.filter (alive S N i))
    (fun n => outside (S i) n ≤ cutoff N i) recip
  rw [he, filter_filter] at hh
  have hx : (A.filter (fun n => alive S N i n ∧ outside (S i) n ≤ cutoff N i)) =
      A.filter (stop S N i) := by ext; simp [stop]
  rw [hx] at hh
  exact hh.symm

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

theorem H_log (N : ℕ) : log ((N : ℝ)+1) ≤ harmonicReal N := by
  rw [show harmonicReal N = (harmonic N : ℝ) by
    simp only [harmonicReal, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]]
  simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic N

theorem log_H {N : ℕ} (hN : 1 ≤ N) : log (N : ℝ) ≤ harmonicReal N :=
  (log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one)).trans (H_log N)

theorem H_upper {N : ℕ} (_hN : 1 ≤ N) : harmonicReal N ≤ 1 + log (N : ℝ) := by
  rw [show harmonicReal N = (harmonic N : ℝ) by
    simp only [harmonicReal, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]]
  exact harmonic_le_one_add_log N

theorem survival (S : ℕ → Finset ℕ) {N i : ℕ} (hN : 1 ≤ N)
    (hi : (2 : ℝ)^i ≤ log N) :
    wt (Icc 1 N) (alive S N (i+1)) ≤ 2 * harmonicReal N / 2^i := by
  let M := ⌊exp (cutoff N i)⌋₊
  have hm : (M : ℝ) ≤ exp (cutoff N i) := Nat.floor_le (exp_pos _).le
  have hp : (0 : ℝ) < N := by positivity
  have hc : cutoff N i ≤ log N :=
    sub_le_self _ (div_nonneg ((by positivity : 0 ≤ (2 : ℝ)^i).trans hi) (by positivity))
  have hmN : M ≤ N := by
    have hh := hm.trans (exp_le_exp.2 hc)
    rw [exp_log hp] at hh
    exact_mod_cast hh
  have ht : cutoff N i ≤ harmonicReal M := by
    have hh : exp (cutoff N i) ≤ (M : ℝ)+1 := (Nat.lt_floor_add_one _).le
    exact (le_log_iff_exp_le (by positivity)).2 hh |>.trans (H_log M)
  let A := (Icc 1 N).filter (alive S N (i+1))
  have hdis : Disjoint (Icc 1 M) A := by
    apply disjoint_left.2
    intro n hn ha
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    have ho := ((mem_filter.mp ha).2 i (Nat.lt_succ_self _)).trans_le (outside_le _ _)
    have hh := (Nat.cast_le.mpr hu).trans hm
    exact (not_le_of_gt ho) ((log_le_iff_le_exp (by positivity)).2 hh)
  have he : wt (Icc 1 N) (alive S N (i+1)) + harmonicReal M ≤ harmonicReal N := by
    change (∑ n ∈ A, recip n) + (∑ n ∈ Icc 1 M, recip n) ≤ _
    rw [← sum_union hdis.symm]
    exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _)
      (Icc_subset_Icc le_rfl hmN)) (fun _ _ _ => by unfold recip; positivity)
  have hv : 1 ≤ log N / 2^i := (one_le_div (by positivity)).2 hi
  unfold cutoff at ht
  have hh := div_le_div_of_nonneg_right (log_H hN) (show (0 : ℝ) ≤ 2^i by positivity)
  rw [mul_div_assoc]
  linarith only [hv,ht,hh,he,H_upper hN]

theorem initial (A : Finset ℕ) (S : ℕ → Finset ℕ) (N : ℕ) :
    wt A (alive S N 0) = ∑ n ∈ A, recip n := by
  unfold wt
  rw [filter_true_of_mem]
  intro n _
  exact fun k hk => by omega

theorem telescope {S : ℕ → Finset ℕ} {N K : ℕ} {A : Finset ℕ}
    (hN : 1 ≤ N) (hK : (2 : ℝ)^K ≤ log N) (hA : A ⊆ Icc 1 N)
    {U D : ℝ} (hu : 0 ≤ U) (hd : 0 ≤ D)
    (h : ∀ i ≤ K, wt A (stop S N i) ≤ wt (Icc 1 N) (stop S N i) * (U+i*D)) :
    (∑ n ∈ A, recip n) ≤ harmonicReal N * (U + 4*D + 2/2^K) := by
  let F (i : ℕ) := wt A (alive S N i) - wt (Icc 1 N) (alive S N i) * (U + i*D)
  have hH := (harmonic_pos hN).le
  have hi (i : ℕ) (hi : i ≤ K+1) :
      F 0 ≤ F i + 4*D*harmonicReal N*(1-1/2^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hik : i ≤ K := by omega
      have hh := ih (by omega)
      have hs := mul_le_mul_of_nonneg_right
        (survival S hN ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hik).trans hK)) hd
      have hf : F i ≤ F (i+1) + (2*harmonicReal N/2^i)*D := by
        unfold F
        rw [split_stop S N i A, split_stop S N i (Icc 1 N), Nat.cast_succ]
        linarith only [hs,h i hik]
      refine hh.trans ((add_le_add_left hf _).trans_eq ?_)
      rw [pow_succ]
      ring
  have hl : wt A (alive S N (K+1)) ≤ 2 * harmonicReal N / 2^K := by
    refine le_trans ?_ (survival S hN hK)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hA)
      (fun _ _ _ => by unfold recip; positivity)
  have he : F (K+1) ≤ 2 * harmonicReal N / 2^K := by
    apply le_trans _ hl
    exact sub_le_self _ (mul_nonneg (wt_nn ..) (by positivity))
  have hx : 4*D*harmonicReal N*(1-1/2^(K+1)) ≤ 4*D*harmonicReal N :=
    mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have hg := (hi _ le_rfl).trans (add_le_add he hx)
  unfold F at hg
  rw [initial,initial,Nat.cast_zero,zero_mul,add_zero] at hg
  change _ - harmonicReal N * U ≤ _ at hg
  rw [show 2*harmonicReal N/2^K = harmonicReal N*(2/2^K) by ring] at hg
  linarith only [hg]

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

def Mertens (C : ℝ) : Prop :=
  ∀ N : ℕ, 3 ≤ N →
    |∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / p - scale N| ≤ C

def FirstMertens (C : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    |∑ p ∈ (Icc 1 N).filter Nat.Prime, log (p : ℝ) / p - log (N : ℝ)| ≤ C

def stages (t : ℝ) := ⌈2*log t / log 2⌉₊
def low (t : ℝ) := ⌈t^2⌉₊
def widthAt (N : ℕ) (t : ℝ) (i : ℕ) := log (N : ℝ) / ((2*log t)*2^i)
def high (b : ℝ) := ⌈exp (b/4)⌉₊
def band (P : Set ℕ) (N : ℕ) (t : ℝ) (i : ℕ) :=
  (primes P N).filter fun p => low t < p ∧ p ≤ high (widthAt N t i)

def slack (C : ℝ) := 4*C + log 4 + log 3 + log 2 + 1

structure Large (C t : ℝ) : Prop where
  big : 8 ≤ t
  logs : 1 ≤ log t
  room : slack C + 4*log t + log 2 + log 8 ≤ t/2

theorem eventually_large (C : ℝ) : ∀ᶠ t : ℝ in atTop, Large C t := by
  filter_upwards [eventually_ge_atTop (8 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (4*(slack C + log 2 + log 8)),
    isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1/16 by norm_num)]
    with t ht hl h h'
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ log t by linarith),
    abs_of_nonneg (show 0 ≤ t by linarith)] at h'
  exact ⟨ht,hl,by linarith⟩

variable {P : Set ℕ} {N i : ℕ} {C t b : ℝ}

theorem prime_sub (P : Set ℕ) (N : ℕ) :
    primes P N ⊆ (Icc 1 N).filter Nat.Prime :=
  fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

theorem total_le (hc : Mertens C) (hN : 3 ≤ N) (P : Set ℕ) :
    intensity P N ≤ scale N + C := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (prime_sub P N) (fun _ _ _ => by positivity)) ?_
  linarith [(abs_le.mp (hc N hN)).2]

theorem low_spec (H : Large C t) : 3 ≤ low t ∧ scale (low t) ≤ log 3 + log (log t) := by
  have ht := H.big
  have hl := H.logs
  have hp : 0 < t := by linarith
  have hn : t^2 ≤ low t := Nat.le_ceil _
  have hn' : (low t : ℝ) < t^2+1 := Nat.ceil_lt_add_one (sq_nonneg t)
  have hlo : (3 : ℝ) ≤ low t := by nlinarith
  refine ⟨by exact_mod_cast hlo,?_⟩
  have hhi : (low t : ℝ) ≤ t^3 := by
    have hh := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
    nlinarith
  have hh := log_le_log (show (0 : ℝ) < low t by linarith) hhi
  rw [Real.log_pow] at hh
  push_cast at hh
  rw [← log_mul (by norm_num) (by linarith)]
  exact log_le_log (log_pos (by linarith : (1 : ℝ) < low t)) hh

theorem high_spec (hb : 8 ≤ b) :
    3 ≤ high b ∧ b/4 ≤ log (high b : ℝ) ∧ log (high b : ℝ) ≤ b/2 := by
  have hh : exp (b/4) ≤ high b := Nat.le_ceil _
  have hh' : (high b : ℝ) < exp (b/4)+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have he := add_one_le_exp (b/4)
  have hp := (exp_pos _).trans_le hh
  refine ⟨by exact_mod_cast (show (3 : ℝ) ≤ high b by linarith),
    (le_log_iff_exp_le hp).2 hh,(log_le_iff_le_exp hp).2 ?_⟩
  rw [show b/2 = b/4+b/4 by ring,exp_add]
  nlinarith

theorem stages_spec (H : Large C t) :
    t^2 ≤ (2 : ℝ)^(stages t) ∧
      (stages t : ℝ)*log 2 ≤ 2*log t+log 2 := by
  have hp : 0 < t := by linarith [H.big]
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hlog : 0 < log t := by linarith [H.logs]
  have hlo : 2*log t / log 2 ≤ stages t := Nat.le_ceil _
  have hhi : (stages t : ℝ) < 2*log t / log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [← log_le_log_iff (by positivity : 0 < t^2) (by positivity : (0 : ℝ) < 2^stages t),
    Real.log_pow,Real.log_pow]
  push_cast
  constructor
  · exact (div_le_iff₀ hl).1 hlo
  · linarith [(le_div_iff₀ hl).1 (show (stages t : ℝ)-1 ≤ 2*log t/log 2 by linarith)]

theorem width_spec (hC : 0 ≤ C) (H : Large C t) (hN : 3 ≤ N) (hL : t ≤ scale N + C)
    (hi : i ≤ stages t) :
    8 ≤ widthAt N t i ∧ (2 : ℝ)^i ≤ log N ∧
    log (widthAt N t i) = scale N - log 2 - log (log t) - i*log 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hl := H.logs
  have ht : 0 < log t := by linarith
  have hh := mul_le_mul_of_nonneg_right
    (show (i : ℝ) ≤ stages t by exact_mod_cast hi) h2.le
  have hx := (stages_spec H).2
  have hp := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hpos : 0 < widthAt N t i := by unfold widthAt; positivity
  have he : log (widthAt N t i) = scale N - log 2 - log (log t) - i*log 2 := by
    rw [widthAt, log_div hp.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by norm_num) ht.ne', Real.log_pow, scale]
    ring
  have hr := H.room
  unfold slack at hr
  have h8 : 8 ≤ widthAt N t i := by
    rw [← log_le_log_iff (by norm_num) hpos,he]
    linarith [log_le_sub_one_of_pos ht,H.big,log_pos (by norm_num : (1 : ℝ) < 3),
      log_pos (by norm_num : (1 : ℝ) < 4)]
  refine ⟨h8,?_,he⟩
  have hdiv := (le_div_iff₀ (by positivity : 0 < (2*log t)*2^i)).1 h8
  linarith [mul_le_mul_of_nonneg_right hl (show (0 : ℝ) ≤ 2^i by positivity),
    show (0 : ℝ) < 2^i by positivity]

theorem band_nested (hN : 3 ≤ N) (hl : 1 ≤ log t) (P : Set ℕ)
    (i k : ℕ) (hk : k ≤ i) :
    band P N t i ⊆ band P N t k := by
  have hp := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have ht : 0 < log t := by linarith
  intro p h
  obtain ⟨h,hlo,hhi⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨h,hlo,hhi.trans (Nat.ceil_mono (exp_le_exp.2
    (div_le_div_of_nonneg_right ?_ (by norm_num))))⟩
  exact div_le_div_of_nonneg_left hp.le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by positivity))

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

variable {P : Set ℕ} {N i : ℕ} {C t b : ℝ}

theorem band_window {D : ℝ} (hd : 0 ≤ D) (hf : FirstMertens D)
    (H : Large C t) (P : Set ℕ) (hb : 8 ≤ widthAt N t i) :
    Window P (band P N t i) (widthAt N t i) (1+D) ∧
    symmetricSquares (band P N t i) ≤ 1/t^2 := by
  let S := band P N t i
  let b := widthAt N t i
  obtain ⟨hl,_,hhi⟩ := high_spec hb
  have ha := (low_spec H).1
  have ht := H.big
  have hx : symmetricSquares S ≤ 1/t^2 := by
    have hh : (∑ p ∈ S, 1/(p : ℝ)^2) ≤ 1/(low t : ℝ) := by
      apply square_sum (N := N) (by omega)
      intro p hp
      obtain ⟨h,hp,_⟩ := mem_filter.mp hp
      obtain ⟨hu,h',_⟩ := mem_filter.mp h
      exact ⟨h',hp,(mem_Icc.mp hu).2⟩
    simp only [symmetricSquares,symmetricWeight,div_pow,one_pow]
    exact hh.trans (one_div_le_one_div_of_le (by nlinarith)
      (Nat.le_ceil _))
  have hg (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ∈ P :=
    (mem_filter.mp (mem_filter.mp hp).1).2
  refine ⟨⟨by linarith,hg,?_,?_,hx.trans ((div_le_one (by nlinarith)).2 (by nlinarith))⟩,hx⟩
  · intro p hp
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hp
    have hp4 : 4 ≤ p := by omega
    exact ⟨hp4, (log_le_log (by positivity) (Nat.cast_le.mpr h2)).trans hhi⟩
  · have hs : S ⊆ (Icc 1 (high b)).filter Nat.Prime := by
      intro p hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hg _ hp).1.pos,(mem_filter.mp hp).2.2⟩,(hg _ hp).1⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs ?_) ?_
    · intro p hp _
      exact div_nonneg (log_nonneg (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1))
        (Nat.cast_nonneg _)
    · have h := (abs_le.mp (hf (high b) (by unfold b; omega))).2
      unfold b at h
      nlinarith

theorem band_account {m k : ℕ} (hm : m ≤ N) (P : Set ℕ) :
    intensity P N ≤
      symmetricMass ((primes P N).filter (fun p => k < p ∧ p ≤ m)) +
      (∑ p ∈ (Icc 1 k).filter Nat.Prime, recip p) +
      ((∑ p ∈ (Icc 1 N).filter Nat.Prime, recip p) -
        ∑ p ∈ (Icc 1 m).filter Nat.Prime, recip p) := by
  let S := primes P N
  let A := (Icc 1 N).filter Nat.Prime
  let B := (Icc 1 m).filter Nat.Prime
  have hsub : B ⊆ A := filter_subset_filter _ (Icc_subset_Icc le_rfl hm)
  have he : (∑ p ∈ A, recip p) - ∑ p ∈ B, recip p = ∑ p ∈ A \ B, recip p :=
    (sum_sdiff_eq_sub hsub).symm
  have hh : ∑ p ∈ S.filter (fun p => ¬p ≤ m), recip p ≤ ∑ p ∈ A \ B, recip p := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold recip; positivity)
    intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨prime_sub P N hp,fun h => hq (mem_Icc.mp (mem_filter.mp h).1).2⟩
  have hl : ∑ p ∈ (S.filter (· ≤ m)).filter (fun p => ¬k < p), recip p ≤
      ∑ p ∈ (Icc 1 k).filter Nat.Prime, recip p := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold recip; positivity)
    intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    have hv := (mem_filter.mp (mem_filter.mp hp).1).2.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hv.pos,le_of_not_gt hq⟩,hv⟩
  change (∑ p ∈ S, recip p) ≤ _ + _ + ((∑ p ∈ A, recip p) - ∑ p ∈ B, recip p)
  rw [he, ← sum_filter_add_sum_filter_not S (· ≤ m) recip,
    ← sum_filter_add_sum_filter_not (S.filter (· ≤ m)) (k < ·) recip]
  refine add_le_add (add_le_add (le_of_eq ?_) hl) hh
  rw [filter_filter]
  exact sum_congr (by ext; simp [S,and_comm]) fun _ _ => rfl

theorem band_mass (hC : 0 ≤ C) (hc : Mertens C) (H : Large C t) (hN : 3 ≤ N)
    (he : intensity P N = t) (hi : i ≤ stages t) :
    t/2 ≤ symmetricMass (band P N t i) ∧
    |symmetricMass (band P N t i) - t| ≤ slack C + 2*log (log t) + i*log 2 := by
  let b := widthAt N t i
  obtain ⟨hb,_,hb'⟩ := width_spec hC H hN (he ▸ total_le hc hN P) hi
  obtain ⟨hl,hl'⟩ := low_spec H
  obtain ⟨hh,hhi,hh'⟩ := high_spec hb
  have ht := H.logs
  have h0 := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have h1 : (1 : ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have hbN : b ≤ log N := div_le_self h0.le (by nlinarith)
  have hm : high b ≤ N := by
    have hp : (0 : ℝ) < high b := by exact_mod_cast (show 0 < high b by unfold b; omega)
    rw [← Nat.cast_le (α := ℝ), ← log_le_log_iff hp (by positivity)]
    exact hh'.trans (by linarith)
  have hlog : log b - log 4 ≤ scale (high b) := by
    have hpos : 0 < b := by unfold b; linarith
    rw [← log_div hpos.ne' (by norm_num)]
    exact log_le_log (by positivity) hhi
  have hv : symmetricMass (band P N t i) ≤ t := by
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      by unfold symmetricWeight; positivity)
  have hv' : t - symmetricMass (band P N t i) ≤ slack C + 2*log (log t) + i*log 2 := by
    have ha := band_account (k := low t) hm P
    change intensity P N ≤ symmetricMass (band P N t i) + _ + _ at ha
    unfold b at hlog
    unfold slack
    unfold recip at ha
    linarith only [he,ha,hlog,hb',hl',(abs_le.mp (hc N hN)).2,
      (abs_le.mp (hc _ hl)).2,(abs_le.mp (hc _ hh)).1,hC]
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hv)]
  refine ⟨?_,hv'⟩
  have hii := mul_le_mul_of_nonneg_right
    (show (i : ℝ) ≤ stages t by exact_mod_cast hi) (log_pos (by norm_num : (1 : ℝ) < 2)).le
  linarith only [hii,hv',(stages_spec H).2,H.room,log_le_sub_one_of_pos
    (show 0 < log t by linarith),log_pos (by norm_num : (1 : ℝ) < 8)]

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

def eta (t : ℝ) := (1+log (log t)) / √t

def budget (r : ℕ) (t : ℝ) := capScale r t / √t

def fixed (C D : ℝ) := 8*slack C + 22 + 2*exp (2*(1+D)+8)

theorem slack_pos {C : ℝ} (hc : 0 ≤ C) : 0 < slack C := by
  unfold slack
  linarith [log_pos (by norm_num : (1 : ℝ) < 4),log_pos (by norm_num : (1 : ℝ) < 3),
    log_pos (by norm_num : (1 : ℝ) < 2)]

theorem fixed_pos {C : ℝ} (hc : 0 ≤ C) (D : ℝ) : 0 < fixed C D := by
  unfold fixed
  have := slack_pos hc
  positivity

theorem budget_nn (r : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ budget r t := by
  unfold budget capScale
  positivity

theorem inv_sq_budget {t : ℝ} (ht : 1 ≤ t) {r : ℕ} (hr : 2 ≤ r) :
    1/t^2 ≤ budget r t := by
  have hp : 0 < t := by linarith
  have hs : √t ≤ t := (sqrt_le_left hp.le).2 (by nlinarith)
  rw [show 1/t^2 = (1/t)/t by ring]
  exact (div_le_div_of_nonneg_right (cap_min ht hr) hp.le).trans
    (div_le_div_of_nonneg_left (by unfold capScale; positivity) (sqrt_pos.2 hp) hs)

variable {P : Set ℕ} {N i r : ℕ} {C D t : ℝ}

theorem stop_estimate (hC : 0 ≤ C) (hc : Mertens C) (hd : 0 ≤ D) (hf : FirstMertens D)
    (H : Large C t) (hN : 3 ≤ N) (he : intensity P N = t) (hi : i ≤ stages t)
    (hsmall : exp (-t/16) ≤ 1/t^2) (hr : 2 ≤ r) {A : Finset ℕ}
    (hA : feasible P r N A) :
    wt A (stop (band P N t) N i) ≤ wt (Icc 1 N) (stop (band P N t) N i) *
      (smoothedTuran r t + (fixed C D + 16 * log (log t))*budget r t +
        i*(8 * log 2 * budget r t)) := by
  have ht := H.big
  have hp : 0 < t := by linarith
  have hl := H.logs
  have hl' : 0 < log t := by linarith
  have hb := (width_spec hC H hN (he ▸ total_le hc hN P) hi).1
  obtain ⟨hw,hx⟩ := band_window hd hf H P hb
  obtain ⟨hv,hu⟩ := band_mass hC hc H hN he hi
  have hcut : cutoff N i = log N - 2*log t * widthAt N t i := by
    unfold cutoff widthAt
    field_simp
  have hbnd := stopped_bound (band_nested hN hl P i) hw (by omega) hr hA hcut
  refine hbnd.trans (mul_le_mul_of_nonneg_left ?_ (wt_nn ..))
  let v := symmetricMass (band P N t i)
  have hh : smoothedTuran r v - smoothedTuran r t ≤
      8 * (slack C + 2*log (log t) + i*log 2)*budget r t + 2 * exp (-t/16) := by
    refine (abs_le.mp (poisson_stability hp hv r 0)).2.trans (add_le_add_left ?_ _)
    rw [Nat.cast_zero, add_zero, budget]
    refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hu (sqrt_nonneg _))
      (show 0 ≤ 8*capScale r t by unfold capScale; positivity)) (le_of_eq ?_)
    ring
  have htail : exp (2*(1+D)+8 - 2*log t) =
      exp (2*(1+D)+8) * (1/t^2) := by
    rw [exp_sub, two_mul (log t), exp_add (log t), exp_log hp]
    ring
  have hq := inv_sq_budget (show 1 ≤ t by linarith) hr
  have he' := mul_le_mul_of_nonneg_left hq (exp_pos (2*(1+D)+8)).le
  rw [htail,fixed]
  unfold v at hh
  linarith only [hh,hx,hsmall,hq,he']

theorem upper_bound : ∃ K t₀ : ℝ, 0 < K ∧ 4 ≤ t₀ ∧ ∀ (P : Set ℕ) (N r : ℕ),
    3 ≤ N → 2 ≤ r → ∀ t : ℝ, intensity P N = t → t₀ ≤ t →
    mass P r N / harmonicReal N ≤ smoothedTuran r t + K * eta t * capScale r t := by
  obtain ⟨C,hC,hc⟩ := mertens_second_bounded
  obtain ⟨D,hD,hd⟩ := mertens_first_bounded
  obtain ⟨t₀,hh⟩ := eventually_atTop.1 ((eventually_large C).and switch_parameters)
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hF := fixed_pos hC.le D
  let K := fixed C D + 32*log 2 + 18
  refine ⟨K,max 4 t₀,by unfold K; positivity,le_max_left ..,?_⟩
  intro P N r hN hr t he ht
  obtain ⟨H,ht4,_,_,hsmall,_⟩ := hh _ ((le_max_right ..).trans ht)
  have hp : 0 < t := by linarith
  have hb := budget_nn r hp
  have hl := log_nonneg H.logs
  have hv := smoothedTuran_nonneg r hp.le
  have hH := harmonic_pos (show 1 ≤ N by omega)
  have hK := (width_spec hC.le H hN (he ▸ total_le hc hN P) (i := stages t) le_rfl).2.1
  rw [div_le_iff₀ hH, mul_comm _ (harmonicReal N)]
  unfold mass
  apply csSup_le
  · have h0 : feasible P r N ∅ := by simp [feasible, reps, representations]
    exact ⟨_,∅,h0,rfl⟩
  rintro _ ⟨A,hA,rfl⟩
  have hu := telescope (S := band P N t) (K := stages t)
    (U := smoothedTuran r t + (fixed C D + 16*log (log t))*budget r t)
    (D := 8 * log 2 * budget r t) (by omega) hK
    (fun n hn => mem_Icc.mpr (hA.1 n hn)) (by positivity) (by positivity)
    (fun i hi => stop_estimate hC.le hc hD.le hd H hN he hi hsmall hr hA)
  have heq : (reciprocalMass A : ℝ) = ∑ n ∈ A, recip n := by
    simp [reciprocalMass,recip]
  change (reciprocalMass A : ℝ) ≤ _
  rw [heq]
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ hH.le)
  have hk : 2/(2 : ℝ)^stages t ≤ 2*budget r t := by
    rw [show 2/(2 : ℝ)^stages t = 2*(1/(2 : ℝ)^stages t) by ring]
    exact mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (by positivity)
      (stages_spec H).1).trans (inv_sq_budget (by linarith) hr)) (by norm_num)
  rw [show K * eta t * capScale r t = K * (1+log (log t)) * budget r t by
    unfold eta budget; ring]
  unfold K
  linarith only [hk, mul_nonneg (mul_nonneg hF.le hl) hb, mul_nonneg (mul_nonneg h2.le hl) hb,
    mul_nonneg hl hb,hb]

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

def profile (r : ℕ) (u : ℝ) := exp (-u) * entireF r u

theorem eta_zero : Tendsto eta atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ rate_zero
  · filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1] with t ht
    have := log_nonneg ht
    unfold eta
    positivity
  · filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1] with t ht
    exact div_le_div_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (show 0 < log t by linarith)])
      (sqrt_nonneg t)

theorem central_bound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in atTop,
    ∀ (P : Set ℕ) (N r : ℕ), 3 ≤ N → 2 ≤ r → intensity P N = t →
      |mass P r N / harmonicReal N - smoothedTuran r t| ≤ K * eta t * capScale r t := by
  obtain ⟨K,t₀,hK,_,hu⟩ := upper_bound
  obtain ⟨t₁,_,hl⟩ := lower_bound
  refine ⟨K+36,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop t₁,
    eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1] with t h₀ h₁ ht hlog
  intro P N r hN hr he
  have hn := log_nonneg hlog
  have hb : 0 ≤ eta t * capScale r t := by unfold eta capScale; positivity
  have hc : capScale r t / √t ≤ eta t * capScale r t := by
    unfold eta
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left
      (by unfold capScale; positivity) (by linarith)) (sqrt_nonneg _)
  have hlo := hl P N r (by omega) hr t he h₁
  rw [mul_div_assoc] at hlo
  rw [abs_le]
  constructor <;> linarith only [hlo,hu P N r hN hr t he h₀,hc,hb,mul_nonneg hK.le hb]

theorem profile_control : ∃ F : ℝ, 0 < F ∧ ∀ᶠ u : ℝ in atTop, ∀ r : ℕ, 2 ≤ r →
    0 < profile r u ∧ capScale r u ≤ 6144 * profile r u ∧
    |smoothedTuran r u - profile r u| ≤ 2*F * (1/u) * profile r u := by
  obtain ⟨F,u₀,hF,_,h⟩ := exp_neg_mul_entireF_approx
  refine ⟨F,hF,?_⟩
  filter_upwards [average_cap, eventually_ge_atTop u₀, eventually_ge_atTop (2*F)]
    with u hu h₀ h₁
  intro r hr
  have hp : 0 < u := by linarith
  have hh : |smoothedTuran r u - profile r u| ≤ F/u * smoothedTuran r u := by
    rw [abs_sub_comm]
    exact h u h₀ r hr
  have hn := smoothedTuran_nonneg r hp.le
  have he : smoothedTuran r u ≤ 2 * profile r u := by
    have hs : F/u ≤ 1/2 := (div_le_iff₀ hp).2 (by linarith)
    linarith only [(abs_le.mp hh).2,mul_le_mul_of_nonneg_right hs hn]
  exact ⟨mul_pos (exp_pos _) (entireF_pos r hp.le), by linarith [(hu r hr).2],
    hh.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))⟩

theorem eta_inv {u : ℝ} (hu : 1 ≤ u) (hl : 1 ≤ log u) : 1/u ≤ eta u := by
  have hh : √u ≤ u := (sqrt_le_left (by linarith)).2 (by nlinarith)
  exact (one_div_le_one_div_of_le (sqrt_pos.2 (by linarith)) hh).trans
    (div_le_div_of_nonneg_right (by linarith [log_nonneg hl]) (sqrt_nonneg _))

/-- Uniform in the set of primes, in N and in the cap. This is equation (3). -/
theorem arbitrary_primes : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in atTop,
    ∀ (P : Set ℕ) (N r : ℕ), 3 ≤ N → 2 ≤ r → intensity P N = t →
      |mass P r N / harmonicReal N - exp (-t) * entireF r t| ≤
        K * eta t * (exp (-t) * entireF r t) := by
  obtain ⟨F,hF,h⟩ := profile_control
  obtain ⟨K,hK,hh⟩ := central_bound
  refine ⟨6144*K+2*F,by positivity,?_⟩
  filter_upwards [h,hh,eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with t ht h₀ ht1 hl
  intro P N r hN hr he
  obtain ⟨hp,hb,hc⟩ := ht r hr
  have hi := eta_inv ht1 hl
  have hη : 0 ≤ eta t := (by positivity : 0 ≤ 1/t).trans hi
  have hx := (h₀ P N r hN hr he).trans (mul_le_mul_of_nonneg_left hb (mul_nonneg hK.le hη))
  have hy := hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 2*F by positivity)) hp.le)
  exact (abs_sub_le _ (smoothedTuran r t) _).trans ((add_le_add hx hy).trans_eq
    (by unfold profile; ring))

theorem eta_transfer {u v : ℝ} (hu : 1 ≤ u) (hl : 1 ≤ log u)
    (hv : u/2 ≤ v) (hv' : v ≤ 2*u) :
    eta v ≤ 4*eta u := by
  have hp : 0 < u := by linarith
  have hvp : 0 < v := by linarith
  have hll := log_nonneg hl
  have h2 := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hh : log v ≤ 2*log u := by
    have := log_le_log hvp hv'
    rw [log_mul (by norm_num) hp.ne'] at this
    linarith
  have h' : log (log v) ≤ 1+log (log u) := by
    by_cases hz : 0 < log v
    · have he := log_le_log hz hh
      rw [log_mul (by norm_num) (by linarith)] at he
      linarith
    · have h0 : log v ≤ 0 := le_of_not_gt hz
      have ha : log v ≥ -1 := by
        have := log_le_log (by positivity) hv
        rw [log_div hp.ne' (by norm_num)] at this
        linarith
      have hh' := log_nonpos (neg_nonneg.mpr h0) (show -log v ≤ 1 by linarith)
      rw [log_neg_eq_log] at hh'
      linarith
  have hs : √u ≤ 2*√v := by nlinarith [sq_sqrt hp.le, sq_sqrt hvp.le,sqrt_nonneg v]
  unfold eta
  rw [← mul_div_assoc,div_le_div_iff₀ (sqrt_pos.2 hvp) (sqrt_pos.2 hp)]
  linarith only [mul_le_mul_of_nonneg_right h' (sqrt_nonneg u),
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(1+log (log u))),
    mul_nonneg hll (sqrt_nonneg u)]

theorem cap_transfer {u v : ℝ} (hu : 0 < u) (hv : u/2 ≤ v) (r : ℕ) :
    capScale r v ≤ 2*capScale r u := by
  have hp : 0 < v := by linarith
  unfold capScale
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_min ((min_le_left ..).trans (by norm_num)) ((min_le_right ..).trans ?_)
  rw [← mul_div_assoc, div_le_div_iff₀ hp hu]
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) r)]

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

theorem translate : ∃ K : ℝ, 0 < K ∧ ∀ᶠ u : ℝ in atTop,
    ∀ (P : Set ℕ) (N r : ℕ) (z : ℝ), 3 ≤ N → 2 ≤ r → u ≤ log N →
    u/2 ≤ intensity P N → intensity P N ≤ 2*u →
    1+log (log u) ≤ z → |intensity P N-u| ≤ z →
    |mass P r N - log N * profile r u| ≤
      K * (z / √u) * (log N * profile r u) := by
  obtain ⟨F,hF,h⟩ := profile_control
  obtain ⟨K,hK,hh⟩ := central_bound
  obtain ⟨u₀,h₀⟩ := eventually_atTop.1 hh
  let L := (8*K+10)*6144 + 2*F
  have hL : 0 < L := by unfold L; positivity
  refine ⟨2*L+1,by positivity,?_⟩
  filter_upwards [h,switch_parameters,eventually_ge_atTop (2*u₀),
    tendsto_log_atTop.eventually_ge_atTop 1] with u hu ⟨hu4,_,_,hex,_⟩ hu₀ hl
  intro P N r z hN hr hlog hv hv' hz hz'
  let v := intensity P N
  let δ := z/√u
  have hp : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have ht := log_nonneg hl
  have hz0 : 0 < z := by linarith
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hη : eta u ≤ δ := div_le_div_of_nonneg_right hz (sqrt_nonneg _)
  have hi := (eta_inv hu1 hl).trans hη
  have he := (eta_transfer hu1 hl hv hv').trans
    (mul_le_mul_of_nonneg_left hη (by norm_num : (0 : ℝ) ≤ 4))
  have hs : 0 ≤ capScale r u := by unfold capScale; positivity
  have hv0 : 0 < v := by unfold v; linarith
  have hh₁ := h₀ v (by unfold v; linarith) P N r hN hr rfl
  have h₁ : |mass P r N / harmonicReal N - smoothedTuran r v| ≤
      8*K*δ*capScale r u := by
    refine hh₁.trans ?_
    have hj := mul_le_mul he (cap_transfer hp hv r)
      (by change 0 ≤ capScale r v; unfold capScale; positivity) (show 0 ≤ 4*δ by positivity)
    linarith only [mul_le_mul_of_nonneg_left hj hK.le]
  have h₂ : |smoothedTuran r v - smoothedTuran r u| ≤ 10*δ*capScale r u := by
    refine (poisson_stability hp hv r 0).trans ?_
    rw [Nat.cast_zero,add_zero]
    have hq : exp (-u/16) ≤ δ*capScale r u := by
      refine hex.trans ((inv_sq_budget hu1 hr).trans ?_)
      rw [show budget r u = (1/√u) * capScale r u by unfold budget; ring]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (show 1 ≤ z by linarith) (sqrt_nonneg _)) hs
    have hm : |v-u|/√u ≤ δ := div_le_div_of_nonneg_right hz' (sqrt_nonneg _)
    linarith only [hq,mul_le_mul_of_nonneg_right hm hs]
  obtain ⟨hpos,hcap,h₃⟩ := hu r hr
  have hb : |mass P r N / harmonicReal N - profile r u| ≤ L * δ * profile r u := by
    refine (abs_sub_le _ (smoothedTuran r u) _).trans
      ((add_le_add ((abs_sub_le _ (smoothedTuran r v) _).trans (add_le_add h₁ h₂)) h₃).trans ?_)
    unfold L
    linarith only [mul_le_mul_of_nonneg_left hcap (show 0 ≤ (8*K+10)*δ by positivity),
      mul_le_mul_of_nonneg_right hi (show 0 ≤ 2*F*profile r u by positivity)]
  have hH := harmonic_pos (show 1 ≤ N by omega)
  have hm := H_upper (show 1 ≤ N by omega)
  have hn := log_H (show 1 ≤ N by omega)
  have hn' : 1 ≤ δ * log N := by
    have hx := (div_le_iff₀ hp).1 hi
    linarith [mul_le_mul_of_nonneg_left hlog hd]
  have ha : |mass P r N - harmonicReal N * profile r u| ≤
      2 * log N * (L*δ*profile r u) := by
    have hj := mul_le_mul (show harmonicReal N ≤ 2*log N by linarith) hb
      (abs_nonneg _) (show 0 ≤ 2*log N by linarith)
    rw [← abs_of_pos hH, ← abs_mul, mul_sub, abs_of_pos hH, mul_div_cancel₀ _ hH.ne'] at hj
    exact hj
  refine (abs_sub_le _ (harmonicReal N * profile r u) _).trans ?_
  rw [← sub_mul, abs_mul, abs_of_pos hpos, abs_of_nonneg (sub_nonneg.mpr hn)]
  change _ ≤ (2*L+1)*δ*_
  linarith only [ha,mul_le_mul_of_nonneg_right hn' hpos.le,mul_le_mul_of_nonneg_right hm hpos.le]

theorem intensity_all (N : ℕ) :
    intensity Set.univ N = ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ)/p := by
  simp [intensity,primes]

/-- Equation (2) with the adaptive rate, uniform in every integer cap r ≥ 2. -/
theorem sharp_all_primes :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
      |maxMass r N - erdos_538.answer r N| ≤
        K * eta (log (log N)) * erdos_538.answer r N := by
  obtain ⟨K,hK,hh⟩ := translate
  obtain ⟨C,hC,hc⟩ := mertens_second_bounded
  refine ⟨K*(1+C),by positivity,?_⟩
  filter_upwards [scale_atTop.eventually hh,scale_atTop.eventually_ge_atTop (2*C),
    (tendsto_log_atTop.comp scale_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop (3 : ℕ)] with N hu huC hl hN
  intro r hr
  let u := scale N
  have hp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have h0 : 0 < u := by unfold u; linarith
  have hh' : u ≤ log N := by unfold u scale; linarith [log_le_sub_one_of_pos hp]
  have hi : |intensity Set.univ N-u| ≤ C := by rw [intensity_all]; exact hc N hN
  have hll : 0 ≤ log (log u) := log_nonneg hl
  have hz : (1+C)*(1+log (log u)) ≥ 1+log (log u) := by nlinarith
  have hz' : (1+C)*(1+log (log u)) ≥ C := by nlinarith
  change 2*C ≤ u at huC
  have hv : u/2 ≤ intensity Set.univ N := by linarith [(abs_le.mp hi).1]
  have hv' : intensity Set.univ N ≤ 2*u := by linarith [(abs_le.mp hi).2]
  have h := hu Set.univ N r _ hN hr hh' hv hv' hz (hi.trans hz')
  have he : log N * profile r u = erdos_538.answer r N := by
    unfold profile u scale erdos_538.answer
    rw [exp_neg, exp_log hp, ← mul_assoc, mul_inv_cancel₀ hp.ne',one_mul]
  rw [mass_univ,he] at h
  refine h.trans_eq ?_
  change K * ((1+C)*(1+log (log u))/√u) * erdos_538.answer r N =
    K*(1+C)*eta u*erdos_538.answer r N
  unfold eta
  ring

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

def polynomialCut (r : ℕ) (u : ℝ) :=
  ∑ j ∈ range (⌊2*u⌋₊+1), (cCoeff r j : ℝ) * u^j / (j.factorial : ℝ)

theorem cut_error (r : ℕ) {u : ℝ} (hu : 0 < u) :
    |profile r u - exp (-u) * polynomialCut r u| ≤ exp (-u/16) := by
  let f (j : ℕ) := (cCoeff r j : ℝ) * poissonWeight u j
  let S := range (⌊2*u⌋₊+1)
  have hn (j) : 0 ≤ f j := mul_nonneg (cCoeff_nonneg r j) (prob_nonneg hu.le j)
  have hp (j) : f j ≤ poissonWeight u j :=
    mul_le_of_le_one_left (prob_nonneg hu.le j) (cCoeff_le_one ..)
  have hs : HasSum f (profile r u) := by
    have hh := (prob_sum u).summable.of_nonneg_of_le hn hp
    have he : profile r u = ∑' j, f j := by
      rw [profile,entireF,← tsum_mul_left]
      exact tsum_congr fun j => by unfold f poissonWeight; ring
    rw [he]
    exact hh.hasSum
  have he : exp (-u) * polynomialCut r u = ∑ j ∈ S, f j := by
    rw [polynomialCut,mul_sum]
    exact sum_congr rfl fun j _ => by unfold f poissonWeight; ring
  have hc : HasSum (fun j => if j ∈ S then f j else 0) (∑ j ∈ S, f j) := by
    rw [show ∑ j ∈ S, f j = ∑ j ∈ S, if j ∈ S then f j else 0 from
      sum_congr rfl fun _ hj => (ite_eq_left hj).symm]
    exact hasSum_sum_of_ne_finset_zero fun _ hj => ite_eq_right hj
  rw [he,abs_of_nonneg (sub_nonneg.mpr ((hs.summable.sum_le_tsum S (fun j _ => hn j)).trans_eq hs.tsum_eq))]
  have hw : 0 < u/2 := by positivity
  refine (hasSum_le ?_ (hs.sub hc) (prob_cut hu.le
    (fun j => u+u/2 ≤ (j : ℝ))).hasSum).trans
    ((poisson_upper_tail hw le_rfl).trans (exp_le_exp.2 ?_))
  · intro j
    by_cases hj : j ∈ S
    · simp only [hj,ite_true,sub_self]
      split <;> simp [prob_nonneg hu.le]
    · have h : 2*u < (j : ℝ) := (Nat.lt_floor_add_one (2*u)).trans_le (by
        have h' : ⌊2*u⌋₊+1 ≤ j := le_of_not_gt (fun h => hj (mem_range.mpr h))
        exact_mod_cast h')
      simp only [hj,ite_false,sub_zero,show u+u/2 ≤ (j : ℝ) by linarith,ite_true]
      exact hp j
  · field_simp
    linarith

theorem relative_cut : ∀ᶠ u : ℝ in atTop, ∀ r : ℕ, 2 ≤ r →
    |entireF r u - polynomialCut r u| ≤ 6144 * (1/u) * entireF r u := by
  obtain ⟨_,_,h⟩ := profile_control
  filter_upwards [h,switch_parameters] with u hu ⟨h4,_,_,he,_⟩
  intro r hr
  have hp : 0 < u := by linarith
  have hx := (cap_min (show 1 ≤ u by linarith) hr).trans (hu r hr).2.1
  have hh := (cut_error r hp).trans he
  apply le_of_mul_le_mul_left _ (exp_pos (-u))
  unfold profile at hh hx
  rw [← mul_sub,abs_mul,abs_of_pos (exp_pos _)] at hh
  refine hh.trans ?_
  rw [show 1/u^2 = (1/u)*(1/u) by ring]
  exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1/u)).trans_eq (by ring)

/-- Replacing the complete series by the finite sum preserves the sharp rate. -/
theorem sharp_finite :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, 2 ≤ r →
      |maxMass r N - polynomialCut r (scale N)| ≤
        K * eta (scale N) * polynomialCut r (scale N) := by
  obtain ⟨K,hK,hh⟩ := sharp_all_primes
  refine ⟨2*(K+6144),by positivity,?_⟩
  filter_upwards [hh,scale_atTop.eventually relative_cut,scale_atTop.eventually_ge_atTop 12288,
    (tendsto_log_atTop.comp scale_atTop).eventually_ge_atTop 1] with N hn hc hN hl
  intro r hr
  let u := scale N
  have hp : 0 < u := by unfold u; linarith
  have hf := entireF_pos r hp.le
  have hi := eta_inv (show 1 ≤ u by unfold u; linarith) hl
  have hη : 0 ≤ eta u := (by positivity : 0 ≤ 1/u).trans hi
  have hb : 6144*(1/u) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    unfold u
    linarith
  have he : entireF r u ≤ 2*polynomialCut r u := by
    linarith only [(abs_le.mp (hc r hr)).2,mul_le_mul_of_nonneg_right hb hf.le]
  have hx : |maxMass r N - entireF r u| ≤ K * eta u * entireF r u := hn r hr
  refine (abs_sub_le _ (entireF r u) _).trans ((add_le_add hx (hc r hr)).trans ?_)
  change K*eta u*entireF r u + 6144*(1/u)*entireF r u ≤ 2*(K+6144)*eta u*polynomialCut r u
  linarith only [mul_le_mul_of_nonneg_right hi hf.le,
    mul_le_mul_of_nonneg_left he (show 0 ≤ (K+6144)*eta u by positivity)]

end
end Erdos538.Revision.Allowed

/-!
# A finite cyclic construction for growing caps

The elementary symmetric sum recurrence adapts Hamilton's
HarmonicTransfer.lean to arbitrary nonnegative weights.
-/
namespace Erdos538.Revision.Growing
open Finset Filter Real Asymptotics Allowed
open scoped Classical Topology
noncomputable section

section
variable {α : Type} [DecidableEq α] (f : α → ℝ)
private abbrev symmetricMass (S : Finset α) := ∑ p ∈ S, f p
private abbrev symmetricElem (S : Finset α) (j : ℕ) :=
  ∑ E ∈ S.powersetCard j, ∏ p ∈ E, f p
private abbrev symmetricOrdered (S : Finset α) (j : ℕ) :=
  (j.factorial : ℝ) * symmetricElem f S j

private theorem symmetric_ordered_succ (S : Finset α) (j : ℕ) :
    symmetricOrdered f S (j + 1) = ∑ p ∈ S, f p * symmetricOrdered f (S.erase p) j := by
  classical
  have slice (p : α) (hp : p ∈ S) :
      f p * symmetricElem f (S.erase p) j =
        ∑ E ∈ (S.powersetCard (j + 1)).filter (p ∈ ·), ∏ q ∈ E, f q := by
    unfold symmetricElem
    rw [mul_sum]
    have hn (E : Finset α) (hE : E ∈ (S.erase p).powersetCard j) : p ∉ E :=
      fun h => notMem_erase p S ((mem_powersetCard.mp hE).1 h)
    refine sum_bij' (fun E _ => insert p E) (fun E _ => E.erase p) ?_ ?_ ?_ ?_ ?_
    · intro E hE
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hE
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hp, hsub.trans
        (erase_subset ..)⟩, by rw [card_insert_of_notMem (hn E hE), hc]⟩, mem_insert_self ..⟩
    · intro E hE
      obtain ⟨h, hpE⟩ := mem_filter.mp hE
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp h
      exact mem_powersetCard.mpr ⟨erase_subset_erase p hsub, by rw [card_erase_of_mem hpE, hc]; omega⟩
    · exact fun E h => erase_insert (hn E h)
    · exact fun E h => insert_erase (mem_filter.mp h).2
    · exact fun E h => (prod_insert (hn E h)).symm
  have faces :
      (∑ p ∈ S, f p * symmetricElem f (S.erase p) j) =
        (j + 1 : ℝ) * symmetricElem f S (j + 1) := by
    rw [sum_congr rfl slice]
    simp_rw [sum_filter]
    rw [sum_comm]
    unfold symmetricElem
    rw [mul_sum]
    refine sum_congr rfl fun E hE => ?_
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hE
    rw [sum_ite_mem, inter_eq_right.mpr hsub, sum_const, nsmul_eq_mul, hc, Nat.cast_add_one]
  simp only [symmetricOrdered, mul_left_comm (f _) (j.factorial : ℝ),
    ← mul_sum, faces, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  ring

private theorem symmetric_deficit_nonneg (hf : ∀ a, 0 ≤ f a) (S : Finset α) (j : ℕ) :
    symmetricOrdered f S j ≤ symmetricMass f S ^ j := by
  induction j generalizing S with
  | zero => simp [symmetricOrdered, symmetricElem]
  | succ j ih =>
    rw [symmetric_ordered_succ, pow_succ', symmetricMass, sum_mul]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ((ih _).trans ?_) (hf p)
    exact pow_le_pow_left₀ (sum_nonneg fun p _ => hf p) (sum_le_sum_of_subset_of_nonneg
      (erase_subset p S) (fun q _ _ => hf q)) j

end

variable {m j r : ℕ} [NeZero m] {s : ℝ}

def layers (m j : ℕ) := (univ : Finset (Fin m)).powersetCard j

def prob (j : ℕ) (H : Finset (Finset (Fin m))) : ℝ :=
  (j.factorial : ℝ) * H.card / (m : ℝ)^j

def crowded (j r : ℕ) (T : Finset (Fin m)) :=
  (layers m j).filter fun E => r ≤ (E ∩ T).card

theorem crowded_bound (hs : 0 < s) (hs' : s ≤ 1/8) (T : Finset (Fin m))
    (hT : (j : ℝ) * (T.card : ℝ) / m ≤ (1-4*s)*r) :
    prob j (crowded j r T) ≤ exp (-s^2*r) := by
  let f (x : Fin m) : ℝ := if x ∈ T then exp s else 1
  have hn (x) : 0 ≤ f x := by unfold f; split <;> positivity
  have hE (E : Finset (Fin m)) : ∏ x ∈ E, f x = exp ((↑(E ∩ T).card : ℝ) * s) := by
    unfold f
    rw [← prod_filter,filter_mem_eq_inter,prod_const,exp_nat_mul]
  have hcost : (crowded j r T).card * exp ((r : ℝ)*s) ≤ symmetricElem f univ j := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum (g := fun E => ∏ x ∈ E, f x) ?_)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => prod_nonneg fun x _ => hn x)
    · intro E h
      rw [hE,exp_le_exp]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_filter.mp h).2) hs.le
  have he : symmetricMass f univ = (m : ℝ) + (T.card : ℝ) * (exp s - 1) := by
    have hh (x : Fin m) : f x = 1 + (if x ∈ T then exp s - 1 else 0) := by
      unfold f; split <;> ring
    simp only [symmetricMass,hh,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
      univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  let y := (T.card : ℝ) * (exp s - 1) / m
  have hy : symmetricMass f univ / m ≤ exp y := by
    rw [he,add_div,div_self hm.ne']
    exact (add_comm _ _).le.trans (add_one_le_exp y)
  have he' : exp s - 1 ≤ s*(1+2*s) := by
    have h := exp_le_inv_sub (show s < 1 by linarith)
    rw [← one_div,le_div_iff₀ (by linarith)] at h
    apply le_of_mul_le_mul_right _ (show 0 < 1-s by linarith)
    linarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1-2*s by linarith)]
  have hsmall : (j : ℝ)*y ≤ -s^2*r + r*s := by
    calc
      _ = ((j : ℝ) * T.card / m) * (exp s - 1) := by unfold y; ring
      _ ≤ ((j : ℝ) * T.card / m) * (s*(1+2*s)) :=
        mul_le_mul_of_nonneg_left he' (by positivity)
      _ ≤ (1-4*s)*r*(s*(1+2*s)) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ ≤ _ := by linarith [show 0 ≤ s^3*(r : ℝ) by positivity,show 0 ≤ s^2*(r : ℝ) by positivity]
  apply le_of_mul_le_mul_right _ (exp_pos ((r : ℝ)*s))
  rw [prob,div_mul_eq_mul_div,mul_assoc,← exp_add]
  calc
    _ ≤ symmetricOrdered f univ j / (m : ℝ)^j :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (by positivity)) (by positivity)
    _ ≤ (symmetricMass f univ/m)^j := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (symmetric_deficit_nonneg f hn _ _) (by positivity)
    _ ≤ (exp y)^j := pow_le_pow_left₀ (div_nonneg (sum_nonneg fun i _ => hn i) hm.le) hy _
    _ ≤ _ := by rw [← exp_nat_mul]; exact exp_le_exp.2 hsmall

def arc (R : Finset (Fin m)) (g : Fin m) : Finset (Fin m) :=
  R.image fun x => g-x

theorem arc_card (R : Finset (Fin m)) (g : Fin m) : (arc R g).card = R.card :=
  card_image_of_injective _ (fun _ _ h => sub_right_injective h)

theorem mem_arc (R : Finset (Fin m)) (g x : Fin m) :
    x ∈ arc R g ↔ g-x ∈ R := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨_,h,sub_sub_cancel g x⟩

def good (j r : ℕ) (R : Finset (Fin m)) :=
  layers m j \ univ.biUnion (fun g : Fin m => crowded j r (arc R g))

def chosen (j r : ℕ) (R : Finset (Fin m)) (a : Fin m) :=
  (good j r R).filter fun E => (∑ x ∈ E, x) - a ∈ R

theorem chosen_ok (j r : ℕ) (R : Finset (Fin m)) (a : Fin m) :
    IsSimplexAdmissible r j m (chosen j r R a) := by
  have hj (E) (h : E ∈ chosen j r R a) : E.card = j :=
    (mem_powersetCard.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2
  refine ⟨hj, ?_⟩
  intro T hT
  let g := (∑ x ∈ T, x) - a
  let U := T ∩ arc R g
  let F := (chosen j r R a).filter (· ⊆ T)
  have hs : F ⊆ U.image (fun x => T.erase x) := by
    intro E hE
    obtain ⟨h,hsub⟩ := mem_filter.mp hE
    obtain ⟨x,hx,rfl⟩ := exists_erase_eq hsub (by rw [hj _ h,hT])
    have hh := T.sum_erase_add (fun x => x) hx
    have hsum : g-x = (∑ y ∈ T.erase x, y)-a := by unfold g; rw [← hh]; abel
    exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,(mem_arc _ _ _).2
      (hsum.symm ▸ (mem_filter.mp h).2)⟩,rfl⟩
  by_cases hn : F.Nonempty
  · obtain ⟨E,hE⟩ := hn
    obtain ⟨h,hsub⟩ := mem_filter.mp hE
    obtain ⟨hL,hg⟩ := mem_sdiff.mp (mem_filter.mp h).1
    have hl : (E ∩ arc R g).card < r := by
      by_contra! hr'
      exact hg (mem_biUnion.mpr ⟨g,mem_univ _,mem_filter.mpr ⟨hL,hr'⟩⟩)
    obtain ⟨x,hx,he⟩ := exists_erase_eq hsub (by rw [hj _ h,hT])
    have hu : U ⊆ insert x (E ∩ arc R g) := by
      intro y hy
      obtain ⟨hy,ha⟩ := mem_inter.mp hy
      by_cases h : y = x
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert.mpr (Or.inr (mem_inter.mpr ⟨he ▸ mem_erase.mpr ⟨h,hy⟩,ha⟩))
    exact (card_le_card hs).trans (card_image_le.trans
      ((card_le_card hu).trans ((card_insert_le ..).trans hl)))
  · change F.card ≤ r
    simp [not_nonempty_iff_eq_empty.mp hn]

end
end Erdos538.Revision.Growing

namespace Erdos538.Revision.Growing
open Finset Filter Real Asymptotics Allowed
open scoped Classical Topology
noncomputable section
variable {m j r : ℕ} [NeZero m] {s : ℝ}

theorem average_chosen (hr : 2 ≤ r) (hj : 1 ≤ j) (R : Finset (Fin m)) :
    prob j (good j r R) * (R.card / (m : ℝ)) ≤ turanLim r j := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hb (a : Fin m) : prob j (chosen j r R a) ≤ turanLim r j := by
    obtain ⟨h,h'⟩ := chosen_ok j r R a
    have hh := weighted_simplex_sum_le_turanLim hr hj univ
      (fun _ : Fin m => (m : ℝ)⁻¹) (fun _ _ => by positivity)
      (by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_inv_cancel₀ hm.ne'])
      (chosen j r R a) (fun e he => ⟨subset_univ _, h e he⟩) (fun T _ => h' T)
    rw [uniform_weight_mass _ h] at hh
    exact hh
  have he : ∑ a : Fin m, ((chosen j r R a).card : ℝ) =
      (good j r R).card * (R.card : ℝ) := by
    simp only [chosen, ← sum_boole]
    rw [sum_comm]
    have hx (E : Finset (Fin m)) :
        ∑ a : Fin m, (if (∑ x ∈ E, x) - a ∈ R then (1 : ℝ) else 0) = R.card := by
      rw [sum_boole]
      congr 1
      rw [show univ.filter (fun a => (∑ x ∈ E, x)-a ∈ R) =
        arc R (∑ x ∈ E, x) by ext; simp [mem_arc], arc_card]
    simp only [hx,sum_const,nsmul_eq_mul]
  have hh := sum_le_sum (s := (univ : Finset (Fin m))) (fun a _ => hb a)
  unfold prob at hh ⊢
  rw [← sum_div,← mul_sum,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hm
  refine le_trans (le_of_eq ?_) hh
  field_simp

theorem good_mass (hj : j ≤ m) (hs : 0 < s) (hs' : s ≤ 1/8) (R : Finset (Fin m))
    (hR : (j : ℝ)*R.card/m ≤ (1-4*s)*r) :
    1 - (j.choose 2 : ℝ)/m - m * exp (-s^2*r) ≤ prob j (good j r R) := by
  let B := fun g : Fin m => crowded j r (arc R g)
  let A := univ.biUnion B
  have hh (g : Fin m) : prob j (B g) ≤ exp (-s^2*r) :=
    crowded_bound hs hs' _ (by rwa [arc_card])
  have hu : prob j A ≤ m * exp (-s^2*r) := by
    have h := sum_le_sum (s := univ) fun g _ => hh g
    unfold prob at h ⊢
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_div,← mul_sum] at h
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (by positivity)) (by positivity)) h
    exact_mod_cast (card_biUnion_le : A.card ≤ ∑ g, (B g).card)
  have hc : A ⊆ layers m j := by
    intro E h
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hg).1
  have he : prob j (good j r R) + prob j A = (m.descFactorial j : ℝ) / (m : ℝ)^j := by
    unfold prob
    rw [← add_div,← mul_add,← Nat.cast_add]
    change ↑j.factorial * (↑(((layers m j) \ A).card + A.card) : ℝ) / _ = _
    rw [card_sdiff_add_card_eq_card hc,layers,card_powersetCard,card_univ,Fintype.card_fin,
      ← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose]
  linarith only [hu,he,one_sub_choose_div_le (NeZero.pos m) hj]

end
end Erdos538.Revision.Growing

namespace Erdos538.Revision.Growing
open Finset Filter Real Asymptotics Allowed
open scoped Classical Topology
noncomputable section

/-- Finite, uniform density estimate. The cap may exceed the layer size. -/
theorem density_low {j r : ℕ} (hj : 2 ≤ j) (hr : 2 ≤ r) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/8)
    (ht : 4*log j ≤ s^2*r) :
    (1-4*s-3/(j : ℝ))*capScale r j ≤ turanLim r j := by
  let m := j^3
  have hm : 0 < m := by unfold m; positivity
  let : NeZero m := ⟨hm.ne'⟩
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0 : ℝ) < j := by linarith
  have hm' : (0 : ℝ) < m := by positivity
  let b := capScale r j
  have hb : 0 ≤ b := by unfold b capScale; positivity
  have hb1 : b ≤ 1 := min_le_left ..
  have hbj : 1/(j : ℝ) ≤ b := cap_min (by linarith) hr
  have hbr : (j : ℝ)*b ≤ r := (le_div_iff₀' hp).1 (min_le_right ..)
  let α := (1-4*s)*b
  have ha : 0 ≤ α := mul_nonneg (by linarith) hb
  have ha1 : α ≤ b := mul_le_of_le_one_left hb (by linarith)
  have hk : ⌊α*m⌋₊ ≤ (univ : Finset (Fin m)).card := by
    rw [card_univ,Fintype.card_fin]
    exact Nat.floor_le_of_le (mul_le_of_le_one_left hm'.le (ha1.trans hb1))
  obtain ⟨R,_,hR⟩ := exists_subset_card_eq hk
  let d := (R.card : ℝ) / m
  have hd : d ≤ α := (div_le_iff₀ hm').2 (by rw [hR]; exact Nat.floor_le (by positivity))
  have hd' : α ≤ d + (1/(j : ℝ))*b := by
    have hh : α ≤ d + 1/(m : ℝ) := by
      unfold d
      rw [← add_div, le_div_iff₀ hm',hR]
      exact (Nat.lt_floor_add_one _).le
    have hi : 1/(m : ℝ) ≤ 1/(j : ℝ)*(1/(j : ℝ)) := by
      unfold m
      rw [Nat.cast_pow,div_mul_div_comm,one_mul,← sq]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3))
    exact hh.trans (add_le_add_right
      (hi.trans (mul_le_mul_of_nonneg_left hbj (by positivity))) _)
  have hR' : (j : ℝ)*R.card/m ≤ (1-4*s)*r := by
    rw [mul_div_assoc]
    have hn := mul_le_mul_of_nonneg_left hd hp.le
    have hh := mul_le_mul_of_nonneg_left hbr (show 0 ≤ 1-4*s by linarith)
    unfold α d at hn
    linarith only [hn,hh]
  have hgm := good_mass (show j ≤ m from le_self_pow₀ (by omega) (by decide)) hs hs' R hR'
  have hex : (m : ℝ)*exp (-s^2*r) ≤ 1/(j : ℝ) := by
    have he : exp (-s^2*r) ≤ exp (-log ((j : ℝ)^4)) := by
      rw [exp_le_exp,log_pow]
      push_cast
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left he hm'.le) (le_of_eq ?_)
    rw [exp_neg,exp_log (by positivity)]
    unfold m
    rw [Nat.cast_pow]
    field_simp
  have hjc : (j.choose 2 : ℝ)/m ≤ 1/(j : ℝ) := by
    unfold m
    rw [Nat.cast_pow]
    field_simp
    exact_mod_cast Nat.choose_le_pow j 2
  have hg : 1-2/(j : ℝ) ≤ prob j (good j r R) := by
    rw [show 2/(j : ℝ) = 2*(1/(j : ℝ)) by ring]
    linarith
  have hnn : 0 ≤ d := by unfold d; positivity
  refine le_trans ?_ (average_chosen hr (show 1 ≤ j by omega) R)
  have h1 := mul_le_mul_of_nonneg_right hg hnn
  have h2 := mul_le_mul_of_nonneg_left (hd.trans ha1) (show 0 ≤ 2/(j : ℝ) by positivity)
  change (1-4*s-3/(j : ℝ))*b ≤ prob j (good j r R)*d
  unfold α at hd'
  rw [show 2/(j : ℝ) = 2*(1/(j : ℝ)) by ring] at h1 h2
  rw [show 3/(j : ℝ) = 3*(1/(j : ℝ)) by ring]
  linarith only [hd',h1,h2]

theorem density_high {j : ℕ} (hj : 1 ≤ j) (r : ℕ) : turanLim r j ≤ capScale r j :=
  le_min (turanLim_le_one ..) ((turanLim_le_div hj).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)))

end
end Erdos538.Revision.Growing

namespace Erdos538.Revision.Growing
open Finset Filter Real Asymptotics Allowed
open scoped Classical Topology
noncomputable section

theorem avg_cap_upper {t : ℝ} (ht : 0 < t) {r : ℕ} (hr : 2 ≤ r) :
    smoothedTuran r t ≤ capScale r t := by
  refine le_min (smoothedTuran_le_one r ht.le) ?_
  have hh := (hasSum_nat_add_iff' (f := poissonWeight t) 1).2 (prob_sum t)
  rw [sum_range_one] at hh
  rw [le_div_iff₀' ht]
  refine (hasSum_le ?_ ((avg_sum r t).mul_left t) (hh.mul_left (r : ℝ))).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (sub_le_self _ (prob_nonneg ht.le 0)))
  intro j
  have hj : turanLim r j * (↑(j+1 : ℕ) : ℝ) ≤ r := by
    by_cases h : j = 0
    · subst j
      simp only [Nat.zero_add,Nat.cast_one,mul_one]
      exact (turanLim_le_one ..).trans (by exact_mod_cast (show 1 ≤ r by omega))
    · rw [Nat.cast_add,Nat.cast_one]
      exact (le_div_iff₀ (by positivity)).mp (turanLim_le_div (by omega))
  rw [mul_left_comm,← prob_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hj (prob_nonneg ht.le _)

theorem layer_comparison {j r : ℕ} {t s : ℝ} (ht : 0 < t) (hj : t ≤ j)
    (hs : 0 < s) (hs' : s ≤ 1/8) (hh : (j : ℝ) ≤ (1+2*s)*t) :
    (1-2*s)*capScale r t ≤ capScale r j := by
  have hj0 := ht.trans_le hj
  have h2 : 0 ≤ 1-2*s := by linarith
  have hbi : capScale r t ≤ 1 := min_le_left ..
  refine le_min ((mul_le_mul_of_nonneg_left hbi h2).trans (by linarith)) ?_
  rw [le_div_iff₀ hj0,mul_right_comm]
  have hv : (1-2*s)*(j : ℝ) ≤ t := by
    nlinarith only [mul_le_mul_of_nonneg_left hh h2,mul_nonneg (sq_nonneg s) ht.le]
  have hq : t*capScale r t ≤ r := (le_div_iff₀' ht).mp (min_le_right ..)
  exact (mul_le_mul_of_nonneg_right hv (by unfold capScale; positivity)).trans hq

theorem avg_growing {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/8) :
    ∀ᶠ t : ℝ in atTop, ∀ r : ℕ, 2 ≤ r → (8/s^2) * log t ≤ r →
      (1-8*s)*capScale r t ≤ smoothedTuran r t := by
  have he : Tendsto (fun t : ℝ => t * exp (-(s^2/4)*t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (s^2/4) (by positivity)
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (3/s),
    he.eventually (gt_mem_nhds hs)] with t ht ht' htail
  intro r hr hr'
  have ht0 : 0 < t := by linarith
  have hst := (div_le_iff₀ hs).1 ht'
  let j := ⌈t+s*t⌉₊
  have hj : t+s*t ≤ j := Nat.le_ceil _
  have hj' : (j : ℝ) < t+s*t+1 := Nat.ceil_lt_add_one (by positivity)
  have htj : t ≤ (j : ℝ) := by linarith
  have hjt : (j : ℝ) ≤ (1+2*s)*t := by linarith
  have hj2 : 2 ≤ j := by exact_mod_cast (show (2 : ℝ) ≤ j by linarith)
  have hjp : (0 : ℝ) < j := by linarith
  have hlog : log j ≤ 2*log t := by
    have hh := log_le_log hjp (show (j : ℝ) ≤ t^2 by nlinarith)
    rw [log_pow] at hh
    push_cast at hh
    exact hh
  have hrj : 4*log j ≤ s^2*r := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hr'
    linarith
  have hd := density_low hj2 hr hs hs' hrj
  have hc := layer_comparison (r := r) ht0 htj hs hs' hjt
  have hcost : 3/(j : ℝ) ≤ s := (div_le_iff₀ hjp).2 (by nlinarith)
  have hbn : 0 ≤ capScale r t := by unfold capScale; positivity
  have hbn' : 0 ≤ capScale r j := by unfold capScale; positivity
  have hlo : (1-7*s)*capScale r t ≤ turanLim r j := by
    refine le_trans ?_ hd
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 1-5*s ≤ 1-4*s-3/(j : ℝ)
      by linarith) hbn')
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1-5*s))
    exact (by linarith only [mul_nonneg (sq_nonneg s) hbn])
  have ha := avg_lower (j := j) hr (show 0 < s*t by positivity) (by nlinarith) hj
  rw [show -(s*t)^2/(4*t) = -(s^2/4)*t by field_simp] at ha
  have hh : exp (-(s^2/4)*t) ≤ s*capScale r t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap_min (by linarith : 1 ≤ t) hr) hs.le)
    rw [← mul_div_assoc,le_div_iff₀ ht0]
    change t * exp (-(s^2/4)*t) < s at htail
    linarith
  linarith only [ha,hh,hlo]

/-- Equation (4) as a uniform two-parameter estimate. -/
theorem growing_caps (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℝ in atTop, ∀ (P : Set ℕ) (N r : ℕ), 3 ≤ N → 2 ≤ r →
      intensity P N = t → B * log t ≤ r →
      |mass P r N - harmonicReal N * capScale r t| ≤
        ε * (harmonicReal N * capScale r t) := by
  let s := min (1/8) (ε/16)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/8 := min_le_left ..
  obtain ⟨K,hK,h⟩ := central_bound
  have hh := eta_zero.const_mul K
  rw [mul_zero] at hh
  refine ⟨8/s^2,by positivity,?_⟩
  filter_upwards [h,avg_growing hs hs',eventually_gt_atTop (0 : ℝ),
    hh.eventually (gt_mem_nhds (half_pos hε))] with t ht hl hp hm
  intro P N r hN hr he hr'
  have hb : 0 ≤ capScale r t := by unfold capScale; positivity
  have h₁ := (ht P N r hN hr he).trans (mul_le_mul_of_nonneg_right (le_of_lt hm) hb)
  have h₂ : |smoothedTuran r t - capScale r t| ≤ (ε/2)*capScale r t := by
    rw [abs_of_nonpos (sub_nonpos.mpr (avg_cap_upper hp hr))]
    have hε' : 8*s ≤ ε/2 := by linarith [show s ≤ ε/16 from min_le_right ..]
    linarith only [hl r hr hr',mul_le_mul_of_nonneg_right hε' hb]
  have hH := harmonic_pos (show 1 ≤ N by omega)
  have hc := mul_le_mul_of_nonneg_left ((abs_sub_le _ (smoothedTuran r t) _).trans
    (add_le_add h₁ h₂)) hH.le
  rw [← abs_of_pos hH, ← abs_mul, abs_of_pos hH, mul_sub, mul_div_cancel₀ _ hH.ne'] at hc
  exact hc.trans_eq (by ring)

end
end Erdos538.Revision.Growing

/-! # Codegree bound for the upper endpoint -/
namespace Erdos538.Revision.Dense
open Finset Filter Real Growing
open scoped Classical Topology
noncomputable section

variable {m k r : ℕ} {H : Finset (Finset (Fin m))}

def adj (H : Finset (Finset (Fin m))) (e : Finset (Fin m)) (x : Fin m) :=
  if x ∈ e then ∅ else (H.filter (· ⊆ insert x e)).erase e

theorem adj_le (hh : IsSimplexAdmissible r (k+1) m H) {e} (he : e ∈ H) (x : Fin m) :
    (adj H e x).card ≤ r-1 := by
  by_cases hx : x ∈ e
  · simp [adj,hx]
  have h := hh.2 (insert x e) (by rw [card_insert_of_notMem hx,hh.1 e he])
  have hem : e ∈ H.filter (· ⊆ insert x e) := mem_filter.mpr ⟨he,subset_insert _ _⟩
  simp only [adj,ite_eq_right hx]
  have := card_erase_add_one hem
  omega

theorem overlaps (hh : IsSimplexAdmissible r (k+1) m H) {e} (he : e ∈ H) :
    ∑ f ∈ H, (e ∩ f).card.choose k ≤ k+1 + (m-(k+1))*(r-1) := by
  let B := eᶜ.biUnion (adj H e)
  have hc : B.card ≤ (m-(k+1))*(r-1) := by
    refine card_biUnion_le.trans ((sum_le_sum
      (fun x _ => adj_le hh he x)).trans_eq ?_)
    simp [card_compl,hh.1 e he]
  have hec := hh.1 e he
  have hsum : ∑ f ∈ H.erase e, (e ∩ f).card.choose k ≤ B.card := by
    have hu (f) (hf : f ∈ H.erase e) :
        (e ∩ f).card.choose k ≤ if f ∈ B then 1 else 0 := by
      obtain ⟨hne,hf⟩ := mem_erase.mp hf
      have hfc := hh.1 f hf
      have hut := card_union_add_card_inter e f
      have hlt : (e ∩ f).card < k+1 := by
        by_contra! h
        have h1 := eq_of_subset_of_card_le (show e ∩ f ⊆ f from inter_subset_right) (by omega)
        have h2 := eq_of_subset_of_card_le (show e ∩ f ⊆ e from inter_subset_left) (by omega)
        exact hne (h1.symm.trans h2)
      by_cases h : (e ∩ f).card = k
      · obtain ⟨x,hx,hxe⟩ := exists_erase_eq (show e ⊆ e ∪ f from subset_union_left) (by omega)
        have hx' : x ∉ e := hxe ▸ notMem_erase _ _
        have hf' : f ⊆ insert x e := by rw [← hxe,insert_erase hx]; exact subset_union_right
        have hb : f ∈ B := mem_biUnion.mpr ⟨x,mem_compl.mpr hx',by
          simp only [adj,ite_eq_right hx']
          exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hf,hf'⟩⟩⟩
        simp [h,hb]
      · simp [Nat.choose_eq_zero_of_lt (by omega : (e ∩ f).card < k)]
    refine (sum_le_sum hu).trans ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact card_le_card (fun f hf => (mem_filter.mp hf).2)
  rw [← add_sum_erase _ _ he,inter_self,hec,Nat.choose_succ_self_right]
  omega

def deg (H : Finset (Finset (Fin m))) (S : Finset (Fin m)) :=
  (H.filter (S ⊆ ·)).card

theorem transpose (H : Finset (Finset (Fin m))) (k : ℕ) (g : Finset (Fin m) → ℕ) :
    ∑ S ∈ layers m k, g S * deg H S =
      ∑ e ∈ H, ∑ S ∈ e.powersetCard k, g S := by
  have h (S : Finset (Fin m)) : g S * deg H S = ∑ e ∈ H, if S ⊆ e then g S else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,deg,mul_comm]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter]
  exact sum_congr (by ext; simp [layers,and_comm]) fun _ _ => rfl

theorem degree_sum (hh : IsSimplexAdmissible r (k+1) m H) :
    ∑ S ∈ layers m k, deg H S = H.card*(k+1) := by
  have he := transpose H k (fun _ => 1)
  simp only [one_mul,sum_const,smul_eq_mul,mul_one,card_powersetCard] at he
  rw [he]
  exact sum_const_nat fun e he => by rw [hh.1 e he,Nat.choose_succ_self_right]

theorem degree_sq (hh : IsSimplexAdmissible r (k+1) m H) :
    ∑ S ∈ layers m k, (deg H S)^2 ≤ H.card * (k+1+(m-(k+1))*(r-1)) := by
  simp only [sq,transpose]
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun e he => le_trans ?_ (overlaps hh he)
  have hd (S) : deg H S = ∑ f ∈ H, if S ⊆ f then 1 else 0 := by
    simp [deg]
  simp_rw [hd]
  rw [sum_comm]
  refine sum_le_sum fun f _ => le_of_eq ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← card_powersetCard]
  congr 1
  ext
  simp [subset_inter_iff,and_assoc,and_comm]

theorem sharp_bound (hh : IsSimplexAdmissible r (k+1) m H) :
    H.card * (k+1)^2 ≤ m.choose k * (k+1 + (m-(k+1))*(r-1)) := by
  by_cases hc : H.card = 0
  · simp [hc]
  have h := sum_mul_sq_le_sq_mul_sq (layers m k) (fun _ => 1) (deg H)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,degree_sum hh] at h
  have hm : (layers m k).card = m.choose k := by simp [layers]
  rw [hm] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hc)
  refine le_trans (le_of_eq ?_) (h.trans ((Nat.mul_le_mul_left _ (degree_sq hh)).trans_eq ?_))
    <;> ring

theorem codegree_bound (hh : IsSimplexAdmissible r (k+1) m H) :
    H.card * (k+1)^2 ≤ m.choose k * (k+1 + m*(r-1)) :=
  (sharp_bound hh).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _))

end
end Erdos538.Revision.Dense

namespace Erdos538.Revision.Codegree
open Finset Filter Real
open scoped Classical Topology
noncomputable section

theorem finite_endpoint {r k m : ℕ} (hr : 2 ≤ r) (hm : k+1 ≤ m) :
    normalizedDensity r (k+1) * (m-(k : ℝ)) ≤ k+1 + (m : ℝ)*(r-1) := by
  obtain ⟨H,hh,he⟩ := exists_simplexAdmissible_attainer r (k+1) m
  have hc : (H.card : ℝ) * ((k:ℝ)+1)^2 ≤ (m.choose k : ℝ) *
      (k+1 + (m : ℝ)*((r-1 : ℕ) : ℝ)) := by exact_mod_cast Dense.codegree_bound hh
  rw [Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,he] at hc
  have hmk : k ≤ m := by omega
  have hb : (m.choose (k+1) : ℝ) * ((k : ℝ)+1) =
      (m.choose k : ℝ) * ((m-k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq m k
  rw [Nat.cast_sub hmk] at hb
  have hp : (0 : ℝ) < m.choose k := by exact_mod_cast Nat.choose_pos hmk
  unfold normalizedDensity
  push_cast
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (turanLim_le_finite r (k+1) m hm) (by positivity : 0 ≤ (k:ℝ)+1))
      (sub_nonneg.mpr (by exact_mod_cast hmk : (k : ℝ) ≤ m))).trans ?_
  apply le_of_mul_le_mul_left _ hp
  refine le_trans (le_of_eq ?_) hc
  linear_combination - ((k:ℝ)+1)*(turanDensityFinite r (k+1) m : ℝ)*hb

theorem upper_density {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) :
    normalizedDensity r j ≤ r-1 := by
  obtain _ | k := j
  · omega
  by_contra! h
  let a := normalizedDensity r (k+1)
  have hp : 0 < a - (r-1) := sub_pos.mpr h
  obtain ⟨m,hm⟩ := exists_nat_gt (((k:ℝ)+1+a*k)/(a-(r-1)))
  let M := max m (k+1)
  have hm' := (div_lt_iff₀ hp).mp (lt_of_lt_of_le hm
    (by exact_mod_cast (le_max_left m (k+1)) : (m : ℝ) ≤ M))
  have hc := finite_endpoint hr (le_max_right m (k+1))
  change a * ((M:ℝ)-k) ≤ _ at hc
  unfold M at *
  linarith

theorem upper_mass {r : ℕ} (hr : 2 ≤ r) : limsup (normalizedMass r) atTop ≤ r-1 := by
  rw [(extreme_limits hr).1.2]
  apply limsup_le_of_le (density_bounded r).2.isCoboundedUnder_le
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj using upper_density hr hj

theorem lower_transfer {r : ℕ} (hr : 2 ≤ r) {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, a-ε ≤ (j:ℝ) * turanLim r j) :
    a ≤ liminf (normalizedMass r) atTop := by
  rw [(extreme_limits hr).1.1]
  refine le_of_forall_pos_le_add fun ε he => sub_le_iff_le_add.mp ?_
  exact le_liminf_of_le (density_bounded r).1.isCoboundedUnder_ge (h ε he)

theorem lower_mass {r : ℕ} (hr : 2 ≤ r) :
    (r:ℝ)/768 ≤ liminf (normalizedMass r) atTop := by
  apply lower_transfer hr
  intro ε he
  filter_upwards [eventually_ge_atTop r] with j hj
  have hp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have h := cap_density hr (show 1 ≤ j by omega)
  rw [capScale,min_eq_right ((div_le_one hp).mpr (by exact_mod_cast hj))] at h
  linarith [(div_le_iff₀ hp).mp h]

end
end Erdos538.Revision.Codegree

/-! # Transfer principle for families with density bounded away from zero -/
namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

def mainTerm (r N : ℕ) (β : ℝ) :=
  log (N:ℝ) ^ (1-β) * entireF r (β * scale N)

theorem density_transfer {d C : ℝ} (hd : 0 < d) (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (P : Set ℕ) (r : ℕ) (β : ℝ),
      2 ≤ r → d ≤ β → β ≤ 1 → |intensity P N - β * scale N| ≤ C * log (scale N) →
      |mass P r N - mainTerm r N β| ≤ B * (log (scale N)/√(scale N)) * mainTerm r N β := by
  obtain ⟨K,hK,hh⟩ := translate
  obtain ⟨F,_,hf⟩ := profile_control
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hh.and hf)
  refine ⟨K*(1+C)/√d,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ),scale_atTop.eventually_ge_atTop 1,
    scale_atTop.eventually_ge_atTop (a/d),scale_atTop.eventually_ge_atTop (2/d),
    scale_atTop.eventually (isLittleO_log_id_atTop.bound (show 0 < (d/2)/C by positivity))]
    with N hn hl hl' hl'' h
  intro P r β hr hb hb' hi
  let L := scale N
  let u := β*L
  have hp : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlp : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have hll : 0 ≤ log L := log_nonneg hl
  have hu : d*L ≤ u := mul_le_mul_of_nonneg_right hb hlp.le
  have hu' : u ≤ L := mul_le_of_le_one_left hlp.le hb'
  have hu2 : 2 ≤ u := le_trans (by linarith [(div_le_iff₀ hd).mp hl''] : 2 ≤ d*L) hu
  have hu0 : 0 < u := by linarith
  have hau : a ≤ u := le_trans (by linarith [(div_le_iff₀ hd).mp hl'] : a ≤ d*L) hu
  have hul : u ≤ log N := hu'.trans (by unfold L scale; linarith [log_le_sub_one_of_pos hp])
  have hz : 1+log (log u) ≤ (1+C)*log L := by
    have hu1 : 0 < log u := log_pos (by linarith)
    nlinarith [log_le_sub_one_of_pos hu1,log_le_log hu0 hu']
  have hz' : |intensity P N-u| ≤ (1+C)*log L := hi.trans (by change C*log L ≤ _; nlinarith)
  change |intensity P N-u| ≤ C*log L at hi
  change ‖log L‖ ≤ (d/2/C)*‖L‖ at h
  rw [Real.norm_of_nonneg hll,Real.norm_of_nonneg hlp.le,div_mul_eq_mul_div] at h
  have hc' : C*log L ≤ u/2 := by linarith [(le_div_iff₀ hc).mp h]
  obtain ⟨ht,ht'⟩ := ha u hau
  have hx := ht P N r _ hn hr hul (by linarith [(abs_le.mp hi).1])
    (by linarith [(abs_le.mp hi).2]) hz hz'
  have he : mainTerm r N β = log N * profile r u := by
    unfold mainTerm profile u L scale
    rw [rpow_def_of_pos hp,show log (log N) * (1-β) =
      log (log N) + -(β * log (log N)) by ring,exp_add,exp_log hp,mul_assoc]
  rw [he]
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hp.le (ht' r hr).1.le))
  calc
    _ ≤ K * ((1+C)*log L/(√d*√L)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by rw [← sqrt_mul hd.le]; exact sqrt_le_sqrt hu)
    _ = _ := by unfold L; ring

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

def theta (P : Set ℕ) (n : ℕ) := ∑ p ∈ primes P n, log (p:ℝ)
def wgt (n : ℕ) := ((n:ℝ)*log (n:ℝ))⁻¹

theorem wgt_step {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ wgt (n+1) ∧ wgt (n+1) ≤ wgt n ∧ wgt (n+1) ≤ scale (n+1) - scale n := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn1 : 0 < log (n:ℝ) := log_pos hn'
  have hn2 : 0 < log ((n:ℝ)+1) := log_pos (by linarith)
  have h (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (y-x)/y ≤ log y - log x := by
    have := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne'] at this
    rw [sub_div,div_self hy.ne']
    linarith
  unfold wgt scale
  push_cast
  refine ⟨by positivity,inv_anti₀ (by positivity)
    (mul_le_mul (by linarith) (log_le_log hn0 (by linarith)) hn1.le (by positivity)),?_⟩
  refine le_trans ?_ (h _ _ hn1 hn2)
  rw [mul_inv,← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ hn2.le
  simpa only [add_sub_cancel_left,one_div] using h _ _ hn0 (show 0 < (n:ℝ)+1 by positivity)

theorem weighted_step (P : Set ℕ) {n : ℕ} (hn : 3 ≤ n) :
    intensity P (n+1) - intensity P n = wgt (n+1) * (theta P (n+1) - theta P n) := by
  have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by ext; simp; omega
  have hx : n+1 ∉ primes P n := by simp [primes]
  have hp : 0 < log ((n:ℝ)+1) := log_pos (by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  by_cases hc : (n+1).Prime ∧ n+1 ∈ P
  · have hs : primes P (n+1) = insert (n+1) (primes P n) := by
      rw [primes,h,filter_insert,ite_eq_left hc]; rfl
    rw [intensity,intensity,theta,theta,hs,sum_insert hx,sum_insert hx,add_sub_cancel_right,
      add_sub_cancel_right,wgt]
    push_cast
    rw [mul_inv,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one,one_div]
  · have hs : primes P (n+1) = primes P n := by rw [primes,h,filter_insert,ite_eq_right hc]; rfl
    simp [intensity,theta,hs]

def discrepancy (P : Set ℕ) (β : ℝ) (n : ℕ) := theta P n - β * theta Set.univ n
def residual (P : Set ℕ) (β : ℝ) (n : ℕ) := intensity P n - β * intensity Set.univ n

theorem abel_bound {y N : ℕ} (hy : 3 ≤ y) (hN : y ≤ N) (P : Set ℕ) (β : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ n : ℕ, y ≤ n → n ≤ N → |discrepancy P β n| ≤ c*n) :
    |residual P β N - residual P β y| ≤ c * (2*wgt y*y + scale N - scale y) := by
  let A := discrepancy P β
  let R := residual P β
  have hw (n : ℕ) (hn : y ≤ n) : 0 ≤ wgt n := by
    have : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    unfold wgt
    positivity
  have hi (n : ℕ) (hn : y ≤ n) (hn' : n ≤ N) :
      |R n - R y - wgt n * A n| ≤ c * (2*wgt y*y + scale n - scale y - wgt n*n) := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg (hw y le_rfl)]
      exact (mul_le_mul_of_nonneg_left (h y le_rfl hn') (hw y le_rfl)).trans_eq (by ring)
    | succ n hn ih =>
      have hn3 : 3 ≤ n := by omega
      obtain ⟨_,hw',hs⟩ := wgt_step hn3
      have hh := ih (by omega)
      have hd : R (n+1) - R n = wgt (n+1)*(A (n+1)-A n) := by
        unfold R A residual discrepancy
        linear_combination weighted_step P hn3 - β * weighted_step Set.univ hn3
      rw [show R (n+1) - R y - wgt (n+1)*A (n+1) =
        R n - R y - wgt n*A n + (wgt n - wgt (n+1))*A n by linear_combination hd]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hw')]
      refine (add_le_add hh (mul_le_mul_of_nonneg_left (h n hn (by omega))
        (sub_nonneg.mpr hw'))).trans ?_
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [mul_le_mul_of_nonneg_left hs hc]
  have hx := hi N hN le_rfl
  have hz : |wgt N*A N| ≤ wgt N*(c*N) := by
    rw [abs_mul,abs_of_nonneg (hw N hN)]
    exact mul_le_mul_of_nonneg_left (h N hN le_rfl) (hw N hN)
  change |R N - R y| ≤ _
  refine (abs_sub_le (R N) (R y + wgt N*A N) (R y)).trans ?_
  rw [← sub_sub,add_sub_cancel_left]
  exact (add_le_add hx hz).trans_eq (by ring)

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

def ChebyshevBound (P : Set ℕ) (β Q C : ℝ) (N : ℕ) :=
  ∀ n : ℕ, 3 ≤ n → n ≤ N →
    |discrepancy P β n| ≤ C * √(n:ℝ) * (Q + log (n:ℝ))^2

theorem large_range : ∀ᶠ L : ℝ in atTop, ∀ (Q x : ℝ), 0 ≤ Q → Q ≤ exp (L^2) →
    0 < x → 3 * log L ≤ log (log x) → 1 < x →
    √x * (Q + log x)^2 ≤ x/L := by
  obtain ⟨a,ha⟩ := eventually_atTop.1
    (isLittleO_log_id_atTop.bound (show 0 < (1:ℝ)/16 by norm_num))
  filter_upwards [eventually_ge_atTop (16:ℝ),eventually_ge_atTop a] with L hl ha'
  intro Q x hq hq' hx h hx1
  have hp : 0 < L := by linarith
  have hx' := log_pos hx1
  have hm : L^3 ≤ log x := by
    rw [← log_le_log_iff (by positivity) hx',log_pow]
    norm_num
    exact h
  have hl' : 16*L^2 ≤ log x := le_trans (by nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg L)] : 16*L^2 ≤ L^3) hm
  have hy : L ≤ log x := by nlinarith
  have hh := ha (log x) (by linarith)
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg (log_nonneg (show 1 ≤ log x by linarith)),
    abs_of_nonneg hx'.le] at hh
  have hs : Q + log x ≤ 2 * exp (log x / 16) := by
    have hu := hq'.trans (exp_le_exp.mpr (by linarith : L^2 ≤ log x/16))
    have hv := (log_le_iff_le_exp hx').mp (show log (log x) ≤ log x/16 by linarith)
    linarith
  have ht := log_le_log (show 0 < Q + log x by positivity) hs
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at ht
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_sqrt hx.le,log_pow,log_div hx.ne' hp.ne']
  norm_num
  linarith [log_le_sub_one_of_pos hp,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    show L ≤ L^2 by nlinarith]

theorem class_intensity {C : ℝ} (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (P : Set ℕ) (β Q : ℝ), 0 ≤ β → β ≤ 1 →
      0 ≤ Q → Q ≤ exp (scale N ^2) → ChebyshevBound P β Q C N →
      |intensity P N - β * scale N| ≤ B * log (scale N) := by
  obtain ⟨D,hd,hd'⟩ := mertens_second_bounded
  refine ⟨8+3*D+2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ),scale_atTop.eventually_ge_atTop 8,
    scale_atTop.eventually large_range,(tendsto_log_atTop.comp scale_atTop).eventually_ge_atTop 1,
    scale_atTop.eventually (isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/8 by norm_num))]
    with N hn hl hh hl' h
  intro P β Q hb hb' hq hq' ht
  let L := scale N
  change 1 ≤ log L at hl'
  change 8 ≤ L at hl
  have hp : 0 < L := by linarith
  change ‖log L‖ ≤ 1/8 * ‖L‖ at h
  rw [norm_of_nonneg (by linarith : 0 ≤ log L),norm_of_nonneg hp.le] at h
  obtain ⟨y,hy,hsy,hsy'⟩ := exists_scale 3 (show ((3:ℕ):ℝ) ≤ 3*log L by push_cast; linarith)
  have hy1 : (1:ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hyl : 1 ≤ log y := by
    have : 0 ≤ log (log (y:ℝ)) := show 0 ≤ scale y by linarith
    exact (one_le_exp_iff.mpr this).trans_eq (exp_log (log_pos hy1))
  have hyN : y ≤ N := by
    by_contra! hny
    have hi : L ≤ scale y := log_le_log
      (log_pos (by exact_mod_cast (show 1 < N by omega)))
      (log_le_log (by positivity) (by exact_mod_cast hny.le))
    linarith
  have he (n : ℕ) (hn' : y ≤ n) (hn'' : n ≤ N) : |discrepancy P β n| ≤ C/L*n := by
    have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hs : scale y ≤ scale n := log_le_log (log_pos hy1)
      (log_le_log (by positivity) (by exact_mod_cast hn'))
    refine (ht n (by omega) hn'').trans ?_
    rw [mul_assoc,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hh Q n hq hq' (by positivity) (hsy.trans hs) hn1) hc.le
  have hyw : wgt y * y ≤ 1 := by
    unfold wgt
    rw [inv_mul_eq_div,div_le_one (by
      have : 0 < log y := by linarith
      positivity)]
    exact le_mul_of_one_le_right (by positivity) hyl
  have hx : |residual P β N - residual P β y| ≤ 2*C := by
    refine (abel_bound hy hyN P β (by positivity : 0 ≤ C/L) he).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left (show 2*wgt y*y + scale N - scale y ≤
      2*L by change 2*wgt y*y + L - scale y ≤ _; linarith) (by positivity : 0 ≤ C/L)) ?_
    exact le_of_eq (by field_simp)
  have hi (S : Set ℕ) : 0 ≤ intensity S y := sum_nonneg fun _ _ => by positivity
  have hu (S : Set ℕ) : intensity S y ≤ 3*log L+1+D := by
    linarith [total_le hd' hy S]
  have hw : |residual P β y| ≤ 3*log L+1+D := by
    have hm := mul_le_of_le_one_left (hi Set.univ) hb'
    unfold residual
    rw [abs_le]
    constructor <;> linarith [hi P,hu P,hu Set.univ,mul_nonneg hb (hi Set.univ)]
  have hv : |intensity Set.univ N-L| ≤ D := by rw [intensity_all]; exact hd' N hn
  have hx' := (abs_sub_le (residual P β N) (residual P β y) 0)
  rw [sub_zero,sub_zero] at hx'
  refine (abs_sub_le _ (β*intensity Set.univ N) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg hb]
  change |residual P β N| + β*|intensity Set.univ N-L| ≤ (8+3*D+2*C)*log L
  have hbD := mul_le_of_le_one_left (abs_nonneg (intensity Set.univ N-L)) hb'
  nlinarith

end
end Erdos538.Revision.Allowed

/-! # Character orthogonality and the prime-class corollary -/
namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

def select (f : ℕ → Option G) (S : Finset G) : Set ℕ := {p | ∃ g ∈ S, f p = some g}
def liftChar (ψ : AddChar G ℂ) : Option G → ℂ
  | none => 0
  | some g => ψ g
def charSum (f : ℕ → Option G) (n : ℕ) (ψ : AddChar G ℂ) :=
  ∑ p ∈ primes Set.univ n, liftChar ψ (f p) * (log (p:ℝ) : ℂ)
def charError (f : ℕ → Option G) (n : ℕ) (ψ : AddChar G ℂ) :=
  charSum f n ψ - if ψ = 0 then (theta Set.univ n : ℂ) else 0

theorem character_identity (f : ℕ → Option G) (S : Finset G) (p : ℕ) :
    ∑ g ∈ S, ∑ ψ : AddChar G ℂ, ψ (-g) * liftChar ψ (f p) =
      if p ∈ select f S then (Fintype.card G:ℂ) else 0 := by
  cases h : f p with
  | none => simp [liftChar,select,h]
  | some a =>
    have he : p ∈ select f S ↔ a ∈ S := by simp [select,h]
    simp only [liftChar,← AddChar.map_add_eq_mul,AddChar.sum_apply_eq_ite,neg_add_eq_zero,he]
    simp [sum_ite_eq']

theorem fourier_identity (f : ℕ → Option G) (S : Finset G) (n : ℕ) :
    ∑ g ∈ S, ∑ ψ : AddChar G ℂ, ψ (-g) * charError f n ψ =
      (Fintype.card G : ℂ) * (discrepancy (select f S) (S.card / (Fintype.card G:ℝ)) n : ℂ) := by
  have he : ∑ g ∈ S, ∑ ψ : AddChar G ℂ, ψ (-g) * charSum f n ψ =
      (Fintype.card G : ℂ) * (theta (select f S) n : ℂ) := by
    have hu : primes (select f S) n = (primes Set.univ n).filter (· ∈ select f S) := by
      ext; simp [primes,and_assoc]
    simp only [charSum,mul_sum,← mul_assoc]
    simp_rw [sum_comm (s := (univ : Finset (AddChar G ℂ))) (t := primes Set.univ n)]
    rw [sum_comm,theta,hu,sum_filter,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [← sum_mul,character_identity]
    split <;> simp
  have h₀ (g : G) : (∑ ψ : AddChar G ℂ, ψ (-g) *
      (if ψ = 0 then (theta Set.univ n : ℂ) else 0)) = (theta Set.univ n : ℂ) := by
    simp [mul_ite]
  simp only [charError,mul_sub,sum_sub_distrib,h₀,he,sum_const,nsmul_eq_mul,discrepancy,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast]
  have hp : (Fintype.card G:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  field_simp

theorem character_estimate (f : ℕ → Option G) (S : Finset G) (n : ℕ) {E : ℝ} (he : 0 ≤ E)
    (h : ∀ ψ, ‖charError f n ψ‖ ≤ E) :
    |discrepancy (select f S) (S.card / (Fintype.card G:ℝ)) n| ≤ (Fintype.card G:ℝ)*E := by
  have hp : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  nth_rw 1 [← Complex.norm_natCast (Fintype.card G)]
  rw [← norm_mul,← fourier_identity]
  refine (norm_sum_le ..).trans ?_
  have hi (g : G) : ‖∑ ψ : AddChar G ℂ, ψ (-g) * charError f n ψ‖ ≤
      (Fintype.card G:ℝ)*E := by
    refine (norm_sum_le ..).trans ((sum_le_sum (g := fun _ => E) (fun ψ _ => ?_)).trans_eq ?_)
    · rw [norm_mul,AddChar.norm_apply,one_mul]; exact h ψ
    · simp [AddChar.card_eq]
  refine (sum_le_sum (fun g _ => hi g)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) (by positivity)

end
end Erdos538.Revision.Allowed

namespace Erdos538.Revision.Allowed
open Finset Filter Real Asymptotics
open scoped Classical Topology
noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

def residue {q : ℕ} (χ : (ZMod q)ˣ →* Multiplicative G) (p : ℕ) : Option G :=
  if h : IsUnit (p : ZMod q) then some (χ h.unit).toAdd else none

/-- External analytic input, in prime-only form. The principal character is
compared with the unrestricted prime sum. -/
def CharacterEstimate (G : Type*) [AddCommGroup G] [Fintype G] (C : ℝ) :=
  ∀ (q : ℕ), 1 ≤ q → ∀ χ : (ZMod q)ˣ →* Multiplicative G, Function.Surjective χ →
    ∀ n : ℕ, 3 ≤ n → ∀ ψ : AddChar G ℂ, ‖charError (residue χ) n ψ‖ ≤
      C * √(n:ℝ) * (log (2*(q:ℝ)) + log (n:ℝ))^2

/-- The conditional application. No assertion about zeros of L-functions
is made here. Only the displayed estimate is used. -/
theorem prime_classes {C : ℝ} (hc : 0 < C) (hex : CharacterEstimate G C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ), 1 ≤ q →
      log (2*(q:ℝ)) ≤ exp (scale N ^2) →
      ∀ χ : (ZMod q)ˣ →* Multiplicative G, Function.Surjective χ →
      ∀ (S : Finset G), S.Nonempty → ∀ r : ℕ, 2 ≤ r →
        let β := (S.card:ℝ)/Fintype.card G
        |mass (select (residue χ) S) r N - mainTerm r N β| ≤
          B * (log (scale N)/√(scale N)) * mainTerm r N β := by
  have hp : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  obtain ⟨D,hd,hi⟩ := class_intensity (mul_pos hp hc)
  obtain ⟨B,hb,ht⟩ := density_transfer (by positivity : 0 < 1/(Fintype.card G:ℝ)) hd
  refine ⟨B,hb,?_⟩
  filter_upwards [hi,ht] with N h h'
  intro q hq hq' χ hx S hs r hr
  let β := (S.card:ℝ)/Fintype.card G
  have he : 1/(Fintype.card G:ℝ) ≤ β :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_pos.mpr hs) hp.le
  have he' : β ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast card_le_univ S)
  have hl : 0 ≤ log (2*(q:ℝ)) := log_nonneg (by
    have : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  apply h' _ _ _ hr he he'
  apply h _ _ _ (by unfold β; positivity) he' hl hq'
  intro n hn _
  exact (character_estimate (residue χ) S n (by positivity) (hex q hq χ hx n hn)).trans_eq
    (by ring)

end
end Erdos538.Revision.Allowed
