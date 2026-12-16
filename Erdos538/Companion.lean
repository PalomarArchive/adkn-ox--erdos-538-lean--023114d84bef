module

public import Erdos538.Revision

@[expose] public section


/-! # Companion results for Erdős problem 538

See README.md for sources and attribution.
-/

/-! # The entire extension of the real answer and the original target -/
namespace Erdos538.Revision
open Filter Real Asymptotics FormalMultilinearSeries
open scoped Classical Topology ENNReal
noncomputable section

def complexF (r : ℕ) (z : ℂ) :=
  ∑' n : ℕ, (cCoeff r n : ℂ) * z^n / (n.factorial : ℂ)

theorem complexF_real (r : ℕ) (x : ℝ) : complexF r x = (entireF r x : ℂ) := by
  rw [entireF,Complex.ofReal_tsum]
  exact tsum_congr fun n => by push_cast; rfl

theorem entire_complexF (r : ℕ) : AnalyticOnNhd ℂ (complexF r) Set.univ := by
  let a (j : ℕ) := (((cCoeff r j:ℝ)/(j.factorial:ℝ) : ℝ) : ℂ)
  let p := ofScalars ℂ a
  have hp : p.radius = ∞ := by
    apply radius_eq_top_of_summable_norm
    intro x
    apply (summable_pow_div_factorial (x:ℝ)).of_nonneg_of_le
    · intro n; positivity
    intro n
    unfold p a
    rw [ofScalars_norm,Complex.norm_real,Real.norm_of_nonneg
      (div_nonneg (cCoeff_nonneg r n) (Nat.cast_nonneg _)),div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_of_le_one_left (by positivity) (cCoeff_le_one r n)
  have he : complexF r = p.sum := by
    funext z
    change _ = ofScalarsSum a z
    rw [ofScalars_sum_eq]
    apply tsum_congr
    intro n
    rw [smul_eq_mul]
    unfold a
    push_cast
    ring
  rw [he]
  have ha := p.analyticOnNhd
  simpa only [hp,Metric.eball_top] using ha

/-- Direct deduction of the Formal Conjectures target from the sharper uniform bound. -/
theorem erdos_538_v12 : ∀ r : ℕ, 2 ≤ r → maxMass r ~[atTop] erdos_538.answer r := by
  intro r hr
  obtain ⟨K,_,h⟩ := Allowed.sharp_all_primes
  apply IsLittleO.of_bound
  intro ε he
  have hz := (Allowed.eta_zero.comp scale_atTop).const_mul K
  rw [mul_zero] at hz
  filter_upwards [h,hz.eventually (gt_mem_nhds he),scale_atTop.eventually_ge_atTop 0]
    with N hn hε ht
  have ha : 0 < erdos_538.answer r N := entireF_pos r ht
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_pos ha]
  exact (hn r hr).trans (mul_le_mul_of_nonneg_right (le_of_lt hε) ha.le)

end
end Erdos538.Revision

namespace Erdos538.Revision
open Finset Filter Real Allowed Growing
open scoped Classical Topology
noncomputable section

/-- The quantitative comparison in Section 7, uniform in the cap. -/
theorem profile_comparison : ∃ K : ℝ, 0 < K ∧ ∀ᶠ u : ℝ in atTop, ∀ r : ℕ, 2 ≤ r →
    |finiteProfile r ⌊u⌋₊ - profile r u| ≤ K * (1/√u) * profile r u := by
  obtain ⟨F,hF,h⟩ := profile_control
  obtain ⟨a,ha⟩ := eventually_atTop.1 switch_parameters
  refine ⟨42*6144+2*F,by positivity,?_⟩
  filter_upwards [h,switch_parameters,eventually_ge_atTop (10:ℝ),eventually_ge_atTop (2*a)]
    with u hu ⟨_,_,_,he,_⟩ hu10 hua
  intro r hr
  let k := ⌊u⌋₊
  have hp : 0 < u := by linarith
  have hk : (k:ℝ) ≤ u := Nat.floor_le hp.le
  have hk' : u < (k:ℝ)+1 := Nat.lt_floor_add_one u
  have hk8 : (8:ℝ) ≤ k := by linarith
  have hkp : 0 < (k:ℝ) := by linarith
  have hku : u/2 ≤ (k:ℝ) := by linarith
  have hs : √u ≤ u := (sqrt_le_left hp.le).2 (by nlinarith)
  have hn : 0 ≤ capScale r u := by unfold capScale; positivity
  have hq := budget_nn r hp
  have he' := inv_sq_budget (by linarith : 1 ≤ u) hr
  have he₁ : exp (-(k:ℝ)/16) ≤ 4 * budget r u := by
    refine (ha k (by linarith)).2.2.2.1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left he'
      (by norm_num : (0:ℝ) ≤ 4)))
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨h₁,h₂⟩ := finite_bounds hr (by exact_mod_cast hk8 : 8 ≤ k)
  have hm : 0 ≤ finiteProfile r k := sum_nonneg fun j _ =>
    mul_nonneg (turanDensityFinite_nonneg ..) (prob_nonneg hkp.le j)
  have hm' : finiteProfile r k ≤ 4 * capScale r u := by
    have hx : 4/(k:ℝ) ≤ 1/2 := (div_le_iff₀ hkp).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left hx hm,(avg_cap_upper hkp hr).trans (cap_transfer hp hku r)]
  have h₃ : |finiteProfile r k - smoothedTuran r k| ≤ 32*budget r u := by
    have hx : 4/(k:ℝ) ≤ 8/√u := by
      rw [div_le_div_iff₀ hkp (by positivity)]
      linarith
    have hu' : finiteProfile r k * (4/(k:ℝ)) ≤ 32 * budget r u :=
      (mul_le_mul hm' hx (by positivity) (by positivity)).trans_eq (by unfold budget; ring)
    rw [abs_le]
    constructor <;> linarith
  have h₄ : |smoothedTuran r k - smoothedTuran r u| ≤ 10 * budget r u := by
    refine (poisson_stability hp hku r 0).trans ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hk),Nat.cast_zero,add_zero]
    have hj := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (show -((k:ℝ)-u) ≤ 1 by linarith) (sqrt_nonneg u))
      (show 0 ≤ 8*capScale r u by positivity)
    refine (add_le_add hj (mul_le_mul_of_nonneg_left (he.trans he') (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
    unfold budget
    ring
  obtain ⟨hpos,hcap,havg⟩ := hu r hr
  have hc : budget r u ≤ 6144 * (1/√u)*profile r u := by
    refine (div_le_div_of_nonneg_right hcap (sqrt_nonneg u)).trans_eq (by ring)
  have h₅ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (sqrt_pos.2 hp) hs)
      (by positivity : (0:ℝ) ≤ 2*F)) hpos.le
  refine (abs_sub_le _ (smoothedTuran r k) _).trans ?_
  have h₆ := abs_sub_le (smoothedTuran r k) (smoothedTuran r u) (profile r u)
  change |finiteProfile r k - _| + _ ≤ _
  linarith only [h₃,h₄,h₅,h₆,havg,hc]

end
end Erdos538.Revision

namespace Erdos538.Revision.Dense
open Finset Filter Real
open scoped Classical Topology
noncomputable section

theorem bipartite {m : ℕ} (A : Finset (Fin m)) :
    ∃ H, IsSimplexAdmissible 2 2 m H ∧ H.card = A.card*(m-A.card) := by
  let f (z : Fin m × Fin m) : Finset (Fin m) := {z.1,z.2}
  let H := (A ×ˢ Aᶜ).image f
  have hx {a b : Fin m} (ha : a ∈ A) (hb : b ∈ Aᶜ) : a ≠ b :=
    fun h => mem_compl.mp hb (h ▸ ha)
  have hc : H.card = A.card * (m-A.card) := by
    unfold H
    rw [card_image_of_injOn,card_product,card_compl,Fintype.card_fin]
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    change ({a,b} : Finset (Fin m)) = {c,d} at he
    have ha' : a ∈ ({c,d} : Finset (Fin m)) := he ▸ mem_insert_self _ _
    have hb' : b ∈ ({c,d} : Finset (Fin m)) := by rw [← he]; simp
    simp only [mem_insert,mem_singleton] at ha' hb'
    exact Prod.ext (ha'.resolve_right (hx ha hd)) (hb'.resolve_left (hx hc hb).symm)
  refine ⟨H,⟨?_,?_⟩,hc⟩
  · intro e he
    obtain ⟨⟨a,b⟩,hz,rfl⟩ := mem_image.mp he
    exact card_pair (hx (mem_product.mp hz).1 (mem_product.mp hz).2)
  intro T ht
  have hs : H.filter (· ⊆ T) ⊆ ((T ∩ A) ×ˢ (T \ A)).image f := by
    intro e he
    obtain ⟨he,hsub⟩ := mem_filter.mp he
    obtain ⟨⟨a,b⟩,hz,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_inter.mpr ⟨hsub ?_,ha⟩,
      mem_sdiff.mpr ⟨hsub ?_,mem_compl.mp hb⟩⟩,rfl⟩ <;> simp [f]
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_product]
  have := card_inter_add_card_sdiff T A
  have hh : (T ∩ A).card ≤ 3 := by omega
  interval_cases h : (T ∩ A).card <;> omega

private theorem convert_bounds (q : ℚ) (low high : ℕ) (hl : (low:ℝ) ≤ (q:ℝ) * (Nat.choose 8 2:ℝ))
    (hu : (high:ℝ) = (q:ℝ) * (Nat.choose 8 2:ℝ)) (he : low = 4*(8-4))
    (hb : high * (1+1)^2 ≤ (8:ℕ).choose 1 * (1+1+(8-(1+1))*(2-1))) : q = 4/7 := by
  have hn : Nat.choose 8 2 = 28 := by decide
  rw [hn] at hl hu
  norm_num [Nat.choose] at he hb
  have hm : high ≤ 16 := by omega
  have hx : (high:ℝ) ≤ 16 := by exact_mod_cast hm
  rw [he] at hl
  norm_num at hl hu
  have hq : (q:ℝ) = 4/7 := by linarith
  have hq' : (q:ℝ) = ((4/7:ℚ):ℝ) := by push_cast; exact hq
  exact Rat.cast_injective hq'

theorem coeff_two : cCoeff 2 2 = 4/7 := by
  let A : Finset (Fin 8) := {0,1,2,3}
  obtain ⟨H,hh,hc⟩ := bipartite A
  have hA : A.card = 4 := by decide
  have hl := card_le_turanDensityFinite_mul hh (by decide)
  obtain ⟨F,hf,he⟩ := exists_simplexAdmissible_attainer 2 2 8
  have hu := sharp_bound (k := 1) hf
  rw [hA] at hc
  rw [cCoeff,ite_eq_right (by decide : ¬ (2:ℕ) ≤ 1),show (2:ℕ)^3 = 8 by decide]
  exact convert_bounds (turanDensityFinite 2 2 8) H.card F.card hl he hc hu

end
end Erdos538.Revision.Dense

namespace Erdos538.Revision.Codegree
open Finset Filter Real
open scoped Classical Topology
noncomputable section

def poissonLower (r : ℕ) (u : ℝ) :=
  u * exp (-u) * ∑ a ∈ range (r/2), u^a / (a.factorial : ℝ)

def densityInput (r : ℕ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, a-ε ≤ (j:ℝ) * turanLim r j

/-- Equation (12) with the two results from Pikhurko, Yang and Zhu as explicit hypotheses. -/
theorem endpoints_of_density_inputs {r : ℕ} (hr : 2 ≤ r)
    (h₁ : densityInput r ((r-1:ℝ)/(2*exp 1)))
    (h₂ : ∀ u : ℝ, 0 < u → densityInput r (poissonLower r u)) :
    max ((r-1:ℝ)/(2*exp 1)) (sSup (poissonLower r '' Set.Ioi 0)) ≤
      liminf (normalizedMass r) atTop ∧
    liminf (normalizedMass r) atTop ≤ limsup (normalizedMass r) atTop ∧
    limsup (normalizedMass r) atTop ≤ r-1 := by
  have hb := (mass_density_comparison hr).1.bounded (density_bounded r)
  refine ⟨max_le (lower_transfer hr h₁) ?_,liminf_le_limsup hb.1 hb.2,upper_mass hr⟩
  apply csSup_le ((Set.nonempty_Ioi : (Set.Ioi (0 : ℝ)).Nonempty).image _)
  rintro _ ⟨u,hu,rfl⟩
  exact lower_transfer hr (h₂ u hu)

end
end Erdos538.Revision.Codegree
