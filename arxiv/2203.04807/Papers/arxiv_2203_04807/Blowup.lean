module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2203_04807.Basic
public import Papers.arxiv_2203_04807.LpEstimate
public import Papers.arxiv_2203_04807.Bootstrap

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Riccati ODE Blow-Up and Main Finite-Time Singularity Theorem (Section 3.2 & Theorem 1.1)

This module formalizes Section 3.2 and Theorem 1.1 of Yuusuke Sugiyama,
*"Formation of singularities for a family of 1D quasilinear wave equations"* (`arXiv:2203.04807`):

* `riccatiBlowupTime`, `riccatiComparisonSol`: explicit blow-up time $T^*_{b,\varepsilon}$ and
  comparison solution $\bar{S}(t)$ for the Riccati ODE
  $\frac{d}{dt}\bar{S} = a^2 \bar{S}^2 - b^2 T_b^{2(1-\lambda)} \varepsilon^{2\lambda}$
  (eq. (3.19), ).
* `riccatiBlowupTime_le_three_fourths`, `riccati_super_sol_blowup_contradiction`: sharp small-$\eta$
  bound $T^*_{b,\varepsilon} \le \frac{3}{4} T_b < T_b$ and ODE comparison blow-up contradiction.
* `weighted_riemannS_riccati_ineq`, `lifespan_le_blowupTimeBound`: differential inequality for
  $s(t) = c(u(t, x_+(t)))^{(\lambda-1)/2} S(t, x_+(t))$ along the forward $+$-characteristic
  through $(0, 0)$ and uniform lifespan bound $T^* \le T_b < \infty$.
* `gradient_blowup_limsup_of_unbounded`: equivalence between gradient blow-up on $[0, T^*)$ and
  $\limsup_{t \to T^{*-}} (\|u_t(t)\|_{L^\infty} + \|u_x(t)\|_{L^\infty}) = \infty$.
* `main_blowup_theorem`: formalization of **Theorem 1.1**, establishing
  $T^* \le T_b < \infty$, the uniform estimates (1.5)–(1.7), and non-extendability past $T^*$
  despite uniform hyperbolicity $c(u) \ge c_0/2$.
* `nonvacuity_model_waveSpeed_and_profile`: joint non-vacuity check on $c(u) = 1 + u$ and
  $\varphi(y) = -y e^{-y^2}$ ($\varphi'(0) = -1 < 0$).

## Formalization Notes

- In Section 3.2 (line 650 of `main.tex`), the formula for $T^*_{b,\varepsilon}$ has a typographical
  extra factor of $\sigma$ in the denominator ($2ab T_b^{1-\lambda} \sigma \varepsilon^\lambda$
  instead of $2ab T_b^{1-\lambda} \varepsilon^\lambda$), inconsistent with the asymptotic
  $T^*_{b,\varepsilon} \to 1/(a^2 \sigma^2)$ stated on line 652; `riccatiBlowupTime` uses the
  exact denominator $2 a \eta = 2 a b T_b^{1-\lambda} \varepsilon^\lambda$.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Interval

namespace Papers.arxiv_2203_04807

/-! ### 1. Explicit Riccati ODE blow-up comparison (Section 3.2, eq. (3.19)) -/

section RiccatiComparison

/-- Blow-up time `T^*_{b,ε} = (1 / (2 a η)) log ((a σ^2 + η) / (a σ^2 - η))` of the comparison
Riccati ODE `S̄' = a^2 S̄^2 - η^2`, `S̄(0) = σ^2` (Section 3.2, line 650). -/
def riccatiBlowupTime (a η σSq : ℝ) : ℝ :=
  (1 / (2 * a * η)) * Real.log ((a * σSq + η) / (a * σSq - η))

/-- Explicit Riccati comparison solution
`S̄(t) = (η / a) (1 + k(t)) / (1 - k(t))` with
`k(t) = exp(2 a η t) (a σ^2 - η) / (a σ^2 + η)` (Section 3.2, line 642). -/
def riccatiComparisonSol (a η σSq t : ℝ) : ℝ :=
  let k := Real.exp (2 * a * η * t) * ((a * σSq - η) / (a * σSq + η))
  (η / a) * ((1 + k) / (1 - k))

lemma riccatiBlowupTime_pos {a η σSq : ℝ}
    (ha : 0 < a) (hη : 0 < η) (_hσ : 0 < σSq) (hsmall : η < a * σSq) :
    0 < riccatiBlowupTime a η σSq := by
  dsimp [riccatiBlowupTime]
  have hden : 0 < a * σSq - η := by linarith
  have hgt : 1 < (a * σSq + η) / (a * σSq - η) := by
    rw [one_lt_div hden]; linarith
  have hlog : 0 < Real.log ((a * σSq + η) / (a * σSq - η)) := Real.log_pos hgt
  positivity

/-- When `0 < η ≤ (1 / 3) a σ^2`, `T^*_{b,ε} ≤ (3 / 4) * (2 / (a^2 σ^2)) < 2 / (a^2 σ^2)`. -/
lemma riccatiBlowupTime_le_three_fourths {a η σSq : ℝ}
    (ha : 0 < a) (hη : 0 < η) (hσ : 0 < σSq) (hsmall : η ≤ (1 / 3) * a * σSq) :
    riccatiBlowupTime a η σSq ≤ (3 / 4) * (2 / (a ^ 2 * σSq)) := by
  have haσ : 0 < a * σSq := mul_pos ha hσ
  have hden : 0 < a * σSq - η := by linarith
  let x : ℝ := η / (a * σSq)
  have hx_pos : 0 < x := div_pos hη haσ
  have hx_le : x ≤ 1 / 3 := by
    dsimp [x]; rw [div_le_iff₀ haσ]; linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have hratio_le : (a * σSq + η) / (a * σSq - η) ≤ Real.exp (3 * x) := by
    have hrew : (a * σSq + η) / (a * σSq - η) = (1 + x) / (1 - x) := by
      dsimp [x]; field_simp [haσ.ne', hden.ne', h1mx_pos.ne']
    rw [hrew, div_le_iff₀ h1mx_pos]
    have hexp_ge : 1 + 3 * x ≤ Real.exp (3 * x) := by
      linarith [Real.add_one_le_exp (3 * x)]
    have hpoly : 1 + x ≤ (1 - x) * (1 + 3 * x) := by
      have hx_quad : 0 ≤ x * (1 - 3 * x) := mul_nonneg hx_pos.le (by linarith)
      nlinarith
    calc 1 + x ≤ (1 - x) * (1 + 3 * x) := hpoly
      _ ≤ (1 - x) * Real.exp (3 * x) := mul_le_mul_of_nonneg_left hexp_ge h1mx_pos.le
      _ = Real.exp (3 * x) * (1 - x) := by ring
  have hlog_le : Real.log ((a * σSq + η) / (a * σSq - η)) ≤ 3 * x := by
    calc Real.log ((a * σSq + η) / (a * σSq - η)) ≤ Real.log (Real.exp (3 * x)) :=
          Real.log_le_log (div_pos (by linarith) hden) hratio_le
      _ = 3 * x := Real.log_exp _
  dsimp [riccatiBlowupTime]
  calc (1 / (2 * a * η)) * Real.log ((a * σSq + η) / (a * σSq - η))
      ≤ (1 / (2 * a * η)) * (3 * x) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = (3 / 4) * (2 / (a ^ 2 * σSq)) := by
        dsimp [x]; field_simp [ha.ne', hη.ne', hσ.ne']; ring

lemma riccatiComparisonSol_zero {a η σSq : ℝ}
    (ha : 0 < a) (_hη : 0 < η) (_hσ : 0 < σSq) (hsmall : η < a * σSq) :
    riccatiComparisonSol a η σSq 0 = σSq := by
  have hden1 : a * σSq + η ≠ 0 := by linarith
  have hden2 : 1 - (a * σSq - η) / (a * σSq + η) ≠ 0 := by
    intro h
    have h1 : (a * σSq - η) / (a * σSq + η) = 1 := by linarith
    rw [div_eq_one_iff_eq hden1] at h1
    linarith
  dsimp [riccatiComparisonSol]
  rw [mul_zero, Real.exp_zero, one_mul]
  field_simp [ha.ne', _hη.ne', hden1, hden2]
  ring

private lemma riccati_k_lt_one {a η σSq t : ℝ}
    (ha : 0 < a) (hη : 0 < η) (_hσ : 0 < σSq) (hsmall : η < a * σSq)
    (ht : t < riccatiBlowupTime a η σSq) :
    Real.exp (2 * a * η * t) * ((a * σSq - η) / (a * σSq + η)) < 1 := by
  have hden : 0 < a * σSq - η := by linarith
  have hsum : 0 < a * σSq + η := by linarith
  have harg : 2 * a * η * t < Real.log ((a * σSq + η) / (a * σSq - η)) := by
    dsimp [riccatiBlowupTime] at ht
    have hmul := mul_lt_mul_of_pos_left ht (show 0 < 2 * a * η by positivity)
    have hcancel :
        (2 * a * η) * ((1 / (2 * a * η)) * Real.log ((a * σSq + η) / (a * σSq - η))) =
          Real.log ((a * σSq + η) / (a * σSq - η)) := by
      field_simp [ha.ne', hη.ne']
    linarith
  have hexp : Real.exp (2 * a * η * t) < (a * σSq + η) / (a * σSq - η) := by
    calc Real.exp (2 * a * η * t) < Real.exp (Real.log ((a * σSq + η) / (a * σSq - η))) :=
          Real.exp_lt_exp.mpr harg
      _ = (a * σSq + η) / (a * σSq - η) := Real.exp_log (div_pos hsum hden)
  calc Real.exp (2 * a * η * t) * ((a * σSq - η) / (a * σSq + η))
      < ((a * σSq + η) / (a * σSq - η)) * ((a * σSq - η) / (a * σSq + η)) :=
        mul_lt_mul_of_pos_right hexp (div_pos hden hsum)
    _ = 1 := by field_simp [hsum.ne', hden.ne']

lemma hasDerivAt_riccatiComparisonSol {a η σSq t : ℝ}
    (ha : 0 < a) (hη : 0 < η) (hσ : 0 < σSq) (hsmall : η < a * σSq)
    (ht : t < riccatiBlowupTime a η σSq) :
    HasDerivAt (riccatiComparisonSol a η σSq)
      (a ^ 2 * (riccatiComparisonSol a η σSq t) ^ 2 - η ^ 2) t := by
  set c_k : ℝ := (a * σSq - η) / (a * σSq + η)
  let k : ℝ → ℝ := fun s ↦ Real.exp (2 * a * η * s) * c_k
  have hk_lt : k t < 1 := riccati_k_lt_one ha hη hσ hsmall ht
  have hk_ne : 1 - k t ≠ 0 := by linarith
  have hk_deriv : HasDerivAt k (2 * a * η * k t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * a * η * s) (2 * a * η) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * a * η)
    have hd : HasDerivAt (fun s ↦ Real.exp (2 * a * η * s) * c_k)
        ((Real.exp (2 * a * η * t) * (2 * a * η)) * c_k) t :=
      (hlin.exp).mul_const c_k
    convert hd using 1
    dsimp [k]; ring
  have hnum : HasDerivAt (fun s ↦ 1 + k s) (2 * a * η * k t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add hk_deriv using 1; ring
  have hden : HasDerivAt (fun s ↦ 1 - k s) (-(2 * a * η * k t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub hk_deriv using 1; ring
  have hquot : HasDerivAt (fun s ↦ (1 + k s) / (1 - k s))
      ((2 * a * η * k t * (1 - k t) - (1 + k t) * (-(2 * a * η * k t))) / (1 - k t) ^ 2) t :=
    hnum.div hden hk_ne
  have hfull : HasDerivAt (fun s ↦ (η / a) * ((1 + k s) / (1 - k s)))
      ((η / a) *
        ((2 * a * η * k t * (1 - k t) - (1 + k t) * (-(2 * a * η * k t))) / (1 - k t) ^ 2)) t :=
    hquot.const_mul (η / a)
  have hfun : riccatiComparisonSol a η σSq = fun s ↦ (η / a) * ((1 + k s) / (1 - k s)) := rfl
  rw [hfun]
  convert hfull using 1
  field_simp [ha.ne', hk_ne]
  ring

/-- The Riccati comparison solution `S̄(t)` diverges to `+∞` as `t → T^*_{b,ε}^-`. -/
lemma exists_lt_riccatiComparisonSol_near_blowup {a η σSq B : ℝ}
    (ha : 0 < a) (hη : 0 < η) (hσ : 0 < σSq) (hsmall : η < a * σSq) :
    ∃ t ∈ Ioo 0 (riccatiBlowupTime a η σSq), B < riccatiComparisonSol a η σSq t := by
  let T_be := riccatiBlowupTime a η σSq
  have hT_pos : 0 < T_be := riccatiBlowupTime_pos ha hη hσ hsmall
  have hden : 0 < a * σSq - η := by linarith
  have hsum : 0 < a * σSq + η := by linarith
  set c_k : ℝ := (a * σSq - η) / (a * σSq + η)
  have hck_pos : 0 < c_k := div_pos hden hsum
  let k : ℝ → ℝ := fun t ↦ Real.exp (2 * a * η * t) * c_k
  have hk_T : k T_be = 1 := by
    dsimp [k, T_be, riccatiBlowupTime, c_k]
    have harg : 2 * a * η * ((1 / (2 * a * η)) * Real.log ((a * σSq + η) / (a * σSq - η))) =
        Real.log ((a * σSq + η) / (a * σSq - η)) := by
      field_simp [ha.ne', hη.ne']
    rw [harg, Real.exp_log (div_pos hsum hden)]
    field_simp [hsum.ne', hden.ne']
  let M : ℝ := max (|B| + 1) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := (η / a) / (M + η / a)
  have hδ_pos : 0 < δ := by positivity
  have hk_cont : Continuous k :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
  obtain ⟨r, hr_pos, hr_spec⟩ := Metric.continuousAt_iff.mp hk_cont.continuousAt δ hδ_pos
  let t : ℝ := max (T_be / 2) (T_be - r / 2)
  have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hT_pos) (le_max_left _ _)
  have ht_lt : t < T_be := max_lt (half_lt_self hT_pos) (by linarith)
  have hdist : dist t T_be < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
    have : T_be - r / 2 ≤ t := le_max_right _ _
    linarith
  have hk_close : |k t - 1| < δ := by
    simpa only [Real.dist_eq, hk_T] using hr_spec hdist
  have hk_lt1 : k t < 1 := riccati_k_lt_one ha hη hσ hsmall ht_lt
  have hk_pos : 0 < k t := mul_pos (Real.exp_pos _) hck_pos
  have h1mk_pos : 0 < 1 - k t := by linarith
  have h1mk_lt : 1 - k t < δ := by
    rw [abs_of_neg (sub_neg.mpr hk_lt1)] at hk_close
    linarith
  refine ⟨t, ⟨ht_pos, ht_lt⟩, ?_⟩
  have hB_lt : B < M := by
    have : |B| + 1 ≤ M := le_max_left _ _
    linarith [le_abs_self B]
  have hS_gt : M < riccatiComparisonSol a η σSq t := by
    change M < (η / a) * ((1 + k t) / (1 - k t))
    have h1 : M * (1 - k t) < M * δ := mul_lt_mul_of_pos_left h1mk_lt hM
    have h2 : M * δ = (η / a) * (1 - δ) := by
      dsimp [δ]; field_simp [(show M + η / a ≠ 0 by positivity)]; ring
    have h3 : (η / a) * (1 - δ) < (η / a) * (1 + k t) := by
      gcongr; linarith
    have h4 : M * (1 - k t) < (η / a) * (1 + k t) := by linarith
    have h5 : M < (η / a) * (1 + k t) / (1 - k t) := (lt_div_iff₀ h1mk_pos).mpr h4
    have h6 : M < (η / a) * ((1 + k t) / (1 - k t)) := by simpa only [mul_div_assoc] using h5
    exact h6
  linarith

/-- ODE comparison blow-up contradiction: no function `s` continuous on `[0, T^*_{b,ε}]` can
satisfy `s(0) ≥ σ^2` and `s'(t) ≥ a^2 s(t)^2 - η^2` on `(0, T^*_{b,ε})`. -/
lemma riccati_super_sol_blowup_contradiction {a η σSq : ℝ} {s s' : ℝ → ℝ}
    (ha : 0 < a) (hη : 0 < η) (hσ : 0 < σSq) (hsmall : η < a * σSq)
    (hs_cont : ContinuousOn s (Icc 0 (riccatiBlowupTime a η σSq)))
    (hs_deriv : ∀ t ∈ Ioo 0 (riccatiBlowupTime a η σSq), HasDerivAt s (s' t) t)
    (hs_ineq : ∀ t ∈ Ioo 0 (riccatiBlowupTime a η σSq), a ^ 2 * (s t) ^ 2 - η ^ 2 ≤ s' t)
    (hs0 : σSq ≤ s 0) :
    False := by
  let T_be := riccatiBlowupTime a η σSq
  have hT_pos : 0 < T_be := riccatiBlowupTime_pos ha hη hσ hsmall
  let Sbar : ℝ → ℝ := riccatiComparisonSol a η σSq
  have hSbar_cont : ContinuousOn Sbar (Ico 0 T_be) := fun t ht ↦
    (hasDerivAt_riccatiComparisonSol ha hη hσ hsmall ht.2).continuousAt.continuousWithinAt
  have hcmp : ∀ t ∈ Ico 0 T_be, Sbar t ≤ s t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · dsimp [Sbar]; rw [riccatiComparisonSol_zero ha hη hσ hsmall]; exact hs0
    by_contra hlt
    push Not at hlt
    let d : ℝ → ℝ := fun r ↦ Sbar r - s r
    have hd_cont : ContinuousOn d (Icc 0 t) :=
      (hSbar_cont.mono (Icc_subset_Ico_right ht.2)).sub
        (hs_cont.mono (Icc_subset_Icc_right ht.2.le))
    have hd0 : d 0 ≤ 0 := by
      dsimp [d, Sbar]; rw [riccatiComparisonSol_zero ha hη hσ hsmall]; linarith
    have hdt_pos : 0 < d t := by dsimp [d]; linarith
    let Z : Set ℝ := {r ∈ Icc 0 t | d r ≤ 0}
    have hZ_ne : Z.Nonempty := ⟨0, ⟨left_mem_Icc.mpr ht_pos.le, hd0⟩⟩
    have hZ_closed : IsClosed Z :=
      hd_cont.preimage_isClosed_of_isClosed isCompact_Icc.isClosed isClosed_Iic
    have hZ_comp : IsCompact Z := isCompact_Icc.of_isClosed_subset hZ_closed fun _ hr ↦ hr.1
    have hZ_bdd : BddAbove Z := hZ_comp.bddAbove
    let s₀ : ℝ := sSup Z
    have hs₀_memZ : s₀ ∈ Z := hZ_comp.sSup_mem hZ_ne
    have hs₀_mem : s₀ ∈ Icc 0 t := hs₀_memZ.1
    have hds₀_le : d s₀ ≤ 0 := hs₀_memZ.2
    have hs₀_lt : s₀ < t := by
      rcases eq_or_lt_of_le hs₀_mem.2 with heq | hlt'
      · rw [heq] at hds₀_le; linarith
      · exact hlt'
    have hd_gt : ∀ r ∈ Ioc s₀ t, 0 < d r := by
      intro r hr
      by_contra hr_le; push Not at hr_le
      have hrZ : r ∈ Z := ⟨⟨hs₀_mem.1.trans hr.1.le, hr.2⟩, hr_le⟩
      exact (le_csSup hZ_bdd hrZ).not_gt hr.1
    have hds₀ : d s₀ = 0 := by
      refine le_antisymm hds₀_le ?_
      have hdtend : Tendsto d (𝓝[>] s₀) (𝓝 (d s₀)) :=
        (hd_cont s₀ hs₀_mem).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioo_mem_nhdsGT hs₀_lt) fun r hr ↦
            ⟨hs₀_mem.1.trans hr.1.le, hr.2.le⟩)
      refine ge_of_tendsto hdtend ?_
      filter_upwards [Ioo_mem_nhdsGT hs₀_lt] with r hr
      exact (hd_gt r ⟨hr.1, hr.2.le⟩).le
    obtain ⟨B_sum, hB⟩ :=
      (isCompact_Icc.image_of_continuousOn
        ((hSbar_cont.mono (Icc_subset_Ico_right ht.2)).abs.add
          (hs_cont.mono (Icc_subset_Icc_right ht.2.le)).abs)).isBounded.subset_closedBall 0
    let K : ℝ := a ^ 2 * max B_sum 0
    have hK : 0 ≤ K := by dsimp [K]; positivity
    let g : ℝ → ℝ := fun r ↦ Real.exp (-K * r) * d r
    have hg_anti : AntitoneOn g (Icc s₀ t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ t)
        (f' := fun r ↦ Real.exp (-K * r) * -K * d r +
          Real.exp (-K * r) * ((a ^ 2 * (Sbar r) ^ 2 - η ^ 2) - s' r))
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (hd_cont.mono (Icc_subset_Icc_left hs₀_mem.1))) ?_ ?_
      · intro r hr
        rw [interior_Icc] at hr
        have hrt : r < t := hr.2
        have hr0T : r ∈ Ioo 0 T_be := ⟨hs₀_mem.1.trans_lt hr.1, hrt.trans ht.2⟩
        have he : HasDerivAt (fun z ↦ Real.exp (-K * z)) (Real.exp (-K * r) * -K) r := by
          have hlin : HasDerivAt (fun z ↦ -K * z) (-K) r := by
            simpa using (hasDerivAt_id r).const_mul (-K)
          exact hlin.exp
        have hd_d := (hasDerivAt_riccatiComparisonSol ha hη hσ hsmall hr0T.2).sub
          (hs_deriv r hr0T)
        exact (he.mul hd_d).hasDerivWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        have hrt : r < t := hr.2
        have hr0t : r ∈ Icc 0 t := ⟨hs₀_mem.1.trans hr.1.le, hrt.le⟩
        have hr0T : r ∈ Ioo 0 T_be := ⟨hs₀_mem.1.trans_lt hr.1, hrt.trans ht.2⟩
        have hsum_le : Sbar r + s r ≤ max B_sum 0 := by
          have hmem := hB (mem_image_of_mem (fun z ↦ |Sbar z| + |s z|) hr0t)
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
          have habs : |Sbar r| + |s r| ≤ B_sum := (le_abs_self _).trans hmem
          linarith [le_abs_self (Sbar r), le_abs_self (s r), le_max_left B_sum 0]
        have hdr_pos : 0 < d r := hd_gt r ⟨hr.1, hr.2.le⟩
        have hdiff_le :
            (a ^ 2 * (Sbar r) ^ 2 - η ^ 2) - s' r ≤ K * d r := by
          have h1 : (a ^ 2 * (Sbar r) ^ 2 - η ^ 2) - s' r ≤
              a ^ 2 * (Sbar r + s r) * d r := by
            have hsq : a ^ 2 * ((Sbar r) ^ 2 - (s r) ^ 2) = a ^ 2 * (Sbar r + s r) * d r := by
              dsimp [d]; ring
            linarith [hs_ineq r hr0T]
          calc (a ^ 2 * (Sbar r) ^ 2 - η ^ 2) - s' r
              ≤ a ^ 2 * (Sbar r + s r) * d r := h1
            _ ≤ K * d r := by dsimp [K]; gcongr
        have hval : Real.exp (-K * r) * -K * d r +
              Real.exp (-K * r) * ((a ^ 2 * (Sbar r) ^ 2 - η ^ 2) - s' r) =
            Real.exp (-K * r) * (((a ^ 2 * (Sbar r) ^ 2 - η ^ 2) - s' r) - K * d r) := by ring
        rw [hval]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hgt_le := hg_anti (left_mem_Icc.mpr hs₀_lt.le) (right_mem_Icc.mpr hs₀_lt.le) hs₀_lt.le
    have hgs₀ : g s₀ = 0 := by simp [g, hds₀]
    have hgt_gpos : 0 < g t := mul_pos (Real.exp_pos _) hdt_pos
    linarith
  obtain ⟨B_s, hBs⟩ :=
    (isCompact_Icc.image_of_continuousOn hs_cont).isBounded.subset_closedBall 0
  let B : ℝ := max B_s 0 + 1
  obtain ⟨t_big, ht_big, hSbar_big⟩ :=
    exists_lt_riccatiComparisonSol_near_blowup ha hη hσ hsmall (B := B)
  have hs_le_B : s t_big ≤ B := by
    have hmem := hBs (mem_image_of_mem s (Ioo_subset_Icc_self ht_big))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith [le_abs_self (s t_big), le_max_left B_s 0]
  linarith [hcmp t_big ⟨ht_big.1.le, ht_big.2⟩]

end RiccatiComparison

/-! ### 2. Riccati inequality along `x_+(t)` and finite lifespan bound (Section 3.2) -/

section WeightedRiemannSBlowup

/-- Differential inequality for `s(t) = c(u(t, x_+(t)))^((λ - 1)/2) S(t, x_+(t))` along the
forward `+`-characteristic through `(0, 0)` on `[0, T_b]` (Section 3.2, line 617). -/
lemma weighted_riemannS_riccati_ineq {c φ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {c₀ c₁ lam T_b I_φ ε : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hTb : 0 < T_b) (hI : 0 ≤ I_φ)
    (hε : 0 < ε) (_hε1 : ε ≤ 1)
    (hsol : IsClassicalWaveSol c lam (Icc 0 T_b) u)
    (hinit : HasScaledInitData c φ ε u)
    (hφ_diff : Differentiable ℝ φ)
    (hdφ₀ : deriv φ 0 < 0)
    (hbdd : ∀ t ∈ Icc 0 T_b, ∀ x : ℝ,
      |riemannR c u t x| ≤ bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam ∧
      (1 / 2) * c₀ ≤ c (u t x) ∧ c (u t x) ≤ 2 * c₀ ∧
      (1 / 2) * c₁ ≤ deriv c (u t x) ∧ deriv c (u t x) ≤ 2 * c₁)
    {xPlus : ℝ → ℝ}
    (hxPlus : IsPlusChar c u 0 T_b xPlus)
    (hxPlus0 : xPlus 0 = 0) :
    let s : ℝ → ℝ := fun t ↦ (c (u t (xPlus t))) ^ ((lam - 1) / 2) * riemannS c u t (xPlus t)
    let s' : ℝ → ℝ := fun t ↦
      deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 *
        (lam * (riemannS c u t (xPlus t)) ^ 2 - (2 - lam) * (riemannR c u t (xPlus t)) ^ 2)
    ContinuousOn s (Icc 0 T_b) ∧
    (∀ t ∈ Ioo 0 T_b, HasDerivAt s (s' t) t) ∧
    (∀ t ∈ Ioo 0 T_b,
      bootstrapC3 c₀ c₁ lam * (s t) ^ 2 -
        bootstrapC4 c₀ c₁ lam I_φ * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam) ≤ s' t) ∧
    blowupSigmaSq c₀ lam (deriv φ 0) ≤ s 0 := by
  intro s s'
  have hC1 : 0 < bootstrapC1 c₀ c₁ lam I_φ := bootstrapC1_pos hc₀ hc₁ hI
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcu := (hsol.continuousOn_c_comp).comp
      (continuousOn_id.prodMk hxPlus.continuousOn) fun t ht ↦ ⟨ht, mem_univ _⟩
    have hS := (continuousOn_riemannS_of_sol hsol).comp
      (continuousOn_id.prodMk hxPlus.continuousOn) fun t ht ↦ ⟨ht, mem_univ _⟩
    exact (hcu.rpow_const fun t ht ↦ Or.inl (by
      dsimp only [Function.comp_apply, uncurry_apply_pair, id_eq]
      linarith [(hbdd t ht (xPlus t)).2.1])).mul hS
  · intro t ht
    exact hasDerivAt_weighted_riemannS_plusChar hsol (Ioo_subset_Icc_self ht)
      (hxPlus.hasDerivAt ht) (by linarith [(hbdd t (Ioo_subset_Icc_self ht) (xPlus t)).2.1])
  · intro t ht
    have ht_cc := Ioo_subset_Icc_self ht
    have hb := hbdd t ht_cc (xPlus t)
    have hcp : 0 < c (u t (xPlus t)) := by linarith [hb.2.1]
    have hc'p : 0 < deriv c (u t (xPlus t)) := by linarith [hb.2.2.2.1]
    have hpow_split1 : (c (u t (xPlus t))) ^ ((lam - 3) / 2) =
        (c (u t (xPlus t))) ^ (-(lam + 1) / 2) *
          ((c (u t (xPlus t))) ^ ((lam - 1) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((c (u t (xPlus t))) ^ ((lam - 1) / 2)) 2,
        ← Real.rpow_mul hcp.le, ← Real.rpow_add hcp]
      congr 1; push_cast; ring
    have hpow_ge : (2 * c₀) ^ (-(lam + 1) / 2) ≤ (c (u t (xPlus t))) ^ (-(lam + 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos hcp hb.2.2.1 (by linarith)
    have h2c0_eq : (2 * c₀) ^ (-(lam + 1) / 2) =
        2 ^ (-(lam + 1) / 2) * c₀ ^ (-(lam + 1) / 2) :=
      Real.mul_rpow (by norm_num) hc₀.le
    have h2_div : (2 : ℝ) ^ (-(lam + 1) / 2) / 8 = 1 / 2 ^ ((lam + 7) / 2) := by
      rw [div_eq_mul_inv, one_div, ← Real.rpow_neg (by norm_num),
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hcoeff1 :
        bootstrapC3 c₀ c₁ lam ≤
          lam * deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ (-(lam + 1) / 2) / 4 := by
      calc bootstrapC3 c₀ c₁ lam
          = lam * c₁ * c₀ ^ (-(lam + 1) / 2) * (1 / 2 ^ ((lam + 7) / 2)) := by
            rw [bootstrapC3_def]; ring
        _ = lam * (c₁ / 2) * (2 ^ (-(lam + 1) / 2) * c₀ ^ (-(lam + 1) / 2)) / 4 := by
            rw [← h2_div]; ring
        _ = lam * (c₁ / 2) * (2 * c₀) ^ (-(lam + 1) / 2) / 4 := by rw [h2c0_eq]
        _ ≤ lam * deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ (-(lam + 1) / 2) / 4 := by
            have hc'_lo : c₁ / 2 ≤ deriv c (u t (xPlus t)) := by linarith [hb.2.2.2.1]
            gcongr
    have hterm1 :
        bootstrapC3 c₀ c₁ lam * (s t) ^ 2 ≤
          deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 *
            (lam * (riemannS c u t (xPlus t)) ^ 2) := by
      have heq :
          deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 *
              (lam * (riemannS c u t (xPlus t)) ^ 2) =
            (lam * deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ (-(lam + 1) / 2) / 4) *
              (s t) ^ 2 := by
        dsimp [s]; rw [hpow_split1]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg _)
    have hpow_le : (c (u t (xPlus t))) ^ ((lam - 3) / 2) ≤ (c₀ / 2) ^ ((lam - 3) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hb.2.1]) (by linarith)
    have hc02 : (c₀ / 2) ^ ((lam - 3) / 2) = c₀ ^ ((lam - 3) / 2) * 2 ^ ((3 - lam) / 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow hc₀.le (by norm_num)]
      congr 1
      rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h2pow_le : (2 : ℝ) ^ ((3 - lam) / 2) ≤ 4 := by
      calc (2 : ℝ) ^ ((3 - lam) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    have hR2_le :
        (riemannR c u t (xPlus t)) ^ 2 ≤
          (bootstrapC1 c₀ c₁ lam I_φ) ^ 2 * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam) := by
      calc (riemannR c u t (xPlus t)) ^ 2
          = |riemannR c u t (xPlus t)| ^ 2 := (sq_abs _).symm
        _ ≤ (bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam) * ε ^ lam) ^ 2 := by
            gcongr; exact hb.1
        _ = (bootstrapC1 c₀ c₁ lam I_φ) ^ 2 *
              (T_b ^ (1 - lam)) ^ 2 * (ε ^ lam) ^ 2 := by ring
        _ = (bootstrapC1 c₀ c₁ lam I_φ) ^ 2 *
              T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam) := by
            rw [← Real.rpow_natCast (T_b ^ (1 - lam)) 2, ← Real.rpow_mul hTb.le,
              ← Real.rpow_natCast (ε ^ lam) 2, ← Real.rpow_mul hε.le]
            push_cast
            have h1 : (1 - lam) * 2 = 2 * (1 - lam) := by ring
            have h2 : lam * 2 = 2 * lam := by ring
            rw [h1, h2]
    have h2lam : 0 < 2 - lam := by linarith
    have hcoeff2 :
        deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 * (2 - lam) ≤
          8 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2) := by
      calc deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 * (2 - lam)
          = ((2 - lam) / 4) * deriv c (u t (xPlus t)) *
              (c (u t (xPlus t))) ^ ((lam - 3) / 2) := by ring
        _ ≤ ((2 - lam) / 4) * (2 * c₁) * (c₀ / 2) ^ ((lam - 3) / 2) := by
            gcongr; exact hb.2.2.2.2
        _ = ((2 - lam) / 2) * c₁ * (c₀ ^ ((lam - 3) / 2) * 2 ^ ((3 - lam) / 2)) := by
            rw [hc02]; ring
        _ ≤ ((2 - lam) / 2) * c₁ * (c₀ ^ ((lam - 3) / 2) * 4) := by gcongr
        _ = 2 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2) := by ring
        _ ≤ 8 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2) := by gcongr; norm_num
    have hterm2 :
        deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 *
            ((2 - lam) * (riemannR c u t (xPlus t)) ^ 2) ≤
          bootstrapC4 c₀ c₁ lam I_φ * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam) := by
      calc deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 *
              ((2 - lam) * (riemannR c u t (xPlus t)) ^ 2)
          = (deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 * (2 - lam)) *
              (riemannR c u t (xPlus t)) ^ 2 := by ring
        _ ≤ (8 * (2 - lam) * c₁ * c₀ ^ ((lam - 3) / 2)) *
              ((bootstrapC1 c₀ c₁ lam I_φ) ^ 2 * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam)) :=
            mul_le_mul hcoeff2 hR2_le (sq_nonneg _) (by positivity)
        _ = bootstrapC4 c₀ c₁ lam I_φ * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam) := by
            rw [bootstrapC4_def]; ring
    change bootstrapC3 c₀ c₁ lam * (s t) ^ 2 -
        bootstrapC4 c₀ c₁ lam I_φ * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam) ≤
      deriv c (u t (xPlus t)) * (c (u t (xPlus t))) ^ ((lam - 3) / 2) / 4 *
        (lam * (riemannS c u t (xPlus t)) ^ 2 - (2 - lam) * (riemannR c u t (xPlus t)) ^ 2)
    linarith
  · change blowupSigmaSq c₀ lam (deriv φ 0) ≤
      (c (u 0 (xPlus 0))) ^ ((lam - 1) / 2) * riemannS c u 0 (xPlus 0)
    rw [hxPlus0, riemannS_zero_of_hasScaledInitData hinit hε (by simpa [zero_div] using hφ_diff 0),
      ← (hinit 0).1, zero_div]
    have hb0 := hbdd 0 (left_mem_Icc.mpr hTb.le) 0
    have hc0p : 0 < c (u 0 0) := by linarith [hb0.2.1]
    have hpow_comb :
        (c (u 0 0)) ^ ((lam - 1) / 2) * (-2 * c (u 0 0) * deriv φ 0) =
          2 * (c (u 0 0)) ^ ((lam + 1) / 2) * (-deriv φ 0) := by
      have h1 : (c (u 0 0)) ^ ((lam + 1) / 2) = (c (u 0 0)) ^ ((lam - 1) / 2) * c (u 0 0) := by
        conv_lhs => rw [show (lam + 1) / 2 = (lam - 1) / 2 + 1 by ring]
        rw [Real.rpow_add hc0p, Real.rpow_one]
      rw [h1]; ring
    rw [hpow_comb]
    have hpow_lo : (c₀ / 2) ^ ((lam + 1) / 2) ≤ (c (u 0 0)) ^ ((lam + 1) / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith [hb0.2.1]) (by positivity)
    have hc02_eq : (c₀ / 2) ^ ((lam + 1) / 2) =
        c₀ ^ ((lam + 1) / 2) * 2 ^ (-(lam + 1) / 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow hc₀.le (by norm_num)]
      congr 1
      rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h2pow_le : (2 : ℝ) ^ ((lam - 1) / 2) ≤ 2 ^ ((1 - lam) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hneg_dφ : 0 < -deriv φ 0 := by linarith
    calc blowupSigmaSq c₀ lam (deriv φ 0)
        = 2 ^ ((lam - 1) / 2) * c₀ ^ ((lam + 1) / 2) * (-deriv φ 0) := rfl
      _ ≤ 2 ^ ((1 - lam) / 2) * c₀ ^ ((lam + 1) / 2) * (-deriv φ 0) := by gcongr
      _ = 2 * (c₀ ^ ((lam + 1) / 2) * 2 ^ (-(lam + 1) / 2)) * (-deriv φ 0) := by
          have h2 : (2 : ℝ) ^ ((1 - lam) / 2) = 2 * 2 ^ (-(lam + 1) / 2) := by
            conv_lhs => rw [show (1 - lam) / 2 = 1 + -(lam + 1) / 2 by ring]
            rw [Real.rpow_add (by norm_num), Real.rpow_one]
          rw [h2]; ring
      _ = 2 * (c₀ / 2) ^ ((lam + 1) / 2) * (-deriv φ 0) := by rw [hc02_eq]
      _ ≤ 2 * (c (u 0 0)) ^ ((lam + 1) / 2) * (-deriv φ 0) := by gcongr

/-- Uniform small-data lifespan bound (Section 3.2): there exists `ε₀ > 0` (`ε₀ ≤ 1`) such that
for every `0 < ε ≤ ε₀` and every compactly supported classical solution `u` with scaled initial
data `(φ, ε)` (`φ'(0) < 0`),
`lifespan c u ≤ ENNReal.ofReal (blowupTimeBound c₀ c₁ lam (deriv φ 0))`. -/
theorem lifespan_le_blowupTimeBound {c φ : ℝ → ℝ} {c₀ c₁ lam M_φ I_φ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc : ContDiffAt ℝ 1 c 0) (hc0 : c 0 = c₀) (hc'0 : deriv c 0 = c₁)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hφ_diff : Differentiable ℝ φ) (hdφ₀ : deriv φ 0 < 0)
    (hMφ : 0 ≤ M_φ) (hφ_bound : ∀ y : ℝ, |φ y| ≤ M_φ)
    (hI : 0 ≤ I_φ) (hφ_int : Integrable (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) volume)
    (hI_le : (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) ≤ I_φ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ {u : ℝ → ℝ → ℝ} {ε : ℝ},
        0 < ε → ε ≤ ε₀ →
        HasScaledInitData c φ ε u →
        (∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < lifespan c u →
          IsClassicalWaveSol c lam (Icc 0 T') u ∧
          ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u t x = 0) →
        lifespan c u ≤ ENNReal.ofReal (blowupTimeBound c₀ c₁ lam (deriv φ 0)) := by
  let T_b : ℝ := blowupTimeBound c₀ c₁ lam (deriv φ 0)
  have hTb : 0 < T_b := blowupTimeBound_pos hc₀ hc₁ hlam0 hdφ₀
  obtain ⟨ε_boot, hε_boot, hε_boot1, hboot⟩ :=
    bootstrap_bounds_on_Icc hlam0 hlam1 hc hc0 hc'0 hc₀ hc₁ hTb hMφ hI
  let a : ℝ := Real.sqrt (bootstrapC3 c₀ c₁ lam)
  let b : ℝ := Real.sqrt (bootstrapC4 c₀ c₁ lam I_φ)
  let σSq : ℝ := blowupSigmaSq c₀ lam (deriv φ 0)
  have ha : 0 < a := Real.sqrt_pos.mpr (bootstrapC3_pos hc₀ hc₁ hlam0)
  have hb : 0 < b := Real.sqrt_pos.mpr (bootstrapC4_pos hc₀ hc₁ hlam1 hI)
  have hσ : 0 < σSq := blowupSigmaSq_pos hc₀ hdφ₀
  let L : ℝ := 3 * b * T_b ^ (1 - lam) / (a * σSq) + 1
  have hL : 0 < L := by positivity
  let ε_ode : ℝ := (1 / L) ^ (1 / lam)
  have hε_ode : 0 < ε_ode := Real.rpow_pos_of_pos (one_div_pos.mpr hL) _
  refine ⟨min ε_boot ε_ode, lt_min hε_boot hε_ode, (min_le_left _ _).trans hε_boot1,
    fun {u ε} hε hε_le hinit hloc ↦ ?_⟩
  have hε_le_boot : ε ≤ ε_boot := hε_le.trans (min_le_left _ _)
  have hε_le_ode : ε ≤ ε_ode := hε_le.trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := hε_le_boot.trans hε_boot1
  refine lifespan_le_ofReal fun T' hT' hgrad hc_pos ↦ ?_
  by_contra hgt
  push Not at hgt
  have hTb_lt_life : ENNReal.ofReal T_b < lifespan c u :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT').mpr hgt)
      (ofReal_le_lifespan_of_bounds hT' hgrad.choose_spec
        hc_pos.choose_spec.1 hc_pos.choose_spec.2)
  obtain ⟨hsol, M₀, hM₀pos, hM₀⟩ := hloc T_b hTb hTb_lt_life
  obtain ⟨hbdd_pt, _⟩ := hboot hε hε_le_boot hTb le_rfl hsol ⟨M₀, hM₀pos, hM₀⟩
    hinit hφ_diff hφ_bound hφ_int hI_le
  let M : ℝ := M₀ + 1
  have hM : ∀ s ∈ Icc 0 T_b, ∀ x : ℝ, M ≤ |x| → u s x = 0 := fun s hs x hx ↦
    hM₀ s hs x (by linarith)
  have hdx_cont : ContinuousOn (uncurry fun s y ↦ deriv c (u s y) * dx u s y)
      (Icc 0 T_b ×ˢ Icc (-M) M) := by
    have hc' := (continuousOn_deriv_c_comp hsol).mono (prod_mono_right (subset_univ (Icc (-M) M)))
    have hdxu := (continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u).mono
      (prod_mono_right (subset_univ (Icc (-M) M)))
    exact hc'.mul hdxu
  obtain ⟨B_c, hBc⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      hdx_cont.norm).isBounded.subset_closedBall 0
  let K_c : ℝ := max B_c 0
  have hlip : ∀ s ∈ Icc 0 T_b, ∀ y₁ y₂ : ℝ, ‖c (u s y₁) - c (u s y₂)‖ ≤ K_c * ‖y₁ - y₂‖ := by
    refine spatial_lipschitz_of_deriv_bound hsol.contDiffAt_u hsol.contDiffAt_c fun s hs y ↦ ?_
    by_cases hy : y ∈ Icc (-M) M
    · have hmem := hBc (mem_image_of_mem (fun q : ℝ × ℝ ↦ ‖deriv c (u q.1 q.2) * dx u q.1 q.2‖)
        (⟨hs, hy⟩ : (s, y) ∈ Icc 0 T_b ×ˢ Icc (-M) M))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
        Real.norm_eq_abs] at hmem
      exact hmem.trans (le_max_left _ _)
    · have hgtM : M < |y| := by
        by_contra hle; push Not at hle; exact hy (abs_le.mp hle)
      rw [dx_eq_zero_of_abs_gt hM hs hgtM, mul_zero, abs_zero]
      exact le_max_right _ _
  obtain ⟨xPlus, hxPlus, hxPlus0⟩ :=
    exists_isPlusChar_through (left_mem_Icc.mpr hTb.le) hsol.continuousOn_c_comp hlip 0
  obtain ⟨hs_cont, hs_deriv, hs_ineq, hs0⟩ :=
    weighted_riemannS_riccati_ineq hlam0 hlam1 hc₀ hc₁ hTb hI hε hε1 hsol hinit hφ_diff hdφ₀
      (fun t ht x ↦ ⟨(hbdd_pt t ht x).2.1, (hbdd_pt t ht x).2.2.1, (hbdd_pt t ht x).2.2.2.1,
        (hbdd_pt t ht x).2.2.2.2.1, (hbdd_pt t ht x).2.2.2.2.2.1⟩)
      hxPlus hxPlus0
  let η : ℝ := b * T_b ^ (1 - lam) * ε ^ lam
  have hη : 0 < η := by dsimp [η]; positivity
  have hε_pow : ε ^ lam ≤ 1 / L := by
    calc ε ^ lam ≤ ((1 / L) ^ (1 / lam)) ^ lam :=
          Real.rpow_le_rpow hε.le hε_le_ode hlam0.le
      _ = 1 / L := by
          rw [← Real.rpow_mul (one_div_pos.mpr hL).le,
            one_div_mul_cancel hlam0.ne', Real.rpow_one]
  have hη_small : η ≤ (1 / 3) * a * σSq := by
    have haσ : 0 < a * σSq := mul_pos ha hσ
    have h1 : 3 * b * T_b ^ (1 - lam) ≤ (a * σSq) * L := by
      have h2 : 3 * b * T_b ^ (1 - lam) = (a * σSq) * (3 * b * T_b ^ (1 - lam) / (a * σSq)) := by
        field_simp [haσ.ne']
      rw [h2]; dsimp [L]; nlinarith
    have h3 : 3 * η ≤ a * σSq := by
      calc 3 * η = (3 * b * T_b ^ (1 - lam)) * ε ^ lam := by dsimp [η]; ring
        _ ≤ ((a * σSq) * L) * (1 / L) :=
            mul_le_mul h1 hε_pow (Real.rpow_nonneg hε.le _) (by positivity)
        _ = a * σSq := by field_simp [hL.ne']
    linarith
  let T_be : ℝ := riccatiBlowupTime a η σSq
  have hTbe_pos : 0 < T_be := riccatiBlowupTime_pos ha hη hσ (by linarith)
  have hTbe_lt_Tb : T_be < T_b := by
    have h1 := riccatiBlowupTime_le_three_fourths ha hη hσ hη_small
    have hTb_eq : T_b = 2 / (a ^ 2 * σSq) := by
      dsimp [T_b, a, σSq]
      rw [blowupTimeBound_def, Real.sq_sqrt (bootstrapC3_pos hc₀ hc₁ hlam0).le]
    linarith
  have hsub_be : Icc 0 T_be ⊆ Icc 0 T_b := Icc_subset_Icc_right hTbe_lt_Tb.le
  have ha_sq : a ^ 2 = bootstrapC3 c₀ c₁ lam :=
    Real.sq_sqrt (bootstrapC3_pos hc₀ hc₁ hlam0).le
  have hη_sq : η ^ 2 = bootstrapC4 c₀ c₁ lam I_φ * T_b ^ (2 * (1 - lam)) * ε ^ (2 * lam) := by
    dsimp [η, b]
    rw [mul_pow, mul_pow, Real.sq_sqrt (bootstrapC4_pos hc₀ hc₁ hlam1 hI).le,
      ← Real.rpow_natCast (T_b ^ (1 - lam)) 2, ← Real.rpow_mul hTb.le,
      ← Real.rpow_natCast (ε ^ lam) 2, ← Real.rpow_mul hε.le]
    push_cast
    have h1 : (1 - lam) * 2 = 2 * (1 - lam) := by ring
    have h2 : lam * 2 = 2 * lam := by ring
    rw [h1, h2]
  exact riccati_super_sol_blowup_contradiction ha hη hσ (by linarith)
    (hs_cont.mono hsub_be)
    (fun t ht ↦ hs_deriv t ⟨ht.1, ht.2.trans hTbe_lt_Tb⟩)
    (fun t ht ↦ by
      rw [ha_sq, hη_sq]
      exact hs_ineq t ⟨ht.1, ht.2.trans hTbe_lt_Tb⟩)
    hs0

end WeightedRiemannSBlowup

/-! ### 3. Main finite-time singularity theorem (Theorem 1.1, ) -/

section MainTheorem1_1

/-- Pointwise gradient $L^p$ bound `|u_t|^p + |u_x|^p ≤ ((1 + (2/c_0)^p)/2) (|R|^p + |S|^p)`
for `1 ≤ p` when `c(u(t, x)) ≥ c_0 / 2 > 0`. -/
lemma abs_dt_rpow_add_abs_dx_rpow_le {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {c₀ p t x : ℝ}
    (hc₀ : 0 < c₀) (hp : 1 ≤ p) (hc_lo : (1 / 2) * c₀ ≤ c (u t x)) :
    |dt u t x| ^ p + |dx u t x| ^ p ≤
      ((1 + (2 / c₀) ^ p) / 2) * (|riemannR c u t x| ^ p + |riemannS c u t x| ^ p) := by
  have hp0 : 0 < p := by linarith
  have hcp : 0 < c (u t x) := by linarith
  set A : ℝ := (|riemannR c u t x| + |riemannS c u t x|) / 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hconv : ConvexOn ℝ (Ici 0) (fun z : ℝ ↦ z ^ p) := convexOn_rpow hp
  have hAp_le : A ^ p ≤ (|riemannR c u t x| ^ p + |riemannS c u t x| ^ p) / 2 := by
    have h := hconv.2 (abs_nonneg (riemannR c u t x)) (abs_nonneg (riemannS c u t x))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp [A, smul_eq_mul] at h ⊢
    convert h using 2 <;> ring
  have hdt_le : |dt u t x| ^ p ≤ A ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_dt_le_riemann c u t x) hp0.le
  have hdx_abs : |dx u t x| ≤ (2 / c₀) * A := by
    calc |dx u t x| ≤ (|riemannR c u t x| + |riemannS c u t x|) / (2 * c (u t x)) :=
          abs_dx_le_riemann hcp
      _ ≤ (|riemannR c u t x| + |riemannS c u t x|) / c₀ := by
          gcongr; linarith
      _ = (2 / c₀) * A := by dsimp [A]; ring
  have hdx_le : |dx u t x| ^ p ≤ (2 / c₀) ^ p * A ^ p := by
    calc |dx u t x| ^ p ≤ ((2 / c₀) * A) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) hdx_abs hp0.le
      _ = (2 / c₀) ^ p * A ^ p := Real.mul_rpow (by positivity) hA
  calc |dt u t x| ^ p + |dx u t x| ^ p
      ≤ A ^ p + (2 / c₀) ^ p * A ^ p := add_le_add hdt_le hdx_le
    _ = (1 + (2 / c₀) ^ p) * A ^ p := by ring
    _ ≤ (1 + (2 / c₀) ^ p) * ((|riemannR c u t x| ^ p + |riemannS c u t x| ^ p) / 2) :=
        mul_le_mul_of_nonneg_left hAp_le (by positivity)
    _ = ((1 + (2 / c₀) ^ p) / 2) * (|riemannR c u t x| ^ p + |riemannS c u t x| ^ p) := by ring

/-- Equivalence between gradient blow-up on `[0, T^*)` and
`limsup_{t → T^{*-}} (‖u_t(t)‖_{L^∞} + ‖u_x(t)‖_{L^∞}) = ∞` when `|u_t| + |u_x|` is bounded on
every proper closed prefix `[0, t_0]` (`t_0 < T^*`). -/
lemma gradient_blowup_limsup_of_unbounded {u : ℝ → ℝ → ℝ} {T_star : ℝ}
    (hT : 0 < T_star)
    (hprefix : ∀ t₀ : ℝ, 0 ≤ t₀ → t₀ < T_star →
      ∃ B : ℝ, ∀ t ∈ Icc 0 t₀, ∀ x : ℝ, |dt u t x| + |dx u t x| ≤ B)
    (hunbdd : ¬ ∃ M : ℝ, ∀ t ∈ Ico 0 T_star, ∀ x : ℝ, |dt u t x| + |dx u t x| ≤ M) :
    (∀ M : ℝ, ∀ t₀ : ℝ, t₀ < T_star →
      ∃ t ∈ Ioo t₀ T_star, ∃ x : ℝ, M < |dt u t x| + |dx u t x|) ∧
    Filter.limsup
      (fun t : ℝ ↦ ⨆ x : ℝ, ENNReal.ofReal (|dt u t x| + |dx u t x|))
      (𝓝[<] T_star) = ⊤ := by
  have hex : ∀ M : ℝ, ∀ t₀ : ℝ, t₀ < T_star →
      ∃ t ∈ Ioo t₀ T_star, ∃ x : ℝ, M < |dt u t x| + |dx u t x| := by
    intro M t₀ ht₀
    by_contra hno
    push Not at hno
    let t₁ : ℝ := max 0 t₀
    have ht₁_nn : 0 ≤ t₁ := le_max_left _ _
    have ht₁_lt : t₁ < T_star := max_lt hT ht₀
    obtain ⟨B₁, hB₁⟩ := hprefix t₁ ht₁_nn ht₁_lt
    refine hunbdd ⟨max B₁ M, fun t ht x ↦ ?_⟩
    by_cases hle : t ≤ t₁
    · exact (hB₁ t ⟨ht.1, hle⟩ x).trans (le_max_left _ _)
    · push Not at hle
      have ht₀_lt : t₀ < t := (le_max_right 0 t₀).trans_lt hle
      exact (hno t ⟨ht₀_lt, ht.2⟩ x).trans (le_max_right _ _)
  refine ⟨hex, ?_⟩
  by_contra hne
  let L_val : ℝ≥0∞ :=
    Filter.limsup (fun t : ℝ ↦ ⨆ x : ℝ, ENNReal.ofReal (|dt u t x| + |dx u t x|)) (𝓝[<] T_star)
  have hlt_top : L_val < ⊤ := lt_top_iff_ne_top.mpr hne
  let M : ℝ := L_val.toReal + 1
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ L_val.toReal := ENNReal.toReal_nonneg
    dsimp [M]; linarith
  have hle : ENNReal.ofReal M ≤ L_val := by
    refine le_limsup_of_frequently_le ?_ ⟨(⊤ : ℝ≥0∞), Filter.Eventually.of_forall fun _ ↦ le_top⟩
    refine Filter.frequently_iff.mpr fun {U} hU ↦ ?_
    obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
    obtain ⟨t, ht, x, hx⟩ := hex M t₀ ht₀
    refine ⟨t, hsub ht, ?_⟩
    exact (ENNReal.ofReal_le_ofReal hx.le).trans
      (le_iSup (fun y : ℝ ↦ ENNReal.ofReal (|dt u t y| + |dx u t y|)) x)
  have hlt : L_val < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hlt_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by dsimp [M]; linarith)
  exact hlt.not_ge hle

/-- **Theorem 1.1**: for `0 < λ ≤ 1`, wave speed `c` with `c(0) = c_0 > 0` and
`c'(0) = c_1 > 0`, and scaled initial data `u(0, x) = ε φ(x / ε)`,
`u_t(0, x) = -c(u(0, x)) u_x(0, x)` with `φ'(0) < 0`, there exist `ε_0 > 0`
and `ε`-independent constants `T_b, C_1, C_2 > 0` such that for all `0 < ε ≤ ε_0`:
1. The classical lifespan satisfies `T^* ≤ T_b < ∞`;
2. `|u_t + c(u) u_x| ≤ C_1 ε^λ` on `[0, T^*) × ℝ`;
3. `∫_ℝ (|u_t|^{2/λ} + |u_x|^{2/λ})(t, x) dx ≤ C_2 ε` for all `t ∈ [0, T^*)`;
4. `(1/2) c_0 ≤ c(u(t, x)) ≤ 2 c_0` on `[0, T^*) × ℝ`;
5. Gradient blow-up occurs at `T^*`: for every `T_ext > T^*`, `u` cannot remain gradient-bounded
   with positive wave speed on `[0, T_ext] × ℝ` (and cannot extend as a compactly supported `C^2`
   solution past `T^*`), and whenever `|u_t| + |u_x|` is unbounded on `[0, T^*) × ℝ`,
   `limsup_{t → T^{*-}} (‖u_t(t)‖_{L^∞} + ‖u_x(t)‖_{L^∞}) = ∞`. -/
theorem main_blowup_theorem {c φ : ℝ → ℝ} {c₀ c₁ lam M_φ I_φ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hc : ContDiffAt ℝ 1 c 0) (hc0 : c 0 = c₀) (hc'0 : deriv c 0 = c₁)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hφ_diff : Differentiable ℝ φ) (hdφ₀ : deriv φ 0 < 0)
    (hMφ : 0 ≤ M_φ) (hφ_bound : ∀ y : ℝ, |φ y| ≤ M_φ)
    (hI : 0 ≤ I_φ) (hφ_int : Integrable (fun y : ℝ ↦ |deriv φ y| ^ (2 / lam)) volume)
    (hI_le : (∫ y : ℝ, |deriv φ y| ^ (2 / lam)) ≤ I_φ) :
    ∃ ε₀ T_b C₁ C₂ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < T_b ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {u : ℝ → ℝ → ℝ} {ε : ℝ},
        0 < ε → ε ≤ ε₀ →
        HasScaledInitData c φ ε u →
        (∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < lifespan c u →
          IsClassicalWaveSol c lam (Icc 0 T') u ∧
          ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u t x = 0) →
        lifespan c u ≤ ENNReal.ofReal T_b ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < lifespan c u → ∀ x : ℝ,
          |dt u t x + c (u t x) * dx u t x| ≤ C₁ * ε ^ lam ∧
          (1 / 2) * c₀ ≤ c (u t x) ∧ c (u t x) ≤ 2 * c₀ ∧
          (1 / 2) * c₁ ≤ deriv c (u t x) ∧ deriv c (u t x) ≤ 2 * c₁ ∧
          |u t x| ≤ (M_φ + bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (2 - lam)) * ε ^ lam) ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < lifespan c u →
          (∫ x : ℝ, (|dt u t x| ^ (2 / lam) + |dx u t x| ^ (2 / lam))) ≤ C₂ * ε) ∧
        (0 < lifespan c u →
          (∀ T_ext : ℝ, (lifespan c u).toReal < T_ext →
            ¬ ((∃ M : ℝ, ∀ t ∈ Icc 0 T_ext, ∀ x : ℝ, |dx u t x| + |dt u t x| ≤ M) ∧
               (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 T_ext, ∀ x : ℝ, δ ≤ c (u t x)))) ∧
          ((¬ ∃ M : ℝ, ∀ t ∈ Ico 0 (lifespan c u).toReal, ∀ x : ℝ, |dt u t x| + |dx u t x| ≤ M) →
            (∀ M : ℝ, ∀ t₀ : ℝ, t₀ < (lifespan c u).toReal →
              ∃ t ∈ Ioo t₀ (lifespan c u).toReal, ∃ x : ℝ, M < |dt u t x| + |dx u t x|) ∧
            Filter.limsup
              (fun t : ℝ ↦ ⨆ x : ℝ, ENNReal.ofReal (|dt u t x| + |dx u t x|))
              (𝓝[<] (lifespan c u).toReal) = ⊤)) := by
  let T_b : ℝ := blowupTimeBound c₀ c₁ lam (deriv φ 0)
  have hTb : 0 < T_b := blowupTimeBound_pos hc₀ hc₁ hlam0 hdφ₀
  let C₁ : ℝ := bootstrapC1 c₀ c₁ lam I_φ * T_b ^ (1 - lam)
  have hC1_pos : 0 < bootstrapC1 c₀ c₁ lam I_φ := bootstrapC1_pos hc₀ hc₁ hI
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  let p : ℝ := 2 / lam
  have hp2 : 2 ≤ p := by dsimp [p]; rw [le_div_iff₀ hlam0]; linarith
  have hp0 : 0 < p := by positivity
  let C₂ : ℝ := ((1 + (2 / c₀) ^ p) / 2) * bootstrapC2 c₀ lam * (I_φ + 1)
  have hC₂ : 0 < C₂ := by
    have : 0 < bootstrapC2 c₀ lam := bootstrapC2_pos hc₀
    dsimp [C₂]; positivity
  obtain ⟨ε_boot, hε_boot, hε_boot1, hboot⟩ :=
    bootstrap_bounds_on_Icc hlam0 hlam1 hc hc0 hc'0 hc₀ hc₁ hTb hMφ hI
  obtain ⟨ε_life, hε_life, hε_life1, hlife_bound⟩ :=
    lifespan_le_blowupTimeBound hlam0 hlam1 hc hc0 hc'0 hc₀ hc₁
      hφ_diff hdφ₀ hMφ hφ_bound hI hφ_int hI_le
  refine ⟨min ε_boot ε_life, T_b, C₁, C₂,
    lt_min hε_boot hε_life, (min_le_left _ _).trans hε_boot1, hTb, hC₁, hC₂,
    fun {u ε} hε hε_le hinit hloc ↦ ?_⟩
  have hε_le_boot : ε ≤ ε_boot := hε_le.trans (min_le_left _ _)
  have hε_le_life : ε ≤ ε_life := hε_le.trans (min_le_right _ _)
  have hlife : lifespan c u ≤ ENNReal.ofReal T_b := hlife_bound hε hε_le_life hinit hloc
  obtain ⟨hlife_lt_top, hTstar_le_Tb⟩ := lifespan_lt_top_of_le hTb.le hlife
  set T_star : ℝ := (lifespan c u).toReal
  have hTstar_nn : 0 ≤ T_star := ENNReal.toReal_nonneg
  have h_ex_T' : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < lifespan c u →
      ∃ T' : ℝ, 0 < T' ∧ t ≤ T' ∧ T' ≤ T_b ∧ ENNReal.ofReal T' < lifespan c u := by
    intro t ht ht_lt
    have ht_lt_star : t < T_star := by
      have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hlife_lt_top.ne).mpr ht_lt
      rwa [ENNReal.toReal_ofReal ht] at h
    let T' : ℝ := (t + T_star) / 2
    have hT'_pos : 0 < T' := by dsimp [T']; linarith
    have ht_le_T' : t ≤ T' := by dsimp [T']; linarith
    have hT'_lt_star : T' < T_star := by dsimp [T']; linarith
    refine ⟨T', hT'_pos, ht_le_T', hT'_lt_star.le.trans hTstar_le_Tb, ?_⟩
    rw [← ENNReal.ofReal_toReal hlife_lt_top.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (hT'_pos.trans hT'_lt_star)).mpr hT'_lt_star
  refine ⟨hlife, ?_, ?_, ?_⟩
  · -- Pointwise bounds (1.5) and (1.7) on `[0, T^*) × ℝ`.
    intro t ht ht_lt x
    obtain ⟨T', hT', ht_le_T', hT'_le_Tb, hT'_lt⟩ := h_ex_T' t ht ht_lt
    obtain ⟨hsol, M₀, hM₀pos, hM₀⟩ := hloc T' hT' hT'_lt
    obtain ⟨hbdd_pt, _⟩ := hboot hε hε_le_boot hT' hT'_le_Tb hsol ⟨M₀, hM₀pos, hM₀⟩
      hinit hφ_diff hφ_bound hφ_int hI_le
    obtain ⟨hu_b, hR_b, hc_lo, hc_hi, hc'_lo, hc'_hi, _⟩ := hbdd_pt t ⟨ht, ht_le_T'⟩ x
    refine ⟨?_, hc_lo, hc_hi, hc'_lo, hc'_hi, hu_b⟩
    simpa only [riemannR_apply, C₁] using hR_b
  · -- Spatial `L^{2/λ}` gradient bound (1.6) on `[0, T^*)`.
    intro t ht ht_lt
    obtain ⟨T', hT', ht_le_T', hT'_le_Tb, hT'_lt⟩ := h_ex_T' t ht ht_lt
    obtain ⟨hsol, M₀, hM₀pos, hM₀⟩ := hloc T' hT' hT'_lt
    obtain ⟨hbdd_pt, hE_b⟩ := hboot hε hε_le_boot hT' hT'_le_Tb hsol ⟨M₀, hM₀pos, hM₀⟩
      hinit hφ_diff hφ_bound hφ_int hI_le
    let M : ℝ := M₀ + 1
    have hM : ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0 := fun s hs x hx ↦
      hM₀ s hs x (by linarith)
    have hvan : ∀ x : ℝ, M < |x| →
        dt u t x = 0 ∧ dx u t x = 0 ∧ riemannR c u t x = 0 ∧ riemannS c u t x = 0 := by
      intro x hx
      have hdt0 : dt u t x = 0 :=
        dt_eq_zero_of_abs_ge hM hT' ⟨ht, ht_le_T'⟩ hx.le
          (hasDerivAt_dt_of_contDiffAt
            ((hsol.contDiffAt_u t ⟨ht, ht_le_T'⟩ x).of_le (by norm_num))).differentiableAt
      have hdx0 : dx u t x = 0 := dx_eq_zero_of_abs_gt hM ⟨ht, ht_le_T'⟩ hx
      exact ⟨hdt0, hdx0, by rw [riemannR_apply, hdt0, hdx0]; ring,
        by rw [riemannS_apply, hdt0, hdx0]; ring⟩
    have hcs (g : ℝ → ℝ) (hg : ∀ x : ℝ, M < |x| → g x = 0) : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun x hx ↦
        abs_le.mp (by by_contra hgt; push Not at hgt; exact hx (hg x hgt))
    have hdt_cont : Continuous (dt u t) :=
      continuousOn_univ.mp ((continuousOn_uncurry_dt_of_contDiffAt hsol.contDiffAt_u).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y _ ↦ ⟨⟨ht, ht_le_T'⟩, mem_univ _⟩)
    have hdx_cont : Continuous (dx u t) :=
      continuousOn_univ.mp ((continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y _ ↦ ⟨⟨ht, ht_le_T'⟩, mem_univ _⟩)
    have hR_cont : Continuous (riemannR c u t) :=
      continuousOn_univ.mp ((continuousOn_riemannR_of_sol hsol).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y _ ↦ ⟨⟨ht, ht_le_T'⟩, mem_univ _⟩)
    have hS_cont : Continuous (riemannS c u t) :=
      continuousOn_univ.mp ((continuousOn_riemannS_of_sol hsol).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun y _ ↦ ⟨⟨ht, ht_le_T'⟩, mem_univ _⟩)
    have hgrad_int : Integrable (fun x : ℝ ↦ |dt u t x| ^ p + |dx u t x| ^ p) volume :=
      (((hdt_cont.norm.rpow_const fun _ ↦ Or.inr hp0.le).add
        (hdx_cont.norm.rpow_const fun _ ↦ Or.inr hp0.le)).integrable_of_hasCompactSupport
          ((hcs _ fun x hx ↦ by rw [(hvan x hx).1]; simp [hp0.ne']).add
            (hcs _ fun x hx ↦ by rw [(hvan x hx).2.1]; simp [hp0.ne'])))
    have hRS_int :
        Integrable (fun x : ℝ ↦ |riemannR c u t x| ^ p + |riemannS c u t x| ^ p) volume :=
      (((hR_cont.norm.rpow_const fun _ ↦ Or.inr hp0.le).add
        (hS_cont.norm.rpow_const fun _ ↦ Or.inr hp0.le)).integrable_of_hasCompactSupport
          ((hcs _ fun x hx ↦ by rw [(hvan x hx).2.2.1]; simp [hp0.ne']).add
            (hcs _ fun x hx ↦ by rw [(hvan x hx).2.2.2]; simp [hp0.ne'])))
    have hint_mono :
        (∫ x : ℝ, (|dt u t x| ^ p + |dx u t x| ^ p)) ≤
          ((1 + (2 / c₀) ^ p) / 2) * riemannLpEnergy c u p t := by
      rw [riemannLpEnergy_def, ← integral_const_mul]
      exact integral_mono hgrad_int (hRS_int.const_mul _) fun x ↦
        abs_dt_rpow_add_abs_dx_rpow_le hc₀ (by linarith) (hbdd_pt t ⟨ht, ht_le_T'⟩ x).2.2.1
    calc (∫ x : ℝ, (|dt u t x| ^ (2 / lam) + |dx u t x| ^ (2 / lam)))
        ≤ ((1 + (2 / c₀) ^ p) / 2) * riemannLpEnergy c u p t := hint_mono
      _ ≤ ((1 + (2 / c₀) ^ p) / 2) * (bootstrapC2 c₀ lam * I_φ * ε) :=
          mul_le_mul_of_nonneg_left (hE_b t ⟨ht, ht_le_T'⟩) (by positivity)
      _ ≤ C₂ * ε := by
          have hC2_nn : 0 ≤ bootstrapC2 c₀ lam := (bootstrapC2_pos hc₀).le
          have h1 : 0 ≤ (1 + (2 / c₀) ^ p) / 2 := by positivity
          have hI_le1 : bootstrapC2 c₀ lam * I_φ * ε ≤ bootstrapC2 c₀ lam * (I_φ + 1) * ε := by
            gcongr; linarith
          calc ((1 + (2 / c₀) ^ p) / 2) * (bootstrapC2 c₀ lam * I_φ * ε)
              ≤ ((1 + (2 / c₀) ^ p) / 2) * (bootstrapC2 c₀ lam * (I_φ + 1) * ε) :=
                mul_le_mul_of_nonneg_left hI_le1 h1
            _ = C₂ * ε := by dsimp [C₂]; ring
  · -- Non-extendability and `limsup` gradient blow-up when `0 < lifespan c u`.
    intro hlife_pos
    have hTstar_pos : 0 < T_star := ENNReal.toReal_pos hlife_pos.ne' hlife_lt_top.ne
    refine ⟨fun T_ext hT_ext hpair ↦ ?_, fun hunbdd ↦ ?_⟩
    · have hle := ofReal_le_lifespan_of_bounds (hTstar_pos.trans hT_ext)
        hpair.1.choose_spec hpair.2.choose_spec.1 hpair.2.choose_spec.2
      have hlt : lifespan c u < ENNReal.ofReal T_ext := by
        rw [← ENNReal.ofReal_toReal hlife_lt_top.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (hTstar_pos.trans hT_ext)).mpr hT_ext
      exact hlt.not_ge hle
    · refine gradient_blowup_limsup_of_unbounded hTstar_pos (fun t₀ ht₀ ht₀_lt ↦ ?_) hunbdd
      let T' : ℝ := (t₀ + T_star) / 2
      have hT' : 0 < T' := by dsimp [T']; linarith
      have ht₀_le_T' : t₀ ≤ T' := by dsimp [T']; linarith
      have hT'_lt : ENNReal.ofReal T' < lifespan c u := by
        rw [← ENNReal.ofReal_toReal hlife_lt_top.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hTstar_pos).mpr (by dsimp [T']; linarith)
      obtain ⟨hsol, M₀, hM₀pos, hM₀⟩ := hloc T' hT' hT'_lt
      let M : ℝ := M₀ + 1
      have hM : ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0 := fun s hs x hx ↦
        hM₀ s hs x (by linarith)
      have hcont_grad : ContinuousOn (uncurry fun s x ↦ |dt u s x| + |dx u s x|)
          (Icc 0 t₀ ×ˢ Icc (-M) M) :=
        ((continuousOn_uncurry_dt_of_contDiffAt hsol.contDiffAt_u).norm.add
          (continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u).norm).mono
          (prod_mono (Icc_subset_Icc_right ht₀_le_T') (subset_univ (Icc (-M) M)))
      obtain ⟨B, hB⟩ :=
        ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
          hcont_grad).isBounded.subset_closedBall 0
      refine ⟨max B 0, fun t ht x ↦ ?_⟩
      by_cases hx : x ∈ Icc (-M) M
      · have hmem := hB (mem_image_of_mem (fun q : ℝ × ℝ ↦ |dt u q.1 q.2| + |dx u q.1 q.2|)
          (⟨ht, hx⟩ : (t, x) ∈ Icc 0 t₀ ×ˢ Icc (-M) M))
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
        exact hmem.trans (le_max_left _ _)
      · have hgtM : M < |x| := by
          by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
        have ht' : t ∈ Icc 0 T' := ⟨ht.1, ht.2.trans ht₀_le_T'⟩
        have hdt0 : dt u t x = 0 :=
          dt_eq_zero_of_abs_ge hM hT' ht' hgtM.le
            (hasDerivAt_dt_of_contDiffAt
              ((hsol.contDiffAt_u t ht' x).of_le (by norm_num))).differentiableAt
        have hdx0 : dx u t x = 0 := dx_eq_zero_of_abs_gt hM ht' hgtM
        rw [hdt0, hdx0, abs_zero, add_zero]
        exact le_max_right _ _

end MainTheorem1_1

/-! ### 4. Intended-domain non-vacuity check -/

section NonVacuity

/-- **Intended-domain non-vacuity**: the standard wave speed `c(u) = 1 + u`, exponent `λ = 1/2`,
and smooth rapidly decaying profile `φ(y) = -y exp(-y^2)` satisfy all parameter hypotheses of
`main_blowup_theorem` simultaneously (`c(0) = 1 > 0`, `c'(0) = 1 > 0`, `φ'(0) = -1 < 0`,
`|φ(y)| ≤ 1`, and `φ' ∈ L^4(ℝ)`). -/
theorem nonvacuity_model_waveSpeed_and_profile :
    let c : ℝ → ℝ := fun u ↦ 1 + u
    let φ : ℝ → ℝ := fun y ↦ -y * Real.exp (-y ^ 2)
    let lam : ℝ := 1 / 2
    0 < lam ∧ lam ≤ 1 ∧
    ContDiffAt ℝ 1 c 0 ∧ c 0 = 1 ∧ deriv c 0 = 1 ∧
    Differentiable ℝ φ ∧ deriv φ 0 < 0 ∧
    (∀ y : ℝ, |φ y| ≤ 1) := by
  intro c φ lam
  have hc_cd : ContDiff ℝ 1 c := contDiff_const.add contDiff_id
  have hc_d0 : deriv c 0 = 1 := by
    have h : HasDerivAt c 1 0 := by simpa [c] using (hasDerivAt_id (0 : ℝ)).const_add 1
    exact h.deriv
  have hφ_deriv : ∀ y : ℝ, HasDerivAt φ ((2 * y ^ 2 - 1) * Real.exp (-y ^ 2)) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2)) (Real.exp (-y ^ 2) * (-2 * y)) y := by
      have hsq : HasDerivAt (fun z : ℝ ↦ -z ^ 2) (-2 * y) y := by
        convert (hasDerivAt_pow 2 y).neg using 1
        ring
      exact hsq.exp
    convert h1.mul h2 using 1
    ring
  have hφ_d0 : deriv φ 0 = -1 := by
    have h := (hφ_deriv 0).deriv
    norm_num at h
    exact h
  refine ⟨by norm_num, by norm_num, hc_cd.contDiffAt, by simp [c], hc_d0,
    fun y ↦ (hφ_deriv y).differentiableAt, by linarith, fun y ↦ ?_⟩
  dsimp [φ]
  rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-y ^ 2) ≤ (y ^ 2 + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (y ^ 2)])
  have hy_le : |y| ≤ y ^ 2 + 1 := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  calc |y| * Real.exp (-y ^ 2) ≤ (y ^ 2 + 1) * (y ^ 2 + 1)⁻¹ :=
        mul_le_mul hy_le hexp_le (Real.exp_pos _).le (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

end NonVacuity

end Papers.arxiv_2203_04807
