module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.NoDiffusionODE

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.SpecialFunctions.Gaussian.Concentration

/-!
# The Diffusionless Nutrient Consumption Limit

Limiting jump dynamics (`\eqref{nd:eqlim}`), Theorem 1 convergence,
concrete non-degenerate Gaussian witness ($\rho^0 = 1 > 0$), and counterexample to the literal
branch order stated in line 178 of `arXiv:2209.00100`.

## Main declarations

- `Papers.arxiv_2209_00100.noDiffJumpTime`, `Papers.arxiv_2209_00100.noDiffLimitV`,
  `Papers.arxiv_2209_00100.noDiffLimitPhi`: limiting jump time $\tau(x)$ and profile $(v,
  \varphi)$.
- `Papers.arxiv_2209_00100.noDiff_limit_system`: limiting ODE and singular measure system
  `\eqref{nd:eqlim}`.
- `Papers.arxiv_2209_00100.noDiff_asymptotic_limit`: repaired asymptotic convergence theorem.
- `Papers.arxiv_2209_00100.exists_noDiffWitness_assump_and_sol`: concrete witness ($\rho^0 = 1 >
  0$).
- `Papers.arxiv_2209_00100.noDiff_erratum_branch_order_counterexample`: refutation of literal
  line 178 order.

## Source correspondence & formalization notes (`arXiv:2209.00100`)

- `nd:eqlim` — `Papers.arxiv_2209_00100.noDiff_limit_system`.
- `th:nodiff` — `Papers.arxiv_2209_00100.noDiff_asymptotic_limit` (line 178 swaps $v^0_-(x)$ and
  $v^0(x)$
  across $\tau(x)$; repaired to $v^0(x)$ for $t < \tau(x)$ and $v^0_-(x)$ for $t > \tau(x)$,
  matching lines 245--249).
-/

public section

namespace Papers.arxiv_2209_00100

open Bornology (IsBounded)
open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### Limiting jump system (`\eqref{nd:eqlim}`) -/

/-- Limiting concentration jump time $\tau(x) = -\varphi^0(x) / (v^0(x) - \mu)$. -/
def noDiffJumpTime (μ : ℝ) (v₀lim φ₀lim : ℝ → ℝ) (x : ℝ) : ℝ := -φ₀lim x / (v₀lim x - μ)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.noDiffJumpTime`. -/
lemma noDiffJumpTime_def (μ : ℝ) (v₀lim φ₀lim : ℝ → ℝ) (x : ℝ) :
    noDiffJumpTime μ v₀lim φ₀lim x = -φ₀lim x / (v₀lim x - μ) := by rfl

/-- Limiting nutrient profile $v(t, x)$: constant at $v^0(x)$ for $x < 0$, jumping downward
from $v^0(x)$ to $v^0_-(x)$ at $t = \tau(x)$ for $x > 0$, and equal to $\mu$ at $x = 0$. -/
def noDiffLimitV (μ : ℝ) (v₀lim φ₀lim : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x < 0 then v₀lim x else if 0 < x then
    if t < noDiffJumpTime μ v₀lim φ₀lim x then v₀lim x else vBranchNegOf μ (v₀lim x)
  else μ

/-- Definitional unfolding of `Papers.arxiv_2209_00100.noDiffLimitV`. -/
lemma noDiffLimitV_def (μ : ℝ) (v₀lim φ₀lim : ℝ → ℝ) (t x : ℝ) :
    noDiffLimitV μ v₀lim φ₀lim t x = if x < 0 then v₀lim x else if 0 < x then
      if t < noDiffJumpTime μ v₀lim φ₀lim x then v₀lim x else vBranchNegOf μ (v₀lim x)
    else μ := by rfl

/-- Limiting Hopf--Cole potential $\varphi(t, x)$, piecewise linear in $t$ with corner at
$t = \tau(x)$. -/
def noDiffLimitPhi (μ : ℝ) (v₀lim φ₀lim : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if t ≤ noDiffJumpTime μ v₀lim φ₀lim x then φ₀lim x + t * (v₀lim x - μ)
  else φ₀lim x + noDiffJumpTime μ v₀lim φ₀lim x * (v₀lim x - μ) +
    (t - noDiffJumpTime μ v₀lim φ₀lim x) * (vBranchNegOf μ (v₀lim x) - μ)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.noDiffLimitPhi`. -/
lemma noDiffLimitPhi_def (μ : ℝ) (v₀lim φ₀lim : ℝ → ℝ) (t x : ℝ) :
    noDiffLimitPhi μ v₀lim φ₀lim t x =
      if t ≤ noDiffJumpTime μ v₀lim φ₀lim x then φ₀lim x + t * (v₀lim x - μ)
      else φ₀lim x + noDiffJumpTime μ v₀lim φ₀lim x * (v₀lim x - μ) +
        (t - noDiffJumpTime μ v₀lim φ₀lim x) * (vBranchNegOf μ (v₀lim x) - μ) := by rfl

lemma noDiffLimitPhi_at_jumpTime {μ : ℝ} {v₀lim φ₀lim : ℝ → ℝ} {x : ℝ} (hne : v₀lim x ≠ μ) :
    noDiffLimitPhi μ v₀lim φ₀lim (noDiffJumpTime μ v₀lim φ₀lim x) x = 0 := by
  simp only [noDiffLimitPhi_def, noDiffJumpTime_def, le_rfl, ↓reduceIte]
  have hsub : v₀lim x - μ ≠ 0 := sub_ne_zero.mpr hne; field_simp; ring

lemma measurable_noDiffJumpTime {μ : ℝ} {v₀lim φ₀lim : ℝ → ℝ}
    (hv : Measurable v₀lim) (hφ : Measurable φ₀lim) : Measurable (noDiffJumpTime μ v₀lim φ₀lim) :=
  hφ.neg.div (hv.sub measurable_const)

lemma measurable_noDiffLimitV {μ : ℝ} {v₀lim φ₀lim : ℝ → ℝ}
    (hv : Measurable v₀lim) (hφ : Measurable φ₀lim) :
    Measurable (Function.uncurry (noDiffLimitV μ v₀lim φ₀lim)) := by
  have hv2 : Measurable (fun q : ℝ × ℝ ↦ v₀lim q.2) := hv.comp measurable_snd
  have heq : Function.uncurry (noDiffLimitV μ v₀lim φ₀lim) = fun q : ℝ × ℝ ↦
      if q.2 < 0 then v₀lim q.2 else if 0 < q.2 then
        if q.1 < noDiffJumpTime μ v₀lim φ₀lim q.2 then v₀lim q.2 else vBranchNegOf μ (v₀lim q.2)
      else μ := rfl
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) hv2
    (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (Measurable.ite (measurableSet_lt measurable_fst
        ((measurable_noDiffJumpTime hv hφ).comp measurable_snd)) hv2
        ((measurable_vBranchNegOf μ).comp hv2)) measurable_const)

/-- Verification of the limiting system (`\eqref{nd:eqlim}`) for $x > 0$: positivity of
$\tau(x)$, repaired branch separation $v^0_-(x) < \mu < v^0(x)$, $\varphi(\cdot, x) \le 0$
with unique zero at $\tau(x)$, derivative $\partial_t \varphi = v - \mu$ off $\tau(x)$,
entropy conservation $Q_\mu(v(t, x)) = Q_\mu(v^0(x))$, and the distributional equation
$\partial_t \ln v = -m$ with $\mathrm{supp}(m) \subseteq \{\varphi = 0\}$. -/
theorem noDiff_limit_system {μ Qm QM ρ₀ : ℝ} {v₀lim φ₀lim : ℝ → ℝ} {εseq : ℕ → ℝ}
    {u₀seq v₀seq φ₀seq : ℕ → ℝ → ℝ}
    (hAssump : IsNoDiffInitAssump μ Qm QM ρ₀ v₀lim φ₀lim εseq u₀seq v₀seq φ₀seq)
    {x : ℝ} (hx : 0 < x) :
    let τ := noDiffJumpTime μ v₀lim φ₀lim x
    let v := fun t ↦ noDiffLimitV μ v₀lim φ₀lim t x
    let φ := fun t ↦ noDiffLimitPhi μ v₀lim φ₀lim t x
    let m := jumpDirac1D (Real.log (v₀lim x) - Real.log (vBranchNegOf μ (v₀lim x))) τ
    0 < τ ∧ 0 < vBranchNegOf μ (v₀lim x) ∧ vBranchNegOf μ (v₀lim x) < μ ∧ μ < v₀lim x ∧
    (∀ t, φ t ≤ 0) ∧ (∀ t, φ t = 0 ↔ t = τ) ∧ Continuous φ ∧
    (∀ t ≠ τ, HasDerivAt φ (v t - μ) t) ∧
    (∀ t < τ, v t = v₀lim x) ∧ (∀ t > τ, v t = vBranchNegOf μ (v₀lim x)) ∧
    (∀ t, 0 < v t) ∧ (∀ t, entropyQ μ (v t) = entropyQ μ (v₀lim x)) ∧
    m {t | φ t ≠ 0} = 0 ∧
    (∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ψ 0 = 0 →
      -∫ t in Ioi 0, Real.log (v t) * deriv ψ t = -∫ t, ψ t ∂m) := by
  intro τ v φ m
  have hμ := hAssump.mu_pos; have hv₀_gt := hAssump.mu_lt_v0lim hx
  have hv₀_pos : 0 < v₀lim x := hμ.trans hv₀_gt
  have hτ_pos : 0 < τ := div_pos (neg_pos.mpr (hAssump.phi0lim_neg hx.ne')) (sub_pos.mpr hv₀_gt)
  have hvb_pos := vBranchNegOf_pos μ (v₀lim x)
  have hvb_lt := vBranchNegOf_lt_mu hμ hv₀_pos hv₀_gt.ne'
  have hv_lt_τ : ∀ t < τ, v t = v₀lim x := fun t ht ↦ by
    dsimp only [v]
    rw [noDiffLimitV_def, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt_of_gt h),
      ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  have hv_ge_τ : ∀ t ≥ τ, v t = vBranchNegOf μ (v₀lim x) := fun t ht ↦ by
    dsimp only [v]
    rw [noDiffLimitV_def, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt_of_gt h),
      ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]
  have hφ_le_eq : ∀ t ≤ τ, φ t = (t - τ) * (v₀lim x - μ) := fun t ht ↦ by
    have hne : v₀lim x - μ ≠ 0 := (sub_pos.mpr hv₀_gt).ne'
    dsimp only [φ]; rw [noDiffLimitPhi_def]; split_ifs
    · dsimp only [τ]; rw [noDiffJumpTime_def]; field_simp; ring
    · exact absurd ht ‹_›
  have hφ_gt_eq : ∀ t > τ, φ t = (t - τ) * (vBranchNegOf μ (v₀lim x) - μ) := fun t ht ↦ by
    have hne : v₀lim x - μ ≠ 0 := (sub_pos.mpr hv₀_gt).ne'
    dsimp only [φ]; rw [noDiffLimitPhi_def]; split_ifs
    · exact absurd ‹_› (not_le.mpr ht)
    · dsimp only [τ]; rw [noDiffJumpTime_def]; field_simp; ring
  have hφ_nonpos : ∀ t, φ t ≤ 0 := fun t ↦ (le_or_gt t τ).elim
    (fun ht ↦ (hφ_le_eq t ht).symm ▸
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hv₀_gt).le)
    (fun ht ↦ (hφ_gt_eq t ht).symm ▸
      mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ht).le (sub_neg.mpr hvb_lt).le)
  have hφ_zero_iff : ∀ t, φ t = 0 ↔ t = τ := fun t ↦ ⟨fun h0 ↦ by
    rcases lt_trichotomy t τ with ht | rfl | ht
    · rw [hφ_le_eq t ht.le] at h0; rcases mul_eq_zero.mp h0 with h1 | h2 <;> linarith [hv₀_gt]
    · rfl
    · rw [hφ_gt_eq t ht] at h0; rcases mul_eq_zero.mp h0 with h1 | h2 <;> linarith [hvb_lt],
    by rintro rfl; rw [hφ_le_eq τ le_rfl, sub_self, zero_mul]⟩
  have hφ_cont : Continuous φ := continuous_if_le continuous_id continuous_const (by fun_prop)
    (by fun_prop) fun t ht ↦ by rw [ht, sub_self, zero_mul, add_zero]
  have hφ_deriv : ∀ t ≠ τ, HasDerivAt φ (v t - μ) t := fun t hne ↦ by
    rcases lt_or_gt_of_ne hne with ht | ht
    · rw [hv_lt_τ t ht]
      have hd : HasDerivAt (fun s ↦ φ₀lim x + s * (v₀lim x - μ)) (v₀lim x - μ) t := by
        simpa using ((hasDerivAt_id' t).mul_const (v₀lim x - μ)).const_add (φ₀lim x)
      refine hd.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds ht) fun s hs ↦ ?_)
      dsimp only [φ]; rw [noDiffLimitPhi_def]; split_ifs <;> [rfl; exact absurd hs.le ‹_›]
    · rw [hv_ge_τ t ht.le]
      have hd : HasDerivAt (fun s ↦ φ₀lim x + τ * (v₀lim x - μ) +
          (s - τ) * (vBranchNegOf μ (v₀lim x) - μ)) (vBranchNegOf μ (v₀lim x) - μ) t := by
        simpa using (((hasDerivAt_id' t).sub_const τ).mul_const
          (vBranchNegOf μ (v₀lim x) - μ)).const_add (φ₀lim x + τ * (v₀lim x - μ))
      refine hd.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ ?_)
      dsimp only [φ]; rw [noDiffLimitPhi_def]; split_ifs <;> [exact absurd ‹_› (not_le.mpr hs); rfl]
  have hv_pos : ∀ t, 0 < v t := fun t ↦ (lt_or_ge t τ).elim
    (fun h ↦ (hv_lt_τ t h).symm ▸ hv₀_pos) (fun h ↦ (hv_ge_τ t h).symm ▸ hvb_pos)
  have hv_Q : ∀ t, entropyQ μ (v t) = entropyQ μ (v₀lim x) := fun t ↦
    (lt_or_ge t τ).elim (fun h ↦ by rw [hv_lt_τ t h])
      (fun h ↦ by rw [hv_ge_τ t h, entropyQ_vBranchNegOf hμ hv₀_pos])
  have hm_supp : m {t | φ t ≠ 0} = 0 := by
    have hset : {t | φ t ≠ 0} = {τ}ᶜ := by ext t; simp [hφ_zero_iff t]
    dsimp only [m]; rw [hset, jumpDirac1D_def, smul_apply, Measure.dirac_apply' _
      (measurableSet_singleton τ).compl, indicator_of_notMem (by simp), smul_zero]
  have hm_dist : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ψ 0 = 0 →
      -∫ t in Ioi 0, Real.log (v t) * deriv ψ t = -∫ t, ψ t ∂m := by
    intro ψ hψ_c1 hψ_comp hψ0
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hψ_comp.isBounded
    let R : ℝ := max (τ + 1) (R₀ + 1)
    have hτ_lt_R : τ < R := by dsimp [R]; linarith [le_max_left (τ + 1) (R₀ + 1)]
    have hψ_zero : ∀ t, R ≤ t → ψ t = 0 := fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hb := mem_closedBall.mp (hR₀ hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hb
      linarith [le_max_right (τ + 1) (R₀ + 1)]
    have hψ'_zero : ∀ t, R ≤ t → deriv ψ t = 0 := fun t ht ↦ by
      have hd : HasDerivWithinAt ψ 0 (Ioi t) t :=
        (hasDerivWithinAt_const t _ 0).congr_of_eventuallyEq
          (Eventually.mono self_mem_nhdsWithin fun s (hs : t < s) ↦ hψ_zero s (ht.trans hs.le))
          (hψ_zero t ht)
      rw [← (hψ_c1.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ioi t), hd.derivWithin (uniqueDiffWithinAt_Ioi t)]
    have hc_deriv := hψ_c1.continuous_deriv le_rfl
    have hIoi_eq : Ioi (0 : ℝ) = Ioo 0 τ ∪ Ici τ := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun h ↦ (lt_or_ge t τ).imp (fun h' ↦ ⟨h, h'⟩) id,
        fun h ↦ h.elim (·.1) (fun h1 ↦ hτ_pos.trans_le h1)⟩
    have hIci_eq : Ici τ = Icc τ R ∪ Ioi R := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
      exact ⟨fun h ↦ (le_or_gt t R).imp (fun h' ↦ ⟨h, h'⟩) id,
        fun h ↦ h.elim (·.1) (fun h1 ↦ hτ_lt_R.le.trans h1.le)⟩
    have hi_Ioo : IntegrableOn (fun t ↦ Real.log (v t) * deriv ψ t) (Ioo 0 τ) volume :=
      ((continuous_const.mul hc_deriv : Continuous (fun t ↦ Real.log (v₀lim x) *
        deriv ψ t)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun t ht ↦ by simp [hv_lt_τ t ht.2]) measurableSet_Ioo
    have hi_Icc : IntegrableOn (fun t ↦ Real.log (v t) * deriv ψ t) (Icc τ R) volume :=
      ((continuous_const.mul hc_deriv : Continuous (fun t ↦ Real.log (vBranchNegOf μ (v₀lim x)) *
        deriv ψ t)).continuousOn.integrableOn_Icc).congr_fun
        (fun t ht ↦ by simp [hv_ge_τ t ht.1]) measurableSet_Icc
    have hi_IoiR : IntegrableOn (fun t ↦ Real.log (v t) * deriv ψ t) (Ioi R) volume :=
      integrableOn_zero.congr_fun (fun t ht ↦ by simp [hψ'_zero t ht.le]) measurableSet_Ioi
    have hp1 : ∫ t in Ioo 0 τ, Real.log (v t) * deriv ψ t = Real.log (v₀lim x) * (ψ τ - ψ 0) := by
      have heq : ∫ t in Ioo 0 τ, Real.log (v t) * deriv ψ t =
          ∫ t in Ioo 0 τ, Real.log (v₀lim x) * deriv ψ t :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hv_lt_τ t ht.2]
      rw [heq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ_pos.le,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub' ψ rfl
          (fun t _ ↦ hψ_c1.differentiable one_ne_zero t) hc_deriv.continuousOn]
    have hp2 : ∫ t in Icc τ R, Real.log (v t) * deriv ψ t =
        Real.log (vBranchNegOf μ (v₀lim x)) * (ψ R - ψ τ) := by
      have heq : ∫ t in Icc τ R, Real.log (v t) * deriv ψ t =
          ∫ t in Icc τ R, Real.log (vBranchNegOf μ (v₀lim x)) * deriv ψ t :=
        setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by rw [hv_ge_τ t ht.1]
      rw [heq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ_lt_R.le,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub' ψ rfl
          (fun t _ ↦ hψ_c1.differentiable one_ne_zero t) hc_deriv.continuousOn]
    have hp3 : ∫ t in Ioi R, Real.log (v t) * deriv ψ t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [hψ'_zero t ht.le]
    rw [hIoi_eq, setIntegral_union (Set.disjoint_left.mpr fun t (h1 : t ∈ Ioo 0 τ)
        (h2 : t ∈ Ici τ) ↦ not_le.mpr h1.2 h2) measurableSet_Ici hi_Ioo
        (hIci_eq ▸ hi_Icc.union hi_IoiR),
      hIci_eq, setIntegral_union (Set.disjoint_left.mpr fun t (h1 : t ∈ Icc τ R)
        (h2 : t ∈ Ioi R) ↦ not_lt.mpr h1.2 h2) measurableSet_Ioi hi_Icc hi_IoiR,
      hp1, hp2, hp3]
    have hm_rhs : ∫ t, ψ t ∂m =
        (Real.log (v₀lim x) - Real.log (vBranchNegOf μ (v₀lim x))) * ψ τ := by
      refine integral_jumpDirac1D ?_ τ ψ
      rw [vBranchNegOf_def, Real.log_exp]
      exact sub_nonneg.mpr ((branchNegOf_le_log μ _).trans (Real.log_le_log hμ hv₀_gt.le))
    rw [hψ0, hψ_zero R le_rfl, hm_rhs]; ring
  exact ⟨hτ_pos, hvb_pos, hvb_lt, hv₀_gt, hφ_nonpos, hφ_zero_iff, hφ_cont, hφ_deriv,
    hv_lt_τ, fun t ht ↦ hv_ge_τ t ht.le, hv_pos, hv_Q, hm_supp, hm_dist⟩

/-! ### Asymptotic limit theorem -/

private lemma tendsto_mul_log_div_atTop {εseq : ℕ → ℝ} (hε : Tendsto εseq atTop (𝓝[>] 0))
    {A : ℝ} (hA : 0 < A) : Tendsto (fun n ↦ εseq n * Real.log (A / εseq n)) atTop (𝓝 0) := by
  have hε0 := tendsto_nhds_of_tendsto_nhdsWithin hε
  have h1 : Tendsto (fun n ↦ εseq n * Real.log A - εseq n * Real.log (εseq n)) atTop (𝓝 0) := by
    simpa using (hε0.mul_const (Real.log A)).sub
      ((Real.continuous_mul_log.continuousAt.tendsto).comp hε0)
  refine h1.congr' (Eventually.mono (hε.eventually self_mem_nhdsWithin)
    fun n (hn : 0 < εseq n) ↦ ?_)
  dsimp only; rw [Real.log_div hA.ne' hn.ne', mul_sub]

private lemma tendsto_exp_neg_div_atTop {εseq : ℕ → ℝ} (hε : Tendsto εseq atTop (𝓝[>] 0))
    {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun n ↦ Real.exp (-δ / εseq n)) atTop (𝓝 0) := by
  have heq : (fun n ↦ -δ / εseq n) = fun n ↦ -(δ * (εseq n)⁻¹) := by
    ext n; rw [div_eq_mul_inv, neg_mul]
  exact Real.tendsto_exp_atBot.comp (heq ▸ tendsto_neg_atTop_atBot.comp
    (Tendsto.const_mul_atTop hδ (tendsto_inv_nhdsGT_zero.comp hε)))

private lemma abs_integral_mul_le_mul_integral {a b M : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf_nn : ∀ t ∈ Icc a b, 0 ≤ f t) (hg_bd : ∀ t ∈ Icc a b, |g t| ≤ M) :
    |∫ t in a..b, f t * g t| ≤ M * ∫ t in a..b, f t := by
  calc |∫ t in a..b, f t * g t| ≤ ∫ t in a..b, |f t * g t| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, (M * f t) := intervalIntegral.integral_mono_on hab
        (intervalIntegrable_of_continuousOn_Icc hab (hf_cont.mul hg_cont).abs)
        (intervalIntegrable_of_continuousOn_Icc hab (hf_cont.const_mul M)) fun t ht ↦ by
          rw [abs_mul, abs_of_nonneg (hf_nn t ht), mul_comm]
          exact mul_le_mul_of_nonneg_right (hg_bd t ht) (hf_nn t ht)
    _ = M * ∫ t in a..b, f t := intervalIntegral.integral_const_mul M f

private lemma noDiff_unif_exp_bound_implies {μ Qm QM ρ₀ : ℝ} {v₀lim φ₀lim : ℝ → ℝ}
    {εseq : ℕ → ℝ} {u₀seq v₀seq φ₀seq : ℕ → ℝ → ℝ} {useq vseq : ℕ → ℝ → ℝ → ℝ}
    (hAssump : IsNoDiffInitAssump μ Qm QM ρ₀ v₀lim φ₀lim εseq u₀seq v₀seq φ₀seq)
    (hSol : ∀ n, IsNoDiffSol (εseq n) μ (u₀seq n) (v₀seq n) (useq n) (vseq n))
    {x : ℝ} (hx : x ≠ 0) {T : ℝ} (hT : 0 ≤ T) {δ : ℝ} (hδ : 0 < δ)
    (hU : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, useq n t x ≤ Real.exp (-δ / εseq n)) :
    TendstoUniformlyOn (fun n t ↦ vseq n t x) (fun _ ↦ v₀lim x) atTop (Icc 0 T) ∧
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, useq n t x) atTop (𝓝 0) := by
  obtain ⟨_, vM, _, _, hbd⟩ :=
    exists_uniform_bounds_of_entropyQ_le (μ := μ) (QM := QM) hAssump.mu_pos
  have hexp0 := tendsto_exp_neg_div_atTop hAssump.tendsto_eps hδ
  have hint0 : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, useq n t x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hexp0.const_mul T) (Eventually.of_forall fun n ↦
        intervalIntegral.integral_nonneg hT fun t ht ↦
          (hSol n).u_nonneg (hAssump.u0_pos n x).le ht.1) ?_
    filter_upwards [hU] with n hn
    exact (intervalIntegral.integral_mono_on hT
      (intervalIntegrable_of_continuousOn_Icc hT (continuousOn_u_Icc (hSol n) x))
      intervalIntegrable_const hn).trans_eq (by simp [intervalIntegral.integral_const])
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun η hη ↦ ?_, hint0⟩
  filter_upwards [hU, ((hexp0.const_mul T).const_mul vM).eventually
      (gt_mem_nhds (by rw [mul_zero, mul_zero]; positivity : vM * (T * 0) < η / 2)),
    (hAssump.tendsto_v0 hx).eventually (Metric.ball_mem_nhds (v₀lim x) (half_pos hη))]
    with n hn_u hn1 hn2 t ht
  rw [dist_comm] at hn2
  have hv0_le : v₀seq n x ≤ vM := by
    have h0 := hbd (hAssump.eps_pos n) (hSol n) (hAssump.u0_pos n x) (hAssump.v0_pos n x)
      (hAssump.entropyQ_add_le n x) (t := 0) le_rfl
    rw [(hSol n).v_zero x] at h0; exact h0.2
  have hint_t : ∫ s in (0 : ℝ)..t, useq n s x ≤ T * Real.exp (-δ / εseq n) :=
    (intervalIntegral.integral_mono_on ht.1
      (intervalIntegrable_of_continuousOn_Icc ht.1 (continuousOn_u_Icc (hSol n) x))
      intervalIntegrable_const fun s hs ↦ hn_u s ⟨hs.1, hs.2.trans ht.2⟩).trans
      (by simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          exact mul_le_mul_of_nonneg_right ht.2 (Real.exp_pos _).le)
  have hdiff_v : |vseq n t x - v₀seq n x| ≤ vM * (T * Real.exp (-δ / εseq n)) := by
    rw [(hSol n).v_eq_exp x ht.1]; set I := ∫ s in (0 : ℝ)..t, useq n s x
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      (hSol n).u_nonneg (hAssump.u0_pos n x).le hs.1
    have h1m0 : 0 ≤ 1 - Real.exp (-I) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hI0))
    rw [show v₀seq n x * Real.exp (-I) - v₀seq n x = -(v₀seq n x * (1 - Real.exp (-I))) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (hAssump.v0_pos n x).le h1m0)]
    exact (mul_le_mul hv0_le (by linarith [Real.add_one_le_exp (-I)]) h1m0
      ((hAssump.v0_pos n x).le.trans hv0_le)).trans
      (mul_le_mul_of_nonneg_left hint_t ((hAssump.v0_pos n x).le.trans hv0_le))
  rw [Real.dist_eq] at hn2 ⊢
  calc |v₀lim x - vseq n t x| ≤ |v₀lim x - v₀seq n x| + |vseq n t x - v₀seq n x| := by
        rw [abs_sub_comm (vseq n t x)]; exact abs_sub_le _ _ _
    _ < η / 2 + η / 2 := add_lt_add hn2 (hdiff_v.trans_lt hn1)
    _ = η := add_halves η

private lemma noDiff_neg_x_convergence {μ Qm QM ρ₀ : ℝ} {v₀lim φ₀lim : ℝ → ℝ}
    {εseq : ℕ → ℝ} {u₀seq v₀seq φ₀seq : ℕ → ℝ → ℝ} {useq vseq : ℕ → ℝ → ℝ → ℝ}
    (hAssump : IsNoDiffInitAssump μ Qm QM ρ₀ v₀lim φ₀lim εseq u₀seq v₀seq φ₀seq)
    (hSol : ∀ n, IsNoDiffSol (εseq n) μ (u₀seq n) (v₀seq n) (useq n) (vseq n))
    {x : ℝ} (hx : x < 0) {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun n t ↦ vseq n t x) (fun _ ↦ v₀lim x) atTop (Icc 0 T) ∧
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, useq n t x) atTop (𝓝 0) := by
  let γ : ℝ := -φ₀lim x / 2
  have hγ : 0 < γ := div_pos (neg_pos.mpr (hAssump.phi0lim_neg hx.ne)) two_pos
  refine noDiff_unif_exp_bound_implies hAssump hSol hx.ne hT hγ ?_
  filter_upwards [(hAssump.tendsto_phi0 x).eventually
    (Iic_mem_nhds (by dsimp [γ]; linarith [hAssump.phi0lim_neg hx.ne] : φ₀lim x < -γ))]
    with n hn t ht
  have hint_le : ∫ s in (0 : ℝ)..t, (vseq n s x - μ) ≤ 0 := by
    have hmono : ∫ s in (0 : ℝ)..t, (vseq n s x - μ) ≤ ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
      intervalIntegral.integral_mono_on ht.1
        (intervalIntegrable_of_continuousOn_Icc ht.1
          ((continuousOn_v_Icc (hSol n) x).sub continuousOn_const))
        intervalIntegrable_const fun s hs ↦ by
          linarith [(hSol n).v_le_v0 (hAssump.u0_pos n x).le (hAssump.v0_pos n x).le hs.1,
            hAssump.v0_lt_mu n hx]
    simpa using hmono
  rw [(hSol n).u_eq_exp x ht.1, hAssump.u0_eq_exp n x, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by
    have hdiv : φ₀seq n x / εseq n ≤ -γ / εseq n :=
      div_le_div_of_nonneg_right hn (hAssump.eps_pos n).le
    have hmul : (εseq n)⁻¹ * ∫ s in (0 : ℝ)..t, (vseq n s x - μ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hAssump.eps_pos n).le) hint_le
    linarith)

private lemma noDiff_pos_x_lt_tendsto {μ Qm QM ρ₀ : ℝ} {v₀lim φ₀lim : ℝ → ℝ}
    {εseq : ℕ → ℝ} {u₀seq v₀seq φ₀seq : ℕ → ℝ → ℝ} {useq vseq : ℕ → ℝ → ℝ → ℝ}
    (hAssump : IsNoDiffInitAssump μ Qm QM ρ₀ v₀lim φ₀lim εseq u₀seq v₀seq φ₀seq)
    (hSol : ∀ n, IsNoDiffSol (εseq n) μ (u₀seq n) (v₀seq n) (useq n) (vseq n))
    {x : ℝ} (hx : 0 < x) {T : ℝ} (hT0 : 0 ≤ T) (hTτ : T < noDiffJumpTime μ v₀lim φ₀lim x) :
    TendstoUniformlyOn (fun n t ↦ vseq n t x) (fun _ ↦ v₀lim x) atTop (Icc 0 T) ∧
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, useq n t x) atTop (𝓝 0) := by
  have hv_gt := hAssump.mu_lt_v0lim hx
  let δ : ℝ := (noDiffJumpTime μ v₀lim φ₀lim x - T) * (v₀lim x - μ) / 2
  have hδ : 0 < δ := by positivity
  have hlim_neg : φ₀lim x + T * (v₀lim x - μ) = -2 * δ := by
    have hne : v₀lim x - μ ≠ 0 := (sub_pos.mpr hv_gt).ne'
    dsimp [δ, noDiffJumpTime]; field_simp; ring
  have htend_lin : Tendsto (fun n ↦ φ₀seq n x + T * (v₀seq n x - μ)) atTop (𝓝 (-2 * δ)) :=
    hlim_neg ▸ (hAssump.tendsto_phi0 x).add (((hAssump.tendsto_v0 hx.ne').sub_const μ).const_mul T)
  refine noDiff_unif_exp_bound_implies hAssump hSol hx.ne' hT0 hδ ?_
  filter_upwards [htend_lin.eventually (Iic_mem_nhds (by linarith : -2 * δ < -δ))] with n hn t ht
  have hint_le : ∫ s in (0 : ℝ)..t, (vseq n s x - μ) ≤ t * (v₀seq n x - μ) := by
    have hc : ∫ _ in (0 : ℝ)..t, (v₀seq n x - μ) = t * (v₀seq n x - μ) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← hc]
    exact intervalIntegral.integral_mono_on ht.1 (intervalIntegrable_of_continuousOn_Icc ht.1
      ((continuousOn_v_Icc (hSol n) x).sub continuousOn_const))
      intervalIntegrable_const fun s hs ↦ sub_le_sub_right ((hSol n).v_le_v0
        (hAssump.u0_pos n x).le (hAssump.v0_pos n x).le hs.1) μ
  have hphi_le : noDiffPhi (εseq n) (useq n) t x ≤ -δ := by
    rw [(hSol n).noDiffPhi_eq (hAssump.eps_pos n).ne' (hAssump.u0_pos n x) ht.1,
      hAssump.u0_eq_exp n x, Real.log_exp, mul_div_cancel₀ _ (hAssump.eps_pos n).ne']
    linarith [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr (hAssump.mu_lt_v0 n hx).le)]
  rw [noDiffPhi_def] at hphi_le
  simpa [Real.exp_log ((hSol n).u_pos (hAssump.u0_pos n x) ht.1)] using
    Real.exp_le_exp.mpr ((le_div_iff₀' (hAssump.eps_pos n)).mpr hphi_le)

private lemma noDiff_pos_x_gt_tendsto {μ Qm QM ρ₀ : ℝ} {v₀lim φ₀lim : ℝ → ℝ}
    {εseq : ℕ → ℝ} {u₀seq v₀seq φ₀seq : ℕ → ℝ → ℝ} {useq vseq : ℕ → ℝ → ℝ → ℝ}
    (hAssump : IsNoDiffInitAssump μ Qm QM ρ₀ v₀lim φ₀lim εseq u₀seq v₀seq φ₀seq)
    (hSol : ∀ n, IsNoDiffSol (εseq n) μ (u₀seq n) (v₀seq n) (useq n) (vseq n))
    {x : ℝ} (hx : 0 < x) {t : ℝ} (htτ : noDiffJumpTime μ v₀lim φ₀lim x < t) :
    Tendsto (fun n ↦ vseq n t x) atTop (𝓝 (vBranchNegOf μ (v₀lim x))) := by
  have hμ := hAssump.mu_pos; have hv₀_gt := hAssump.mu_lt_v0lim hx
  have hv₀_pos : 0 < v₀lim x := hμ.trans hv₀_gt; have hφ₀_neg := hAssump.phi0lim_neg hx.ne'
  set τ := noDiffJumpTime μ v₀lim φ₀lim x
  have hτ_pos : 0 < τ := div_pos (neg_pos.mpr hφ₀_neg) (sub_pos.mpr hv₀_gt)
  have ht_pos : 0 < t := hτ_pos.trans htτ; set vneg := vBranchNegOf μ (v₀lim x)
  have hvneg_pos := vBranchNegOf_pos μ (v₀lim x)
  have hvneg_lt := vBranchNegOf_lt_mu hμ hv₀_pos hv₀_gt.ne'
  obtain ⟨C_int, _, hC_int⟩ := exists_uniform_integral_u_bound (μ := μ) (QM := QM) hμ
  let c₀ : ℝ := (t - τ) * (v₀lim x - μ) / 2; have hc₀ : 0 < c₀ := by positivity
  have hlin_open : ∃ δ₁ > 0, ∀ p : ℝ × ℝ, dist p (t, v₀lim x) < δ₁ →
      c₀ < φ₀lim x + p.1 * (p.2 - μ) := by
    have hval : φ₀lim x + t * (v₀lim x - μ) = 2 * c₀ := by
      have hne : v₀lim x - μ ≠ 0 := (sub_pos.mpr hv₀_gt).ne'
      dsimp [c₀, τ, noDiffJumpTime]; field_simp; ring
    have hc_lin : Continuous (fun p : ℝ × ℝ ↦ φ₀lim x + p.1 * (p.2 - μ)) := by fun_prop
    obtain ⟨δ₁, hδ₁, hmap⟩ :=
      Metric.continuousAt_iff.mp (hc_lin.continuousAt (x := (t, v₀lim x))) c₀ hc₀
    exact ⟨δ₁, hδ₁, fun p hp ↦ by
      have := abs_lt.mp (by simpa [Real.dist_eq, hval] using hmap hp); linarith⟩
  obtain ⟨δ₁, hδ₁, hmap⟩ := hlin_open
  rw [Metric.tendsto_nhds]; intro η₀ hη₀
  let η : ℝ := min (η₀ / 2) (min (vneg / 2) (min ((μ - vneg) / 2)
    (min ((v₀lim x - μ) / 2) (δ₁ / 2))))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))
  have hη1 : η ≤ η₀ / 2 := min_le_left _ _
  have hη2 : η ≤ vneg / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ (μ - vneg) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη4 : η ≤ (v₀lim x - μ) / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη5 : η ≤ δ₁ / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let δ₀ : ℝ := min (t / 2) (δ₁ / 2); have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  let s₀ : ℝ := t - δ₀
  have hs₀_pos : 0 < s₀ := by dsimp [s₀, δ₀]; linarith [min_le_left (t / 2) (δ₁ / 2)]
  have hs₀_lt : s₀ < t := by dsimp [s₀]; linarith
  have hlin_s₀ : c₀ < φ₀lim x + s₀ * (v₀lim x - η - μ) := by
    refine hmap (s₀, v₀lim x - η) ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hs1 : |s₀ - t| ≤ δ₁ / 2 := by
      dsimp [s₀]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ₀]; exact min_le_right _ _
    have hs2 : |v₀lim x - η - v₀lim x| ≤ δ₁ / 2 := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]; exact hη5
    exact (max_le hs1 hs2).trans_lt (by linarith)
  have hQ_eq := entropyQ_vBranchNegOf hμ hv₀_pos
  let κ₁ : ℝ := (entropyQ μ (v₀lim x) - max (entropyQ μ (vneg + η)) (entropyQ μ (v₀lim x - η))) / 2
  have hκ₁ : 0 < κ₁ := by
    have h1 : entropyQ μ (vneg + η) < entropyQ μ (v₀lim x) := by
      rw [← hQ_eq]; exact strictAntiOn_entropyQ μ ⟨hvneg_pos, hvneg_lt.le⟩
        ⟨by linarith, by linarith⟩ (by linarith)
    have h2 : entropyQ μ (v₀lim x - η) < entropyQ μ (v₀lim x) :=
      strictMonoOn_entropyQ hμ (by linarith : μ ≤ v₀lim x - η) hv₀_gt.le (by linarith)
    dsimp [κ₁]; linarith [max_lt h1 h2]
  have hQ_low : entropyQ μ (v₀lim x) < entropyQ μ (vneg - η) := by
    rw [← hQ_eq]
    exact strictAntiOn_entropyQ μ ⟨by linarith, by linarith⟩ ⟨hvneg_pos, hvneg_lt.le⟩ (by linarith)
  let A : ℝ := max 1 (QM - entropyQ μ μ)
  have hQtend := ((hasDerivAt_entropyQ μ hv₀_pos.ne').continuousAt.tendsto).comp
    (hAssump.tendsto_v0 hx.ne')
  have hQev2 : ∀ᶠ n in atTop, entropyQ μ (v₀seq n x) + εseq n * u₀seq n x <
      entropyQ μ (vneg - η) := by
    have hu1 : ∀ᶠ n in atTop, u₀seq n x ≤ 1 := by
      filter_upwards [(hAssump.tendsto_phi0 x).eventually (Iic_mem_nhds hφ₀_neg)] with n hn
      rw [hAssump.u0_eq_exp n x, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg hn (hAssump.eps_pos n).le
    exact (hQtend.add (squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (hAssump.eps_pos n).le
      (hAssump.u0_pos n x).le) (by filter_upwards [hu1] with n hn; nlinarith [hAssump.eps_pos n])
      (tendsto_nhds_of_tendsto_nhdsWithin hAssump.tendsto_eps))).eventually
      (Iio_mem_nhds (by simpa using hQ_low))
  filter_upwards [hQtend.eventually (Ici_mem_nhds (by linarith : entropyQ μ (v₀lim x) - κ₁ < _)),
    hQev2, ((hAssump.tendsto_phi0 x).add_const (s₀ * (v₀lim x - η - μ))).eventually
      (Ici_mem_nhds (by linarith : c₀ / 2 < _)),
    (tendsto_mul_log_div_atTop hAssump.tendsto_eps (by positivity : 0 < A)).eventually
      (Iio_mem_nhds (by positivity : 0 < c₀ / 2)),
    ((tendsto_nhds_of_tendsto_nhdsWithin hAssump.tendsto_eps).const_mul C_int).eventually
      (Iio_mem_nhds (by rw [mul_zero]; positivity : C_int * 0 < δ₀ * κ₁))] with
      n hQ1 hQ2 hφ1 hlog1 hε1
  have hs₀_lt_mid : vseq n s₀ x < v₀lim x - η := by
    by_contra hge; rw [not_lt] at hge
    have hint : s₀ * (v₀lim x - η - μ) ≤ ∫ s in (0 : ℝ)..s₀, (vseq n s x - μ) := by
      have hc : ∫ _ in (0 : ℝ)..s₀, (v₀lim x - η - μ) = s₀ * (v₀lim x - η - μ) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hs₀_pos.le intervalIntegrable_const
        (intervalIntegrable_of_continuousOn_Icc hs₀_pos.le
          ((continuousOn_v_Icc (hSol n) x).sub continuousOn_const))
        fun s hs ↦ by
          have hge_s := (hSol n).v_antitoneOn (hAssump.u0_pos n x).le
            (hAssump.v0_pos n x).le hs.1 hs₀_pos.le hs.2
          dsimp only at hge_s; linarith
    have hcon := (hSol n).entropyQ_conserved (hAssump.eps_pos n).ne' (hAssump.v0_pos n x) hs₀_pos.le
    have hQmin := entropyQ_min_le hμ ((hSol n).v_pos (hAssump.v0_pos n x) hs₀_pos.le)
    have hule : useq n s₀ x ≤ A / εseq n := (le_div_iff₀' (hAssump.eps_pos n)).mpr
      (le_trans (by linarith [hAssump.entropyQ_add_le n x]) (le_max_right 1 _))
    have hphi := mul_le_mul_of_nonneg_left
      (Real.log_le_log ((hSol n).u_pos (hAssump.u0_pos n x) hs₀_pos.le) hule) (hAssump.eps_pos n).le
    rw [← noDiffPhi_def,
      (hSol n).noDiffPhi_eq (hAssump.eps_pos n).ne' (hAssump.u0_pos n x) hs₀_pos.le,
      hAssump.u0_eq_exp n x, Real.log_exp, mul_div_cancel₀ _ (hAssump.eps_pos n).ne'] at hphi
    linarith
  have ht_le_hi : vseq n t x ≤ vneg + η := by
    by_contra hgt; rw [not_le] at hgt
    have hall : ∀ s ∈ Icc s₀ t, κ₁ / εseq n ≤ useq n s x := fun s hs ↦ by
      have hs0 := hs₀_pos.le.trans hs.1
      have ha1 : vseq n t x ≤ vseq n s x := (hSol n).v_antitoneOn (hAssump.u0_pos n x).le
        (hAssump.v0_pos n x).le hs0 ht_pos.le hs.2
      have ha2 : vseq n s x ≤ vseq n s₀ x := (hSol n).v_antitoneOn (hAssump.u0_pos n x).le
        (hAssump.v0_pos n x).le hs₀_pos.le hs0 hs.1
      have hQ_le : entropyQ μ (vseq n s x) ≤
          max (entropyQ μ (vneg + η)) (entropyQ μ (v₀lim x - η)) := by
        rcases le_total (vseq n s x) μ with hle | hge
        · exact ((strictAntiOn_entropyQ μ).antitoneOn ⟨by linarith, by linarith⟩
            ⟨by linarith, hle⟩ (by linarith)).trans (le_max_left _ _)
        · exact ((strictMonoOn_entropyQ hμ).monotoneOn (show μ ≤ vseq n s x from hge)
            (show μ ≤ v₀lim x - η by linarith)
            (ha2.trans hs₀_lt_mid.le)).trans (le_max_right _ _)
      have hcon := (hSol n).entropyQ_conserved (hAssump.eps_pos n).ne' (hAssump.v0_pos n x) hs0
      have hu_ge : κ₁ ≤ εseq n * useq n s x := by
        have hle_max : max (entropyQ μ (vneg + η)) (entropyQ μ (v₀lim x - η)) =
            entropyQ μ (v₀lim x) - 2 * κ₁ := by dsimp [κ₁]; ring
        have hQ0 : entropyQ μ (v₀lim x) - κ₁ ≤ entropyQ μ (v₀seq n x) := hQ1
        linarith [mul_nonneg (hAssump.eps_pos n).le (hAssump.u0_pos n x).le]
      exact (div_le_iff₀' (hAssump.eps_pos n)).mpr hu_ge
    have hint_lo : δ₀ * (κ₁ / εseq n) ≤ ∫ s in (0 : ℝ)..t, useq n s x :=
      (show δ₀ * (κ₁ / εseq n) = ∫ _ in s₀..t, (κ₁ / εseq n) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [s₀]; ring).trans_le
        ((intervalIntegral.integral_mono_on hs₀_lt.le intervalIntegrable_const
          (intervalIntegrable_of_continuousOn_Icc hs₀_lt.le
            ((continuousOn_u_Icc (hSol n) x).mono (Icc_subset_Icc_left hs₀_pos.le))) hall).trans
          (intervalIntegral.integral_mono_interval hs₀_pos.le hs₀_lt.le le_rfl
            (by rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
                exact ae_of_all _ fun s hs ↦ (hSol n).u_nonneg (hAssump.u0_pos n x).le hs.1.le)
            (intervalIntegrable_of_continuousOn_Icc ht_pos.le (continuousOn_u_Icc (hSol n) x))))
    have hmul := mul_le_mul_of_nonneg_right (hint_lo.trans (hC_int (hAssump.eps_pos n) (hSol n)
      (hAssump.u0_pos n x) (hAssump.v0_pos n x) (hAssump.entropyQ_add_le n x) ht_pos.le))
      (hAssump.eps_pos n).le
    have hne : εseq n ≠ 0 := (hAssump.eps_pos n).ne'
    have hbad : δ₀ * κ₁ ≤ C_int * εseq n := by
      calc δ₀ * κ₁ = (δ₀ * (κ₁ / εseq n)) * εseq n := by field_simp
        _ ≤ C_int * εseq n := hmul
    linarith
  have ht_ge_lo : vneg - η ≤ vseq n t x := by
    by_contra hlt; rw [not_le] at hlt
    have hvpos := (hSol n).v_pos (hAssump.v0_pos n x) ht_pos.le
    have hle1 : vneg - η ∈ Ioc 0 μ := ⟨by linarith, by linarith⟩
    have hle2 : vseq n t x ∈ Ioc 0 μ := ⟨hvpos, by linarith⟩
    have hQ_ge : entropyQ μ (vneg - η) ≤ entropyQ μ (vseq n t x) :=
      (strictAntiOn_entropyQ μ).antitoneOn hle2 hle1 hlt.le
    have hcon := (hSol n).entropyQ_conserved (hAssump.eps_pos n).ne' (hAssump.v0_pos n x) ht_pos.le
    linarith [mul_nonneg (hAssump.eps_pos n).le
      ((hSol n).u_nonneg (hAssump.u0_pos n x).le ht_pos.le)]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma noDiff_pos_x_integral_mul_tendsto {μ Qm QM ρ₀ : ℝ} {v₀lim φ₀lim : ℝ → ℝ}
    {εseq : ℕ → ℝ} {u₀seq v₀seq φ₀seq : ℕ → ℝ → ℝ} {useq vseq : ℕ → ℝ → ℝ → ℝ}
    (hAssump : IsNoDiffInitAssump μ Qm QM ρ₀ v₀lim φ₀lim εseq u₀seq v₀seq φ₀seq)
    (hSol : ∀ n, IsNoDiffSol (εseq n) μ (u₀seq n) (v₀seq n) (useq n) (vseq n))
    {x : ℝ} (hx : 0 < x) {R : ℝ} (hτR : noDiffJumpTime μ v₀lim φ₀lim x < R)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..R, useq n t x * g t) atTop
      (𝓝 ((Real.log (v₀lim x) - Real.log (vBranchNegOf μ (v₀lim x))) *
        g (noDiffJumpTime μ v₀lim φ₀lim x))) := by
  have hμ := hAssump.mu_pos; have hv₀_gt := hAssump.mu_lt_v0lim hx
  have hv₀_pos : 0 < v₀lim x := hμ.trans hv₀_gt; set τ := noDiffJumpTime μ v₀lim φ₀lim x
  have hτ_pos : 0 < τ := div_pos (neg_pos.mpr (hAssump.phi0lim_neg hx.ne')) (sub_pos.mpr hv₀_gt)
  set vneg := vBranchNegOf μ (v₀lim x); have hvneg_pos := vBranchNegOf_pos μ (v₀lim x)
  obtain ⟨C_int, _, hC_int⟩ := exists_uniform_integral_u_bound (μ := μ) (QM := QM) hμ
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).bddAbove_image hg.abs.continuousOn
  let M_g : ℝ := max 1 M₀
  have hM_g : ∀ t ∈ Icc 0 R, |g t| ≤ M_g := fun t ht ↦
    (hM₀ (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ₀, hδ₀, hg_δ⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := τ))
    (η / (4 * (C_int + 1))) (by positivity)
  let δ : ℝ := min (δ₀ / 2) (min (τ / 2) ((R - τ) / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let t₁ : ℝ := τ - δ; let t₂ : ℝ := τ + δ
  have hδ_le1 : δ ≤ τ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le2 : δ ≤ (R - τ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith
  have ht₁_lt_τ : t₁ < τ := by dsimp [t₁]; linarith
  have hτ_lt_t₂ : τ < t₂ := by dsimp [t₂]; linarith
  have ht₂_lt_R : t₂ < R := by dsimp [t₂]; linarith
  have ht₁R : t₁ ≤ R := ht₁_lt_τ.le.trans (hτ_lt_t₂.le.trans ht₂_lt_R.le)
  have hint_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ∀ n,
      ∫ t in a..b, useq n t x = Real.log (vseq n a x) - Real.log (vseq n b x) :=
    fun {a b} ha hab n ↦ by
      have huc := continuousOn_u_Icc (hSol n) x (T := b)
      rw [← intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_continuousOn_Icc (ha.trans hab) huc)
        (intervalIntegrable_of_continuousOn_Icc ha (huc.mono (Icc_subset_Icc_right hab))),
        (hSol n).integral_u_eq_log_sub_log (hAssump.v0_pos n x) (ha.trans hab),
        (hSol n).integral_u_eq_log_sub_log (hAssump.v0_pos n x) ha]; ring
  have hlog_t₁ := (Real.continuousAt_log hv₀_pos.ne').tendsto.comp
    ((noDiff_pos_x_lt_tendsto hAssump hSol hx ht₁_pos.le ht₁_lt_τ).1.tendsto_at
      ⟨ht₁_pos.le, le_rfl⟩)
  have hlog_t₂ := (Real.continuousAt_log hvneg_pos.ne').tendsto.comp
    (noDiff_pos_x_gt_tendsto hAssump hSol hx hτ_lt_t₂)
  have hlog_R := (Real.continuousAt_log hvneg_pos.ne').tendsto.comp
    (noDiff_pos_x_gt_tendsto hAssump hSol hx hτR)
  have hint2_tend : Tendsto (fun n ↦ ∫ t in t₂..R, useq n t x) atTop (𝓝 0) := by
    simpa [hint_sub (hτ_pos.trans hτ_lt_t₂).le ht₂_lt_R.le] using hlog_t₂.sub hlog_R
  have hmid_mul : Tendsto (fun n ↦ (∫ t in t₁..t₂, useq n t x) * g τ -
      (Real.log (v₀lim x) - Real.log vneg) * g τ) atTop (𝓝 0) := by
    have hm : Tendsto (fun n ↦ ∫ t in t₁..t₂, useq n t x) atTop
        (𝓝 (Real.log (v₀lim x) - Real.log vneg)) := by
      simpa [hint_sub ht₁_pos.le (ht₁_lt_τ.trans hτ_lt_t₂).le] using hlog_t₁.sub hlog_t₂
    simpa using (hm.mul_const (g τ)).sub_const ((Real.log (v₀lim x) - Real.log vneg) * g τ)
  filter_upwards [((noDiff_pos_x_lt_tendsto hAssump hSol hx ht₁_pos.le ht₁_lt_τ).2.const_mul
      M_g).eventually (Iio_mem_nhds (by rw [mul_zero]; positivity : M_g * 0 < η / 4)),
    (hint2_tend.const_mul M_g).eventually
      (Iio_mem_nhds (by rw [mul_zero]; positivity : M_g * 0 < η / 4)),
    hmid_mul.eventually (ball_mem_nhds 0 (by positivity : 0 < η / 4))] with n hn1 hn2 hn_mid
  have huc := continuousOn_u_Icc (hSol n) x (T := R)
  have hug : ContinuousOn (fun t ↦ useq n t x * g t) (Icc 0 R) := huc.mul hg.continuousOn
  have hsplit : ∫ t in (0 : ℝ)..R, useq n t x * g t = (∫ t in (0 : ℝ)..t₁, useq n t x * g t) +
      (∫ t in t₁..t₂, useq n t x * g t) + (∫ t in t₂..R, useq n t x * g t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Icc ht₁_pos.le (hug.mono (Icc_subset_Icc_right ht₁R)))
      (intervalIntegrable_of_continuousOn_Icc (ht₁_lt_τ.trans (hτ_lt_t₂.trans ht₂_lt_R)).le
        (hug.mono (Icc_subset_Icc_left ht₁_pos.le))),
      ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Icc (ht₁_lt_τ.trans hτ_lt_t₂).le
        (hug.mono (Icc_subset_Icc ht₁_pos.le ht₂_lt_R.le)))
      (intervalIntegrable_of_continuousOn_Icc ht₂_lt_R.le
        (hug.mono (Icc_subset_Icc_left (hτ_pos.trans hτ_lt_t₂).le))), add_assoc]
  have hb1 : |∫ t in (0 : ℝ)..t₁, useq n t x * g t| < η / 4 :=
    (abs_integral_mul_le_mul_integral ht₁_pos.le (huc.mono (Icc_subset_Icc_right ht₁R))
      (hg.continuousOn.mono (Icc_subset_Icc_right ht₁R))
      (fun t ht ↦ (hSol n).u_nonneg (hAssump.u0_pos n x).le ht.1)
      (fun t ht ↦ hM_g t ⟨ht.1, ht.2.trans ht₁R⟩)).trans_lt hn1
  have hb2 : |∫ t in t₂..R, useq n t x * g t| < η / 4 :=
    (abs_integral_mul_le_mul_integral ht₂_lt_R.le
      (huc.mono (Icc_subset_Icc_left (hτ_pos.trans hτ_lt_t₂).le))
      (hg.continuousOn.mono (Icc_subset_Icc_left (hτ_pos.trans hτ_lt_t₂).le))
      (fun t ht ↦ (hSol n).u_nonneg (hAssump.u0_pos n x).le ((hτ_pos.trans hτ_lt_t₂).le.trans ht.1))
      (fun t ht ↦ hM_g t ⟨(hτ_pos.trans hτ_lt_t₂).le.trans ht.1, ht.2⟩)).trans_lt hn2
  have hb_err : |∫ t in t₁..t₂, useq n t x * (g t - g τ)| ≤ η / 4 := by
    have hb := abs_integral_mul_le_mul_integral (ht₁_lt_τ.trans hτ_lt_t₂).le
      (huc.mono (Icc_subset_Icc ht₁_pos.le ht₂_lt_R.le)) (hg.sub continuous_const).continuousOn
      (fun t ht ↦ (hSol n).u_nonneg (hAssump.u0_pos n x).le (ht₁_pos.le.trans ht.1))
      (fun t ht ↦ (hg_δ (by rw [Real.dist_eq, abs_lt]; constructor <;>
        linarith [ht.1, ht.2, min_le_left (δ₀ / 2) (min (τ / 2) ((R - τ) / 2))])).le)
    have hI_le : ∫ t in t₁..t₂, useq n t x ≤ C_int :=
      (intervalIntegral.integral_mono_interval ht₁_pos.le (ht₁_lt_τ.trans hτ_lt_t₂).le ht₂_lt_R.le
        (by rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
            exact ae_of_all _ fun s hs ↦ (hSol n).u_nonneg (hAssump.u0_pos n x).le hs.1.le)
        (intervalIntegrable_of_continuousOn_Icc (hτ_pos.trans hτR).le huc)).trans
        (hC_int (hAssump.eps_pos n) (hSol n) (hAssump.u0_pos n x) (hAssump.v0_pos n x)
          (hAssump.entropyQ_add_le n x) (hτ_pos.trans hτR).le)
    have hI_nn : 0 ≤ C_int := (intervalIntegral.integral_nonneg (ht₁_lt_τ.trans hτ_lt_t₂).le
      fun t ht ↦ (hSol n).u_nonneg (hAssump.u0_pos n x).le (ht₁_pos.le.trans ht.1)).trans hI_le
    exact hb.trans ((mul_le_mul_of_nonneg_left hI_le (by positivity)).trans
      (by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) four_pos]; nlinarith))
  have hmid_eq : (∫ t in t₁..t₂, useq n t x * g t) - (∫ t in t₁..t₂, useq n t x) * g τ =
      ∫ t in t₁..t₂, useq n t x * (g t - g τ) := by
    have h1 := intervalIntegrable_of_continuousOn_Icc (ht₁_lt_τ.trans hτ_lt_t₂).le
      (huc.mono (Icc_subset_Icc ht₁_pos.le ht₂_lt_R.le))
    rw [← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub (h1.mul_continuousOn hg.continuousOn) (h1.mul_const _)]
    congr 1; ext t; ring
  have hn_mid' : |(∫ t in t₁..t₂, useq n t x) * g τ - (Real.log (v₀lim x) - Real.log vneg) * g τ| <
      η / 4 := by simpa [Real.dist_eq] using hn_mid
  rw [Real.dist_eq, hsplit, show (∫ t in (0 : ℝ)..t₁, useq n t x * g t) +
      (∫ t in t₁..t₂, useq n t x * g t) + (∫ t in t₂..R, useq n t x * g t) -
      (Real.log (v₀lim x) - Real.log vneg) * g τ =
      ((∫ t in (0 : ℝ)..t₁, useq n t x * g t) + (∫ t in t₂..R, useq n t x * g t)) +
      (((∫ t in t₁..t₂, useq n t x) * g τ - (Real.log (v₀lim x) - Real.log vneg) * g τ) +
      ((∫ t in t₁..t₂, useq n t x * g t) - (∫ t in t₁..t₂, useq n t x) * g τ)) by ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans_lt
    (by rw [hmid_eq]; linarith)

private lemma noDiff_sol_ae_global {μ Qm QM ρ₀ : ℝ} {v₀lim φ₀lim : ℝ → ℝ}
    {εseq : ℕ → ℝ} {u₀seq v₀seq φ₀seq : ℕ → ℝ → ℝ} {useq vseq : ℕ → ℝ → ℝ → ℝ}
    (hAssump : IsNoDiffInitAssump μ Qm QM ρ₀ v₀lim φ₀lim εseq u₀seq v₀seq φ₀seq)
    (hSol : ∀ n, IsNoDiffSol (εseq n) μ (u₀seq n) (v₀seq n) (useq n) (vseq n)) (n : ℕ) :
    (∀ t ≥ 0, ∀ x, 0 ≤ useq n t x ∧ useq n t x ≤ (QM - entropyQ μ μ) / εseq n) ∧
    ∃ F : ℝ × ℝ → ℝ × ℝ, Measurable F ∧
      ∀ q ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ), (useq n q.1 q.2, vseq n q.1 q.2) = F q := by
  have hμ := hAssump.mu_pos; have hε := hAssump.eps_pos n
  let B := Classical.choose (exists_bound_of_entropyQTilde_le hμ QM)
  have hB_spec := Classical.choose_spec (exists_bound_of_entropyQTilde_le hμ QM)
  let M : ℝ := max (Real.exp B) ((QM - entropyQ μ μ) / εseq n) + 1
  have hLip := lipschitzWith_clampedNoDiffField (εseq n) μ (by positivity : 0 ≤ M)
  have hv_imp : ∀ x w, 0 < w → entropyQ μ w ≤ entropyQ μ (v₀seq n x) + εseq n * u₀seq n x →
      w ≤ Real.exp B := fun x w hw hQ ↦ by
    have hQ' : entropyQTilde μ (Real.log w) ≤ QM := by
      rw [← entropyQ_eq_entropyQTilde_log μ hw]; exact hQ.trans (hAssump.entropyQ_add_le n x)
    simpa [Real.exp_log hw] using Real.exp_le_exp.mpr (abs_le.mp (hB_spec.2 _ hQ')).2
  have hu0_le : ∀ x, u₀seq n x ≤ (QM - entropyQ μ μ) / εseq n := fun x ↦ by
    have hQmin0 : entropyQ μ μ ≤ entropyQ μ (v₀seq n x) := entropyQ_min_le hμ (hAssump.v0_pos n x)
    exact (le_div_iff₀' hε).mpr (by linarith [hAssump.entropyQ_add_le n x])
  have hSol' := isNoDiffSol_of_globalSolution_box hε hμ (by positivity : 0 ≤ M)
    (hAssump.u0_pos n) (hAssump.v0_pos n) (vM := fun _ ↦ Real.exp B)
    (uM := fun _ ↦ (QM - entropyQ μ μ) / εseq n)
    (fun _ ↦ by dsimp [M]; linarith [le_max_left (Real.exp B) ((QM - entropyQ μ μ) / εseq n)])
    (fun _ ↦ by dsimp [M]; linarith [le_max_right (Real.exp B) ((QM - entropyQ μ μ) / εseq n)])
    hv_imp (fun x ↦ div_le_div_of_nonneg_right
      (sub_le_sub_right (hAssump.entropyQ_add_le n x) _) hε.le)
    hu0_le (fun x ↦ hv_imp x _ (hAssump.v0_pos n x) (by linarith [mul_pos hε (hAssump.u0_pos n x)]))
  refine ⟨fun t ht x ↦ ⟨(hSol n).u_nonneg (hAssump.u0_pos n x).le ht, ?_⟩,
    fun q ↦ ODE.globalSolution (clampedNoDiffField (εseq n) μ M) hLip
      (u₀seq n q.2, v₀seq n q.2) q.1,
    ?_, fun q hq ↦ Prod.ext (eq_of_isNoDiffSol (hSol n) hSol' hq.1 q.2).1
      (eq_of_isNoDiffSol (hSol n) hSol' hq.1 q.2).2⟩
  · have hcon := (hSol n).entropyQ_conserved hε.ne' (hAssump.v0_pos n x) ht
    have hQmin := entropyQ_min_le hμ ((hSol n).v_pos (hAssump.v0_pos n x) ht)
    exact (le_div_iff₀' hε).mpr (by linarith [hAssump.entropyQ_add_le n x])
  · exact (ODE.continuous_globalSolution _ hLip).measurable.comp
      (measurable_fst.prodMk (((hAssump.measurable_u0 n).prodMk (hAssump.measurable_v0 n)).comp
        measurable_snd))

/-- Asymptotic convergence of diffusionless solutions (`\label{th:nodiff}`, repaired branch order):
under `\eqref{nd:as1}`--`\eqref{nd:as2}`, the diffusionless solutions converge as
$\varepsilon_n \to 0^+$:
1. For $x < 0$, $v_n(\cdot, x) \to v^0(x)$ uniformly on $[0, T]$ and $\int_0^T u_n(t, x)\,dt \to 0$.
2. For $x > 0$, $0 < \tau(x)$, $v^0_-(x) < \mu < v^0(x)$, $v_n(t, x) \to v^0(x)$ for
   $0 \le t < \tau(x)$, $v_n(t, x) \to v^0_-(x)$ for $t > \tau(x)$, and
   $u_n(\cdot, x)|_{[0, \infty)} \rightharpoonup (\ln v^0(x) - \ln v^0_-(x))\,\delta_{\tau(x)}$
   locally weak* on $\mathbb{R}$.
3. Globally on $[0, \infty) \times \mathbb{R}$, $v_n \to v$ strongly in $L^p_{\mathrm{loc}}$ for all
   $p \ge 1$ and $u_n\,dt\,dx \rightharpoonup (\ln v^0(x) - \ln v^0_-(x))\,\mathbf{1}_{x > 0}
   \delta(t - \tau(x))$ locally weak* on $\mathbb{R} \times \mathbb{R}$. -/
theorem noDiff_asymptotic_limit {μ Qm QM ρ₀ : ℝ} {v₀lim φ₀lim : ℝ → ℝ} {εseq : ℕ → ℝ}
    {u₀seq v₀seq φ₀seq : ℕ → ℝ → ℝ} {useq vseq : ℕ → ℝ → ℝ → ℝ}
    (hAssump : IsNoDiffInitAssump μ Qm QM ρ₀ v₀lim φ₀lim εseq u₀seq v₀seq φ₀seq)
    (hSol : ∀ n, IsNoDiffSol (εseq n) μ (u₀seq n) (v₀seq n) (useq n) (vseq n)) :
    (∀ x < 0, ∀ T > 0, TendstoUniformlyOn (fun n t ↦ vseq n t x) (fun _ ↦ v₀lim x) atTop (Icc 0 T) ∧
      Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, useq n t x) atTop (𝓝 0)) ∧
    (∀ x > 0, 0 < noDiffJumpTime μ v₀lim φ₀lim x ∧
      vBranchNegOf μ (v₀lim x) < μ ∧ μ < v₀lim x ∧
      (∀ t, 0 ≤ t → t < noDiffJumpTime μ v₀lim φ₀lim x →
        Tendsto (fun n ↦ vseq n t x) atTop (𝓝 (v₀lim x))) ∧
      (∀ t, noDiffJumpTime μ v₀lim φ₀lim x < t →
        Tendsto (fun n ↦ vseq n t x) atTop (𝓝 (vBranchNegOf μ (v₀lim x)))) ∧
      TendstoLocalWeak (fun n ↦ (densityMeasure (fun t ↦ useq n t x)).restrict (Ici 0))
        (jumpDirac1D (Real.log (v₀lim x) - Real.log (vBranchNegOf μ (v₀lim x)))
          (noDiffJumpTime μ v₀lim φ₀lim x))) ∧
    (∀ p : ℝ, 1 ≤ p → ∀ T > 0, ∀ R > 0,
      Tendsto (fun n ↦ ∫ q in Ioo 0 T ×ˢ Ioo (-R) R,
        |vseq n q.1 q.2 - noDiffLimitV μ v₀lim φ₀lim q.1 q.2| ^ p) atTop (𝓝 0)) ∧
    TendstoLocalWeak
      (fun n ↦ (volume.restrict (Ici 0 ×ˢ univ)).withDensity
        (fun q ↦ ENNReal.ofReal (useq n q.1 q.2)))
      (jumpFrontMeasure (fun x ↦ Real.log (v₀lim x) - Real.log (vBranchNegOf μ (v₀lim x)))
        (noDiffJumpTime μ v₀lim φ₀lim) (Ioi 0)) := by
  have hμ := hAssump.mu_pos
  obtain ⟨vm, vM, hvm_pos, _, hbd⟩ := exists_uniform_bounds_of_entropyQ_le (μ := μ) (QM := QM) hμ
  obtain ⟨C_int, _, hC_int⟩ := exists_uniform_integral_u_bound (μ := μ) (QM := QM) hμ
  have hPart1 : ∀ x < 0, ∀ T > 0,
      TendstoUniformlyOn (fun n t ↦ vseq n t x) (fun _ ↦ v₀lim x) atTop (Icc 0 T) ∧
      Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, useq n t x) atTop (𝓝 0) :=
    fun x hx T hT ↦ noDiff_neg_x_convergence hAssump hSol hx hT.le
  have hPart2 : ∀ x > 0, 0 < noDiffJumpTime μ v₀lim φ₀lim x ∧
      vBranchNegOf μ (v₀lim x) < μ ∧ μ < v₀lim x ∧
      (∀ t, 0 ≤ t → t < noDiffJumpTime μ v₀lim φ₀lim x →
        Tendsto (fun n ↦ vseq n t x) atTop (𝓝 (v₀lim x))) ∧
      (∀ t, noDiffJumpTime μ v₀lim φ₀lim x < t →
        Tendsto (fun n ↦ vseq n t x) atTop (𝓝 (vBranchNegOf μ (v₀lim x)))) ∧
      TendstoLocalWeak (fun n ↦ (densityMeasure (fun t ↦ useq n t x)).restrict (Ici 0))
        (jumpDirac1D (Real.log (v₀lim x) - Real.log (vBranchNegOf μ (v₀lim x)))
          (noDiffJumpTime μ v₀lim φ₀lim x)) := by
    intro x hx; have hsys := noDiff_limit_system hAssump hx
    refine ⟨hsys.1, hsys.2.2.1, hsys.2.2.2.1, fun t ht0 htτ ↦
      (noDiff_pos_x_lt_tendsto hAssump hSol hx ht0 htτ).1.tendsto_at ⟨ht0, le_rfl⟩,
      fun t htτ ↦ noDiff_pos_x_gt_tendsto hAssump hSol hx htτ, ?_⟩
    rw [tendstoLocalWeak_iff]; intro g hgc _ hgs
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hgs
    let R : ℝ := max (noDiffJumpTime μ v₀lim φ₀lim x + 1) (R₀ + 1)
    have hτR : noDiffJumpTime μ v₀lim φ₀lim x < R := by
      dsimp [R]; linarith [le_max_left (noDiffJumpTime μ v₀lim φ₀lim x + 1) (R₀ + 1)]
    have hR0 : 0 ≤ R := (hsys.1.trans hτR).le
    have hg_zero : ∀ t, R ≤ t → g t = 0 := fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hb := mem_closedBall.mp (hR₀ hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hR0.trans ht)] at hb
      linarith [le_max_right (noDiffJumpTime μ v₀lim φ₀lim x + 1) (R₀ + 1)]
    have hlhs : ∀ n, ∫ t, g t ∂((densityMeasure (fun t ↦ useq n t x)).restrict (Ici 0)) =
        ∫ t in (0 : ℝ)..R, useq n t x * g t := fun n ↦ by
      have hu_cont : ContinuousOn (fun t ↦ useq n t x) (Ici 0) :=
        fun t ht ↦ ((hSol n).hasDerivWithinAt_u x ht).continuousWithinAt
      rw [densityMeasure_def, restrict_withDensity measurableSet_Ici,
        integral_withDensity_eq_integral_toReal_smul₀
          (hu_cont.aemeasurable measurableSet_Ici).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
          rw [ENNReal.toReal_ofReal ((hSol n).u_nonneg (hAssump.u0_pos n x).le ht), smul_eq_mul]]
      have hIci_eq : Ici (0 : ℝ) = Icc 0 R ∪ Ioi R := by
        ext t; simp only [mem_Ici, mem_union, mem_Icc, mem_Ioi]
        exact ⟨fun h ↦ (le_or_gt t R).imp (fun h' ↦ ⟨h, h'⟩) id,
          fun h ↦ h.elim (·.1) (hR0.trans ·.le)⟩
      have hi1 : IntegrableOn (fun t ↦ useq n t x * g t) (Icc 0 R) volume :=
        ((continuousOn_u_Icc (hSol n) x).mul hgc.continuousOn).integrableOn_Icc
      have hi2 : IntegrableOn (fun t ↦ useq n t x * g t) (Ioi R) volume :=
        integrableOn_zero.congr_fun (fun t ht ↦ by simp [hg_zero t ht.le]) measurableSet_Ioi
      have hi2_zero : ∫ t in Ioi R, useq n t x * g t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [hg_zero t ht.le]
      rw [hIci_eq, setIntegral_union (Set.disjoint_left.mpr fun t (h1 : t ∈ Icc 0 R)
        (h2 : t ∈ Ioi R) ↦ not_lt.mpr h1.2 h2) measurableSet_Ioi hi1 hi2, hi2_zero, add_zero,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR0]
    have hrhs : ∫ t, g t ∂jumpDirac1D (Real.log (v₀lim x) - Real.log (vBranchNegOf μ (v₀lim x)))
        (noDiffJumpTime μ v₀lim φ₀lim x) =
        (Real.log (v₀lim x) - Real.log (vBranchNegOf μ (v₀lim x))) *
          g (noDiffJumpTime μ v₀lim φ₀lim x) :=
      integral_jumpDirac1D (sub_nonneg.mpr (Real.log_le_log (vBranchNegOf_pos _ _)
        (hsys.2.2.1.trans hsys.2.2.2.1).le)) _ g
    simpa only [hlhs, hrhs] using noDiff_pos_x_integral_mul_tendsto hAssump hSol hx hτR hgc
  have hv₀lim_bd : ∀ x ≠ 0, vm ≤ v₀lim x ∧ v₀lim x ≤ vM := fun x hx ↦
    ⟨ge_of_tendsto (hAssump.tendsto_v0 hx) (Eventually.of_forall fun n ↦ by
      have h0 := hbd (hAssump.eps_pos n) (hSol n) (hAssump.u0_pos n x) (hAssump.v0_pos n x)
        (hAssump.entropyQ_add_le n x) (t := 0) le_rfl; rw [(hSol n).v_zero x] at h0; exact h0.1),
    le_of_tendsto (hAssump.tendsto_v0 hx) (Eventually.of_forall fun n ↦ by
      have h0 := hbd (hAssump.eps_pos n) (hSol n) (hAssump.u0_pos n x) (hAssump.v0_pos n x)
        (hAssump.entropyQ_add_le n x) (t := 0) le_rfl; rw [(hSol n).v_zero x] at h0; exact h0.2)⟩
  have hPart3 : ∀ p : ℝ, 1 ≤ p → ∀ T > 0, ∀ R > 0,
      Tendsto (fun n ↦ ∫ q in Ioo 0 T ×ˢ Ioo (-R) R,
        |vseq n q.1 q.2 - noDiffLimitV μ v₀lim φ₀lim q.1 q.2| ^ p) atTop (𝓝 0) := by
    intro p hp T hT R hR; let S : Set (ℝ × ℝ) := Ioo 0 T ×ˢ Ioo (-R) R
    have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
    have hS_fin : volume S < ∞ := ((isBounded_Ioo 0 T).prod (isBounded_Ioo (-R) R)).measure_lt_top
    have hE₁ : volume ({q : ℝ × ℝ | q.2 = 0}) = 0 := by
      rw [Measure.volume_eq_prod,
        Measure.prod_apply (measurableSet_eq_fun measurable_snd measurable_const)]
      simp [measure_singleton]
    have hE₂ : volume ({q : ℝ × ℝ | q.1 = noDiffJumpTime μ v₀lim φ₀lim q.2}) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm
        (s := {q : ℝ × ℝ | q.1 = noDiffJumpTime μ v₀lim φ₀lim q.2})
        (measurableSet_eq_fun measurable_fst ((measurable_noDiffJumpTime (μ := μ)
          hAssump.measurable_v0lim hAssump.continuous_phi0lim.measurable).comp measurable_snd))]
      simp [measure_singleton]
    have hF_meas : ∀ n, AEStronglyMeasurable
        (fun q ↦ |vseq n q.1 q.2 - noDiffLimitV μ v₀lim φ₀lim q.1 q.2| ^ p) (volume.restrict S) :=
      fun n ↦ by
        obtain ⟨_, F, hFm, hFeq⟩ := noDiff_sol_ae_global hAssump hSol n
        have hm : Measurable (fun q ↦ |(F q).2 - noDiffLimitV μ v₀lim φ₀lim q.1 q.2| ^ p) :=
          (continuous_abs.measurable.comp (hFm.snd.sub (measurable_noDiffLimitV
            hAssump.measurable_v0lim hAssump.continuous_phi0lim.measurable))).pow_const p
        refine hm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem hS_meas fun q hq ↦ ?_)
        dsimp only; rw [(congrArg Prod.snd (hFeq q ⟨hq.1.1.le, trivial⟩)).symm]
    have hbound : ∀ n, ∀ᵐ q ∂(volume.restrict S),
        ‖|vseq n q.1 q.2 - noDiffLimitV μ v₀lim φ₀lim q.1 q.2| ^ p‖ ≤ (vM + max vM μ) ^ p :=
      fun n ↦ ae_restrict_of_forall_mem hS_meas fun q hq ↦ by
        have hv1 := hbd (hAssump.eps_pos n) (hSol n) (hAssump.u0_pos n q.2) (hAssump.v0_pos n q.2)
          (hAssump.entropyQ_add_le n q.2) hq.1.1.le
        have hv2 : |noDiffLimitV μ v₀lim φ₀lim q.1 q.2| ≤ max vM μ := by
          rw [noDiffLimitV_def]; split_ifs with hx1 hx2
          · exact (abs_of_nonneg (hvm_pos.le.trans (hv₀lim_bd q.2 hx1.ne).1)).symm ▸
              (hv₀lim_bd q.2 hx1.ne).2.trans (le_max_left _ _)
          · exact (abs_of_nonneg (hvm_pos.le.trans (hv₀lim_bd q.2 hx2.ne').1)).symm ▸
              (hv₀lim_bd q.2 hx2.ne').2.trans (le_max_left _ _)
          · exact (abs_of_nonneg (vBranchNegOf_pos _ _).le).symm ▸
              (vBranchNegOf_le_mu hμ (v₀lim q.2)).trans (le_max_right _ _)
          · exact (abs_of_pos hμ).symm ▸ le_max_right _ _
        have hsub : |vseq n q.1 q.2 - noDiffLimitV μ v₀lim φ₀lim q.1 q.2| ≤ vM + max vM μ :=
          (abs_sub _ _).trans (add_le_add ((abs_of_nonneg
            ((hSol n).v_nonneg (hAssump.v0_pos n q.2).le hq.1.1.le)).symm ▸ hv1.2) hv2)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
        exact Real.rpow_le_rpow (abs_nonneg _) hsub (by linarith)
    have hlim_ae : ∀ᵐ q ∂(volume.restrict S), Tendsto
        (fun n ↦ |vseq n q.1 q.2 - noDiffLimitV μ v₀lim φ₀lim q.1 q.2| ^ p) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem hS_meas,
        ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hE₁),
        ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr hE₂)] with q hqS hqx0 hqtτ
      have hvt : Tendsto (fun n ↦ vseq n q.1 q.2) atTop
          (𝓝 (noDiffLimitV μ v₀lim φ₀lim q.1 q.2)) := by
        rcases lt_or_gt_of_ne hqx0 with hxn | hxp
        · simp only [noDiffLimitV_def, hxn, ↓reduceIte]
          exact (hPart1 q.2 hxn T hT).1.tendsto_at ⟨hqS.1.1.le, hqS.1.2.le⟩
        · rcases lt_or_gt_of_ne hqtτ with hlt | hgt
          · simp only [noDiffLimitV_def, hxp.not_gt, hxp, hlt, ↓reduceIte]
            exact (hPart2 q.2 hxp).2.2.2.1 q.1 hqS.1.1.le hlt
          · simp only [noDiffLimitV_def, hxp.not_gt, hxp, hgt.not_gt, ↓reduceIte]
            exact (hPart2 q.2 hxp).2.2.2.2.1 q.1 hgt
      simpa [Real.zero_rpow (by linarith : p ≠ 0)] using
        ((hvt.sub_const (noDiffLimitV μ v₀lim φ₀lim q.1 q.2)).abs.rpow_const
          (Or.inr (by linarith : 0 ≤ p)))
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (vM + max vM μ) ^ p) hF_meas
      (integrableOn_const (hs := hS_fin.ne)) hbound hlim_ae
  refine ⟨hPart1, hPart2, hPart3, ?_⟩
  rw [tendstoLocalWeak_iff]; intro g hgc hgb hgs
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hgb
  let M_g : ℝ := max 1 M₀
  have hM_g : ∀ q, |g q| ≤ M_g := fun q ↦
    (by simpa [Real.dist_eq] using hM₀ (mem_range_self q) : |g q| ≤ M₀).trans (le_max_right _ _)
  obtain ⟨R₀₀, hR₀₀⟩ := isBounded_iff_subset_closedBall ((0 : ℝ), (0 : ℝ)) |>.mp hgs
  let R₀ : ℝ := max 1 R₀₀; let R : ℝ := R₀ + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [le_max_left 1 R₀₀]
  have hR_pos : 0 < R := by linarith
  have hg_out : ∀ t x, R₀ < |t| ∨ R₀ < |x| → g (t, x) = 0 := fun t x hgt ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hd := mem_closedBall.mp (hR₀₀ hm)
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hd
      rcases hgt with h1 | h2 <;>
        linarith [le_max_left |t| |x|, le_max_right |t| |x|, le_max_right 1 R₀₀]
  let amp : ℝ → ℝ := fun x ↦ Real.log (v₀lim x) - Real.log (vBranchNegOf μ (v₀lim x))
  have hamp_nn : ∀ x, 0 ≤ amp x := fun x ↦ by
    dsimp [amp]; rw [vBranchNegOf_def, Real.log_exp]
    rcases le_or_gt (Real.log (v₀lim x)) (Real.log μ) with hle | hlt
    · rw [branchNegOf_eq_self hμ hle, sub_self]
    · exact sub_nonneg.mpr ((branchNegOf_le_log μ _).trans hlt.le)
  have hamp_meas : Measurable amp := (hAssump.measurable_v0lim.log).sub
    (((measurable_vBranchNegOf μ).comp hAssump.measurable_v0lim).log)
  have hτ_meas : Measurable (noDiffJumpTime μ v₀lim φ₀lim) :=
    measurable_noDiffJumpTime hAssump.measurable_v0lim hAssump.continuous_phi0lim.measurable
  let D : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc (-R) R
  have hD_meas : MeasurableSet D := measurableSet_Icc.prod measurableSet_Icc
  have hD_fin : volume D < ∞ := ((isBounded_Icc 0 R).prod (isBounded_Icc (-R) R)).measure_lt_top
  have hD_prop : ∀ n, Integrable (fun q : ℝ × ℝ ↦ useq n q.1 q.2 * g q)
      ((volume.restrict (Icc 0 R)).prod (volume.restrict (Icc (-R) R))) ∧
      ∫ q, g q ∂((volume.restrict (Ici 0 ×ˢ univ)).withDensity
        (fun q ↦ ENNReal.ofReal (useq n q.1 q.2))) =
        ∫ x in Icc (-R) R, ∫ t in (0 : ℝ)..R, useq n t x * g (t, x) := fun n ↦ by
    obtain ⟨hub, F, hFm, hFeq⟩ := noDiff_sol_ae_global hAssump hSol n
    let fn : ℝ × ℝ → ℝ := fun q ↦ if 0 ≤ q.1 then useq n q.1 q.2 * g q else 0
    have hD_sub : D ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := fun _ hq ↦ ⟨hq.1.1, trivial⟩
    have hiF : IntegrableOn (fun q ↦ (F q).1 * g q) D volume :=
      (integrableOn_const (C := ((QM - entropyQ μ μ) / εseq n) * M_g) (hs := hD_fin.ne)).mono'
        (hFm.fst.mul hgc.measurable).aestronglyMeasurable
        (ae_restrict_of_forall_mem hD_meas fun q hq ↦ by
          rw [← congrArg Prod.fst (hFeq q (hD_sub hq)), Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (hub q.1 hq.1.1 q.2).1]
          exact mul_le_mul (hub q.1 hq.1.1 q.2).2 (hM_g q) (abs_nonneg _)
            (div_nonneg (sub_nonneg.mpr ((entropyQ_min_le hμ (hAssump.v0_pos n q.2)).trans
              (by linarith [hAssump.entropyQ_add_le n q.2,
                mul_pos (hAssump.eps_pos n) (hAssump.u0_pos n q.2)]))) (hAssump.eps_pos n).le))
    have hiD : IntegrableOn (fun q ↦ useq n q.1 q.2 * g q) D volume := hiF.congr_fun
      (fun q hq ↦ show (F q).1 * g q = useq n q.1 q.2 * g q by
        rw [(congrArg Prod.fst (hFeq q (hD_sub hq))).symm]) hD_meas
    have hprod_eq : (volume.restrict (Icc (0 : ℝ) R)).prod (volume.restrict (Icc (-R) R)) =
        volume.restrict D := by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hprod : Integrable (fun q : ℝ × ℝ ↦ useq n q.1 q.2 * g q)
        ((volume.restrict (Icc 0 R)).prod (volume.restrict (Icc (-R) R))) := hprod_eq ▸ hiD
    refine ⟨hprod, ?_⟩
    have hae_m : AEMeasurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (useq n q.1 q.2))
        (volume.restrict (Ici 0 ×ˢ univ)) :=
      (hFm.fst.ennreal_ofReal).aemeasurable.congr (ae_restrict_of_forall_mem
        (measurableSet_Ici.prod MeasurableSet.univ) fun q hq ↦
        congrArg (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1) (hFeq q hq) |>.symm)
    rw [integral_withDensity_eq_integral_toReal_smul₀ hae_m
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      setIntegral_congr_fun (measurableSet_Ici.prod MeasurableSet.univ) (g := fn) fun q hq ↦ by
        rw [ENNReal.toReal_ofReal (hub q.1 hq.1 q.2).1, smul_eq_mul]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hq.1 h).symm]
    have h1 : ∫ q in Ici (0 : ℝ) ×ˢ (univ : Set ℝ), fn q = ∫ q, fn q :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ by
        simp [fn, show ¬(0 ≤ q.1) from fun h ↦ hq ⟨h, trivial⟩]
    have h2 : ∫ q in D, fn q = ∫ q, fn q := setIntegral_eq_integral_of_forall_compl_eq_zero
      fun q hq ↦ by
        by_cases hq0 : 0 ≤ q.1
        · have hgt : R₀ < |q.1| ∨ R₀ < |q.2| := by
            by_contra hle; push Not at hle
            have h1' : q.1 ≤ R := (le_abs_self q.1).trans (hle.1.trans (by dsimp [R]; linarith))
            exact hq ⟨⟨hq0, h1'⟩, ⟨by linarith [neg_abs_le q.2], by linarith [le_abs_self q.2]⟩⟩
          simp [fn, hq0, hg_out q.1 q.2 hgt]
        · simp [fn, hq0]
    rw [h1, ← h2, setIntegral_congr_fun hD_meas (g := fun q ↦ useq n q.1 q.2 * g q) fun q hq ↦ by
      simp [fn, hq.1.1]]
    change ∫ q, useq n q.1 q.2 * g q ∂(volume.restrict D) = _
    rw [← hprod_eq, integral_prod_symm _ hprod]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR_pos.le]
  have hFn_meas : ∀ n, AEStronglyMeasurable (fun x ↦ ∫ t in (0 : ℝ)..R, useq n t x * g (t, x))
      (volume.restrict (Icc (-R) R)) := fun n ↦
    (hD_prop n).1.integral_prod_right.aestronglyMeasurable.congr (ae_of_all _ fun x ↦
      show (∫ t in Icc 0 R, useq n t x * g (t, x)) = ∫ t in (0 : ℝ)..R, useq n t x * g (t, x) by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR_pos.le])
  have hFn_bd : ∀ n, ∀ᵐ x ∂(volume.restrict (Icc (-R) R)),
      ‖∫ t in (0 : ℝ)..R, useq n t x * g (t, x)‖ ≤ M_g * C_int := fun n ↦
    ae_restrict_of_forall_mem measurableSet_Icc fun x _ ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_integral_mul_le_mul_integral hR_pos.le (continuousOn_u_Icc (hSol n) x)
        (hgc.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun t ht ↦ (hSol n).u_nonneg (hAssump.u0_pos n x).le ht.1) (fun t _ ↦ hM_g (t, x))).trans
        (mul_le_mul_of_nonneg_left (hC_int (hAssump.eps_pos n) (hSol n) (hAssump.u0_pos n x)
          (hAssump.v0_pos n x) (hAssump.entropyQ_add_le n x) hR_pos.le) (by positivity))
  have hFn_lim : ∀ᵐ x ∂(volume.restrict (Icc (-R) R)), Tendsto
      (fun n ↦ ∫ t in (0 : ℝ)..R, useq n t x * g (t, x)) atTop
      (𝓝 (if 0 < x then amp x * g (noDiffJumpTime μ v₀lim φ₀lim x, x) else 0)) := by
    filter_upwards [ae_mono Measure.restrict_le_self
      (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with x (hx0 : x ≠ 0)
    rcases lt_or_gt_of_ne hx0 with hxn | hxp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxn.not_gt]
      refine squeeze_zero_norm' (a := fun n ↦ M_g * ∫ t in (0 : ℝ)..R, useq n t x)
        (Eventually.of_forall fun n ↦ ?_)
        (by simpa only [mul_zero] using (hPart1 x hxn R hR_pos).2.const_mul M_g)
      rw [Real.norm_eq_abs]
      exact abs_integral_mul_le_mul_integral hR_pos.le (continuousOn_u_Icc (hSol n) x)
        (hgc.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun t ht ↦ (hSol n).u_nonneg (hAssump.u0_pos n x).le ht.1) (fun t _ ↦ hM_g (t, x))
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxp h]
      by_cases hτR : noDiffJumpTime μ v₀lim φ₀lim x ≤ R₀
      · exact noDiff_pos_x_integral_mul_tendsto hAssump hSol hxp (hτR.trans_lt (by linarith))
          (hgc.comp (continuous_id.prodMk continuous_const))
      · rw [not_le] at hτR; rw [hg_out _ x (Or.inl (hτR.trans_le (le_abs_self _))), mul_zero]
        have heq_R₀ : ∀ n, ∫ t in (0 : ℝ)..R, useq n t x * g (t, x) =
            ∫ t in (0 : ℝ)..R₀, useq n t x * g (t, x) := fun n ↦ by
          have hug : ContinuousOn (fun t ↦ useq n t x * g (t, x)) (Icc 0 R) :=
            (continuousOn_u_Icc (hSol n) x).mul
              (hgc.comp (continuous_id.prodMk continuous_const)).continuousOn
          have h0 : ∫ t in R₀..R, useq n t x * g (t, x) = 0 := by
            rw [intervalIntegral.integral_of_le (by linarith : R₀ ≤ R)]
            exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
              simp [hg_out t x (Or.inl (ht.1.trans_le (le_abs_self t)))]
          have hi1 := intervalIntegrable_of_continuousOn_Icc hR₀_pos.le
            (hug.mono (Icc_subset_Icc_right (by linarith)))
          have hi2 := intervalIntegrable_of_continuousOn_Icc (by linarith : R₀ ≤ R)
            (hug.mono (Icc_subset_Icc_left hR₀_pos.le))
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h0, add_zero]
        simp_rw [heq_R₀]
        refine squeeze_zero_norm' (a := fun n ↦ M_g * ∫ t in (0 : ℝ)..R₀, useq n t x)
          (Eventually.of_forall fun n ↦ ?_)
          (by simpa only [mul_zero] using
            (noDiff_pos_x_lt_tendsto hAssump hSol hxp hR₀_pos.le hτR).2.const_mul M_g)
        rw [Real.norm_eq_abs]
        exact abs_integral_mul_le_mul_integral hR₀_pos.le (continuousOn_u_Icc (hSol n) x)
          (hgc.comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun t ht ↦ (hSol n).u_nonneg (hAssump.u0_pos n x).le ht.1) (fun t _ ↦ hM_g (t, x))
  have htend_Icc := tendsto_integral_of_dominated_convergence (fun _ ↦ M_g * C_int) hFn_meas
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) hFn_bd hFn_lim
  simp_rw [← fun n ↦ (hD_prop n).2] at htend_Icc
  have hlim_eq : ∫ x in Icc (-R) R,
      (if 0 < x then amp x * g (noDiffJumpTime μ v₀lim φ₀lim x, x) else 0) =
      ∫ p, g p ∂jumpFrontMeasure amp (noDiffJumpTime μ v₀lim φ₀lim) (Ioi 0) := by
    rw [integral_jumpFrontMeasure hamp_meas hamp_nn hτ_meas measurableSet_Ioi hgc]
    let L : ℝ → ℝ := fun x ↦ if 0 < x then amp x * g (noDiffJumpTime μ v₀lim φ₀lim x, x) else 0
    have h1 : ∫ x in Icc (-R) R, L x = ∫ x, L x := setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx ↦ by
        by_cases hxp : 0 < x
        · have hxgt : R < x := by by_contra hle; exact hx ⟨by linarith, not_lt.mp hle⟩
          simp [L, hxp, hg_out _ x (Or.inr (by linarith [le_abs_self x]))]
        · simp [L, hxp]
    have h2 : ∫ x in Ioi 0, L x = ∫ x, L x := setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x (hx : ¬ 0 < x) ↦ by simp [L, hx]
    rw [h1, ← h2]
    exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by simp [L, hx]
  rwa [hlim_eq] at htend_Icc

/-! ### Concrete non-degenerate witness and line 178 branch-order counterexample -/

/-- Witness viscosity sequence $\varepsilon_n = (n + 1)^{-1}$. -/
def noDiffWitnessEps (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹

lemma noDiffWitnessEps_def (n : ℕ) : noDiffWitnessEps n = (n + 1 : ℝ)⁻¹ := by rfl

/-- Witness initial cell density $u_n^0(x) = \sqrt{(n+1)/\pi}\,e^{-(n+1)x^2}$. -/
def noDiffWitnessU0 (n : ℕ) (x : ℝ) : ℝ :=
  ((n + 1 : ℝ) / Real.pi) ^ (1 / 2 : ℝ) * Real.exp (-(n + 1 : ℝ) * x ^ 2)

lemma noDiffWitnessU0_def (n : ℕ) (x : ℝ) : noDiffWitnessU0 n x =
    ((n + 1 : ℝ) / Real.pi) ^ (1 / 2 : ℝ) * Real.exp (-(n + 1 : ℝ) * x ^ 2) := by rfl

/-- Witness initial nutrient profile $v_n^0(x) = \frac{1}{2}$ for $x \le 0$ and $2$ for $x > 0$. -/
def noDiffWitnessV0 (_ : ℕ) (x : ℝ) : ℝ := if x < 0 then 1 / 2 else if x = 0 then 1 / 2 else 2

lemma noDiffWitnessV0_def (n : ℕ) (x : ℝ) :
    noDiffWitnessV0 n x = if x < 0 then 1 / 2 else if x = 0 then 1 / 2 else 2 := by rfl

/-- Witness initial phase $\varphi_n^0(x) = -x^2 - \frac{(n+1)^{-1}}{2}\ln(\pi(n+1)^{-1})$. -/
def noDiffWitnessPhi0 (n : ℕ) (x : ℝ) : ℝ :=
  -x ^ 2 - ((n + 1 : ℝ)⁻¹ / 2) * Real.log (Real.pi * (n + 1 : ℝ)⁻¹)

lemma noDiffWitnessPhi0_def (n : ℕ) (x : ℝ) : noDiffWitnessPhi0 n x =
    -x ^ 2 - ((n + 1 : ℝ)⁻¹ / 2) * Real.log (Real.pi * (n + 1 : ℝ)⁻¹) := by rfl

/-- Witness limiting initial nutrient profile $v^0$. -/
def noDiffWitnessV0Lim (x : ℝ) : ℝ := if x < 0 then 1 / 2 else if x = 0 then 1 / 2 else 2

lemma noDiffWitnessV0Lim_def (x : ℝ) :
    noDiffWitnessV0Lim x = if x < 0 then 1 / 2 else if x = 0 then 1 / 2 else 2 := by rfl

/-- Witness limiting initial Hopf--Cole phase $\varphi^0(x) = -x^2$. -/
def noDiffWitnessPhi0Lim (x : ℝ) : ℝ := -x ^ 2

lemma noDiffWitnessPhi0Lim_def (x : ℝ) : noDiffWitnessPhi0Lim x = -x ^ 2 := by rfl

/-- Non-vacuity witness: the Gaussian family satisfies `IsNoDiffInitAssump` with $\mu = 1$,
$Q_m = \frac{11}{10}$, $Q_M = 3$, $\rho^0 = 1 > 0$, and admits global `IsNoDiffSol` solutions. -/
theorem exists_noDiffWitness_assump_and_sol :
    IsNoDiffInitAssump 1 (11 / 10) 3 1 noDiffWitnessV0Lim noDiffWitnessPhi0Lim
      noDiffWitnessEps noDiffWitnessU0 noDiffWitnessV0 noDiffWitnessPhi0 ∧
    ∃ useq vseq : ℕ → ℝ → ℝ → ℝ, ∀ n, IsNoDiffSol (noDiffWitnessEps n) 1
      (noDiffWitnessU0 n) (noDiffWitnessV0 n) (useq n) (vseq n) := by
  have hass : IsNoDiffInitAssump 1 (11 / 10) 3 1 noDiffWitnessV0Lim noDiffWitnessPhi0Lim
      noDiffWitnessEps noDiffWitnessU0 noDiffWitnessV0 noDiffWitnessPhi0 := by
    rw [isNoDiffInitAssump_iff]
    have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
    have hu0_pos : ∀ n x, 0 < noDiffWitnessU0 n x := fun n x ↦ by
      rw [noDiffWitnessU0_def]
      exact mul_pos (Real.rpow_pos_of_pos (div_pos (Nat.cast_add_one_pos n) Real.pi_pos) _)
        (Real.exp_pos _)
    have hv0_pos : ∀ n x, 0 < noDiffWitnessV0 n x := fun n x ↦ by
      rw [noDiffWitnessV0_def]; split_ifs <;> norm_num
    have hε0 : Tendsto noDiffWitnessEps atTop (𝓝 0) := by
      rw [show noDiffWitnessEps = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) from funext fun n ↦ by
        rw [noDiffWitnessEps_def, one_div]]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hQ_vals : ∀ n x, (11 / 10 : ℝ) < entropyQ 1 (noDiffWitnessV0 n x) ∧
        entropyQ 1 (noDiffWitnessV0 n x) ≤ 2 := fun n x ↦ by
      rw [noDiffWitnessV0_def]; split_ifs <;>
        (simp only [entropyQ_def, one_mul, one_div]; try rw [Real.log_inv]) <;>
        exact ⟨by linarith, by linarith⟩
    refine ⟨one_pos, zero_le_one, by simp only [entropyQ_def, Real.log_one]; norm_num,
      fun n ↦ by rw [noDiffWitnessEps_def]; exact inv_pos.mpr (Nat.cast_add_one_pos n),
      tendsto_nhdsWithin_iff.mpr ⟨hε0, Eventually.of_forall fun n ↦ by
        rw [noDiffWitnessEps_def]; exact inv_pos.mpr (Nat.cast_add_one_pos n)⟩,
      hv0_pos, hu0_pos, ?_, ?_, ?_, ?_, fun n x ↦ (hQ_vals n x).1,
      fun x _ ↦ tendsto_const_nhds, fun n ↦ ?_, by unfold noDiffWitnessPhi0Lim; fun_prop, ?_,
      fun x hx ↦ by rw [noDiffWitnessPhi0Lim_def]; exact neg_lt_zero.mpr (sq_pos_of_ne_zero hx),
      fun n ↦ ?_, ?_⟩
    · intro n x; rw [noDiffWitnessU0_def, noDiffWitnessPhi0_def, noDiffWitnessEps_def]
      have hnp : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      have hl : -Real.log (Real.pi * ((n : ℝ) + 1)⁻¹) = Real.log (((n : ℝ) + 1) / Real.pi) := by
        rw [← Real.log_inv, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
      have hdiv : (-x ^ 2 - (((n : ℝ) + 1)⁻¹ / 2) * Real.log (Real.pi * ((n : ℝ) + 1)⁻¹)) /
          ((n : ℝ) + 1)⁻¹ = -((n : ℝ) + 1) * x ^ 2 + (1 / 2 : ℝ) *
          Real.log (((n : ℝ) + 1) / Real.pi) := by
        rw [div_eq_mul_inv, inv_inv, mul_comm]
        calc ((n : ℝ) + 1) * (-x ^ 2 - ((n : ℝ) + 1)⁻¹ / 2 *
              Real.log (Real.pi * ((n : ℝ) + 1)⁻¹))
            = -((n : ℝ) + 1) * x ^ 2 + 1 / 2 * (-Real.log (Real.pi * ((n : ℝ) + 1)⁻¹)) := by
              field_simp; ring
          _ = -((n : ℝ) + 1) * x ^ 2 + 1 / 2 * Real.log (((n : ℝ) + 1) / Real.pi) := by rw [hl]
      rw [hdiv, Real.exp_add, mul_comm (Real.exp _),
        Real.rpow_def_of_pos (div_pos hnp Real.pi_pos), mul_comm (1 / 2 : ℝ)]
    · intro n x hx; simp only [noDiffWitnessV0_def, hx, ↓reduceIte]; norm_num
    · intro n x hx; simp only [noDiffWitnessV0_def, hx.not_gt, hx.ne', ↓reduceIte]; norm_num
    · intro n x
      have hnp : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      have heu : noDiffWitnessEps n * noDiffWitnessU0 n x ≤ 1 := by
        rw [noDiffWitnessEps_def, noDiffWitnessU0_def]
        have hexp : Real.exp (-((n : ℝ) + 1) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnp.le) (sq_nonneg x))
        have h1 : (((n : ℝ) + 1) / Real.pi) ^ (1 / 2 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (div_pos hnp Real.pi_pos).le
            (div_le_self hnp.le (by linarith [Real.pi_gt_three])) (by norm_num)
        have h2 : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (n : ℝ) + 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le
            (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)
            (by norm_num : (1 / 2 : ℝ) ≤ 1)
        calc ((n : ℝ) + 1)⁻¹ * ((((n : ℝ) + 1) / Real.pi) ^ (1 / 2 : ℝ) *
              Real.exp (-((n : ℝ) + 1) * x ^ 2))
            ≤ ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul (h1.trans h2) hexp (Real.exp_pos _).le hnp.le) (inv_pos.mpr hnp).le
          _ = 1 := by rw [mul_one, inv_mul_cancel₀ hnp.ne']
      linarith [(hQ_vals n x).2]
    · exact Measurable.ite measurableSet_Iio measurable_const
        (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)
    · intro K _; rw [Metric.tendstoUniformlyOn_iff]; intro η hη
      have hterm : Tendsto
          (fun n ↦ (noDiffWitnessEps n / 2) * Real.log (Real.pi * noDiffWitnessEps n))
          atTop (𝓝 0) := by
        have heq : (fun n ↦ (noDiffWitnessEps n / 2) * Real.log (Real.pi * noDiffWitnessEps n)) =
            fun n ↦ (1 / 2 : ℝ) * (noDiffWitnessEps n * Real.log Real.pi +
              noDiffWitnessEps n * Real.log (noDiffWitnessEps n)) := by
          ext n; rw [Real.log_mul Real.pi_pos.ne'
            (by rw [noDiffWitnessEps_def]; exact (inv_pos.mpr (Nat.cast_add_one_pos n)).ne')]; ring
        rw [heq]; simpa using ((hε0.mul_const (Real.log Real.pi)).add
          ((Real.continuous_mul_log.continuousAt.tendsto).comp hε0)).const_mul (1 / 2 : ℝ)
      filter_upwards [hterm.eventually (ball_mem_nhds 0 hη)] with n hn x _
      simpa [Real.dist_eq, noDiffWitnessPhi0Lim_def, noDiffWitnessPhi0_def, noDiffWitnessEps_def]
        using hn
    · exact (measurable_id.pow_const 2).neg.sub_const _
    · rw [tendstoLocalWeak_iff]; intro g hgc hgb _
      obtain ⟨M₀, hM₀⟩ := isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hgb
      let M_g : ℝ := max 1 M₀
      have hM_g : ∀ y, |g y| ≤ M_g := fun y ↦
        (by simpa [Real.dist_eq] using hM₀ (mem_range_self y) : |g y| ≤ M₀).trans (le_max_right _ _)
      have hu_eq : ∀ n x, noDiffWitnessU0 n x = Real.gaussianDensity (√(n + 1 : ℝ)) x :=
        fun n x ↦ by
          have hnp : (0 : ℝ) ≤ (n : ℝ) + 1 := (Nat.cast_add_one_pos n).le
          rw [noDiffWitnessU0_def, Real.gaussianDensity_def, mul_pow, Real.sq_sqrt hnp, neg_mul,
            Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.div_rpow hnp Real.pi_pos.le,
            div_eq_mul_inv, ← mul_assoc]
      have hlhs : ∀ n, ∫ x, g x ∂densityMeasure (noDiffWitnessU0 n) =
          ∫ y, Real.gaussianDensity 1 y * g (y / √(n + 1 : ℝ)) := fun n ↦ by
        have hc : Continuous (noDiffWitnessU0 n) := by unfold noDiffWitnessU0; fun_prop
        rw [integral_densityMeasure_eq hc.measurable (fun x ↦ (hu0_pos n x).le) g]
        have hsqrt : 0 < √(n + 1 : ℝ) := Real.sqrt_pos.mpr (Nat.cast_add_one_pos n)
        have hcomp := Measure.integral_comp_div
          (fun x ↦ Real.gaussianDensity (√(n + 1 : ℝ)) x * g x) (√(n + 1 : ℝ))
        rw [abs_of_pos hsqrt, smul_eq_mul] at hcomp
        have heq_f : (fun y ↦ Real.gaussianDensity 1 y * g (y / √(n + 1 : ℝ))) =
            fun y ↦ (√(n + 1 : ℝ))⁻¹ * (Real.gaussianDensity (√(n + 1 : ℝ)) (y / √(n + 1 : ℝ)) *
              g (y / √(n + 1 : ℝ))) := by
          ext y; simp only [Real.gaussianDensity_def, one_mul]
          rw [mul_div_cancel₀ _ hsqrt.ne']; field_simp
        rw [heq_f, integral_const_mul, hcomp, inv_mul_cancel_left₀ hsqrt.ne']
        simp_rw [hu_eq]
      have hG1_int : Integrable (Real.gaussianDensity 1) volume := by
        rw [Real.gaussianDensity_eq_gaussianPDFReal zero_lt_one]
        exact ProbabilityTheory.integrable_gaussianPDFReal 0 _
      have hG_meas : ∀ n : ℕ, AEStronglyMeasurable
          (fun y ↦ Real.gaussianDensity 1 y * g (y / √(n + 1 : ℝ))) volume := fun n ↦
        hG1_int.aestronglyMeasurable.mul (hgc.comp (continuous_id.div_const _)).aestronglyMeasurable
      have hG_bd : ∀ n : ℕ, ∀ᵐ y ∂volume, ‖Real.gaussianDensity 1 y * g (y / √(n + 1 : ℝ))‖ ≤
          M_g * Real.gaussianDensity 1 y := fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.gaussianDensity_nonneg zero_le_one y)]
        exact (mul_le_mul_of_nonneg_left (hM_g _)
          (Real.gaussianDensity_nonneg zero_le_one y)).trans_eq (mul_comm _ _)
      have hG_lim : ∀ᵐ y ∂volume, Tendsto
          (fun n : ℕ ↦ Real.gaussianDensity 1 y * g (y / √(n + 1 : ℝ)))
          atTop (𝓝 (Real.gaussianDensity 1 y * g 0)) := ae_of_all _ fun y ↦ by
        have hinv : Tendsto (fun n : ℕ ↦ (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ √(noDiffWitnessEps n)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, Real.sqrt_zero] using
              Real.continuous_sqrt.continuousAt.tendsto.comp hε0
          refine h1.congr fun n ↦ ?_; rw [noDiffWitnessEps_def, Real.sqrt_inv]
        have hmul : Tendsto (fun n : ℕ ↦ y * (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_const_nhds (x := y)).mul hinv
        have hg_tend : Tendsto (fun n : ℕ ↦ g (y / √((n : ℝ) + 1))) atTop (𝓝 (g 0)) := by
          simpa only [Function.comp_def, div_eq_mul_inv] using
            (hgc.continuousAt (x := 0)).tendsto.comp hmul
        exact tendsto_const_nhds.mul hg_tend
      have hrhs : ∫ x, g x ∂(ENNReal.ofReal 1 • Measure.dirac 0) =
          ∫ y, Real.gaussianDensity 1 y * g 0 := by
        rw [integral_smul_measure, integral_dirac, ENNReal.ofReal_one, ENNReal.toReal_one,
          one_smul, integral_mul_const, Real.integral_gaussianDensity zero_lt_one, one_mul]
      simp_rw [hlhs, hrhs]
      exact tendsto_integral_of_dominated_convergence (fun y ↦ M_g * Real.gaussianDensity 1 y)
        hG_meas (hG1_int.const_mul M_g) hG_bd hG_lim
  refine ⟨hass, ?_⟩
  choose useq vseq hSol using fun n ↦ exists_isNoDiffSol (hass.eps_pos n) hass.mu_pos
    (hass.u0_pos n) (hass.v0_pos n)
  exact ⟨useq, vseq, hSol⟩

/-- Concrete counterexample disproving the literal branch order stated in `th:nodiff` line 178:
for the witness family (`μ = 1`), at $x = 1 > 0$ we have $\tau(1) = 1$, $t = \frac{1}{2} < \tau(1)$,
and $v_n(\frac{1}{2}, 1) \to v^0(1) = 2 \ne v^0_-(1)$. -/
theorem noDiff_erratum_branch_order_counterexample :
    ∃ (useq vseq : ℕ → ℝ → ℝ → ℝ),
      (∀ n, IsNoDiffSol (noDiffWitnessEps n) 1 (noDiffWitnessU0 n) (noDiffWitnessV0 n)
        (useq n) (vseq n)) ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < noDiffJumpTime 1 noDiffWitnessV0Lim noDiffWitnessPhi0Lim 1 ∧
      Tendsto (fun n ↦ vseq n (1 / 2) 1) atTop (𝓝 (noDiffWitnessV0Lim 1)) ∧
      ¬ Tendsto (fun n ↦ vseq n (1 / 2) 1) atTop
        (𝓝 (vBranchNegOf 1 (noDiffWitnessV0Lim 1))) := by
  obtain ⟨hass, useq, vseq, hSol⟩ := exists_noDiffWitness_assump_and_sol
  have hlim := noDiff_asymptotic_limit hass hSol
  have hτ1 : noDiffJumpTime 1 noDiffWitnessV0Lim noDiffWitnessPhi0Lim 1 = 1 := by
    simp only [noDiffJumpTime_def, noDiffWitnessV0Lim_def, noDiffWitnessPhi0Lim_def]; norm_num
  have hpos := hlim.2.1 1 one_pos
  have hlt : (1 / 2 : ℝ) < noDiffJumpTime 1 noDiffWitnessV0Lim noDiffWitnessPhi0Lim 1 := by
    rw [hτ1]; norm_num
  have htend := hpos.2.2.2.1 (1 / 2) (by norm_num) hlt
  refine ⟨useq, vseq, hSol, by norm_num, hlt, htend, fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique htend hbad
  linarith [hpos.2.1, hpos.2.2.1]

end

end Papers.arxiv_2209_00100
