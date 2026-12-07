module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Towards the Generalized
   Riemann Hypothesis using only zeros of the Riemann zeta function", arXiv:2205.04576,
   https://arxiv.org/abs/2205.04576, DOI: https://doi.org/10.1007/s40993-023-00426-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
public import TauCeti.Analysis.Contour.Residue.SimplePole

import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSum
import PaperLib.NumberTheory.LSeries.Uncompleted
import Papers.arxiv_2205_04576.Defs
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Auxiliary Analytic Lemmas for the Smooth Explicit Formula

This module establishes:

1. **Rapid vertical decay and entire holomorphy of `mellin φ`** for any smooth compactly supported
   test function `φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)`, together with
   `mellin_testFunction_decay`, `summable_mellin_zetaZeroVal`, and Mellin inversion of the von
   Mangoldt sum on `Re s = 2`.
2. **Shifted-rectangle contour shift from `Re s = 2` to `Re s = -1 / 2`**, picking up `mellin φ 1`
   at `s = 1` and `-∑' i : ZetaZeroIdx, mellin φ (zetaZeroVal i)` over all nontrivial zeros.
-/

public section

namespace Papers.arxiv_2205_04576

open Complex Filter MeasureTheory Real Set Topology
open scoped Distributions ContDiff ArithmeticFunction

/-! ### 1. Logarithmic Pullback, Rapid Mellin Decay, and Holomorphy -/

private noncomputable def expPullback (φ : ℝ → ℂ) (v : ℝ) : ℂ :=
  φ (Real.exp v)

private lemma contDiff_expPullback (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (expPullback φ) :=
  φ.contDiff.comp Real.contDiff_exp

private lemma tsupport_expPullback_subset_Icc {φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)}
    {a b : ℝ} (ha : 0 < a) (hsupp : tsupport (φ : ℝ → ℂ) ⊆ Set.Icc a b) :
    tsupport (expPullback φ) ⊆ Set.Icc (Real.log a) (Real.log b) := by
  refine closure_minimal ?_ isClosed_Icc
  intro v hv
  rw [Function.mem_support] at hv
  have hmem : Real.exp v ∈ Set.Icc a b :=
    hsupp (subset_tsupport (φ : ℝ → ℂ) (Function.mem_support.mpr hv))
  have hb : 0 < b := ha.trans_le (hmem.1.trans hmem.2)
  exact ⟨(Real.log_le_iff_le_exp ha).mpr hmem.1, (Real.le_log_iff_exp_le hb).mpr hmem.2⟩

private lemma hasCompactSupport_expPullback (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    HasCompactSupport (expPullback φ) := by
  obtain ⟨a, b, ha, _, hab⟩ := exists_Icc_tsupport_subset φ
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans (tsupport_expPullback_subset_Icc ha hab))

private lemma tsupport_iteratedDeriv_subset (k : ℕ) (g : ℝ → ℂ) :
    tsupport (iteratedDeriv k g) ⊆ tsupport g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

private lemma hasCompactSupport_iteratedDeriv_expPullback
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k (expPullback φ)) :=
  HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_expPullback φ).isCompact
    ((subset_tsupport _).trans (tsupport_iteratedDeriv_subset k (expPullback φ)))

private lemma mellinConvergent_testFunction (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (s : ℂ) :
    MellinConvergent (φ : ℝ → ℂ) s := by
  obtain ⟨a, b, ha, _, hab⟩ := exists_Icc_tsupport_subset φ
  rw [MellinConvergent]
  have hcont_all : Continuous (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • (φ u : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : 0 < u
    · exact (Complex.continuousAt_ofReal_cpow_const u (s - 1) (Or.inr (ne_of_gt hu))).smul
        φ.continuous.continuousAt
    · have hnot : u ∉ Set.Icc a b := fun hm ↦ hu (ha.trans_le hm.1)
      have hev : (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (φ x : ℂ)) =ᶠ[𝓝 u] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with x hx
        have hx_not : x ∉ tsupport (φ : ℝ → ℂ) := fun hm ↦ hx (hab hm)
        simp [image_eq_zero_of_notMem_tsupport hx_not]
      exact continuousAt_const.congr hev.symm
  have hcs : HasCompactSupport (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • (φ u : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b)) fun u hu ↦ by
      rw [Function.mem_support] at hu
      have hφu : φ u ≠ 0 := fun h0 ↦ hu (by simp [h0])
      exact hab (subset_tsupport (φ : ℝ → ℂ) (Function.mem_support.mpr hφu))
  exact (hcont_all.integrable_of_hasCompactSupport hcs).integrableOn

private lemma mellin_eq_integral_expPullback (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (s : ℂ) :
    mellin (φ : ℝ → ℂ) s = ∫ v : ℝ, Complex.exp (s * v) * expPullback φ v := by
  rw [mellin, ← MeasureTheory.integral_comp_exp]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only [expPullback]
  rw [Complex.real_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  have hexp_ne : ((Real.exp v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'
  have hlog : Complex.log ((Real.exp v : ℝ) : ℂ) = (v : ℂ) := by
    rw [← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
  rw [Complex.cpow_def_of_ne_zero hexp_ne, hlog, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  ring

private lemma integrable_cexp_mul_iteratedDeriv_expPullback
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (s : ℂ) (k : ℕ) :
    Integrable (fun v : ℝ ↦ Complex.exp (s * v) * iteratedDeriv k (expPullback φ) v) := by
  have hcont : Continuous (fun v : ℝ ↦ Complex.exp (s * v) * iteratedDeriv k (expPullback φ) v) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      ((contDiff_expPullback φ).continuous_iteratedDeriv k (by exact_mod_cast le_top))
  have hcs : HasCompactSupport
      (fun v : ℝ ↦ Complex.exp (s * v) * iteratedDeriv k (expPullback φ) v) :=
    (hasCompactSupport_iteratedDeriv_expPullback φ k).mul_left
  exact hcont.integrable_of_hasCompactSupport hcs

private lemma s_pow_mul_mellin_eq_integral_iteratedDeriv
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (s : ℂ) (k : ℕ) :
    s ^ k * mellin (φ : ℝ → ℂ) s =
      (-1 : ℂ) ^ k * ∫ v : ℝ, Complex.exp (s * v) * iteratedDeriv k (expPullback φ) v := by
  induction k with
  | zero =>
    simp [mellin_eq_integral_expPullback]
  | succ k ih =>
    have hg_diff : Differentiable ℝ (iteratedDeriv k (expPullback φ)) :=
      (contDiff_expPullback φ).differentiable_iteratedDeriv k
        (by exact_mod_cast WithTop.coe_lt_top k)
    by_cases hs : s = 0
    · subst hs
      simp only [zero_pow (Nat.succ_ne_zero k), zero_mul, Complex.exp_zero, one_mul]
      have hderiv : ∀ v : ℝ, HasDerivAt (iteratedDeriv k (expPullback φ))
          (iteratedDeriv (k + 1) (expPullback φ) v) v := fun v ↦ by
        rw [iteratedDeriv_succ]
        exact hg_diff.differentiableAt.hasDerivAt
      have hint_g : Integrable (iteratedDeriv k (expPullback φ)) := by
        simpa using integrable_cexp_mul_iteratedDeriv_expPullback φ 0 k
      have hint_g' : Integrable (iteratedDeriv (k + 1) (expPullback φ)) := by
        simpa using integrable_cexp_mul_iteratedDeriv_expPullback φ 0 (k + 1)
      rw [MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv hint_g' hint_g,
        mul_zero]
    · set u : ℝ → ℂ := fun v ↦ iteratedDeriv k (expPullback φ) v
      set u' : ℝ → ℂ := fun v ↦ iteratedDeriv (k + 1) (expPullback φ) v
      set w : ℝ → ℂ := fun v ↦ Complex.exp (s * v)
      set w' : ℝ → ℂ := fun v ↦ s * Complex.exp (s * v)
      have hu : ∀ v ∈ tsupport w, HasDerivAt u (u' v) v := fun v _ ↦ by
        dsimp only [u, u']
        rw [iteratedDeriv_succ]
        exact hg_diff.differentiableAt.hasDerivAt
      have hw : ∀ v ∈ tsupport u, HasDerivAt w (w' v) v := fun v _ ↦ by
        dsimp only [w, w']
        have h1 : HasDerivAt (fun x : ℝ ↦ s * (x : ℂ)) s v := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul s
        simpa [mul_comm] using h1.cexp
      have huw' : Integrable (u * w') := by
        have h := (integrable_cexp_mul_iteratedDeriv_expPullback φ s k).const_mul s
        refine h.congr (Eventually.of_forall fun v ↦ ?_)
        dsimp only [Pi.mul_apply, u, w']; ring
      have hu'w : Integrable (u' * w) := by
        have h := integrable_cexp_mul_iteratedDeriv_expPullback φ s (k + 1)
        refine h.congr (Eventually.of_forall fun v ↦ ?_)
        dsimp only [Pi.mul_apply, u', w]; ring
      have huw : Integrable (u * w) := by
        have h := integrable_cexp_mul_iteratedDeriv_expPullback φ s k
        refine h.congr (Eventually.of_forall fun v ↦ ?_)
        dsimp only [Pi.mul_apply, u, w]; ring
      have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable hu hw huw' hu'w huw
      have hlhs : ∫ v : ℝ, (u * w') v =
          s * ∫ v : ℝ, Complex.exp (s * v) * iteratedDeriv k (expPullback φ) v := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        dsimp only [Pi.mul_apply, u, w']; ring
      have hrhs : ∫ v : ℝ, (u' * w) v =
          ∫ v : ℝ, Complex.exp (s * v) * iteratedDeriv (k + 1) (expPullback φ) v := by
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        dsimp only [Pi.mul_apply, u', w]; ring
      change ∫ v : ℝ, (u * w') v = -∫ v : ℝ, (u' * w) v at hibp
      rw [hlhs, hrhs] at hibp
      calc s ^ (k + 1) * mellin (φ : ℝ → ℂ) s
          = s * (s ^ k * mellin (φ : ℝ → ℂ) s) := by rw [pow_succ']; ring
        _ = s * ((-1 : ℂ) ^ k *
              ∫ v : ℝ, Complex.exp (s * v) * iteratedDeriv k (expPullback φ) v) := by rw [ih]
        _ = (-1 : ℂ) ^ k *
              (s * ∫ v : ℝ, Complex.exp (s * v) * iteratedDeriv k (expPullback φ) v) := by ring
        _ = (-1 : ℂ) ^ k *
              (-∫ v : ℝ, Complex.exp (s * v) * iteratedDeriv (k + 1) (expPullback φ) v) := by
              rw [hibp]
        _ = (-1 : ℂ) ^ (k + 1) *
              ∫ v : ℝ, Complex.exp (s * v) * iteratedDeriv (k + 1) (expPullback φ) v := by
              rw [pow_succ']; ring

/-- **Entirety of the Mellin transform of a smooth compactly supported test function on
$(0, \infty)$**. -/
theorem differentiable_mellin_testFunction (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    Differentiable ℂ (mellin (φ : ℝ → ℂ)) := by
  intro s₀
  obtain ⟨a, b, ha, _, hab⟩ := exists_Icc_tsupport_subset φ
  refine mellin_differentiableAt_of_isBigO_rpow (a := |s₀.re| + 1) (b := -(|s₀.re| + 1))
    (integrableOn_testFunction_Ioi φ).locallyIntegrableOn ?_ ?_ ?_ ?_
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop b] with u hu
    have hnot : u ∉ tsupport (φ : ℝ → ℂ) := fun hm ↦ (hab hm).2.not_gt hu
    simp [image_eq_zero_of_notMem_tsupport hnot]
  · linarith [le_abs_self s₀.re]
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with u hu
    have hnot : u ∉ tsupport (φ : ℝ → ℂ) := fun hm ↦ (hab hm).1.not_gt hu.2
    simp [image_eq_zero_of_notMem_tsupport hnot]
  · linarith [neg_abs_le s₀.re]

/-- **Rapid vertical decay and support-scaling bound for the Mellin transform of a test function**:
if $\varphi \in C_c^\infty(\mathbb{R}^+)$ has topological support in $[a, b]$ with $0 < a$, then
for every $k \in \mathbb{N}$ there exists $C > 0$ such that
$\|\hat\varphi(s)\| \le C \max(a^{\mathrm{Re}\,s}, b^{\mathrm{Re}\,s}) / (1 + |\mathrm{Im}\,s|)^k$
for all $s \in \mathbb{C}$. -/
theorem mellin_testFunction_decay (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    {a b : ℝ} (ha : 0 < a) (hsupp : tsupport (φ : ℝ → ℂ) ⊆ Set.Icc a b) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      ‖mellin (φ : ℝ → ℂ) s‖ ≤ C * max (a ^ s.re) (b ^ s.re) / (1 + |s.im|) ^ k := by
  by_cases hab_le : a ≤ b
  · have hb : 0 < b := ha.trans_le hab_le
    have hpsi_supp : ∀ j : ℕ, tsupport (iteratedDeriv j (expPullback φ)) ⊆
        Set.Icc (Real.log a) (Real.log b) := fun j ↦
      (tsupport_iteratedDeriv_subset j (expPullback φ)).trans
        (tsupport_expPullback_subset_Icc ha hsupp)
    have hint_norm : ∀ j : ℕ, ∀ s : ℂ,
        ‖∫ v : ℝ, Complex.exp (s * v) * iteratedDeriv j (expPullback φ) v‖ ≤
          max (a ^ s.re) (b ^ s.re) * ∫ v : ℝ, ‖iteratedDeriv j (expPullback φ) v‖ := by
      intro j s
      have hg_int : Integrable (fun v : ℝ ↦ ‖iteratedDeriv j (expPullback φ) v‖) := by
        have h := integrable_cexp_mul_iteratedDeriv_expPullback φ 0 j
        simpa using h.norm
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      refine integral_mono (integrable_cexp_mul_iteratedDeriv_expPullback φ s j).norm
        (hg_int.const_mul _) fun v ↦ ?_
      by_cases hv : v ∈ tsupport (iteratedDeriv j (expPullback φ))
      · have hv_Icc := hpsi_supp j hv
        rw [norm_mul, Complex.norm_exp]
        have hre_mul : (s * (v : ℂ)).re = s.re * v := by simp
        rw [hre_mul]
        have hexp_le : Real.exp (s.re * v) ≤ max (a ^ s.re) (b ^ s.re) := by
          rcases le_total 0 s.re with hre | hre
          · refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv_Icc.2 hre)).trans ?_
            rw [mul_comm, ← Real.rpow_def_of_pos hb]
            exact le_max_right _ _
          · refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hv_Icc.1 hre)).trans ?_
            rw [mul_comm, ← Real.rpow_def_of_pos ha]
            exact le_max_left _ _
        exact mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hv]
    set I₀ : ℝ := ∫ v : ℝ, ‖iteratedDeriv 0 (expPullback φ) v‖
    set Iₖ : ℝ := ∫ v : ℝ, ‖iteratedDeriv k (expPullback φ) v‖
    set C : ℝ := (2 : ℝ) ^ k * (I₀ + Iₖ + 1)
    have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ norm_nonneg _
    have hIₖ_nn : 0 ≤ Iₖ := integral_nonneg fun _ ↦ norm_nonneg _
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    refine ⟨C, by positivity, fun s ↦ ?_⟩
    have hmax_pos : 0 < max (a ^ s.re) (b ^ s.re) := lt_max_of_lt_left (Real.rpow_pos_of_pos ha _)
    have hden_pos : 0 < (1 + |s.im|) ^ k := by positivity
    rw [le_div_iff₀ hden_pos]
    rcases le_or_gt |s.im| 1 with him1 | him1
    · have h0 := hint_norm 0 s
      have hm0 : ‖mellin (φ : ℝ → ℂ) s‖ ≤ max (a ^ s.re) (b ^ s.re) * I₀ := by
        rw [mellin_eq_integral_expPullback]
        simpa only [I₀, iteratedDeriv_zero] using h0
      have hpow_le : (1 + |s.im|) ^ k ≤ (2 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      have hle_C : I₀ ≤ I₀ + Iₖ + 1 := by linarith
      calc ‖mellin (φ : ℝ → ℂ) s‖ * (1 + |s.im|) ^ k
          ≤ (max (a ^ s.re) (b ^ s.re) * I₀) * (2 : ℝ) ^ k :=
            mul_le_mul hm0 hpow_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ k * I₀ * max (a ^ s.re) (b ^ s.re) := by ring
        _ ≤ (2 : ℝ) ^ k * (I₀ + Iₖ + 1) * max (a ^ s.re) (b ^ s.re) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_C h2k_pos.le) hmax_pos.le
        _ = C * max (a ^ s.re) (b ^ s.re) := rfl
    · have hs_norm : (1 + |s.im|) / 2 ≤ ‖s‖ := by
        have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
        linarith
      have hk := s_pow_mul_mellin_eq_integral_iteratedDeriv φ s k
      have hnorm_eq := congrArg norm hk
      rw [norm_mul, norm_pow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hnorm_eq
      have hmk : ‖s‖ ^ k * ‖mellin (φ : ℝ → ℂ) s‖ ≤ max (a ^ s.re) (b ^ s.re) * Iₖ := by
        rw [hnorm_eq]
        exact hint_norm k s
      have hpow_cmp : ((1 + |s.im|) / 2) ^ k ≤ ‖s‖ ^ k :=
        pow_le_pow_left₀ (by positivity) hs_norm k
      have hdiv2 : (1 + |s.im|) ^ k / (2 : ℝ) ^ k ≤ ‖s‖ ^ k := by
        rwa [div_pow] at hpow_cmp
      have hle_C : Iₖ ≤ I₀ + Iₖ + 1 := by linarith
      calc ‖mellin (φ : ℝ → ℂ) s‖ * (1 + |s.im|) ^ k
          = (2 : ℝ) ^ k * (((1 + |s.im|) ^ k / (2 : ℝ) ^ k) * ‖mellin (φ : ℝ → ℂ) s‖) := by
              field_simp [h2k_pos.ne']
        _ ≤ (2 : ℝ) ^ k * (‖s‖ ^ k * ‖mellin (φ : ℝ → ℂ) s‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hdiv2 (norm_nonneg _)) h2k_pos.le
        _ ≤ (2 : ℝ) ^ k * (max (a ^ s.re) (b ^ s.re) * Iₖ) :=
              mul_le_mul_of_nonneg_left hmk h2k_pos.le
        _ = (2 : ℝ) ^ k * Iₖ * max (a ^ s.re) (b ^ s.re) := by ring
        _ ≤ (2 : ℝ) ^ k * (I₀ + Iₖ + 1) * max (a ^ s.re) (b ^ s.re) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_C h2k_pos.le) hmax_pos.le
        _ = C * max (a ^ s.re) (b ^ s.re) := rfl
  · push Not at hab_le
    have hempty : Set.Icc a b = ∅ := Set.Icc_eq_empty (not_le.mpr hab_le)
    have hφ0 : (φ : ℝ → ℂ) = 0 := by
      ext u
      exact image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have := hsupp hm; rw [hempty] at this; exact this
    refine ⟨1, zero_lt_one, fun s ↦ ?_⟩
    have hm0 : mellin (φ : ℝ → ℂ) s = 0 := by simp [hφ0, mellin]
    rw [hm0, norm_zero]
    have hmax_pos : 0 < max (a ^ s.re) (b ^ s.re) := lt_max_of_lt_left (Real.rpow_pos_of_pos ha _)
    positivity

/-- **Absolute summability of `mellin φ` over all nontrivial zeros of `ζ`** (counted with
multiplicity via `Complex.ZetaZeroIdx`). -/
theorem summable_mellin_zetaZeroVal (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    Summable (fun i : Complex.ZetaZeroIdx ↦ mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)) := by
  obtain ⟨a, b, ha, hab_lt, hab⟩ := exists_Icc_tsupport_subset φ
  have hb : 0 < b := ha.trans hab_lt
  obtain ⟨C, hC, hdec⟩ := mellin_testFunction_decay φ ha hab 2
  set M : ℝ := max (max 1 (a ^ (1 : ℝ))) (max (a ^ (0 : ℝ)) (max (b ^ (1 : ℝ)) (b ^ (0 : ℝ))))
  refine Summable.of_norm_bounded (g := fun i : Complex.ZetaZeroIdx ↦
      (4 * C * M) * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹)
    (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left (4 * C * M)) fun i ↦ ?_
  set ρ := Complex.zetaZeroVal i
  obtain ⟨hre0, hre1, _⟩ := Complex.zetaZeroVal_mem_criticalStrip i
  have hmax_le : max (a ^ ρ.re) (b ^ ρ.re) ≤ M := by
    have ha_le : a ^ ρ.re ≤ M := by
      rcases le_or_gt 1 a with ha1 | ha1
      · calc a ^ ρ.re ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 hre1.le
          _ ≤ max 1 (a ^ (1 : ℝ)) := le_max_right _ _
          _ ≤ M := le_max_left _ _
      · calc a ^ ρ.re ≤ a ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha ha1.le hre0.le
          _ ≤ max (a ^ (0 : ℝ)) _ := le_max_left _ _
          _ ≤ M := le_max_right _ _
    have hb_le : b ^ ρ.re ≤ M := by
      rcases le_or_gt 1 b with hb1 | hb1
      · calc b ^ ρ.re ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 hre1.le
          _ ≤ max (b ^ (1 : ℝ)) (b ^ (0 : ℝ)) := le_max_left _ _
          _ ≤ max (a ^ (0 : ℝ)) _ := le_max_right _ _
          _ ≤ M := le_max_right _ _
      · calc b ^ ρ.re ≤ b ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hb hb1.le hre0.le
          _ ≤ max (b ^ (1 : ℝ)) (b ^ (0 : ℝ)) := le_max_right _ _
          _ ≤ max (a ^ (0 : ℝ)) _ := le_max_right _ _
          _ ≤ M := le_max_right _ _
    exact max_le ha_le hb_le
  have hnorm_le : ‖ρ‖ ≤ 2 * (1 + |ρ.im|) := by
    have htri := Complex.norm_le_abs_re_add_abs_im ρ
    rw [abs_of_pos hre0] at htri
    linarith [abs_nonneg ρ.im]
  have hnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr (Complex.zetaZeroVal_ne_zero i)
  have hsq_le : ‖ρ‖ ^ 2 ≤ 4 * (1 + |ρ.im|) ^ 2 := by nlinarith
  have hinv_le : ((1 + |ρ.im|) ^ 2)⁻¹ ≤ 4 * (‖ρ‖ ^ 2)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀' (by positivity)]
    have hrew : (1 + |ρ.im|) ^ 2 * (4 * (‖ρ‖ ^ 2)⁻¹) =
        (4 * (1 + |ρ.im|) ^ 2) / ‖ρ‖ ^ 2 := by ring
    rw [hrew, one_le_div (by positivity)]
    exact hsq_le
  calc ‖mellin (φ : ℝ → ℂ) ρ‖
      ≤ C * max (a ^ ρ.re) (b ^ ρ.re) / (1 + |ρ.im|) ^ 2 := hdec ρ
    _ ≤ C * M * ((1 + |ρ.im|) ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le hC.le) (by positivity)
    _ ≤ C * M * (4 * (‖ρ‖ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = (4 * C * M) * (‖ρ‖ ^ 2)⁻¹ := by ring

/-! ### 2. Mellin Inversion on `Re s = 2` and First Contour Shift to `Re s = -1 / 2` -/

private lemma verticalIntegrable_mellin_testFunction
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (σ : ℝ) :
    Complex.VerticalIntegrable (mellin (φ : ℝ → ℂ)) σ := by
  obtain ⟨a, b, ha, _, hab⟩ := exists_Icc_tsupport_subset φ
  obtain ⟨C, _, hdec⟩ := mellin_testFunction_decay φ ha hab 2
  set K : ℝ := C * max (a ^ σ) (b ^ σ)
  have hdom : Integrable (fun y : ℝ ↦ K * (1 + y ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul K
  have hcont : Continuous (fun y : ℝ ↦ mellin (φ : ℝ → ℂ) ((σ : ℂ) + (y : ℂ) * I)) :=
    (differentiable_mellin_testFunction φ).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  have hb1 := hdec ((σ : ℂ) + (y : ℂ) * I)
  have hre : ((σ : ℂ) + (y : ℂ) * I).re = σ := by simp
  have him : ((σ : ℂ) + (y : ℂ) * I).im = y := by simp
  rw [hre, him] at hb1
  have hsq : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by
    have := abs_nonneg y
    nlinarith [sq_abs y]
  have hK_nn : 0 ≤ K := by
    dsimp only [K]
    have : 0 < max (a ^ σ) (b ^ σ) := lt_max_of_lt_left (Real.rpow_pos_of_pos ha _)
    positivity
  calc ‖mellin (φ : ℝ → ℂ) ((σ : ℂ) + (y : ℂ) * I)‖
      ≤ K / (1 + |y|) ^ 2 := hb1
    _ ≤ K / (1 + y ^ 2) := div_le_div_of_nonneg_left hK_nn (by positivity) hsq
    _ = K * (1 + y ^ 2)⁻¹ := div_eq_mul_inv _ _

/-- **Mellin inversion on `Re s = 2`**: expresses `∑' n, Λ(n) φ(n)` as the vertical line integral
of `(-ζ'/ζ(s)) * mellin φ s` along `Re s = 2`. -/
theorem tsum_vonMangoldt_testFunction_eq_vertical_two
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    (∑' n : ℕ, (Λ n : ℂ) * φ n) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
          mellin (φ : ℝ → ℂ) ((2 : ℂ) + (t : ℂ) * I) := by
  have hvi : Integrable (fun t : ℝ ↦ mellin (φ : ℝ → ℂ) ((2 : ℂ) + (t : ℂ) * I)) :=
    verticalIntegrable_mellin_testFunction φ 2
  set F : ℕ → ℝ → ℂ := fun n t ↦
    if n = 0 then 0
    else (Λ n : ℂ) * ((n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
      mellin (φ : ℝ → ℂ) ((2 : ℂ) + (t : ℂ) * I))
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hcont : Continuous (fun t : ℝ ↦
          (Λ n : ℂ) * ((n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
            mellin (φ : ℝ → ℂ) ((2 : ℂ) + (t : ℂ) * I))) := by
        refine continuous_const.mul (Continuous.mul ?_ ?_)
        · have heq : (fun t : ℝ ↦ (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))) =
              fun t : ℝ ↦ Complex.exp (Complex.log (n : ℂ) * (-((2 : ℂ) + (t : ℂ) * I))) := by
            ext t
            exact Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn) _
          rw [heq]
          exact Complex.continuous_exp.comp
            (continuous_const.mul (continuous_const.add
              (Complex.continuous_ofReal.mul continuous_const)).neg)
        · exact (differentiable_mellin_testFunction φ).continuous.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      have hdom : Integrable (fun t : ℝ ↦
          ((Λ n : ℝ) * (n : ℝ) ^ (-2 : ℝ)) * ‖mellin (φ : ℝ → ℂ) ((2 : ℂ) + (t : ℂ) * I)‖) :=
        hvi.norm.const_mul _
      refine (hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)).congr
        (Eventually.of_forall fun t ↦ by simp [F, hn])
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hnpow : ‖(n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))‖ = (n : ℝ) ^ (-2 : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp
      rw [hnpow, mul_assoc]
  have hLsum :
      Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (Λ n : ℝ) * (n : ℝ) ^ (-2 : ℝ)) := by
    have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)).norm
    refine h.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.norm_term_eq]
      simp only [hn, ↓reduceIte, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.re_ofNat,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) := by
    set J : ℝ := ∫ t : ℝ, ‖mellin (φ : ℝ → ℂ) ((2 : ℂ) + (t : ℂ) * I)‖
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hLsum.mul_right J)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hpt : ∀ t : ℝ, ‖F n t‖ =
          ((Λ n : ℝ) * (n : ℝ) ^ (-2 : ℝ)) * ‖mellin (φ : ℝ → ℂ) ((2 : ℂ) + (t : ℂ) * I)‖ := by
        intro t
        simp only [F, hn, ↓reduceIte, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hnpow : ‖(n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I))‖ = (n : ℝ) ^ (-2 : ℝ) := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
          simp
        rw [hnpow, mul_assoc]
      simp_rw [hpt]
      rw [integral_const_mul]
  have hfub := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hterm : ∀ n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, F n t) = (Λ n : ℂ) * φ n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, ArithmeticFunction.map_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hinv := mellinInv_mellin_eq 2 (φ : ℝ → ℂ) hn_pos
        (mellinConvergent_testFunction φ 2) (verticalIntegrable_mellin_testFunction φ 2)
        φ.continuous.continuousAt
      have hmellinInv : mellinInv 2 (mellin (φ : ℝ → ℂ)) (n : ℝ) =
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
            (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
              mellin (φ : ℝ → ℂ) ((2 : ℂ) + (t : ℂ) * I) := by
        rw [mellinInv, one_div, Complex.real_smul, Complex.ofReal_inv]
        simp only [smul_eq_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      rw [hmellinInv] at hinv
      have hint_F : ∫ t : ℝ, F n t = (Λ n : ℂ) * ∫ t : ℝ,
          (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
            mellin (φ : ℝ → ℂ) ((2 : ℂ) + (t : ℂ) * I) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp [F, hn]
      rw [hint_F, ← mul_assoc, mul_comm _ (Λ n : ℂ), mul_assoc, hinv]
  have htsum_pt : ∀ t : ℝ, (∑' n : ℕ, F n t) =
      (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
        mellin (φ : ℝ → ℂ) ((2 : ℂ) + (t : ℂ) * I) := by
    intro t
    set s : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hs1 : 1 < s.re := by simp [s]
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1
    have hnegL : -logDeriv riemannZeta s = LSeries (fun n ↦ (Λ n : ℂ)) s := by
      rw [logDeriv_apply, ← neg_div, ← hL]
    rw [hnegL, LSeries, ← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term]
    · simp only [F, LSeries.term, hn, ↓reduceIte, s]
      rw [Complex.cpow_neg, div_eq_mul_inv]
      ring
  calc (∑' n : ℕ, (Λ n : ℂ) * φ n)
      = ∑' n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, F n t) :=
          tsum_congr fun n ↦ (hterm n).symm
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∑' n : ℕ, ∫ t : ℝ, F n t := tsum_mul_left
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, ∑' n : ℕ, F n t := by rw [hfub]
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
            mellin (φ : ℝ → ℂ) ((2 : ℂ) + (t : ℂ) * I) := by
          congr 1
          exact integral_congr_ae (Eventually.of_forall htsum_pt)

/-! ### 3. Meromorphy, Residues, and Rectangle Shift from `Re s = 2` to `Re s = -1 / 2` -/

/-- The Mellin–zeta integrand `(-ζ'/ζ(s)) * mellin φ s` for the smooth explicit formula. -/
noncomputable def mellinZetaIntegrand
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (s : ℂ) : ℂ :=
  (-logDeriv riemannZeta s) * mellin (φ : ℝ → ℂ) s

@[simp, grind =]
theorem mellinZetaIntegrand_apply
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (s : ℂ) :
    mellinZetaIntegrand φ s = (-logDeriv riemannZeta s) * mellin (φ : ℝ → ℂ) s := by
  rfl

/-- `mellinZetaIntegrand φ` is meromorphic at every complex number `s`. -/
theorem meromorphicAt_mellinZetaIntegrand
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (s : ℂ) :
    MeromorphicAt (mellinZetaIntegrand φ) s := by
  have hm := TauCeti.meromorphic_riemannZeta s
  have hlog : logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z :=
    funext (logDeriv_apply riemannZeta)
  have hld : MeromorphicAt (logDeriv riemannZeta) s := by
    rw [hlog]; exact hm.deriv.div hm
  exact hld.neg.mul ((differentiable_mellin_testFunction φ).analyticAt s).meromorphicAt

/-- Residue of `(-logDeriv f z) * h z` at a point `z₀` where `f` has meromorphic order `n` and
`h` is analytic. -/
theorem residue_neg_logDeriv_mul_of_order {f h : ℂ → ℂ} {z₀ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f z₀) (hn : meromorphicOrderAt f z₀ = (n : WithTop ℤ))
    (hh : AnalyticAt ℂ h z₀) :
    TauCeti.Contour.residue (fun z ↦ (-logDeriv f z) * h z) z₀ = -(n : ℂ) * h z₀ := by
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart hf hn
  have hlogg : AnalyticAt ℂ (logDeriv g) z₀ :=
    AnalyticAt.logDeriv hg_an hg_ne
  have hmero_ld : MeromorphicAt (logDeriv f) z₀ :=
    (((analyticAt_const (v := (n : ℂ))).meromorphicAt.mul
      (TauCeti.Contour.meromorphicAt_sub_inv z₀)).add hlogg.meromorphicAt).congr hgerm.symm
  have hmero : MeromorphicAt (fun z ↦ (-logDeriv f z) * h z) z₀ :=
    hmero_ld.neg.mul hh.meromorphicAt
  have htend : Tendsto (fun z : ℂ ↦ (z - z₀) * ((-logDeriv f z) * h z)) (𝓝[≠] z₀)
      (𝓝 (-(n : ℂ) * h z₀)) := by
    have hcont : ContinuousAt
        (fun z : ℂ ↦ -(n : ℂ) * h z - (z - z₀) * logDeriv g z * h z) z₀ :=
      (continuousAt_const.mul hh.continuousAt).sub
        (((continuousAt_id.sub continuousAt_const).mul hlogg.continuousAt).mul hh.continuousAt)
    have hlim : Tendsto (fun z : ℂ ↦ -(n : ℂ) * h z - (z - z₀) * logDeriv g z * h z) (𝓝[≠] z₀)
        (𝓝 (-(n : ℂ) * h z₀)) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [hgerm, self_mem_nhdsWithin] with z hz (hzne : z ≠ z₀)
    have hsub : z - z₀ ≠ 0 := sub_ne_zero.mpr hzne
    rw [hz]
    field_simp [hsub]
    ring
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero htend

private lemma meromorphicOrderAt_riemannZeta_one_eq :
    meromorphicOrderAt riemannZeta 1 = ((-1 : ℤ) : WithTop ℤ) := by
  have hgerm : riemannZeta =ᶠ[𝓝[≠] (1 : ℂ)] (fun z ↦ (z - 1)⁻¹) * riemannZeta₁ := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact riemannZeta_eq_inv_sub_mul hz
  have hζ₁_an : AnalyticAt ℂ riemannZeta₁ 1 := RiemannZeta.analyticAt_riemannZeta₁ 1
  have hζ₁_ord : meromorphicOrderAt riemannZeta₁ 1 = (0 : WithTop ℤ) := by
    rw [hζ₁_an.meromorphicOrderAt_eq,
      hζ₁_an.analyticOrderAt_eq_zero.mpr (by rw [riemannZeta₁_one]; exact one_ne_zero)]
    rfl
  have hinv_ord : meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) 1 = ((-1 : ℤ) : WithTop ℤ) := by
    have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) 1 := analyticAt_id.sub analyticAt_const
    have hlin_ord : meromorphicOrderAt (fun z : ℂ ↦ z - 1) 1 = ((1 : ℤ) : WithTop ℤ) := by
      rw [hlin.meromorphicOrderAt_eq]
      have ha : analyticOrderAt (fun z : ℂ ↦ z - 1) 1 = 1 := by
        simp
      rw [ha]; rfl
    have heq_inv : (fun z : ℂ ↦ (z - 1)⁻¹) = (fun z : ℂ ↦ z - 1)⁻¹ := rfl
    rw [heq_inv, meromorphicOrderAt_inv, hlin_ord]; rfl
  rw [meromorphicOrderAt_congr hgerm,
    meromorphicOrderAt_mul (TauCeti.Contour.meromorphicAt_sub_inv 1) hζ₁_an.meromorphicAt,
    hinv_ord, hζ₁_ord, add_zero]

private lemma meromorphicOrderAt_riemannZeta_eq_xi_order {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    meromorphicOrderAt riemannZeta ρ =
      ((analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℤ) : WithTop ℤ) := by
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at h0; linarith
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at h1; linarith
  have hG_an : AnalyticAt ℂ Complex.Gammaℝ ρ := by
    have hne : Complex.Gammaℝ ρ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h0
    have h := (Complex.differentiable_Gammaℝ_inv.analyticAt ρ).inv (inv_ne_zero hne)
    exact h.congr (Eventually.of_forall fun z ↦ inv_inv (Complex.Gammaℝ z))
  set P : ℂ → ℂ := fun z ↦ z * (z - 1) * Complex.Gammaℝ z
  have hP_an : AnalyticAt ℂ P ρ :=
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hG_an
  have hP_ne : P ρ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) (Complex.Gammaℝ_ne_zero_of_re_pos h0)
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hgerm : ξ =ᶠ[𝓝[≠] ρ] P * riemannZeta := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds ⟨h0, h1⟩)] with z ⟨hz0, hz1⟩
    have hz0' : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz0; linarith
    have hz1' : z ≠ 1 := fun h ↦ by rw [h, one_re] at hz1; linarith
    have hGz : Complex.Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hz0
    simp only [ξ, P, Pi.mul_apply, TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0' hz1',
      riemannZeta_def_of_ne_zero hz0']
    field_simp [hGz]
  have hP_ord : meromorphicOrderAt P ρ = (0 : WithTop ℤ) := by
    rw [hP_an.meromorphicOrderAt_eq, hP_an.analyticOrderAt_eq_zero.mpr hP_ne]; rfl
  have hξ_an : AnalyticAt ℂ ξ ρ :=
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt ρ
  have hξ_ne_top : analyticOrderAt ξ ρ ≠ ⊤ := by
    intro htop
    have han : AnalyticOnNhd ℂ ξ Set.univ :=
      fun w _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt w
    have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ ρ) (analyticOrderAt_eq_top.mp htop)
    exact ExplicitPrimeAbundancy.zetaEntireCompletion_half_ne_zero (heq (mem_univ (1 / 2 : ℂ)))
  have hξ_ord_eq : meromorphicOrderAt ξ ρ = meromorphicOrderAt riemannZeta ρ := by
    rw [meromorphicOrderAt_congr hgerm,
      meromorphicOrderAt_mul hP_an.meromorphicAt (TauCeti.meromorphic_riemannZeta ρ),
      hP_ord, zero_add]
  rw [← hξ_ord_eq, hξ_an.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hξ_ne_top]
  simp [ξ]

private lemma residue_mellinZetaIntegrand_one (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    TauCeti.Contour.residue (mellinZetaIntegrand φ) 1 = mellin (φ : ℝ → ℂ) 1 := by
  have h := residue_neg_logDeriv_mul_of_order (TauCeti.meromorphic_riemannZeta 1)
    meromorphicOrderAt_riemannZeta_one_eq ((differentiable_mellin_testFunction φ).analyticAt 1)
  change TauCeti.Contour.residue (fun z ↦ (-logDeriv riemannZeta z) * mellin (φ : ℝ → ℂ) z) 1 =
    mellin (φ : ℝ → ℂ) 1
  rw [h]; simp

private lemma residue_mellinZetaIntegrand_xi_zero (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    {ρ : ℂ} (hρ : TauCeti.LFunctions.zetaEntireCompletion ρ = 0) :
    TauCeti.Contour.residue (mellinZetaIntegrand φ) ρ =
      -(analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
        mellin (φ : ℝ → ℂ) ρ := by
  obtain ⟨h0, h1, _⟩ := ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hρ
  have h := residue_neg_logDeriv_mul_of_order (TauCeti.meromorphic_riemannZeta ρ)
    (meromorphicOrderAt_riemannZeta_eq_xi_order h0 h1)
    ((differentiable_mellin_testFunction φ).analyticAt ρ)
  change TauCeti.Contour.residue (fun z ↦ (-logDeriv riemannZeta z) * mellin (φ : ℝ → ℂ) z) ρ = _
  rw [h]
  simp

private lemma sum_zetaZeroIdx_im_mem_Icc_eq_strip (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    (T : ℝ) :
    ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (-T) T).toFinset,
        mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i) =
      ∑ ρ ∈ (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T).toFinset,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
          mellin (φ : ℝ → ℂ) ρ := by
  classical
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hfinI := Complex.finite_zetaZeroIdx_im_mem_Icc (-T) T
  have hfinC := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T
  let Zs : Finset Complex.ZetaZeroSupport := hfinI.toFinset.image Sigma.fst
  have hsigma : hfinI.toFinset = Zs.sigma (fun _ ↦ Finset.univ) := by
    ext ⟨ρ, j⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, and_true, Zs, Finset.mem_image]
    constructor
    · intro hm; exact ⟨⟨ρ, j⟩, hm, rfl⟩
    · rintro ⟨⟨ρ', j'⟩, hm, rfl⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hm ⊢
      rwa [Complex.zetaZeroVal_def, ← Complex.zetaZeroVal_def ⟨ρ', j'⟩]
  have hsum1 : ∑ i ∈ hfinI.toFinset, mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i) =
      ∑ ρ ∈ Zs, (Complex.zetaZeroMult ρ : ℂ) * mellin (φ : ℝ → ℂ) (ρ : ℂ) := by
    rw [hsigma, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp [Complex.zetaZeroVal_def]
  rw [hsum1]
  refine Finset.sum_bij (fun ρ _ ↦ (ρ : ℂ)) (fun ρ hρ ↦ ?_)
    (fun ρ₁ _ ρ₂ _ h ↦ Subtype.ext h) (fun z hz ↦ ?_) (fun ρ _ ↦ ?_)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hρ
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc] at hi
    rw [Set.Finite.mem_toFinset]
    exact ⟨by simpa [Complex.zetaZeroVal_def] using Complex.zetaEntireCompletion_zetaZeroVal i,
      abs_le.mpr (by simpa [Complex.zetaZeroVal_def] using hi)⟩
  · rw [Set.Finite.mem_toFinset] at hz
    have hdiv : MeromorphicOn.divisor ξ Set.univ z ≠ 0 :=
      (Complex.divisor_zetaEntireCompletion_ne_zero_iff z).mpr hz.1
    let ρz : Complex.ZetaZeroSupport := ⟨z, hdiv⟩
    let iz : Complex.ZetaZeroIdx := ⟨ρz, ⟨0, Complex.zetaZeroMult_pos ρz⟩⟩
    have hiz : iz ∈ hfinI.toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
      simpa [iz, ρz, Complex.zetaZeroVal_def] using abs_le.mp hz.2
    exact ⟨ρz, Finset.mem_image.mpr ⟨iz, hiz, rfl⟩, rfl⟩
  · congr 1
    have han : AnalyticOnNhd ℂ ξ Set.univ :=
      fun w _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt w
    have hne_top : analyticOrderAt ξ (ρ : ℂ) ≠ ⊤ := by
      intro htop
      have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ (ρ : ℂ)) (analyticOrderAt_eq_top.mp htop)
      exact ExplicitPrimeAbundancy.zetaEntireCompletion_half_ne_zero (heq (mem_univ (1 / 2 : ℂ)))
    rw [Complex.zetaZeroMult_def, han.meromorphicOn.divisor_apply (mem_univ _),
      (han _ (mem_univ _)).meromorphicOrderAt_eq]
    have hcast : (analyticOrderAt ξ (ρ : ℂ)).map (Nat.cast : ℕ → ℤ) =
        ((analyticOrderNatAt ξ (ρ : ℂ) : ℤ) : WithTop ℤ) := by
      rw [analyticOrderNatAt, ← ENat.natCast_toNat hne_top]; simp
    rw [hcast, WithTop.untop₀_coe, Int.toNat_natCast]

private lemma integrable_mellinZetaIntegrand_two (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    Integrable (fun t : ℝ ↦ mellinZetaIntegrand φ ((2 : ℂ) + (t : ℂ) * I)) := by
  have hvi := verticalIntegrable_mellin_testFunction φ 2
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  have hbd1 := hC₀ 1 zero_lt_one le_rfl
  rw [show (1 : ℂ) + ((1 : ℝ) : ℂ) = 2 by norm_num, Complex.ofReal_one, inv_one] at hbd1
  have hnorm2 : ‖-logDeriv riemannZeta 2‖ ≤ 1 + |C₀| := by
    have h := norm_add_le (-logDeriv riemannZeta 2 - 1) 1
    rw [sub_add_cancel, norm_one] at h
    linarith [le_abs_self C₀]
  have hld_bd : ∀ t : ℝ, ‖-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ ≤ 1 + |C₀| := fun t ↦ by
    set s : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hs1 : 1 < s.re := by simp [s]
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1
    have hnegL : -logDeriv riemannZeta s = LSeries (fun n ↦ (Λ n : ℂ)) s := by
      rw [logDeriv_apply, ← neg_div, ← hL]
    have hsum2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)).norm
    have hsums := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs1).norm
    have hnorm_eq : ∀ n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) s n‖ =
        ‖LSeries.term (fun k ↦ (Λ k : ℂ)) 2 n‖ := fun n ↦ by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
      simp [s]
    have htsum_le : ‖LSeries (fun n ↦ (Λ n : ℂ)) s‖ ≤
        ∑' n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) 2 n‖ := by
      rw [LSeries]
      exact (norm_tsum_le_tsum_norm hsums).trans_eq (tsum_congr hnorm_eq)
    have h2_eq : (∑' n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) 2 n‖) =
        (-logDeriv riemannZeta 2).re := by
      have hL2 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
        (s := (2 : ℂ)) (by norm_num)
      have hnegL2 : -logDeriv riemannZeta 2 = LSeries (fun n ↦ (Λ n : ℂ)) 2 := by
        rw [logDeriv_apply, ← neg_div, ← hL2]
      have hre2 := congrArg Complex.re hnegL2
      rw [LSeries] at hre2
      have hreal : LSeries (fun n ↦ (Λ n : ℂ)) 2 =
          ((∑' n : ℕ, ‖LSeries.term (fun k ↦ (Λ k : ℂ)) 2 n‖ : ℝ) : ℂ) := by
        rw [LSeries, Complex.ofReal_tsum]
        refine tsum_congr fun n ↦ ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term]
        · rw [LSeries.norm_term_eq]
          simp only [LSeries.term, hn, ↓reduceIte, Complex.re_ofNat, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.ofReal_div,
            Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast, Complex.ofReal_ofNat]
      rw [LSeries] at hreal
      rw [hre2, hreal, Complex.ofReal_re]
    rw [hnegL]
    exact htsum_le.trans (h2_eq.le.trans ((Complex.re_le_norm _).trans hnorm2))
  have hline : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun t : ℝ ↦ mellinZetaIntegrand φ ((2 : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.mul ?_ ((differentiable_mellin_testFunction φ).continuous.comp hline)
    refine Continuous.neg (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have hs1 : ((2 : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; norm_num at this
    have hζne : riemannZeta ((2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp)
    exact ContinuousAt.comp (g := logDeriv riemannZeta)
      (f := fun y : ℝ ↦ (2 : ℂ) + (y : ℂ) * I)
      (AnalyticAt.logDeriv
        (analyticOn_riemannZeta _ hs1) hζne).continuousAt hline.continuousAt
  refine (hvi.norm.const_mul (1 + |C₀|)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only [mellinZetaIntegrand]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hld_bd t) (norm_nonneg _)

/-- Integrability of `mellinZetaIntegrand φ` on the vertical line `Re s = -1 / 2`. -/
theorem integrable_mellinZetaIntegrand_neg_half (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    Integrable (fun t : ℝ ↦ mellinZetaIntegrand φ ((-1 / 2 : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨a, b, ha, _, hab⟩ := exists_Icc_tsupport_subset φ
  obtain ⟨C_φ, hC_φ, hdec⟩ := mellin_testFunction_decay φ ha hab 3
  obtain ⟨C_ζ, hC_ζ, hleft⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_neg_half_le
  set K : ℝ := C_ζ * C_φ * max (a ^ (-1 / 2 : ℝ)) (b ^ (-1 / 2 : ℝ))
  have hline : Continuous (fun t : ℝ ↦ (-1 / 2 : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun t : ℝ ↦ mellinZetaIntegrand φ ((-1 / 2 : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.mul ?_ ((differentiable_mellin_testFunction φ).continuous.comp hline)
    refine Continuous.neg (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have hs1 : ((-1 / 2 : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; norm_num at this
    have hζne : riemannZeta ((-1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
      RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero
        (by simp; norm_num) (by simp; norm_num)
    exact ContinuousAt.comp (g := logDeriv riemannZeta)
      (f := fun y : ℝ ↦ (-1 / 2 : ℂ) + (y : ℂ) * I)
      (AnalyticAt.logDeriv
        (analyticOn_riemannZeta _ hs1) hζne).continuousAt hline.continuousAt
  refine (integrable_inv_one_add_sq.const_mul (2 * K)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only [mellinZetaIntegrand]
  rw [norm_mul, norm_neg]
  have h1 := hleft t
  have h2 := hdec ((-1 / 2 : ℂ) + (t : ℂ) * I)
  have hre : ((-1 / 2 : ℂ) + (t : ℂ) * I).re = -1 / 2 := by simp
  have him : ((-1 / 2 : ℂ) + (t : ℂ) * I).im = t := by simp
  rw [hre, him] at h2
  have hlog_le : Real.log (|t| + 2) ≤ 2 * (1 + |t|) := by
    have hpos : 0 < |t| + 2 := by positivity
    have hle := Real.log_le_sub_one_of_pos hpos
    linarith [abs_nonneg t]
  have hlog_nn : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hmax_pos : 0 < max (a ^ (-1 / 2 : ℝ)) (b ^ (-1 / 2 : ℝ)) :=
    lt_max_of_lt_left (Real.rpow_pos_of_pos ha _)
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
  calc ‖logDeriv riemannZeta ((-1 / 2 : ℂ) + (t : ℂ) * I)‖ *
        ‖mellin (φ : ℝ → ℂ) ((-1 / 2 : ℂ) + (t : ℂ) * I)‖
      ≤ (C_ζ * Real.log (|t| + 2)) *
          (C_φ * max (a ^ (-1 / 2 : ℝ)) (b ^ (-1 / 2 : ℝ)) / (1 + |t|) ^ 3) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ ≤ (C_ζ * (2 * (1 + |t|))) *
          (C_φ * max (a ^ (-1 / 2 : ℝ)) (b ^ (-1 / 2 : ℝ)) / (1 + |t|) ^ 3) := by gcongr
    _ = 2 * K / (1 + |t|) ^ 2 := by
          dsimp only [K]; field_simp [show (1 + |t|) ≠ 0 by positivity]
    _ ≤ 2 * K / (1 + t ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ = 2 * K * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _

/-- **First contour shift** of the Mellin-zeta integral from `Re s = 2` to `Re s = -1 / 2`,
picking up the pole at `s = 1` and all nontrivial zeros of `ζ`. -/
theorem vertical_two_eq_mellin_one_sub_zeros_add_neg_half
    (φ : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, mellinZetaIntegrand φ ((2 : ℂ) + (t : ℂ) * I)) =
      mellin (φ : ℝ → ℂ) 1 -
        (∑' i : Complex.ZetaZeroIdx, mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i)) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, mellinZetaIntegrand φ ((-1 / 2 : ℂ) + (t : ℂ) * I)) := by
  classical
  obtain ⟨a, b, ha, hab_lt, hab⟩ := exists_Icc_tsupport_subset φ
  have hb : 0 < b := ha.trans hab_lt
  obtain ⟨C_hor, hC_hor, hgood⟩ := RiemannZeta.exists_good_height_and_logDeriv_bound
  obtain ⟨C_φ, hC_φ, hdec⟩ := mellin_testFunction_decay φ ha hab 3
  choose Tseq hT_lo hT_hi hT_no hT_ld using fun k : ℕ ↦
    hgood ((k : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hT_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hT_lo (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hT_bot : Tendsto (fun k ↦ -Tseq k) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hT_top
  -- Finite-rectangle residue identity for each `k : ℕ`:
  have hrect_k : ∀ k : ℕ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ y in (-Tseq k)..(Tseq k), mellinZetaIntegrand φ ((2 : ℂ) + (y : ℂ) * I)) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ y in (-Tseq k)..(Tseq k), mellinZetaIntegrand φ ((-1 / 2 : ℂ) + (y : ℂ) * I)) +
        (2 * (Real.pi : ℂ) * I)⁻¹ *
          ((∫ σ in (-1 / 2 : ℝ)..2,
              mellinZetaIntegrand φ ((σ : ℂ) + ((-Tseq k : ℝ) : ℂ) * I)) -
            (∫ σ in (-1 / 2 : ℝ)..2,
              mellinZetaIntegrand φ ((σ : ℂ) + (Tseq k : ℂ) * I))) =
      mellin (φ : ℝ → ℂ) 1 -
        ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (-Tseq k) (Tseq k)).toFinset,
          mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i) := by
    intro k
    set T' := Tseq k
    have hT'2 : 2 ≤ T' := by linarith [hT_lo k, Nat.cast_nonneg (α := ℝ) k]
    have hT'_pos : 0 < T' := by linarith
    set ξ := TauCeti.LFunctions.zetaEntireCompletion
    set z₀ : ℂ := (-1 / 2 : ℂ) - (T' : ℂ) * I
    set w₀ : ℂ := (2 : ℂ) + (T' : ℂ) * I
    have hz₀_re : z₀.re = -1 / 2 := by simp [z₀]
    have hz₀_im : z₀.im = -T' := by simp [z₀]
    have hw₀_re : w₀.re = 2 := by simp [w₀]
    have hw₀_im : w₀.im = T' := by simp [w₀]
    set U : Set ℂ := Set.Ioo (-1 : ℝ) 3 ×ℂ Set.Ioo (-(T' + 1)) (T' + 1)
    have hU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
    have hRU : Complex.Rectangle z₀ w₀ ⊆ U := by
      intro s hs
      rw [Complex.Rectangle, Complex.mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
        Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)] at hs
      exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
        ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
    have hfinU := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip (T' + 1)
    have hfinT := ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T'
    set S_z : Finset ℂ := hfinU.toFinset
    set S : Finset ℂ := insert 1 S_z
    have hS_avoid : ∀ s ∈ S, s ∉ frontier (Complex.Rectangle z₀ w₀) := by
      intro s hs hfr
      rw [Complex.frontier_rectangle, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
        Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)] at hfr
      rcases Finset.mem_insert.mp hs with rfl | hs''
      · rcases hfr with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> simp at h <;> linarith
      · have hξ0 : ξ s = 0 := (hfinU.mem_toFinset.mp hs'').1
        obtain ⟨hre0, hre1, hζ0⟩ :=
          ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hξ0
        rcases hfr with ⟨_, h | h⟩ | ⟨h | h, _⟩
        · exact hT_no k s hζ0 (by rw [h, abs_neg, abs_of_pos hT'_pos])
        · simp only [Set.mem_singleton_iff] at h
          exact hT_no k s hζ0 (by rw [h, abs_of_pos hT'_pos])
        · linarith
        · simp only [Set.mem_singleton_iff] at h; linarith
    have hdiff : DifferentiableOn ℂ (mellinZetaIntegrand φ) (U \ (S : Set ℂ)) := by
      intro s ⟨hsU, hsS⟩
      have hs1 : s ≠ 1 := fun h ↦ hsS (by simp [S, h])
      have hζ_ne : riemannZeta s ≠ 0 := by
        intro hζ0
        by_cases hre : 0 < s.re
        · have hξ0 :=
            ExplicitPrimeAbundancy.zetaEntireCompletion_eq_zero_of_riemannZeta_eq_zero hζ0 hre
          have him : |s.im| ≤ T' + 1 := abs_le.mpr ⟨hsU.2.1.le, hsU.2.2.le⟩
          exact hsS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (hfinU.mem_toFinset.mpr ⟨hξ0, him⟩)))
        · push Not at hre
          exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero
            (by linarith [hsU.1.1]) hre hζ0
      have hld : DifferentiableAt ℂ (logDeriv riemannZeta) s :=
        (AnalyticAt.logDeriv
          (analyticOn_riemannZeta s hs1) hζ_ne).differentiableAt
      exact (hld.neg.mul (differentiable_mellin_testFunction φ s)).differentiableWithinAt
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU hdiff
      (fun s _ _ ↦ meromorphicAt_mellinZetaIntegrand φ s)
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun t _ ↦ hRU (Complex.rectBoundary_mem_rectangle t))
      (by simp)
      (fun t _ hmem ↦ hS_avoid _ (Finset.mem_coe.mp hmem) (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
    have hcont_fr : ContinuousOn (mellinZetaIntegrand φ) (frontier (Complex.Rectangle z₀ w₀)) :=
      (hdiff.mono fun s hs ↦ ⟨hRU ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hs),
        fun hsS ↦ hS_avoid s (Finset.mem_coe.mp hsS) hs⟩).continuousOn
    rw [Complex.integral_rectBoundary hcont_fr, hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hres
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero
    set I_bot : ℂ := ∫ σ in (-1 / 2 : ℝ)..2, mellinZetaIntegrand φ ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)
    set I_top : ℂ := ∫ σ in (-1 / 2 : ℝ)..2, mellinZetaIntegrand φ ((σ : ℂ) + (T' : ℂ) * I)
    set I_right : ℂ := ∫ y in (-T')..T', mellinZetaIntegrand φ ((2 : ℂ) + (y : ℂ) * I)
    set I_left : ℂ := ∫ y in (-T')..T', mellinZetaIntegrand φ ((-1 / 2 : ℂ) + (y : ℂ) * I)
    have hres' : I_bot - I_top + I * I_right - I * I_left =
        2 * (Real.pi : ℂ) * I *
          ∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 s *
            TauCeti.Contour.residue (mellinZetaIntegrand φ) s := by
      simpa only [I_bot, I_top, I_right, I_left, smul_eq_mul, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hres
    have hLHS :
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left +
          (2 * (Real.pi : ℂ) * I)⁻¹ * (I_bot - I_top) =
        (I_bot - I_top + I * I_right - I * I_left) / (2 * (Real.pi : ℂ) * I) := by
      push_cast; field_simp [hpi, I_ne_zero]; ring
    change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left +
        (2 * (Real.pi : ℂ) * I)⁻¹ * (I_bot - I_top) = _
    rw [hLHS, hres', mul_div_cancel_left₀ _ h2piI]
    have h1_not : (1 : ℂ) ∉ S_z := by
      intro h1z
      have hξ1 : ξ 1 = 0 := (hfinU.mem_toFinset.mp h1z).1
      obtain ⟨_, hlt, _⟩ := ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hξ1
      simp at hlt
    have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 1 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one
        ⟨⟨by simp [hz₀_re]; norm_num, by simp [hw₀_re]⟩,
          ⟨by simp [hz₀_im]; linarith, by simp [hw₀_im]; linarith⟩⟩
    rw [Finset.sum_insert h1_not, hw1, one_mul, residue_mellinZetaIntegrand_one φ]
    have hsum_z :
        ∑ ρ ∈ S_z, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 ρ *
            TauCeti.Contour.residue (mellinZetaIntegrand φ) ρ =
          -(∑ ρ ∈ hfinT.toFinset,
            (analyticOrderNatAt ξ ρ : ℂ) * mellin (φ : ℝ → ℂ) ρ) := by
      rw [← Finset.sum_neg_distrib]
      have hsub : hfinT.toFinset ⊆ S_z := fun ρ hρ ↦ by
        rw [hfinT.mem_toFinset] at hρ
        exact hfinU.mem_toFinset.mpr ⟨hρ.1, by linarith [hρ.2]⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hξ0, him⟩ := hfinT.mem_toFinset.mp hρ
        obtain ⟨hre0, hre1, hζ0⟩ :=
          ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hξ0
        have him_lt : |ρ.im| < T' := lt_of_le_of_ne him (hT_no k ρ hζ0)
        have hwρ : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 ρ = 1 :=
          TauCeti.Contour.windingNumber_rectBoundary_eq_one
            ⟨⟨by rw [hz₀_re]; linarith, by rw [hw₀_re]; linarith⟩,
              ⟨by rw [hz₀_im]; linarith [(abs_lt.mp him_lt).1],
                by rw [hw₀_im]; linarith [(abs_lt.mp him_lt).2]⟩⟩
        rw [hwρ, one_mul, residue_mellinZetaIntegrand_xi_zero φ hξ0, neg_mul]
      · intro ρ hρS hρT
        obtain ⟨hξ0, _⟩ := hfinU.mem_toFinset.mp hρS
        have hgt : T' < |ρ.im| := by
          by_contra hle; push Not at hle
          exact hρT (hfinT.mem_toFinset.mpr ⟨hξ0, hle⟩)
        have hout : ρ ∉ Complex.Rectangle z₀ w₀ := by
          intro hmem
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
            Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)] at hmem
          linarith [abs_le.mpr hmem.2]
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hout, zero_mul]
    rw [hsum_z, ← sum_zetaZeroIdx_im_mem_Icc_eq_strip φ T']
    ring
  -- Pass to `k → ∞`:
  -- 1. Right vertical integral tends to `∫ t, mellinZetaIntegrand φ (2 + t * I)`
  have hR_tend : Tendsto (fun k : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y in (-Tseq k)..(Tseq k), mellinZetaIntegrand φ ((2 : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, mellinZetaIntegrand φ ((2 : ℂ) + (t : ℂ) * I))) :=
    (MeasureTheory.intervalIntegral_tendsto_integral (integrable_mellinZetaIntegrand_two φ)
      hT_bot hT_top).const_mul _
  -- 2. Left vertical integral tends to `∫ t, mellinZetaIntegrand φ (-1/2 + t * I)`
  have hL_tend : Tendsto (fun k : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y in (-Tseq k)..(Tseq k), mellinZetaIntegrand φ ((-1 / 2 : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, mellinZetaIntegrand φ ((-1 / 2 : ℂ) + (t : ℂ) * I))) :=
    (MeasureTheory.intervalIntegral_tendsto_integral (integrable_mellinZetaIntegrand_neg_half φ)
      hT_bot hT_top).const_mul _
  -- 3. Horizontal edges tend to `0`:
  set M_strip : ℝ := max (max (a ^ (-1 / 2 : ℝ)) (a ^ (2 : ℝ)))
      (max (b ^ (-1 / 2 : ℝ)) (b ^ (2 : ℝ)))
  have hM_strip_pos : 0 < M_strip :=
    lt_max_of_lt_left (lt_max_of_lt_left (Real.rpow_pos_of_pos ha _))
  have hmax_strip : ∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 2 → max (a ^ σ) (b ^ σ) ≤ M_strip := by
    intro σ hlo hhi
    have ha_s : a ^ σ ≤ M_strip := by
      rcases le_or_gt 1 a with ha1 | ha1
      · exact (Real.rpow_le_rpow_of_exponent_le ha1 hhi).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1.le hlo).trans
          ((le_max_left _ _).trans (le_max_left _ _))
    have hb_s : b ^ σ ≤ M_strip := by
      rcases le_or_gt 1 b with hb1 | hb1
      · exact (Real.rpow_le_rpow_of_exponent_le hb1 hhi).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · exact (Real.rpow_le_rpow_of_exponent_ge hb hb1.le hlo).trans
          ((le_max_left _ _).trans (le_max_right _ _))
    exact max_le ha_s hb_s
  have hH_tend : Tendsto (fun k : ℕ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
      ((∫ σ in (-1 / 2 : ℝ)..2,
          mellinZetaIntegrand φ ((σ : ℂ) + ((-Tseq k : ℝ) : ℂ) * I)) -
        (∫ σ in (-1 / 2 : ℝ)..2,
          mellinZetaIntegrand φ ((σ : ℂ) + (Tseq k : ℂ) * I)))) atTop (𝓝 0) := by
    set K_H : ℝ := (2 * Real.pi)⁻¹ * (5 * C_hor * C_φ * M_strip)
    have hdom_tend : Tendsto (fun k : ℕ ↦ K_H / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm (fun k ↦ ?_) hdom_tend
    set T' := Tseq k
    have hT'_ge : (k : ℝ) + 2 ≤ T' := hT_lo k
    have hT'_pos : 0 < T' := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlog_le : Real.log ((k : ℝ) + 2) ≤ 1 + T' := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)
      linarith
    have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hhor_edge : ∀ y : ℝ, |y| = T' →
        (∀ σ : ℝ, (-1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
          ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤
            C_hor * (Real.log ((k : ℝ) + 2)) ^ 2) →
        ‖∫ σ in (-1 / 2 : ℝ)..2, mellinZetaIntegrand φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤
          (5 / 2 : ℝ) * C_hor * C_φ * M_strip / ((k : ℝ) + 2) := by
      intro y hy hld_y
      have hpt : ∀ σ ∈ Set.uIoc (-1 / 2 : ℝ) 2,
          ‖mellinZetaIntegrand φ ((σ : ℂ) + (y : ℂ) * I)‖ ≤
            C_hor * C_φ * M_strip / ((k : ℝ) + 2) := by
        intro σ hσ
        rw [Set.uIoc_of_le (by norm_num)] at hσ
        dsimp only [mellinZetaIntegrand]
        rw [norm_mul, norm_neg]
        have h1 := hld_y σ hσ.1.le (by linarith [hσ.2])
        have h2 := hdec ((σ : ℂ) + (y : ℂ) * I)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, add_im, mul_im, zero_add, hy] at h2
        have hms := hmax_strip σ hσ.1.le hσ.2
        have hsq_le : (Real.log ((k : ℝ) + 2)) ^ 2 ≤ (1 + T') ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog_le 2
        calc ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ *
              ‖mellin (φ : ℝ → ℂ) ((σ : ℂ) + (y : ℂ) * I)‖
            ≤ (C_hor * (Real.log ((k : ℝ) + 2)) ^ 2) *
                (C_φ * max (a ^ σ) (b ^ σ) / (1 + T') ^ 3) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ ≤ (C_hor * (1 + T') ^ 2) * (C_φ * M_strip / (1 + T') ^ 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq_le hC_hor.le)
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hms hC_φ.le) (by positivity))
                (by positivity) (by positivity)
          _ = C_hor * C_φ * M_strip / (1 + T') := by
              field_simp [show (1 + T') ≠ 0 by positivity]
          _ ≤ C_hor * C_φ * M_strip / ((k : ℝ) + 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have hlen : |(2 : ℝ) - (-1 / 2 : ℝ)| = 5 / 2 := by norm_num
      rw [hlen] at hnorm
      exact hnorm.trans_eq (by ring)
    have hbot_bd := hhor_edge (-T') (by rw [abs_neg, abs_of_pos hT'_pos]) fun σ h1 h2 ↦ by
      have heq : (σ : ℂ) + ((-T' : ℝ) : ℂ) * I = (σ : ℂ) - (T' : ℂ) * I := by push_cast; ring
      rw [heq]; exact (hT_ld k σ h1 h2).2
    have htop_bd := hhor_edge T' (abs_of_pos hT'_pos) fun σ h1 h2 ↦ (hT_ld k σ h1 h2).1
    have hnorm_2piI : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [norm_mul, hnorm_2piI]
    calc (2 * Real.pi)⁻¹ * ‖(∫ σ in (-1 / 2 : ℝ)..2,
            mellinZetaIntegrand φ ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ σ in (-1 / 2 : ℝ)..2, mellinZetaIntegrand φ ((σ : ℂ) + (T' : ℂ) * I))‖
        ≤ (2 * Real.pi)⁻¹ * (‖∫ σ in (-1 / 2 : ℝ)..2,
            mellinZetaIntegrand φ ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)‖ +
          ‖∫ σ in (-1 / 2 : ℝ)..2, mellinZetaIntegrand φ ((σ : ℂ) + (T' : ℂ) * I)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (2 * Real.pi)⁻¹ * ((5 / 2 : ℝ) * C_hor * C_φ * M_strip / ((k : ℝ) + 2) +
            (5 / 2 : ℝ) * C_hor * C_φ * M_strip / ((k : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hbot_bd htop_bd) (by positivity)
      _ = K_H / ((k : ℝ) + 2) := by dsimp only [K_H]; ring
  -- 4. Zero sum tends to `∑' i : ZetaZeroIdx, mellin φ (zetaZeroVal i)`
  have hZ_tend : Tendsto (fun k : ℕ ↦
      ∑ i ∈ (Complex.finite_zetaZeroIdx_im_mem_Icc (-Tseq k) (Tseq k)).toFinset,
        mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i))
      atTop (𝓝 (∑' i : Complex.ZetaZeroIdx, mellin (φ : ℝ → ℂ) (Complex.zetaZeroVal i))) := by
    have hexh : Tendsto (fun k : ℕ ↦
        (Complex.finite_zetaZeroIdx_im_mem_Icc (-Tseq k) (Tseq k)).toFinset) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro S
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (hT_top.eventually_ge_atTop (∑ i ∈ S, |(Complex.zetaZeroVal i).im|))
      refine ⟨N, fun k hk i hi ↦ ?_⟩
      have hle : |(Complex.zetaZeroVal i).im| ≤ ∑ j ∈ S, |(Complex.zetaZeroVal j).im| :=
        Finset.single_le_sum (f := fun j : Complex.ZetaZeroIdx ↦ |(Complex.zetaZeroVal j).im|)
          (fun j _ ↦ abs_nonneg _) hi
      have hTk : |(Complex.zetaZeroVal i).im| ≤ Tseq k := hle.trans (hN k hk)
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
      exact abs_le.mp hTk
    exact (summable_mellin_zetaZeroVal φ).hasSum.comp hexh
  -- Combine the limits via uniqueness of limits in `ℂ`!
  have hlhs_tend := (hR_tend.sub hL_tend).add hH_tend
  have hrhs_tend := (tendsto_const_nhds (x := mellin (φ : ℝ → ℂ) 1)).sub hZ_tend
  have heq_lim := tendsto_nhds_unique (hrhs_tend.congr fun k ↦ (hrect_k k).symm) hlhs_tend
  linear_combination -heq_lim

end Papers.arxiv_2205_04576
