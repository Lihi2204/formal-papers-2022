module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "A
   regularized Newton method for $\ell_q$-norm composite optimization problems",
   arXiv:2203.02957, https://arxiv.org/abs/2203.02957. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02957.Defs
public import Papers.arxiv_2203_02957.SubdiffKL
public import Papers.arxiv_2203_02957.AlgorithmProps
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Regularized Newton Direction and Step-Size Bounds for HpgSRN (`arXiv:2203.02957`)

Formalization of Remark 3.2(c), Lemma 4.1, Assumption 4.1, and Lemma 4.2 from Yuqia Wu,
Shaohua Pan, and Xiaoqi Yang, *"A regularized Newton method for $\ell_q$-norm composite
optimization problems"*, `arXiv:2203.02957` (`HpgSRN.tex`).

## Main declarations

- **Remark 3.2(c)**: `norm_mul_minEig_le_norm_apply`, `regHessianSub_posDef_of_grad_ne_zero`,
  `exists_armijo_step`.
- **Lemma 4.1 (`lemma-bound`)**: `norm_r_ge_varpi_div_four_mul_norm_sub`,
  `norm_r_ge_varpi_div_four_mul_norm_x_sub`, `norm_r_pos_of_mem_K2`,
  `inner_r_dSub_neg_of_mem_K2`, `norm_d_le_inv_b2_mul_norm_r_rpow`,
  `exists_rMax_bounds_of_mem_K2`.
- **Assumption 4.1 (`ass1`) & Lemma 4.2 (`ls-Newton`)**:
  `exists_lipschitzOn_hessian_f_of_isCompact`, `hessianSub_lipschitz_on_ball`,
  `armijo_rhs_lower_bound`, `exists_alpha_lower_bound`.

## Source correspondence

- Remark 3.2(c) (`HpgSRN.tex:643-660`): `norm_mul_minEig_le_norm_apply`,
  `regHessianSub_posDef_of_grad_ne_zero`, `exists_armijo_step`, `norm_r_pos_of_mem_K2`,
  `inner_r_dSub_neg_of_mem_K2`.
-  (`HpgSRN.tex:1014-1087`): `norm_r_ge_varpi_div_four_mul_norm_sub`,
  `norm_r_ge_varpi_div_four_mul_norm_x_sub`, `norm_d_le_inv_b2_mul_norm_r_rpow`,
  `exists_rMax_bounds_of_mem_K2`.
- ,  (`HpgSRN.tex:1089-1173`):
  `exists_lipschitzOn_hessian_f_of_isCompact`, `hessianSub_lipschitz_on_ball`,
  `armijo_rhs_lower_bound`, `exists_alpha_lower_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_02957

open scoped RealInnerProductSpace NNReal Matrix
open Filter Topology Set

/-! ### Private Helpers -/

private lemma sign_mul_sign_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    Real.sign t * Real.sign t = 1 := by
  rcases lt_or_gt_of_ne ht with h | h
  · simp [Real.sign_of_neg h]
  · simp [Real.sign_of_pos h]

private lemma sign_eq_const_near {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ s in 𝓝 t, Real.sign s = Real.sign t ∧ s ≠ 0 := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact Filter.Eventually.mono (Iio_mem_nhds hlt) fun s (hs : s < 0) ↦
      ⟨by simp [Real.sign_of_neg hs, Real.sign_of_neg hlt], hs.ne⟩
  · exact Filter.Eventually.mono (Ioi_mem_nhds hgt) fun s (hs : 0 < s) ↦
      ⟨by simp [Real.sign_of_pos hs, Real.sign_of_pos hgt], hs.ne'⟩

private lemma hasDerivAt_abs_rpow_of_ne {p t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * Real.sign t * |t| ^ (p - 1)) t := by
  have hpow := Real.hasDerivAt_rpow_const (p := p) (Or.inl (abs_ne_zero.2 ht))
  rcases lt_or_gt_of_ne ht with h | h
  · refine (hpow.comp t (hasDerivAt_abs_neg h)).congr_deriv ?_
    rw [Real.sign_of_neg h]; ring
  · refine (hpow.comp t (hasDerivAt_abs_pos h)).congr_deriv ?_
    rw [Real.sign_of_pos h]; ring

private lemma hasDerivAt_sign_abs_rpow_of_ne {p t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.sign s * |s| ^ p) (p * |t| ^ (p - 1)) t := by
  have h1 := (hasDerivAt_abs_rpow_of_ne (p := p) ht).const_mul (Real.sign t)
  have hev : (fun s : ℝ ↦ Real.sign t * |s| ^ p) =ᶠ[𝓝 t]
      (fun s : ℝ ↦ Real.sign s * |s| ^ p) :=
    (sign_eq_const_near ht).mono fun s ⟨hsign, _⟩ ↦ by rw [← hsign]
  refine (h1.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  calc Real.sign t * (p * Real.sign t * |t| ^ (p - 1))
      = p * (Real.sign t * Real.sign t) * |t| ^ (p - 1) := by ring
    _ = p * |t| ^ (p - 1) := by rw [sign_mul_sign_of_ne_zero ht, mul_one]

private noncomputable def toDualSymmCLM (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : (E →L[ℝ] ℝ) →L[ℝ] E where
  toFun := (InnerProductSpace.toDual ℝ E).symm
  map_add' x y := map_add _ x y
  map_smul' c x := by simp
  cont := (InnerProductSpace.toDual ℝ E).symm.continuous

private lemma mem_proxMap_coord_isMinOn {n : ℕ} {q lam μ : ℝ} (hμ : 0 < μ)
    {y yBar : EuclideanSpace ℝ (Fin n)}
    (hy : yBar ∈ proxMap (fun z ↦ lam * lqQuasiNormPow q z) μ⁻¹ y) :
    ∀ i : Fin n, IsMinOn (h1D q lam μ (y.ofLp i)) Set.univ (yBar.ofLp i) := by
  intro i t _; rw [Set.mem_ofPred_eq]
  set z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if j = i then t else yBar.ofLp j
  have hmin := (mem_proxMap_iff (inv_pos.2 hμ)).1 hy z
  rw [show (2 * μ⁻¹)⁻¹ = μ / 2 by field_simp [hμ.ne']] at hmin
  have hnorm_eq : ∀ w : EuclideanSpace ℝ (Fin n),
      ‖w - y‖ ^ 2 = (w.ofLp i - y.ofLp i) ^ 2 +
        ∑ j ∈ Finset.univ.erase i, (w.ofLp j - y.ofLp j) ^ 2 := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ ‖(w - y).ofLp j‖ ^ 2) (Finset.mem_univ i)]
    simp [Real.norm_eq_abs]
  have hg_eq : ∀ w : EuclideanSpace ℝ (Fin n),
      lqQuasiNormPow q w = |w.ofLp i| ^ q + ∑ j ∈ Finset.univ.erase i, |w.ofLp j| ^ q := fun w ↦ by
    rw [lqQuasiNormPow_def, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ |w.ofLp j| ^ q) (Finset.mem_univ i)]
  have hsum1 : ∑ j ∈ Finset.univ.erase i, (z.ofLp j - y.ofLp j) ^ 2 =
      ∑ j ∈ Finset.univ.erase i, (yBar.ofLp j - y.ofLp j) ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by simp [z, (Finset.mem_erase.1 hj).1]
  have hsum2 : ∑ j ∈ Finset.univ.erase i, |z.ofLp j| ^ q =
      ∑ j ∈ Finset.univ.erase i, |yBar.ofLp j| ^ q :=
    Finset.sum_congr rfl fun j hj ↦ by simp [z, (Finset.mem_erase.1 hj).1]
  rw [hnorm_eq yBar, hnorm_eq z, hsum1, hg_eq yBar, hg_eq z, hsum2,
    show z.ofLp i = t by simp [z], mul_add, mul_add, mul_add, mul_add] at hmin
  simp only [h1D_def]; linarith

/-! ### Remark 3.2(c): Well-Definedness of Regularized Newton Step & Armijo Line Search -/

/-- Rayleigh lower bound on operator application: `minEig T * ‖v‖ ≤ ‖T v‖` for any continuous
linear operator `T : E →L[ℝ] E` on a real inner product space (Remark 3.2(c)). -/
theorem norm_mul_minEig_le_norm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (v : E) : minEig T * ‖v‖ ≤ ‖T v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hquad := minEig_mul_norm_sq_le T v
    have hcs : ⟪T v, v⟫ ≤ ‖T v‖ * ‖v‖ := real_inner_le_norm (T v) v
    have hsq : minEig T * ‖v‖ * ‖v‖ ≤ ‖T v‖ * ‖v‖ := by
      calc minEig T * ‖v‖ * ‖v‖ = minEig T * ‖v‖ ^ 2 := by ring
        _ ≤ ⟪T v, v⟫ := hquad
        _ ≤ ‖T v‖ * ‖v‖ := hcs
    exact le_of_mul_le_mul_right hsq hv_pos

/-- Positive definiteness and bijectivity of the regularized subspace Hessian `G_S(u)` when
`S.Nonempty`, `1 < b₁`, `0 < b₂`, and `∇ F_S(u) ≠ 0`, together with unique solvability
of `G_S(u) du = -∇ F_S(u)` and strict descent `⟪∇ F_S(u), du⟫ < 0` (Remark 3.2(c)). -/
theorem regHessianSub_posDef_of_grad_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {q lam b₁ b₂ σ : ℝ} {S : Finset (Fin n)}
    (hS : S.Nonempty) (hb₁ : 1 < b₁) (hb₂ : 0 < b₂)
    {u : EuclideanSpace ℝ S} (hgrad : gradient (objectiveSub A f q lam S) u ≠ 0) :
    let G := regHessianSub A f q lam b₁ b₂ σ S u
    let r := gradient (objectiveSub A f q lam S) u
    0 < minEig G ∧ Function.Bijective G ∧
      ∃! du : EuclideanSpace ℝ S, G du = -r ∧ ⟪r, du⟫ < 0 := by
  intro G r
  have hminEig_ge := le_minEig_regHessianSub A f q lam b₁ b₂ σ hS u
  have hz_nn : 0 ≤ zetaSub A f q lam S u := zetaSub_nonneg A f q lam S u
  have hb1_pos : 0 < b₁ - 1 := sub_pos.2 hb₁
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.2 hgrad
  have hrpow_pos : 0 < ‖r‖ ^ σ := Real.rpow_pos_of_pos hr_pos σ
  have hminEig_pos : 0 < minEig G := by
    change 0 < minEig (regHessianSub A f q lam b₁ b₂ σ S u)
    nlinarith
  have hinj : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hle := norm_mul_minEig_le_norm_apply G v
    rw [hv, norm_zero] at hle
    exact (mul_pos hminEig_pos (norm_pos_iff.2 hv0)).not_ge hle
  have hbij : Function.Bijective G :=
    (G.toLinearMap.injective_iff_surjective).1 hinj |> fun hsurj ↦ ⟨hinj, hsurj⟩
  refine ⟨hminEig_pos, hbij, ?_⟩
  obtain ⟨du, hdu⟩ := hbij.2 (-r)
  have hdu_ne : du ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_eq_neg] at hdu
    exact hgrad hdu
  have hinner_neg : ⟪r, du⟫ < 0 := by
    have h1 : ⟪r, du⟫ = -⟪G du, du⟫ := by rw [hdu, inner_neg_left, neg_neg]
    have h2 : 0 < minEig G * ‖du‖ ^ 2 := mul_pos hminEig_pos (sq_pos_of_pos (norm_pos_iff.2 hdu_ne))
    linarith [minEig_mul_norm_sq_le G du]
  refine ⟨du, ⟨hdu, hinner_neg⟩, fun du' ⟨hdu', _⟩ ↦ hinj (hdu'.trans hdu.symm)⟩

/-- Finite termination of the Armijo line search (3.5) along any descent direction `du` of `F_S` at
a point `u` with all coordinates nonzero (Remark 3.2(c)). -/
theorem exists_armijo_step {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f)
    {q lam varrho β : ℝ}
    (hvarrho : varrho ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {S : Finset (Fin n)} {u du : EuclideanSpace ℝ S}
    (hu : ∀ i : S, u.ofLp i ≠ 0)
    (hdesc : ⟪gradient (objectiveSub A f q lam S) u, du⟫ < 0) :
    ∃ mStep : ℕ,
      objectiveSub A f q lam S (u + β ^ mStep • du) ≤
        objectiveSub A f q lam S u +
          varrho * β ^ mStep * ⟪gradient (objectiveSub A f q lam S) u, du⟫ ∧
      ∀ j < mStep,
        objectiveSub A f q lam S u +
          varrho * β ^ j * ⟪gradient (objectiveSub A f q lam S) u, du⟫ <
        objectiveSub A f q lam S (u + β ^ j • du) := by
  classical
  let φ : ℝ → ℝ := fun t ↦ objectiveSub A f q lam S (u + t • du)
  have hcontAt : ContDiffAt ℝ 2 (objectiveSub A f q lam S) u := contDiffAt_objectiveSub hf lam S hu
  have hfdAt : HasFDerivAt (objectiveSub A f q lam S)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S) (gradient (objectiveSub A f q lam S) u)) u :=
    (hcontAt.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt
  have hline_deriv : HasDerivAt φ ⟪gradient (objectiveSub A f q lam S) u, du⟫ 0 := by
    have haff : HasDerivAt (fun t : ℝ ↦ u + t • du) du (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const du).const_add u
    have hfdAt0 : HasFDerivAt (objectiveSub A f q lam S)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S) (gradient (objectiveSub A f q lam S) u))
        (u + (0 : ℝ) • du) := by
      simpa only [zero_smul, add_zero] using hfdAt
    have hc := hfdAt0.comp_hasDerivAt (0 : ℝ) haff
    simpa [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc
  have hslope_tendsto :
      Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[≠] 0)
        (𝓝 ⟪gradient (objectiveSub A f q lam S) u, du⟫) := by
    rw [hasDerivAt_iff_tendsto_slope] at hline_deriv
    refine hline_deriv.congr fun t ↦ ?_
    rw [slope_def_field, sub_zero]
  have hthreshold : ⟪gradient (objectiveSub A f q lam S) u, du⟫ <
      varrho * ⟪gradient (objectiveSub A f q lam S) u, du⟫ := by
    have h1 : 0 < (1 - varrho) * (-⟪gradient (objectiveSub A f q lam S) u, du⟫) :=
      mul_pos (sub_pos.2 (hvarrho.2.trans (by norm_num))) (neg_pos.2 hdesc)
    linarith
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.1
    (hslope_tendsto (Iio_mem_nhds hthreshold))
  have hβ_pos : 0 < β := hβ.1
  have hpow_tendsto : Tendsto (fun m : ℕ ↦ β ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ_pos.le hβ.2
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hpow_tendsto (Metric.ball_mem_nhds 0 hδ_pos))
  have hgood : ∃ mStep : ℕ,
      objectiveSub A f q lam S (u + β ^ mStep • du) ≤
        objectiveSub A f q lam S u +
          varrho * β ^ mStep * ⟪gradient (objectiveSub A f q lam S) u, du⟫ := by
    refine ⟨M, ?_⟩
    have hm_pos : 0 < β ^ M := pow_pos hβ_pos M
    have hslope_M : (φ (β ^ M) - φ 0) / (β ^ M) <
        varrho * ⟪gradient (objectiveSub A f q lam S) u, du⟫ :=
      hδ_lt ⟨hM M le_rfl, hm_pos.ne'⟩
    have hmul := (div_lt_iff₀ hm_pos).1 hslope_M
    have hφ0 : φ 0 = objectiveSub A f q lam S u := by simp [φ]
    rw [hφ0] at hmul
    dsimp [φ] at hmul
    linarith
  let mStep := Nat.find hgood
  refine ⟨mStep, Nat.find_spec hgood, fun j hj ↦ ?_⟩
  have hfail := Nat.find_min hgood hj
  push Not at hfail
  exact hfail

/-! ### Lemma 4.1: Lower and Upper Bounds on Subspace Gradients and Directions -/

private lemma segment_between_coords_ge {a b : ℝ} (ha : a ≠ 0) (hsame : Real.sign a = Real.sign b) :
    ∀ t ∈ Set.uIcc a b, min |a| |b| ≤ |t| ∧ t ≠ 0 := by
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, Real.sign_zero] at hsame
    rcases lt_or_gt_of_ne ha with h | h
    · rw [Real.sign_of_neg h] at hsame; norm_num at hsame
    · rw [Real.sign_of_pos h] at hsame; norm_num at hsame
  rcases lt_or_gt_of_ne ha with ha_lt | ha_gt <;> rcases lt_or_gt_of_ne hb with hb_lt | hb_gt
  · rw [abs_of_neg ha_lt, abs_of_neg hb_lt]
    intro t ht
    rw [Set.mem_uIcc] at ht
    have ht_neg : t < 0 := ht.elim (fun h ↦ h.2.trans_lt hb_lt) (fun h ↦ h.2.trans_lt ha_lt)
    rw [abs_of_neg ht_neg]
    refine ⟨?_, ht_neg.ne⟩
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact le_trans (min_le_right _ _) (by linarith)
    · exact le_trans (min_le_left _ _) (by linarith)
  · exfalso; rw [Real.sign_of_neg ha_lt, Real.sign_of_pos hb_gt] at hsame; norm_num at hsame
  · exfalso; rw [Real.sign_of_pos ha_gt, Real.sign_of_neg hb_lt] at hsame; norm_num at hsame
  · rw [abs_of_pos ha_gt, abs_of_pos hb_gt]
    intro t ht
    rw [Set.mem_uIcc] at ht
    have ht_pos : 0 < t := ht.elim (fun h ↦ ha_gt.trans_le h.1) (fun h ↦ hb_gt.trans_le h.1)
    rw [abs_of_pos ht_pos]
    refine ⟨?_, ht_pos.ne'⟩
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact le_trans (min_le_left _ _) h1
    · exact le_trans (min_le_right _ _) h1

section Lemma41

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
  {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
  (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)

/-- Coordinatewise and norm lower bound (Lemma 4.1(ii)):
`‖r^k‖ ≥ (ϖ / 4) ‖u^k - ū^k‖` for all `k ∈ K₂`, where `ϖ > 0` is any uniform lower bound on
`ω̄_k` and on active coordinate second derivatives of the 1D proximal subproblem. -/
theorem norm_r_ge_varpi_div_four_mul_norm_sub (hf : ContDiff ℝ 2 f)
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) {varpi : ℝ} (hvarpi_pos : 0 < varpi)
    (hvarpi_coord : ∀ k, ∀ i ∈ support (seq.xBar k),
      varpi ≤ seq.muBar k + lam * q * (q - 1) * |(seq.xBar k).ofLp i| ^ (q - 2))
    {k : ℕ} (hk : k ∈ seq.K2) :
    (varpi / 4) * ‖seq.u k - restrictSubspace (seq.supp k) (seq.xBar k)‖ ≤ ‖seq.r k‖ := by
  have hq_pos : 0 < q := hq.1
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have hsw := (seq.mem_K2_iff).1 hk
  rw [switchingCondition_def] at hsw
  obtain ⟨hsign, hsw_ineq⟩ := hsw
  have hsupp_eq : seq.supp k = support (seq.xBar k) := support_eq_of_signVec_eq hsign
  have hne := seq.x_ne_zero_of_mem_K2 hk
  have hmu_pos : 0 < seq.muBar k := seq.hmuMin.trans_le (muMin_le_muBar seq k)
  have hpg := seq.hpg k
  rw [isPGBacktrackingStep_def] at hpg
  rcases hpg with ⟨_, _, hxBar, _, _⟩
  let uBar : EuclideanSpace ℝ (seq.supp k) := restrictSubspace (seq.supp k) (seq.xBar k)
  have hcoord_abs : ∀ i : seq.supp k, (varpi / 2) * |(seq.u k).ofLp i - uBar.ofLp i| ≤
      |(seq.r k).ofLp i| := fun i ↦ by
    set ui : ℝ := (seq.u k).ofLp i
    set uBari : ℝ := uBar.ofLp i
    have hui_eq : ui = (seq.x k).ofLp i.1 := restrictSubspace_apply _ _ i
    have huBari_eq : uBari = (seq.xBar k).ofLp i.1 := restrictSubspace_apply _ _ i
    have hui_ne : ui ≠ 0 := by rw [hui_eq]; exact mem_support_iff.1 i.2
    have hi_xBar : i.1 ∈ support (seq.xBar k) := hsupp_eq ▸ i.2
    have huBari_ne : uBari ≠ 0 := by rw [huBari_eq]; exact mem_support_iff.1 hi_xBar
    have hsign_i : Real.sign ui = Real.sign uBari := by
      rw [hui_eq, huBari_eq, ← signVec_apply, ← signVec_apply]
      exact congrFun hsign i.1
    let vi : ℝ := ui - (seq.muBar k)⁻¹ * (gradient (psi A f) (seq.x k)).ofLp i.1
    let φ : ℝ → ℝ := fun t ↦
      seq.muBar k * (t - vi) + lam * q * Real.sign t * |t| ^ (q - 1)
    let φ' : ℝ → ℝ := fun t ↦ seq.muBar k + lam * q * (q - 1) * |t| ^ (q - 2)
    have hφ_deriv : ∀ t ≠ 0, HasDerivAt φ (φ' t) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ seq.muBar k * (s - vi)) (seq.muBar k) t := by
        simpa using ((hasDerivAt_id t).sub_const vi).const_mul (seq.muBar k)
      have h2 : HasDerivAt (fun s : ℝ ↦ (lam * q) * (Real.sign s * |s| ^ (q - 1)))
          (lam * q * ((q - 1) * |t| ^ (q - 2))) t := by
        have h2' := (hasDerivAt_sign_abs_rpow_of_ne (p := q - 1) ht).const_mul (lam * q)
        rwa [show q - 1 - 1 = q - 2 by ring] at h2'
      refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp [φ]; ring
      · dsimp [φ']; ring
    have huBari_min : IsMinOn (h1D q lam (seq.muBar k) vi) Set.univ uBari := by
      have hm := mem_proxMap_coord_isMinOn hmu_pos hxBar i.1
      have hvi_eq : (seq.x k - (seq.muBar k)⁻¹ • gradient (psi A f) (seq.x k)).ofLp i.1 = vi := by
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← hui_eq]
      rwa [hvi_eq, ← huBari_eq] at hm
    have hφ_uBar : φ uBari = 0 := by
      have hd1 : HasDerivAt (h1D q lam (seq.muBar k) vi) (φ uBari) uBari := by
        have hlin : HasDerivAt (fun s : ℝ ↦ (seq.muBar k / 2) * (s - vi) ^ 2)
            (seq.muBar k * (uBari - vi)) uBari := by
          simpa [two_mul] using
            ((((hasDerivAt_id uBari).sub_const vi).pow 2).const_mul (seq.muBar k / 2)).congr_deriv
              (by simp; ring)
        have hpow : HasDerivAt (fun s : ℝ ↦ lam * |s| ^ q)
            (lam * (q * Real.sign uBari * |uBari| ^ (q - 1))) uBari :=
          (hasDerivAt_abs_rpow_of_ne (p := q) huBari_ne).const_mul lam
        refine ((hlin.add hpow).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv
          ?_
        · simp [h1D_def]
        · dsimp [φ]; ring
      exact (huBari_min.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hd1
    have hφ_u : φ ui = (seq.r k).ofLp i := by
      have hu_ne : ∀ j : seq.supp k, (seq.u k).ofLp j ≠ 0 := fun j ↦ by
        rw [restrictSubspace_apply]; exact mem_support_iff.1 j.2
      have hx_emb : embedSubspace (seq.supp k) (seq.u k) = seq.x k :=
        embedSubspace_restrictSubspace_eq Subset.rfl
      have hgrad_psi : (gradient (psiSub A f (seq.supp k)) (seq.u k)).ofLp i =
          (gradient (psi A f) (seq.x k)).ofLp i.1 := by
        rw [gradient_psiSub_eq hf (seq.supp k) (seq.u k), restrictSubspace_apply, hx_emb]
      rw [gradient_objectiveSub_apply hf lam (seq.supp k) hu_ne i, hgrad_psi]
      dsimp [φ, vi]
      have hcancel : seq.muBar k * ((seq.muBar k)⁻¹ * (gradient (psi A f) (seq.x k)).ofLp i.1) =
          (gradient (psi A f) (seq.x k)).ofLp i.1 := by field_simp [hmu_pos.ne']
      linarith
    have hseg_lower : ∀ t ∈ Set.uIcc uBari ui, varpi / 2 ≤ φ' t := fun t ht ↦ by
      have hseg := segment_between_coords_ge huBari_ne hsign_i.symm t ht
      have ht_pos : 0 < |t| := abs_pos.2 hseg.2
      have hpow_ge : |t| ^ (q - 2) ≤ (min |uBari| |ui|) ^ (q - 2) :=
        Real.rpow_le_rpow_of_nonpos
          (lt_min (abs_pos.2 huBari_ne) (abs_pos.2 hui_ne))
          hseg.1 (by linarith [hq.2] : q - 2 ≤ 0)
      have hcoeff_nn : 0 ≤ lam * q * (1 - q) :=
        mul_nonneg (mul_nonneg hlam.le hq_pos.le) h1q_pos.le
      have hφ'_t : φ' t = seq.muBar k - lam * q * (1 - q) * |t| ^ (q - 2) := by
        dsimp [φ']; ring
      have hφ'_min : seq.muBar k - lam * q * (1 - q) * (min |uBari| |ui|) ^ (q - 2) ≤ φ' t := by
        rw [hφ'_t]; linarith [mul_le_mul_of_nonneg_left hpow_ge hcoeff_nn]
      rcases le_total |uBari| |ui| with hle | hle
      · rw [min_eq_left hle] at hφ'_min
        have hw := hvarpi_coord k i.1 hi_xBar
        have h1 : seq.muBar k - lam * q * (1 - q) * |uBari| ^ (q - 2) =
            seq.muBar k + lam * q * (q - 1) * |(seq.xBar k).ofLp i.1| ^ (q - 2) := by
          rw [huBari_eq]; ring
        linarith
      · rw [min_eq_right hle] at hφ'_min
        have hmin_x : minAbsNonzero (seq.x k) ≤ |ui| := by
          rw [hui_eq]; exact minAbsNonzero_le i.2
        have hpow_x : |ui| ^ (q - 2) ≤ minAbsNonzero (seq.x k) ^ (q - 2) :=
          Real.rpow_le_rpow_of_nonpos (minAbsNonzero_pos hne.1) hmin_x
            (by linarith [hq.2] : q - 2 ≤ 0)
        have h1 : seq.muBar k - lam * q * (1 - q) * minAbsNonzero (seq.x k) ^ (q - 2) ≤
            seq.muBar k - lam * q * (1 - q) * |ui| ^ (q - 2) := by
          linarith [mul_le_mul_of_nonneg_left hpow_x hcoeff_nn]
        obtain ⟨j, hj, hj_eq⟩ := exists_eq_minAbsNonzero hne.2
        have hw_j := hvarpi_coord k j hj
        rw [hj_eq] at hw_j
        have hsw' : (1 / 2 : ℝ) * (seq.muBar k +
            lam * q * (q - 1) * minAbsNonzero (seq.xBar k) ^ (q - 2)) ≤
            seq.muBar k - lam * q * (1 - q) * minAbsNonzero (seq.x k) ^ (q - 2) := by
          linarith [show seq.muBar k + lam * q * (q - 1) * minAbsNonzero (seq.x k) ^ (q - 2) =
            seq.muBar k - lam * q * (1 - q) * minAbsNonzero (seq.x k) ^ (q - 2) by ring]
        linarith
    have hdiff_ge : (varpi / 2) * |ui - uBari| ≤ |φ ui - φ uBari| := by
      rcases lt_trichotomy uBari ui with hlt | heq | hgt
      · have hsub : Set.Icc uBari ui ⊆ {t : ℝ | t ≠ 0} := fun t ht ↦
          (segment_between_coords_ge huBari_ne hsign_i.symm t
            (Set.uIcc_of_le hlt.le ▸ ht)).2
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
          (fun t ht ↦ (hφ_deriv t (hsub ht)).continuousAt.continuousWithinAt)
          fun t ht ↦ hφ_deriv t (hsub (Ioo_subset_Icc_self ht))
        have hfc : varpi / 2 ≤ φ' c :=
          hseg_lower c (Set.uIcc_of_le hlt.le ▸ Ioo_subset_Icc_self hc)
        have hpos_diff : 0 < ui - uBari := sub_pos.2 hlt
        have heq_mul : φ ui - φ uBari = φ' c * (ui - uBari) := by
          rw [hslope, div_mul_cancel₀ _ hpos_diff.ne']
        rw [abs_of_pos hpos_diff, abs_of_pos (by nlinarith : 0 < φ ui - φ uBari), heq_mul]
        exact mul_le_mul_of_nonneg_right hfc hpos_diff.le
      · simp [heq]
      · have hsub : Set.Icc ui uBari ⊆ {t : ℝ | t ≠ 0} := fun t ht ↦
          (segment_between_coords_ge huBari_ne hsign_i.symm t
            (Set.uIcc_of_ge hgt.le ▸ ht)).2
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hgt
          (fun t ht ↦ (hφ_deriv t (hsub ht)).continuousAt.continuousWithinAt)
          fun t ht ↦ hφ_deriv t (hsub (Ioo_subset_Icc_self ht))
        have hfc : varpi / 2 ≤ φ' c :=
          hseg_lower c (Set.uIcc_of_ge hgt.le ▸ Ioo_subset_Icc_self hc)
        have hpos_diff : 0 < uBari - ui := sub_pos.2 hgt
        have heq_mul : φ uBari - φ ui = φ' c * (uBari - ui) := by
          rw [hslope, div_mul_cancel₀ _ hpos_diff.ne']
        rw [abs_sub_comm ui uBari, abs_of_pos hpos_diff,
          abs_sub_comm (φ ui) (φ uBari), abs_of_pos (by nlinarith : 0 < φ uBari - φ ui), heq_mul]
        exact mul_le_mul_of_nonneg_right hfc hpos_diff.le
    rw [hφ_u, hφ_uBar, sub_zero] at hdiff_ge
    exact hdiff_ge
  have hnorm_half : (varpi / 2) * ‖seq.u k - uBar‖ ≤ ‖seq.r k‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      ← Real.sqrt_sq (by positivity : 0 ≤ varpi / 2), ← Real.sqrt_mul (sq_nonneg _),
      Finset.mul_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hsq : (varpi / 2) ^ 2 * ‖(seq.u k - uBar).ofLp i‖ ^ 2 =
        ((varpi / 2) * |(seq.u k).ofLp i - uBar.ofLp i|) ^ 2 := by
      rw [Real.norm_eq_abs, PiLp.sub_apply, mul_pow, sq_abs]
    have hr : ‖(seq.r k).ofLp i‖ ^ 2 = |(seq.r k).ofLp i| ^ 2 := by
      rw [Real.norm_eq_abs]
    rw [hsq, hr]
    exact pow_le_pow_left₀ (by positivity) (hcoord_abs i) 2
  have hquarter : (varpi / 4) * ‖seq.u k - uBar‖ ≤ (varpi / 2) * ‖seq.u k - uBar‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  exact hquarter.trans hnorm_half

/-- Full-space form of Lemma 4.1(ii): `(ϖ / 4) ‖x^k - x̄^k‖ ≤ ‖r^k‖` for all `k ∈ K₂`. -/
theorem norm_r_ge_varpi_div_four_mul_norm_x_sub (hf : ContDiff ℝ 2 f)
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) {varpi : ℝ} (hvarpi_pos : 0 < varpi)
    (hvarpi_coord : ∀ k, ∀ i ∈ support (seq.xBar k),
      varpi ≤ seq.muBar k + lam * q * (q - 1) * |(seq.xBar k).ofLp i| ^ (q - 2))
    {k : ℕ} (hk : k ∈ seq.K2) :
    (varpi / 4) * ‖seq.x k - seq.xBar k‖ ≤ ‖seq.r k‖ := by
  have hsw := (seq.mem_K2_iff).1 hk
  rw [switchingCondition_def] at hsw
  have hsupp_eq : support (seq.xBar k) = seq.supp k := (support_eq_of_signVec_eq hsw.1).symm
  have hnorm_eq : ‖seq.x k - seq.xBar k‖ =
      ‖seq.u k - restrictSubspace (seq.supp k) (seq.xBar k)‖ := by
    have hx_emb : embedSubspace (seq.supp k) (seq.u k) = seq.x k :=
      embedSubspace_restrictSubspace_eq Subset.rfl
    have hxBar_emb : embedSubspace (seq.supp k) (restrictSubspace (seq.supp k) (seq.xBar k)) =
        seq.xBar k :=
      embedSubspace_restrictSubspace_eq hsupp_eq.le
    calc ‖seq.x k - seq.xBar k‖
        = ‖embedSubspace (seq.supp k) (seq.u k) -
            embedSubspace (seq.supp k) (restrictSubspace (seq.supp k) (seq.xBar k))‖ := by
          rw [hx_emb, hxBar_emb]
      _ = ‖embedSubspace (seq.supp k) (seq.u k - restrictSubspace (seq.supp k) (seq.xBar k))‖ := by
          rw [map_sub]
      _ = ‖seq.u k - restrictSubspace (seq.supp k) (seq.xBar k)‖ :=
          (embedSubspace (seq.supp k)).norm_map _
  rw [hnorm_eq]
  exact norm_r_ge_varpi_div_four_mul_norm_sub seq hf hq hlam hvarpi_pos hvarpi_coord hk

/-- Strict positivity `0 < ‖r^k‖` (hence `r^k ≠ 0`) for all `k ∈ K₂` (Remark 3.2(c) / Lemma 4.1). -/
theorem norm_r_pos_of_mem_K2 (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) {k : ℕ} (hk : k ∈ seq.K2) :
    0 < ‖seq.r k‖ := by
  obtain ⟨LHat, hLHat_pos, hLip⟩ := exists_lipschitzOn_gradient_psi seq hf hbdd hq hlam
  let LT := LTilde tauTilde alphaTilde muMax LHat
  have hLT : ∀ j, seq.muBar j < LT :=
    fun j ↦ muBar_lt_LTilde seq hf hbdd hq hlam hLHat_pos.le hLip j
  obtain ⟨_, varpi, hvarpi_pos, _, hvarpi_coord⟩ := exists_varpi_le_omegaBar seq hbdd hq hlam hLT
  have hge := norm_r_ge_varpi_div_four_mul_norm_x_sub seq hf hq hlam hvarpi_pos hvarpi_coord hk
  have hdiff_pos : 0 < ‖seq.x k - seq.xBar k‖ := norm_sub_pos_iff.2 (seq.hne k)
  exact lt_of_lt_of_le (mul_pos (by positivity) hdiff_pos) hge

/-- Strict descent `⟪r^k, d_{S_k}^k⟫ < 0` for all `k ∈ K₂` (Remark 3.2(c), equation (3.6)). -/
theorem inner_r_dSub_neg_of_mem_K2 (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) {k : ℕ} (hk : k ∈ seq.K2) :
    ⟪seq.r k, seq.dSub k⟫ < 0 := by
  have hsupp : (seq.supp k).Nonempty := support_nonempty_iff.2 (seq.x_ne_zero_of_mem_K2 hk).1
  have hr_pos : 0 < ‖seq.r k‖ := norm_r_pos_of_mem_K2 seq hf hbdd hq hlam hk
  have hr_ne : seq.r k ≠ 0 := norm_ne_zero_iff.1 hr_pos.ne'
  have hd_eq := seq.hd_eq k ((seq.mem_K2_iff).1 hk)
  have hd_ne : seq.dSub k ≠ 0 := by
    intro h0
    have h1 : seq.G k (seq.dSub k) = -seq.r k := hd_eq
    rw [h0, map_zero, zero_eq_neg] at h1
    exact hr_ne h1
  have h1 : ⟪seq.r k, seq.dSub k⟫ = -⟪seq.G k (seq.dSub k), seq.dSub k⟫ := by
    rw [hd_eq, inner_neg_left, neg_neg]
  have hmin := le_minEig_regHessianSub A f q lam b₁ b₂ σ hsupp (seq.u k)
  have hquad := minEig_mul_norm_sq_le (seq.G k) (seq.dSub k)
  have hshift : 0 < (b₁ - 1) * seq.zeta k + b₂ * ‖seq.r k‖ ^ σ := by
    have hznn := zetaSub_nonneg A f q lam (seq.supp k) (seq.u k)
    have hb1pos : 0 < b₁ - 1 := sub_pos.2 seq.hb₁
    have hrpow : 0 < ‖seq.r k‖ ^ σ := Real.rpow_pos_of_pos hr_pos σ
    have h2 : 0 < b₂ * ‖seq.r k‖ ^ σ := mul_pos seq.hb₂ hrpow
    nlinarith
  have hd_sq : 0 < ‖seq.dSub k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hd_ne)
  have hpos : 0 < ⟪seq.G k (seq.dSub k), seq.dSub k⟫ :=
    lt_of_lt_of_le (mul_pos hshift hd_sq)
      ((mul_le_mul_of_nonneg_right hmin hd_sq.le).trans hquad)
  linarith

/-- Direction bound (4.1): `‖d^k‖ = ‖d_{S_k}^k‖` and `‖d^k‖ ≤ b₂⁻¹ ‖r^k‖^{1 - σ}` for all
`k ∈ K₂` (Lemma 4.1(i)). -/
theorem norm_d_le_inv_b2_mul_norm_r_rpow (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) {k : ℕ} (hk : k ∈ seq.K2) :
    ‖seq.d k‖ = ‖seq.dSub k‖ ∧ ‖seq.d k‖ ≤ b₂⁻¹ * ‖seq.r k‖ ^ (1 - σ) := by
  have hsw := (seq.mem_K2_iff).1 hk
  have hd_emb : embedSubspace (seq.supp k) (seq.dSub k) = seq.d k :=
    embedSubspace_restrictSubspace_eq (seq.hd_supp k hsw)
  have hnorm_eq : ‖seq.d k‖ = ‖seq.dSub k‖ := by
    rw [← hd_emb, (embedSubspace (seq.supp k)).norm_map]
  refine ⟨hnorm_eq, ?_⟩
  rw [hnorm_eq]
  have hsupp : (seq.supp k).Nonempty := support_nonempty_iff.2 (seq.x_ne_zero_of_mem_K2 hk).1
  have hminEig := le_minEig_regHessianSub A f q lam b₁ b₂ σ hsupp (seq.u k)
  have hz_nn := zetaSub_nonneg A f q lam (seq.supp k) (seq.u k)
  have hb1_nn : 0 ≤ b₁ - 1 := (sub_pos.2 seq.hb₁).le
  have hb2_r_le : b₂ * ‖seq.r k‖ ^ σ ≤ minEig (seq.G k) := by
    have : 0 ≤ (b₁ - 1) * seq.zeta k := mul_nonneg hb1_nn hz_nn
    linarith
  have happly := norm_mul_minEig_le_norm_apply (seq.G k) (seq.dSub k)
  rw [seq.hd_eq k hsw, norm_neg] at happly
  have hr_pos : 0 < ‖seq.r k‖ := norm_r_pos_of_mem_K2 seq hf hbdd hq hlam hk
  have hrpow_pos : 0 < ‖seq.r k‖ ^ σ := Real.rpow_pos_of_pos hr_pos σ
  have hb2_pos : 0 < b₂ * ‖seq.r k‖ ^ σ := mul_pos seq.hb₂ hrpow_pos
  have hmul_le : (b₂ * ‖seq.r k‖ ^ σ) * ‖seq.dSub k‖ ≤ ‖seq.r k‖ :=
    (mul_le_mul_of_nonneg_right hb2_r_le (norm_nonneg _)).trans happly
  have hdiv_le : ‖seq.dSub k‖ ≤ ‖seq.r k‖ / (b₂ * ‖seq.r k‖ ^ σ) :=
    (le_div_iff₀' hb2_pos).2 hmul_le
  have hrpow_eq : ‖seq.r k‖ / (b₂ * ‖seq.r k‖ ^ σ) = b₂⁻¹ * ‖seq.r k‖ ^ (1 - σ) := by
    rw [Real.rpow_sub hr_pos, Real.rpow_one]
    field_simp [seq.hb₂.ne', hrpow_pos.ne']
  exact hdiv_le.trans_eq hrpow_eq

/-- Uniform upper bounds on `‖r^k‖` and `‖d^k‖` for all `k ∈ K₂` (Lemma 4.1(i)). -/
theorem exists_rMax_bounds_of_mem_K2 (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    ∃ rMax > (0 : ℝ), ∀ k ∈ seq.K2,
      ‖seq.r k‖ ≤ rMax ∧ ‖seq.d k‖ ≤ b₂⁻¹ * rMax ^ (1 - σ) := by
  obtain ⟨LHat, hLHat_pos, hLip⟩ := exists_lipschitzOn_gradient_psi seq hf hbdd hq hlam
  let LT := LTilde tauTilde alphaTilde muMax LHat
  have hLT : ∀ k, seq.muBar k < LT :=
    fun k ↦ muBar_lt_LTilde seq hf hbdd hq hlam hLHat_pos.le hLip k
  have hLT_pos : 0 < LT := (seq.hmuMin.trans_le (muMin_le_muBar seq 0)).trans (hLT 0)
  have hnu_pos : 0 < nu q lam LT := nu_pos hq hlam hLT_pos
  obtain ⟨rMax, hrMax_pos, _, _, _, _, hderiv⟩ := exists_uniform_deriv_bounds (A := A) hf hq hlam
    (isBounded_x_seq seq hf hbdd hq hlam) hnu_pos
  refine ⟨rMax, hrMax_pos, fun k hk ↦ ?_⟩
  have hne := (seq.x_ne_zero_of_mem_K2 hk).1
  have hnu_le := (nu_lt_minAbsNonzero_x_of_mem_K2 seq hq hlam hLT hk).le
  have hr_le : ‖seq.r k‖ ≤ rMax :=
    (hderiv (seq.x k) ⟨k, rfl⟩ hne hnu_le).1
  have hd_le := (norm_d_le_inv_b2_mul_norm_r_rpow seq hf hbdd hq hlam hk).2
  have h1σ_nn : 0 ≤ 1 - σ := by linarith [seq.hσ.2]
  have hrpow_le : ‖seq.r k‖ ^ (1 - σ) ≤ rMax ^ (1 - σ) :=
    Real.rpow_le_rpow (norm_nonneg _) hr_le h1σ_nn
  have hmul_le : b₂⁻¹ * ‖seq.r k‖ ^ (1 - σ) ≤ b₂⁻¹ * rMax ^ (1 - σ) :=
    mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.2 seq.hb₂.le)
  exact ⟨hr_le, hd_le.trans hmul_le⟩

end Lemma41

/-! ### Assumption 4.1 and Lemma 4.2: Uniform Lower Bound on Step Sizes `α_k` -/

/-- Compact Lipschitz property of the Hessian `∇² f` under Assumption 4.1
(`LocallyLipschitz (fderiv ℝ (gradient f))`). -/
theorem exists_lipschitzOn_hessian_f_of_isCompact {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    ∃ L > (0 : ℝ), ∀ y ∈ K, ∀ z ∈ K,
      ‖fderiv ℝ (gradient f) y - fderiv ℝ (gradient f) z‖ ≤ L * ‖y - z‖ := by
  obtain ⟨M, hM_pos, hLip⟩ :=
    PaperLib.Optimization.FirstOrder.exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact
      hAss1 hK
  refine ⟨(M : ℝ), hM_pos, fun y hy z hz ↦ ?_⟩
  simpa [dist_eq_norm] using hLip.dist_le_mul y hy z hz

private lemma hasFDerivAt_gradient_gSub {n : ℕ} (q : ℝ) (S : Finset (Fin n))
    {u : EuclideanSpace ℝ S} (hu : ∀ i : S, u.ofLp i ≠ 0) :
    HasFDerivAt (gradient (gSub q S))
      (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 fun i : S ↦
            q * (q - 1) * |u.ofLp i| ^ (q - 2) * v.ofLp i
          map_add' := fun u₁ u₂ ↦ by ext i; simp [mul_add]
          map_smul' := fun (c : ℝ) (v : EuclideanSpace ℝ S) ↦ by
            ext i
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }) u := by
  have hgrad_eq : ∀ z : EuclideanSpace ℝ S, (∀ i : S, z.ofLp i ≠ 0) →
      gradient (gSub q S) z =
        WithLp.toLp 2 (fun i : S ↦ q * Real.sign (z.ofLp i) * |z.ofLp i| ^ (q - 1)) := by
    intro z hz
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt,
      show gSub q S = fun w : EuclideanSpace ℝ S ↦ ∑ i ∈ Finset.univ, |w.ofLp i| ^ q from
        funext (gSub_def q S)]
    have hd : ∀ i : S, HasFDerivAt (fun w : EuclideanSpace ℝ S ↦ |w.ofLp i| ^ q)
        ((q * Real.sign (z.ofLp i) * |z.ofLp i| ^ (q - 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i) z := fun i ↦
      ((hasDerivAt_abs_rpow_of_ne (p := q) (hz i)).comp_hasFDerivAt
        z (EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    refine (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd i).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      star_trivial, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hev_ne : ∀ᶠ z in 𝓝 u, ∀ i : S, z.ofLp i ≠ 0 := by
    rw [eventually_all]
    intro i
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i).continuous.tendsto u).eventually
      ((sign_eq_const_near (hu i)).mono fun _ hr ↦ hr.2)
  have hev : gradient (gSub q S) =ᶠ[𝓝 u]
      fun z ↦ WithLp.toLp 2 (fun i : S ↦ q * Real.sign (z.ofLp i) * |z.ofLp i| ^ (q - 1)) :=
    hev_ne.mono hgrad_eq
  have hpi : HasFDerivAt
      (fun z : EuclideanSpace ℝ S ↦ fun i : S ↦ q * Real.sign (z.ofLp i) * |z.ofLp i| ^ (q - 1))
      (ContinuousLinearMap.pi fun i : S ↦
        (q * (q - 1) * |u.ofLp i| ^ (q - 2)) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i) u := by
    rw [hasFDerivAt_pi]
    intro i
    have hd : HasDerivAt (fun s : ℝ ↦ q * (Real.sign s * |s| ^ (q - 1)))
        (q * ((q - 1) * |u.ofLp i| ^ (q - 2))) (u.ofLp i) := by
      have h1 := (hasDerivAt_sign_abs_rpow_of_ne (p := q - 1) (hu i)).const_mul q
      rwa [show q - 1 - 1 = q - 2 by ring] at h1
    have hcomp := hd.comp_hasFDerivAt u (EuclideanSpace.proj (𝕜 := ℝ) (ι := S) i).hasFDerivAt
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      dsimp [EuclideanSpace.proj]; ring)).congr_fderiv ?_
    ext w
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  let toLpCLM : (S → ℝ) →L[ℝ] EuclideanSpace ℝ S :=
    LinearMap.toContinuousLinearMap
      { toFun := WithLp.toLp 2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have htot := toLpCLM.hasFDerivAt.comp u hpi
  refine (htot.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v i
  change ((ContinuousLinearMap.pi fun j : S ↦
    (q * (q - 1) * |u.ofLp j| ^ (q - 2)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := S) j) v) i =
    q * (q - 1) * |u.ofLp i| ^ (q - 2) * v.ofLp i
  simp only [ContinuousLinearMap.pi_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]

private lemma differentiableAt_fderiv_gradient_gSub {n : ℕ} (q : ℝ) (S : Finset (Fin n))
    {u : EuclideanSpace ℝ S} (hu : ∀ i : S, u.ofLp i ≠ 0) :
    DifferentiableAt ℝ (fun z ↦ fderiv ℝ (gradient (gSub q S)) z) u := by
  have hg3 : ContDiffAt ℝ 3 (gSub q S) u := contDiffAt_gSub_three q S hu
  have hg2 : ContDiffAt ℝ 2 (gradient (gSub q S)) u := by
    have hfderiv : ContDiffAt ℝ 2 (fderiv ℝ (gSub q S)) u :=
      hg3.fderiv_right (m := 2) (by decide)
    rw [show gradient (gSub q S) =
      toDualSymmCLM (EuclideanSpace ℝ S) ∘ fderiv ℝ (gSub q S) from rfl]
    exact (toDualSymmCLM (EuclideanSpace ℝ S)).contDiff.contDiffAt.comp u hfderiv
  exact (hg2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero

private lemma hessianSub_eq_psi_add_g {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q : ℝ} (lam : ℝ)
    (S : Finset (Fin n)) {u : EuclideanSpace ℝ S} (hu : ∀ i : S, u.ofLp i ≠ 0) :
    hessianSub A f q lam S u =
      fderiv ℝ (gradient (psiSub A f S)) u + lam • fderiv ℝ (gradient (gSub q S)) u := by
  ext v i
  rw [add_apply, smul_apply]
  have h1 := hessianSub_apply (A := A) (f := f) hf (q := q) lam S hu v
  have h2 := (hasFDerivAt_gradient_gSub q S hu).fderiv
  have h1i := congrArg (fun w : EuclideanSpace ℝ S ↦ w.ofLp i) h1
  have h2i := congrArg (fun T : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S ↦ (T v).ofLp i) h2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk] at h1i h2i ⊢
  rw [h1i, h2i]
  ring

/-- Segment-wise Lipschitz estimate for `hessianSub A f q lam S` on compact sets bounded away
from zero (used in Lemma 4.2 and Theorem 4.2). -/
theorem hessianSub_lipschitz_on_ball {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    {q lam κ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hκ : 0 < κ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C) :
    ∃ L_H > (0 : ℝ), ∀ (S : Finset (Fin n)) (u₁ u₂ : EuclideanSpace ℝ S),
      (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        embedSubspace S (u₁ + τ • (u₂ - u₁)) ∈ C ∧
        ∀ i : S, κ ≤ |(u₁ + τ • (u₂ - u₁)).ofLp i|) →
      ‖hessianSub A f q lam S u₁ - hessianSub A f q lam S u₂‖ ≤ L_H * ‖u₁ - u₂‖ := by
  let K_m : Set (EuclideanSpace ℝ (Fin m)) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap '' C
  have hK_m : IsCompact K_m :=
    hC.image (Matrix.toEuclideanLin A).toContinuousLinearMap.continuous
  obtain ⟨Lf, hLf_pos, hLf⟩ := exists_lipschitzOn_hessian_f_of_isCompact hAss1 hK_m
  let C_ball : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 κ ∪ C
  have hC_bdd : Bornology.IsBounded C_ball :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) κ).isBounded.union hC.isBounded
  obtain ⟨_, _, _, _, c3, hc3_pos, hderiv⟩ :=
    exists_uniform_deriv_bounds (A := A) hf hq hlam hC_bdd hκ
  let Anorm : ℝ := ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖
  let ATnorm : ℝ := ‖(Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap‖
  let L_H : ℝ := ATnorm * Lf * Anorm ^ 2 + lam * c3 + 1
  have hL_H_pos : 0 < L_H := by positivity
  refine ⟨L_H, hL_H_pos, fun S u₁ u₂ hseg ↦ ?_⟩
  have hu₁_prop := hseg 0 (left_mem_Icc.2 zero_le_one)
  have hu₂_prop := hseg 1 (right_mem_Icc.2 zero_le_one)
  simp only [zero_smul, add_zero, one_smul] at hu₁_prop hu₂_prop
  have hu₁_ne : ∀ i : S, u₁.ofLp i ≠ 0 := fun i ↦ abs_pos.1 (hκ.trans_le (hu₁_prop.2 i))
  have hu₂_ne : ∀ i : S, u₂.ofLp i ≠ 0 := fun i ↦ by
    have h2 := hu₂_prop.2 i
    rw [add_sub_cancel] at h2
    exact abs_pos.1 (hκ.trans_le h2)
  have hpsi_diff : ‖fderiv ℝ (gradient (psiSub A f S)) u₁ -
      fderiv ℝ (gradient (psiSub A f S)) u₂‖ ≤ ATnorm * Lf * Anorm ^ 2 * ‖u₁ - u₂‖ := by
    rw [hessianSub_psiSub_eq hf S u₁, hessianSub_psiSub_eq hf S u₂]
    let L_left : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ S :=
      (restrictSubspace S).comp (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap
    let L_right : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (Matrix.toEuclideanLin A).toContinuousLinearMap.comp (embedSubspace S).toContinuousLinearMap
    let Hdiff : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      fderiv ℝ (gradient f) (Matrix.toEuclideanLin A (embedSubspace S u₁)) -
      fderiv ℝ (gradient f) (Matrix.toEuclideanLin A (embedSubspace S u₂))
    have hcomp_eq :
        ((restrictSubspace S).comp ((Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap.comp
          ((fderiv ℝ (gradient f) (Matrix.toEuclideanLin A (embedSubspace S u₁))).comp
            ((Matrix.toEuclideanLin A).toContinuousLinearMap.comp
              (embedSubspace S).toContinuousLinearMap)))) -
        ((restrictSubspace S).comp ((Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap.comp
          ((fderiv ℝ (gradient f) (Matrix.toEuclideanLin A (embedSubspace S u₂))).comp
            ((Matrix.toEuclideanLin A).toContinuousLinearMap.comp
              (embedSubspace S).toContinuousLinearMap)))) =
        L_left.comp (Hdiff.comp L_right) := by
      ext v i
      simp [L_left, L_right, Hdiff]
    rw [hcomp_eq]
    have hres_le : ‖restrictSubspace S‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦
        (norm_restrictSubspace_le S z).trans_eq (one_mul _).symm
    have hemb_le : ‖(embedSubspace S).toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simp [(embedSubspace S).norm_map z]
    have hleft_le : ‖L_left‖ ≤ ATnorm :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_right hres_le (norm_nonneg _)).trans_eq (one_mul _))
    have hright_le : ‖L_right‖ ≤ Anorm :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left hemb_le (norm_nonneg _)).trans_eq (mul_one _))
    have hHdiff_le : ‖Hdiff‖ ≤ Lf * (Anorm * ‖u₁ - u₂‖) := by
      have hz₁ : Matrix.toEuclideanLin A (embedSubspace S u₁) ∈ K_m :=
        ⟨embedSubspace S u₁, hu₁_prop.1, rfl⟩
      have hz₂ : Matrix.toEuclideanLin A (embedSubspace S u₂) ∈ K_m :=
        ⟨embedSubspace S u₂, by simpa only [add_sub_cancel] using hu₂_prop.1, rfl⟩
      have h1 := hLf _ hz₁ _ hz₂
      have h2 : ‖Matrix.toEuclideanLin A (embedSubspace S u₁) -
          Matrix.toEuclideanLin A (embedSubspace S u₂)‖ ≤ Anorm * ‖u₁ - u₂‖ := by
        rw [← map_sub, ← map_sub]
        calc ‖(Matrix.toEuclideanLin A).toContinuousLinearMap (embedSubspace S (u₁ - u₂))‖
            ≤ Anorm * ‖embedSubspace S (u₁ - u₂)‖ :=
              (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm _
          _ = Anorm * ‖u₁ - u₂‖ := by rw [(embedSubspace S).norm_map]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hLf_pos.le)
    calc ‖L_left.comp (Hdiff.comp L_right)‖
        ≤ ‖L_left‖ * ‖Hdiff.comp L_right‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L_left‖ * (‖Hdiff‖ * ‖L_right‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ATnorm * (Lf * (Anorm * ‖u₁ - u₂‖) * Anorm) := by
          gcongr
      _ = ATnorm * Lf * Anorm ^ 2 * ‖u₁ - u₂‖ := by ring
  rcases eq_or_ne u₁ u₂ with rfl | _
  · simp
  · have hg_diff : ‖fderiv ℝ (gradient (gSub q S)) u₁ -
        fderiv ℝ (gradient (gSub q S)) u₂‖ ≤ c3 * ‖u₁ - u₂‖ := by
      rcases Finset.eq_empty_or_nonempty S with rfl | hS_ne
      · obtain rfl : u₁ = u₂ := Subsingleton.elim u₁ u₂
        simp
      · have hseg_conv : Convex ℝ (segment ℝ u₁ u₂) := convex_segment u₁ u₂
        have hseg_diff : ∀ u ∈ segment ℝ u₁ u₂,
            DifferentiableAt ℝ (fun z ↦ fderiv ℝ (gradient (gSub q S)) z) u := by
          intro u hu
          rw [segment_eq_image'] at hu
          rcases hu with ⟨τ, hτ, rfl⟩
          exact differentiableAt_fderiv_gradient_gSub q S fun i ↦
            abs_pos.1 (hκ.trans_le ((hseg τ hτ).2 i))
        have hseg_bd : ∀ u ∈ segment ℝ u₁ u₂,
            ‖fderiv ℝ (fun z ↦ fderiv ℝ (gradient (gSub q S)) z) u‖ ≤ c3 := by
          intro u hu
          rw [segment_eq_image'] at hu
          rcases hu with ⟨τ, hτ, rfl⟩
          set w := u₁ + τ • (u₂ - u₁)
          have hw_prop := hseg τ hτ
          have hw_ne : ∀ i : S, w.ofLp i ≠ 0 := fun i ↦ abs_pos.1 (hκ.trans_le (hw_prop.2 i))
          let x := embedSubspace S w
          have hx_supp : support x = S := by
            ext i; rw [mem_support_iff]
            by_cases hi : i ∈ S <;> simp [x, hi, hw_ne]
          have hx_ne : x ≠ 0 := support_nonempty_iff.1 (by rwa [hx_supp])
          have hx_min : κ ≤ minAbsNonzero x := by
            rw [le_minAbsNonzero_iff hx_ne]
            intro i hi
            have hiS : i ∈ S := hx_supp ▸ hi
            have hwi : κ ≤ |w.ofLp ⟨i, hiS⟩| := hw_prop.2 ⟨i, hiS⟩
            simpa [x, hiS, w] using hwi
          have h3 := (hderiv x (Or.inr hw_prop.1) hx_ne hx_min).2.2
          have hfd_eq : ‖fderiv ℝ (fun z ↦ fderiv ℝ (gradient (gSub q S)) z) w‖ =
              ‖fderiv ℝ (fun z ↦ fderiv ℝ (gradient (gSub q (support x))) z)
                (restrictSubspace (support x) x)‖ := by
            have hsub : ∀ {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂)
                (z₁ : EuclideanSpace ℝ S₁) (z₂ : EuclideanSpace ℝ S₂),
                (∀ i : S₁, z₁.ofLp i = z₂.ofLp ⟨i.1, hS ▸ i.2⟩) →
                ‖fderiv ℝ (fun z ↦ fderiv ℝ (gradient (gSub q S₁)) z) z₁‖ =
                  ‖fderiv ℝ (fun z ↦ fderiv ℝ (gradient (gSub q S₂)) z) z₂‖ := by
              rintro S₁ S₂ rfl z₁ z₂ hz
              have hz_eq : z₁ = z₂ := by ext i; exact hz i
              rw [hz_eq]
            exact hsub hx_supp.symm w (restrictSubspace (support x) x) fun i ↦ by
              simp [x, i.2]
          exact hfd_eq.symm ▸ h3
        have hmv := hseg_conv.norm_image_sub_le_of_norm_fderiv_le hseg_diff hseg_bd
          (left_mem_segment ℝ u₁ u₂) (right_mem_segment ℝ u₁ u₂)
        rwa [norm_sub_rev (fderiv ℝ (gradient (gSub q S)) u₂) _, norm_sub_rev u₂ u₁] at hmv
    rw [hessianSub_eq_psi_add_g hf lam S hu₁_ne, hessianSub_eq_psi_add_g hf lam S hu₂_ne]
    have hsub_eq :
        (fderiv ℝ (gradient (psiSub A f S)) u₁ + lam • fderiv ℝ (gradient (gSub q S)) u₁) -
        (fderiv ℝ (gradient (psiSub A f S)) u₂ + lam • fderiv ℝ (gradient (gSub q S)) u₂) =
        (fderiv ℝ (gradient (psiSub A f S)) u₁ - fderiv ℝ (gradient (psiSub A f S)) u₂) +
        lam • (fderiv ℝ (gradient (gSub q S)) u₁ - fderiv ℝ (gradient (gSub q S)) u₂) := by
      module
    rw [hsub_eq]
    calc ‖(fderiv ℝ (gradient (psiSub A f S)) u₁ - fderiv ℝ (gradient (psiSub A f S)) u₂) +
            lam • (fderiv ℝ (gradient (gSub q S)) u₁ - fderiv ℝ (gradient (gSub q S)) u₂)‖
        ≤ ‖fderiv ℝ (gradient (psiSub A f S)) u₁ - fderiv ℝ (gradient (psiSub A f S)) u₂‖ +
            ‖lam • (fderiv ℝ (gradient (gSub q S)) u₁ - fderiv ℝ (gradient (gSub q S)) u₂)‖ :=
          norm_add_le _ _
      _ = ‖fderiv ℝ (gradient (psiSub A f S)) u₁ - fderiv ℝ (gradient (psiSub A f S)) u₂‖ +
            lam * ‖fderiv ℝ (gradient (gSub q S)) u₁ - fderiv ℝ (gradient (gSub q S)) u₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlam.le]
      _ ≤ ATnorm * Lf * Anorm ^ 2 * ‖u₁ - u₂‖ + lam * (c3 * ‖u₁ - u₂‖) :=
          add_le_add hpsi_diff (mul_le_mul_of_nonneg_left hg_diff hlam.le)
      _ ≤ L_H * ‖u₁ - u₂‖ := by
          dsimp [L_H]
          nlinarith [norm_nonneg (u₁ - u₂)]

private lemma objectiveSub_line_derivs {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q lam : ℝ}
    {S : Finset (Fin n)} {u v : EuclideanSpace ℝ S}
    (hseg_ne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i : S, (u + τ • v).ofLp i ≠ 0) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ objectiveSub A f q lam S (u + s • v))
        ⟪gradient (objectiveSub A f q lam S) (u + τ • v), v⟫ τ ∧
      HasDerivAt (fun s : ℝ ↦ ⟪gradient (objectiveSub A f q lam S) (u + s • v), v⟫)
        ⟪hessianSub A f q lam S (u + τ • v) v, v⟫ τ := by
  intro τ hτ
  have hcd : ContDiffAt ℝ 2 (objectiveSub A f q lam S) (u + τ • v) :=
    contDiffAt_objectiveSub hf lam S (hseg_ne τ hτ)
  have hline : HasDerivAt (fun s : ℝ ↦ u + s • v) v τ := by
    simpa using ((hasDerivAt_id τ).smul_const v).const_add u
  have h1 : HasDerivAt (fun s : ℝ ↦ objectiveSub A f q lam S (u + s • v))
      ⟪gradient (objectiveSub A f q lam S) (u + τ • v), v⟫ τ := by
    have hfd := (hcd.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt
    have hc := hfd.comp_hasDerivAt τ hline
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc
  have h2 : HasDerivAt (fun s : ℝ ↦ ⟪gradient (objectiveSub A f q lam S) (u + s • v), v⟫)
      ⟪hessianSub A f q lam S (u + τ • v) v, v⟫ τ := by
    have hcd1 : ContDiffAt ℝ 1 (gradient (objectiveSub A f q lam S)) (u + τ • v) := by
      have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ (objectiveSub A f q lam S)) (u + τ • v) :=
        hcd.fderiv_right (m := 1) le_rfl
      rw [show gradient (objectiveSub A f q lam S) =
          toDualSymmCLM (EuclideanSpace ℝ S) ∘ fderiv ℝ (objectiveSub A f q lam S) from rfl]
      exact (toDualSymmCLM (EuclideanSpace ℝ S)).contDiff.contDiffAt.comp (u + τ • v) hfd1
    have hgrad_fd : HasFDerivAt (gradient (objectiveSub A f q lam S))
        (fderiv ℝ (gradient (objectiveSub A f q lam S)) (u + τ • v)) (u + τ • v) :=
      (hcd1.differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := hgrad_fd.comp_hasDerivAt τ hline
    have hdual : HasFDerivAt (fun z : EuclideanSpace ℝ S ↦ ⟪v, z⟫)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S) v)
        (gradient (objectiveSub A f q lam S) (u + τ • v)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S) v).hasFDerivAt
    have htot := hdual.comp_hasDerivAt τ hcomp
    have htot' : HasDerivAt (fun s : ℝ ↦ ⟪gradient (objectiveSub A f q lam S) (u + s • v), v⟫)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ S) v)
          ((fderiv ℝ (gradient (objectiveSub A f q lam S)) (u + τ • v)) v)) τ := by
      refine htot.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      exact real_inner_comm _ _
    refine htot'.congr_deriv ?_
    simp only [InnerProductSpace.toDual_apply_apply, hessianSub_def]
    exact real_inner_comm _ _
  exact ⟨h1, h2⟩

private lemma objectiveSub_taylor_second_order {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q lam α : ℝ}
    {S : Finset (Fin n)} {u du : EuclideanSpace ℝ S}
    (hseg_ne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i : S, (u + τ • (α • du)).ofLp i ≠ 0) :
    ∃ τ₀ ∈ Set.Ioo (0 : ℝ) 1,
      objectiveSub A f q lam S (u + α • du) - objectiveSub A f q lam S u -
        α * ⟪gradient (objectiveSub A f q lam S) u, du⟫ =
      (1 / 2 : ℝ) * α ^ 2 * ⟪hessianSub A f q lam S (u + τ₀ • (α • du)) du, du⟫ := by
  let v := α • du
  let φ : ℝ → ℝ := fun τ ↦ objectiveSub A f q lam S (u + τ • v)
  let φ' : ℝ → ℝ := fun τ ↦ ⟪gradient (objectiveSub A f q lam S) (u + τ • v), v⟫
  let φ'' : ℝ → ℝ := fun τ ↦ ⟪hessianSub A f q lam S (u + τ • v) v, v⟫
  have hφ_deriv := objectiveSub_line_derivs (A := A) (f := f) hf (q := q) (lam := lam)
    (u := u) (v := v) hseg_ne
  let R : ℝ := φ 1 - φ 0 - φ' 0
  let ψ_tay : ℝ → ℝ := fun τ ↦ φ 1 - φ τ - (1 - τ) * φ' τ - (1 - τ) ^ 2 * R
  have hψ_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ_tay ((1 - τ) * (2 * R - φ'' τ)) τ := fun τ hτ ↦ by
    obtain ⟨h1, h2⟩ := hφ_deriv τ hτ
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) τ := by
      have hd := (hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)
      exact hd.congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * φ' s)
        ((-1) * φ' τ + (1 - τ) * φ'' τ) τ :=
      (hsub.mul h2).congr_deriv (by ring)
    have hsq : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 * R)
        ((2 * (1 - τ) * (-1)) * R) τ := by
      have hp : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (((2 : ℕ) : ℝ) * (1 - τ) ^ (2 - 1) * (-1)) τ :=
        hsub.pow 2
      exact (hp.mul_const R).congr_deriv (by norm_num)
    have htot := (((hasDerivAt_const τ (φ 1)).sub h1).sub hlin).sub hsq
    refine htot.congr_deriv ?_
    ring
  have hψ0 : ψ_tay 0 = 0 := by dsimp [ψ_tay, R]; ring
  have hψ1 : ψ_tay 1 = 0 := by dsimp [ψ_tay]; ring
  obtain ⟨τ₀, hτ₀_mem, hτ₀_deriv⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun τ hτ ↦ (hψ_deriv τ hτ).continuousAt.continuousWithinAt)
    (hψ0.trans hψ1.symm)
    fun τ hτ ↦ hψ_deriv τ (Ioo_subset_Icc_self hτ)
  have hderiv_eq : (1 - τ₀) * (2 * R - φ'' τ₀) = 0 := hτ₀_deriv
  have h1τ₀ : 1 - τ₀ ≠ 0 := sub_ne_zero.2 hτ₀_mem.2.ne'
  have hR_eq : R = (1 / 2 : ℝ) * φ'' τ₀ := by
    have h2R : 2 * R - φ'' τ₀ = 0 := (mul_eq_zero.1 hderiv_eq).resolve_left h1τ₀
    linarith
  refine ⟨τ₀, hτ₀_mem, ?_⟩
  have hφ0 : φ 0 = objectiveSub A f q lam S u := by simp [φ, v]
  have hφ1 : φ 1 = objectiveSub A f q lam S (u + α • du) := by simp [φ, v]
  have hφ'0 : φ' 0 = α * ⟪gradient (objectiveSub A f q lam S) u, du⟫ := by
    simp [φ', v, inner_smul_right]
  have hφ''τ₀ : φ'' τ₀ = α ^ 2 * ⟪hessianSub A f q lam S (u + τ₀ • v) du, du⟫ := by
    simp [φ'', v, map_smul, inner_smul_left, inner_smul_right]; ring
  dsimp [R] at hR_eq
  rw [hφ0, hφ1, hφ'0, hφ''τ₀] at hR_eq
  calc objectiveSub A f q lam S (u + α • du) - objectiveSub A f q lam S u -
        α * ⟪gradient (objectiveSub A f q lam S) u, du⟫
      = (1 / 2 : ℝ) * (α ^ 2 * ⟪hessianSub A f q lam S (u + τ₀ • v) du, du⟫) := hR_eq
    _ = (1 / 2 : ℝ) * α ^ 2 * ⟪hessianSub A f q lam S (u + τ₀ • (α • du)) du, du⟫ := by
        dsimp [v]; ring

/-- Second-order Taylor lower bound for Armijo line search (HpgSRN.tex:1136-1157):
if `u + τ • (α • du)` stays nonzero on `S` for `τ ∈ [0, 1]` and `hessianSub` is `L_H`-Lipschitz
along that segment, then
`F_S(u) - F_S(u + α du) + ϱ α ⟪r, du⟫ ≥ (1/2) α b₂ ‖r‖^σ ‖du‖^2 - (1/2) L_H α^3 ‖du‖^3`
whenever `G du = -r` and `0 < α ≤ 1`. -/
theorem armijo_rhs_lower_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) {q lam b₁ b₂ σ varrho L_H α : ℝ}
    (hb₁ : 1 < b₁) (hb₂ : 0 < b₂) (hvarrho : varrho ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {S : Finset (Fin n)} {u du : EuclideanSpace ℝ S}
    (hseg_ne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i : S, (u + τ • (α • du)).ofLp i ≠ 0)
    (hLip : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖hessianSub A f q lam S u - hessianSub A f q lam S (u + τ • (α • du))‖ ≤
        L_H * ‖u - (u + τ • (α • du))‖)
    (hG : regHessianSub A f q lam b₁ b₂ σ S u du = -gradient (objectiveSub A f q lam S) u) :
    (1 / 2 : ℝ) * b₂ * α * ‖gradient (objectiveSub A f q lam S) u‖ ^ σ * ‖du‖ ^ 2 -
      (1 / 2 : ℝ) * L_H * α ^ 3 * ‖du‖ ^ 3 ≤
    objectiveSub A f q lam S u - objectiveSub A f q lam S (u + α • du) +
      varrho * α * ⟪gradient (objectiveSub A f q lam S) u, du⟫ := by
  obtain ⟨τ₀, hτ₀_mem, htaylor⟩ := objectiveSub_taylor_second_order hf hseg_ne
  set r := gradient (objectiveSub A f q lam S) u
  set H := hessianSub A f q lam S u
  set ζ := zetaSub A f q lam S u
  set G := regHessianSub A f q lam b₁ b₂ σ S u
  set v := α • du
  have hr_eq : r = -(H du + (b₁ * ζ + b₂ * ‖r‖ ^ σ) • du) := by
    have h1 : G du = -r := hG
    rw [show G = regHessianSub A f q lam b₁ b₂ σ S u from rfl, regHessianSub_def,
      add_apply, smul_apply, ContinuousLinearMap.id_apply] at h1
    change H du + (b₁ * ζ + b₂ * ‖r‖ ^ σ) • du = -r at h1
    exact (neg_eq_iff_eq_neg.2 h1).symm
  have hinner_r : ⟪r, du⟫ = -⟪H du, du⟫ - (b₁ * ζ + b₂ * ‖r‖ ^ σ) * ‖du‖ ^ 2 := by
    have hr1 : ⟪r, du⟫ = -⟪H du, du⟫ - (b₁ * ζ + b₂ * ‖r‖ ^ σ) * ‖du‖ ^ 2 := by
      nth_rw 1 [hr_eq]
      rw [inner_neg_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
        conj_trivial]
      ring
    exact hr1
  have hH_psd : 0 ≤ ⟪H du, du⟫ + b₁ * ζ * ‖du‖ ^ 2 := by
    have hquad := minEig_mul_norm_sq_le H du
    have hζ_ge : -minEig H ≤ ζ := by
      change -minEig (hessianSub A f q lam S u) ≤ zetaSub A f q lam S u
      rw [zetaSub_def]
      exact le_max_left _ _
    have hζ_nn : 0 ≤ ζ := zetaSub_nonneg A f q lam S u
    have h1 : -ζ * ‖du‖ ^ 2 ≤ ⟪H du, du⟫ := by
      have : -ζ ≤ minEig H := by linarith
      nlinarith [sq_nonneg ‖du‖]
    have h2 : 0 ≤ (b₁ - 1) * ζ * ‖du‖ ^ 2 :=
      mul_nonneg (mul_nonneg (sub_pos.2 hb₁).le hζ_nn) (sq_nonneg ‖du‖)
    linarith
  have h1ϱ_ge : (1 / 2 : ℝ) ≤ 1 - varrho := by linarith [hvarrho.2]
  have hα_sq_le : α ^ 2 ≤ α := by nlinarith
  have hterm1 : (1 / 2 : ℝ) * α ^ 2 * (⟪H du, du⟫ + b₁ * ζ * ‖du‖ ^ 2) +
      (1 / 2 : ℝ) * α * b₂ * ‖r‖ ^ σ * ‖du‖ ^ 2 ≤
      -(1 - varrho) * α * ⟪r, du⟫ := by
    have hneg_r : -⟪r, du⟫ = (⟪H du, du⟫ + b₁ * ζ * ‖du‖ ^ 2) + b₂ * ‖r‖ ^ σ * ‖du‖ ^ 2 := by
      linarith
    have hnonneg1 : 0 ≤ α * (⟪H du, du⟫ + b₁ * ζ * ‖du‖ ^ 2) :=
      mul_nonneg hα_pos.le hH_psd
    have hnonneg2 : 0 ≤ α * (b₂ * ‖r‖ ^ σ * ‖du‖ ^ 2) :=
      mul_nonneg hα_pos.le (mul_nonneg (mul_nonneg hb₂.le (Real.rpow_nonneg (norm_nonneg _) _))
        (sq_nonneg ‖du‖))
    have h1 : (1 / 2 : ℝ) * α * (⟪H du, du⟫ + b₁ * ζ * ‖du‖ ^ 2) +
        (1 / 2 : ℝ) * α * (b₂ * ‖r‖ ^ σ * ‖du‖ ^ 2) ≤
        (1 - varrho) * α * ((⟪H du, du⟫ + b₁ * ζ * ‖du‖ ^ 2) + b₂ * ‖r‖ ^ σ * ‖du‖ ^ 2) := by
      nlinarith
    have h2 : (1 / 2 : ℝ) * α ^ 2 * (⟪H du, du⟫ + b₁ * ζ * ‖du‖ ^ 2) ≤
        (1 / 2 : ℝ) * α * (⟪H du, du⟫ + b₁ * ζ * ‖du‖ ^ 2) := by
      nlinarith
    rw [show -(1 - varrho) * α * ⟪r, du⟫ = (1 - varrho) * α * (-⟪r, du⟫) by ring, hneg_r]
    linarith
  rcases eq_or_ne du 0 with rfl | hdu0
  · simp [v]
  have hL_nn : 0 ≤ L_H := by
    have h1 := hLip 1 (right_mem_Icc.2 zero_le_one)
    rw [one_smul, show u - (u + v) = -(α • du) by dsimp [v]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hα_pos.le] at h1
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1)
      (mul_pos hα_pos (norm_pos_iff.2 hdu0))
  have hhess_diff :
      ⟪(H - hessianSub A f q lam S (u + τ₀ • v)) du, du⟫ ≥ -L_H * α * ‖du‖ ^ 3 := by
    have hlip := hLip τ₀ (Ioo_subset_Icc_self hτ₀_mem)
    have hnorm_u : ‖u - (u + τ₀ • v)‖ = (τ₀ * α) * ‖du‖ := by
      rw [show u - (u + τ₀ • v) = -((τ₀ * α) • du) by dsimp [v]; rw [smul_smul]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg hτ₀_mem.1.le hα_pos.le)]
    rw [hnorm_u] at hlip
    have hcs : |⟪(H - hessianSub A f q lam S (u + τ₀ • v)) du, du⟫| ≤
        ‖H - hessianSub A f q lam S (u + τ₀ • v)‖ * ‖du‖ ^ 2 := by
      calc |⟪(H - hessianSub A f q lam S (u + τ₀ • v)) du, du⟫|
          ≤ ‖(H - hessianSub A f q lam S (u + τ₀ • v)) du‖ * ‖du‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖H - hessianSub A f q lam S (u + τ₀ • v)‖ * ‖du‖) * ‖du‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖H - hessianSub A f q lam S (u + τ₀ • v)‖ * ‖du‖ ^ 2 := by ring
    have h3 : ‖H - hessianSub A f q lam S (u + τ₀ • v)‖ * ‖du‖ ^ 2 ≤
        L_H * (τ₀ * α) * ‖du‖ ^ 3 := by
      calc ‖H - hessianSub A f q lam S (u + τ₀ • v)‖ * ‖du‖ ^ 2
          ≤ (L_H * ((τ₀ * α) * ‖du‖)) * ‖du‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hlip (sq_nonneg _)
        _ = L_H * (τ₀ * α) * ‖du‖ ^ 3 := by ring
    have h4 : L_H * (τ₀ * α) * ‖du‖ ^ 3 ≤ L_H * α * ‖du‖ ^ 3 := by
      have hτ_le : τ₀ * α ≤ α := mul_le_of_le_one_left hα_pos.le hτ₀_mem.2.le
      have hpow_nn : 0 ≤ L_H * ‖du‖ ^ 3 := mul_nonneg hL_nn (pow_nonneg (norm_nonneg du) 3)
      calc L_H * (τ₀ * α) * ‖du‖ ^ 3 = (τ₀ * α) * (L_H * ‖du‖ ^ 3) := by ring
        _ ≤ α * (L_H * ‖du‖ ^ 3) := mul_le_mul_of_nonneg_right hτ_le hpow_nn
        _ = L_H * α * ‖du‖ ^ 3 := by ring
    linarith [(abs_le.1 (hcs.trans (h3.trans h4))).1]
  have hinner_split :
      ⟪(H - hessianSub A f q lam S (u + τ₀ • v)) du, du⟫ =
      ⟪H du, du⟫ - ⟪hessianSub A f q lam S (u + τ₀ • v) du, du⟫ := by
    rw [sub_apply, inner_sub_left]
  have hdiff_H : (1 / 2 : ℝ) * α ^ 2 * ⟪hessianSub A f q lam S (u + τ₀ • v) du, du⟫ -
      (1 / 2 : ℝ) * L_H * α ^ 3 * ‖du‖ ^ 3 ≤
      (1 / 2 : ℝ) * α ^ 2 * ⟪H du, du⟫ := by
    have h0 : -L_H * α * ‖du‖ ^ 3 ≤ ⟪H du, du⟫ - ⟪hessianSub A f q lam S (u + τ₀ • v) du, du⟫ :=
      hinner_split ▸ hhess_diff
    have h2 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ (1 / 2 : ℝ) * α ^ 2)
    have h2' : ((1 / 2 : ℝ) * α ^ 2) * (-L_H * α * ‖du‖ ^ 3) =
        -((1 / 2 : ℝ) * L_H * α ^ 3 * ‖du‖ ^ 3) := by ring
    have h2'' : ((1 / 2 : ℝ) * α ^ 2) *
        (⟪H du, du⟫ - ⟪hessianSub A f q lam S (u + τ₀ • v) du, du⟫) =
        (1 / 2 : ℝ) * α ^ 2 * ⟪H du, du⟫ -
          (1 / 2 : ℝ) * α ^ 2 * ⟪hessianSub A f q lam S (u + τ₀ • v) du, du⟫ := by ring
    rw [h2', h2''] at h2
    linarith
  have hζ_nn : 0 ≤ (1 / 2 : ℝ) * α ^ 2 * (b₁ * ζ * ‖du‖ ^ 2) :=
    mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (by linarith [hb₁]) (zetaSub_nonneg A f q lam S u)) (sq_nonneg _))
  have hsplit_t1 :
      (1 / 2 : ℝ) * α ^ 2 * (⟪H du, du⟫ + b₁ * ζ * ‖du‖ ^ 2) +
        (1 / 2 : ℝ) * α * b₂ * ‖r‖ ^ σ * ‖du‖ ^ 2 =
      (1 / 2 : ℝ) * α ^ 2 * ⟪H du, du⟫ + (1 / 2 : ℝ) * α ^ 2 * (b₁ * ζ * ‖du‖ ^ 2) +
        (1 / 2 : ℝ) * b₂ * α * ‖r‖ ^ σ * ‖du‖ ^ 2 := by ring
  rw [hsplit_t1] at hterm1
  set T1 := (1 / 2 : ℝ) * α ^ 2 * ⟪H du, du⟫
  set T2 := (1 / 2 : ℝ) * α ^ 2 * (b₁ * ζ * ‖du‖ ^ 2)
  set T3 := (1 / 2 : ℝ) * b₂ * α * ‖r‖ ^ σ * ‖du‖ ^ 2
  set T4 := (1 / 2 : ℝ) * α ^ 2 * ⟪hessianSub A f q lam S (u + τ₀ • v) du, du⟫
  set T5 := (1 / 2 : ℝ) * L_H * α ^ 3 * ‖du‖ ^ 3
  set T6 := -(1 - varrho) * α * ⟪r, du⟫
  change T3 - T5 ≤ objectiveSub A f q lam S u - objectiveSub A f q lam S (u + α • du) +
    varrho * α * ⟪r, du⟫
  have ha : T1 + T3 ≤ T6 := by linarith
  have hcomb : T3 - T5 ≤ T6 - T4 := by linarith
  have hmain_eq : objectiveSub A f q lam S u - objectiveSub A f q lam S (u + α • du) +
      varrho * α * ⟪r, du⟫ = T6 - T4 := by
    dsimp [T6, T4]
    have hsub1 : objectiveSub A f q lam S u - objectiveSub A f q lam S (u + α • du) =
        -(objectiveSub A f q lam S (u + α • du) - objectiveSub A f q lam S u) := by ring
    have ht1 : objectiveSub A f q lam S (u + α • du) - objectiveSub A f q lam S u =
        α * ⟪r, du⟫ + (1 / 2 : ℝ) * α ^ 2 * ⟪hessianSub A f q lam S (u + τ₀ • v) du, du⟫ :=
      sub_eq_iff_eq_add'.1 htaylor
    rw [hsub1, ht1]
    ring
  exact hcomb.trans_eq hmain_eq.symm

/-- Uniform positive lower bound on Step 2 Armijo step-sizes `{α_k}_{k ∈ K₂}` under Assumption 4.1
(Lemma 4.2). -/
theorem exists_alpha_lower_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hAss1 : LocallyLipschitz (fderiv ℝ (gradient f)))
    (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂) :
    ∃ alphaBar > (0 : ℝ), ∀ k ∈ seq.K2, alphaBar ≤ seq.alpha k := by
  obtain ⟨LHat, hLHat_pos, hLipGrad⟩ := exists_lipschitzOn_gradient_psi seq hf hbdd hq hlam
  let LT := LTilde tauTilde alphaTilde muMax LHat
  have hLT : ∀ k, seq.muBar k < LT :=
    fun k ↦ muBar_lt_LTilde seq hf hbdd hq hlam hLHat_pos.le hLipGrad k
  have hLT_pos : 0 < LT := (seq.hmuMin.trans_le (muMin_le_muBar seq 0)).trans (hLT 0)
  have hnu_pos : 0 < nu q lam LT := nu_pos hq hlam hLT_pos
  obtain ⟨rMax, hrMax_pos, hrMax_bd⟩ := exists_rMax_bounds_of_mem_K2 seq hf hbdd hq hlam
  let C : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | ∃ x ∈ sublevelSet A f q lam (seq.x 0),
      ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (nu q lam LT / 2), z = x + y}
  have hC_eq : C = (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2) ''
      (sublevelSet A f q lam (seq.x 0) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (nu q lam LT / 2)) := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
  have hC_cpt : IsCompact C := by
    rw [hC_eq]
    exact ((isCompact_sublevelSet A f hf hbdd hq hlam (seq.x 0)).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (nu q lam LT / 2))).image continuous_add
  obtain ⟨L_H, hL_H_pos, hLipHess⟩ :=
    hessianSub_lipschitz_on_ball hf hAss1 hq hlam (half_pos hnu_pos) hC_cpt
  let c3Tilde : ℝ := L_H * rMax ^ (1 - 2 * σ)
  have hc3Tilde_pos : 0 < c3Tilde := mul_pos hL_H_pos (Real.rpow_pos_of_pos hrMax_pos _)
  let bound : ℝ := min 1 (min ((1 / 2 : ℝ) * nu q lam LT * b₂ * rMax ^ (σ - 1))
    (b₂ / Real.sqrt c3Tilde))
  have hbound_pos : 0 < bound :=
    lt_min zero_lt_one (lt_min
      (mul_pos (mul_pos (mul_pos (by norm_num) hnu_pos) seq.hb₂)
        (Real.rpow_pos_of_pos hrMax_pos _))
      (div_pos seq.hb₂ (Real.sqrt_pos.2 hc3Tilde_pos)))
  refine ⟨β * bound, mul_pos seq.hβ.1 hbound_pos, fun k hk ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hsw := (seq.mem_K2_iff).1 hk
  have hm_pos : 0 < seq.mStep k := by
    by_contra hm0
    have hm_eq : seq.mStep k = 0 := Nat.eq_zero_of_not_pos hm0
    have hα_eq : seq.alpha k = 1 := by rw [seq.alpha_def, hm_eq, pow_zero]
    have h1 : β * bound ≤ 1 * 1 :=
      mul_le_mul seq.hβ.2.le (min_le_left _ _) hbound_pos.le zero_le_one
    linarith
  let j : ℕ := seq.mStep k - 1
  have hj_lt : j < seq.mStep k := Nat.sub_lt hm_pos zero_lt_one
  let α : ℝ := β ^ j
  have hα_pos : 0 < α := pow_pos seq.hβ.1 j
  have hα_le_one : α ≤ 1 := pow_le_one₀ seq.hβ.1.le seq.hβ.2.le
  have hα_le_bound : α ≤ bound := by
    have hsucc : seq.alpha k = β * α := by
      rw [seq.alpha_def, show seq.mStep k = j + 1 from (Nat.sub_add_cancel hm_pos).symm, pow_succ']
    rw [hsucc] at hlt
    exact (lt_of_mul_lt_mul_left hlt seq.hβ.1.le).le
  have hα_le_coord : α ≤ (1 / 2 : ℝ) * nu q lam LT * b₂ * rMax ^ (σ - 1) :=
    hα_le_bound.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_le_arm : α ≤ b₂ / Real.sqrt c3Tilde :=
    hα_le_bound.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdk_bd := hrMax_bd k hk
  have hrk_pos : 0 < ‖seq.r k‖ := norm_r_pos_of_mem_K2 seq hf hbdd hq hlam hk
  have hdk_eq : ‖seq.d k‖ = ‖seq.dSub k‖ :=
    (norm_d_le_inv_b2_mul_norm_r_rpow seq hf hbdd hq hlam hk).1
  have hstep_norm : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖(τ * α) • seq.dSub k‖ ≤ nu q lam LT / 2 := fun τ hτ ↦ by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hτ.1 hα_pos.le), ← hdk_eq]
    have h1 : τ * α ≤ α := mul_le_of_le_one_left hα_pos.le hτ.2
    have hcoord_nn : 0 ≤ (1 / 2 : ℝ) * nu q lam LT * b₂ * rMax ^ (σ - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hnu_pos.le) seq.hb₂.le)
        (Real.rpow_nonneg hrMax_pos.le _)
    have h2 : α * ‖seq.d k‖ ≤
        ((1 / 2 : ℝ) * nu q lam LT * b₂ * rMax ^ (σ - 1)) * (b₂⁻¹ * rMax ^ (1 - σ)) :=
      mul_le_mul hα_le_coord hdk_bd.2 (norm_nonneg _) hcoord_nn
    have h3 : ((1 / 2 : ℝ) * nu q lam LT * b₂ * rMax ^ (σ - 1)) * (b₂⁻¹ * rMax ^ (1 - σ)) =
        nu q lam LT / 2 := by
      have hrpow_mul : rMax ^ (σ - 1) * rMax ^ (1 - σ) = 1 := by
        rw [← Real.rpow_add hrMax_pos, show (σ - 1) + (1 - σ) = 0 by ring, Real.rpow_zero]
      calc ((1 / 2 : ℝ) * nu q lam LT * b₂ * rMax ^ (σ - 1)) * (b₂⁻¹ * rMax ^ (1 - σ))
          = (1 / 2 : ℝ) * nu q lam LT * (b₂ * b₂⁻¹) * (rMax ^ (σ - 1) * rMax ^ (1 - σ)) := by ring
        _ = (1 / 2 : ℝ) * nu q lam LT * 1 * 1 := by rw [mul_inv_cancel₀ seq.hb₂.ne', hrpow_mul]
        _ = nu q lam LT / 2 := by ring
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (h2.trans_eq h3)
  have hseg_prop : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      embedSubspace (seq.supp k) (seq.u k + τ • (α • seq.dSub k)) ∈ C ∧
      ∀ i : seq.supp k, nu q lam LT / 2 ≤ |(seq.u k + τ • (α • seq.dSub k)).ofLp i| := by
    intro τ hτ
    have hsmul : τ • (α • seq.dSub k) = (τ * α) • seq.dSub k := smul_smul τ α (seq.dSub k)
    rw [hsmul]
    have hsn := hstep_norm τ hτ
    have hx_emb : embedSubspace (seq.supp k) (seq.u k) = seq.x k :=
      embedSubspace_restrictSubspace_eq Subset.rfl
    refine ⟨?_, ?_⟩
    · rw [map_add, hx_emb]
      refine ⟨seq.x k, mem_sublevelSet_x seq hq k,
        embedSubspace (seq.supp k) ((τ * α) • seq.dSub k), ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((embedSubspace (seq.supp k)).norm_map _).trans_le hsn
    · intro i
      have hui : nu q lam LT < |(seq.u k).ofLp i| := by
        rw [restrictSubspace_apply]
        exact (nu_lt_minAbsNonzero_x_of_mem_K2 seq hq hlam hLT hk).trans_le
          (minAbsNonzero_le i.2)
      have hdiff : |((τ * α) • seq.dSub k).ofLp i| ≤ nu q lam LT / 2 := by
        simpa [Real.norm_eq_abs] using
          (PiLp.norm_apply_le ((τ * α) • seq.dSub k) i).trans hsn
      have htri := abs_sub_abs_le_abs_sub ((seq.u k).ofLp i) (-((τ * α) • seq.dSub k).ofLp i)
      simp only [PiLp.add_apply, abs_neg, sub_neg_eq_add] at htri ⊢
      linarith
  have hseg_ne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i : seq.supp k,
      (seq.u k + τ • (α • seq.dSub k)).ofLp i ≠ 0 :=
    fun τ hτ i ↦ abs_pos.1 ((half_pos hnu_pos).trans_le ((hseg_prop τ hτ).2 i))
  have hseg_lip : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖hessianSub A f q lam (seq.supp k) (seq.u k) -
        hessianSub A f q lam (seq.supp k) (seq.u k + τ • (α • seq.dSub k))‖ ≤
        L_H * ‖seq.u k - (seq.u k + τ • (α • seq.dSub k))‖ := by
    intro τ hτ
    refine hLipHess (seq.supp k) (seq.u k) (seq.u k + τ • (α • seq.dSub k)) fun s hs ↦ ?_
    have hrew : seq.u k + s • ((seq.u k + τ • (α • seq.dSub k)) - seq.u k) =
        seq.u k + (s * τ) • (α • seq.dSub k) := by
      rw [add_sub_cancel_left, smul_smul]
    rw [hrew]
    have hprod_le : s * τ ≤ 1 := by nlinarith [hs.1, hs.2, hτ.1, hτ.2]
    exact hseg_prop (s * τ) ⟨mul_nonneg hs.1 hτ.1, hprod_le⟩
  have harm_lb := armijo_rhs_lower_bound hf seq.hb₁ seq.hb₂ seq.hvarrho hα_pos hα_le_one
    hseg_ne hseg_lip (seq.hd_eq k hsw)
  have hfail := seq.harmijo_min k hsw j hj_lt
  dsimp only at hfail
  have hquad_nonneg :
      0 ≤ (1 / 2 : ℝ) * b₂ * α * ‖seq.r k‖ ^ σ * ‖seq.dSub k‖ ^ 2 -
        (1 / 2 : ℝ) * L_H * α ^ 3 * ‖seq.dSub k‖ ^ 3 := by
    have hd_dir : ‖seq.dSub k‖ ≤ b₂⁻¹ * ‖seq.r k‖ ^ (1 - σ) :=
      hdk_eq ▸ (norm_d_le_inv_b2_mul_norm_r_rpow seq hf hbdd hq hlam hk).2
    have h12σ : 0 ≤ 1 - 2 * σ := by linarith [seq.hσ.2]
    have hdiv_rpow : ‖seq.dSub k‖ ≤ b₂⁻¹ * ‖seq.r k‖ ^ σ * rMax ^ (1 - 2 * σ) := by
      have hrpow_split : ‖seq.r k‖ ^ (1 - σ) = ‖seq.r k‖ ^ σ * ‖seq.r k‖ ^ (1 - 2 * σ) := by
        rw [← Real.rpow_add hrk_pos, show σ + (1 - 2 * σ) = 1 - σ by ring]
      have hr_12σ : ‖seq.r k‖ ^ (1 - 2 * σ) ≤ rMax ^ (1 - 2 * σ) :=
        Real.rpow_le_rpow (norm_nonneg _) hdk_bd.1 h12σ
      have hbr_nn : 0 ≤ b₂⁻¹ * ‖seq.r k‖ ^ σ :=
        mul_nonneg (inv_nonneg.2 seq.hb₂.le) (Real.rpow_nonneg (norm_nonneg _) _)
      calc ‖seq.dSub k‖ ≤ b₂⁻¹ * ‖seq.r k‖ ^ (1 - σ) := hd_dir
        _ = b₂⁻¹ * ‖seq.r k‖ ^ σ * ‖seq.r k‖ ^ (1 - 2 * σ) := by rw [hrpow_split]; ring
        _ ≤ b₂⁻¹ * ‖seq.r k‖ ^ σ * rMax ^ (1 - 2 * σ) :=
            mul_le_mul_of_nonneg_left hr_12σ hbr_nn
    have hα_sq : α ^ 2 ≤ b₂ ^ 2 / c3Tilde := by
      have hsq := pow_le_pow_left₀ hα_pos.le hα_le_arm 2
      rwa [div_pow, Real.sq_sqrt hc3Tilde_pos.le] at hsq
    have hL_α2 : L_H * α ^ 2 * ‖seq.dSub k‖ ≤ b₂ * ‖seq.r k‖ ^ σ := by
      calc L_H * α ^ 2 * ‖seq.dSub k‖
          ≤ L_H * (b₂ ^ 2 / c3Tilde) * (b₂⁻¹ * ‖seq.r k‖ ^ σ * rMax ^ (1 - 2 * σ)) := by
            gcongr
        _ = (L_H * rMax ^ (1 - 2 * σ) / c3Tilde) * (b₂ ^ 2 * b₂⁻¹) * ‖seq.r k‖ ^ σ := by ring
        _ = 1 * b₂ * ‖seq.r k‖ ^ σ := by
            rw [div_self hc3Tilde_pos.ne', show b₂ ^ 2 * b₂⁻¹ = b₂ by field_simp [seq.hb₂.ne']]
        _ = b₂ * ‖seq.r k‖ ^ σ := by ring
    have hmul_sq := mul_le_mul_of_nonneg_right hL_α2 (mul_nonneg (half_pos hα_pos).le
      (sq_nonneg ‖seq.dSub k‖))
    linarith
  have heq_rhs :
      objectiveSub A f q lam (seq.supp k) (seq.u k) -
        objectiveSub A f q lam (seq.supp k) (seq.u k + α • seq.dSub k) +
        varrho * α * ⟪seq.r k, seq.dSub k⟫ =
      (objectiveSub A f q lam (seq.supp k) (seq.u k) +
        varrho * α * ⟪seq.r k, seq.dSub k⟫) -
        objectiveSub A f q lam (seq.supp k) (seq.u k + α • seq.dSub k) := by
    ring
  linarith

end Papers.arxiv_2203_02957




