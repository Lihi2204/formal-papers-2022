module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.MatrixCalculus

import Papers.arxiv_2206_07374.SchriefferWolff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact Smooth Unitary Adiabatic Diagonalization

Formalization under standard Lean axioms of the existence of an exact smooth unitary adiabatic
diagonalization $(\mathbb{W}(R), \mathbb{D}(R))$ of $\mathbb{C} + R^{-1}\mathbb{L}$ for
simple eigenvalues of $\mathbb{C}$ (`Eqs. C-diag`, `W`), from Section 3 of S. L. Yakovlev,
*Wave function asymptotics for scattering of three particles with Coulomb interaction*
(`arXiv:2206.07374`).

## Main declarations

* `exists_adiabaticDiagonalization`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 401–468, Eqs. `C-diag`, `W`):
  `exists_adiabaticDiagonalization`.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set
open scoped ContDiff Matrix Matrix.Norms.Frobenius Real Topology

namespace Papers.arxiv_2206_07374

private lemma continuousLinearMap_isBigO_sub_taylor1 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiffOn ℝ 2 f (Icc (-δ) δ)) :
    (fun r : ℝ ↦ f r - (f 0 + r • deriv f 0)) =O[𝓝 0] (fun r : ℝ ↦ r ^ 2) := by
  have hf_sub : ContDiffOn ℝ 2 f (Icc 0 δ) := hf.mono (Icc_subset_Icc_left (by linarith))
  have hf_neg : ContDiffOn ℝ 2 (fun t : ℝ ↦ f (-t)) (Icc 0 δ) :=
    hf.comp contDiff_neg.contDiffOn fun t ht ↦ ⟨by linarith [ht.1, ht.2], by linarith [ht.1]⟩
  obtain ⟨C₁, hC₁⟩ := exists_taylor_mean_remainder_bound (n := 1) hf_sub
  obtain ⟨C₂, hC₂⟩ := exists_taylor_mean_remainder_bound (n := 1) hf_neg
  have ht1 : ∀ x ∈ Icc 0 δ, taylorWithinEval f 1 (Icc 0 δ) 0 x = f 0 + x • deriv f 0 := by
    intro x _
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one]
    have hd : ContDiffAt ℝ 2 f 0 := hf.contDiffAt (Icc_mem_nhds (by linarith) hδ)
    have hdw : derivWithin f (Icc 0 δ) 0 = deriv f 0 := by
      rw [← iteratedDerivWithin_one, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ)
        (hd.of_le (by norm_num)) (left_mem_Icc.mpr hδ.le), iteratedDeriv_one]
    rw [hdw]; simp
  have ht2 : ∀ x ∈ Icc 0 δ,
      taylorWithinEval (fun t ↦ f (-t)) 1 (Icc 0 δ) 0 x = f 0 - x • deriv f 0 := by
    intro x _
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one]
    have hd : ContDiffAt ℝ 2 f 0 := hf.contDiffAt (Icc_mem_nhds (by linarith) hδ)
    have hd0 : ContDiffAt ℝ 2 f (-0) := by simpa only [neg_zero] using hd
    have hdneg : ContDiffAt ℝ 2 (fun t : ℝ ↦ f (-t)) 0 := hd0.comp 0 contDiff_neg.contDiffAt
    have hdw : derivWithin (fun t ↦ f (-t)) (Icc 0 δ) 0 = -deriv f 0 := by
      rw [← iteratedDerivWithin_one, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ)
        (hdneg.of_le (by norm_num)) (left_mem_Icc.mpr hδ.le), iteratedDeriv_one]
      have hda : HasDerivAt f (deriv f 0) (-0 : ℝ) := by
        simpa only [neg_zero] using (hd.differentiableAt (by norm_num)).hasDerivAt
      simpa [Function.comp_def] using (hda.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).deriv
    rw [hdw]; simp [sub_eq_add_neg, smul_neg]
  refine isBigO_iff.mpr ⟨max C₁ C₂, ?_⟩
  refine Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) hδ) fun r hr ↦ ?_
  have hr' : |r| < δ := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hr
  rcases le_total 0 r with hr0 | hr0
  · have hmem : r ∈ Icc 0 δ := ⟨hr0, (abs_lt.mp hr').2.le⟩
    have hb := hC₁ r hmem
    rw [ht1 r hmem, sub_zero, show (1 + 1 : ℕ) = 2 from rfl] at hb
    refine hb.trans ?_
    rw [show ‖r ^ 2‖ = r ^ 2 from Real.norm_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (sq_nonneg r)
  · have hmem : -r ∈ Icc 0 δ := ⟨neg_nonneg.mpr hr0, by linarith [(abs_lt.mp hr').1]⟩
    have hb := hC₂ (-r) hmem
    rw [ht2 (-r) hmem, sub_zero, neg_neg, show (1 + 1 : ℕ) = 2 from rfl, neg_smul,
      sub_neg_eq_add] at hb
    refine hb.trans ?_
    rw [show ‖r ^ 2‖ = (-r) ^ 2 by rw [Real.norm_of_nonneg (sq_nonneg r), neg_sq]]
    exact mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (sq_nonneg (-r))

private lemma contDiffAt_isBigO_sub_taylor1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) :
    (fun r : ℝ ↦ f r - (f 0 + r • deriv f 0)) =O[𝓝 0] (fun r : ℝ ↦ r ^ 2) := by
  obtain ⟨u, hu, hcont⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hsub : Icc (-(δ / 2)) (δ / 2) ⊆ u := fun x hx ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact continuousLinearMap_isBigO_sub_taylor1 (by positivity) (hcont.mono hsub)

private lemma contDiffAt_isBigO_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiffAt ℝ 1 f 0) :
    (fun r : ℝ ↦ f r - f 0) =O[𝓝 0] (fun r : ℝ ↦ r) := by
  have hd : HasDerivAt f (deriv f 0) 0 := (hf.differentiableAt (by norm_num)).hasDerivAt
  have h1 : (fun r : ℝ ↦ f r - f 0 - r • deriv f 0) =o[𝓝 0] (fun r : ℝ ↦ r) := by
    simpa only [sub_zero] using hd.isLittleO
  have h2 : (fun r : ℝ ↦ r • deriv f 0) =O[𝓝 0] (fun r : ℝ ↦ r) :=
    isBigO_iff.mpr ⟨‖deriv f 0‖, Eventually.of_forall fun r ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]⟩
  exact (h1.isBigO.add h2).congr_left fun r ↦ by abel

private lemma contDiffAt_isBigO_one {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : ContinuousAt f 0) :
    f =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hlt : ∀ᶠ r in 𝓝 (0 : ℝ), dist (f r) (f 0) < 1 :=
    hf.tendsto (Metric.ball_mem_nhds (f 0) one_pos)
  refine isBigO_iff.mpr ⟨‖f 0‖ + 1, hlt.mono fun r hr ↦ ?_⟩
  rw [dist_eq_norm] at hr; simp only [norm_one, mul_one]
  linarith [norm_sub_norm_le (f r) (f 0)]

private lemma tendsto_inv_atTop_nhds_zero : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero

private lemma inv_eventually_pos_atTop : ∀ᶠ R : ℝ in atTop, 0 < R :=
  eventually_gt_atTop 0

private lemma contDiffAt_inv_comp_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ → E} {n : ℕ∞ω} (hU : ContDiffAt ℝ n U 0) (hn : n ≠ ∞) :
    ∀ᶠ R : ℝ in atTop, ContDiffAt ℝ n (fun r ↦ U r⁻¹) R := by
  have hcomp : ∀ᶠ R in atTop, ContDiffAt ℝ n U R⁻¹ ∧ R ≠ 0 :=
    (tendsto_inv_atTop_nhds_zero.eventually (hU.eventually hn)).and (eventually_ne_atTop 0)
  exact hcomp.mono fun R ⟨hUR, hR⟩ ↦ hUR.comp R (contDiffAt_inv ℝ hR)

private lemma deriv_comp_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ → E} {R : ℝ} (hR : R ≠ 0) (hU : DifferentiableAt ℝ U R⁻¹) :
    deriv (fun r ↦ U r⁻¹) R = -((R ^ 2)⁻¹) • deriv U R⁻¹ :=
  (hU.hasDerivAt.scomp R (hasDerivAt_inv hR)).deriv

private lemma deriv2_comp_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ → E} {R : ℝ} (hR : R ≠ 0) (hU : ContDiffAt ℝ 2 U R⁻¹) :
    deriv (deriv (fun r ↦ U r⁻¹)) R =
      (2 / R ^ 3) • deriv U R⁻¹ + ((R ^ 4)⁻¹) • deriv (deriv U) R⁻¹ := by
  have hdiff_ev : ∀ᶠ r in 𝓝 R, DifferentiableAt ℝ U r⁻¹ :=
    ((continuousAt_inv₀ hR).tendsto.eventually (hU.eventually (by norm_num))).mono fun r hr ↦
      hr.differentiableAt (by norm_num)
  have hEq : deriv (fun r ↦ U r⁻¹) =ᶠ[𝓝 R] fun r ↦ -((r ^ 2)⁻¹) • deriv U r⁻¹ :=
    (hdiff_ev.and (continuousAt_id.eventually_ne hR)).mono fun r ⟨hrU, hr0⟩ ↦
      deriv_comp_inv hr0 hrU
  rw [hEq.deriv_eq]
  have h1 : HasDerivAt (fun r : ℝ ↦ -((r ^ 2)⁻¹)) (2 / R ^ 3) R := by
    have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * R) R := by simpa using hasDerivAt_pow 2 R
    convert (hp.inv (pow_ne_zero 2 hR)).neg using 1; field_simp
  have hU' : ContDiffAt ℝ 1 (deriv U) R⁻¹ := hU.derivWithin (by norm_num)
  have h2 : HasDerivAt (fun r ↦ deriv U r⁻¹) (-((R ^ 2)⁻¹) • deriv (deriv U) R⁻¹) R :=
    (hU'.differentiableAt (by norm_num)).hasDerivAt.scomp R (hasDerivAt_inv hR)
  have hsm_deriv : deriv (fun r ↦ -((r ^ 2)⁻¹) • deriv U r⁻¹) R =
      -((R ^ 2)⁻¹) • (-((R ^ 2)⁻¹) • deriv (deriv U) R⁻¹) + (2 / R ^ 3) • deriv U R⁻¹ :=
    (h1.smul h2).deriv
  rw [hsm_deriv, smul_smul]
  have hpow4 : -((R ^ 2)⁻¹) * -((R ^ 2)⁻¹) = (R ^ 4)⁻¹ := by field_simp
  rw [hpow4, add_comm]

private lemma matrix_entryCLM_contDiff {ι : Type*} [Fintype ι] (K N : ι) :
    ContDiff ℝ 2 (fun M : Matrix ι ι ℂ ↦ M K N) := by
  let f : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M : Matrix ι ι ℂ ↦ M K N
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact f.toContinuousLinearMap.contDiff

private lemma isBigO_rpow_neg_two :
    (fun R : ℝ ↦ (R⁻¹) ^ 2) =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
  refine isBigO_iff.mpr ⟨1, inv_eventually_pos_atTop.mono fun R hR ↦ ?_⟩
  rw [one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hR.le _),
    Real.rpow_neg hR.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]

/-- Existence of an exact smooth unitary adiabatic diagonalization
$(\mathbb{W}(R), \mathbb{D}(R))$ for $\mathbb{C} + R^{-1}\mathbb{L}$ (`Eqs. C-diag`, `W`)
whenever $\mathbb{C}$ and $\mathbb{L}$ are Hermitian, $\mathbb{V}$ unitarily diagonalizes
$\mathbb{C}$, and $\mathbb{C}$ has simple eigenvalues. -/
theorem exists_adiabaticDiagonalization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C L V : Matrix ι ι ℂ} {d : ι → ℝ} (_hC : C.IsHermitian) (hL : L.IsHermitian)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (hdiag : Vᴴ * C * V = Matrix.diagonal fun K ↦ (d K : ℂ))
    (hsim : ∀ i j : ι, i ≠ j → d i ≠ d j) :
    ∃ (W : ℝ → Matrix ι ι ℂ) (D : ℝ → ι → ℝ), IsAdiabaticDiagonalization C L V d W D := by
  let D₀ : Matrix ι ι ℂ := Matrix.diagonal fun K ↦ (d K : ℂ)
  let L₀ : Matrix ι ι ℂ := Vᴴ * L * V
  obtain ⟨U, M, hU_unit, hU_smooth, hU0, hU_deriv0, hM_herm, hM_eq, hM_diag,
    hM_smooth, hM0, hM_deriv0⟩ := exists_small_schriefferWolff_family (V := V) hL hsim
  let W : ℝ → Matrix ι ι ℂ := fun R ↦ V * U R⁻¹
  let D : ℝ → ι → ℝ := fun R K ↦ (M R⁻¹ K K).re
  refine ⟨W, D, ?_⟩
  have hdiag_eq : ∀ᶠ R : ℝ in atTop, (Matrix.diagonal fun K ↦ (D R K : ℂ)) = M R⁻¹ := by
    refine (tendsto_inv_atTop_nhds_zero.eventually hM_diag).mono fun R hR ↦ ?_
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.diagonal_apply_eq]
      have him : (M R⁻¹ i i).im = 0 := by
        have h1 := congrArg Complex.im ((hM_herm R⁻¹).apply i i)
        simp only [Complex.star_def, Complex.conj_im] at h1; linarith
      exact Complex.ext rfl him.symm
    · rw [Matrix.diagonal_apply_ne _ hij]
      have hMR : M R⁻¹ i j = Matrix.diagonal (Matrix.diag (M R⁻¹)) i j := by rw [← hR]
      rw [hMR, Matrix.diagonal_apply_ne _ hij]
  have hU_ev_smooth : ∀ᶠ R : ℝ in atTop, ContDiffAt ℝ 3 (fun r ↦ U r⁻¹) R :=
    contDiffAt_inv_comp_mem hU_smooth (by norm_num)
  have hW_ev_smooth : ∀ᶠ R : ℝ in atTop, ContDiffAt ℝ 3 W R :=
    hU_ev_smooth.mono fun R hR ↦ contDiffAt_const.mul hR
  have hU_taylor : (fun r ↦ U r - (1 + r • adiabaticConnection V L d)) =O[𝓝 0]
      (fun r ↦ r ^ 2) := by
    have ht := contDiffAt_isBigO_sub_taylor1 (hU_smooth.of_le (by norm_num))
    have h1 : deriv U 0 = adiabaticConnection V L d := hU_deriv0
    have h2 : U 0 = 1 := hU0
    have heq : (fun r ↦ U r - (U 0 + r • deriv U 0)) =
        (fun r ↦ U r - (1 + r • adiabaticConnection V L d)) := funext fun r ↦ by rw [h2, h1]
    exact heq ▸ ht
  have hU_sub1 : (fun r ↦ U r - 1) =O[𝓝 0] (fun r ↦ r) := by
    simpa only [hU0] using contDiffAt_isBigO_sub_const (hU_smooth.of_le (by norm_num))
  have hU'_smooth : ContDiffAt ℝ 2 (deriv U) 0 := hU_smooth.derivWithin (by norm_num)
  have hU'_sub : (fun r ↦ deriv U r - adiabaticConnection V L d) =O[𝓝 0] (fun r ↦ r) := by
    simpa only [hU_deriv0] using contDiffAt_isBigO_sub_const (hU'_smooth.of_le (by norm_num))
  have hU''_O1 : (fun r ↦ deriv (deriv U) r) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    contDiffAt_isBigO_one
      (hU'_smooth.derivWithin (by norm_num) : ContDiffAt ℝ 1 (deriv (deriv U)) 0).continuousAt
  have hU_ev_sub : (fun R : ℝ ↦ U R⁻¹ - (1 + (R : ℂ)⁻¹ • adiabaticConnection V L d))
      =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    have hcomp := hU_taylor.comp_tendsto tendsto_inv_atTop_nhds_zero
    have hcongr : (fun R : ℝ ↦ U R⁻¹ - (1 + (R : ℂ)⁻¹ • adiabaticConnection V L d)) =
        (fun R : ℝ ↦ U R⁻¹ - (1 + R⁻¹ • adiabaticConnection V L d)) := by
      ext R; simp [Complex.real_smul]
    rw [hcongr]; exact hcomp.trans isBigO_rpow_neg_two
  have hUc_O1_sub : (fun R : ℝ ↦ (U R⁻¹)ᴴ - 1) =O[atTop] (fun R : ℝ ↦ R⁻¹) := by
    have h1 : (fun r : ℝ ↦ (U r)ᴴ - 1) =O[𝓝 0] (fun r ↦ r) := by
      obtain ⟨c, hc⟩ := isBigO_iff.mp hU_sub1
      refine isBigO_iff.mpr ⟨c, hc.mono fun r hr ↦ ?_⟩
      have hnorm : ‖(U r)ᴴ - 1‖ = ‖U r - 1‖ := by
        calc ‖(U r)ᴴ - 1‖ = ‖(U r - 1)ᴴ‖ := by
              rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
          _ = ‖U r - 1‖ := Matrix.frobenius_norm_conjTranspose _
      rwa [hnorm]
    exact h1.comp_tendsto tendsto_inv_atTop_nhds_zero
  have hU'_ev : (fun R : ℝ ↦ deriv U R⁻¹ - adiabaticConnection V L d) =O[atTop]
      (fun R : ℝ ↦ R⁻¹) := hU'_sub.comp_tendsto tendsto_inv_atTop_nhds_zero
  have hU'_O1 : (fun R : ℝ ↦ deriv U R⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hc : (fun _ : ℝ ↦ adiabaticConnection V L d) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_const_const _ one_ne_zero _
    have hinv_O1 : (fun R : ℝ ↦ R⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun R hR ↦ by
        rw [one_mul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), norm_one]
        exact inv_le_one_of_one_le₀ hR⟩
    exact ((hU'_ev.trans hinv_O1).add hc).congr_left fun R ↦ sub_add_cancel _ _
  have hU''_O1_top : (fun R : ℝ ↦ deriv (deriv U) R⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    hU''_O1.comp_tendsto tendsto_inv_atTop_nhds_zero
  have hR2_O : (fun R : ℝ ↦ -(R ^ 2)⁻¹) =O[atTop] (fun R : ℝ ↦ R ^ (-2 : ℝ)) := by
    refine isBigO_iff.mpr ⟨1, inv_eventually_pos_atTop.mono fun R hR ↦ ?_⟩
    rw [one_mul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg R)),
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
      show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hR3_O : (fun R : ℝ ↦ (2 : ℝ) / R ^ 3) =O[atTop] (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
    refine isBigO_iff.mpr ⟨2, inv_eventually_pos_atTop.mono fun R hR ↦ ?_⟩
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (pow_nonneg hR.le 3)),
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
      show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  have hR4_O : (fun R : ℝ ↦ (R ^ 4)⁻¹) =O[atTop] (fun R : ℝ ↦ R ^ (-4 : ℝ)) := by
    refine isBigO_iff.mpr ⟨1, inv_eventually_pos_atTop.mono fun R hR ↦ ?_⟩
    rw [one_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hR.le 4)),
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), Real.rpow_neg hR.le,
      show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine
    { eventually_unitary := Eventually.of_forall fun R ↦
        Submonoid.mul_mem (Matrix.unitaryGroup ι ℂ) hV (hU_unit R⁻¹)
      eventually_contDiff := hW_ev_smooth.mono fun R hR K' N' ↦
        (matrix_entryCLM_contDiff K' N').contDiffAt.comp R (hR.of_le (by norm_num))
      eventually_diag := by
        refine (hdiag_eq.and inv_eventually_pos_atTop).mono fun R ⟨hDR, _hRpos⟩ ↦ ?_
        rw [hDR]; dsimp only [W]
        have hLsmul : (R : ℂ)⁻¹ • L = R⁻¹ • L := by ext i j; simp [Complex.real_smul]
        rw [Matrix.conjTranspose_mul, hLsmul]
        calc
          (U R⁻¹)ᴴ * Vᴴ * (C + R⁻¹ • L) * (V * U R⁻¹)
              = (U R⁻¹)ᴴ * (Vᴴ * C * V + R⁻¹ • (Vᴴ * L * V)) * U R⁻¹ := by
                  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                    Matrix.mul_assoc]
          _ = (U R⁻¹)ᴴ * (D₀ + R⁻¹ • L₀) * U R⁻¹ := by rw [hdiag]
          _ = M R⁻¹ := (hM_eq R⁻¹).symm
      diag_expansion := ?_
      unitary_expansion := ?_
      deriv_expansion := ?_
      deriv2_expansion := ?_ }
  · have hMtaylor : (fun r ↦ M r - (M 0 + r • deriv M 0)) =O[𝓝 0] (fun r ↦ r ^ 2) :=
      contDiffAt_isBigO_sub_taylor1 (hM_smooth.of_le (by norm_num))
    have hcomp := (hMtaylor.comp_tendsto tendsto_inv_atTop_nhds_zero).trans isBigO_rpow_neg_two
    have hsub : (fun R : ℝ ↦ Matrix.diagonal (fun K ↦ (D R K : ℂ)) -
        (D₀ + (R : ℂ)⁻¹ • firstOrderDiagMatrix V L)) =ᶠ[atTop]
        (fun R : ℝ ↦ M R⁻¹ - (M 0 + R⁻¹ • deriv M 0)) := by
      refine hdiag_eq.mono fun R hDR ↦ ?_
      change Matrix.diagonal (fun K ↦ (D R K : ℂ)) -
          (D₀ + (R : ℂ)⁻¹ • firstOrderDiagMatrix V L) =
        M R⁻¹ - (M 0 + R⁻¹ • deriv M 0)
      rw [hDR, hM0, hM_deriv0]; dsimp only [D₀]; congr 1; ext i j; simp [Complex.real_smul]
    exact hcomp.congr' hsub.symm EventuallyEq.rfl
  · obtain ⟨c, hc⟩ := isBigO_iff.mp hU_ev_sub
    refine isBigO_iff.mpr ⟨‖V‖ * c, hc.mono fun R hR ↦ ?_⟩
    have heq : W R - (V + (R : ℂ)⁻¹ • firstOrderUnitary V L d) =
        V * (U R⁻¹ - (1 + (R : ℂ)⁻¹ • adiabaticConnection V L d)) := by
      dsimp only [W]
      rw [firstOrderUnitary_def, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    rw [heq]
    calc
      ‖V * (U R⁻¹ - (1 + (R : ℂ)⁻¹ • adiabaticConnection V L d))‖
          ≤ ‖V‖ * ‖U R⁻¹ - (1 + (R : ℂ)⁻¹ • adiabaticConnection V L d)‖ :=
            Matrix.frobenius_norm_mul _ _
      _ ≤ ‖V‖ * (c * ‖R ^ (-2 : ℝ)‖) := mul_le_mul_of_nonneg_left hR (norm_nonneg V)
      _ = (‖V‖ * c) * ‖R ^ (-2 : ℝ)‖ := by ring
  · have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    have hW_deriv : ∀ᶠ R in atTop,
        (W R)ᴴ * deriv W R - (-(((R : ℂ) ^ 2)⁻¹ • adiabaticConnection V L d)) =
          -(R ^ 2)⁻¹ • ((U R⁻¹)ᴴ - 1) * deriv U R⁻¹ +
            (-(R ^ 2)⁻¹ • (deriv U R⁻¹ - adiabaticConnection V L d)) := by
      refine ((tendsto_inv_atTop_nhds_zero.eventually (hU_smooth.eventually (by norm_num))).and
          inv_eventually_pos_atTop).mono fun R ⟨hUR, hRpos⟩ ↦ ?_
      have hUinv_diff : HasDerivAt (fun r ↦ U r⁻¹) (-(R ^ 2)⁻¹ • deriv U R⁻¹) R :=
        (hUR.differentiableAt (by norm_num)).hasDerivAt.scomp R (hasDerivAt_inv hRpos.ne')
      have hW_has : HasDerivAt W (V * (-(R ^ 2)⁻¹ • deriv U R⁻¹)) R :=
        (hasDerivAt_matrix_mul (hasDerivAt_const R V) hUinv_diff).congr_deriv (by simp)
      have hWd : deriv W R = V * (-(R ^ 2)⁻¹ • deriv U R⁻¹) := hW_has.deriv
      rw [hWd]; dsimp only [W]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hVV,
        Matrix.one_mul]
      have hsm : -(((R : ℂ) ^ 2)⁻¹ • adiabaticConnection V L d) =
          -(R ^ 2)⁻¹ • adiabaticConnection V L d := by ext i j; simp [Complex.real_smul]
      rw [hsm, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, smul_sub,
        smul_sub]
      abel
    have ht1 : (fun R : ℝ ↦ -(R ^ 2)⁻¹ • ((U R⁻¹)ᴴ - 1) * deriv U R⁻¹) =O[atTop]
        (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
      refine ((hR2_O.smul hUc_O1_sub).mul hU'_O1).congr' EventuallyEq.rfl ?_
      filter_upwards [inv_eventually_pos_atTop] with R hR
      change (R ^ (-2 : ℝ) • R⁻¹) * (1 : ℝ) = R ^ (-3 : ℝ)
      rw [smul_eq_mul, mul_one, ← Real.rpow_neg_one, ← Real.rpow_add hR]; norm_num
    have ht2 : (fun R : ℝ ↦ -(R ^ 2)⁻¹ • (deriv U R⁻¹ - adiabaticConnection V L d)) =O[atTop]
        (fun R : ℝ ↦ R ^ (-3 : ℝ)) := by
      refine (hR2_O.smul hU'_ev).congr' EventuallyEq.rfl ?_
      filter_upwards [inv_eventually_pos_atTop] with R hR
      change R ^ (-2 : ℝ) • R⁻¹ = R ^ (-3 : ℝ)
      rw [smul_eq_mul, ← Real.rpow_neg_one, ← Real.rpow_add hR]; norm_num
    exact (ht1.add ht2).congr' (Filter.Eventually.mono hW_deriv fun _ ↦ Eq.symm) EventuallyEq.rfl
  · have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    have hW_deriv2 : ∀ᶠ R in atTop,
        (W R)ᴴ * deriv (deriv W) R - ((2 / (R : ℂ) ^ 3) • adiabaticConnection V L d) =
          (2 / R ^ 3) • ((U R⁻¹)ᴴ - 1) * deriv U R⁻¹ +
            (2 / R ^ 3) • (deriv U R⁻¹ - adiabaticConnection V L d) +
            (R ^ 4)⁻¹ • ((U R⁻¹)ᴴ * deriv (deriv U) R⁻¹) := by
      have hU_ev2 : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 U r :=
        (hU_smooth.of_le (by norm_num)).eventually (by norm_num)
      refine ((tendsto_inv_atTop_nhds_zero.eventually hU_ev2).and
          inv_eventually_pos_atTop).mono fun R ⟨hUR, hRpos⟩ ↦ ?_
      have hne : R ≠ 0 := hRpos.ne'
      have hU_ev_r : ∀ᶠ r in 𝓝 R, ContDiffAt ℝ 2 U r⁻¹ ∧ r ≠ 0 :=
        ((continuousAt_inv₀ hne).tendsto.eventually (hUR.eventually (by norm_num))).and
          (continuousAt_id.eventually_ne hne)
      have hEqW : deriv W =ᶠ[𝓝 R] fun r ↦ V * deriv (fun s ↦ U s⁻¹) r := by
        refine hU_ev_r.mono fun r ⟨hr, hr0⟩ ↦ ?_
        have hd : HasDerivAt (fun s ↦ U s⁻¹) (deriv (fun s ↦ U s⁻¹) r) r :=
          ((hr.comp r (contDiffAt_inv ℝ hr0)).differentiableAt (by norm_num)).hasDerivAt
        exact (hasDerivAt_matrix_mul (hasDerivAt_const r V) hd).deriv.trans (by simp)
      have h2_has : HasDerivAt (fun r ↦ V * deriv (fun s ↦ U s⁻¹) r)
          (V * deriv (deriv (fun s ↦ U s⁻¹)) R) R := by
        have hUinv2 : ContDiffAt ℝ 2 (fun s ↦ U s⁻¹) R := hUR.comp R (contDiffAt_inv ℝ hne)
        have hd2 : HasDerivAt (deriv (fun s ↦ U s⁻¹)) (deriv (deriv (fun s ↦ U s⁻¹)) R) R :=
          ((hUinv2.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt
            (by norm_num)).hasDerivAt
        exact (hasDerivAt_matrix_mul (hasDerivAt_const R V) hd2).congr_deriv (by simp)
      have hdW : deriv (deriv W) R = deriv (fun r ↦ V * deriv (fun s ↦ U s⁻¹) r) R :=
        hEqW.deriv_eq
      have hdW1 : deriv (fun r ↦ V * deriv (fun s ↦ U s⁻¹) r) R =
          V * deriv (deriv (fun s ↦ U s⁻¹)) R := h2_has.deriv
      have hdW2 : deriv (deriv (fun s ↦ U s⁻¹)) R =
          (2 / R ^ 3) • deriv U R⁻¹ + (R ^ 4)⁻¹ • deriv (deriv U) R⁻¹ :=
        deriv2_comp_inv hne hUR
      rw [hdW, hdW1, hdW2]
      dsimp only [W]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hVV,
        Matrix.one_mul]
      have hsm : (2 / (R : ℂ) ^ 3) • adiabaticConnection V L d =
          (2 / R ^ 3) • adiabaticConnection V L d := by ext i j; simp [Complex.real_smul]
      rw [hsm, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
      have hsub : (U R⁻¹)ᴴ * deriv U R⁻¹ - adiabaticConnection V L d =
          ((U R⁻¹)ᴴ - 1) * deriv U R⁻¹ + (deriv U R⁻¹ - adiabaticConnection V L d) := by
        rw [Matrix.sub_mul, Matrix.one_mul]; abel
      rw [Matrix.smul_mul (2 / R ^ 3 : ℝ) ((U R⁻¹)ᴴ - 1) _]
      rw [add_sub_right_comm, ← smul_sub, hsub, smul_add]
    have hUc_O1 : (fun R : ℝ ↦ (U R⁻¹)ᴴ) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      have hc : (fun _ : ℝ ↦ (1 : Matrix ι ι ℂ)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
        isBigO_const_const _ one_ne_zero _
      have hinv_O1 : (fun R : ℝ ↦ R⁻¹) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
        isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun R hR ↦ by
          rw [one_mul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), norm_one]
          exact inv_le_one_of_one_le₀ hR⟩
      exact ((hUc_O1_sub.trans hinv_O1).add hc).congr_left fun R ↦ sub_add_cancel _ _
    have ht1 : (fun R : ℝ ↦ (2 / R ^ 3) • ((U R⁻¹)ᴴ - 1) * deriv U R⁻¹) =O[atTop]
        (fun R : ℝ ↦ R ^ (-4 : ℝ)) := by
      refine ((hR3_O.smul hUc_O1_sub).mul hU'_O1).congr' EventuallyEq.rfl ?_
      filter_upwards [inv_eventually_pos_atTop] with R hR
      change (R ^ (-3 : ℝ) • R⁻¹) * (1 : ℝ) = R ^ (-4 : ℝ)
      rw [smul_eq_mul, mul_one, ← Real.rpow_neg_one, ← Real.rpow_add hR]; norm_num
    have ht2 : (fun R : ℝ ↦ (2 / R ^ 3) • (deriv U R⁻¹ - adiabaticConnection V L d)) =O[atTop]
        (fun R : ℝ ↦ R ^ (-4 : ℝ)) := by
      refine (hR3_O.smul hU'_ev).congr' EventuallyEq.rfl ?_
      filter_upwards [inv_eventually_pos_atTop] with R hR
      change R ^ (-3 : ℝ) • R⁻¹ = R ^ (-4 : ℝ)
      rw [smul_eq_mul, ← Real.rpow_neg_one, ← Real.rpow_add hR]; norm_num
    have ht3 : (fun R : ℝ ↦ (R ^ 4)⁻¹ • ((U R⁻¹)ᴴ * deriv (deriv U) R⁻¹)) =O[atTop]
        (fun R : ℝ ↦ R ^ (-4 : ℝ)) := by
      simpa using hR4_O.smul (hUc_O1.mul hU''_O1_top)
    exact ((ht1.add ht2).add ht3).congr'
      (Filter.Eventually.mono hW_deriv2 fun _ ↦ Eq.symm) EventuallyEq.rfl

end Papers.arxiv_2206_07374
