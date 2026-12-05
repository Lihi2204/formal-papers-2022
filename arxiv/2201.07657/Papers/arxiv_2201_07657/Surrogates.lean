module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Thi Khanh Hien, Dimitri Papadimitriou,
   "Multiblock ADMM for nonsmooth nonconvex optimization with nonlinear coupling constraints",
   arXiv:2201.07657, https://arxiv.org/abs/2201.07657. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.FirstOrder.RelativeSmoothness
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
public import Papers.arxiv_2201_07657.Defs

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Block Surrogate Families, Conditions 1–3 Verification, and Concave Norm Example

Formalization of Example 1 (`example:surrogates`), Remark 1 (`remark1`), and Appendix B
(`appendix:example`) from Le Thi Khanh Hien and Dimitri Papadimitriou, *Multiblock ADMM for
nonsmooth nonconvex optimization with nonlinear coupling constraints* (`arXiv:2201.07657`,
Sections 2–3 and Appendix B).

## Main declarations

- **Example 1 (`example:surrogates`)**: `proximalSurrogate` (`proximalSurrogate_quadratic`),
  `quadraticSurrogate` (`quadraticSurrogate_id`), `lipschitzGradSurrogate`, `bregmanSurrogate`
  (`bregmanSurrogate_half_norm_sq`), and
  `isBlockSurrogate_{proximal,bregman,lipschitzGrad,quadratic}Surrogate`.
- **Remark 1 (`remark1`)**: augmented-Lagrangian surrogates
  `lag{Proximal,Quadratic,LipschitzGrad,Bregman}Surrogate`, their `IsBlockSurrogate` proofs,
  `ConditionC3` (`conditionC3_lag*`), divergence kernel criteria
  `isDivergenceKernel_{bregmanDivergence,half_norm_sq}`, `ConditionC1` (`conditionC1_lag*`), and
  `ConditionC2` (`conditionC2_lag*` and `*_of_convexOn_toReal`).
- **Appendix B (`appendix:example`)**: `concaveNormSurrogate`,
  `isBlockSurrogate_concaveNormSurrogate`, and `concaveNormSurrogate_subdiff_closeness`
  establishing Assumption 2(ii) (`eq:l1`) with Lipschitz constant `L_fHat i + LHat'_i`.

## Source correspondence

- `mADMM.tex`: Example 1 (`example:surrogates`, lines 239–275),
  Remark 1 (`remark1`, lines 354–369), and Appendix B (`appendix:example`, lines 1141–1169).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_07657

open Filter Set Topology InnerProductSpace

/-! ### Private calculus, quadratic-form, and variational helpers -/

private noncomputable def blockInj {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (i : Fin m) :
    E i →L[ℝ] PiLp 2 E where
  toLinearMap :=
    { toFun := fun xi ↦ WithLp.toLp 2 (Function.update 0 i xi)
      map_add' := fun _ _ ↦ by
        ext j; by_cases h : j = i <;> [subst h; skip] <;> simp [Function.update_of_ne, *]
      map_smul' := fun _ _ ↦ by
        ext j; by_cases h : j = i <;> [subst h; skip] <;> simp [Function.update_of_ne, *] }
  cont := (PiLp.continuous_toLp 2 E).comp <| continuous_pi fun j ↦ by
    by_cases h : j = i
    · subst h; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne h]; exact continuous_const

private lemma blockUpdate_eq_add_blockInj {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (z : PiLp 2 E) (i : Fin m) (xi : E i) :
    blockUpdate z i xi = blockUpdate z i 0 + blockInj i xi := by
  ext j; by_cases h : j = i
  · subst h; simp [PiLp.add_apply, blockUpdate_def, blockInj]
  · simp [PiLp.add_apply, blockUpdate_def, blockInj, Function.update_of_ne h]

private lemma norm_ofLp_le_piLp {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : PiLp 2 E) (i : Fin m) : ‖x.ofLp i‖ ≤ ‖x‖ := by
  have hsq : ‖x.ofLp i‖ ^ 2 ≤ ‖x‖ ^ 2 := PiLp.norm_sq_eq_of_L2 (β := E) x ▸
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x.ofLp j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (x.ofLp i), norm_nonneg x]

private lemma continuous_piLp_coord {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] (i : Fin m) : Continuous (fun x : PiLp 2 E ↦ x.ofLp i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 E)

private lemma continuous_blockUpdate_prod {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] (i : Fin m) :
    Continuous (fun p : E i × PiLp 2 E ↦ blockUpdate p.2 i p.1) := by
  refine (PiLp.continuous_toLp 2 E).comp (continuous_pi fun j ↦ ?_)
  by_cases h : j = i
  · subst h; simp only [Function.update_self]; exact continuous_fst
  · simp only [Function.update_of_ne h]; exact (continuous_piLp_coord j).comp continuous_snd

private lemma hasFDerivAt_blockUpdate {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (z : PiLp 2 E) (i : Fin m) (xi : E i) :
    HasFDerivAt (fun w : E i ↦ blockUpdate z i w) (blockInj i) xi := by
  rw [show (fun w : E i ↦ blockUpdate z i w) = fun w ↦ blockUpdate z i 0 + blockInj i w from
    funext fun w ↦ blockUpdate_eq_add_blockInj z i w]
  simpa using (blockInj i).hasFDerivAt.const_add (blockUpdate z i 0)

private lemma contDiff_blockUpdate {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (z : PiLp 2 E) (i : Fin m) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun w : E i ↦ blockUpdate z i w) := by
  have hclm : ContDiff ℝ n (⇑(blockInj i : E i →L[ℝ] PiLp 2 E)) :=
    ContinuousLinearMap.contDiff (blockInj i : E i →L[ℝ] PiLp 2 E)
  rw [show (fun w : E i ↦ blockUpdate z i w) = fun w ↦ blockUpdate z i 0 + blockInj i w from
    funext fun w ↦ blockUpdate_eq_add_blockInj z i w]
  exact contDiff_const.add hclm

private lemma inner_blockGrad_eq_fderiv {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (ψ : PiLp 2 E → ℝ) (i : Fin m) (z : PiLp 2 E) (v : E i) :
    ⟪blockGrad ψ i z, v⟫_ℝ = fderiv ℝ (fun w : E i ↦ ψ (blockUpdate z i w)) (z.ofLp i) v := by
  rw [blockGrad_def, gradient, ← innerSL_apply_apply]
  have hdual : innerSL ℝ ((InnerProductSpace.toDual ℝ (E i)).symm
      (fderiv ℝ (fun w : E i ↦ ψ (blockUpdate z i w)) (z.ofLp i))) =
      fderiv ℝ (fun w : E i ↦ ψ (blockUpdate z i w)) (z.ofLp i) := by ext w; simp
  rw [hdual]

private lemma continuous_blockGrad_of_contDiff {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {ψ : PiLp 2 E → ℝ} (hψ : ContDiff ℝ 1 ψ) (i : Fin m) : Continuous (blockGrad ψ i) := by
  have heq : blockGrad ψ i = fun z : PiLp 2 E ↦
      (InnerProductSpace.toDual ℝ (E i)).symm ((fderiv ℝ ψ z).comp (blockInj i)) := by
    ext z
    have hcomp : HasFDerivAt (fun w : E i ↦ ψ (blockUpdate z i w))
        ((fderiv ℝ ψ z).comp (blockInj i)) (z.ofLp i) := by
      have h1 : HasFDerivAt ψ (fderiv ℝ ψ z) (blockUpdate z i (z.ofLp i)) := by
        rw [blockUpdate_self]; exact (hψ.differentiable one_ne_zero z).hasFDerivAt
      exact h1.comp (z.ofLp i) (hasFDerivAt_blockUpdate z i (z.ofLp i))
    rw [blockGrad_def, gradient, hcomp.fderiv]
  rw [heq]; exact (InnerProductSpace.toDual ℝ (E i)).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ (E i) (PiLp 2 E) ℝ).flip (blockInj i)).continuous.comp
      (hψ.continuous_fderiv one_ne_zero))

private noncomputable def selfAdjointDualCLM {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Q : H →L[ℝ] H) : H →L[ℝ] (H →L[ℝ] ℝ) where
  toLinearMap :=
    { toFun := fun y ↦ innerSL ℝ (Q y)
      map_add' := fun _ _ ↦ by ext v; simp [map_add]
      map_smul' := fun _ _ ↦ by ext v; simp [map_smul] }
  cont := (innerSL ℝ).continuous.comp Q.continuous

private lemma selfAdjointDualCLM_apply {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Q : H →L[ℝ] H) (y v : H) :
    selfAdjointDualCLM Q y v = ⟪Q y, v⟫_ℝ := rfl

private lemma isSelfAdjoint_inner_symm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : H →L[ℝ] H} (hQ : IsSelfAdjoint Q) (u v : H) : ⟪u, Q v⟫_ℝ = ⟪Q u, v⟫_ℝ := by
  conv_lhs => rw [← hQ.adjoint_eq]; exact ContinuousLinearMap.adjoint_inner_right Q u v

private lemma hasFDerivAt_half_inner_self_clm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : H →L[ℝ] H} (hQ : IsSelfAdjoint Q) (y : H) :
    HasFDerivAt (fun x : H ↦ (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ) (selfAdjointDualCLM Q y) y := by
  have hb := ((isBoundedBilinearMap_inner (𝕜 := ℝ)).hasFDerivAt (y, Q y)).comp y
    ((hasFDerivAt_id y).prodMk Q.hasFDerivAt)
  convert hb.const_mul (1 / 2 : ℝ) using 1
  · ext v; simp
  · ext v; change ⟪Q y, v⟫_ℝ = (1 / 2 : ℝ) * (⟪y, Q v⟫_ℝ + ⟪v, Q y⟫_ℝ)
    rw [isSelfAdjoint_inner_symm hQ y v, real_inner_comm v (Q y)]; ring

private lemma fderiv_half_inner_self_clm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : H →L[ℝ] H} (hQ : IsSelfAdjoint Q) :
    fderiv ℝ (fun x : H ↦ (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ) = selfAdjointDualCLM Q :=
  funext fun y ↦ (hasFDerivAt_half_inner_self_clm hQ y).fderiv

private lemma contDiff_half_inner_self_clm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Q : H →L[ℝ] H) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : H ↦ (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ) :=
  contDiff_const.mul (ContDiff.inner ℝ (contDiff_id (𝕜 := ℝ)) (ContinuousLinearMap.contDiff Q))

private lemma bregmanDivergence_half_inner_self_clm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : H →L[ℝ] H} (hQ : IsSelfAdjoint Q) (x y : H) :
    bregmanDivergence (fun z : H ↦ (1 / 2 : ℝ) * ⟪z, Q z⟫_ℝ) x y =
      (1 / 2 : ℝ) * ⟪x - y, Q (x - y)⟫_ℝ := by
  rw [(hasFDerivAt_half_inner_self_clm hQ y).bregmanDivergence_eq]
  simp only [selfAdjointDualCLM_apply, inner_sub_left, inner_sub_right, map_sub]
  rw [isSelfAdjoint_inner_symm hQ y x, real_inner_comm x (Q y), real_inner_comm (Q y) y]; ring

private lemma strongConvexOn_half_inner_self_clm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Q : H →L[ℝ] H} (hQ : IsSelfAdjoint Q) {μ : ℝ} (hpos : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪v, Q v⟫_ℝ) :
    StrongConvexOn univ μ (fun x : H ↦ (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ) := by
  rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hasFDerivAt_half_inner_self_clm hQ x).hasFDerivWithinAt)]
  intro x _ y _; simp only [selfAdjointDualCLM_apply, ← map_sub]
  rw [← isSelfAdjoint_inner_symm hQ (x - y) (x - y)]; exact hpos (x - y)

private lemma quadratic_majorizes_of_hess_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : H → ℝ} (hg_C2 : ContDiff ℝ 2 g) {Q : H →L[ℝ] H} (hQ_sa : IsSelfAdjoint Q)
    (hhess : ∀ w v : H, fderiv ℝ (fderiv ℝ g) w v v ≤ ⟪v, Q v⟫_ℝ) (xi y : H) :
    g xi ≤ g y + fderiv ℝ g y (xi - y) + (1 / 2 : ℝ) * ⟪xi - y, Q (xi - y)⟫_ℝ := by
  let q : H → ℝ := fun w ↦ (1 / 2 : ℝ) * ⟪w, Q w⟫_ℝ
  have hq_C2 : ContDiff ℝ 2 q := contDiff_half_inner_self_clm Q 2
  have hhess_η : ∀ w ∈ segment ℝ y xi,
      0 * ‖xi - y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun u ↦ q u - g u)) w (xi - y) (xi - y) := by
    intro w _; rw [zero_mul]
    have hsub1 : fderiv ℝ (fun u ↦ q u - g u) = fun u ↦ fderiv ℝ q u - fderiv ℝ g u :=
      funext fun u ↦ fderiv_fun_sub (hq_C2.differentiable two_ne_zero u)
        (hg_C2.differentiable two_ne_zero u)
    have hsub2 : fderiv ℝ (fderiv ℝ (fun u ↦ q u - g u)) w =
        fderiv ℝ (fderiv ℝ q) w - fderiv ℝ (fderiv ℝ g) w := by
      rw [hsub1]; exact fderiv_fun_sub
        ((hq_C2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w)
        ((hg_C2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w)
    rw [hsub2, sub_apply, sub_apply, fderiv_half_inner_self_clm hQ_sa, ContinuousLinearMap.fderiv]
    simp only [selfAdjointDualCLM_apply]
    rw [← isSelfAdjoint_inner_symm hQ_sa (xi - y) (xi - y)]; linarith [hhess w (xi - y)]
  have htay := Convex.quadratic_le_taylorRemainder_of_segment isOpen_univ
    (hq_C2.sub hg_C2).contDiffOn (subset_univ _) hhess_η
  have hq_rem : q xi - q y - fderiv ℝ q y (xi - y) = (1 / 2 : ℝ) * ⟪xi - y, Q (xi - y)⟫_ℝ := by
    simpa [q, bregmanDivergence_def] using bregmanDivergence_half_inner_self_clm hQ_sa xi y
  rw [Convex.taylorRemainder_def, fderiv_fun_sub (hq_C2.differentiable two_ne_zero _)
    (hg_C2.differentiable two_ne_zero _), sub_apply] at htay; linarith

private lemma lipschitzGrad_majorizes {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : H → ℝ} (hg_diff : ∀ w : H, DifferentiableAt ℝ g w)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ u v : H, ‖gradient g u - gradient g v‖ ≤ L * ‖u - v‖)
    (xi y : H) : g xi ≤ g y + fderiv ℝ g y (xi - y) + L / 2 * ‖xi - y‖ ^ 2 := by
  refine le_add_fderiv_add_div_two convex_univ
    (fun w _ ↦ (hg_diff w).hasFDerivAt.hasFDerivWithinAt) (fun u _ v _ ↦ ?_)
    (mem_univ xi) (mem_univ y)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL (norm_nonneg _)) fun w ↦ ?_
  have hga : ∀ a : H, fderiv ℝ g a w = ⟪gradient g a, w⟫_ℝ := fun a ↦ by
    rw [gradient, ← innerSL_apply_apply]
    have h1 : innerSL ℝ ((InnerProductSpace.toDual ℝ H).symm (fderiv ℝ g a)) = fderiv ℝ g a := by
      ext b; simp
    rw [h1]
  rw [sub_apply, hga u, hga v, ← inner_sub_left, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hlip u v) (norm_nonneg w))

private lemma continuous_bregmanDivergence_prod {H Z : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace Z]
    {h : H → ℝ} (hh_C1 : ContDiff ℝ 1 h) (f : Z → H) (hf : Continuous f) :
    Continuous (fun p : H × Z ↦ bregmanDivergence h p.1 (f p.2)) :=
  (((hh_C1.continuous.comp continuous_fst).sub (hh_C1.continuous.comp (hf.comp continuous_snd))).sub
    (isBoundedBilinearMap_apply.continuous.comp
      (((hh_C1.continuous_fderiv one_ne_zero).comp (hf.comp continuous_snd)).prodMk
        (continuous_fst.sub (hf.comp continuous_snd)))))

private lemma hasFDerivAt_blockGrad_inner_sub {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (ψ : PiLp 2 E → ℝ) (i : Fin m) (z : PiLp 2 E) :
    HasFDerivAt (fun xi : E i ↦ ⟪blockGrad ψ i z, xi - z.ofLp i⟫_ℝ)
      (fderiv ℝ (fun w : E i ↦ ψ (blockUpdate z i w)) (z.ofLp i)) (z.ofLp i) := by
  set y := z.ofLp i; set g_z : E i → ℝ := fun w ↦ ψ (blockUpdate z i w)
  convert (fderiv ℝ g_z y).hasFDerivAt.sub_const (fderiv ℝ g_z y y) using 1
  ext xi; rw [inner_blockGrad_eq_fderiv ψ i z, (fderiv ℝ g_z y).map_sub xi y]

private lemma contDiff_bregman_sub_self {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {h : H → ℝ} (hh_C1 : ContDiff ℝ 1 h) (y : H) :
    ContDiff ℝ 1 (fun xi : H ↦ bregmanDivergence h xi y) :=
  (hh_C1.sub contDiff_const).sub
    (((fderiv ℝ h y).contDiff (𝕜 := ℝ) (n := 1)).comp ((contDiff_id (𝕜 := ℝ)).sub contDiff_const))

private lemma continuous_blockAffine {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {ψ : PiLp 2 E → ℝ} (hψ : ContDiff ℝ 1 ψ) (i : Fin m) :
    Continuous (fun p : E i × PiLp 2 E ↦ ψ p.2 + ⟪blockGrad ψ i p.2, p.1 - p.2.ofLp i⟫_ℝ) :=
  (hψ.continuous.comp continuous_snd).add (continuous_inner.comp
    (((continuous_blockGrad_of_contDiff hψ i).comp continuous_snd).prodMk
      (continuous_fst.sub ((continuous_piLp_coord i).comp continuous_snd))))

private lemma strongConvexOn_affine_add {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {q : H → ℝ} {μ : ℝ} (hq_diff : Differentiable ℝ q) (hq_sc : StrongConvexOn univ μ q)
    (c : ℝ) (v y : H) : StrongConvexOn univ μ (fun w : H ↦ c + ⟪v, w - y⟫_ℝ + q w) := by
  have hlin : ∀ w : H, HasFDerivAt (fun u : H ↦ c + ⟪v, u - y⟫_ℝ) (innerSL ℝ v) w := fun w ↦ by
    convert ((innerSL ℝ v).hasFDerivAt.sub_const (innerSL ℝ v y)).const_add c using 1
    ext u; simp [inner_sub_right]
  have hadd : ∀ w : H,
      HasFDerivAt (fun u : H ↦ c + ⟪v, u - y⟫_ℝ + q u) (innerSL ℝ v + fderiv ℝ q w) w :=
    fun w ↦ (hlin w).add (hq_diff w).hasFDerivAt
  have hmono := (strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    (fun w _ ↦ (hq_diff w).hasFDerivAt.hasFDerivWithinAt)).mp hq_sc
  rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    (fun w _ ↦ (hadd w).hasFDerivWithinAt)]
  intro u _ w _
  simpa only [sub_apply, add_apply, add_sub_add_left_eq_sub] using
    hmono u (mem_univ u) w (mem_univ w)

private lemma concaveOn_tangent_le {f : ℝ → ℝ}
    (hconv : ConcaveOn ℝ univ f) (hdiff : Differentiable ℝ f) (a b : ℝ) :
    f a ≤ f b + deriv f b * (a - b) := by
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt (s := univ) (f := -f) convex_univ
    (fun x _ ↦ (hdiff x).neg.hasFDerivAt.hasFDerivWithinAt)).mp hconv.neg a (mem_univ a) b
    (mem_univ b)
  have hd : fderiv ℝ (-f) b (a - b) = -(deriv f b * (a - b)) := by
    rw [show (-f : ℝ → ℝ) = fun x ↦ -(f x) from rfl, fderiv_fun_neg, neg_apply,
      (hdiff b).hasDerivAt.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring
  simp only [Pi.neg_apply] at htan; linarith

private lemma frechetSubdiff_comp_norm_opNorm_le {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {g : ℝ → ℝ} {u : H} {η : H →L[ℝ] ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hη : η ∈ VariationalAnalysis.frechetSubdiff (fun x : H ↦ (g ‖x‖ : EReal)) u)
    (hslope : ∀ t : ℝ, g t ≤ g ‖u‖ + c * (t - ‖u‖)) : ‖η‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦ ?_
  have hdir : ∀ w : H, η w ≤ c * ‖w‖ := fun w ↦ le_of_forall_pos_le_add fun ε hε ↦ by
    have hev := hη.2.2 (ε / (‖w‖ + 1)) (div_pos hε (by positivity))
    have hline : Tendsto (fun t : ℝ ↦ u + t • w) (𝓝[>] 0) (𝓝 u) := by
      have hcont : Continuous (fun t : ℝ ↦ u + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, htb, ht0⟩ := ((hline.eventually hev).and self_mem_nhdsWithin).exists
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff, add_sub_cancel_left, map_smul, smul_eq_mul,
      norm_smul, Real.norm_of_nonneg ht0.le] at htb
    have htri : ‖u + t • w‖ - ‖u‖ ≤ t * ‖w‖ := by
      have h1 := norm_add_le u (t • w); rw [norm_smul, Real.norm_of_nonneg ht0.le] at h1; linarith
    have h1 := hslope ‖u + t • w‖
    have h2 : c * (‖u + t • w‖ - ‖u‖) ≤ c * (t * ‖w‖) := mul_le_mul_of_nonneg_left htri hc
    have h3 : (ε / (‖w‖ + 1)) * ‖w‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg w]
    exact (mul_le_mul_iff_right₀ ht0).mp (by nlinarith)
  rw [Real.norm_eq_abs, abs_le]; refine ⟨?_, hdir v⟩
  have hneg := hdir (-v); rw [map_neg, norm_neg] at hneg; linarith

private lemma norm_le_one_of_mem_limitingSubdiff_norm {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {x₀ : H} {ζ : H →L[ℝ] ℝ}
    (hζ : ζ ∈ VariationalAnalysis.limitingSubdiff (fun x : H ↦ (‖x‖ : EReal)) x₀) : ‖ζ‖ ≤ 1 := by
  rcases hζ with ⟨_, _, u, η, hmem, _, _, hη⟩
  exact le_of_tendsto' (continuous_norm.tendsto ζ |>.comp hη) fun n ↦
    frechetSubdiff_comp_norm_opNorm_le (g := id) zero_le_one (hmem n) fun t ↦ by simp

private lemma nonempty_limitingSubdiff_norm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x₀ : H) :
    (VariationalAnalysis.limitingSubdiff (fun x : H ↦ (‖x‖ : EReal)) x₀).Nonempty := by
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    exact ⟨0, VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin (EReal.coe_ne_bot _)
      (EReal.coe_ne_top _) (Filter.Eventually.of_forall fun _ ↦ EReal.coe_le_coe_iff.mpr (by simp))⟩
  · exact ⟨fderiv ℝ (fun x : H ↦ ‖x‖) x₀, by
      rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        (contDiffAt_norm ℝ hx₀)]; rfl⟩

private lemma mem_limitingSubdiff_const_mul_norm_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {c : ℝ} (hc : 0 ≤ c) (x₀ : H) (ξ : H →L[ℝ] ℝ) :
    ξ ∈ VariationalAnalysis.limitingSubdiff (fun x : H ↦ ((c * ‖x‖ : ℝ) : EReal)) x₀ ↔
      ∃ ζ ∈ VariationalAnalysis.limitingSubdiff (fun x : H ↦ (‖x‖ : EReal)) x₀, ξ = c • ζ := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · have hzero : (fun x : H ↦ (((0 : ℝ) * ‖x‖ : ℝ) : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) := by
      ext x; simp
    rw [hzero, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiffAt_const,
      Set.mem_singleton_iff]
    exact ⟨by rintro rfl; obtain ⟨ζ, hζ⟩ := nonempty_limitingSubdiff_norm x₀
              exact ⟨ζ, hζ, by simp⟩,
      by rintro ⟨ζ, _, rfl⟩; simp⟩
  · have hfrechet : ∀ (a : ℝ) (ha : 0 < a) (g : H → ℝ) (y : H) (η : H →L[ℝ] ℝ),
        η ∈ VariationalAnalysis.frechetSubdiff (fun x : H ↦ (g x : EReal)) y →
        a • η ∈ VariationalAnalysis.frechetSubdiff (fun x : H ↦ ((a * g x : ℝ) : EReal)) y :=
      fun a ha g y η hη ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ by
        filter_upwards [hη.2.2 (ε / a) (div_pos hε ha)] with w hw
        rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at hw ⊢
        have hmul := mul_le_mul_of_nonneg_left hw ha.le
        have hcancel : a * ((ε / a) * ‖w - y‖) = ε * ‖w - y‖ := by field_simp [ha.ne']
        simp only [smul_apply, smul_eq_mul]; linarith⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, u, η, hmem, hu, _, hη⟩
      have hmem' : ∀ n, c⁻¹ • η n ∈ VariationalAnalysis.frechetSubdiff
          (fun x : H ↦ (‖x‖ : EReal)) (u n) := fun n ↦ by
        have h1 := hfrechet c⁻¹ (inv_pos.mpr hpos) (fun x ↦ c * ‖x‖) (u n) (η n) (hmem n)
        rwa [show (fun x : H ↦ ((c⁻¹ * (c * ‖x‖) : ℝ) : EReal)) = fun x ↦ (‖x‖ : EReal) from
          funext fun x ↦ by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]] at h1
      exact ⟨c⁻¹ • ξ, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, fun n ↦ c⁻¹ • η n, hmem', hu,
        by convert (continuous_norm.tendsto x₀).comp hu <;> simp,
        tendsto_const_nhds.smul hη⟩, (smul_inv_smul₀ hpos.ne' ξ).symm⟩
    · rintro ⟨ζ, ⟨_, _, u, η, hmem, hu, _, hη⟩, rfl⟩
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, u, fun n ↦ c • η n,
        fun n ↦ hfrechet c hpos (fun x ↦ ‖x‖) (u n) (η n) (hmem n), hu, by
          convert (tendsto_const_nhds (x := c)).mul ((continuous_norm.tendsto x₀).comp hu) <;>
            simp [EReal.toReal_mul],
        tendsto_const_nhds.smul hη⟩

private lemma continuous_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma mem_limitingSubdiff_concave_comp_norm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {fHat : ℝ → ℝ}
    (hconc : ConcaveOn ℝ univ fHat) (hC1 : ContDiff ℝ 1 fHat)
    (hmono : ∀ t : ℝ, 0 ≤ t → 0 ≤ deriv fHat t) (x₀ : H) (ξ : H →L[ℝ] ℝ) :
    ξ ∈ VariationalAnalysis.limitingSubdiff (fun x : H ↦ (fHat ‖x‖ : EReal)) x₀ ↔
      ∃ ζ ∈ VariationalAnalysis.limitingSubdiff (fun x : H ↦ (‖x‖ : EReal)) x₀,
        ξ = deriv fHat ‖x₀‖ • ζ := by
  by_cases hx₀ : x₀ = 0
  · subst hx₀; simp only [norm_zero]; set c : ℝ := deriv fHat 0; have hc : 0 ≤ c := hmono 0 le_rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, u, η, hmem, hu, _, hη⟩
      have hbd : ∀ n : ℕ, ‖η n‖ ≤ deriv fHat ‖u n‖ := fun n ↦
        frechetSubdiff_comp_norm_opNorm_le (hmono _ (norm_nonneg _)) (hmem n) fun t ↦
          concaveOn_tangent_le hconc (hC1.differentiable one_ne_zero) t ‖u n‖
      have hlim_c : Tendsto (fun n ↦ deriv fHat ‖u n‖) atTop (𝓝 c) := by
        simpa only [Function.comp_def, norm_zero, c] using
          ((continuous_deriv_of_contDiff hC1).tendsto ‖(0 : H)‖).comp
            ((continuous_norm.tendsto 0).comp hu)
      have hnorm_le : ‖ξ‖ ≤ c :=
        le_of_tendsto_of_tendsto' (continuous_norm.tendsto ξ |>.comp hη) hlim_c hbd
      rcases eq_or_lt_of_le hc with hc0 | hcpos
      · obtain ⟨ζ, hζ⟩ := nonempty_limitingSubdiff_norm (0 : H)
        exact ⟨ζ, hζ, by simp [norm_le_zero_iff.mp (hc0 ▸ hnorm_le), ← hc0]⟩
      · refine ⟨c⁻¹ • ξ, VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _
          ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε _ ↦
            Filter.Eventually.of_forall fun w ↦ ?_⟩,
          (smul_inv_smul₀ hcpos.ne' ξ).symm⟩
        rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
        simp only [norm_zero, sub_zero, zero_add, smul_apply, smul_eq_mul]
        have h1 : ξ w ≤ c * ‖w‖ := ((le_abs_self _).trans
          ((Real.norm_eq_abs _).symm.trans_le (ξ.le_opNorm w))).trans
          (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg w))
        have hw1 : c⁻¹ * ξ w ≤ ‖w‖ := (mul_le_mul_of_nonneg_left h1
          (inv_nonneg.mpr hcpos.le)).trans_eq (by field_simp [hcpos.ne'])
        linarith [mul_nonneg (by positivity : 0 ≤ ε) (norm_nonneg w)]
    · rintro ⟨ζ, hζ, rfl⟩
      have hζ_norm : ‖ζ‖ ≤ 1 := norm_le_one_of_mem_limitingSubdiff_norm hζ
      refine VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _
        ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        ((hC1.differentiable one_ne_zero 0).hasDerivAt.tendsto_slope_zero) ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : H) hδ] with w hw
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
      simp only [norm_zero, sub_zero, smul_apply, smul_eq_mul]
      by_cases hw0 : w = 0
      · subst hw0; simp
      · have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hslope := hball (mem_compl_singleton_iff.mpr hwnorm_pos.ne')
          (by simpa [dist_eq_norm] using hw)
        rw [zero_add, smul_eq_mul, inv_mul_eq_div, Real.dist_eq, abs_lt] at hslope
        have h1 : (c - ε) * ‖w‖ ≤ fHat ‖w‖ - fHat 0 := by
          have hmul := mul_le_mul_of_nonneg_right hslope.1.le hwnorm_pos.le
          rw [sub_mul, div_mul_cancel₀ _ hwnorm_pos.ne'] at hmul; linarith
        have h2 : c * ζ w ≤ c * ‖w‖ := mul_le_mul_of_nonneg_left
          (((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (ζ.le_opNorm w))).trans
            (by simpa using mul_le_mul_of_nonneg_right hζ_norm hwnorm_pos.le)) hc
        linarith
  · have hnorm_cd : ContDiffAt ℝ 1 (fun x : H ↦ ‖x‖) x₀ := contDiffAt_norm ℝ hx₀
    have hcomp_cd : ContDiffAt ℝ 1 (fun x : H ↦ fHat ‖x‖) x₀ := (hC1.contDiffAt).comp x₀ hnorm_cd
    have hfderiv : fderiv ℝ (fun x : H ↦ fHat ‖x‖) x₀ =
        deriv fHat ‖x₀‖ • fderiv ℝ (fun x : H ↦ ‖x‖) x₀ :=
      (((hC1.differentiable one_ne_zero ‖x₀‖).hasDerivAt).comp_hasFDerivAt x₀
        (hnorm_cd.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hcomp_cd,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hnorm_cd,
      Set.mem_singleton_iff, hfderiv]
    exact ⟨by rintro rfl; exact ⟨fderiv ℝ (fun x : H ↦ ‖x‖) x₀, rfl, rfl⟩,
      by rintro ⟨ζ, hζ, rfl⟩; rw [Set.mem_singleton_iff] at hζ; rw [hζ]⟩

private lemma hasFDerivAt_bregman_self_zero {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {h : H → ℝ} (hh_C1 : ContDiff ℝ 1 h) (y : H) :
    HasFDerivAt (fun xi : H ↦ bregmanDivergence h xi y) (0 : H →L[ℝ] ℝ) y := by
  have hlin : HasFDerivAt (fun xi : H ↦ fderiv ℝ h y (xi - y)) (fderiv ℝ h y) y := by
    rw [show (fun xi : H ↦ fderiv ℝ h y (xi - y)) = fun xi ↦ fderiv ℝ h y xi - fderiv ℝ h y y from
      funext fun xi ↦ (fderiv ℝ h y).map_sub xi y]
    exact (fderiv ℝ h y).hasFDerivAt.sub_const _
  have hd := ((hh_C1.differentiable one_ne_zero y).hasFDerivAt.sub_const (h y)).sub hlin
  rwa [sub_self (fderiv ℝ h y)] at hd

/-! ### Example 1 (`example:surrogates`): Four Block Surrogate Families -/

/-- Example 1(i) (`example:surrogates`): Bregman-regularized proximal block surrogate
`u_i(x_i, z) = ψ(x_i, z_{≠ i}) + κ_i(z) D_{h_i}(x_i, z_i)`. -/
noncomputable def proximalSurrogate {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (ψ : PiLp 2 E → ℝ) (i : Fin m) (κ_i : PiLp 2 E → ℝ) (h_i : E i → ℝ) (xi : E i)
    (z : PiLp 2 E) : ℝ :=
  ψ (blockUpdate z i xi) + κ_i z * bregmanDivergence h_i xi (z.ofLp i)

/-- Definitional unfolding of `proximalSurrogate`. -/
theorem proximalSurrogate_def {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (ψ : PiLp 2 E → ℝ) (i : Fin m) (κ_i : PiLp 2 E → ℝ) (h_i : E i → ℝ) (xi : E i)
    (z : PiLp 2 E) :
    proximalSurrogate ψ i κ_i h_i xi z =
      ψ (blockUpdate z i xi) + κ_i z * bregmanDivergence h_i xi (z.ofLp i) := by
  rw [proximalSurrogate]

/-- Special case of Example 1(i): when `h_i(x_i) = (1 / 2) * ⟪x_i, Q x_i⟫_ℝ` for a self-adjoint
operator `Q`, `proximalSurrogate` specializes to
`ψ(x_i, z_{≠ i}) + (κ_i(z) / 2) * ⟪x_i - z_i, Q (x_i - z_i)⟫_ℝ`. -/
theorem proximalSurrogate_quadratic {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (ψ : PiLp 2 E → ℝ) (i : Fin m) (κ_i : PiLp 2 E → ℝ) {Q : E i →L[ℝ] E i}
    (hQ : IsSelfAdjoint Q) (xi : E i) (z : PiLp 2 E) :
    proximalSurrogate ψ i κ_i (fun w ↦ (1 / 2 : ℝ) * ⟪w, Q w⟫_ℝ) xi z =
      ψ (blockUpdate z i xi) + (κ_i z / 2) * ⟪xi - z.ofLp i, Q (xi - z.ofLp i)⟫_ℝ := by
  rw [proximalSurrogate_def, bregmanDivergence_half_inner_self_clm hQ]; ring

/-- `proximalSurrogate` is a block surrogate function when `ψ` is continuous, `κ_i ≥ 0` is
continuous, and `h_i` is convex and `C^1`. -/
theorem isBlockSurrogate_proximalSurrogate {m : ℕ} {E : Fin m → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {ψ : PiLp 2 E → ℝ} (hψ : Continuous ψ) (i : Fin m)
    {κ_i : PiLp 2 E → ℝ} (hκ_cont : Continuous κ_i) (hκ_nn : ∀ z, 0 ≤ κ_i z)
    {h_i : E i → ℝ} (hh_C1 : ContDiff ℝ 1 h_i) (hh_conv : ConvexOn ℝ univ h_i) :
    IsBlockSurrogate (id : PiLp 2 E → PiLp 2 E) (fun z xi ↦ blockUpdate z i xi)
      ψ (proximalSurrogate ψ i κ_i h_i) where
  continuous := (hψ.comp (continuous_blockUpdate_prod i)).add ((hκ_cont.comp continuous_snd).mul
    (continuous_bregmanDivergence_prod hh_C1 (fun z : PiLp 2 E ↦ z.ofLp i)
      (continuous_piLp_coord i)))
  self_eq z := by simp [proximalSurrogate_def]
  majorizes xi z := by
    rw [proximalSurrogate_def]
    linarith [mul_nonneg (hκ_nn z) ((convexOn_univ_iff_bregmanDivergence_nonneg
      (hh_C1.differentiable one_ne_zero)).mp hh_conv xi (z.ofLp i))]

section ExampleComplete

variable {m : ℕ} {E : Fin m → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- Example 1(ii) (`example:surrogates`): quadratic majorization block surrogate
`u_i(x_i, z) = ψ(z) + ⟪∇_{x_i} ψ(z), x_i - z_i⟫ + (κ_i(z) / 2) * ⟪x_i - z_i, Q_i(z)(x_i - z_i)⟫`. -/
noncomputable def quadraticSurrogate (ψ : PiLp 2 E → ℝ) (i : Fin m) (κ_i : PiLp 2 E → ℝ)
    (Q_i : PiLp 2 E → E i →L[ℝ] E i) (xi : E i) (z : PiLp 2 E) : ℝ :=
  ψ z + ⟪blockGrad ψ i z, xi - z.ofLp i⟫_ℝ +
    (κ_i z / 2) * ⟪xi - z.ofLp i, Q_i z (xi - z.ofLp i)⟫_ℝ

/-- Definitional unfolding of `quadraticSurrogate`. -/
theorem quadraticSurrogate_def (ψ : PiLp 2 E → ℝ) (i : Fin m) (κ_i : PiLp 2 E → ℝ)
    (Q_i : PiLp 2 E → E i →L[ℝ] E i) (xi : E i) (z : PiLp 2 E) :
    quadraticSurrogate ψ i κ_i Q_i xi z =
      ψ z + ⟪blockGrad ψ i z, xi - z.ofLp i⟫_ℝ +
        (κ_i z / 2) * ⟪xi - z.ofLp i, Q_i z (xi - z.ofLp i)⟫_ℝ := by rw [quadraticSurrogate]

/-- Example 1(iii) (`example:surrogates`): Lipschitz gradient block surrogate
`u_i(x_i, z) = ψ(z) + ⟪∇_{x_i} ψ(z), x_i - z_i⟫ + (κ_i(z) * L_i(z) / 2) * ‖x_i - z_i‖ ^ 2`. -/
noncomputable def lipschitzGradSurrogate (ψ : PiLp 2 E → ℝ) (i : Fin m) (κ_i L_i : PiLp 2 E → ℝ)
    (xi : E i) (z : PiLp 2 E) : ℝ :=
  ψ z + ⟪blockGrad ψ i z, xi - z.ofLp i⟫_ℝ + (κ_i z * L_i z / 2) * ‖xi - z.ofLp i‖ ^ 2

/-- Definitional unfolding of `lipschitzGradSurrogate`. -/
theorem lipschitzGradSurrogate_def (ψ : PiLp 2 E → ℝ) (i : Fin m) (κ_i L_i : PiLp 2 E → ℝ)
    (xi : E i) (z : PiLp 2 E) :
    lipschitzGradSurrogate ψ i κ_i L_i xi z =
      ψ z + ⟪blockGrad ψ i z, xi - z.ofLp i⟫_ℝ + (κ_i z * L_i z / 2) * ‖xi - z.ofLp i‖ ^ 2 := by
  rw [lipschitzGradSurrogate]

/-- Reduction of `quadraticSurrogate` with `Q_i(z) = L_i(z) • I` to `lipschitzGradSurrogate`
(`example:surrogates`(ii)). -/
theorem quadraticSurrogate_id (ψ : PiLp 2 E → ℝ) (i : Fin m) (κ_i L_i : PiLp 2 E → ℝ)
    (xi : E i) (z : PiLp 2 E) :
    quadraticSurrogate ψ i κ_i (fun w ↦ L_i w • ContinuousLinearMap.id ℝ (E i)) xi z =
      lipschitzGradSurrogate ψ i κ_i L_i xi z := by
  rw [quadraticSurrogate_def, lipschitzGradSurrogate_def]
  simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
    real_inner_self_eq_norm_sq]; ring

/-- Example 1(iv) (`example:surrogates`): Bregman block surrogate
`u_i(x_i, z) = ψ(z) + ⟪∇_{x_i} ψ(z), x_i - z_i⟫ + κ_i(z) * L_i(z) * D_{h_i}(x_i, z_i)`. -/
noncomputable def bregmanSurrogate (ψ : PiLp 2 E → ℝ) (i : Fin m) (κ_i L_i : PiLp 2 E → ℝ)
    (h_i : E i → ℝ) (xi : E i) (z : PiLp 2 E) : ℝ :=
  ψ z + ⟪blockGrad ψ i z, xi - z.ofLp i⟫_ℝ + κ_i z * L_i z * bregmanDivergence h_i xi (z.ofLp i)

/-- Definitional unfolding of `bregmanSurrogate`. -/
theorem bregmanSurrogate_def (ψ : PiLp 2 E → ℝ) (i : Fin m) (κ_i L_i : PiLp 2 E → ℝ)
    (h_i : E i → ℝ) (xi : E i) (z : PiLp 2 E) :
    bregmanSurrogate ψ i κ_i L_i h_i xi z =
      ψ z + ⟪blockGrad ψ i z, xi - z.ofLp i⟫_ℝ +
        κ_i z * L_i z * bregmanDivergence h_i xi (z.ofLp i) := by rw [bregmanSurrogate]

/-- Reduction of `bregmanSurrogate` with `h_i(x_i) = (1 / 2) * ‖x_i‖ ^ 2` to
`lipschitzGradSurrogate` (`example:surrogates`(iv)). -/
theorem bregmanSurrogate_half_norm_sq (ψ : PiLp 2 E → ℝ) (i : Fin m) (κ_i L_i : PiLp 2 E → ℝ)
    (xi : E i) (z : PiLp 2 E) :
    bregmanSurrogate ψ i κ_i L_i (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) xi z =
      lipschitzGradSurrogate ψ i κ_i L_i xi z := by
  rw [bregmanSurrogate_def, lipschitzGradSurrogate_def, bregmanDivergence_half_norm_sq]; ring

/-- `bregmanSurrogate` is a block surrogate function when `ψ` is `C^1`, `κ_i ≥ 1` and `L_i ≥ 0`
are continuous, `h_i` is convex and `C^1`, and `x_i ↦ ψ(blockUpdate z i x_i)` is `L_i(z)`-relatively
smooth with respect to `h_i`. -/
theorem isBlockSurrogate_bregmanSurrogate {ψ : PiLp 2 E → ℝ} (hψ : ContDiff ℝ 1 ψ) (i : Fin m)
    {κ_i L_i : PiLp 2 E → ℝ} (hκ_cont : Continuous κ_i) (hκ_ge : ∀ z, 1 ≤ κ_i z)
    (hL_cont : Continuous L_i) (hL_nn : ∀ z, 0 ≤ L_i z)
    {h_i : E i → ℝ} (hh_C1 : ContDiff ℝ 1 h_i) (hh_conv : ConvexOn ℝ univ h_i)
    (hrel : ∀ z : PiLp 2 E,
      Optimization.IsRelativelySmoothOn univ (L_i z) h_i (fun xi ↦ ψ (blockUpdate z i xi))) :
    IsBlockSurrogate (id : PiLp 2 E → PiLp 2 E) (fun z xi ↦ blockUpdate z i xi)
      ψ (bregmanSurrogate ψ i κ_i L_i h_i) where
  continuous := (continuous_blockAffine hψ i).add
    (((hκ_cont.comp continuous_snd).mul (hL_cont.comp continuous_snd)).mul
      (continuous_bregmanDivergence_prod hh_C1 (fun z : PiLp 2 E ↦ z.ofLp i)
        (continuous_piLp_coord i)))
  self_eq z := by simp [bregmanSurrogate_def]
  majorizes xi z := by
    rw [bregmanSurrogate_def]
    have hsm := hrel z xi (mem_univ xi) (z.ofLp i) (mem_univ _)
    simp only [blockUpdate_self] at hsm; rw [← inner_blockGrad_eq_fderiv ψ i z] at hsm
    have hprod_nn := mul_nonneg (hL_nn z) ((convexOn_univ_iff_bregmanDivergence_nonneg
      (hh_C1.differentiable one_ne_zero)).mp hh_conv xi (z.ofLp i))
    nlinarith [hκ_ge z]

/-- `lipschitzGradSurrogate` is a block surrogate function when `ψ` is `C^1`, `κ_i ≥ 1` and
`L_i ≥ 0` are continuous, and `x_i ↦ ∇_{x_i} ψ(blockUpdate z i x_i)` is `L_i(z)`-Lipschitz. -/
theorem isBlockSurrogate_lipschitzGradSurrogate {ψ : PiLp 2 E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (i : Fin m) {κ_i L_i : PiLp 2 E → ℝ} (hκ_cont : Continuous κ_i) (hκ_ge : ∀ z, 1 ≤ κ_i z)
    (hL_cont : Continuous L_i) (hL_nn : ∀ z, 0 ≤ L_i z)
    (hlip : ∀ z : PiLp 2 E, ∀ u v : E i,
      ‖gradient (fun w ↦ ψ (blockUpdate z i w)) u -
        gradient (fun w ↦ ψ (blockUpdate z i w)) v‖ ≤ L_i z * ‖u - v‖) :
    IsBlockSurrogate (id : PiLp 2 E → PiLp 2 E) (fun z xi ↦ blockUpdate z i xi)
      ψ (lipschitzGradSurrogate ψ i κ_i L_i) where
  continuous := (continuous_blockAffine hψ i).add
    ((((hκ_cont.comp continuous_snd).mul (hL_cont.comp continuous_snd)).div_const 2).mul
      ((continuous_fst.sub ((continuous_piLp_coord i).comp continuous_snd)).norm.pow 2))
  self_eq z := by simp [lipschitzGradSurrogate_def]
  majorizes xi z := by
    rw [lipschitzGradSurrogate_def]
    have hdesc := lipschitzGrad_majorizes (fun w ↦
      (hψ.differentiable one_ne_zero _).comp w (hasFDerivAt_blockUpdate z i w).differentiableAt)
      (hL_nn z) (hlip z) xi (z.ofLp i)
    simp only [Function.comp_def] at hdesc
    rw [blockUpdate_self, ← inner_blockGrad_eq_fderiv ψ i z] at hdesc
    have hsq_nn : 0 ≤ L_i z * ‖xi - z.ofLp i‖ ^ 2 := mul_nonneg (hL_nn z) (sq_nonneg _)
    nlinarith [hκ_ge z]

/-- `quadraticSurrogate` is a block surrogate function when `ψ` is `C^2`, `κ_i ≥ 1` and `Q_i` are
continuous, each `Q_i(z)` is self-adjoint and positive semidefinite, and `0 ≼ Q_i(z) - ∇²_{x_i} ψ`.
-/
theorem isBlockSurrogate_quadraticSurrogate {ψ : PiLp 2 E → ℝ} (hψ : ContDiff ℝ 2 ψ) (i : Fin m)
    {κ_i : PiLp 2 E → ℝ} (hκ_cont : Continuous κ_i) (hκ_ge : ∀ z, 1 ≤ κ_i z)
    {Q_i : PiLp 2 E → E i →L[ℝ] E i} (hQ_cont : Continuous Q_i)
    (hQ_sa : ∀ z : PiLp 2 E, IsSelfAdjoint (Q_i z))
    (hQ_psd : ∀ (z : PiLp 2 E) (v : E i), 0 ≤ ⟪v, Q_i z v⟫_ℝ)
    (hhess : ∀ (z : PiLp 2 E) (w v : E i),
      fderiv ℝ (fderiv ℝ (fun u ↦ ψ (blockUpdate z i u))) w v v ≤ ⟪v, Q_i z v⟫_ℝ) :
    IsBlockSurrogate (id : PiLp 2 E → PiLp 2 E) (fun z xi ↦ blockUpdate z i xi)
      ψ (quadraticSurrogate ψ i κ_i Q_i) where
  continuous := by
    have hdiff : Continuous (fun p : E i × PiLp 2 E ↦ p.1 - p.2.ofLp i) :=
      continuous_fst.sub ((continuous_piLp_coord i).comp continuous_snd)
    have hQv : Continuous (fun p : E i × PiLp 2 E ↦ Q_i p.2 (p.1 - p.2.ofLp i)) :=
      isBoundedBilinearMap_apply.continuous.comp ((hQ_cont.comp continuous_snd).prodMk hdiff)
    exact (continuous_blockAffine (hψ.of_le one_le_two) i).add
      (((hκ_cont.comp continuous_snd).div_const 2).mul (continuous_inner.comp (hdiff.prodMk hQv)))
  self_eq z := by simp [quadraticSurrogate_def]
  majorizes xi z := by
    rw [quadraticSurrogate_def]
    have hmaj := quadratic_majorizes_of_hess_le (hψ.comp (contDiff_blockUpdate z i 2))
      (hQ_sa z) (hhess z) xi (z.ofLp i)
    simp only [Function.comp_def] at hmaj
    rw [blockUpdate_self, ← inner_blockGrad_eq_fderiv ψ i z] at hmaj
    have hnn := hQ_psd z (xi - z.ofLp i); nlinarith [hκ_ge z]

end ExampleComplete

/-! ### Remark 1 (`remark1`): Surrogates for `φ_β` and Conditions 1–3 -/

private lemma isDivergenceKernel_of_ge_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    {D : H → H → ℝ} {c : ℝ} (hc : 0 < c) (hlb : ∀ u v : H, c * ‖u - v‖ ^ 2 ≤ D u v) :
    IsDivergenceKernel D where
  nonneg u v := (mul_nonneg hc.le (sq_nonneg _)).trans (hlb u v)
  tendsto_zero u v hlim := by
    have hsq : Tendsto (fun k ↦ ‖u k - v k‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (g := fun k ↦ c⁻¹ * D (u k) (v k)) (fun _ ↦ sq_nonneg _)
        (fun k ↦ (le_inv_mul_iff₀ hc).mpr (hlb (u k) (v k)))
        (by simpa using hlim.const_mul c⁻¹)
    simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr fun k ↦
      Real.sqrt_sq (norm_nonneg _)

/-- The Bregman divergence of a differentiable `μ`-strongly convex potential (`0 < μ`) satisfies
`IsDivergenceKernel` (`condition-Di`). -/
theorem isDivergenceKernel_bregmanDivergence {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {h : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (hsc : StrongConvexOn univ μ h) (hdiff : Differentiable ℝ h) :
    IsDivergenceKernel (bregmanDivergence h) :=
  isDivergenceKernel_of_ge_mul_norm_sq (half_pos hμ) fun u v ↦
    Optimization.bregmanDivergence_ge_half_mul_norm_sq hsc (mem_univ u) (mem_univ v) (hdiff v)

/-- The squared-norm kernel `D_i(u, v) = (1 / 2) * ‖u - v‖ ^ 2` satisfies `IsDivergenceKernel`
(`condition-Di`). -/
theorem isDivergenceKernel_half_norm_sq {H : Type*} [NormedAddCommGroup H] :
    IsDivergenceKernel (fun u v : H ↦ (1 / 2 : ℝ) * ‖u - v‖ ^ 2) :=
  isDivergenceKernel_of_ge_mul_norm_sq (by norm_num) fun _ _ ↦ le_rfl

section LagBasic

variable {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Proximal block surrogate for the smooth augmented Lagrangian `φ_β(x, y, ω)`. -/
noncomputable def lagProximalSurrogate (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (κ_i : PiLp 2 E × Y × W → ℝ) (h_i : E i → ℝ) (xi : E i) (z : PiLp 2 E × Y × W) : ℝ :=
  proximalSurrogate (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i (fun _ ↦ κ_i z) h_i xi z.1

/-- Definitional unfolding of `lagProximalSurrogate`. -/
theorem lagProximalSurrogate_def (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (κ_i : PiLp 2 E × Y × W → ℝ) (h_i : E i → ℝ) (xi : E i) (z : PiLp 2 E × Y × W) :
    lagProximalSurrogate P β i κ_i h_i xi z =
      P.smoothLag β (blockUpdate z.1 i xi) z.2.1 z.2.2 +
        κ_i z * bregmanDivergence h_i xi (z.1.ofLp i) := by
  rw [lagProximalSurrogate, proximalSurrogate]

private noncomputable def smoothLagFDerivX (P : Problem m E Y W) (β : ℝ)
    (x : PiLp 2 E) (y : Y) (ω : W) : PiLp 2 E →L[ℝ] ℝ :=
  fderiv ℝ P.f x + (innerSL ℝ ω).comp (fderiv ℝ P.φ x) +
    β • ((innerSL ℝ (P.φ x + P.B y)).comp (fderiv ℝ P.φ x))

private lemma hasFDerivAt_smoothLag_x {P : Problem m E Y W}
    (hf : ContDiff ℝ 1 P.f) (hφ : ContDiff ℝ 1 P.φ) (β : ℝ) (x : PiLp 2 E) (y : Y) (ω : W) :
    HasFDerivAt (fun x' : PiLp 2 E ↦ P.smoothLag β x' y ω) (smoothLagFDerivX P β x y ω) x := by
  have hres := (hφ.differentiable one_ne_zero x).hasFDerivAt.add_const (P.B y)
  have h3 : HasFDerivAt (fun x' : PiLp 2 E ↦ (β / 2) * ‖P.φ x' + P.B y‖ ^ 2)
      (β • ((innerSL ℝ (P.φ x + P.B y)).comp (fderiv ℝ P.φ x))) x := by
    convert ((hasFDerivAt_half_norm_sq (P.φ x + P.B y)).comp x hres).const_mul β using 1
    ext x'; simp only [Function.comp_apply]; ring
  exact (((hf.differentiable one_ne_zero x).hasFDerivAt.add_const (P.h y)).add
    ((innerSL ℝ ω).hasFDerivAt.comp x hres)).add h3 |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' ↦ by simp [Problem.smoothLag_def, Pi.add_apply])

private lemma contDiff_smoothLag_x (P : Problem m E Y W) {n : WithTop ℕ∞}
    (hf : ContDiff ℝ n P.f) (hφ : ContDiff ℝ n P.φ) (β : ℝ) (y : Y) (ω : W) :
    ContDiff ℝ n (fun x' : PiLp 2 E ↦ P.smoothLag β x' y ω) := by
  have hres : ContDiff ℝ n (fun x' : PiLp 2 E ↦ P.φ x' + P.B y) := hφ.add contDiff_const
  have hquad : ContDiff ℝ n (fun x' : PiLp 2 E ↦ (β / 2) * ‖P.φ x' + P.B y‖ ^ 2) := by
    convert (contDiff_const (c := β / 2)).mul (ContDiff.inner ℝ hres hres) using 1; ext x'; simp
  simp only [Problem.smoothLag_def]
  exact ((hf.add contDiff_const).add (ContDiff.inner ℝ contDiff_const hres)).add hquad

private lemma continuous_smoothLag_of_cont (P : Problem m E Y W)
    (hf : Continuous P.f) (hh : Continuous P.h) (hφ : Continuous P.φ) (β : ℝ) :
    Continuous (fun z : PiLp 2 E × Y × W ↦ P.smoothLag β z.1 z.2.1 z.2.2) :=
  have hres : Continuous (fun z : PiLp 2 E × Y × W ↦ P.φ z.1 + P.B z.2.1) :=
    (hφ.comp continuous_fst).add (P.B.continuous.comp (continuous_fst.comp continuous_snd))
  (((hf.comp continuous_fst).add (hh.comp (continuous_fst.comp continuous_snd))).add
    (continuous_inner.comp ((continuous_snd.comp continuous_snd).prodMk hres))).add
    (continuous_const.mul (hres.norm.pow 2))

/-- Remark 1 (`remark1`): `lagProximalSurrogate` is a block surrogate of `φ_β`. -/
theorem isBlockSurrogate_lagProximalSurrogate (P : Problem m E Y W)
    (hf : Continuous P.f) (hh : Continuous P.h) (hφ : Continuous P.φ) (β : ℝ) (i : Fin m)
    {κ_i : PiLp 2 E × Y × W → ℝ} (hκ_cont : Continuous κ_i) (hκ_nn : ∀ z, 0 ≤ κ_i z)
    {h_i : E i → ℝ} (hh_C1 : ContDiff ℝ 1 h_i) (hh_conv : ConvexOn ℝ univ h_i) :
    IsBlockSurrogate (fun p : PiLp 2 E × Y × W ↦ p.1)
      (fun p xi' ↦ (blockUpdate p.1 i xi', p.2.1, p.2.2))
      (fun p ↦ P.smoothLag β p.1 p.2.1 p.2.2) (lagProximalSurrogate P β i κ_i h_i) where
  continuous :=
    ((continuous_smoothLag_of_cont P hf hh hφ β).comp
      (((continuous_blockUpdate_prod i).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))).add
      ((hκ_cont.comp continuous_snd).mul
        (continuous_bregmanDivergence_prod hh_C1 (fun z : PiLp 2 E × Y × W ↦ z.1.ofLp i)
          ((continuous_piLp_coord i).comp continuous_fst)))
  self_eq z := by simp [lagProximalSurrogate_def]
  majorizes xi z := by
    rw [lagProximalSurrogate_def]
    linarith [mul_nonneg (hκ_nn z) ((convexOn_univ_iff_bregmanDivergence_nonneg
      (hh_C1.differentiable one_ne_zero)).mp hh_conv xi (z.1.ofLp i))]

/-- Remark 1 (`remark1`): `lagProximalSurrogate` satisfies Condition 2 (`condition-C1`) with
`η_i(z, β) = κ_i(z)` and `D_i = bregmanDivergence h_i`. -/
theorem conditionC1_lagProximalSurrogate (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (κ_i : PiLp 2 E × Y × W → ℝ) {h_i : E i → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hsc : StrongConvexOn univ μ h_i) (hdiff : Differentiable ℝ h_i) :
    ConditionC1 P β i (lagProximalSurrogate P β i κ_i h_i)
      (fun z _ ↦ κ_i z) (bregmanDivergence h_i) where
  kernel_ok := isDivergenceKernel_bregmanDivergence hμ hsc hdiff
  error_ge xi z := by simp only [blockApproxError_def, lagProximalSurrogate_def]; linarith

/-- Epigraph convexity of `P.g i` from real-valued convexity on `Set.univ`. -/
theorem convex_epigraph_of_convexOn_toReal (P : Problem m E Y W) (i : Fin m)
    (hg_bot : ∀ xi : E i, P.g i xi ≠ ⊥) (hg_top : ∀ xi : E i, P.g i xi ≠ ⊤)
    (hg_conv : ConvexOn ℝ univ (fun xi : E i ↦ (P.g i xi).toReal)) :
    Convex ℝ {p : E i × ℝ | P.g i p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp₁ hp₂ ⊢
  rw [← EReal.coe_toReal (hg_top p₁.1) (hg_bot p₁.1), EReal.coe_le_coe_iff] at hp₁
  rw [← EReal.coe_toReal (hg_top p₂.1) (hg_bot p₂.1), EReal.coe_le_coe_iff] at hp₂
  rw [← EReal.coe_toReal (hg_top _) (hg_bot _), EReal.coe_le_coe_iff]
  have h1 := hg_conv.2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at h1; nlinarith

end LagBasic

section LagComplete

variable {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Quadratic block surrogate for the smooth augmented Lagrangian `φ_β(x, y, ω)`. -/
noncomputable def lagQuadraticSurrogate (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (κ_i : PiLp 2 E × Y × W → ℝ) (Q_i : PiLp 2 E × Y × W → E i →L[ℝ] E i)
    (xi : E i) (z : PiLp 2 E × Y × W) : ℝ :=
  quadraticSurrogate (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i (fun _ ↦ κ_i z) (fun _ ↦ Q_i z)
    xi z.1

/-- Definitional unfolding of `lagQuadraticSurrogate`. -/
theorem lagQuadraticSurrogate_def (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (κ_i : PiLp 2 E × Y × W → ℝ) (Q_i : PiLp 2 E × Y × W → E i →L[ℝ] E i)
    (xi : E i) (z : PiLp 2 E × Y × W) :
    lagQuadraticSurrogate P β i κ_i Q_i xi z =
      P.smoothLag β z.1 z.2.1 z.2.2 +
        ⟪blockGrad (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1, xi - z.1.ofLp i⟫_ℝ +
        (κ_i z / 2) * ⟪xi - z.1.ofLp i, Q_i z (xi - z.1.ofLp i)⟫_ℝ := by
  rw [lagQuadraticSurrogate, quadraticSurrogate]

/-- Lipschitz gradient block surrogate for the smooth augmented Lagrangian `φ_β(x, y, ω)`. -/
noncomputable def lagLipschitzGradSurrogate (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (κ_i L_i : PiLp 2 E × Y × W → ℝ) (xi : E i) (z : PiLp 2 E × Y × W) : ℝ :=
  lipschitzGradSurrogate (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i
    (fun _ ↦ κ_i z) (fun _ ↦ L_i z) xi z.1

/-- Definitional unfolding of `lagLipschitzGradSurrogate`. -/
theorem lagLipschitzGradSurrogate_def (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (κ_i L_i : PiLp 2 E × Y × W → ℝ) (xi : E i) (z : PiLp 2 E × Y × W) :
    lagLipschitzGradSurrogate P β i κ_i L_i xi z =
      P.smoothLag β z.1 z.2.1 z.2.2 +
        ⟪blockGrad (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1, xi - z.1.ofLp i⟫_ℝ +
        (κ_i z * L_i z / 2) * ‖xi - z.1.ofLp i‖ ^ 2 := by
  rw [lagLipschitzGradSurrogate, lipschitzGradSurrogate]

/-- Bregman block surrogate for the smooth augmented Lagrangian `φ_β(x, y, ω)`. -/
noncomputable def lagBregmanSurrogate (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (κ_i L_i : PiLp 2 E × Y × W → ℝ) (h_i : E i → ℝ) (xi : E i) (z : PiLp 2 E × Y × W) : ℝ :=
  bregmanSurrogate (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i
    (fun _ ↦ κ_i z) (fun _ ↦ L_i z) h_i xi z.1

/-- Definitional unfolding of `lagBregmanSurrogate`. -/
theorem lagBregmanSurrogate_def (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (κ_i L_i : PiLp 2 E × Y × W → ℝ) (h_i : E i → ℝ) (xi : E i) (z : PiLp 2 E × Y × W) :
    lagBregmanSurrogate P β i κ_i L_i h_i xi z =
      P.smoothLag β z.1 z.2.1 z.2.2 +
        ⟪blockGrad (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1, xi - z.1.ofLp i⟫_ℝ +
        κ_i z * L_i z * bregmanDivergence h_i xi (z.1.ofLp i) := by
  rw [lagBregmanSurrogate, bregmanSurrogate]

private lemma continuous_blockGrad_smoothLag (P : Problem m E Y W)
    (hf : ContDiff ℝ 1 P.f) (hφ : ContDiff ℝ 1 P.φ) (β : ℝ) (i : Fin m) :
    Continuous (fun z : PiLp 2 E × Y × W ↦
      blockGrad (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1) := by
  have heq : (fun z : PiLp 2 E × Y × W ↦
      blockGrad (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1) =
      fun z ↦ (InnerProductSpace.toDual ℝ (E i)).symm
        ((smoothLagFDerivX P β z.1 z.2.1 z.2.2).comp (blockInj i)) := by
    ext z
    have hcomp : HasFDerivAt (fun w : E i ↦ P.smoothLag β (blockUpdate z.1 i w) z.2.1 z.2.2)
        ((smoothLagFDerivX P β z.1 z.2.1 z.2.2).comp (blockInj i)) (z.1.ofLp i) := by
      have h1 :=
        (hasFDerivAt_smoothLag_x hf hφ β (blockUpdate z.1 i (z.1.ofLp i)) z.2.1 z.2.2).comp
          (z.1.ofLp i) (hasFDerivAt_blockUpdate z.1 i (z.1.ofLp i))
      rwa [blockUpdate_self] at h1
    rw [blockGrad_def, gradient, hcomp.fderiv]
  rw [heq]
  have hres : Continuous (fun z : PiLp 2 E × Y × W ↦ P.φ z.1 + P.B z.2.1) :=
    (hφ.continuous.comp continuous_fst).add
      (P.B.continuous.comp (continuous_fst.comp continuous_snd))
  have hc1 : Continuous (fun z : PiLp 2 E × Y × W ↦ (innerSL ℝ z.2.2).comp (fderiv ℝ P.φ z.1)) :=
    isBoundedBilinearMap_comp.continuous.comp
      (((innerSL ℝ).continuous.comp (continuous_snd.comp continuous_snd)).prodMk
        ((hφ.continuous_fderiv one_ne_zero).comp continuous_fst))
  have hc2 : Continuous (fun z : PiLp 2 E × Y × W ↦
      (innerSL ℝ (P.φ z.1 + P.B z.2.1)).comp (fderiv ℝ P.φ z.1)) :=
    isBoundedBilinearMap_comp.continuous.comp
      (((innerSL ℝ).continuous.comp hres).prodMk
        ((hφ.continuous_fderiv one_ne_zero).comp continuous_fst))
  exact (InnerProductSpace.toDual ℝ (E i)).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ (E i) (PiLp 2 E) ℝ).flip (blockInj i)).continuous.comp
      ((((hf.continuous_fderiv one_ne_zero).comp continuous_fst).add hc1).add
        ((continuous_const (y := β)).smul hc2)))

private lemma continuous_blockAffine_lag (P : Problem m E Y W)
    (hf : ContDiff ℝ 1 P.f) (hh : Continuous P.h) (hφ : ContDiff ℝ 1 P.φ) (β : ℝ) (i : Fin m) :
    Continuous (fun p : E i × PiLp 2 E × Y × W ↦
      P.smoothLag β p.2.1 p.2.2.1 p.2.2.2 +
        ⟪blockGrad (fun x' ↦ P.smoothLag β x' p.2.2.1 p.2.2.2) i p.2.1,
          p.1 - p.2.1.ofLp i⟫_ℝ) :=
  ((continuous_smoothLag_of_cont P hf.continuous hh hφ.continuous β).comp continuous_snd).add
    (continuous_inner.comp (((continuous_blockGrad_smoothLag P hf hφ β i).comp
      continuous_snd).prodMk
      (continuous_fst.sub ((continuous_piLp_coord i).comp (continuous_fst.comp continuous_snd)))))

/-- Remark 1 (`remark1`): `lagBregmanSurrogate` is a block surrogate of `φ_β`. -/
theorem isBlockSurrogate_lagBregmanSurrogate (P : Problem m E Y W)
    (hf : ContDiff ℝ 1 P.f) (hh : Continuous P.h) (hφ : ContDiff ℝ 1 P.φ) (β : ℝ) (i : Fin m)
    {κ_i L_i : PiLp 2 E × Y × W → ℝ} (hκ_cont : Continuous κ_i) (hκ_ge : ∀ z, 1 ≤ κ_i z)
    (hL_cont : Continuous L_i) (hL_nn : ∀ z, 0 ≤ L_i z)
    {h_i : E i → ℝ} (hh_C1 : ContDiff ℝ 1 h_i) (hh_conv : ConvexOn ℝ univ h_i)
    (hrel : ∀ z : PiLp 2 E × Y × W,
      Optimization.IsRelativelySmoothOn univ (L_i z) h_i
        (fun xi ↦ P.smoothLag β (blockUpdate z.1 i xi) z.2.1 z.2.2)) :
    IsBlockSurrogate (fun p : PiLp 2 E × Y × W ↦ p.1)
      (fun p xi' ↦ (blockUpdate p.1 i xi', p.2.1, p.2.2))
      (fun p ↦ P.smoothLag β p.1 p.2.1 p.2.2) (lagBregmanSurrogate P β i κ_i L_i h_i) where
  continuous := (continuous_blockAffine_lag P hf hh hφ β i).add
    (((hκ_cont.comp continuous_snd).mul (hL_cont.comp continuous_snd)).mul
      (continuous_bregmanDivergence_prod hh_C1 (fun z : PiLp 2 E × Y × W ↦ z.1.ofLp i)
        ((continuous_piLp_coord i).comp continuous_fst)))
  self_eq z := by simp [lagBregmanSurrogate_def]
  majorizes xi z := by
    rw [lagBregmanSurrogate_def]
    have hsm := hrel z xi (mem_univ xi) (z.1.ofLp i) (mem_univ _)
    simp only [blockUpdate_self] at hsm
    rw [← inner_blockGrad_eq_fderiv (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1] at hsm
    have hprod_nn := mul_nonneg (hL_nn z) ((convexOn_univ_iff_bregmanDivergence_nonneg
      (hh_C1.differentiable one_ne_zero)).mp hh_conv xi (z.1.ofLp i))
    nlinarith [hκ_ge z]

/-- Remark 1 (`remark1`): `lagLipschitzGradSurrogate` is a block surrogate of `φ_β`. -/
theorem isBlockSurrogate_lagLipschitzGradSurrogate (P : Problem m E Y W)
    (hf : ContDiff ℝ 1 P.f) (hh : Continuous P.h) (hφ : ContDiff ℝ 1 P.φ) (β : ℝ) (i : Fin m)
    {κ_i L_i : PiLp 2 E × Y × W → ℝ} (hκ_cont : Continuous κ_i) (hκ_ge : ∀ z, 1 ≤ κ_i z)
    (hL_cont : Continuous L_i) (hL_nn : ∀ z, 0 ≤ L_i z)
    (hlip : ∀ (z : PiLp 2 E × Y × W) (u v : E i),
      ‖gradient (fun w ↦ P.smoothLag β (blockUpdate z.1 i w) z.2.1 z.2.2) u -
        gradient (fun w ↦ P.smoothLag β (blockUpdate z.1 i w) z.2.1 z.2.2) v‖ ≤
          L_i z * ‖u - v‖) :
    IsBlockSurrogate (fun p : PiLp 2 E × Y × W ↦ p.1)
      (fun p xi' ↦ (blockUpdate p.1 i xi', p.2.1, p.2.2))
      (fun p ↦ P.smoothLag β p.1 p.2.1 p.2.2) (lagLipschitzGradSurrogate P β i κ_i L_i) where
  continuous := (continuous_blockAffine_lag P hf hh hφ β i).add
    ((((hκ_cont.comp continuous_snd).mul (hL_cont.comp continuous_snd)).div_const 2).mul
      ((continuous_fst.sub ((continuous_piLp_coord i).comp
        (continuous_fst.comp continuous_snd))).norm.pow 2))
  self_eq z := by simp [lagLipschitzGradSurrogate_def]
  majorizes xi z := by
    rw [lagLipschitzGradSurrogate_def]
    have hg_C1 := (contDiff_smoothLag_x P hf hφ β z.2.1 z.2.2).comp (contDiff_blockUpdate z.1 i 1)
    have hdesc := lipschitzGrad_majorizes (fun w ↦ hg_C1.differentiable one_ne_zero w)
      (hL_nn z) (hlip z) xi (z.1.ofLp i)
    simp only [Function.comp_def] at hdesc
    rw [blockUpdate_self,
      ← inner_blockGrad_eq_fderiv (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1] at hdesc
    have hsq_nn : 0 ≤ L_i z * ‖xi - z.1.ofLp i‖ ^ 2 := mul_nonneg (hL_nn z) (sq_nonneg _)
    nlinarith [hκ_ge z]

/-- Remark 1 (`remark1`): `lagQuadraticSurrogate` is a block surrogate of `φ_β`. -/
theorem isBlockSurrogate_lagQuadraticSurrogate (P : Problem m E Y W)
    (hf : ContDiff ℝ 2 P.f) (hh : Continuous P.h) (hφ : ContDiff ℝ 2 P.φ) (β : ℝ) (i : Fin m)
    {κ_i : PiLp 2 E × Y × W → ℝ} (hκ_cont : Continuous κ_i) (hκ_ge : ∀ z, 1 ≤ κ_i z)
    {Q_i : PiLp 2 E × Y × W → E i →L[ℝ] E i} (hQ_cont : Continuous Q_i)
    (hQ_sa : ∀ z : PiLp 2 E × Y × W, IsSelfAdjoint (Q_i z))
    (hQ_psd : ∀ (z : PiLp 2 E × Y × W) (v : E i), 0 ≤ ⟪v, Q_i z v⟫_ℝ)
    (hhess : ∀ (z : PiLp 2 E × Y × W) (w v : E i),
      fderiv ℝ (fderiv ℝ (fun u ↦ P.smoothLag β (blockUpdate z.1 i u) z.2.1 z.2.2)) w v v ≤
        ⟪v, Q_i z v⟫_ℝ) :
    IsBlockSurrogate (fun p : PiLp 2 E × Y × W ↦ p.1)
      (fun p xi' ↦ (blockUpdate p.1 i xi', p.2.1, p.2.2))
      (fun p ↦ P.smoothLag β p.1 p.2.1 p.2.2) (lagQuadraticSurrogate P β i κ_i Q_i) where
  continuous :=
    have hdiff : Continuous (fun p : E i × PiLp 2 E × Y × W ↦ p.1 - p.2.1.ofLp i) :=
      continuous_fst.sub ((continuous_piLp_coord i).comp (continuous_fst.comp continuous_snd))
    (continuous_blockAffine_lag P (hf.of_le one_le_two) hh (hφ.of_le one_le_two) β i).add
      (((hκ_cont.comp continuous_snd).div_const 2).mul (continuous_inner.comp (hdiff.prodMk
        (isBoundedBilinearMap_apply.continuous.comp ((hQ_cont.comp continuous_snd).prodMk hdiff)))))
  self_eq z := by simp [lagQuadraticSurrogate_def]
  majorizes xi z := by
    rw [lagQuadraticSurrogate_def]
    have hg_C2 := (contDiff_smoothLag_x P hf hφ β z.2.1 z.2.2).comp (contDiff_blockUpdate z.1 i 2)
    have hmaj := quadratic_majorizes_of_hess_le hg_C2 (hQ_sa z) (hhess z) xi (z.1.ofLp i)
    simp only [Function.comp_def] at hmaj
    rw [blockUpdate_self,
      ← inner_blockGrad_eq_fderiv (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1] at hmaj
    have hnn := hQ_psd z (xi - z.1.ofLp i); nlinarith [hκ_ge z]

private lemma contDiff_mul_inner_sub_self {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (c : ℝ) (Q : H →L[ℝ] H) (y : H) :
    ContDiff ℝ 1 (fun xi : H ↦ c * ⟪xi - y, Q (xi - y)⟫_ℝ) := by
  convert (contDiff_const (c := 2 * c)).mul ((contDiff_half_inner_self_clm Q 1).comp
    ((contDiff_id (𝕜 := ℝ)).sub (contDiff_const (c := y)))) using 1
  ext xi; simp only [Function.comp_apply, id_eq]; ring

private lemma contDiff_lagAffineSlice (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (z : PiLp 2 E × Y × W) :
    ContDiff ℝ 1 (fun xi : E i ↦ P.smoothLag β z.1 z.2.1 z.2.2 +
      ⟪blockGrad (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1, xi - z.1.ofLp i⟫_ℝ) :=
  contDiff_const.add
    (((innerSL ℝ (blockGrad (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1)).contDiff
      (𝕜 := ℝ) (n := 1)).comp ((contDiff_id (𝕜 := ℝ)).sub contDiff_const))

private noncomputable def conditionC3_of_hasFDerivAt {P : Problem m E Y W}
    (hf : ContDiff ℝ 1 P.f) (hφ : ContDiff ℝ 1 P.φ) (β : ℝ) (i : Fin m)
    (u_i : E i → PiLp 2 E × Y × W → ℝ)
    (hu_self : ∀ z : PiLp 2 E × Y × W, u_i (z.1.ofLp i) z = P.smoothLag β z.1 z.2.1 z.2.2)
    (hu_C1 : ∀ z : PiLp 2 E × Y × W, ContDiff ℝ 1 (fun xi : E i ↦ u_i xi z))
    (hu_fd : ∀ z : PiLp 2 E × Y × W, HasFDerivAt (fun xi : E i ↦ u_i xi z)
      (fderiv ℝ (fun xi : E i ↦ P.smoothLag β (blockUpdate z.1 i xi) z.2.1 z.2.2) (z.1.ofLp i))
      (z.1.ofLp i)) : ConditionC3 P β i u_i where
  barE := blockApproxError (fun p xi' ↦ (blockUpdate p.1 i xi', p.2.1, p.2.2))
    (fun p ↦ P.smoothLag β p.1 p.2.1 p.2.2) u_i
  error_le _ _ := le_rfl
  barE_self z := by simp [blockApproxError_def, hu_self z]
  barE_contDiff z := ((hu_C1 z).sub
    ((contDiff_smoothLag_x P hf hφ β z.2.1 z.2.2).comp (contDiff_blockUpdate z.1 i 1))).contDiffAt
  barE_grad_self z := by
    simp only [gradient, blockApproxError_def]
    have hsub := (hu_fd z).sub (((contDiff_smoothLag_x P hf hφ β z.2.1 z.2.2).comp
      (contDiff_blockUpdate z.1 i 1)).differentiable one_ne_zero (z.1.ofLp i)).hasFDerivAt
    simp only [Function.comp_def] at hsub
    rw [show (fun xi : E i ↦ u_i xi z - P.smoothLag β (blockUpdate z.1 i xi) z.2.1 z.2.2) =
      (fun xi ↦ u_i xi z) - (fun xi ↦ P.smoothLag β (blockUpdate z.1 i xi) z.2.1 z.2.2) from rfl,
      hsub.fderiv, sub_self, map_zero]

private noncomputable def conditionC3_lagAffinePlusQuad {P : Problem m E Y W}
    (hf : ContDiff ℝ 1 P.f) (hφ : ContDiff ℝ 1 P.φ) (β : ℝ) (i : Fin m)
    (u_i : E i → PiLp 2 E × Y × W → ℝ) (q : PiLp 2 E × Y × W → E i → ℝ)
    (hu_eq : ∀ z xi, u_i xi z = P.smoothLag β z.1 z.2.1 z.2.2 +
      ⟪blockGrad (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1, xi - z.1.ofLp i⟫_ℝ + q z xi)
    (hq_C1 : ∀ z, ContDiff ℝ 1 (q z))
    (hq_zero : ∀ z, q z (z.1.ofLp i) = 0)
    (hq_fd : ∀ z, HasFDerivAt (q z) (0 : E i →L[ℝ] ℝ) (z.1.ofLp i)) :
    ConditionC3 P β i u_i :=
  conditionC3_of_hasFDerivAt hf hφ β i u_i (fun z ↦ by simp [hu_eq, hq_zero z])
    (fun z ↦ by
      rw [show (fun xi : E i ↦ u_i xi z) = fun xi ↦ (P.smoothLag β z.1 z.2.1 z.2.2 +
        ⟪blockGrad (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1, xi - z.1.ofLp i⟫_ℝ) +
        q z xi from funext fun xi ↦ hu_eq z xi]
      exact (contDiff_lagAffineSlice P β i z).add (hq_C1 z))
    (fun z ↦ by
      have hall := ((hasFDerivAt_blockGrad_inner_sub (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2)
        i z.1).const_add (P.smoothLag β z.1 z.2.1 z.2.2)).add (hq_fd z)
      rw [add_zero] at hall; exact hall.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun xi ↦ by simp [hu_eq, Pi.add_apply]))

/-- Remark 1 (`remark1`): `lagProximalSurrogate` satisfies Condition 1 (`condition-C3`) with
`barE = blockApproxError ...`. -/
noncomputable def conditionC3_lagProximalSurrogate (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (κ_i : PiLp 2 E × Y × W → ℝ) {h_i : E i → ℝ} (hh_C1 : ContDiff ℝ 1 h_i) :
    ConditionC3 P β i (lagProximalSurrogate P β i κ_i h_i) :=
  let heq (z : PiLp 2 E × Y × W) : (fun xi : E i ↦ blockApproxError
      (fun p xi' ↦ (blockUpdate p.1 i xi', p.2.1, p.2.2)) (fun p ↦ P.smoothLag β p.1 p.2.1 p.2.2)
      (lagProximalSurrogate P β i κ_i h_i) xi z) =
      fun xi ↦ κ_i z * bregmanDivergence h_i xi (z.1.ofLp i) :=
    funext fun xi ↦ by simp only [blockApproxError_def, lagProximalSurrogate_def]; ring
  { barE := blockApproxError (fun p xi' ↦ (blockUpdate p.1 i xi', p.2.1, p.2.2))
      (fun p ↦ P.smoothLag β p.1 p.2.1 p.2.2) (lagProximalSurrogate P β i κ_i h_i)
    error_le := fun _ _ ↦ le_rfl
    barE_self := fun z ↦ by simp [blockApproxError_def, lagProximalSurrogate_def]
    barE_contDiff := fun z ↦ by
      rw [heq z]
      exact (contDiff_const.mul (contDiff_bregman_sub_self hh_C1 (z.1.ofLp i))).contDiffAt
    barE_grad_self := fun z ↦ by
      simp only [gradient]
      rw [heq z, ((hasFDerivAt_bregman_self_zero hh_C1 (z.1.ofLp i)).const_mul (κ_i z)).fderiv]
      simp }

/-- Remark 1 (`remark1`): `lagBregmanSurrogate` satisfies Condition 1 (`condition-C3`) with
`barE = blockApproxError ...`. -/
noncomputable def conditionC3_lagBregmanSurrogate {P : Problem m E Y W}
    (hf : ContDiff ℝ 1 P.f) (hφ : ContDiff ℝ 1 P.φ) (β : ℝ) (i : Fin m)
    (κ_i L_i : PiLp 2 E × Y × W → ℝ) {h_i : E i → ℝ} (hh_C1 : ContDiff ℝ 1 h_i) :
    ConditionC3 P β i (lagBregmanSurrogate P β i κ_i L_i h_i) :=
  conditionC3_lagAffinePlusQuad hf hφ β i (lagBregmanSurrogate P β i κ_i L_i h_i)
    (fun z xi ↦ κ_i z * L_i z * bregmanDivergence h_i xi (z.1.ofLp i))
    (fun z xi ↦ lagBregmanSurrogate_def P β i κ_i L_i h_i xi z)
    (fun z ↦ contDiff_const.mul (contDiff_bregman_sub_self hh_C1 (z.1.ofLp i))) (fun _ ↦ by simp)
    (fun z ↦ by
      simpa using (hasFDerivAt_bregman_self_zero hh_C1 (z.1.ofLp i)).const_mul (κ_i z * L_i z))

/-- Remark 1 (`remark1`): `lagLipschitzGradSurrogate` satisfies Condition 1 (`condition-C3`) with
`barE = blockApproxError ...`. -/
noncomputable def conditionC3_lagLipschitzGradSurrogate {P : Problem m E Y W}
    (hf : ContDiff ℝ 1 P.f) (hφ : ContDiff ℝ 1 P.φ) (β : ℝ) (i : Fin m)
    (κ_i L_i : PiLp 2 E × Y × W → ℝ) :
    ConditionC3 P β i (lagLipschitzGradSurrogate P β i κ_i L_i) :=
  conditionC3_lagAffinePlusQuad hf hφ β i (lagLipschitzGradSurrogate P β i κ_i L_i)
    (fun z xi ↦ (κ_i z * L_i z / 2) * ‖xi - z.1.ofLp i‖ ^ 2)
    (fun z xi ↦ lagLipschitzGradSurrogate_def P β i κ_i L_i xi z)
    (fun z ↦ by
      simpa [real_inner_self_eq_norm_sq] using contDiff_mul_inner_sub_self
        (κ_i z * L_i z / 2) (ContinuousLinearMap.id ℝ (E i)) (z.1.ofLp i)) (fun _ ↦ by simp)
    (fun z ↦ by
      have h1 := ((hasFDerivAt_half_norm_sq (z.1.ofLp i - z.1.ofLp i)).comp
        (f := fun xi : E i ↦ xi - z.1.ofLp i) (z.1.ofLp i)
        ((hasFDerivAt_id (𝕜 := ℝ) (z.1.ofLp i)).sub_const (z.1.ofLp i))).const_mul (κ_i z * L_i z)
      convert h1 using 1
      · ext xi; simp; ring
      · simp)

/-- Remark 1 (`remark1`): `lagQuadraticSurrogate` satisfies Condition 1 (`condition-C3`) with
`barE = blockApproxError ...`. -/
noncomputable def conditionC3_lagQuadraticSurrogate {P : Problem m E Y W}
    (hf : ContDiff ℝ 1 P.f) (hφ : ContDiff ℝ 1 P.φ) (β : ℝ) (i : Fin m)
    (κ_i : PiLp 2 E × Y × W → ℝ) {Q_i : PiLp 2 E × Y × W → E i →L[ℝ] E i}
    (hQ_sa : ∀ z : PiLp 2 E × Y × W, IsSelfAdjoint (Q_i z)) :
    ConditionC3 P β i (lagQuadraticSurrogate P β i κ_i Q_i) :=
  conditionC3_lagAffinePlusQuad hf hφ β i (lagQuadraticSurrogate P β i κ_i Q_i)
    (fun z xi ↦ (κ_i z / 2) * ⟪xi - z.1.ofLp i, Q_i z (xi - z.1.ofLp i)⟫_ℝ)
    (fun z xi ↦ lagQuadraticSurrogate_def P β i κ_i Q_i xi z)
    (fun z ↦ contDiff_mul_inner_sub_self (κ_i z / 2) (Q_i z) (z.1.ofLp i)) (fun _ ↦ by simp)
    (fun z ↦ by
      have h1 := ((hasFDerivAt_half_inner_self_clm (hQ_sa z) (z.1.ofLp i - z.1.ofLp i)).comp
        (f := fun xi : E i ↦ xi - z.1.ofLp i) (z.1.ofLp i)
        ((hasFDerivAt_id (𝕜 := ℝ) (z.1.ofLp i)).sub_const (z.1.ofLp i))).const_mul (κ_i z)
      convert h1 using 1
      · ext xi; simp; ring
      · ext v; simp)

/-- Remark 1 (`remark1`): `lagBregmanSurrogate` satisfies Condition 2 (`condition-C1`) with
`η_i(z, β) = (κ_i(z) - 1) * L_i(z)` and `D_i = bregmanDivergence h_i`. -/
theorem conditionC1_lagBregmanSurrogate (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (κ_i L_i : PiLp 2 E × Y × W → ℝ) {h_i : E i → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hsc : StrongConvexOn univ μ h_i) (hdiff : Differentiable ℝ h_i)
    (hrel : ∀ z : PiLp 2 E × Y × W, Optimization.IsRelativelySmoothOn univ (L_i z) h_i
      (fun xi ↦ P.smoothLag β (blockUpdate z.1 i xi) z.2.1 z.2.2)) :
    ConditionC1 P β i (lagBregmanSurrogate P β i κ_i L_i h_i)
      (fun z _ ↦ (κ_i z - 1) * L_i z) (bregmanDivergence h_i) where
  kernel_ok := isDivergenceKernel_bregmanDivergence hμ hsc hdiff
  error_ge xi z := by
    simp only [blockApproxError_def, lagBregmanSurrogate_def]
    have hsm := hrel z xi (mem_univ xi) (z.1.ofLp i) (mem_univ _)
    simp only [blockUpdate_self] at hsm
    rw [← inner_blockGrad_eq_fderiv (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1] at hsm; linarith

/-- Remark 1 (`remark1`): `lagLipschitzGradSurrogate` satisfies Condition 2 (`condition-C1`) with
`η_i(z, β) = (κ_i(z) - 1) * L_i(z)` and `D_i(u, v) = (1 / 2) * ‖u - v‖ ^ 2`. -/
theorem conditionC1_lagLipschitzGradSurrogate {P : Problem m E Y W}
    (hf : ContDiff ℝ 1 P.f) (hφ : ContDiff ℝ 1 P.φ) (β : ℝ) (i : Fin m)
    (κ_i L_i : PiLp 2 E × Y × W → ℝ) (hL_nn : ∀ z, 0 ≤ L_i z)
    (hlip : ∀ (z : PiLp 2 E × Y × W) (u v : E i),
      ‖gradient (fun w ↦ P.smoothLag β (blockUpdate z.1 i w) z.2.1 z.2.2) u -
        gradient (fun w ↦ P.smoothLag β (blockUpdate z.1 i w) z.2.1 z.2.2) v‖ ≤
          L_i z * ‖u - v‖) :
    ConditionC1 P β i (lagLipschitzGradSurrogate P β i κ_i L_i)
      (fun z _ ↦ (κ_i z - 1) * L_i z) (fun u v : E i ↦ (1 / 2 : ℝ) * ‖u - v‖ ^ 2) where
  kernel_ok := isDivergenceKernel_half_norm_sq
  error_ge xi z := by
    simp only [blockApproxError_def, lagLipschitzGradSurrogate_def]
    have hg_C1 := (contDiff_smoothLag_x P hf hφ β z.2.1 z.2.2).comp (contDiff_blockUpdate z.1 i 1)
    have hdesc := lipschitzGrad_majorizes (fun w ↦ hg_C1.differentiable one_ne_zero w)
      (hL_nn z) (hlip z) xi (z.1.ofLp i)
    simp only [Function.comp_def] at hdesc
    rw [blockUpdate_self,
      ← inner_blockGrad_eq_fderiv (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1] at hdesc; linarith

/-- Remark 1 (`remark1`): `lagQuadraticSurrogate` satisfies Condition 2 (`condition-C1`) with
`η_i(z, β) = (κ_i(z) - 1) * μ_Q` and `D_i(u, v) = (1 / 2) * ‖u - v‖ ^ 2` when `κ_i(z) ≥ 1`,
`0 ≤ μ_Q`, `Q_i(z) ≽ μ_Q I`, and `0 ≼ Q_i(z) - ∇²_{x_i} φ_β`. -/
theorem conditionC1_lagQuadraticSurrogate {P : Problem m E Y W}
    (hf : ContDiff ℝ 2 P.f) (hφ : ContDiff ℝ 2 P.φ) (β : ℝ) (i : Fin m)
    {κ_i : PiLp 2 E × Y × W → ℝ} (hκ_ge : ∀ z, 1 ≤ κ_i z)
    (Q_i : PiLp 2 E × Y × W → E i →L[ℝ] E i)
    (hQ_sa : ∀ z : PiLp 2 E × Y × W, IsSelfAdjoint (Q_i z))
    {μ_Q : ℝ} (hQ_pd : ∀ (z : PiLp 2 E × Y × W) (v : E i), μ_Q * ‖v‖ ^ 2 ≤ ⟪v, Q_i z v⟫_ℝ)
    (hhess : ∀ (z : PiLp 2 E × Y × W) (w v : E i),
      fderiv ℝ (fderiv ℝ (fun u ↦ P.smoothLag β (blockUpdate z.1 i u) z.2.1 z.2.2)) w v v ≤
        ⟪v, Q_i z v⟫_ℝ) :
    ConditionC1 P β i (lagQuadraticSurrogate P β i κ_i Q_i)
      (fun z _ ↦ (κ_i z - 1) * μ_Q) (fun u v : E i ↦ (1 / 2 : ℝ) * ‖u - v‖ ^ 2) where
  kernel_ok := isDivergenceKernel_half_norm_sq
  error_ge xi z := by
    simp only [blockApproxError_def, lagQuadraticSurrogate_def]
    have hg_C2 := (contDiff_smoothLag_x P hf hφ β z.2.1 z.2.2).comp (contDiff_blockUpdate z.1 i 2)
    have hmaj := quadratic_majorizes_of_hess_le hg_C2 (hQ_sa z) (hhess z) xi (z.1.ofLp i)
    simp only [Function.comp_def] at hmaj
    rw [blockUpdate_self,
      ← inner_blockGrad_eq_fderiv (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1] at hmaj
    have h2 := mul_le_mul_of_nonneg_left (hQ_pd z (xi - z.1.ofLp i))
      (by linarith [hκ_ge z] : 0 ≤ (κ_i z - 1) / 2); linarith

private lemma conditionC2_of_strongConvexOn (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (u_i : E i → PiLp 2 E × Y × W → ℝ) (η_i : PiLp 2 E × Y × W → ℝ → ℝ)
    (hg_bot : ∀ xi : E i, P.g i xi ≠ ⊥)
    (hg_conv : Convex ℝ {p : E i × ℝ | P.g i p.1 ≤ (p.2 : EReal)})
    (hu_C1 : ∀ z : PiLp 2 E × Y × W, ContDiff ℝ 1 (fun w : E i ↦ u_i w z))
    (hu_sc : ∀ z : PiLp 2 E × Y × W, StrongConvexOn univ (η_i z β) (fun w : E i ↦ u_i w z)) :
    ConditionC2 P β i u_i η_i (fun u v : E i ↦ (1 / 2 : ℝ) * ‖u - v‖ ^ 2) where
  kernel_ok := isDivergenceKernel_half_norm_sq
  strong_subgrad xi xi' z ξ hξ := by
    have hξ' : ξ ∈ VariationalAnalysis.limitingSubdiff
        (fun w ↦ P.g i w + (u_i w z : EReal)) xi' := by simpa only [add_comm] using hξ
    have hsub_mem := (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (hu_C1 z).contDiffAt).mp hξ'
    have htop' : P.g i xi' ≠ ⊤ := VariationalAnalysis.ne_top_of_mem_limitingSubdiff hsub_mem
    have hconv_sub := VariationalAnalysis.limitingSubdiff_subset_mordukhovichSubdiff (P.g i) xi'
      hsub_mem
    rw [VariationalAnalysis.mordukhovichSubdiff_eq_subdifferential_of_convex_epigraph
      hg_conv hg_bot htop'] at hconv_sub
    have hsub_ineq := ((TauCeti.mem_subdifferential_iff (VariationalAnalysis.evalPairing (E i))).mp
      hconv_sub).2.2 xi
    simp only [VariationalAnalysis.evalPairing_apply, sub_apply] at hsub_ineq
    have hbreg := Optimization.bregmanDivergence_ge_half_mul_norm_sq (hu_sc z)
      (mem_univ xi) (mem_univ xi') ((hu_C1 z).differentiable one_ne_zero xi')
    rw [bregmanDivergence_def, norm_sub_rev xi xi'] at hbreg
    rcases eq_or_ne (P.g i xi) ⊤ with htop | hfin
    · rw [htop]; exact le_top
    · rw [← EReal.coe_toReal htop' (hg_bot xi'), ← EReal.coe_toReal hfin (hg_bot xi)]
        at hsub_ineq ⊢
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hsub_ineq ⊢
      linarith [hsub_ineq, hbreg, map_sub ξ xi xi']

/-- Remark 1 (`remark1`): `lagLipschitzGradSurrogate` satisfies Condition 3 (`condition-C2`) with
`η_i(z, β) = κ_i(z) * L_i(z)` and `D_i(x_i', x_i) = (1 / 2) * ‖x_i' - x_i‖ ^ 2` when `g_i` has
convex epigraph. -/
theorem conditionC2_lagLipschitzGradSurrogate (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (κ_i L_i : PiLp 2 E × Y × W → ℝ) (hg_bot : ∀ xi : E i, P.g i xi ≠ ⊥)
    (hg_conv : Convex ℝ {p : E i × ℝ | P.g i p.1 ≤ (p.2 : EReal)}) :
    ConditionC2 P β i (lagLipschitzGradSurrogate P β i κ_i L_i)
      (fun z _ ↦ κ_i z * L_i z) (fun u v : E i ↦ (1 / 2 : ℝ) * ‖u - v‖ ^ 2) := by
  refine conditionC2_of_strongConvexOn P β i (lagLipschitzGradSurrogate P β i κ_i L_i)
    (fun z _ ↦ κ_i z * L_i z) hg_bot hg_conv (fun z ↦ (contDiff_lagAffineSlice P β i z).add (by
      simpa [real_inner_self_eq_norm_sq] using contDiff_mul_inner_sub_self
        (κ_i z * L_i z / 2) (ContinuousLinearMap.id ℝ (E i)) (z.1.ofLp i))) fun z ↦ ?_
  let q : E i → ℝ := fun w ↦ (κ_i z * L_i z / 2) * ‖w - z.1.ofLp i‖ ^ 2
  have hq_deriv : ∀ w : E i, HasFDerivAt q ((κ_i z * L_i z) • innerSL ℝ (w - z.1.ofLp i)) w :=
    fun w ↦ by
      have h1 := ((hasFDerivAt_half_norm_sq (w - z.1.ofLp i)).comp
        (f := fun x : E i ↦ x - z.1.ofLp i) w
        ((hasFDerivAt_id w).sub_const (z.1.ofLp i))).const_mul (κ_i z * L_i z)
      convert h1 using 1
      · ext u; simp only [q, Function.comp_apply]; ring
      · ext v; simp
  have hq_sc : StrongConvexOn univ (κ_i z * L_i z) q := by
    rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
      (fun w _ ↦ (hq_deriv w).hasFDerivWithinAt)]
    intro u _ v _; simp only [sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hdiff_inner : ⟪u - z.1.ofLp i, u - v⟫_ℝ - ⟪v - z.1.ofLp i, u - v⟫_ℝ = ‖u - v‖ ^ 2 := by
      rw [← inner_sub_left, sub_sub_sub_cancel_right, real_inner_self_eq_norm_sq]
    exact le_of_eq (by rw [← hdiff_inner]; ring)
  exact strongConvexOn_affine_add (fun w ↦ (hq_deriv w).differentiableAt) hq_sc
    (P.smoothLag β z.1 z.2.1 z.2.2)
    (blockGrad (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1) (z.1.ofLp i)

/-- Remark 1 (`remark1`): `lagBregmanSurrogate` satisfies Condition 3 (`condition-C2`) with
`η_i(z, β) = κ_i(z) * L_i(z) * μ` and `D_i(x_i', x_i) = (1 / 2) * ‖x_i' - x_i‖ ^ 2` when `g_i` has
convex epigraph and `h_i` is `μ`-strongly convex and `C^1`. -/
theorem conditionC2_lagBregmanSurrogate (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    (κ_i L_i : PiLp 2 E × Y × W → ℝ) (hκ_nn : ∀ z, 0 ≤ κ_i z) (hL_nn : ∀ z, 0 ≤ L_i z)
    {h_i : E i → ℝ} {μ : ℝ} (hh_C1 : ContDiff ℝ 1 h_i) (hh_sc : StrongConvexOn univ μ h_i)
    (hg_bot : ∀ xi : E i, P.g i xi ≠ ⊥)
    (hg_conv : Convex ℝ {p : E i × ℝ | P.g i p.1 ≤ (p.2 : EReal)}) :
    ConditionC2 P β i (lagBregmanSurrogate P β i κ_i L_i h_i)
      (fun z _ ↦ κ_i z * L_i z * μ) (fun u v : E i ↦ (1 / 2 : ℝ) * ‖u - v‖ ^ 2) := by
  refine conditionC2_of_strongConvexOn P β i (lagBregmanSurrogate P β i κ_i L_i h_i)
    (fun z _ ↦ κ_i z * L_i z * μ) hg_bot hg_conv (fun z ↦ (contDiff_lagAffineSlice P β i z).add
      (contDiff_const.mul (contDiff_bregman_sub_self hh_C1 (z.1.ofLp i)))) fun z ↦ ?_
  have hq_sc : StrongConvexOn univ (κ_i z * L_i z * μ)
      (fun w ↦ (κ_i z * L_i z) * bregmanDivergence h_i w (z.1.ofLp i)) := by
    convert Optimization.strongConvexOn_bregmanProxObj (0 : StrongDual ℝ (E i))
      (z.1.ofLp i) hh_sc (mul_nonneg (hκ_nn z) (hL_nn z)) using 1
    ext w; simp [Optimization.bregmanProxObj_def]
  exact strongConvexOn_affine_add
    ((contDiff_const.mul (contDiff_bregman_sub_self hh_C1 (z.1.ofLp i))).differentiable one_ne_zero)
    hq_sc (P.smoothLag β z.1 z.2.1 z.2.2)
    (blockGrad (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1) (z.1.ofLp i)

/-- Remark 1 (`remark1`): `lagQuadraticSurrogate` satisfies Condition 3 (`condition-C2`) with
`η_i(z, β) = κ_i(z) * μ_Q` and `D_i(x_i', x_i) = (1 / 2) * ‖x_i' - x_i‖ ^ 2` when `g_i` has
convex epigraph and `Q_i(z) ≽ μ_Q I`. -/
theorem conditionC2_lagQuadraticSurrogate (P : Problem m E Y W) (β : ℝ) (i : Fin m)
    {κ_i : PiLp 2 E × Y × W → ℝ} (hκ_nn : ∀ z, 0 ≤ κ_i z)
    (Q_i : PiLp 2 E × Y × W → E i →L[ℝ] E i)
    (hQ_sa : ∀ z : PiLp 2 E × Y × W, IsSelfAdjoint (Q_i z))
    {μ_Q : ℝ} (hQ_pd : ∀ (z : PiLp 2 E × Y × W) (v : E i), μ_Q * ‖v‖ ^ 2 ≤ ⟪v, Q_i z v⟫_ℝ)
    (hg_bot : ∀ xi : E i, P.g i xi ≠ ⊥)
    (hg_conv : Convex ℝ {p : E i × ℝ | P.g i p.1 ≤ (p.2 : EReal)}) :
    ConditionC2 P β i (lagQuadraticSurrogate P β i κ_i Q_i)
      (fun z _ ↦ κ_i z * μ_Q) (fun u v : E i ↦ (1 / 2 : ℝ) * ‖u - v‖ ^ 2) := by
  refine conditionC2_of_strongConvexOn P β i (lagQuadraticSurrogate P β i κ_i Q_i)
    (fun z _ ↦ κ_i z * μ_Q) hg_bot hg_conv (fun z ↦ (contDiff_lagAffineSlice P β i z).add
      (contDiff_mul_inner_sub_self (κ_i z / 2) (Q_i z) (z.1.ofLp i))) fun z ↦ ?_
  have hq_sc : StrongConvexOn univ (κ_i z * μ_Q)
      (fun w ↦ (κ_i z / 2) * ⟪w - z.1.ofLp i, Q_i z (w - z.1.ofLp i)⟫_ℝ) := by
    convert Optimization.strongConvexOn_bregmanProxObj (0 : StrongDual ℝ (E i))
      (z.1.ofLp i) (strongConvexOn_half_inner_self_clm (hQ_sa z) (hQ_pd z)) (hκ_nn z) using 1
    ext w; simp only [Optimization.bregmanProxObj_def, zero_apply,
      bregmanDivergence_half_inner_self_clm (hQ_sa z)]; ring
  exact strongConvexOn_affine_add
    ((contDiff_mul_inner_sub_self (κ_i z / 2) (Q_i z) (z.1.ofLp i)).differentiable one_ne_zero)
    hq_sc (P.smoothLag β z.1 z.2.1 z.2.2)
    (blockGrad (fun x' ↦ P.smoothLag β x' z.2.1 z.2.2) i z.1) (z.1.ofLp i)

/-- Real-valued `ConvexOn` variant of `conditionC2_lagLipschitzGradSurrogate`. -/
theorem conditionC2_lagLipschitzGradSurrogate_of_convexOn_toReal (P : Problem m E Y W) (β : ℝ)
    (i : Fin m) (κ_i L_i : PiLp 2 E × Y × W → ℝ) (hg_bot : ∀ xi : E i, P.g i xi ≠ ⊥)
    (hg_top : ∀ xi : E i, P.g i xi ≠ ⊤)
    (hg_conv : ConvexOn ℝ univ (fun xi : E i ↦ (P.g i xi).toReal)) :
    ConditionC2 P β i (lagLipschitzGradSurrogate P β i κ_i L_i)
      (fun z _ ↦ κ_i z * L_i z) (fun u v : E i ↦ (1 / 2 : ℝ) * ‖u - v‖ ^ 2) :=
  conditionC2_lagLipschitzGradSurrogate P β i κ_i L_i hg_bot
    (convex_epigraph_of_convexOn_toReal P i hg_bot hg_top hg_conv)

/-- Real-valued `ConvexOn` variant of `conditionC2_lagBregmanSurrogate`. -/
theorem conditionC2_lagBregmanSurrogate_of_convexOn_toReal (P : Problem m E Y W) (β : ℝ)
    (i : Fin m) (κ_i L_i : PiLp 2 E × Y × W → ℝ) (hκ_nn : ∀ z, 0 ≤ κ_i z) (hL_nn : ∀ z, 0 ≤ L_i z)
    {h_i : E i → ℝ} {μ : ℝ} (hh_C1 : ContDiff ℝ 1 h_i) (hh_sc : StrongConvexOn univ μ h_i)
    (hg_bot : ∀ xi : E i, P.g i xi ≠ ⊥) (hg_top : ∀ xi : E i, P.g i xi ≠ ⊤)
    (hg_conv : ConvexOn ℝ univ (fun xi : E i ↦ (P.g i xi).toReal)) :
    ConditionC2 P β i (lagBregmanSurrogate P β i κ_i L_i h_i)
      (fun z _ ↦ κ_i z * L_i z * μ) (fun u v : E i ↦ (1 / 2 : ℝ) * ‖u - v‖ ^ 2) :=
  conditionC2_lagBregmanSurrogate P β i κ_i L_i hκ_nn hL_nn hh_C1 hh_sc hg_bot
    (convex_epigraph_of_convexOn_toReal P i hg_bot hg_top hg_conv)

/-- Real-valued `ConvexOn` variant of `conditionC2_lagQuadraticSurrogate`. -/
theorem conditionC2_lagQuadraticSurrogate_of_convexOn_toReal (P : Problem m E Y W) (β : ℝ)
    (i : Fin m) {κ_i : PiLp 2 E × Y × W → ℝ} (hκ_nn : ∀ z, 0 ≤ κ_i z)
    (Q_i : PiLp 2 E × Y × W → E i →L[ℝ] E i)
    (hQ_sa : ∀ z : PiLp 2 E × Y × W, IsSelfAdjoint (Q_i z))
    {μ_Q : ℝ} (hQ_pd : ∀ (z : PiLp 2 E × Y × W) (v : E i), μ_Q * ‖v‖ ^ 2 ≤ ⟪v, Q_i z v⟫_ℝ)
    (hg_bot : ∀ xi : E i, P.g i xi ≠ ⊥) (hg_top : ∀ xi : E i, P.g i xi ≠ ⊤)
    (hg_conv : ConvexOn ℝ univ (fun xi : E i ↦ (P.g i xi).toReal)) :
    ConditionC2 P β i (lagQuadraticSurrogate P β i κ_i Q_i)
      (fun z _ ↦ κ_i z * μ_Q) (fun u v : E i ↦ (1 / 2 : ℝ) * ‖u - v‖ ^ 2) :=
  conditionC2_lagQuadraticSurrogate P β i hκ_nn Q_i hQ_sa hQ_pd hg_bot
    (convex_epigraph_of_convexOn_toReal P i hg_bot hg_top hg_conv)

end LagComplete

/-! ### Appendix B (`appendix:example`): Concave Norm Composite Example -/

/-- Appendix B (`appendix:example`): block surrogate
`u_i(x_i, x̃, y, ω) = f(x̃) + ∇f̂_i(‖x̃_i‖) (‖x_i‖ - ‖x̃_i‖) + û_i(x_i, x̃, y, ω)`
for `f(x) = ∑_{j=1}^m f̂_j(‖x_j‖)` with concave `C^1` functions `f̂_j`. -/
noncomputable def concaveNormSurrogate {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : Problem m E Y W) (fHat : Fin m → ℝ → ℝ) (i : Fin m)
    (uHat_i : E i → PiLp 2 E × Y × W → ℝ) (xi : E i) (z : PiLp 2 E × Y × W) : ℝ :=
  P.f z.1 + deriv (fHat i) ‖z.1.ofLp i‖ * (‖xi‖ - ‖z.1.ofLp i‖) + uHat_i xi z

/-- Definitional unfolding of `concaveNormSurrogate`. -/
theorem concaveNormSurrogate_def {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : Problem m E Y W) (fHat : Fin m → ℝ → ℝ) (i : Fin m)
    (uHat_i : E i → PiLp 2 E × Y × W → ℝ) (xi : E i) (z : PiLp 2 E × Y × W) :
    concaveNormSurrogate P fHat i uHat_i xi z =
      P.f z.1 + deriv (fHat i) ‖z.1.ofLp i‖ * (‖xi‖ - ‖z.1.ofLp i‖) + uHat_i xi z := by
  rw [concaveNormSurrogate]

private lemma f_blockUpdate_sub_self {m : ℕ} {E : Fin m → Type*} [∀ i, NormedAddCommGroup (E i)]
    {f : PiLp 2 E → ℝ} {fHat : Fin m → ℝ → ℝ}
    (hf_eq : f = fun x ↦ ∑ j : Fin m, fHat j ‖x.ofLp j‖) (x : PiLp 2 E) (i : Fin m) (xi : E i) :
    f (blockUpdate x i xi) - f x = fHat i ‖xi‖ - fHat i ‖x.ofLp i‖ := by
  rw [hf_eq]; simp only
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ fHat j ‖(blockUpdate x i xi).ofLp j‖)
      (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ fHat j ‖x.ofLp j‖) (Finset.mem_univ i),
    blockUpdate_ofLp_same]
  have herase : ∑ j ∈ Finset.univ.erase i, fHat j ‖(blockUpdate x i xi).ofLp j‖ =
      ∑ j ∈ Finset.univ.erase i, fHat j ‖x.ofLp j‖ :=
    Finset.sum_congr rfl fun j hj ↦ by simp [blockUpdate_ofLp_ne x (Finset.mem_erase.mp hj).1 xi]
  rw [herase]; ring

/-- Appendix B (`appendix:example`): `concaveNormSurrogate` is a block surrogate function of `φ_β`
when `f(x) = ∑_{j=1}^m f̂_j(‖x_j‖)` with each `f̂_j` concave and `C^1`, and `û_i` is a block
surrogate of `φ_β - f`. -/
theorem isBlockSurrogate_concaveNormSurrogate {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : Problem m E Y W) (β : ℝ) (fHat : Fin m → ℝ → ℝ) (i : Fin m)
    (hf_eq : P.f = fun x ↦ ∑ j : Fin m, fHat j ‖x.ofLp j‖)
    (hfHat_conc : ∀ j : Fin m, ConcaveOn ℝ univ (fHat j))
    (hfHat_C1 : ∀ j : Fin m, ContDiff ℝ 1 (fHat j))
    {uHat_i : E i → PiLp 2 E × Y × W → ℝ}
    (huHat : IsBlockSurrogate (fun p : PiLp 2 E × Y × W ↦ p.1)
      (fun p xi' ↦ (blockUpdate p.1 i xi', p.2.1, p.2.2))
      (fun p ↦ P.smoothLag β p.1 p.2.1 p.2.2 - P.f p.1) uHat_i) :
    IsBlockSurrogate (fun p : PiLp 2 E × Y × W ↦ p.1)
      (fun p xi' ↦ (blockUpdate p.1 i xi', p.2.1, p.2.2))
      (fun p ↦ P.smoothLag β p.1 p.2.1 p.2.2) (concaveNormSurrogate P fHat i uHat_i) where
  continuous :=
    have hf_cont : Continuous P.f := hf_eq ▸ continuous_finsetSum Finset.univ fun j _ ↦
      (hfHat_C1 j).continuous.comp (continuous_piLp_coord j).norm
    have hzi_norm : Continuous (fun p : E i × PiLp 2 E × Y × W ↦ ‖p.2.1.ofLp i‖) :=
      ((continuous_piLp_coord i).comp (continuous_fst.comp continuous_snd)).norm
    ((hf_cont.comp (continuous_fst.comp continuous_snd)).add
      (((continuous_deriv_of_contDiff (hfHat_C1 i)).comp hzi_norm).mul
        (continuous_fst.norm.sub hzi_norm))).add huHat.continuous
  self_eq z := by rw [concaveNormSurrogate_def, huHat.self_eq z]; ring
  majorizes xi z := by
    rw [concaveNormSurrogate_def]
    have hf_diff := f_blockUpdate_sub_self hf_eq z.1 i xi
    have hconc := concaveOn_tangent_le (hfHat_conc i) ((hfHat_C1 i).differentiable one_ne_zero)
      ‖xi‖ ‖z.1.ofLp i‖
    have hmaj := huHat.majorizes xi z; linarith

/-- Appendix B (`appendix:example`): `concaveNormSurrogate` satisfies the subgradient closeness
bound of Assumption 2(ii) (`eq:l1`) with Lipschitz constant `L_fHat i + LHat'_i`. -/
theorem concaveNormSurrogate_subdiff_closeness {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : Problem m E Y W) (β : ℝ) (fHat : Fin m → ℝ → ℝ) (i : Fin m)
    (hf_eq : P.f = fun x ↦ ∑ j : Fin m, fHat j ‖x.ofLp j‖) (hφ : ContDiff ℝ 1 P.φ)
    (hfHat_conc : ConcaveOn ℝ univ (fHat i)) (hfHat_C1 : ContDiff ℝ 1 (fHat i))
    (hfHat_mono : ∀ t : ℝ, 0 ≤ t → 0 ≤ deriv (fHat i) t)
    (uHat_i : E i → PiLp 2 E × Y × W → ℝ)
    (huHat_C1 : ∀ z : PiLp 2 E × Y × W, ContDiff ℝ 1 (fun w : E i ↦ uHat_i w z))
    (xPrev xNext : PiLp 2 E) (y : Y) (ω : W)
    (huHat_grad : fderiv ℝ (fun w : E i ↦ uHat_i w (xNext, y, ω)) (xNext.ofLp i) =
      fderiv ℝ (fun w : E i ↦
        P.smoothLag β (blockUpdate xNext i w) y ω - P.f (blockUpdate xNext i w)) (xNext.ofLp i))
    (S : Set (PiLp 2 E × Y × W))
    (hcyc_S : (cyclicPoint xPrev xNext (i : ℕ), y, ω) ∈ S) (hxNext_S : (xNext, y, ω) ∈ S)
    (L_fHat : Fin m → ℝ) (LHat'_i : ℝ) (hL_fHat_nn : 0 ≤ L_fHat i)
    (hfHat_lip : ∀ z₁ ∈ S, ∀ z₂ ∈ S,
      |deriv (fHat i) ‖z₁.1.ofLp i‖ - deriv (fHat i) ‖z₂.1.ofLp i‖| ≤
        L_fHat i * |‖z₁.1.ofLp i‖ - ‖z₂.1.ofLp i‖|)
    (huHat_lip : ∀ z₁ ∈ S, ∀ z₂ ∈ S,
      ‖fderiv ℝ (fun w : E i ↦ uHat_i w z₁) (xNext.ofLp i) -
        fderiv ℝ (fun w : E i ↦ uHat_i w z₂) (xNext.ofLp i)‖ ≤ LHat'_i * ‖z₁ - z₂‖)
    (S_i : E i →L[ℝ] ℝ)
    (hS_i : S_i ∈ VariationalAnalysis.limitingSubdiff
      (fun xi : E i ↦
        (concaveNormSurrogate P fHat i uHat_i xi (cyclicPoint xPrev xNext (i : ℕ), y, ω) : EReal))
      (xNext.ofLp i)) :
    ∃ SBar_i ∈ blockLimitingSubdiff (fun x ↦ (P.smoothLag β x y ω : EReal)) i xNext,
      ‖S_i - SBar_i‖ ≤ (L_fHat i + LHat'_i) * ‖xNext - cyclicPoint xPrev xNext (i : ℕ)‖ := by
  let zCyc : PiLp 2 E × Y × W := (cyclicPoint xPrev xNext (i : ℕ), y, ω)
  let cPrev : ℝ := deriv (fHat i) ‖zCyc.1.ofLp i‖
  let gSur : E i → ℝ := fun w ↦ P.f zCyc.1 - cPrev * ‖zCyc.1.ofLp i‖ + uHat_i w zCyc
  have hfun_sur : (fun xi : E i ↦ (concaveNormSurrogate P fHat i uHat_i xi zCyc : EReal)) =
      fun xi ↦ ((cPrev * ‖xi‖ : ℝ) : EReal) + (gSur xi : EReal) := by
    ext xi; rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
    simp only [concaveNormSurrogate_def, gSur, cPrev]; ring
  rw [hfun_sur, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
    (contDiff_const.add (huHat_C1 zCyc)).contDiffAt,
    (((huHat_C1 zCyc).differentiable one_ne_zero (xNext.ofLp i)).hasFDerivAt.const_add _).fderiv]
    at hS_i
  obtain ⟨ξ_i, hξ_i, hS_eq⟩ := (mem_limitingSubdiff_const_mul_norm_iff
    (hfHat_mono _ (norm_nonneg _)) (xNext.ofLp i) _).mp hS_i
  let φHatSlice : E i → ℝ := fun w ↦
    P.smoothLag β (blockUpdate xNext i w) y ω - P.f (blockUpdate xNext i w)
  let SBar_i : E i →L[ℝ] ℝ :=
    deriv (fHat i) ‖xNext.ofLp i‖ • ξ_i + fderiv ℝ φHatSlice (xNext.ofLp i)
  refine ⟨SBar_i, ?_, ?_⟩
  · rw [blockLimitingSubdiff_def]
    let gLag : E i → ℝ := fun w ↦ (∑ j ∈ Finset.univ.erase i, fHat j ‖xNext.ofLp j‖) + φHatSlice w
    have hφHat_C1 : ContDiff ℝ 1 φHatSlice := by
      have hφ_comp : ContDiff ℝ 1 (fun w : E i ↦ P.φ (blockUpdate xNext i w) + P.B y) :=
        (hφ.comp (contDiff_blockUpdate xNext i 1)).add contDiff_const
      have hsq : ContDiff ℝ 1 (fun w : E i ↦ ‖P.φ (blockUpdate xNext i w) + P.B y‖ ^ 2) := by
        convert ContDiff.inner ℝ hφ_comp hφ_comp using 1
        ext w; exact (real_inner_self_eq_norm_sq _).symm
      rw [show φHatSlice = fun w : E i ↦ P.h y + ⟪ω, P.φ (blockUpdate xNext i w) + P.B y⟫_ℝ +
          (β / 2) * ‖P.φ (blockUpdate xNext i w) + P.B y‖ ^ 2 from
        funext fun w ↦ by simp only [φHatSlice, Problem.smoothLag_def]; ring]
      exact (contDiff_const.add ((innerSL ℝ ω).contDiff.comp hφ_comp)).add (contDiff_const.mul hsq)
    have hfun_lag : (fun w : E i ↦ (P.smoothLag β (blockUpdate xNext i w) y ω : EReal)) =
        fun w ↦ (fHat i ‖w‖ : EReal) + (gLag w : EReal) := by
      ext w; rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      have hf_diff := f_blockUpdate_sub_self hf_eq xNext i w
      have hsplit : P.f xNext = fHat i ‖xNext.ofLp i‖ +
          ∑ j ∈ Finset.univ.erase i, fHat j ‖xNext.ofLp j‖ :=
        hf_eq ▸ (Finset.add_sum_erase Finset.univ (fun j ↦ fHat j ‖xNext.ofLp j‖)
          (Finset.mem_univ i)).symm
      simp only [gLag, φHatSlice]; linarith
    rw [hfun_lag, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (contDiff_const.add hφHat_C1).contDiffAt,
      ((hφHat_C1.differentiable one_ne_zero (xNext.ofLp i)).hasFDerivAt.const_add _).fderiv,
      show SBar_i - fderiv ℝ φHatSlice (xNext.ofLp i) =
        deriv (fHat i) ‖xNext.ofLp i‖ • ξ_i by simp [SBar_i]]
    exact (mem_limitingSubdiff_concave_comp_norm hfHat_conc hfHat_C1 hfHat_mono
      (xNext.ofLp i) _).mpr ⟨ξ_i, hξ_i, rfl⟩
  · have hdiff_split : S_i - SBar_i = (cPrev - deriv (fHat i) ‖xNext.ofLp i‖) • ξ_i +
        (fderiv ℝ (fun w : E i ↦ uHat_i w zCyc) (xNext.ofLp i) -
          fderiv ℝ (fun w : E i ↦ uHat_i w (xNext, y, ω)) (xNext.ofLp i)) := by
      rw [sub_eq_iff_eq_add.mp hS_eq]; dsimp only [SBar_i]; rw [huHat_grad]; module
    have hnorm_diff : |‖zCyc.1.ofLp i‖ - ‖xNext.ofLp i‖| ≤ ‖xNext - zCyc.1‖ :=
      (abs_norm_sub_norm_le _ _).trans
        ((by rw [norm_sub_rev]; rfl : ‖zCyc.1.ofLp i - xNext.ofLp i‖ = ‖(xNext - zCyc.1).ofLp i‖) ▸
          norm_ofLp_le_piLp (xNext - zCyc.1) i)
    have hterm1 : ‖(cPrev - deriv (fHat i) ‖xNext.ofLp i‖) • ξ_i‖ ≤
        L_fHat i * ‖xNext - zCyc.1‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hfHat_lip zCyc hcyc_S (xNext, y, ω) hxNext_S)
        (norm_le_one_of_mem_limitingSubdiff_norm hξ_i) (norm_nonneg _)
        (mul_nonneg hL_fHat_nn (abs_nonneg _))).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hnorm_diff hL_fHat_nn)
    have hterm2 : ‖fderiv ℝ (fun w : E i ↦ uHat_i w zCyc) (xNext.ofLp i) -
        fderiv ℝ (fun w : E i ↦ uHat_i w (xNext, y, ω)) (xNext.ofLp i)‖ ≤
        LHat'_i * ‖xNext - zCyc.1‖ := by
      simpa only [show ‖zCyc - (xNext, y, ω)‖ = ‖xNext - zCyc.1‖ by
        simp [zCyc, Prod.norm_def, norm_sub_rev]] using huHat_lip zCyc hcyc_S (xNext, y, ω) hxNext_S
    calc ‖S_i - SBar_i‖
        ≤ ‖(cPrev - deriv (fHat i) ‖xNext.ofLp i‖) • ξ_i‖ +
            ‖fderiv ℝ (fun w : E i ↦ uHat_i w zCyc) (xNext.ofLp i) -
              fderiv ℝ (fun w : E i ↦ uHat_i w (xNext, y, ω)) (xNext.ofLp i)‖ :=
          hdiff_split ▸ norm_add_le _ _
      _ ≤ (L_fHat i + LHat'_i) * ‖xNext - cyclicPoint xPrev xNext (i : ℕ)‖ := by
          dsimp only [zCyc] at hterm1 hterm2 ⊢; linarith

end Papers.arxiv_2201_07657

end
