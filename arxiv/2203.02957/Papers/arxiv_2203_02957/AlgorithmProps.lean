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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Algorithm Properties for HpgSRN (`arXiv:2203.02957`)

Formalization of the proximal lower bound, well-definedness of Algorithm 1 (monotone PG
backtracking) and Algorithm 2 (HpgSRN), boundedness of iterates and step sizes, uniform
second-derivative lower bound for the 1D proximal subproblem, switching-condition guarantees, and
infinitude of subspace regularized Newton steps from Yuqia Wu, Shaohua Pan, and Xiaoqi Yang,
*"A regularized Newton method for $\ell_q$-norm composite optimization problems"*,
`arXiv:2203.02957` (`HpgSRN.tex`).

## Main declarations

Proximal lower bound and existence (`h1D`, `proxMap_lqQuasiNormPow_nonempty`,
`prox_lqQuasiNormPow_minAbsNonzero_ge`, `prox_smul_lqQuasiNormPow_minAbsNonzero_ge`,
`prox_minAbsNonzero_ge`), PG backtracking and stopping (`exists_pgBacktrackingStep`,
`isEpsLStationary_of_pg_stopping`), sequence well-definedness, compactness, and step bounds
(`HpgSRNSequence.x_ne_zero_of_mem_K2`, `antitone_objective_seq`, `exists_tendsto_objective_seq`,
`mem_sublevelSet_x`, `mem_sublevelSet_xBar`, `isCompact_sublevelSet`, `isBounded_x_seq`,
`isBounded_xBar_seq`, `clusterSet_nonempty`, `isCompact_clusterSet`, `objective_eq_on_clusterSet`,
`tau0`, `cTildeF`, `tauBar`, `LTilde`, `exists_lipschitzOn_gradient_psi`, `muMin_le_muBar`,
`muBar_lt_LTilde`), uniform 1D second-derivative bound (`exists_unif_second_deriv_lower_bound`),
and switching / infinite Step 2 guarantees (`nu`, `nu_lt_abs_xBar`, `nu_lt_minAbsNonzero_xBar`,
`nu_lt_minAbsNonzero_x_of_mem_K2`, `exists_varpi_le_omegaBar`, `switchingCondition_of_small_step`,
`exists_gap_bound_K2`, `infinite_K2`).

## Source correspondence

-  (`HpgSRN.tex:302-306`): `prox*_minAbsNonzero_ge`,
  `proxMap_lqQuasiNormPow_nonempty`.
-  (`HpgSRN.tex:553-574`): `exists_pgBacktrackingStep`.
- Remark 3.2(a), (c) (`HpgSRN.tex:626, 643-660`): `isEpsLStationary_of_pg_stopping`,
  `HpgSRNSequence.x_ne_zero_of_mem_K2`.
-  (`HpgSRN.tex:723-788`): `antitone_objective_seq`,
  `exists_tendsto_objective_seq`, `mem_sublevelSet_{x,xBar}`, `isCompact_sublevelSet`,
  `isBounded_{x,xBar}_seq`, `clusterSet_nonempty`, `isCompact_clusterSet`,
  `objective_eq_on_clusterSet`, `tau0`, `cTildeF`, `tauBar`, `LTilde`,
  `exists_lipschitzOn_gradient_psi`, `muMin_le_muBar`, `muBar_lt_LTilde`.
-  (`HpgSRN.tex:822-899`): `h1D`,
  `exists_unif_second_deriv_lower_bound`.
-  (`HpgSRN.tex:908-967`): `nu`, `nu_lt_abs_xBar`,
  `nu_lt_minAbsNonzero_{xBar,x_of_mem_K2}`, `exists_varpi_le_omegaBar`,
  `switchingCondition_of_small_step`.
- Corollary 3.1 (`HpgSRN.tex:970-998`): `exists_gap_bound_K2`, `infinite_K2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_02957

open scoped RealInnerProductSpace NNReal Pointwise
open Filter Topology Set

/-! ### Scalar Proximal Objective and Calculus Helpers -/

/-- Scalar proximal subproblem objective
$h_{\gamma, s}(t) := \frac{\gamma}{2}(t - s)^2 + \lambda |t|^q$. -/
noncomputable def h1D (q lam γ s t : ℝ) : ℝ :=
  (γ / 2) * (t - s) ^ 2 + lam * |t| ^ q

/-- Definitional unfolding of `h1D`. -/
theorem h1D_def (q lam γ s t : ℝ) :
    h1D q lam γ s t = (γ / 2) * (t - s) ^ 2 + lam * |t| ^ q := by rfl

private lemma h1D_neg (q lam γ s t : ℝ) : h1D q lam γ s (-t) = h1D q lam γ (-s) t := by
  simp only [h1D_def, abs_neg]; ring

private noncomputable abbrev h1D' (q lam γ s t : ℝ) : ℝ :=
  γ * (t - s) + lam * q * t ^ (q - 1)

private noncomputable abbrev h1D'' (q lam γ t : ℝ) : ℝ :=
  γ + lam * q * (q - 1) * t ^ (q - 2)

private noncomputable abbrev h1D''' (q lam t : ℝ) : ℝ :=
  lam * q * (q - 1) * (q - 2) * t ^ (q - 3)

private lemma continuous_lqQuasiNormPow {n : ℕ} {q : ℝ} (hq : 0 < q) :
    Continuous (lqQuasiNormPow q : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have heq : (lqQuasiNormPow q : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun x ↦ ∑ i : Fin n, |x.ofLp i| ^ q := funext fun x ↦ lqQuasiNormPow_def q x
  rw [heq]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (Real.continuous_rpow_const hq.le).comp
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).abs

private noncomputable def toEuclideanCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

private lemma contDiff_psi {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (psi A f) := by
  have heq : psi A f = f ∘ toEuclideanCLM A := funext fun x ↦ psi_def A f x
  rw [heq]; exact hf.comp (toEuclideanCLM A).contDiff

private lemma continuous_objective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {q : ℝ} (hf : ContDiff ℝ 2 f) (hq : 0 < q) (lam : ℝ) :
    Continuous (objective A f q lam) := by
  have heq : objective A f q lam = fun x ↦ psi A f x + lam * lqQuasiNormPow q x :=
    funext fun x ↦ objective_def A f q lam x
  rw [heq]
  exact (contDiff_psi hf).continuous.add (continuous_const.mul (continuous_lqQuasiNormPow hq))

private lemma continuous_gradient_psi {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (gradient (psi A f)) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    ((contDiff_psi hf).continuous_fderiv (by decide))

private lemma contDiff_gradient_psi {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient (psi A f)) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ (psi A f)) := (contDiff_psi hf).fderiv_right (m := 1) le_rfl
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  let Φ : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := e, map_add' := fun x y ↦ map_add e x y,
      map_smul' := fun c x ↦ by simp [e], cont := e.continuous }
  have heq : gradient (psi A f) = fun x ↦ Φ (fderiv ℝ (psi A f) x) := rfl
  rw [heq]; exact Φ.contDiff.comp hf1

private lemma exists_lipschitzOnWith_closedBall_of_contDiff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (hG : ContDiff ℝ 1 G) (R : ℝ) :
    ∃ L : ℝ, 0 < L ∧ LipschitzOnWith (Real.toNNReal L) G (Metric.closedBall 0 R) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) (max R 0)).exists_bound_of_continuousOn
    (hG.continuous_fderiv one_ne_zero).continuousOn
  let L : ℝ := max C 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hLipK : LipschitzOnWith (Real.toNNReal L) G (Metric.closedBall 0 (max R 0)) := by
    refine (convex_closedBall (0 : E) (max R 0)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hG.differentiable one_ne_zero x) fun x hx ↦ ?_
    change ‖fderiv ℝ G x‖ ≤ (Real.toNNReal L : ℝ)
    rw [Real.coe_toNNReal L hL_pos.le]; exact (hC x hx).trans (le_max_left C 1)
  exact ⟨L, hL_pos, hLipK.mono (Metric.closedBall_subset_closedBall (le_max_left R 0))⟩

private lemma psi_descent_lemma {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Convex ℝ S) {L : ℝ} (hL : 0 ≤ L)
    (hLip : LipschitzOnWith (Real.toNNReal L) (gradient (psi A f)) S)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) :
    psi A f y ≤ psi A f x + ⟪gradient (psi A f) x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ AffineMap.lineMap x y t
  let φ : ℝ → ℝ := fun t ↦ (psi A f ∘ g) t - psi A f x -
    t * ⟪gradient (psi A f) x, y - x⟫ - (L / 2) * t ^ 2 * ‖y - x‖ ^ 2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (y - x) t := fun t ↦ by
    simpa [g, AffineMap.lineMap_apply_module'] using
      ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hpsi_diff : Differentiable ℝ (psi A f) := (contDiff_psi hf).differentiable (by decide)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (⟪gradient (psi A f) (g t) - gradient (psi A f) x, y - x⟫ - L * t * ‖y - x‖ ^ 2) t :=
    fun t ↦ by
      have h1 : HasDerivAt (psi A f ∘ g) ⟪gradient (psi A f) (g t), y - x⟫ t := by
        have hc := (hpsi_diff (g t)).hasFDerivAt.comp_hasDerivAt t (hg_deriv t)
        rwa [← inner_gradient_left] at hc
      have h2 : HasDerivAt (fun t ↦ t * ⟪gradient (psi A f) x, y - x⟫)
          ⟪gradient (psi A f) x, y - x⟫ t :=
        ((hasDerivAt_id t).mul_const ⟪gradient (psi A f) x, y - x⟫).congr_deriv (one_mul _)
      have h3 : HasDerivAt (fun t ↦ (L / 2) * t ^ 2 * ‖y - x‖ ^ 2)
          (L * t * ‖y - x‖ ^ 2) t :=
        (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖y - x‖ ^ 2)).congr_deriv
          (by push_cast; ring)
      exact (((h1.sub (hasDerivAt_const t (psi A f x))).sub h2).sub h3).congr_deriv
        (by rw [inner_sub_left]; ring)
  have hanti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have h1 := hLip.dist_le_mul (g t) (hS.mapsTo_lineMap hx hy (Ioo_subset_Icc_self ht)) x hx
    rw [dist_eq_norm, dist_eq_norm, show g t - x = t • (y - x) by
        simp [g, AffineMap.lineMap_apply_module'],
      norm_smul, Real.norm_of_nonneg ht.1.le, Real.coe_toNNReal L hL] at h1
    have hmul : ‖gradient (psi A f) (g t) - gradient (psi A f) x‖ * ‖y - x‖ ≤
        L * t * ‖y - x‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring)
    linarith [real_inner_le_norm (gradient (psi A f) (g t) - gradient (psi A f) x) (y - x)]
  have hle := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [φ, g, Function.comp_apply, AffineMap.lineMap_apply_module', zero_smul, zero_add,
    sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    one_smul, sub_add_cancel, one_mul, one_pow, mul_one] at hle
  linarith

private lemma psi_mvt_gradient {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 2 f) (x y : EuclideanSpace ℝ (Fin n)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      psi A f y - psi A f x = ⟪gradient (psi A f) (x + θ • (y - x)), y - x⟫ := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
  have hpsi_diff : Differentiable ℝ (psi A f) := (contDiff_psi hf).differentiable (by decide)
  have hcomp : ∀ t : ℝ, HasDerivAt (psi A f ∘ g) ⟪gradient (psi A f) (g t), y - x⟫ t := fun t ↦ by
    have hg : HasDerivAt g (y - x) t := by
      simpa [g] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simpa only [← inner_gradient_left] using (hpsi_diff (g t)).hasFDerivAt.comp_hasDerivAt t hg
  obtain ⟨θ, hθ, heq⟩ := exists_hasDerivAt_eq_slope (psi A f ∘ g)
    (fun t ↦ ⟪gradient (psi A f) (g t), y - x⟫) zero_lt_one
    (fun t _ ↦ (hcomp t).continuousAt.continuousWithinAt) (fun t _ ↦ hcomp t)
  exact ⟨θ, hθ, by simpa [g] using heq.symm⟩

private lemma deriv2_nonneg_of_isLocalMin {a b t₀ : ℝ} {h h' h'' : ℝ → ℝ}
    (ha : a < t₀) (hb : t₀ < b)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt h (h' t) t ∧ HasDerivAt h' (h'' t) t)
    (hcont : ContinuousAt h'' t₀) (hmin : IsLocalMin h t₀) :
    h' t₀ = 0 ∧ 0 ≤ h'' t₀ := by
  have h0 : h' t₀ = 0 := hmin.hasDerivAt_eq_zero (hderiv t₀ ⟨ha, hb⟩).1
  refine ⟨h0, ?_⟩; by_contra hneg; push Not at hneg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (Ioo_mem_nhds ha hb) ((hcont.eventually (Iio_mem_nhds hneg)).and hmin))
  let t₁ : ℝ := t₀ + δ / 2
  have ht₁_gt : t₀ < t₁ := by dsimp [t₁]; linarith
  have hsub : Icc t₀ t₁ ⊆ Metric.ball t₀ δ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [t₁] at ht; constructor <;> linarith [ht.1, ht.2, hδ_pos]
  have hIcc : Icc t₀ t₁ ⊆ Ioo a b := fun t ht ↦ (hδ (hsub ht)).1
  have hanti : StrictAntiOn h' (Icc t₀ t₁) := strictAntiOn_of_hasDerivWithinAt_neg
    (convex_Icc t₀ t₁) (fun t ht ↦ (hderiv t (hIcc ht)).2.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (hIcc (interior_subset ht))).2.hasDerivWithinAt)
    fun t ht ↦ (hδ (hsub (interior_subset ht))).2.1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' ht₁_gt
    (fun t ht ↦ (hderiv t (hIcc ht)).1.continuousAt.continuousWithinAt)
    fun t ht ↦ (hderiv t (hIcc (Ioo_subset_Icc_self ht))).1
  have hhc : h' c < 0 := h0 ▸ hanti (left_mem_Icc.2 ht₁_gt.le) (Ioo_subset_Icc_self hc) hc.1
  have hdiff : h t₁ - h t₀ < 0 :=
    (div_neg_iff.1 (hslope ▸ hhc)).elim (fun h ↦ absurd (sub_pos.2 ht₁_gt) h.2.not_gt) (·.1)
  linarith [(hδ (hsub (right_mem_Icc.2 ht₁_gt.le))).2.2]

/-! ### Proximal Lower Bound and Existence -/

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

private lemma proxMap_smul_iff {n : ℕ} {q lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    {y yBar : EuclideanSpace ℝ (Fin n)} :
    yBar ∈ proxMap (fun z ↦ lam * lqQuasiNormPow q z) μ y ↔
      yBar ∈ proxMap (lqQuasiNormPow q) (μ * lam) y := by
  rw [mem_proxMap_iff hμ, mem_proxMap_iff (mul_pos hμ hlam)]
  have hc : ∀ w : EuclideanSpace ℝ (Fin n),
      lam * ((2 * (μ * lam))⁻¹ * ‖w - y‖ ^ 2 + lqQuasiNormPow q w) =
        (2 * μ)⁻¹ * ‖w - y‖ ^ 2 + lam * lqQuasiNormPow q w := fun w ↦ by
    field_simp [hμ.ne', hlam.ne']
  constructor <;> intro h z
  · exact le_of_mul_le_mul_left (by simpa only [hc] using h z) hlam
  · simpa only [hc] using mul_le_mul_of_nonneg_left (h z) hlam.le

private lemma h1D_hasDerivAt_pos {q lam γ s t : ℝ} (ht : 0 < t) :
    HasDerivAt (h1D q lam γ s) (h1D' q lam γ s t) t ∧
    HasDerivAt (h1D' q lam γ s) (h1D'' q lam γ t) t ∧
    HasDerivAt (h1D'' q lam γ) (h1D''' q lam t) t := by
  have h1 : HasDerivAt (h1D q lam γ s) (h1D' q lam γ s t) t := by
    refine ((((((hasDerivAt_id t).sub_const s).pow 2).const_mul (γ / 2)).congr_deriv
      (by simp; ring)).add (((Real.hasDerivAt_rpow_const (p := q)
      (Or.inl ht.ne')).const_mul lam).congr_deriv (by ring))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu; simp [h1D_def, abs_of_pos hu]
  exact ⟨h1,
    ((((hasDerivAt_id t).sub_const s).const_mul γ).congr_deriv (by simp)).add
      (((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl ht.ne')).const_mul (lam * q)).congr_deriv
        (by rw [show q - 1 - 1 = q - 2 by ring]; ring)),
    (((Real.hasDerivAt_rpow_const (p := q - 2) (Or.inl ht.ne')).const_mul
      (lam * q * (q - 1))).const_add γ).congr_deriv
      (by rw [show q - 2 - 1 = q - 3 by ring]; ring)⟩

private lemma h1D_min_abs_ge {q lam γ s tBar : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hγ : 0 < γ)
    (hmin : IsMinOn (h1D q lam γ s) Set.univ tBar) (hne : tBar ≠ 0) :
    (γ⁻¹ * lam * q * (1 - q)) ^ (1 / (2 - q)) ≤ |tBar| := by
  have hpos_case : ∀ {s₀ t₀ : ℝ}, 0 < t₀ → IsMinOn (h1D q lam γ s₀) Set.univ t₀ →
      (γ⁻¹ * lam * q * (1 - q)) ^ (1 / (2 - q)) ≤ t₀ := by
    intro s₀ t₀ ht₀ hm₀
    have hd2 : 0 ≤ h1D'' q lam γ t₀ :=
      (deriv2_nonneg_of_isLocalMin ht₀ (lt_add_one t₀)
        (fun t ht ↦ ⟨(h1D_hasDerivAt_pos ht.1).1, (h1D_hasDerivAt_pos ht.1).2.1⟩)
        (h1D_hasDerivAt_pos (s := s₀) ht₀).2.2.continuousAt (hm₀.isLocalMin Filter.univ_mem)).2
    have hq_pos : 0 < q := hq.1; have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
    have hq2_pos : 0 < 2 - q := by linarith
    have ht₀_pow : 0 < t₀ ^ (2 - q) := Real.rpow_pos_of_pos ht₀ (2 - q)
    have hmul : lam * q * (1 - q) * (t₀ ^ (2 - q))⁻¹ ≤ γ := by
      rw [← show t₀ ^ (q - 2) = (t₀ ^ (2 - q))⁻¹ by rw [← Real.rpow_neg ht₀.le]; congr 1; ring]
      linarith
    have h1 : lam * q * (1 - q) ≤ γ * t₀ ^ (2 - q) := by
      rwa [← div_eq_mul_inv, div_le_iff₀ ht₀_pow] at hmul
    have hle_pow : γ⁻¹ * lam * q * (1 - q) ≤ t₀ ^ (2 - q) := by
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hγ).le
      rw [← mul_assoc γ⁻¹ γ, inv_mul_cancel₀ hγ.ne', one_mul] at h2
      simpa only [mul_assoc] using h2
    have hrpow := Real.rpow_le_rpow (by positivity) hle_pow (one_div_pos.2 hq2_pos).le
    rwa [← Real.rpow_mul ht₀.le, mul_one_div_cancel hq2_pos.ne', Real.rpow_one] at hrpow
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_of_neg hlt]
    exact hpos_case (s₀ := -s) (neg_pos.2 hlt) fun t _ ↦ by
      rw [Set.mem_ofPred_eq, ← h1D_neg q lam γ s (-tBar), neg_neg, ← h1D_neg q lam γ s t]
      exact hmin (Set.mem_univ (-t))
  · rw [abs_of_pos hgt]; exact hpos_case (s₀ := s) hgt hmin

/-- Existence of proximal points for $\lambda \| \cdot \|_q^q$ with $q \in (0, 1)$, $\lambda > 0$,
and $\mu > 0$. -/
theorem proxMap_lqQuasiNormPow_nonempty {n : ℕ} {q lam μ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (proxMap (fun z ↦ lam * lqQuasiNormPow q z) μ x).Nonempty := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    (2 * μ)⁻¹ * ‖z - x‖ ^ 2 + lam * lqQuasiNormPow q z
  have hcont : Continuous φ :=
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).add
      (continuous_const.mul (continuous_lqQuasiNormPow hq.1))
  let C0 : ℝ := lam * lqQuasiNormPow q x
  have hC0_nn : 0 ≤ C0 := mul_nonneg hlam.le (lqQuasiNormPow_nonneg q x)
  let R : ℝ := Real.sqrt (2 * μ * C0) + 1
  have hx_mem : x ∈ Metric.closedBall x R := Metric.mem_closedBall_self (by positivity)
  obtain ⟨yBar, _, hyBar_min⟩ :=
    (isCompact_closedBall x R).exists_isMinOn ⟨x, hx_mem⟩ hcont.continuousOn
  refine ⟨yBar, (mem_proxMap_iff hμ).2 fun z ↦ ?_⟩
  by_cases hz : z ∈ Metric.closedBall x R
  · exact hyBar_min hz
  · have hdist : R < ‖z - x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hrt : Real.sqrt (2 * μ * C0) < ‖z - x‖ := by dsimp [R] at hdist; linarith
    have hsq_lt : 2 * μ * C0 < ‖z - x‖ ^ 2 := by
      nlinarith [Real.sqrt_nonneg (2 * μ * C0), Real.sq_sqrt (by positivity : 0 ≤ 2 * μ * C0)]
    have hquad : C0 < (2 * μ)⁻¹ * ‖z - x‖ ^ 2 :=
      (by field_simp [hμ.ne'] : C0 = (2 * μ)⁻¹ * (2 * μ * C0)).trans_lt
        (mul_lt_mul_of_pos_left hsq_lt (by positivity))
    exact (hyBar_min hx_mem).trans ((by simp [φ, C0] : φ x = C0) ▸
      hquad.le.trans (le_add_of_nonneg_right (mul_nonneg hlam.le (lqQuasiNormPow_nonneg q z))))

/-- Entrywise lower bound on nonzero coordinates of proximal points of $\| \cdot \|_q^q$:
if $\overline{y} \in \mathrm{prox}_{\mu g}(y)$, then every nonzero coordinate satisfies
$(\mu q (1 - q))^{1/(2 - q)} \le |\overline{y}_i|$. -/
theorem prox_lqQuasiNormPow_minAbsNonzero_ge {n : ℕ} {q μ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hμ : 0 < μ) {y yBar : EuclideanSpace ℝ (Fin n)}
    (hy : yBar ∈ proxMap (lqQuasiNormPow q) μ y) :
    ∀ i : Fin n, yBar.ofLp i ≠ 0 → (μ * q * (1 - q)) ^ (1 / (2 - q)) ≤ |yBar.ofLp i| := by
  intro i hi
  have hy' : yBar ∈ proxMap (fun z ↦ (1 : ℝ) * lqQuasiNormPow q z) (μ⁻¹)⁻¹ y := by
    simpa [one_mul, inv_inv] using hy
  simpa [inv_inv, mul_one] using
    h1D_min_abs_ge hq one_pos (inv_pos.2 hμ) (mem_proxMap_coord_isMinOn (inv_pos.2 hμ) hy' i) hi

/-- Scaled entrywise lower bound on nonzero coordinates of proximal points of
$\lambda \| \cdot \|_q^q$: if $\overline{y} \in \mathrm{prox}_{\mu (\lambda g)}(y)$, then
every nonzero coordinate satisfies $(\mu \lambda q (1 - q))^{1/(2 - q)} \le |\overline{y}_i|$. -/
theorem prox_smul_lqQuasiNormPow_minAbsNonzero_ge {n : ℕ} {q lam μ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hμ : 0 < μ)
    {y yBar : EuclideanSpace ℝ (Fin n)}
    (hy : yBar ∈ proxMap (fun z ↦ lam * lqQuasiNormPow q z) μ y) :
    ∀ i : Fin n, yBar.ofLp i ≠ 0 →
      (μ * lam * q * (1 - q)) ^ (1 / (2 - q)) ≤ |yBar.ofLp i| :=
  prox_lqQuasiNormPow_minAbsNonzero_ge hq (mul_pos hμ hlam) ((proxMap_smul_iff hlam hμ).1 hy)

/-- Minimum-nonzero-entry lower bound for nonzero proximal points of $\lambda \| \cdot \|_q^q$:
if $\overline{y} \in \mathrm{prox}_{\mu (\lambda g)}(y)$ and $\overline{y} \ne 0$, then
$(\mu \lambda q (1 - q))^{1/(2 - q)} \le |\overline{y}|_{\min}$. -/
theorem prox_minAbsNonzero_ge {n : ℕ} {q lam μ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hμ : 0 < μ)
    {y yBar : EuclideanSpace ℝ (Fin n)}
    (hy : yBar ∈ proxMap (fun z ↦ lam * lqQuasiNormPow q z) μ y) (hne : yBar ≠ 0) :
    (μ * lam * q * (1 - q)) ^ (1 / (2 - q)) ≤ minAbsNonzero yBar :=
  (le_minAbsNonzero_iff hne).2 fun i hi ↦
    prox_smul_lqQuasiNormPow_minAbsNonzero_ge hq hlam hμ hy i (mem_support_iff.1 hi)

/-! ### Proximal-Gradient Backtracking and Stopping Criterion -/

private lemma proxMap_quad_ineq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {q lam μ : ℝ} (hμ : 0 < μ)
    {x xPlus : EuclideanSpace ℝ (Fin n)}
    (hx : xPlus ∈ proxMap (fun z ↦ lam * lqQuasiNormPow q z) μ⁻¹
      (x - μ⁻¹ • gradient (psi A f) x)) :
    ⟪gradient (psi A f) x, xPlus - x⟫ + (μ / 2) * ‖xPlus - x‖ ^ 2 +
      lam * lqQuasiNormPow q xPlus ≤ lam * lqQuasiNormPow q x := by
  have hmin := (mem_proxMap_iff (inv_pos.2 hμ)).1 hx x
  rw [show (2 * μ⁻¹)⁻¹ = μ / 2 by field_simp [hμ.ne']] at hmin
  have hsq1 : ‖xPlus - (x - μ⁻¹ • gradient (psi A f) x)‖ ^ 2 =
      ‖xPlus - x‖ ^ 2 + 2 * μ⁻¹ * ⟪gradient (psi A f) x, xPlus - x⟫ +
        ‖μ⁻¹ • gradient (psi A f) x‖ ^ 2 := by
    rw [show xPlus - (x - μ⁻¹ • gradient (psi A f) x) =
        (xPlus - x) + μ⁻¹ • gradient (psi A f) x by abel,
      norm_add_sq_real, real_inner_smul_right, real_inner_comm (xPlus - x)]; ring
  have hsq2 : ‖x - (x - μ⁻¹ • gradient (psi A f) x)‖ ^ 2 = ‖μ⁻¹ • gradient (psi A f) x‖ ^ 2 := by
    rw [show x - (x - μ⁻¹ • gradient (psi A f) x) = μ⁻¹ • gradient (psi A f) x by abel]
  have hcancel : (μ / 2) * (2 * μ⁻¹ * ⟪gradient (psi A f) x, xPlus - x⟫) =
      ⟪gradient (psi A f) x, xPlus - x⟫ := by field_simp [hμ.ne']
  rw [hsq1, hsq2, mul_add, mul_add, hcancel] at hmin; linarith

/-- Well-definedness of proximal-gradient backtracking: for $f \in C^2$, $q \in (0, 1)$,
$\lambda > 0$, $\widetilde{\tau} > 1$, $\widetilde{\alpha} > 0$, $\mu > 0$, and any $x$,
the backtracking line search terminates in finitely many steps, yielding `xPlus` and `muPlus`
satisfying `IsPGBacktrackingStep`. -/
theorem exists_pgBacktrackingStep {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {q lam tauTilde alphaTilde μ : ℝ}
    (hf : ContDiff ℝ 2 f) (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (htau : 1 < tauTilde) (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ xPlus muPlus, IsPGBacktrackingStep A f q lam tauTilde alphaTilde μ x xPlus muPlus := by
  classical
  have hmu_l_pos : ∀ l : ℕ, 0 < tauTilde ^ l * μ :=
    fun l ↦ mul_pos (pow_pos (zero_lt_one.trans htau) l) hμ
  have hmu_ge : ∀ l : ℕ, μ ≤ tauTilde ^ l * μ :=
    fun l ↦ le_mul_of_one_le_left hμ.le (one_le_pow₀ htau.le)
  choose xTrial hxTrial using fun l : ℕ ↦
    proxMap_lqQuasiNormPow_nonempty hq hlam (inv_pos.2 (hmu_l_pos l))
      (x - (tauTilde ^ l * μ)⁻¹ • gradient (psi A f) x)
  let Bnd : ℝ := max 1 ((‖gradient (psi A f) x‖ + lam * lqQuasiNormPow q x) / (μ / 2) + 1)
  let R : ℝ := ‖x‖ + Bnd
  have hx_ball : x ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hBnd1 : 1 ≤ Bnd := le_max_left _ _; dsimp [R]; linarith
  have hxTrial_ball : ∀ l : ℕ, xTrial l ∈ Metric.closedBall 0 R := fun l ↦ by
    have hineq := proxMap_quad_ineq (hmu_l_pos l) (hxTrial l)
    have h1 : (μ / 2) * ‖xTrial l - x‖ ^ 2 ≤ (tauTilde ^ l * μ / 2) * ‖xTrial l - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hmu_ge l) zero_le_two) (sq_nonneg _)
    have h2 : -‖gradient (psi A f) x‖ * ‖xTrial l - x‖ ≤ ⟪gradient (psi A f) x, xTrial l - x⟫ :=
      by linarith [neg_le_of_abs_le (abs_real_inner_le_norm (gradient (psi A f) x) (xTrial l - x))]
    have h3 : 0 ≤ lam * lqQuasiNormPow q (xTrial l) :=
      mul_nonneg hlam.le (lqQuasiNormPow_nonneg q (xTrial l))
    have hdiff_le : ‖xTrial l - x‖ ≤ Bnd := by
      by_contra hlt; push Not at hlt
      have hgt1 : 1 < ‖xTrial l - x‖ := (le_max_left _ _).trans_lt hlt
      have hgt2 : (‖gradient (psi A f) x‖ + lam * lqQuasiNormPow q x) / (μ / 2) + 1 <
          ‖xTrial l - x‖ := (le_max_right _ _).trans_lt hlt
      have hm1 : ‖gradient (psi A f) x‖ + lam * lqQuasiNormPow q x <
          (μ / 2) * ‖xTrial l - x‖ := by
        simpa only [mul_comm] using (div_lt_iff₀ (half_pos hμ)).1 (lt_trans (lt_add_one _) hgt2)
      have hm2 := le_mul_of_one_le_right (mul_nonneg hlam.le (lqQuasiNormPow_nonneg q x)) hgt1.le
      have hm3 : (‖gradient (psi A f) x‖ + lam * lqQuasiNormPow q x) * ‖xTrial l - x‖ <
          (μ / 2) * ‖xTrial l - x‖ ^ 2 := by
        rw [sq, ← mul_assoc]; exact mul_lt_mul_of_pos_right hm1 (zero_lt_one.trans hgt1)
      linarith only [hineq, h1, h2, h3, hm2, hm3,
        show (‖gradient (psi A f) x‖ + lam * lqQuasiNormPow q x) * ‖xTrial l - x‖ =
          ‖gradient (psi A f) x‖ * ‖xTrial l - x‖ + lam * lqQuasiNormPow q x * ‖xTrial l - x‖ by
          ring]
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_add_le (xTrial l - x) x
    rw [sub_add_cancel] at htri; dsimp [R]; linarith
  obtain ⟨Lx, hLx_pos, hLip⟩ :=
    exists_lipschitzOnWith_closedBall_of_contDiff (contDiff_gradient_psi hf) R
  obtain ⟨l₀, hl₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt htau).atTop_mul_const
    hμ).eventually_ge_atTop (Lx + alphaTilde) |>.exists
  have hgood_ex : ∃ l : ℕ, objective A f q lam (xTrial l) ≤
      objective A f q lam x - (alphaTilde / 2) * ‖xTrial l - x‖ ^ 2 := by
    refine ⟨l₀, ?_⟩
    have hdesc := psi_descent_lemma hf (convex_closedBall 0 R) hLx_pos.le hLip hx_ball
      (hxTrial_ball l₀)
    have hineq := proxMap_quad_ineq (hmu_l_pos l₀) (hxTrial l₀)
    have hstep : (Lx / 2) * ‖xTrial l₀ - x‖ ^ 2 ≤
        ((tauTilde ^ l₀ * μ - alphaTilde) / 2) * ‖xTrial l₀ - x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    rw [objective_def, objective_def]; linarith
  let l : ℕ := Nat.find hgood_ex
  refine ⟨xTrial l, tauTilde ^ l * μ, ?_⟩
  rw [isPGBacktrackingStep_def]
  refine ⟨l, rfl, hxTrial l, Nat.find_spec hgood_ex, fun hl_pos ↦ ?_⟩
  have hfail := Nat.find_min hgood_ex (Nat.sub_lt hl_pos zero_lt_one); push Not at hfail
  exact ⟨xTrial (l - 1), hxTrial (l - 1), hfail⟩

/-- Stopping criterion guarantee: if `[xBar, muBar]` is a proximal-gradient backtracking step
from `(x, μ)` with $\mu > 0$, $\widetilde{\tau} > 1$, and
$\overline{\mu} \|x - \overline{x}\|_\infty \le \epsilon$, then $x$ is an
$\epsilon$-approximate $L$-type stationary point. -/
theorem isEpsLStationary_of_pg_stopping {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {q lam tauTilde alphaTilde μ ε : ℝ}
    {x xBar : EuclideanSpace ℝ (Fin n)} {muBar : ℝ}
    (hstep : IsPGBacktrackingStep A f q lam tauTilde alphaTilde μ x xBar muBar)
    (hμ : 0 < μ) (htau : 1 < tauTilde)
    (hstop : muBar * ‖x.ofLp - xBar.ofLp‖ ≤ ε) :
    IsEpsLStationary A f q lam ε x := by
  rw [isPGBacktrackingStep_def] at hstep
  rcases hstep with ⟨l, rfl, hxBar, _, _⟩
  rw [isEpsLStationary_def]
  refine ⟨tauTilde ^ l * μ, mul_pos (pow_pos (zero_lt_one.trans htau) l) hμ, xBar, hxBar, ?_⟩
  rwa [norm_sub_rev] at hstop

/-! ### Sublevel Set Compactness and Step-Size Bound Constants -/

private lemma isClosed_sublevelSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {q lam : ℝ}
    (hf : ContDiff ℝ 2 f) (hq : 0 < q) (x0 : EuclideanSpace ℝ (Fin n)) :
    IsClosed (sublevelSet A f q lam x0) := by
  rw [show sublevelSet A f q lam x0 = {x | objective A f q lam x ≤ objective A f q lam x0} by
    ext x; exact mem_sublevelSet_iff]
  exact isClosed_le (continuous_objective hf hq lam) continuous_const

/-- Compactness of the sublevel set $\mathcal{L}_F(x^0)$. -/
theorem isCompact_sublevelSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {q lam : ℝ}
    (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (x0 : EuclideanSpace ℝ (Fin n)) :
    IsCompact (sublevelSet A f q lam x0) := by
  let M₀ : ℝ := (objective A f q lam x0 - cfVal f) / lam
  have hM₀_nn : 0 ≤ M₀ := div_nonneg (sub_nonneg.2 (cfVal_le_objective hbdd hlam.le x0)) hlam.le
  let B₀ : ℝ := Real.sqrt n * M₀ ^ (1 / q)
  have hsub : sublevelSet A f q lam x0 ⊆ Metric.closedBall 0 B₀ := fun x hx ↦ by
    have hle_obj := mem_sublevelSet_iff.1 hx; rw [objective_def, psi_def] at hle_obj
    have hcf := cfVal_le hbdd (Matrix.toEuclideanLin A x)
    have hqg : lqQuasiNormPow q x ≤ M₀ := by rw [le_div_iff₀ hlam, mul_comm]; linarith
    have hcoord : ∀ i : Fin n, |x.ofLp i| ≤ M₀ ^ (1 / q) := fun i ↦ by
      have hterm : |x.ofLp i| ^ q ≤ M₀ :=
        (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
          (Finset.mem_univ i)).trans ((lqQuasiNormPow_def q x).symm.trans_le hqg)
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) q)
        hterm (one_div_pos.2 hq.1).le
      rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.1.ne', Real.rpow_one] at hrp
    have hnorm_sq : ‖x‖ ^ 2 ≤ B₀ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 = ∑ i : Fin n, |x.ofLp i| ^ 2 := by simp [Real.norm_eq_abs]
        _ ≤ ∑ _i : Fin n, (M₀ ^ (1 / q)) ^ 2 := Finset.sum_le_sum fun i _ ↦
            sq_le_sq' (by linarith [abs_nonneg (x.ofLp i), Real.rpow_nonneg hM₀_nn (1 / q)])
              (hcoord i)
        _ = B₀ ^ 2 := by simp [B₀, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (abs_le_of_sq_le_sq' hnorm_sq
      (mul_nonneg (Real.sqrt_nonneg n) (Real.rpow_nonneg hM₀_nn (1 / q)))).2
  exact IsCompact.of_isClosed_subset (isCompact_closedBall 0 B₀)
    (isClosed_sublevelSet A f hf hq.1 x0) hsub

/-- Maximum gradient norm $\tau_0 := \sup_{x \in \mathcal{L}_F(x^0)} \|\nabla \psi(x)\|$. -/
noncomputable def tau0 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun x ↦ ‖gradient (psi A f) x‖) '' sublevelSet A f q lam x0)

/-- Definitional unfolding of `tau0`. -/
theorem tau0_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    tau0 A f q lam x0 =
      sSup ((fun x ↦ ‖gradient (psi A f) x‖) '' sublevelSet A f q lam x0) := by rfl

/-- Nonnegativity of `tau0`. -/
theorem tau0_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {q lam : ℝ}
    (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (x0 : EuclideanSpace ℝ (Fin n)) :
    0 ≤ tau0 A f q lam x0 :=
  (norm_nonneg _).trans (le_csSup ((isCompact_sublevelSet A f hf hbdd hq hlam x0).image
    (continuous_gradient_psi (A := A) hf).norm).bddAbove ⟨x0, mem_sublevelSet_iff.2 le_rfl, rfl⟩)

/-- Upper bound $\|\nabla \psi(x)\| \le \tau_0$ for all $x \in \mathcal{L}_F(x^0)$. -/
theorem norm_gradient_psi_le_tau0 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {q lam : ℝ}
    (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) {x0 x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sublevelSet A f q lam x0) : ‖gradient (psi A f) x‖ ≤ tau0 A f q lam x0 :=
  le_csSup ((isCompact_sublevelSet A f hf hbdd hq hlam x0).image
    (continuous_gradient_psi (A := A) hf).norm).bddAbove ⟨x, hx, rfl⟩

/-- Objective gap $\widetilde{c}_f := F(x^0) - c_f$. -/
noncomputable def cTildeF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) : ℝ :=
  objective A f q lam x0 - cfVal f

/-- Definitional unfolding of `cTildeF`. -/
theorem cTildeF_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    cTildeF A f q lam x0 = objective A f q lam x0 - cfVal f := by rfl

/-- Nonnegativity of `cTildeF`. -/
theorem cTildeF_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {q lam : ℝ}
    (hbdd : BddBelow (Set.range f)) (hlam : 0 ≤ lam) (x0 : EuclideanSpace ℝ (Fin n)) :
    0 ≤ cTildeF A f q lam x0 := sub_nonneg.2 (cfVal_le_objective hbdd hlam x0)

/-- Step-bound radius
$\overline{\tau} := \frac{\tau_0 + \sqrt{\tau_0^2 + 2\widetilde{c}_f \mu_{\min}}}{\mu_{\min}}$. -/
noncomputable def tauBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam muMin : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (tau0 A f q lam x0 +
    Real.sqrt (tau0 A f q lam x0 ^ 2 + 2 * cTildeF A f q lam x0 * muMin)) / muMin

/-- Definitional unfolding of `tauBar`. -/
theorem tauBar_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (q lam muMin : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    tauBar A f q lam muMin x0 =
      (tau0 A f q lam x0 +
        Real.sqrt (tau0 A f q lam x0 ^ 2 + 2 * cTildeF A f q lam x0 * muMin)) / muMin := by rfl

/-- Nonnegativity of `tauBar`. -/
theorem tauBar_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {q lam muMin : ℝ}
    (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hmu : 0 < muMin)
    (x0 : EuclideanSpace ℝ (Fin n)) : 0 ≤ tauBar A f q lam muMin x0 :=
  div_nonneg (add_nonneg (tau0_nonneg A f hf hbdd hq hlam x0) (Real.sqrt_nonneg _)) hmu.le

/-- Uniform upper bound
$\widetilde{L} := \max\{\mu_{\max} + 1, \widetilde{\tau}(2\widehat{L} + \widetilde{\alpha})\}$
on $\{\overline{\mu}_k\}$. -/
noncomputable def LTilde (tauTilde alphaTilde muMax LHat : ℝ) : ℝ :=
  max (muMax + 1) (tauTilde * (2 * LHat + alphaTilde))

/-- Definitional unfolding of `LTilde`. -/
theorem LTilde_def (tauTilde alphaTilde muMax LHat : ℝ) :
    LTilde tauTilde alphaTilde muMax LHat =
      max (muMax + 1) (tauTilde * (2 * LHat + alphaTilde)) := by rfl

private lemma le_tauBar_of_quad {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {q lam muMin : ℝ}
    (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hmu : 0 < muMin)
    {x0 : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hquad : (muMin / 2) * r ^ 2 ≤ tau0 A f q lam x0 * r + cTildeF A f q lam x0) :
    r ≤ tauBar A f q lam muMin x0 := by
  by_contra hlt; push Not at hlt
  let t0 := tau0 A f q lam x0; let c0 := cTildeF A f q lam x0
  have ht0 : 0 ≤ t0 := tau0_nonneg A f hf hbdd hq hlam x0
  have hc0 : 0 ≤ c0 := cTildeF_nonneg A f hbdd hlam.le x0
  have hdiff : Real.sqrt (t0 ^ 2 + 2 * c0 * muMin) < muMin * r - t0 := by
    have h1 : muMin * tauBar A f q lam muMin x0 - t0 = Real.sqrt (t0 ^ 2 + 2 * c0 * muMin) := by
      rw [tauBar_def]; field_simp [hmu.ne']; ring
    linarith [mul_lt_mul_of_pos_left hlt hmu]
  have hsq : t0 ^ 2 + 2 * c0 * muMin < (muMin * r - t0) ^ 2 := by
    have h1 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (t0 ^ 2 + 2 * c0 * muMin)]) hdiff
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hmul : 2 * muMin * c0 < 2 * muMin * ((muMin / 2) * r ^ 2 - t0 * r) := by linarith
  have hdiv := lt_of_mul_lt_mul_left hmul (by positivity : 0 ≤ 2 * muMin)
  dsimp [t0, c0] at hdiv; linarith

private lemma isClosed_setOf_clusterPt {α : Type*} [TopologicalSpace α] (F : Filter α) :
    IsClosed {x : α | ClusterPt x F} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ClusterPt, not_neBot,
    Filter.inf_eq_bot_iff] at hx
  rcases hx with ⟨U, hU, V, hV, hUV⟩
  obtain ⟨W, hWU, hWopen, hxW⟩ := mem_nhds_iff.1 hU
  refine Filter.mem_of_superset (hWopen.mem_nhds hxW) fun y hy ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ClusterPt, not_neBot, Filter.inf_eq_bot_iff]
  exact ⟨W, hWopen.mem_nhds hy, V, hV,
    Set.eq_empty_of_forall_notMem fun z ⟨hzW, hzV⟩ ↦ Set.notMem_empty z (hUV ▸ ⟨hWU hzW, hzV⟩)⟩

/-! ### Well-Definedness, Monotonicity, Compactness, and Step-Size Bound -/

section SeqWellDefinedness

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
  {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
  (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)

/-- Step 2 iterates and their PG candidates are nonzero: if $k \in \mathcal{K}_2$, then
$x^k \ne 0$ and $\overline{x}^k \ne 0$. -/
theorem HpgSRNSequence.x_ne_zero_of_mem_K2 {k : ℕ} (hk : k ∈ seq.K2) :
    seq.x k ≠ 0 ∧ seq.xBar k ≠ 0 := by
  rw [seq.mem_K2_iff, switchingCondition_def] at hk
  have hsupp := support_eq_of_signVec_eq hk.1
  have hiff : seq.x k = 0 ↔ seq.xBar k = 0 := by
    simp only [← not_iff_not, ← support_nonempty_iff, hsupp]
  exact ⟨fun h ↦ seq.hne k (h.trans (hiff.1 h).symm), fun h ↦ seq.hne k ((hiff.2 h).trans h.symm)⟩

private lemma inner_r_dSub_nonpos_of_mem_K2 {k : ℕ} (hk : k ∈ seq.K2) :
    ⟪seq.r k, seq.dSub k⟫ ≤ 0 := by
  have hsupp : (seq.supp k).Nonempty := support_nonempty_iff.2 (seq.x_ne_zero_of_mem_K2 hk).1
  have hd : seq.G k (seq.dSub k) = -seq.r k := seq.hd_eq k ((seq.mem_K2_iff).1 hk)
  have hinner : ⟪seq.r k, seq.dSub k⟫ = -⟪seq.G k (seq.dSub k), seq.dSub k⟫ := by
    rw [hd, inner_neg_left, neg_neg]
  have hminEig := le_minEig_regHessianSub A f q lam b₁ b₂ σ hsupp (seq.u k)
  have hquad := minEig_mul_norm_sq_le (seq.G k) (seq.dSub k)
  have hshift : 0 ≤ (b₁ - 1) * seq.zeta k + b₂ * ‖seq.r k‖ ^ σ := by
    have hz := zetaSub_nonneg A f q lam (seq.supp k) (seq.u k)
    have hb1 : 0 < b₁ - 1 := sub_pos.2 seq.hb₁
    have hrp : 0 ≤ ‖seq.r k‖ ^ σ := Real.rpow_nonneg (norm_nonneg _) σ
    nlinarith [seq.hb₂]
  linarith [le_trans (mul_nonneg hshift (sq_nonneg _))
    ((mul_le_mul_of_nonneg_right hminEig (sq_nonneg _)).trans hquad)]

/-- Monotonicity of the objective sequence $\{F(x^k)\}_{k \in \mathbb{N}}$. -/
theorem antitone_objective_seq (hq : q ∈ Set.Ioo 0 1) :
    Antitone (fun k ↦ objective A f q lam (seq.x k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hk : k ∈ seq.K2
  · have hsw := (seq.mem_K2_iff).1 hk
    have harm := seq.harmijo k hsw
    have hrhs : varrho * β ^ seq.mStep k * ⟪seq.r k, seq.dSub k⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg seq.hvarrho.1.le (pow_nonneg seq.hβ.1.le _))
        (inner_r_dSub_nonpos_of_mem_K2 seq hk)
    have heq_next : seq.x (k + 1) =
        embedSubspace (seq.supp k) (seq.u k + β ^ seq.mStep k • seq.dSub k) := by
      rw [seq.hstep2 k hsw, map_add, map_smul, embedSubspace_restrictSubspace_eq Subset.rfl,
        embedSubspace_restrictSubspace_eq (seq.hd_supp k hsw)]
    have heq_cur : seq.x k = embedSubspace (seq.supp k) (seq.u k) :=
      (embedSubspace_restrictSubspace_eq Subset.rfl).symm
    rw [heq_next, heq_cur, objective_embedSubspace A f hq.1, objective_embedSubspace A f hq.1]
    dsimp only at harm; linarith
  · have hk1 : ¬ SwitchingCondition q lam (seq.muBar k) (seq.x k) (seq.xBar k) := by
      simpa [HpgSRNSequence.mem_K2_iff] using hk
    have hpg := seq.hpg k; rw [isPGBacktrackingStep_def] at hpg
    rcases hpg with ⟨_, _, _, hdec, _⟩
    rw [seq.hstep1 k hk1]
    linarith [mul_nonneg (half_pos seq.halpha).le (sq_nonneg ‖seq.xBar k - seq.x k‖)]

/-- Convergence of the objective sequence $\{F(x^k)\}_{k \in \mathbb{N}}$. -/
theorem exists_tendsto_objective_seq (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    ∃ FStar : ℝ, Tendsto (fun k ↦ objective A f q lam (seq.x k)) atTop (𝓝 FStar) :=
  ⟨⨅ k, objective A f q lam (seq.x k), tendsto_atTop_ciInf (antitone_objective_seq seq hq)
    ⟨cfVal f, by rintro _ ⟨k, rfl⟩; exact cfVal_le_objective hbdd hlam.le (seq.x k)⟩⟩

/-- Containment $\{x^k\}_{k \in \mathbb{N}} \subseteq \mathcal{L}_F(x^0)$. -/
theorem mem_sublevelSet_x (hq : q ∈ Set.Ioo 0 1) (k : ℕ) :
    seq.x k ∈ sublevelSet A f q lam (seq.x 0) :=
  mem_sublevelSet_iff.2 (antitone_objective_seq seq hq (Nat.zero_le k))

/-- Containment $\{\overline{x}^k\}_{k \in \mathbb{N}} \subseteq \mathcal{L}_F(x^0)$. -/
theorem mem_sublevelSet_xBar (hq : q ∈ Set.Ioo 0 1) (k : ℕ) :
    seq.xBar k ∈ sublevelSet A f q lam (seq.x 0) := by
  have hpg := seq.hpg k; rw [isPGBacktrackingStep_def] at hpg
  rcases hpg with ⟨_, _, _, hdec, _⟩
  have hnn := mul_nonneg (half_pos seq.halpha).le (sq_nonneg ‖seq.xBar k - seq.x k‖)
  exact mem_sublevelSet_iff.2 ((by linarith : objective A f q lam (seq.xBar k) ≤
    objective A f q lam (seq.x k)).trans (mem_sublevelSet_iff.1 (mem_sublevelSet_x seq hq k)))

/-- Boundedness of the iterate sequence $\{x^k\}_{k \in \mathbb{N}}$. -/
theorem isBounded_x_seq (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) : Bornology.IsBounded (Set.range seq.x) :=
  (isCompact_sublevelSet A f hf hbdd hq hlam (seq.x 0)).isBounded.subset
    (Set.range_subset_iff.2 (mem_sublevelSet_x seq hq))

/-- Boundedness of the PG candidate sequence $\{\overline{x}^k\}_{k \in \mathbb{N}}$. -/
theorem isBounded_xBar_seq (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) : Bornology.IsBounded (Set.range seq.xBar) :=
  (isCompact_sublevelSet A f hf hbdd hq hlam (seq.x 0)).isBounded.subset
    (Set.range_subset_iff.2 (mem_sublevelSet_xBar seq hq))

/-- Nonemptiness of the cluster point set $\Omega(x^0)$. -/
theorem clusterSet_nonempty (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) : seq.clusterSet.Nonempty := by
  have hle : Filter.map seq.x atTop ≤ 𝓟 (sublevelSet A f q lam (seq.x 0)) :=
    le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall (mem_sublevelSet_x seq hq)))
  obtain ⟨xStar, _, hxStar⟩ :=
    (isCompact_sublevelSet A f hf hbdd hq hlam (seq.x 0)).exists_clusterPt hle
  exact ⟨xStar, (seq.mem_clusterSet_iff).2 hxStar⟩

/-- Compactness of the cluster point set $\Omega(x^0)$. -/
theorem isCompact_clusterSet (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) : IsCompact seq.clusterSet := by
  have hsub : seq.clusterSet ⊆ sublevelSet A f q lam (seq.x 0) := fun xStar hxStar ↦ by
    by_contra hnot
    exact ((seq.mem_clusterSet_iff).1 hxStar).ne (Filter.inf_eq_bot_iff.2 ⟨_,
      (isClosed_sublevelSet A f hf hq.1 (seq.x 0)).isOpen_compl.mem_nhds hnot, _,
      Filter.mem_map.2 (Filter.Eventually.of_forall (mem_sublevelSet_x seq hq)),
      Set.compl_inter_self _⟩)
  have hclosed : IsClosed seq.clusterSet := by
    rw [show seq.clusterSet = {xStar | ClusterPt xStar (Filter.map seq.x atTop)} by
      ext xStar; exact seq.mem_clusterSet_iff]
    exact isClosed_setOf_clusterPt _
  exact IsCompact.of_isClosed_subset (isCompact_sublevelSet A f hf hbdd hq hlam (seq.x 0))
    hclosed hsub

/-- Constancy of the objective $F$ on the cluster point set $\Omega(x^0)$. -/
theorem objective_eq_on_clusterSet (hf : ContDiff ℝ 2 f) (hq : q ∈ Set.Ioo 0 1) {FStar : ℝ}
    (hF : Tendsto (fun k ↦ objective A f q lam (seq.x k)) atTop (𝓝 FStar)) :
    ∀ xStar ∈ seq.clusterSet, objective A f q lam xStar = FStar := by
  intro xStar hxStar
  have hmap : ClusterPt (objective A f q lam xStar)
      (Filter.map (objective A f q lam) (Filter.map seq.x atTop)) :=
    ((seq.mem_clusterSet_iff).1 hxStar).map
      (continuous_objective hf hq.1 lam).continuousAt tendsto_map
  rw [Filter.map_map] at hmap
  exact tendsto_nhds_unique' (hmap.neBot.mono (inf_le_inf_left _ hF)) inf_le_left inf_le_right

/-- Existence of a positive Lipschitz constant $\widehat{L} > 0$ for $\nabla\psi$ on
$\mathcal{L}_F(x^0) + \overline{\tau}\mathbf{B}$. -/
theorem exists_lipschitzOn_gradient_psi (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    ∃ LHat > (0 : ℝ),
      LipschitzOnWith (Real.toNNReal LHat) (gradient (psi A f))
        (sublevelSet A f q lam (seq.x 0) +
          Metric.closedBall 0 (tauBar A f q lam muMin (seq.x 0))) := by
  have hS_comp := (isCompact_sublevelSet A f hf hbdd hq hlam (seq.x 0)).add
    (isCompact_closedBall 0 (tauBar A f q lam muMin (seq.x 0)))
  obtain ⟨R, hR⟩ := hS_comp.isBounded.subset_closedBall 0
  obtain ⟨LHat, hLHat_pos, hLip⟩ :=
    exists_lipschitzOnWith_closedBall_of_contDiff (contDiff_gradient_psi hf) R
  exact ⟨LHat, hLHat_pos, hLip.mono hR⟩

/-- Lower bound $\mu_{\min} \le \overline{\mu}_k$ for all $k \in \mathbb{N}$. -/
theorem muMin_le_muBar (k : ℕ) : muMin ≤ seq.muBar k := by
  have hpg := seq.hpg k; rw [isPGBacktrackingStep_def] at hpg
  rcases hpg with ⟨l, hmu_eq, _, _, _⟩
  rw [hmu_eq]
  exact (seq.hmu_mem k).1.trans (le_mul_of_one_le_left
    (seq.hmuMin.trans_le (seq.hmu_mem k).1).le (one_le_pow₀ seq.htau.le))

/-- Uniform strict upper bound $\overline{\mu}_k < \widetilde{L}$ for all $k \in \mathbb{N}$. -/
theorem muBar_lt_LTilde (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) {LHat : ℝ} (hLHat : 0 ≤ LHat)
    (hLip : LipschitzOnWith (Real.toNNReal LHat) (gradient (psi A f))
      (sublevelSet A f q lam (seq.x 0) +
        Metric.closedBall 0 (tauBar A f q lam muMin (seq.x 0)))) (k : ℕ) :
    seq.muBar k < LTilde tauTilde alphaTilde muMax LHat := by
  have hpg := seq.hpg k; rw [isPGBacktrackingStep_def] at hpg
  rcases hpg with ⟨l, hmu_eq, _, _, hmin_l⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · rw [hmu_eq, pow_zero, one_mul]
    exact ((seq.hmu_mem k).2.trans_lt (lt_add_one muMax)).trans_le (le_max_left _ _)
  · let muHat : ℝ := tauTilde ^ (l - 1) * seq.mu k
    have hmuHat_ge : muMin ≤ muHat := (seq.hmu_mem k).1.trans
      (le_mul_of_one_le_left (seq.hmuMin.trans_le (seq.hmu_mem k).1).le (one_le_pow₀ seq.htau.le))
    have hmuBar_eq : seq.muBar k = tauTilde * muHat := by
      rw [hmu_eq, show l = (l - 1) + 1 from (Nat.sub_add_cancel hl_pos).symm, pow_succ']; ring
    obtain ⟨xHat, hxHat_prox, hxHat_fail⟩ := hmin_l hl_pos
    have hineq := proxMap_quad_ineq (seq.hmuMin.trans_le hmuHat_ge) hxHat_prox
    have hxk_sub := mem_sublevelSet_x seq hq k
    have htau0 := norm_gradient_psi_le_tau0 hf hbdd hq hlam hxk_sub
    have hquad : (muMin / 2) * ‖xHat - seq.x k‖ ^ 2 ≤
        tau0 A f q lam (seq.x 0) * ‖xHat - seq.x k‖ + cTildeF A f q lam (seq.x 0) := by
      have h1 : (muMin / 2) * ‖xHat - seq.x k‖ ^ 2 ≤ (muHat / 2) * ‖xHat - seq.x k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmuHat_ge zero_le_two) (sq_nonneg _)
      have h2 : -⟪gradient (psi A f) (seq.x k), xHat - seq.x k⟫ ≤
          tau0 A f q lam (seq.x 0) * ‖xHat - seq.x k‖ := by
        linarith [neg_le_of_abs_le (abs_real_inner_le_norm (gradient (psi A f) (seq.x k))
          (xHat - seq.x k)), mul_le_mul_of_nonneg_right htau0 (norm_nonneg (xHat - seq.x k))]
      have hobj_le := mem_sublevelSet_iff.1 hxk_sub
      have hcf : cfVal f ≤ psi A f (seq.x k) := by rw [psi_def]; exact cfVal_le hbdd _
      have hg_nn := mul_nonneg hlam.le (lqQuasiNormPow_nonneg q xHat)
      rw [objective_def] at hobj_le; rw [cTildeF_def]; linarith
    have hdist_le := le_tauBar_of_quad hf hbdd hq hlam seq.hmuMin hquad
    obtain ⟨θ, hθ, hmvt⟩ := psi_mvt_gradient hf (seq.x k) xHat
    let ξ : EuclideanSpace ℝ (Fin n) := seq.x k + θ • (xHat - seq.x k)
    have hstrict : ((muHat - alphaTilde) / 2) * ‖xHat - seq.x k‖ ^ 2 <
        ⟪gradient (psi A f) ξ - gradient (psi A f) (seq.x k), xHat - seq.x k⟫ := by
      rw [inner_sub_left]; rw [objective_def, objective_def] at hxHat_fail
      dsimp [ξ] at hmvt ⊢; linarith
    have hx_memS : seq.x k ∈ sublevelSet A f q lam (seq.x 0) +
        Metric.closedBall 0 (tauBar A f q lam muMin (seq.x 0)) := by
      simpa only [add_zero] using Set.add_mem_add hxk_sub
        (@Metric.mem_closedBall_self _ _ (0 : EuclideanSpace ℝ (Fin n)) _
          (tauBar_nonneg A f hf hbdd hq hlam seq.hmuMin (seq.x 0)))
    have hξ_memS : ξ ∈ sublevelSet A f q lam (seq.x 0) +
        Metric.closedBall 0 (tauBar A f q lam muMin (seq.x 0)) := by
      refine Set.add_mem_add hxk_sub ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hθ.1.le]
      exact (mul_le_mul_of_nonneg_right hθ.2.le (norm_nonneg _)).trans (by linarith)
    have hlip_bound : ⟪gradient (psi A f) ξ - gradient (psi A f) (seq.x k), xHat - seq.x k⟫ ≤
        LHat * ‖xHat - seq.x k‖ ^ 2 := by
      have h1 := hLip.dist_le_mul ξ hξ_memS (seq.x k) hx_memS
      rw [dist_eq_norm, dist_eq_norm, show ξ - seq.x k = θ • (xHat - seq.x k) by dsimp [ξ]; abel,
        norm_smul, Real.norm_of_nonneg hθ.1.le, Real.coe_toNNReal LHat hLHat] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) hθ.2.le) hLHat)
      exact (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (by ring))
    have hmu_lt := lt_of_mul_lt_mul_right (hstrict.trans_le hlip_bound) (sq_nonneg _)
    have hmuBar_lt : seq.muBar k < tauTilde * (2 * LHat + alphaTilde) := by
      rw [hmuBar_eq]; exact mul_lt_mul_of_pos_left (by linarith) (zero_lt_one.trans seq.htau)
    exact hmuBar_lt.trans_le (le_max_right _ _)

end SeqWellDefinedness

/-! ### Uniform Second-Derivative Lower Bound -/

private lemma h1D_continuous {q lam γ s : ℝ} (hq : 0 < q) : Continuous (h1D q lam γ s) :=
  (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).add
    (continuous_const.mul ((Real.continuous_rpow_const hq.le).comp continuous_abs))

private lemma h1D_deriv1_continuousOn (q lam γ s : ℝ) : ContinuousOn (h1D' q lam γ s) (Ioi 0) :=
  fun _ ht ↦ (h1D_hasDerivAt_pos (s := s) ht).2.1.continuousAt.continuousWithinAt

private lemma h1D_deriv2_continuousOn (q lam γ : ℝ) : ContinuousOn (h1D'' q lam γ) (Ioi 0) :=
  fun _ ht ↦ (h1D_hasDerivAt_pos (s := 0) ht).2.2.continuousAt.continuousWithinAt

private lemma h1D_deriv3_ge {q lam M t : ℝ} (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (ht : t ∈ Ioc 0 M) :
    lam * q * (1 - q) * (2 - q) * M ^ (q - 3) ≤ h1D''' q lam t := by
  have hq_pos : 0 < q := hq.1; have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have h2q_pos : 0 < 2 - q := by linarith
  have hcoef : lam * q * (q - 1) * (q - 2) = lam * q * (1 - q) * (2 - q) := by ring
  change lam * q * (1 - q) * (2 - q) * M ^ (q - 3) ≤ lam * q * (q - 1) * (q - 2) * t ^ (q - 3)
  rw [hcoef]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht.1 ht.2 (by linarith))
    (by positivity)

private lemma h1D_deriv2_strictMonoOn {q lam : ℝ} (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (γ : ℝ) : StrictMonoOn (h1D'' q lam γ) (Ioi 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0) (h1D_deriv2_continuousOn q lam γ)
    (fun _ ht ↦ (h1D_hasDerivAt_pos (s := 0) (interior_subset ht)).2.2.hasDerivWithinAt)
    fun t ht ↦ by
      have hq_pos : 0 < q := hq.1; have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
      have h2q_pos : 0 < 2 - q := by linarith
      have htp : 0 < t ^ (q - 3) := Real.rpow_pos_of_pos (interior_subset ht) _
      have hcoef : lam * q * (q - 1) * (q - 2) = lam * q * (1 - q) * (2 - q) := by ring
      change 0 < lam * q * (q - 1) * (q - 2) * t ^ (q - 3)
      rw [hcoef]; positivity

private lemma h1D_pos_deriv2_pos_and_root {q lam upsilon M γ s tBar : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hups : 0 < upsilon)
    (hmin : IsMinOn (h1D q lam γ s) Set.univ tBar) (htBar : tBar ∈ Set.Icc upsilon M)
    (hlt : h1D'' q lam γ tBar < lam * q * (1 - q) * (2 - q) * M ^ (q - 3) * upsilon / 10) :
    let κ := lam * q * (1 - q) * (2 - q) * M ^ (q - 3)
    let ε := κ * upsilon / 10
    h1D' q lam γ s tBar = 0 ∧
      ∃ t₁ ∈ Ioo (tBar - upsilon / 10) tBar,
        h1D'' q lam γ t₁ = 0 ∧ -ε * (tBar - t₁) < h1D' q lam γ s t₁ ∧ h1D' q lam γ s t₁ < 0 := by
  intro κ ε
  have hq_pos : 0 < q := hq.1; have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have h2q_pos : 0 < 2 - q := by linarith
  have hM_pos : 0 < M := hups.trans_le (htBar.1.trans htBar.2)
  have hκ_pos : 0 < κ := by positivity
  have hϑ''_mono := h1D_deriv2_strictMonoOn hq hlam γ
  have htBar_pos : 0 < tBar := hups.trans_le htBar.1
  have hloc := deriv2_nonneg_of_isLocalMin htBar_pos (lt_add_one tBar)
    (fun t ht ↦ ⟨(h1D_hasDerivAt_pos ht.1).1, (h1D_hasDerivAt_pos ht.1).2.1⟩)
    (h1D_hasDerivAt_pos (s := s) htBar_pos).2.2.continuousAt (hmin.isLocalMin Filter.univ_mem)
  have h2_pos : 0 < h1D'' q lam γ tBar := by
    rcases eq_or_lt_of_le hloc.2 with heq0 | hgt0
    · exfalso
      have hϑ'_anti : StrictAntiOn (h1D' q lam γ s) (Ioc 0 tBar) :=
        strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 tBar)
          ((h1D_deriv1_continuousOn q lam γ s).mono Ioc_subset_Ioi_self)
          (fun t ht ↦ (h1D_hasDerivAt_pos (s := s) (interior_subset ht).1).2.1.hasDerivWithinAt)
          fun t ht ↦ by rw [interior_Ioc] at ht; rw [heq0]; exact hϑ''_mono ht.1 htBar_pos ht.2
      have hϑ_mono : StrictMonoOn (h1D q lam γ s) (Icc 0 tBar) :=
        strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 tBar)
          (h1D_continuous hq_pos).continuousOn
          (fun t ht ↦ (h1D_hasDerivAt_pos (s := s)
            (by rwa [interior_Icc] at ht : t ∈ Ioo 0 tBar).1).1.hasDerivWithinAt)
          fun t ht ↦ by
            rw [interior_Icc] at ht; rw [← hloc.1]
            exact hϑ'_anti (Ioo_subset_Ioc_self ht) (right_mem_Ioc.2 htBar_pos) ht.2
      have hmin0 : h1D q lam γ s tBar ≤ h1D q lam γ s 0 := hmin (Set.mem_univ 0)
      linarith [hϑ_mono (left_mem_Icc.2 htBar_pos.le) (right_mem_Icc.2 htBar_pos.le) htBar_pos]
    · exact hgt0
  let a₀ : ℝ := tBar - upsilon / 10
  have ha₀_pos : 0 < a₀ := by dsimp [a₀]; linarith [htBar.1]
  have ha₀_lt : a₀ < tBar := by dsimp [a₀]; linarith
  have ha₀_neg : h1D'' q lam γ a₀ < 0 := by
    have hsub : Icc a₀ tBar ⊆ Ioc 0 M := fun t ht ↦ ⟨ha₀_pos.trans_le ht.1, ht.2.trans htBar.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (h1D'' q lam γ) (h1D''' q lam) ha₀_lt
      ((h1D_deriv2_continuousOn q lam γ).mono fun t ht ↦ (hsub ht).1)
      fun t ht ↦ (h1D_hasDerivAt_pos (s := s) (hsub (Ioo_subset_Icc_self ht)).1).2.2
    have h1 := mul_le_mul_of_nonneg_right (h1D_deriv3_ge hq hlam (hsub (Ioo_subset_Icc_self hc)))
      (sub_pos.2 ha₀_lt).le
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 ha₀_lt.ne')] at h1
    have h2 : ε ≤ h1D'' q lam γ tBar - h1D'' q lam γ a₀ := by
      calc ε = lam * q * (1 - q) * (2 - q) * M ^ (q - 3) * (tBar - a₀) := by
              dsimp [a₀, κ, ε]; ring
        _ ≤ h1D'' q lam γ tBar - h1D'' q lam γ a₀ := h1
    have hlt' : h1D'' q lam γ tBar < ε := hlt
    linarith
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Ioo ha₀_lt.le
    ((h1D_deriv2_continuousOn q lam γ).mono fun t (ht : t ∈ Icc a₀ tBar) ↦
      ha₀_pos.trans_le ht.1) ⟨ha₀_neg, h2_pos⟩
  have ht₁_pos : 0 < t₁ := ha₀_pos.trans ht₁_mem.1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (h1D' q lam γ s) (h1D'' q lam γ) ht₁_mem.2
    ((h1D_deriv1_continuousOn q lam γ s).mono fun t (ht : t ∈ Icc t₁ tBar) ↦ ht₁_pos.trans_le ht.1)
    fun t ht ↦ (h1D_hasDerivAt_pos (s := s) (ht₁_pos.trans ht.1)).2.1
  have hhc_pos : 0 < h1D'' q lam γ c := ht₁_eq ▸ hϑ''_mono ht₁_pos (ht₁_pos.trans hc.1) hc.1
  have hhc_lt : h1D'' q lam γ c < ε := (hϑ''_mono (ht₁_pos.trans hc.1) htBar_pos hc.2).trans hlt
  have hval : h1D'' q lam γ c * (tBar - t₁) = -h1D' q lam γ s t₁ := by
    rw [hslope, hloc.1, zero_sub, div_mul_cancel₀ _ (sub_ne_zero.2 ht₁_mem.2.ne')]
  have hδ_pos : 0 < tBar - t₁ := sub_pos.2 ht₁_mem.2
  exact ⟨hloc.1, t₁, ht₁_mem, ht₁_eq, by constructor <;> nlinarith⟩

private lemma h1D_G1_antitoneOn {q lam M γ s t₁ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (ht₁_le_M : t₁ ≤ M)
    (ht₁_eq : h1D'' q lam γ t₁ = 0) :
    let κ := lam * q * (1 - q) * (2 - q) * M ^ (q - 3)
    AntitoneOn (fun τ ↦ h1D' q lam γ s τ - (κ / 2) * (τ - t₁) ^ 2) (Ioc 0 t₁) := by
  intro κ
  let G₁ : ℝ → ℝ := fun τ ↦ h1D' q lam γ s τ - (κ / 2) * (τ - t₁) ^ 2
  have hG₁_deriv : ∀ τ ∈ Ioi 0, HasDerivAt G₁ (h1D'' q lam γ τ - κ * (τ - t₁)) τ := fun τ hτ ↦ by
    have hp : HasDerivAt (fun τ ↦ (κ / 2) * (τ - t₁) ^ 2) (κ * (τ - t₁)) τ :=
      ((((hasDerivAt_id τ).sub_const t₁).pow 2).const_mul (κ / 2)).congr_deriv (by simp; ring)
    exact (h1D_hasDerivAt_pos (s := s) hτ).2.1.sub hp
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 t₁)
    (fun τ hτ ↦ (hG₁_deriv τ hτ.1).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hG₁_deriv τ (interior_subset hτ).1).hasDerivWithinAt) fun τ hτ ↦ ?_
  rw [interior_Ioc] at hτ
  have hsub : Icc τ t₁ ⊆ Ioc 0 M := fun x hx ↦ ⟨hτ.1.trans_le hx.1, hx.2.trans ht₁_le_M⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (h1D'' q lam γ) (h1D''' q lam) hτ.2
    ((h1D_deriv2_continuousOn q lam γ).mono fun x hx ↦ (hsub hx).1)
    fun x hx ↦ (h1D_hasDerivAt_pos (s := s) (hsub (Ioo_subset_Icc_self hx)).1).2.2
  have hmul := mul_le_mul_of_nonneg_right (h1D_deriv3_ge hq hlam (hsub (Ioo_subset_Icc_self hc)))
    (sub_pos.2 hτ.2).le
  rw [hslope, ht₁_eq, zero_sub, div_mul_cancel₀ _ (sub_ne_zero.2 hτ.2.ne')] at hmul
  linarith

private lemma h1D_pos_find_tTilde {q lam upsilon M γ s tBar t₁ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hups : 0 < upsilon)
    (htBar : tBar ∈ Set.Icc upsilon M) (ht₁_mem : t₁ ∈ Ioo (tBar - upsilon / 10) tBar)
    (ht₁_eq : h1D'' q lam γ t₁ = 0)
    (hϑ'_t₁ : -(lam * q * (1 - q) * (2 - q) * M ^ (q - 3) * upsilon / 10) * (tBar - t₁) <
      h1D' q lam γ s t₁ ∧ h1D' q lam γ s t₁ < 0) :
    ∃ tTilde ∈ Ioo ((7 / 10 : ℝ) * upsilon) t₁,
      h1D' q lam γ s tTilde = 0 ∧ tBar - tTilde < 3 * (upsilon / 10) := by
  have hq_pos : 0 < q := hq.1; have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have h2q_pos : 0 < 2 - q := by linarith
  have hM_pos : 0 < M := hups.trans_le (htBar.1.trans htBar.2)
  let κ := lam * q * (1 - q) * (2 - q) * M ^ (q - 3); let ε := κ * upsilon / 10
  have hκ_pos : 0 < κ := by positivity
  have hε_pos : 0 < ε := by positivity
  have hek : ε / κ = upsilon / 10 := by dsimp [ε]; field_simp [hκ_pos.ne']
  let δ := tBar - t₁
  have hδ_pos : 0 < δ := sub_pos.2 ht₁_mem.2
  have hδ_lt : δ < ε / κ := by dsimp [δ]; linarith [hek, ht₁_mem.1]
  have ht₁_pos : 0 < t₁ := by linarith [htBar.1, ht₁_mem.1]
  have hG₁_anti := h1D_G1_antitoneOn (γ := γ) (s := s) hq hlam (ht₁_mem.2.le.trans htBar.2) ht₁_eq
  let t₀ := t₁ - Real.sqrt (2 * ε * δ / κ)
  have hsqrt_lt : Real.sqrt (2 * ε * δ / κ) < 2 * (upsilon / 10) := by
    have hsq : 2 * ε * δ / κ < (2 * (upsilon / 10)) ^ 2 := by
      calc 2 * ε * δ / κ < 2 * ε * (ε / κ) / κ := by gcongr
        _ = 2 * (upsilon / 10) ^ 2 := by rw [← hek]; ring
        _ < (2 * (upsilon / 10)) ^ 2 := by
            have hsq_pos : 0 < (upsilon / 10) ^ 2 := by positivity
            linarith [show (2 * (upsilon / 10)) ^ 2 = 4 * (upsilon / 10) ^ 2 by ring]
    exact (Real.sqrt_lt' (by positivity)).2 hsq
  have ht₀_gt_7 : (7 / 10 : ℝ) * upsilon < t₀ := by dsimp [t₀]; linarith [htBar.1, ht₁_mem.1]
  have ht₀_pos : 0 < t₀ := lt_trans (by positivity) ht₀_gt_7
  have ht₀_lt : t₀ < t₁ := by
    dsimp [t₀]; linarith [Real.sqrt_pos.2 (by positivity : 0 < 2 * ε * δ / κ)]
  have hϑ'_t₀ : 0 < h1D' q lam γ s t₀ := by
    have hG := hG₁_anti ⟨ht₀_pos, ht₀_lt.le⟩ (right_mem_Ioc.2 ht₁_pos) ht₀_lt.le
    have hsq : (κ / 2) * (t₀ - t₁) ^ 2 = ε * δ := by
      rw [show t₀ - t₁ = -Real.sqrt (2 * ε * δ / κ) by dsimp [t₀]; ring, neg_sq,
        Real.sq_sqrt (by positivity)]; field_simp [hκ_pos.ne']
    have h1 : -ε * δ < h1D' q lam γ s t₁ := hϑ'_t₁.1
    dsimp only at hG; linarith
  obtain ⟨tTilde, htTilde_mem, htTilde_neg⟩ := intermediate_value_Ioo ht₀_lt.le
    ((h1D_deriv1_continuousOn q lam γ s).mono
      fun t (ht : t ∈ Icc t₀ t₁) ↦ ht₀_pos.trans_le ht.1).neg
    ⟨neg_lt_zero.2 hϑ'_t₀, neg_pos.2 hϑ'_t₁.2⟩
  refine ⟨tTilde, ⟨ht₀_gt_7.trans htTilde_mem.1, htTilde_mem.2⟩, neg_eq_zero.1 htTilde_neg, ?_⟩
  have hdiff : tBar - t₀ = δ + Real.sqrt (2 * ε * δ / κ) := by dsimp [δ, t₀]; ring
  linarith [htTilde_mem.1, hek]

private lemma h1D_pos_rise_and_contra {q lam upsilon M γ s tBar t₁ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hups : 0 < upsilon)
    (hmin : IsMinOn (h1D q lam γ s) Set.univ tBar) (htBar : tBar ∈ Set.Icc upsilon M)
    (ht₁_mem : t₁ ∈ Ioo (tBar - upsilon / 10) tBar) (ht₁_eq : h1D'' q lam γ t₁ = 0)
    (hϑ'_t₁ : -(lam * q * (1 - q) * (2 - q) * M ^ (q - 3) * upsilon / 10) * (tBar - t₁) <
      h1D' q lam γ s t₁ ∧ h1D' q lam γ s t₁ < 0) :
    False := by
  have hq_pos : 0 < q := hq.1; have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have h2q_pos : 0 < 2 - q := by linarith
  have hM_pos : 0 < M := hups.trans_le (htBar.1.trans htBar.2)
  let κ := lam * q * (1 - q) * (2 - q) * M ^ (q - 3); let ε := κ * upsilon / 10
  have hκ_pos : 0 < κ := by positivity
  have hε_pos : 0 < ε := by positivity
  let δ := tBar - t₁
  have hδ_pos : 0 < δ := sub_pos.2 ht₁_mem.2
  have hδ_lt : δ < upsilon / 10 := by dsimp [δ]; linarith [ht₁_mem.1]
  have ht₁_pos : 0 < t₁ := by linarith [htBar.1, ht₁_mem.1]
  obtain ⟨tTilde, htTilde_mem, htTilde_eq, hlen⟩ :=
    h1D_pos_find_tTilde hq hlam hups htBar ht₁_mem ht₁_eq hϑ'_t₁
  have htTilde_pos : 0 < tTilde := lt_trans (by positivity) htTilde_mem.1
  have htTilde_lt_tBar : tTilde < tBar := htTilde_mem.2.trans ht₁_mem.2
  have hϑ''_mono := h1D_deriv2_strictMonoOn hq hlam γ
  have hϑ'_lower : ∀ t ∈ Icc tTilde tBar, -ε * δ < h1D' q lam γ s t := fun t ht ↦ by
    have hge : h1D' q lam γ s t₁ ≤ h1D' q lam γ s t := by
      rcases le_or_gt t t₁ with htt₁ | ht₁t
      · exact (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc tTilde t₁)
          ((h1D_deriv1_continuousOn q lam γ s).mono fun x hx ↦ htTilde_pos.trans_le hx.1)
          (fun x hx ↦ (h1D_hasDerivAt_pos (s := s)
            (htTilde_pos.trans_le (interior_subset hx).1)).2.1.hasDerivWithinAt)
          fun x hx ↦ by
            rw [interior_Icc] at hx; rw [← ht₁_eq]
            exact (hϑ''_mono (htTilde_pos.trans hx.1) ht₁_pos hx.2).le)
          ⟨ht.1, htt₁⟩ (right_mem_Icc.2 htTilde_mem.2.le) htt₁
      · exact (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₁ tBar)
          ((h1D_deriv1_continuousOn q lam γ s).mono fun x hx ↦ ht₁_pos.trans_le hx.1)
          (fun x hx ↦ (h1D_hasDerivAt_pos (s := s)
            (ht₁_pos.trans_le (interior_subset hx).1)).2.1.hasDerivWithinAt)
          fun x hx ↦ by
            rw [interior_Icc] at hx; rw [← ht₁_eq]
            exact (hϑ''_mono ht₁_pos (ht₁_pos.trans hx.1) hx.1).le)
          (left_mem_Icc.2 ht₁_mem.2.le) ⟨ht₁t.le, ht.2⟩ ht₁t.le
    have h1 : -ε * δ < h1D' q lam γ s t₁ := hϑ'_t₁.1; linarith
  have hdrop : -(3 / 1000 : ℝ) * κ * upsilon ^ 3 < h1D q lam γ s tBar - h1D q lam γ s tTilde := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (h1D q lam γ s) (h1D' q lam γ s)
      htTilde_lt_tBar (h1D_continuous hq_pos).continuousOn
      fun t ht ↦ (h1D_hasDerivAt_pos (s := s) (htTilde_pos.trans ht.1)).1
    have hdiff1 := mul_lt_mul_of_pos_right (hϑ'_lower c (Ioo_subset_Icc_self hc))
      (sub_pos.2 htTilde_lt_tBar)
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 htTilde_lt_tBar.ne')] at hdiff1
    have hprod : ε * δ * (tBar - tTilde) < (3 / 1000 : ℝ) * κ * upsilon ^ 3 := by
      calc ε * δ * (tBar - tTilde) < ε * δ * (3 * (upsilon / 10)) :=
            mul_lt_mul_of_pos_left hlen (mul_pos hε_pos hδ_pos)
        _ < ε * (upsilon / 10) * (3 * (upsilon / 10)) := by gcongr
        _ = (3 / 1000 : ℝ) * κ * upsilon ^ 3 := by dsimp [ε]; ring
    linarith
  have hrise : (343 / 6000 : ℝ) * κ * upsilon ^ 3 < h1D q lam γ s tTilde - h1D q lam γ s 0 := by
    let P : ℝ → ℝ := fun t ↦ (κ / 6) * (t - t₁) ^ 3 - (κ / 2) * (tTilde - t₁) ^ 2 * t
    have hP_deriv : ∀ t : ℝ,
        HasDerivAt P ((κ / 2) * (t - t₁) ^ 2 - (κ / 2) * (tTilde - t₁) ^ 2) t := fun t ↦
      (((((hasDerivAt_id t).sub_const t₁).pow 3).const_mul (κ / 6)).congr_deriv (by simp; ring)).sub
        (((hasDerivAt_id t).const_mul ((κ / 2) * (tTilde - t₁) ^ 2)).congr_deriv (by simp))
    have hG₁_anti := h1D_G1_antitoneOn (γ := γ) (s := s) hq hlam (ht₁_mem.2.le.trans htBar.2) ht₁_eq
    have hG₃_mono : MonotoneOn (fun t ↦ h1D q lam γ s t - P t) (Icc 0 tTilde) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tTilde)
        ((h1D_continuous hq_pos).sub (by fun_prop)).continuousOn
        (fun t ht ↦ ((h1D_hasDerivAt_pos (s := s)
          (by rwa [interior_Icc] at ht : t ∈ Ioo 0 tTilde).1).1.sub (hP_deriv t)).hasDerivWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hG₁_le := hG₁_anti ⟨ht.1, (ht.2.trans htTilde_mem.2).le⟩
        ⟨htTilde_pos, htTilde_mem.2.le⟩ ht.2.le
      dsimp only at hG₁_le; rw [htTilde_eq] at hG₁_le; linarith
    have hle := hG₃_mono (left_mem_Icc.2 htTilde_pos.le) (right_mem_Icc.2 htTilde_pos.le)
      htTilde_pos.le
    have hP_diff : P tTilde - P 0 =
        (κ / 6) * tTilde ^ 3 + (κ / 2) * tTilde ^ 2 * (t₁ - tTilde) := by dsimp [P]; ring
    have hnn := mul_nonneg (mul_nonneg (half_pos hκ_pos).le (sq_nonneg tTilde))
      (sub_nonneg.2 htTilde_mem.2.le)
    have hpow_gt : (κ / 6) * ((7 / 10 : ℝ) * upsilon) ^ 3 < (κ / 6) * tTilde ^ 3 := by
      gcongr; exact htTilde_mem.1
    dsimp only at hle
    linarith [show (κ / 6) * ((7 / 10 : ℝ) * upsilon) ^ 3 = (343 / 6000 : ℝ) * κ * upsilon ^ 3 by
      ring]
  have hmin0 : h1D q lam γ s tBar ≤ h1D q lam γ s 0 := hmin (Set.mem_univ 0)
  have hsum_pos : (0 : ℝ) < (325 / 6000 : ℝ) * κ * upsilon ^ 3 := by positivity
  linarith [show (343 / 6000 : ℝ) * κ * upsilon ^ 3 - (3 / 1000 : ℝ) * κ * upsilon ^ 3 =
    (325 / 6000 : ℝ) * κ * upsilon ^ 3 by ring]

/-- Uniform lower bound on the second derivative of the 1D proximal subproblem at nonzero
global minimizers in $[\upsilon, M] \cup [-M, -\upsilon]$. -/
theorem exists_unif_second_deriv_lower_bound {q lam upsilon M : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hups : 0 < upsilon) (hM : upsilon < M) :
    ∃ varpi > (0 : ℝ), ∀ (γ : ℝ), 0 < γ → ∀ (s tBar : ℝ),
      IsMinOn (h1D q lam γ s) Set.univ tBar → |tBar| ∈ Set.Icc upsilon M →
      varpi ≤ γ + lam * q * (q - 1) * |tBar| ^ (q - 2) := by
  have hq_pos : 0 < q := hq.1; have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have h2q_pos : 0 < 2 - q := by linarith
  have hM_pos : 0 < M := hups.trans hM
  let varpi := lam * q * (1 - q) * (2 - q) * M ^ (q - 3) * upsilon / 10
  have hpos : ∀ {s tBar γ : ℝ}, IsMinOn (h1D q lam γ s) Set.univ tBar →
      tBar ∈ Set.Icc upsilon M → varpi ≤ h1D'' q lam γ tBar := by
    intro s tBar γ hmin htBar
    by_contra hlt; push Not at hlt
    obtain ⟨_, t₁, ht₁_mem, ht₁_eq, hϑ'_t₁⟩ :=
      h1D_pos_deriv2_pos_and_root hq hlam hups hmin htBar hlt
    exact h1D_pos_rise_and_contra hq hlam hups hmin htBar ht₁_mem ht₁_eq hϑ'_t₁
  refine ⟨varpi, by positivity, fun γ _ s tBar hmin htBar ↦ ?_⟩
  rcases le_total 0 tBar with ht_nn | ht_np
  · rw [abs_of_nonneg ht_nn] at htBar ⊢; exact hpos hmin htBar
  · rw [abs_of_nonpos ht_np] at htBar ⊢
    have hmin_neg : IsMinOn (h1D q lam γ (-s)) Set.univ (-tBar) := fun t _ ↦ by
      rw [Set.mem_ofPred_eq, ← h1D_neg q lam γ s (-tBar), neg_neg, ← h1D_neg q lam γ s t]
      exact hmin (Set.mem_univ (-t))
    exact hpos hmin_neg htBar

/-! ### Lower Bounds on Nonzero Coordinates, Switching Criterion, and Gap Bound -/

/-- Uniform coordinate threshold $\nu := (\widetilde{L}^{-1} \lambda q (1 - q))^{1/(2 - q)}$. -/
noncomputable def nu (q lam LTildeVal : ℝ) : ℝ :=
  (LTildeVal⁻¹ * lam * q * (1 - q)) ^ (1 / (2 - q))

/-- Definitional unfolding of `nu`. -/
theorem nu_def (q lam LTildeVal : ℝ) :
    nu q lam LTildeVal = (LTildeVal⁻¹ * lam * q * (1 - q)) ^ (1 / (2 - q)) := by rfl

/-- Positivity of `nu`. -/
theorem nu_pos {q lam LTildeVal : ℝ} (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hLT : 0 < LTildeVal) : 0 < nu q lam LTildeVal := by
  have hq_pos : 0 < q := hq.1; have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  rw [nu_def]; exact Real.rpow_pos_of_pos (by positivity) _

private lemma rpow_q_sub_two_nu {q lam LTildeVal : ℝ} (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hLT : 0 < LTildeVal) :
    lam * q * (1 - q) * nu q lam LTildeVal ^ (q - 2) = LTildeVal := by
  have hq_pos : 0 < q := hq.1; have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have h2q_pos : 0 < 2 - q := by linarith
  rw [nu_def, ← Real.rpow_mul (by positivity),
    show (1 / (2 - q)) * (q - 2) = -1 by field_simp [h2q_pos.ne']; ring, Real.rpow_neg_one]
  field_simp [hLT.ne', hlam.ne', hq_pos.ne', h1q_pos.ne']

private lemma sum_Ico_sub_succ {g : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (g k - g (k + 1)) = g a - g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

section SeqSwitching

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
  {q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂ : ℝ}
  (seq : HpgSRNSequence A f q lam tauTilde alphaTilde muMin muMax σ varrho β b₁ b₂)

/-- Strict coordinate lower bound $\nu < |\overline{x}_i^k|$ for all
$i \in \mathrm{supp}(\overline{x}^k)$. -/
theorem nu_lt_abs_xBar {LTildeVal : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hLT : ∀ k, seq.muBar k < LTildeVal) (k : ℕ) :
    ∀ i ∈ support (seq.xBar k), nu q lam LTildeVal < |(seq.xBar k).ofLp i| := by
  intro i hi
  have hq_pos : 0 < q := hq.1; have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have h2q_pos : 0 < 2 - q := by linarith
  have hmu_pos : 0 < seq.muBar k := seq.hmuMin.trans_le (muMin_le_muBar seq k)
  have hLT_pos : 0 < LTildeVal := hmu_pos.trans (hLT k)
  have hpg := seq.hpg k; rw [isPGBacktrackingStep_def] at hpg
  rcases hpg with ⟨_, _, hxBar, _, _⟩
  have hge := prox_smul_lqQuasiNormPow_minAbsNonzero_ge hq hlam (inv_pos.2 hmu_pos) hxBar i
    (mem_support_iff.1 hi)
  have hinv_lt := inv_strictAnti₀ hmu_pos (hLT k)
  have hbase_lt : LTildeVal⁻¹ * lam * q * (1 - q) < (seq.muBar k)⁻¹ * lam * q * (1 - q) := by
    gcongr
  exact (Real.rpow_lt_rpow (by positivity) hbase_lt (one_div_pos.2 h2q_pos)).trans_le hge

/-- Strict lower bound $\nu < |\overline{x}^k|_{\min}$ when $\overline{x}^k \ne 0$. -/
theorem nu_lt_minAbsNonzero_xBar {LTildeVal : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hLT : ∀ k, seq.muBar k < LTildeVal)
    {k : ℕ} (hne : seq.xBar k ≠ 0) : nu q lam LTildeVal < minAbsNonzero (seq.xBar k) :=
  (lt_minAbsNonzero_iff hne).2 (nu_lt_abs_xBar seq hq hlam hLT k)

/-- Strict lower bound $\nu < |x^k|_{\min}$ for all $k \in \mathcal{K}_2$. -/
theorem nu_lt_minAbsNonzero_x_of_mem_K2 {LTildeVal : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hLT : ∀ k, seq.muBar k < LTildeVal)
    {k : ℕ} (hk : k ∈ seq.K2) : nu q lam LTildeVal < minAbsNonzero (seq.x k) := by
  have hq_pos : 0 < q := hq.1; have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have hne := seq.x_ne_zero_of_mem_K2 hk
  have hLT_pos : 0 < LTildeVal := (seq.hmuMin.trans_le (muMin_le_muBar seq k)).trans (hLT k)
  have hnu_pos : 0 < nu q lam LTildeVal := nu_pos hq hlam hLT_pos
  have hxBar_gt := nu_lt_minAbsNonzero_xBar seq hq hlam hLT hne.2
  rw [seq.mem_K2_iff, switchingCondition_def] at hk
  have hsw := hk.2
  have hnu_eq := rpow_q_sub_two_nu hq hlam hLT_pos
  have hpow_xBar := Real.rpow_lt_rpow_of_neg hnu_pos hxBar_gt (by linarith [hq.2] : q - 2 < 0)
  have hlt1 : lam * q * (1 - q) * minAbsNonzero (seq.xBar k) ^ (q - 2) < LTildeVal :=
    (by gcongr : lam * q * (1 - q) * minAbsNonzero (seq.xBar k) ^ (q - 2) <
      lam * q * (1 - q) * nu q lam LTildeVal ^ (q - 2)).trans_eq hnu_eq
  have hlt2 : lam * q * (1 - q) * minAbsNonzero (seq.x k) ^ (q - 2) < LTildeVal := by
    rw [show q - 1 = -(1 - q) by ring] at hsw; linarith [hLT k]
  rw [← hnu_eq] at hlt2
  have hpow_lt := lt_of_mul_lt_mul_left hlt2 (by positivity : 0 ≤ lam * q * (1 - q))
  by_contra hle; push Not at hle
  linarith [Real.rpow_le_rpow_of_nonpos (minAbsNonzero_pos hne.1) hle
    (by linarith [hq.2] : q - 2 ≤ 0)]

/-- Uniform lower bound $\varpi > 0$ on $\overline{\omega}_k$ and on each active coordinate
second derivative of $h_{\overline{\mu}_k, y_i^k}$. -/
theorem exists_varpi_le_omegaBar {LTildeVal : ℝ}
    (hbdd : BddBelow (Set.range f)) (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam)
    (hLT : ∀ k, seq.muBar k < LTildeVal) :
    let M := ((objective A f q lam (seq.x 0) - cfVal f) / lam) ^ (1 / q)
    nu q lam LTildeVal < M ∧
      ∃ varpi > (0 : ℝ),
        (∀ k, seq.xBar k ≠ 0 → varpi ≤ seq.omegaBar k) ∧
        (∀ k, ∀ i ∈ support (seq.xBar k),
          varpi ≤ seq.muBar k + lam * q * (q - 1) * |(seq.xBar k).ofLp i| ^ (q - 2)) := by
  intro M
  have hLT_pos : 0 < LTildeVal := (seq.hmuMin.trans_le (muMin_le_muBar seq 0)).trans (hLT 0)
  have hnu_pos : 0 < nu q lam LTildeVal := nu_pos hq hlam hLT_pos
  have hex_xBar : ∃ k₀ : ℕ, seq.xBar k₀ ≠ 0 := by
    by_cases h0 : seq.xBar 0 = 0
    · exact ⟨1, fun h1 ↦ seq.hne 1 (((seq.hstep1 0 fun hsw ↦
        (seq.x_ne_zero_of_mem_K2 ((seq.mem_K2_iff).2 hsw)).2 h0).trans h0).trans h1.symm)⟩
    · exact ⟨0, h0⟩
  have hcoord_le_M : ∀ k, ∀ i ∈ support (seq.xBar k), |(seq.xBar k).ofLp i| ≤ M := fun k i _ ↦ by
    have hsub := mem_sublevelSet_iff.1 (mem_sublevelSet_xBar seq hq k)
    rw [objective_def, psi_def] at hsub
    have hcf := cfVal_le hbdd (Matrix.toEuclideanLin A (seq.xBar k))
    have hpow_le : |(seq.xBar k).ofLp i| ^ q ≤ (objective A f q lam (seq.x 0) - cfVal f) / lam := by
      have hterm := (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
        (Finset.mem_univ i)).trans_eq (lqQuasiNormPow_def q (seq.xBar k)).symm
      rw [le_div_iff₀ hlam]; nlinarith [hlam.le]
    have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) q) hpow_le
      (one_div_pos.2 hq.1).le
    rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.1.ne', Real.rpow_one] at hrp
  have hnu_lt_M : nu q lam LTildeVal < M := by
    obtain ⟨k₀, hk₀⟩ := hex_xBar; obtain ⟨i, hi⟩ := support_nonempty_iff.2 hk₀
    exact (nu_lt_abs_xBar seq hq hlam hLT k₀ i hi).trans_le (hcoord_le_M k₀ i hi)
  obtain ⟨varpi, hvarpi_pos, hvarpi_bd⟩ :=
    exists_unif_second_deriv_lower_bound hq hlam hnu_pos hnu_lt_M
  have hcoord_varpi : ∀ k, ∀ i ∈ support (seq.xBar k),
      varpi ≤ seq.muBar k + lam * q * (q - 1) * |(seq.xBar k).ofLp i| ^ (q - 2) := fun k i hi ↦ by
    have hmu_pos : 0 < seq.muBar k := seq.hmuMin.trans_le (muMin_le_muBar seq k)
    have hpg := seq.hpg k; rw [isPGBacktrackingStep_def] at hpg
    rcases hpg with ⟨_, _, hxBar, _, _⟩
    exact hvarpi_bd (seq.muBar k) hmu_pos _ ((seq.xBar k).ofLp i)
      (mem_proxMap_coord_isMinOn hmu_pos hxBar i)
      ⟨(nu_lt_abs_xBar seq hq hlam hLT k i hi).le, hcoord_le_M k i hi⟩
  refine ⟨hnu_lt_M, varpi, hvarpi_pos, fun k hne ↦ ?_, hcoord_varpi⟩
  obtain ⟨i, hi, heq⟩ := exists_eq_minAbsNonzero hne
  exact (hcoord_varpi k i hi).trans_eq (by rw [heq])

/-- Sufficient condition for the switching criterion to hold. -/
theorem switchingCondition_of_small_step {LTildeVal varpi : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) (hLT : ∀ k, seq.muBar k < LTildeVal)
    (hvarpi_pos : 0 < varpi) (hvarpi : ∀ k, seq.xBar k ≠ 0 → varpi ≤ seq.omegaBar k)
    {k : ℕ}
    (hxk : ∀ i ∈ support (seq.x k), nu q lam LTildeVal / 2 < |(seq.x k).ofLp i|)
    (hstep : ‖seq.x k - seq.xBar k‖ ≤ min (nu q lam LTildeVal / 3)
      (2 ^ (q - 3) * varpi /
        (2 * lam * q * (1 - q) * (2 - q) * nu q lam LTildeVal ^ (q - 3)))) :
    k ∈ seq.K2 := by
  have hq_pos : 0 < q := hq.1; have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have h2q_pos : 0 < 2 - q := by linarith
  have hLT_pos : 0 < LTildeVal := (seq.hmuMin.trans_le (muMin_le_muBar seq k)).trans (hLT k)
  have hnu_pos : 0 < nu q lam LTildeVal := nu_pos hq hlam hLT_pos
  have hsign : signVec (seq.x k) = signVec (seq.xBar k) := by
    ext i; simp only [signVec_apply]
    have hdiff : |(seq.x k).ofLp i - (seq.xBar k).ofLp i| ≤ nu q lam LTildeVal / 3 := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (seq.x k - seq.xBar k) i).trans (hstep.trans (min_le_left _ _))
    by_cases hxi0 : (seq.x k).ofLp i = 0 <;> by_cases hxBi0 : (seq.xBar k).ofLp i = 0
    · simp [hxi0, hxBi0]
    · rw [hxi0, zero_sub, abs_neg] at hdiff
      linarith [nu_lt_abs_xBar seq hq hlam hLT k i (mem_support_iff.2 hxBi0)]
    · rw [hxBi0, sub_zero] at hdiff; linarith [hxk i (mem_support_iff.2 hxi0)]
    · have h1 := hxk i (mem_support_iff.2 hxi0)
      have h2 := nu_lt_abs_xBar seq hq hlam hLT k i (mem_support_iff.2 hxBi0)
      rcases lt_or_gt_of_ne hxi0 with hx_lt | hx_gt <;>
        rcases lt_or_gt_of_ne hxBi0 with hxB_lt | hxB_gt
      · rw [Real.sign_of_neg hx_lt, Real.sign_of_neg hxB_lt]
      · rw [abs_of_neg hx_lt] at h1; rw [abs_of_pos hxB_gt] at h2; linarith [(abs_le.1 hdiff).1]
      · rw [abs_of_pos hx_gt] at h1; rw [abs_of_neg hxB_lt] at h2; linarith [(abs_le.1 hdiff).2]
      · rw [Real.sign_of_pos hx_gt, Real.sign_of_pos hxB_gt]
  have hsupp_eq := support_eq_of_signVec_eq hsign
  have hiff : seq.x k = 0 ↔ seq.xBar k = 0 := by
    simp only [← not_iff_not, ← support_nonempty_iff, hsupp_eq]
  have hxk_ne : seq.x k ≠ 0 := fun h ↦ seq.hne k (h.trans (hiff.1 h).symm)
  have hxBark_ne : seq.xBar k ≠ 0 := fun h ↦ seq.hne k ((hiff.2 h).trans h.symm)
  let a := minAbsNonzero (seq.x k); let b := minAbsNonzero (seq.xBar k)
  have ha_gt : nu q lam LTildeVal / 2 < a := (lt_minAbsNonzero_iff hxk_ne).2 hxk
  have hb_gt : nu q lam LTildeVal < b := nu_lt_minAbsNonzero_xBar seq hq hlam hLT hxBark_ne
  have ha_pos : 0 < a := (half_pos hnu_pos).trans ha_gt
  have hmin_diff : b - a ≤ ‖seq.x k - seq.xBar k‖ := by
    obtain ⟨i, hi, hai⟩ := exists_eq_minAbsNonzero hxk_ne
    have hb_le : b ≤ |(seq.xBar k).ofLp i| := minAbsNonzero_le (hsupp_eq ▸ hi)
    have hc : |(seq.x k).ofLp i - (seq.xBar k).ofLp i| ≤ ‖seq.x k - seq.xBar k‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (seq.x k - seq.xBar k) i
    have htri := abs_sub_abs_le_abs_sub ((seq.xBar k).ofLp i) ((seq.x k).ofLp i)
    rw [abs_sub_comm] at htri; linarith
  have hpow_diff : a ^ (q - 2) - b ^ (q - 2) ≤ varpi / (2 * lam * q * (1 - q)) := by
    rcases le_or_gt b a with hba | hab
    · exact (sub_nonpos.2 (Real.rpow_le_rpow_of_nonpos (hnu_pos.trans hb_gt) hba
        (by linarith [hq.2]))).trans (by positivity)
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (q - 2))
        (fun t ↦ (q - 2) * t ^ (q - 3)) hab
        (fun t ht ↦ (Real.continuousAt_rpow_const _ _
          (Or.inl (ha_pos.trans_le ht.1).ne')).continuousWithinAt)
        fun t ht ↦ (Real.hasDerivAt_rpow_const (p := q - 2)
          (Or.inl (ha_pos.trans ht.1).ne')).congr_deriv
          (by rw [show q - 2 - 1 = q - 3 by ring])
      have heq_diff : a ^ (q - 2) - b ^ (q - 2) = (2 - q) * c ^ (q - 3) * (b - a) := by
        have h1 : b ^ (q - 2) - a ^ (q - 2) = (q - 2) * c ^ (q - 3) * (b - a) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
        linarith
      have hc_pow : c ^ (q - 3) ≤ (nu q lam LTildeVal / 2) ^ (q - 3) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hnu_pos) (ha_gt.trans hc.1).le (by linarith [hq.2])
      have hhalf_eq : (nu q lam LTildeVal / 2) ^ (q - 3) =
          (2 ^ (q - 3))⁻¹ * nu q lam LTildeVal ^ (q - 3) := by
        rw [div_eq_mul_inv, Real.mul_rpow hnu_pos.le (by positivity),
          Real.inv_rpow (by positivity), mul_comm]
      have hba_le := hmin_diff.trans (hstep.trans (min_le_right _ _))
      have h2q3_pos : 0 < (2 : ℝ) ^ (q - 3) := by positivity
      have hnu_q3_pos : 0 < nu q lam LTildeVal ^ (q - 3) := by positivity
      rw [heq_diff]
      calc (2 - q) * c ^ (q - 3) * (b - a)
          ≤ (2 - q) * ((2 ^ (q - 3))⁻¹ * nu q lam LTildeVal ^ (q - 3)) *
              (2 ^ (q - 3) * varpi /
                (2 * lam * q * (1 - q) * (2 - q) * nu q lam LTildeVal ^ (q - 3))) := by
            rw [← hhalf_eq]; gcongr
        _ = varpi / (2 * lam * q * (1 - q)) := by
            field_simp [h2q3_pos.ne', hnu_q3_pos.ne', hlam.ne', hq_pos.ne',
              h1q_pos.ne', h2q_pos.ne']
  rw [seq.mem_K2_iff, switchingCondition_def]
  refine ⟨hsign, ?_⟩
  have homega : varpi ≤ seq.muBar k + lam * q * (q - 1) * b ^ (q - 2) := hvarpi k hxBark_ne
  have h1 := mul_le_mul_of_nonneg_left hpow_diff (by positivity : 0 ≤ lam * q * (1 - q))
  have h2 : lam * q * (1 - q) * (varpi / (2 * lam * q * (1 - q))) = varpi / 2 := by
    field_simp [hlam.ne', hq_pos.ne', h1q_pos.ne']
  change (1 / 2 : ℝ) * (seq.muBar k + lam * q * (q - 1) * b ^ (q - 2)) ≤
    seq.muBar k + lam * q * (q - 1) * a ^ (q - 2)
  rw [show q - 1 = -(1 - q) by ring] at homega ⊢; linarith

/-- Uniform gap bound for Step 2 indices in $\mathcal{K}_2$. -/
theorem exists_gap_bound_K2 (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) :
    ∃ kBar : ℕ, ∀ k₁ k₂ : ℕ, k₁ + kBar < k₂ → ∃ k ∈ Set.Icc k₁ k₂, k ∈ seq.K2 := by
  obtain ⟨LHat, hLHat_pos, hLip⟩ := exists_lipschitzOn_gradient_psi seq hf hbdd hq hlam
  let LT := LTilde tauTilde alphaTilde muMax LHat
  have hLT : ∀ k, seq.muBar k < LT :=
    fun k ↦ muBar_lt_LTilde seq hf hbdd hq hlam hLHat_pos.le hLip k
  have hLT_pos : 0 < LT := (seq.hmuMin.trans_le (muMin_le_muBar seq 0)).trans (hLT 0)
  have hnu_pos : 0 < nu q lam LT := nu_pos hq hlam hLT_pos
  obtain ⟨_, varpi, hvarpi_pos, hvarpi, _⟩ := exists_varpi_le_omegaBar seq hbdd hq hlam hLT
  have hq_pos : 0 < q := hq.1; have h1q_pos : 0 < 1 - q := sub_pos.2 hq.2
  have h2q_pos : 0 < 2 - q := by linarith
  let δ : ℝ := min (nu q lam LT / 3)
    (2 ^ (q - 3) * varpi / (2 * lam * q * (1 - q) * (2 - q) * nu q lam LT ^ (q - 3)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨kBar, hkBar⟩ := exists_nat_ge (2 * (objective A f q lam (seq.x 0) - cfVal f) /
    (alphaTilde * δ ^ 2))
  refine ⟨kBar, fun k₁ k₂ hk₁₂ ↦ ?_⟩
  by_contra hnone; push Not at hnone
  have hdec_each : ∀ k ∈ Finset.Ico (k₁ + 1) (k₂ + 1),
      (alphaTilde / 2) * δ ^ 2 ≤
        objective A f q lam (seq.x k) - objective A f q lam (seq.x (k + 1)) := fun k hk ↦ by
    have hk_mem : k ∈ Set.Icc k₁ k₂ :=
      ⟨by linarith [(Finset.mem_Ico.1 hk).1], Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hk).2⟩
    have hkm_mem : k - 1 ∈ Set.Icc k₁ k₂ :=
      ⟨Nat.le_sub_of_add_le (Finset.mem_Ico.1 hk).1, (Nat.sub_le k 1).trans hk_mem.2⟩
    have hkm_notK2 : ¬ SwitchingCondition q lam (seq.muBar (k - 1))
        (seq.x (k - 1)) (seq.xBar (k - 1)) := by
      simpa [HpgSRNSequence.mem_K2_iff] using hnone (k - 1) hkm_mem
    have hxk_eq : seq.x k = seq.xBar (k - 1) := by
      have hsucc : (k - 1) + 1 = k := Nat.sub_add_cancel (by linarith [(Finset.mem_Ico.1 hk).1])
      simpa [hsucc] using seq.hstep1 (k - 1) hkm_notK2
    have hδ_lt : δ < ‖seq.xBar k - seq.x k‖ := by
      rw [norm_sub_rev]; by_contra hle; push Not at hle
      exact hnone k hk_mem (switchingCondition_of_small_step seq hq hlam hLT hvarpi_pos hvarpi
        (fun i hi ↦ by
          rw [hxk_eq] at hi ⊢
          exact (half_lt_self hnu_pos).trans (nu_lt_abs_xBar seq hq hlam hLT (k - 1) i hi)) hle)
    have hk_notK2 : ¬ SwitchingCondition q lam (seq.muBar k) (seq.x k) (seq.xBar k) := by
      simpa [HpgSRNSequence.mem_K2_iff] using hnone k hk_mem
    have hpg := seq.hpg k; rw [isPGBacktrackingStep_def] at hpg
    rcases hpg with ⟨_, _, _, hdec, _⟩
    have hmul : (alphaTilde / 2) * δ ^ 2 ≤ (alphaTilde / 2) * ‖seq.xBar k - seq.x k‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_lt_sq' (by linarith) hδ_lt).le (half_pos seq.halpha).le
    rw [seq.hstep1 k hk_notK2]; linarith
  have hsum_le : ((k₂ - k₁ : ℕ) : ℝ) * ((alphaTilde / 2) * δ ^ 2) ≤
      objective A f q lam (seq.x 0) - cfVal f := by
    calc ((k₂ - k₁ : ℕ) : ℝ) * ((alphaTilde / 2) * δ ^ 2)
        = ∑ _k ∈ Finset.Ico (k₁ + 1) (k₂ + 1), ((alphaTilde / 2) * δ ^ 2) := by
          rw [Finset.sum_const, Nat.card_Ico, show k₂ + 1 - (k₁ + 1) = k₂ - k₁ by omega,
            nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico (k₁ + 1) (k₂ + 1),
            (objective A f q lam (seq.x k) - objective A f q lam (seq.x (k + 1))) :=
          Finset.sum_le_sum hdec_each
      _ = objective A f q lam (seq.x (k₁ + 1)) - objective A f q lam (seq.x (k₂ + 1)) :=
          sum_Ico_sub_succ (by omega)
      _ ≤ objective A f q lam (seq.x 0) - cfVal f := by
          linarith [mem_sublevelSet_iff.1 (mem_sublevelSet_x seq hq (k₁ + 1)),
            cfVal_le_objective (A := A) (f := f) (q := q) (lam := lam)
              hbdd hlam.le (seq.x (k₂ + 1))]
  have hkBar_lt : (kBar : ℝ) < ((k₂ - k₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : kBar < k₂ - k₁)
  linarith [(div_lt_iff₀ (mul_pos seq.halpha (sq_pos_of_pos hδ_pos))).1
    (hkBar.trans_lt hkBar_lt)]

/-- Infinitude of the Step 2 index set $\mathcal{K}_2$. -/
theorem infinite_K2 (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hq : q ∈ Set.Ioo 0 1) (hlam : 0 < lam) : seq.K2.Infinite := by
  obtain ⟨kBar, hkBar⟩ := exists_gap_bound_K2 seq hf hbdd hq hlam
  rw [Set.infinite_iff_exists_gt]; intro a
  obtain ⟨k, hk_Icc, hk_K2⟩ := hkBar (a + 1) (a + 1 + kBar + 1) (by omega)
  exact ⟨k, hk_K2, by linarith [hk_Icc.1]⟩

end SeqSwitching

end Papers.arxiv_2203_02957
