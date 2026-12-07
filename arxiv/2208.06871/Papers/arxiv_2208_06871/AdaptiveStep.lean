module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinedu Izuchukwu, Simeon Reich, Yekini
   Shehu, Adeolu Taiwo, "Strong Convergence of Forward–Reflected–Backward Splitting Methods for
   Solving Monotone Inclusions with Applications to Image Restoration and Optimal Control",
   arXiv:2208.06871v1, https://arxiv.org/abs/2208.06871, DOI:
   https://doi.org/10.1007/s10915-023-02132-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Perturbation

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Self-Adaptive Step Sizes and One-Step Forward-Reflected-Backward Estimates

Operator preliminaries, Hilbert-space norm identities, self-adaptive step-size analysis, viscosity
target fixed points, and shared one-step forward-reflected-backward (FRB) variational estimates
under standard Lean axioms for the monotone inclusion problem $0 \in (S + T)(w)$ studied in
Izuchukwu, Reich, Shehu, and Taiwo (`arXiv:2208.06871v1`,
`IRST.tex`):

1. **Operator preliminaries, norm identities, sum maximality, and viscosity projections**:
   single-valuedness and everywhere-definedness of the resolvent $J_{\bar{\delta}}^S$ and
   forward-backward operator $J_{\bar{\delta}}^S(I - \bar{\delta} T)$, polarization and affine
   combination norm-square identities, maximal monotonicity of $S + T$ for maximally monotone $S$
   and Lipschitz monotone $T$, metric projection onto $\mathrm{zer}(S + T)$, and Banach contraction
   fixed-point existence and uniqueness for $P_{\mathrm{zer}(S + T)} \circ U$
   (`viscosityFixedPoint`).
2. **Self-adaptive step-size update and asymptotic convergence**:
   the Lipschitz-free step-size update `adaptiveFRBStepUpdate`, one-step growth and local
   Lipschitz-type bounds, uniform positive lower and summable-perturbation upper bounds, convergence
   $\delta_n \to \bar{\delta} \in [\min\{\bar{r} L^{-1}, \delta_1\}, \delta_1 + \sum_{n=1}^\infty
   c_n]$, and ratio convergence $\delta_{n-1} / \delta_n \to 1$.
3. **Shared one-step FRB graph certificate, norm-square bound, extrapolation identities, and
   weak-cluster upper bound**:
   graph membership in $(S + T)(w_{\mathrm{next}})$ for weak-strong demiclosedness, the unified
   one-step norm-square inequality toward solutions $\widehat{w} \in \mathrm{zer}(S + T)$,
   anchored/viscosity convex-combination and inertial extrapolation norm identities, and weak
   cluster-point inner-product control along asymptotically regular subsequences.

## Main declarations

- Section 2 preliminaries & viscosity target fixed point:
  `Papers.arxiv_2208_06871.existsUnique_mem_resolvent_iff`,
  `Papers.arxiv_2208_06871.existsUnique_forwardBackward_step`,
  `Papers.arxiv_2208_06871.two_mul_inner_eq_norm_sq_sub_and_add`,
  `Papers.arxiv_2208_06871.norm_smul_add_one_sub_smul_sq`,
  `Papers.arxiv_2208_06871.isMaximalMonotone_opAdd_ofFun`,
  `Papers.arxiv_2208_06871.nearestPointProj_zeroSet_opAdd_mem`,
  `Papers.arxiv_2208_06871.inner_sub_nearestPointProj_zeroSet_opAdd_nonpos`,
  `Papers.arxiv_2208_06871.contractingWith_nearestPointProj_zeroSet_opAdd_comp`,
  `Papers.arxiv_2208_06871.existsUnique_fixedPt_nearestPointProj_zeroSet_opAdd_comp`,
  `Papers.arxiv_2208_06871.viscosityFixedPoint`,
  `Papers.arxiv_2208_06871.viscosityFixedPoint_spec`,
  `Papers.arxiv_2208_06871.viscosityFixedPoint_mem_zeroSet`,
  `Papers.arxiv_2208_06871.eq_viscosityFixedPoint_iff`,
  `Papers.arxiv_2208_06871.inner_sub_viscosityFixedPoint_nonpos`,
  `Papers.arxiv_2208_06871.viscosityFixedPoint_const`.
- Self-adaptive step-size rule & convergence:
  `Papers.arxiv_2208_06871.adaptiveFRBStepUpdate`,
  `Papers.arxiv_2208_06871.adaptiveFRBStepUpdate_def`,
  `Papers.arxiv_2208_06871.adaptiveFRBStepUpdate_of_ne`,
  `Papers.arxiv_2208_06871.adaptiveFRBStepUpdate_of_eq`,
  `Papers.arxiv_2208_06871.adaptiveFRBStep_le_add`,
  `Papers.arxiv_2208_06871.adaptiveFRBStep_mul_norm_sub_le`,
  `Papers.arxiv_2208_06871.adaptiveFRBStep_mul_norm_sub_pred_le`,
  `Papers.arxiv_2208_06871.min_le_adaptiveFRBStep`,
  `Papers.arxiv_2208_06871.adaptiveFRBStep_pos`,
  `Papers.arxiv_2208_06871.adaptiveFRBStep_le_add_tsum`,
  `Papers.arxiv_2208_06871.exists_tendsto_adaptiveFRBStep`,
  `Papers.arxiv_2208_06871.tendsto_div_adaptiveFRBStep_one`.
- Shared one-step FRB certificate, inequality, extrapolation identities & weak-cluster bound:
  `Papers.arxiv_2208_06871.frb_step_mem_opAdd`,
  `Papers.arxiv_2208_06871.frb_one_step_norm_sq_le`,
  `Papers.arxiv_2208_06871.norm_combo_sub_sq_sub_norm_combo_sub_sq`,
  `Papers.arxiv_2208_06871.norm_inertial_sub_sq`,
  `Papers.arxiv_2208_06871.norm_sub_inertial_sq_ge`,
  `Papers.arxiv_2208_06871.eventually_two_mul_inner_succ_le`,
  `Papers.arxiv_2208_06871.eventually_two_mul_inner_viscosityFixedPoint_succ_le`.

## Source correspondence

Anchored to `IRST.tex` (`arXiv:2208.06871v1`):
- Section 2 (`IRST.tex:151-156`, resolvent and forward-backward single-valuedness):
  `existsUnique_mem_resolvent_iff`, `existsUnique_forwardBackward_step`.
- Lemma 2.1 (`IRST.tex:159-164`, parts (i) and (ii)):
  `two_mul_inner_eq_norm_sq_sub_and_add`, `norm_smul_add_one_sub_smul_sq`.
- Lemma 2.3 (`IRST.tex:170-172`) and Section 5 viscosity projection (`IRST.tex:615-630, 685-688`):
  `isMaximalMonotone_opAdd_ofFun`, `nearestPointProj_zeroSet_opAdd_mem`,
  `inner_sub_nearestPointProj_zeroSet_opAdd_nonpos`,
  `contractingWith_nearestPointProj_zeroSet_opAdd_comp`,
  `existsUnique_fixedPt_nearestPointProj_zeroSet_opAdd_comp`, `viscosityFixedPoint`,
  `viscosityFixedPoint_spec`, `viscosityFixedPoint_mem_zeroSet`, `eq_viscosityFixedPoint_iff`,
  `inner_sub_viscosityFixedPoint_nonpos`, `viscosityFixedPoint_const`.
- Eq. (3.2) (`IRST.tex:205-210`) and Remark 3.3 (`IRST.tex:218-221`):
  `adaptiveFRBStepUpdate`, `adaptiveFRBStepUpdate_def`, `adaptiveFRBStepUpdate_of_ne`,
  `adaptiveFRBStepUpdate_of_eq`, `adaptiveFRBStep_le_add`, `adaptiveFRBStep_mul_norm_sub_le`,
  `adaptiveFRBStep_mul_norm_sub_pred_le`, `min_le_adaptiveFRBStep`, `adaptiveFRBStep_pos`,
  `adaptiveFRBStep_le_add_tsum`, `exists_tendsto_adaptiveFRBStep`,
  `tendsto_div_adaptiveFRBStep_one`.
- Section 3 one-step inclusion & inner-product bounds (`IRST.tex:231-253, 371-377`, Eqs. (3.4)-(3.7)
  and Eq. (3.24)):
  `frb_step_mem_opAdd`, `frb_one_step_norm_sq_le`, `eventually_two_mul_inner_succ_le`,
  `eventually_two_mul_inner_viscosityFixedPoint_succ_le`.
- Affine-combination and inertial extrapolation identities (`IRST.tex:272-275, 435-445, 651-658`,
  Eqs. (3.11), (4.2)-(4.3), and (5.4)):
  `norm_combo_sub_sq_sub_norm_combo_sub_sq`, `norm_inertial_sub_sq`, `norm_sub_inertial_sq_ge`.
-/

public section

namespace Papers.arxiv_2208_06871

open Filter Finset MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### Operator Preliminaries, Norm Identities, and Viscosity Projections -/

section InnerProductIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Polarization identities in a real inner product space: for all $\widehat{a}, \widehat{b} \in H$,
$2 \langle \widehat{a}, \widehat{b} \rangle = \|\widehat{a}\|^2 + \|\widehat{b}\|^2 -
\|\widehat{a} - \widehat{b}\|^2 = \|\widehat{a} + \widehat{b}\|^2 - \|\widehat{a}\|^2 -
\|\widehat{b}\|^2$. -/
theorem two_mul_inner_eq_norm_sq_sub_and_add (aHat bHat : H) :
    2 * ⟪aHat, bHat⟫_ℝ = ‖aHat‖ ^ 2 + ‖bHat‖ ^ 2 - ‖aHat - bHat‖ ^ 2 ∧
      2 * ⟪aHat, bHat⟫_ℝ = ‖aHat + bHat‖ ^ 2 - ‖aHat‖ ^ 2 - ‖bHat‖ ^ 2 :=
  ⟨by linarith [norm_sub_sq_real aHat bHat], by linarith [norm_add_sq_real aHat bHat]⟩

/-- Affine combination norm-square identity in a real inner product space: for all
$\widehat{a}, \widehat{b} \in H$ and $\bar{r} \in \mathbb{R}$,
$\|\bar{r} \widehat{a} + (1 - \bar{r}) \widehat{b}\|^2 = \bar{r} \|\widehat{a}\|^2 +
(1 - \bar{r}) \|\widehat{b}\|^2 - \bar{r}(1 - \bar{r}) \|\widehat{a} - \widehat{b}\|^2$. -/
theorem norm_smul_add_one_sub_smul_sq (aHat bHat : H) (rBar : ℝ) :
    ‖rBar • aHat + (1 - rBar) • bHat‖ ^ 2 =
      rBar * ‖aHat‖ ^ 2 + (1 - rBar) * ‖bHat‖ ^ 2 - rBar * (1 - rBar) * ‖aHat - bHat‖ ^ 2 := by
  have h := norm_one_sub_smul_add_smul_sq rBar bHat aHat
  rw [add_comm ((1 - rBar) • bHat), norm_sub_rev bHat aHat] at h
  linarith

end InnerProductIdentities

section HilbertPreliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sub_mem_opSmul_iff_eq_resolvent {S : H → Set H} (hS : IsMaximalMonotone S)
    {δBar : ℝ} (hδ : 0 < δBar) {a x : H} :
    a - x ∈ opSmul δBar S x ↔ x = resolvent S δBar a := by
  rw [hS.eq_resolvent_iff_mem hδ, mem_opSmul_iff]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ by rw [← heq, inv_smul_smul₀ hδ.ne']; exact hu,
    fun hmem ↦ ⟨δBar⁻¹ • (a - x), hmem, smul_inv_smul₀ hδ.ne' (a - x)⟩⟩

/-- Single-valuedness and everywhere-definedness of the resolvent $J_{\bar{\delta}}^S$: if $S$ is
maximally monotone on a real Hilbert space and $\bar{\delta} > 0$, then for every $a \in H$ there
exists a unique $x \in H$ satisfying $a - x \in \bar{\delta} S(x)$, characterized by
$x = J_{\bar{\delta}}^S(a)$. -/
theorem existsUnique_mem_resolvent_iff {S : H → Set H} (hS : IsMaximalMonotone S)
    {δBar : ℝ} (hδ : 0 < δBar) (a : H) :
    (∃! x : H, a - x ∈ opSmul δBar S x) ∧
      ∀ x : H, a - x ∈ opSmul δBar S x ↔ x = resolvent S δBar a := by
  have hiff : ∀ x : H, a - x ∈ opSmul δBar S x ↔ x = resolvent S δBar a :=
    fun _ ↦ sub_mem_opSmul_iff_eq_resolvent hS hδ
  exact ⟨⟨resolvent S δBar a, (hiff _).mpr rfl, fun _ hx ↦ (hiff _).mp hx⟩, hiff⟩

/-- Single-valuedness and everywhere-definedness of the forward-backward operator
$J_{\bar{\delta}}^S(I - \bar{\delta} T)$: if $S$ is maximally monotone on a real Hilbert space,
$T : H \to H$ is single-valued, and $\bar{\delta} > 0$, then for every $a \in H$ there exists a
unique $x \in H$ satisfying $(a - \bar{\delta} T(a)) - x \in \bar{\delta} S(x)$, characterized by
$x = J_{\bar{\delta}}^S(a - \bar{\delta} T(a))$. -/
theorem existsUnique_forwardBackward_step {S : H → Set H} (hS : IsMaximalMonotone S)
    (T : H → H) {δBar : ℝ} (hδ : 0 < δBar) (a : H) :
    (∃! x : H, (a - δBar • T a) - x ∈ opSmul δBar S x) ∧
      ∀ x : H, (a - δBar • T a) - x ∈ opSmul δBar S x ↔
        x = resolvent S δBar (a - δBar • T a) :=
  existsUnique_mem_resolvent_iff hS hδ (a - δBar • T a)

/-- If $S : H \to \mathcal{P}(H)$ is maximally monotone on a real Hilbert space and $T : H \to H$
is monotone and $L$-Lipschitz continuous, then $S + T$ is maximally monotone. -/
theorem isMaximalMonotone_opAdd_ofFun {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) (hT_lip : LipschitzWith L T) :
    IsMaximalMonotone (opAdd S (ofFun T)) :=
  hS.add_ofFun_of_lipschitzWith hT_mono hT_lip

/-- When $S$ is maximally monotone, $T$ is monotone and $L$-Lipschitz continuous, and
$\mathrm{zer}(S + T)$ is nonempty, the metric projection $P_{\mathrm{zer}(S + T)}(u)$ belongs to
$\mathrm{zer}(S + T)$ for every $u \in H$. -/
theorem nearestPointProj_zeroSet_opAdd_mem {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty) (u : H) :
    Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) u ∈ zeroSet (opAdd S (ofFun T)) :=
  (isMaximalMonotone_opAdd_ofFun hS hT_mono hT_lip).nearestPointProj_zeroSet_mem hsol u

/-- Variational inequality for the metric projection onto $\mathrm{zer}(S + T)$: when $S$ is
maximally monotone, $T$ is monotone and $L$-Lipschitz continuous, and $\mathrm{zer}(S + T)$ is
nonempty, $\langle u - P_{\mathrm{zer}(S + T)}(u), q - P_{\mathrm{zer}(S + T)}(u) \rangle \le 0$
for every $u \in H$ and $q \in \mathrm{zer}(S + T)$. -/
theorem inner_sub_nearestPointProj_zeroSet_opAdd_nonpos {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty) (u : H) {q : H}
    (hq : q ∈ zeroSet (opAdd S (ofFun T))) :
    ⟪u - Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) u,
      q - Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) u⟫_ℝ ≤ 0 := by
  have hmax := isMaximalMonotone_opAdd_ofFun hS hT_mono hT_lip
  exact (VariationalAnalysis.mem_convexNormalCone_iff.mp
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hsol hmax.isClosed_zeroSet hmax.convex_zeroSet u)).2 q hq

/-- Composing the metric projection onto $\mathrm{zer}(S + T)$ with a $\bar{\kappa}$-contraction
$U : H \to H$ yields a $\bar{\kappa}$-contraction $P_{\mathrm{zer}(S + T)} \circ U$. -/
theorem contractingWith_nearestPointProj_zeroSet_opAdd_comp {S : H → Set H} {T : H → H}
    {L : ℝ≥0} (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T)
    (hT_lip : LipschitzWith L T) (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {U : H → H} {κBar : ℝ≥0} (hU : ContractingWith κBar U) :
    ContractingWith κBar (fun w ↦ Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) (U w)) := by
  have hmax := isMaximalMonotone_opAdd_ofFun hS hT_mono hT_lip
  let C : Set H := zeroSet (opAdd S (ofFun T))
  have hres_eq : resolvent (VariationalAnalysis.convexNormalCone C) 1 =
      Metric.nearestPointProj C :=
    funext fun y ↦ resolvent_convexNormalCone_eq_nearestPointProj
      hsol hmax.isClosed_zeroSet hmax.convex_zeroSet zero_lt_one y
  have hP_lip : LipschitzWith 1 (Metric.nearestPointProj C) := by
    rw [← hres_eq]
    exact ((isMaximalMonotone_convexNormalCone
      hsol hmax.isClosed_zeroSet hmax.convex_zeroSet).isFirmlyNonexpansive_resolvent
      zero_lt_one).lipschitzWith_one
  have hcomp := hP_lip.comp hU.2
  rw [one_mul] at hcomp
  exact ⟨hU.1, hcomp⟩

/-- Existence and uniqueness of the viscosity target fixed point $\widehat{w} \in H$ satisfying
$P_{\mathrm{zer}(S + T)}(U(\widehat{w})) = \widehat{w}$ for a $\bar{\kappa}$-contraction
$U : H \to H$. -/
theorem existsUnique_fixedPt_nearestPointProj_zeroSet_opAdd_comp {S : H → Set H} {T : H → H}
    {L : ℝ≥0} (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T)
    (hT_lip : LipschitzWith L T) (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {U : H → H} {κBar : ℝ≥0} (hU : ContractingWith κBar U) :
    ∃! wHat : H, Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) (U wHat) = wHat := by
  have hc := contractingWith_nearestPointProj_zeroSet_opAdd_comp hS hT_mono hT_lip hsol hU
  exact ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt, fun _ hy ↦ hc.fixedPoint_unique hy⟩

end HilbertPreliminaries

section ViscosityTargetDef

variable {H : Type*} [NormedAddCommGroup H]

/-- The viscosity target fixed point $\widehat{w} = P_{\mathrm{zer}(S + T)}(U(\widehat{w}))$
associated with $(S, T, U)$ on a real Hilbert space $H$. -/
noncomputable def viscosityFixedPoint (S : H → Set H) (T U : H → H) : H :=
  Classical.epsilon fun wHat : H ↦
    Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) (U wHat) = wHat

/-- Definitional unfolding of `viscosityFixedPoint`. -/
theorem viscosityFixedPoint_def (S : H → Set H) (T U : H → H) :
    viscosityFixedPoint S T U =
      Classical.epsilon fun wHat : H ↦
        Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) (U wHat) = wHat := by
  rfl

end ViscosityTargetDef

section ViscosityTargetSpec

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Fixed-point equation $P_{\mathrm{zer}(S + T)}(U(\widehat{w})) = \widehat{w}$ for
`viscosityFixedPoint S T U` when $S$ is maximally monotone, $T$ is monotone and $L$-Lipschitz,
$\mathrm{zer}(S + T)$ is nonempty, and $U$ is a contraction. -/
theorem viscosityFixedPoint_spec {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {U : H → H} {κBar : ℝ≥0} (hU : ContractingWith κBar U) :
    Metric.nearestPointProj (zeroSet (opAdd S (ofFun T)))
      (U (viscosityFixedPoint S T U)) = viscosityFixedPoint S T U := by
  obtain ⟨w, hw, -⟩ := existsUnique_fixedPt_nearestPointProj_zeroSet_opAdd_comp
    hS hT_mono hT_lip hsol hU
  exact Classical.epsilon_spec (p := fun wHat : H ↦
    Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) (U wHat) = wHat) ⟨w, hw⟩

/-- The viscosity target fixed point `viscosityFixedPoint S T U` belongs to
$\mathrm{zer}(S + T)$. -/
theorem viscosityFixedPoint_mem_zeroSet {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {U : H → H} {κBar : ℝ≥0} (hU : ContractingWith κBar U) :
    viscosityFixedPoint S T U ∈ zeroSet (opAdd S (ofFun T)) := by
  rw [← viscosityFixedPoint_spec hS hT_mono hT_lip hsol hU]
  exact nearestPointProj_zeroSet_opAdd_mem hS hT_mono hT_lip hsol _

/-- Uniqueness characterization of `viscosityFixedPoint S T U`: for any $w \in H$,
$P_{\mathrm{zer}(S + T)}(U w) = w$ if and only if $w = \mathrm{viscosityFixedPoint}\,S\,T\,U$. -/
theorem eq_viscosityFixedPoint_iff {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {U : H → H} {κBar : ℝ≥0} (hU : ContractingWith κBar U) {w : H} :
    Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) (U w) = w ↔
      w = viscosityFixedPoint S T U := by
  obtain ⟨_, _, huniq⟩ := existsUnique_fixedPt_nearestPointProj_zeroSet_opAdd_comp
    hS hT_mono hT_lip hsol hU
  have hv := huniq _ (viscosityFixedPoint_spec hS hT_mono hT_lip hsol hU)
  exact ⟨fun hw ↦ (huniq w hw).trans hv.symm,
    fun h ↦ h ▸ viscosityFixedPoint_spec hS hT_mono hT_lip hsol hU⟩

/-- Variational inequality for `viscosityFixedPoint S T U`: for every $q \in \mathrm{zer}(S + T)$,
$\langle U(\widehat{w}) - \widehat{w}, q - \widehat{w} \rangle \le 0$. -/
theorem inner_sub_viscosityFixedPoint_nonpos {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty)
    {U : H → H} {κBar : ℝ≥0} (hU : ContractingWith κBar U)
    {q : H} (hq : q ∈ zeroSet (opAdd S (ofFun T))) :
    ⟪U (viscosityFixedPoint S T U) - viscosityFixedPoint S T U,
      q - viscosityFixedPoint S T U⟫_ℝ ≤ 0 := by
  have hspec := viscosityFixedPoint_spec hS hT_mono hT_lip hsol hU
  have hvi := inner_sub_nearestPointProj_zeroSet_opAdd_nonpos hS hT_mono hT_lip hsol
    (U (viscosityFixedPoint S T U)) hq
  rwa [hspec] at hvi

end ViscosityTargetSpec

section ViscosityTargetConst

variable {H : Type*} [NormedAddCommGroup H]

/-- For a constant anchor map $U \equiv \hat{v}$, `viscosityFixedPoint S T (fun _ ↦ vHat)`
coincides unconditionally with $P_{\mathrm{zer}(S + T)}(\hat{v})$. -/
@[simp] theorem viscosityFixedPoint_const (S : H → Set H) (T : H → H) (vHat : H) :
    viscosityFixedPoint S T (fun _ ↦ vHat) =
      Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat := by
  let a : H := Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat
  have hspec : a = viscosityFixedPoint S T (fun _ ↦ vHat) :=
    Classical.epsilon_spec (p := fun wHat : H ↦ a = wHat) ⟨a, rfl⟩
  exact hspec.symm

end ViscosityTargetConst

/-! ### Self-Adaptive Step-Size Rule and Convergence -/

section AdaptiveStepRule

variable {H : Type*} [NormedAddCommGroup H]

/-- Self-adaptive forward-reflected-backward step-size update returning
$\min\{\bar{r} \|w_{\mathrm{curr}} - w_{\mathrm{next}}\| / \|T w_{\mathrm{curr}} -
T w_{\mathrm{next}}\|,\, \delta_{\mathrm{curr}} + c_{\mathrm{curr}}\}$ when
$T w_{\mathrm{curr}} \ne T w_{\mathrm{next}}$, and $\delta_{\mathrm{curr}} + c_{\mathrm{curr}}$
otherwise. -/
noncomputable def adaptiveFRBStepUpdate (T : H → H) (rBar : ℝ) (wCurr wNext : H)
    (δCurr cCurr : ℝ) : ℝ := by
  classical
  exact if T wCurr ≠ T wNext then
    min (rBar * ‖wCurr - wNext‖ / ‖T wCurr - T wNext‖) (δCurr + cCurr)
  else δCurr + cCurr

/-- Definitional unfolding of `adaptiveFRBStepUpdate`. -/
theorem adaptiveFRBStepUpdate_def (T : H → H) (rBar : ℝ) (wCurr wNext : H) (δCurr cCurr : ℝ) :
    adaptiveFRBStepUpdate T rBar wCurr wNext δCurr cCurr = by
      classical
      exact if T wCurr ≠ T wNext then
        min (rBar * ‖wCurr - wNext‖ / ‖T wCurr - T wNext‖) (δCurr + cCurr)
      else δCurr + cCurr := by
  rfl

/-- Evaluation of `adaptiveFRBStepUpdate` when $T w_{\mathrm{curr}} \ne T w_{\mathrm{next}}$. -/
@[simp, grind =] theorem adaptiveFRBStepUpdate_of_ne {T : H → H} {rBar : ℝ} {wCurr wNext : H}
    {δCurr cCurr : ℝ} (h : T wCurr ≠ T wNext) :
    adaptiveFRBStepUpdate T rBar wCurr wNext δCurr cCurr =
      min (rBar * ‖wCurr - wNext‖ / ‖T wCurr - T wNext‖) (δCurr + cCurr) := by
  classical simp [adaptiveFRBStepUpdate_def, h]

/-- Evaluation of `adaptiveFRBStepUpdate` when $T w_{\mathrm{curr}} = T w_{\mathrm{next}}$. -/
@[simp, grind =] theorem adaptiveFRBStepUpdate_of_eq {T : H → H} {rBar : ℝ} {wCurr wNext : H}
    {δCurr cCurr : ℝ} (h : T wCurr = T wNext) :
    adaptiveFRBStepUpdate T rBar wCurr wNext δCurr cCurr = δCurr + cCurr := by
  classical simp [adaptiveFRBStepUpdate_def, h]

/-- Each self-adaptive step size satisfies $\delta_{n+1} \le \delta_n + c_n$ for all $n \ge 1$. -/
theorem adaptiveFRBStep_le_add {T : H → H} {rBar : ℝ} {w : ℕ → H} {δ c : ℕ → ℝ}
    (hδ_rec : ∀ n ≥ 1, δ (n + 1) = adaptiveFRBStepUpdate T rBar (w n) (w (n + 1)) (δ n) (c n))
    {n : ℕ} (hn : 1 ≤ n) :
    δ (n + 1) ≤ δ n + c n := by
  rw [hδ_rec n hn]
  by_cases h : T (w n) = T (w (n + 1)) <;> simp [h]

/-- Local Lipschitz-like step bound $\delta_{n+1} \|T w_n - T w_{n+1}\| \le
\bar{r} \|w_n - w_{n+1}\|$ for all $n \ge 1$ when $\bar{r} \ge 0$. -/
theorem adaptiveFRBStep_mul_norm_sub_le {T : H → H} {rBar : ℝ} {w : ℕ → H} {δ c : ℕ → ℝ}
    (hrBar : 0 ≤ rBar)
    (hδ_rec : ∀ n ≥ 1, δ (n + 1) = adaptiveFRBStepUpdate T rBar (w n) (w (n + 1)) (δ n) (c n))
    {n : ℕ} (hn : 1 ≤ n) :
    δ (n + 1) * ‖T (w n) - T (w (n + 1))‖ ≤ rBar * ‖w n - w (n + 1)‖ := by
  rw [hδ_rec n hn]
  rcases eq_or_ne (T (w n)) (T (w (n + 1))) with h | h
  · rw [adaptiveFRBStepUpdate_of_eq h, h, sub_self, norm_zero, mul_zero]
    exact mul_nonneg hrBar (norm_nonneg _)
  · rw [adaptiveFRBStepUpdate_of_ne h]
    have hT_pos : 0 < ‖T (w n) - T (w (n + 1))‖ := norm_sub_pos_iff.mpr h
    calc min (rBar * ‖w n - w (n + 1)‖ / ‖T (w n) - T (w (n + 1))‖) (δ n + c n) *
            ‖T (w n) - T (w (n + 1))‖
        ≤ (rBar * ‖w n - w (n + 1)‖ / ‖T (w n) - T (w (n + 1))‖) *
            ‖T (w n) - T (w (n + 1))‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hT_pos.le
      _ = rBar * ‖w n - w (n + 1)‖ := div_mul_cancel₀ _ hT_pos.ne'

/-- Shifted index form $\delta_n \|T w_n - T w_{n-1}\| \le \bar{r} \|w_n - w_{n-1}\|$ for all
$n \ge 2$ when $\bar{r} \ge 0$. -/
theorem adaptiveFRBStep_mul_norm_sub_pred_le {T : H → H} {rBar : ℝ} {w : ℕ → H} {δ c : ℕ → ℝ}
    (hrBar : 0 ≤ rBar)
    (hδ_rec : ∀ n ≥ 1, δ (n + 1) = adaptiveFRBStepUpdate T rBar (w n) (w (n + 1)) (δ n) (c n))
    {n : ℕ} (hn : 2 ≤ n) :
    δ n * ‖T (w n) - T (w (n - 1))‖ ≤ rBar * ‖w n - w (n - 1)‖ := by
  have h1 : 1 ≤ n - 1 := Nat.le_sub_of_add_le hn
  have hstep := adaptiveFRBStep_mul_norm_sub_le hrBar hδ_rec h1
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), norm_sub_rev (T (w (n - 1))),
    norm_sub_rev (w (n - 1))] at hstep

/-- Uniform lower bound $\min\{\bar{r} L^{-1}, \delta_1\} \le \delta_n$ for all $n \ge 1$ when $T$
is $L$-Lipschitz continuous with $L > 0$, $\bar{r} \ge 0$, and $c_n \ge 0$. -/
theorem min_le_adaptiveFRBStep {T : H → H} {rBar δ₁ : ℝ} {L : ℝ≥0} {w : ℕ → H} {δ c : ℕ → ℝ}
    (hδ1_eq : δ 1 = δ₁)
    (hδ_rec : ∀ n ≥ 1, δ (n + 1) = adaptiveFRBStepUpdate T rBar (w n) (w (n + 1)) (δ n) (c n))
    (hrBar : 0 ≤ rBar) (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) {n : ℕ} (hn : 1 ≤ n) :
    min (rBar * (L : ℝ)⁻¹) δ₁ ≤ δ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => rw [zero_add, hδ1_eq]; exact min_le_right _ _
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have ih' : min (rBar * (L : ℝ)⁻¹) δ₁ ≤ δ (m + 1) := ih hm1
    have hcm : 0 ≤ c (m + 1) := hc_nonneg (m + 1) hm1
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, hδ_rec (m + 1) hm1]
    rcases eq_or_ne (T (w (m + 1))) (T (w (m + 2))) with h | h
    · rw [adaptiveFRBStepUpdate_of_eq h]; linarith
    · rw [adaptiveFRBStepUpdate_of_ne h]
      refine le_min ?_ (by linarith)
      refine (min_le_left _ _).trans ?_
      have hT_pos : 0 < ‖T (w (m + 1)) - T (w (m + 2))‖ := norm_sub_pos_iff.mpr h
      have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
      have hlip : ‖T (w (m + 1)) - T (w (m + 2))‖ ≤ (L : ℝ) * ‖w (m + 1) - w (m + 2)‖ := by
        simpa only [dist_eq_norm] using hT_lip.dist_le_mul (w (m + 1)) (w (m + 2))
      rw [le_div_iff₀ hT_pos]
      calc rBar * (L : ℝ)⁻¹ * ‖T (w (m + 1)) - T (w (m + 2))‖
          ≤ rBar * (L : ℝ)⁻¹ * ((L : ℝ) * ‖w (m + 1) - w (m + 2)‖) :=
            mul_le_mul_of_nonneg_left hlip (mul_nonneg hrBar (inv_nonneg.mpr hL_pos.le))
        _ = rBar * ((L : ℝ)⁻¹ * (L : ℝ)) * ‖w (m + 1) - w (m + 2)‖ := by ring
        _ = rBar * ‖w (m + 1) - w (m + 2)‖ := by rw [inv_mul_cancel₀ hL_pos.ne', mul_one]

/-- Every step size $\delta_n$ ($n \in \mathbb{N}$) generated from $\delta_0, \delta_1 > 0$ with
$\bar{r} > 0$, $L > 0$, and $c_n \ge 0$ is strictly positive. -/
theorem adaptiveFRBStep_pos {T : H → H} {rBar δ₀ δ₁ : ℝ} {L : ℝ≥0} {w : ℕ → H} {δ c : ℕ → ℝ}
    (hδ0_eq : δ 0 = δ₀) (hδ1_eq : δ 1 = δ₁)
    (hδ_rec : ∀ n ≥ 1, δ (n + 1) = adaptiveFRBStepUpdate T rBar (w n) (w (n + 1)) (δ n) (c n))
    (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L)
    (hT_lip : LipschitzWith L T) (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (n : ℕ) :
    0 < δ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rwa [hδ0_eq]
  · have hmin_pos : 0 < min (rBar * (L : ℝ)⁻¹) δ₁ :=
      lt_min (mul_pos hrBar (inv_pos.mpr (NNReal.coe_pos.mpr hL))) hδ₁
    exact hmin_pos.trans_le
      (min_le_adaptiveFRBStep hδ1_eq hδ_rec hrBar.le hL hT_lip hc_nonneg hn)

/-- Uniform upper bound $\delta_n \le \delta_1 + \sum_{k=0}^\infty c_{k+1}$ for all $n \ge 1$ under
nonnegative summable perturbations $(c_{k+1})_{k \in \mathbb{N}}$. -/
theorem adaptiveFRBStep_le_add_tsum {T : H → H} {rBar δ₁ : ℝ} {w : ℕ → H} {δ c : ℕ → ℝ}
    (hδ1_eq : δ 1 = δ₁)
    (hδ_rec : ∀ n ≥ 1, δ (n + 1) = adaptiveFRBStepUpdate T rBar (w n) (w (n + 1)) (δ n) (c n))
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    {n : ℕ} (hn : 1 ≤ n) :
    δ n ≤ δ₁ + ∑' k : ℕ, c (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hfin : δ (m + 1) ≤ δ₁ + ∑ k ∈ Finset.range m, c (k + 1) := by
    induction m with
    | zero => simp [hδ1_eq]
    | succ m ih =>
      have hstep := adaptiveFRBStep_le_add hδ_rec (Nat.succ_pos m)
      have ih' := ih (Nat.succ_pos m)
      rw [Finset.sum_range_succ]; linarith
  have hle_tsum : ∑ k ∈ Finset.range m, c (k + 1) ≤ ∑' k : ℕ, c (k + 1) :=
    hc_sum.sum_le_tsum (Finset.range m) fun k _ ↦ hc_nonneg (k + 1) (Nat.succ_pos k)
  linarith

/-- Convergence of the self-adaptive step-size sequence: under $\delta_1 > 0$, $\bar{r} > 0$,
$L$-Lipschitz $T$ with $L > 0$, and nonnegative summable $(c_{k+1})_{k \in \mathbb{N}}$, there
exists $\bar{\delta} \in [\min\{\bar{r} L^{-1}, \delta_1\},\, \delta_1 + \sum_{k=0}^\infty c_{k+1}]$
such that $\delta_n \to \bar{\delta}$ as $n \to \infty$. -/
theorem exists_tendsto_adaptiveFRBStep {T : H → H} {rBar δ₁ : ℝ} {L : ℝ≥0} {w : ℕ → H}
    {δ c : ℕ → ℝ} (hδ1_eq : δ 1 = δ₁)
    (hδ_rec : ∀ n ≥ 1, δ (n + 1) = adaptiveFRBStepUpdate T rBar (w n) (w (n + 1)) (δ n) (c n))
    (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1))) :
    ∃ δBar ∈ Set.Icc (min (rBar * (L : ℝ)⁻¹) δ₁) (δ₁ + ∑' k : ℕ, c (k + 1)),
      Tendsto δ atTop (𝓝 δBar) := by
  have hmin_pos : 0 < min (rBar * (L : ℝ)⁻¹) δ₁ :=
    lt_min (mul_pos hrBar (inv_pos.mpr (NNReal.coe_pos.mpr hL))) hδ₁
  have hu_nn : ∀ k : ℕ, 0 ≤ δ (k + 1) := fun k ↦
    hmin_pos.le.trans
      (min_le_adaptiveFRBStep hδ1_eq hδ_rec hrBar.le hL hT_lip hc_nonneg (Nat.succ_pos k))
  obtain ⟨δBar, -, hu_lim⟩ := (quasi_fejer_additive (u := fun k ↦ δ (k + 1)) (b := fun _ ↦ 0)
    (ε := fun k ↦ c (k + 1)) hu_nn (fun _ ↦ le_rfl)
    (fun k ↦ hc_nonneg (k + 1) (Nat.succ_pos k))
    (fun k ↦ by simpa only [sub_zero] using adaptiveFRBStep_le_add hδ_rec (Nat.succ_pos k))
    hc_sum).2.2
  have hδ_lim : Tendsto δ atTop (𝓝 δBar) := (tendsto_add_atTop_iff_nat 1).mp hu_lim
  have hlo : min (rBar * (L : ℝ)⁻¹) δ₁ ≤ δBar :=
    ge_of_tendsto hδ_lim <| (eventually_ge_atTop 1).mono fun n hn ↦
      min_le_adaptiveFRBStep hδ1_eq hδ_rec hrBar.le hL hT_lip hc_nonneg hn
  have hhi : δBar ≤ δ₁ + ∑' k : ℕ, c (k + 1) :=
    le_of_tendsto hδ_lim <| (eventually_ge_atTop 1).mono fun n hn ↦
      adaptiveFRBStep_le_add_tsum hδ1_eq hδ_rec hc_nonneg hc_sum hn
  exact ⟨δBar, ⟨hlo, hhi⟩, hδ_lim⟩

/-- Ratio convergence $\delta_{n-1} / \delta_n \to 1$ as $n \to \infty$ for the self-adaptive
step-size sequence. -/
theorem tendsto_div_adaptiveFRBStep_one {T : H → H} {rBar δ₁ : ℝ} {L : ℝ≥0} {w : ℕ → H}
    {δ c : ℕ → ℝ} (hδ1_eq : δ 1 = δ₁)
    (hδ_rec : ∀ n ≥ 1, δ (n + 1) = adaptiveFRBStepUpdate T rBar (w n) (w (n + 1)) (δ n) (c n))
    (hδ₁ : 0 < δ₁) (hrBar : 0 < rBar) (hL : 0 < L) (hT_lip : LipschitzWith L T)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1))) :
    Tendsto (fun n ↦ δ (n - 1) / δ n) atTop (𝓝 1) := by
  obtain ⟨δBar, ⟨hlo, -⟩, hδ_lim⟩ :=
    exists_tendsto_adaptiveFRBStep hδ1_eq hδ_rec hδ₁ hrBar hL hT_lip hc_nonneg hc_sum
  have hδBar_pos : 0 < δBar :=
    (lt_min (mul_pos hrBar (inv_pos.mpr (NNReal.coe_pos.mpr hL))) hδ₁).trans_le hlo
  have hprev : Tendsto (fun n ↦ δ (n - 1)) atTop (𝓝 δBar) :=
    (tendsto_add_atTop_iff_nat 1).mp hδ_lim
  have hdiv := hprev.div hδ_lim hδBar_pos.ne'
  rw [div_self hδBar_pos.ne'] at hdiv
  exact hdiv

end AdaptiveStepRule

/-! ### Shared One-Step FRB Graph Certificate, Norm-Square Bound, and Extrapolation Identities -/

section OneStepFRB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Graph-membership certificate for a one-step forward-reflected-backward update
$w_{\mathrm{next}} = J_{\delta_{\mathrm{curr}}}^S\bigl(a - \delta_{\mathrm{curr}}
T w_{\mathrm{curr}} - \delta_{\mathrm{prev}} \tau (T w_{\mathrm{curr}} - T w_{\mathrm{prev}})\bigr)$
with $\delta_{\mathrm{curr}} > 0$: the residual
$\delta_{\mathrm{curr}}^{-1} (a - w_{\mathrm{next}}) + (T w_{\mathrm{next}} - T w_{\mathrm{curr}}) -
(\delta_{\mathrm{prev}} / \delta_{\mathrm{curr}}) \tau (T w_{\mathrm{curr}} - T w_{\mathrm{prev}})$
belongs to $(S + T)(w_{\mathrm{next}})$. -/
theorem frb_step_mem_opAdd {S : H → Set H} {T : H → H} (hS : IsMaximalMonotone S)
    {a wPrev wCurr wNext : H} {δPrev δCurr τ : ℝ} (hδCurr : 0 < δCurr)
    (hwNext : wNext = resolvent S δCurr
      (a - δCurr • T wCurr - (δPrev * τ) • (T wCurr - T wPrev))) :
    δCurr⁻¹ • (a - wNext) + (T wNext - T wCurr) -
      (δPrev / δCurr * τ) • (T wCurr - T wPrev) ∈ opAdd S (ofFun T) wNext := by
  have hmemS := (hS.eq_resolvent_iff_mem hδCurr).mp hwNext
  rw [mem_opAdd_iff]
  refine ⟨_, hmemS, T wNext, rfl, ?_⟩
  have hsub : (a - δCurr • T wCurr - (δPrev * τ) • (T wCurr - T wPrev)) - wNext =
      (a - wNext) - δCurr • T wCurr - (δPrev * τ) • (T wCurr - T wPrev) := by abel
  have hcoef : δCurr⁻¹ * (δPrev * τ) = δPrev / δCurr * τ := by ring
  rw [hsub, smul_sub, smul_sub, inv_smul_smul₀ hδCurr.ne', smul_smul, hcoef]
  abel

/-- Unified one-step squared-norm estimate for a forward-reflected-backward step
$w_{\mathrm{next}} = J_{\delta_{\mathrm{curr}}}^S\bigl(a - \delta_{\mathrm{curr}}
T w_{\mathrm{curr}} - \delta_{\mathrm{prev}} \tau (T w_{\mathrm{curr}} - T w_{\mathrm{prev}})\bigr)$
toward any zero $\widehat{w} \in \mathrm{zer}(S + T)$ when $S$ is maximally monotone, $T$ is
monotone, $\delta_{\mathrm{prev}} \ge 0$, $\delta_{\mathrm{curr}} > 0$, $\tau \ge 0$,
$\bar{r} \ge 0$, and $\delta_{\mathrm{curr}} \|T w_{\mathrm{curr}} - T w_{\mathrm{prev}}\| \le
\bar{r} \|w_{\mathrm{curr}} - w_{\mathrm{prev}}\|$. -/
theorem frb_one_step_norm_sq_le {S : H → Set H} {T : H → H} (hS : IsMaximalMonotone S)
    (hT_mono : IsMonotoneOperator T) {a wPrev wCurr wNext wHat : H} {δPrev δCurr τ rBar : ℝ}
    (hδPrev : 0 ≤ δPrev) (hδCurr : 0 < δCurr) (hτ : 0 ≤ τ) (hrBar : 0 ≤ rBar)
    (hwHat : wHat ∈ zeroSet (opAdd S (ofFun T)))
    (hwNext : wNext = resolvent S δCurr
      (a - δCurr • T wCurr - (δPrev * τ) • (T wCurr - T wPrev)))
    (hstep_lip : δCurr * ‖T wCurr - T wPrev‖ ≤ rBar * ‖wCurr - wPrev‖) :
    ‖wNext - wHat‖ ^ 2 + 2 * δCurr * ⟪T wNext - T wCurr, wHat - wNext⟫_ℝ ≤
      ‖a - wHat‖ ^ 2 - ‖wNext - a‖ ^ 2 +
        2 * δPrev * τ * ⟪T wCurr - T wPrev, wHat - wCurr⟫_ℝ +
        (δPrev / δCurr) * rBar * τ * (‖wCurr - wPrev‖ ^ 2 + ‖wNext - wCurr‖ ^ 2) := by
  obtain ⟨u₀, hu₀, _, rfl, huT⟩ := mem_opAdd_iff.mp (mem_zeroSet_iff.mp hwHat)
  have hnegT_mem : -T wHat ∈ S wHat := (eq_neg_of_add_eq_zero_left huT) ▸ hu₀
  have hmemS := (hS.eq_resolvent_iff_mem hδCurr).mp hwNext
  have hmonoS : 0 ≤ ⟪wNext - wHat,
      δCurr⁻¹ • ((a - δCurr • T wCurr - (δPrev * τ) • (T wCurr - T wPrev)) - wNext) -
        (-T wHat)⟫_ℝ :=
    hS.isSetMonotone hmemS hnegT_mem
  have hscaled : 0 ≤ 2 * ⟪(a - wNext) - δCurr • (T wCurr - T wHat) -
      (δPrev * τ) • (T wCurr - T wPrev), wNext - wHat⟫_ℝ := by
    have hmul := mul_nonneg (by positivity : 0 ≤ 2 * δCurr) hmonoS
    have hvec : δCurr • (δCurr⁻¹ •
        ((a - δCurr • T wCurr - (δPrev * τ) • (T wCurr - T wPrev)) - wNext) - (-T wHat)) =
        (a - wNext) - δCurr • (T wCurr - T wHat) - (δPrev * τ) • (T wCurr - T wPrev) := by
      simp only [smul_sub, smul_neg, smul_inv_smul₀ hδCurr.ne']
      abel
    rw [mul_assoc, ← real_inner_smul_right, hvec, real_inner_comm] at hmul
    exact hmul
  have hexp_main : 2 * ⟪(a - wNext) - δCurr • (T wCurr - T wHat) -
      (δPrev * τ) • (T wCurr - T wPrev), wNext - wHat⟫_ℝ =
      2 * ⟪a - wNext, wNext - wHat⟫_ℝ +
        2 * δCurr * ⟪T wCurr - T wHat, wHat - wNext⟫_ℝ +
        2 * δPrev * τ * ⟪T wCurr - T wPrev, wHat - wNext⟫_ℝ := by
    have hn : ∀ v : H, ⟪v, wNext - wHat⟫_ℝ = -⟪v, wHat - wNext⟫_ℝ := fun v ↦ by
      rw [← inner_neg_right, neg_sub]
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      hn (T wCurr - T wHat), hn (T wCurr - T wPrev)]
    ring
  have hnorm_three : 2 * ⟪a - wNext, wNext - wHat⟫_ℝ =
      ‖a - wHat‖ ^ 2 - ‖wNext - a‖ ^ 2 - ‖wNext - wHat‖ ^ 2 := by
    have hadd := norm_add_sq_real (a - wNext) (wNext - wHat)
    rw [sub_add_sub_cancel, norm_sub_rev a wNext] at hadd
    linarith
  have hmonoT_bound : ⟪T wCurr - T wHat, wHat - wNext⟫_ℝ ≤
      -⟪T wNext - T wCurr, wHat - wNext⟫_ℝ := by
    have hT : 0 ≤ ⟪T wNext - T wHat, wNext - wHat⟫_ℝ := hT_mono wNext wHat
    have hsplit : ⟪T wCurr - T wHat, wHat - wNext⟫_ℝ + ⟪T wNext - T wCurr, wHat - wNext⟫_ℝ =
        -⟪T wNext - T wHat, wNext - wHat⟫_ℝ := by
      rw [add_comm, ← inner_add_left, sub_add_sub_cancel,
        show wHat - wNext = -(wNext - wHat) by abel, inner_neg_right]
    linarith
  have hsplit_prev : ⟪T wCurr - T wPrev, wHat - wNext⟫_ℝ =
      ⟪T wCurr - T wPrev, wHat - wCurr⟫_ℝ + ⟪T wCurr - T wPrev, wCurr - wNext⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  have hcross : 2 * δPrev * τ * ⟪T wCurr - T wPrev, wCurr - wNext⟫_ℝ ≤
      (δPrev / δCurr) * rBar * τ * (‖wCurr - wPrev‖ ^ 2 + ‖wNext - wCurr‖ ^ 2) := by
    have hcs : δCurr * ⟪T wCurr - T wPrev, wCurr - wNext⟫_ℝ ≤
        rBar * ‖wCurr - wPrev‖ * ‖wNext - wCurr‖ := by
      calc δCurr * ⟪T wCurr - T wPrev, wCurr - wNext⟫_ℝ
          ≤ δCurr * (‖T wCurr - T wPrev‖ * ‖wNext - wCurr‖) := by
            gcongr
            rw [← norm_sub_rev wCurr wNext]
            exact real_inner_le_norm _ _
        _ = (δCurr * ‖T wCurr - T wPrev‖) * ‖wNext - wCurr‖ := by ring
        _ ≤ (rBar * ‖wCurr - wPrev‖) * ‖wNext - wCurr‖ :=
            mul_le_mul_of_nonneg_right hstep_lip (norm_nonneg _)
        _ = rBar * ‖wCurr - wPrev‖ * ‖wNext - wCurr‖ := by ring
    have hamgm : 2 * (rBar * ‖wCurr - wPrev‖ * ‖wNext - wCurr‖) ≤
        rBar * (‖wCurr - wPrev‖ ^ 2 + ‖wNext - wCurr‖ ^ 2) := by
      have hsq : 0 ≤ (‖wCurr - wPrev‖ - ‖wNext - wCurr‖) ^ 2 := sq_nonneg _
      nlinarith
    have h2cs : 2 * δCurr * ⟪T wCurr - T wPrev, wCurr - wNext⟫_ℝ ≤
        rBar * (‖wCurr - wPrev‖ ^ 2 + ‖wNext - wCurr‖ ^ 2) := by linarith
    have hmult := mul_le_mul_of_nonneg_left h2cs
      (by positivity : 0 ≤ (δPrev / δCurr) * τ)
    have hlhs : ((δPrev / δCurr) * τ) * (2 * δCurr * ⟪T wCurr - T wPrev, wCurr - wNext⟫_ℝ) =
        2 * δPrev * τ * ⟪T wCurr - T wPrev, wCurr - wNext⟫_ℝ := by
      field_simp [hδCurr.ne']
    have hrhs : ((δPrev / δCurr) * τ) * (rBar * (‖wCurr - wPrev‖ ^ 2 + ‖wNext - wCurr‖ ^ 2)) =
        (δPrev / δCurr) * rBar * τ * (‖wCurr - wPrev‖ ^ 2 + ‖wNext - wCurr‖ ^ 2) := by ring
    rwa [hlhs, hrhs] at hmult
  have hT_scaled : 2 * δCurr * ⟪T wCurr - T wHat, wHat - wNext⟫_ℝ ≤
      -(2 * δCurr * ⟪T wNext - T wCurr, wHat - wNext⟫_ℝ) := by
    have := mul_le_mul_of_nonneg_left hmonoT_bound (by positivity : 0 ≤ 2 * δCurr)
    linarith
  rw [hsplit_prev, mul_add] at hexp_main
  linarith

/-- Weak cluster-point variational upper bound along an asymptotically regular subsequence: if
$w : \mathbb{N} \to H$ is bounded on a real Hilbert space, $S$ is maximally monotone, $T$ is
monotone and $L$-Lipschitz with $\mathrm{zer}(S + T)$ nonempty, $\mathrm{res}_n \in
(S + T)(w_{n+1})$ for all $n \ge 1$, and $\mathrm{res}_{\varphi(i)} \to 0$ along a strictly
increasing subsequence $\varphi$, then for every $\hat{v} \in H$ and $\varepsilon > 0$,
eventually $2 \langle \hat{v} - \widehat{w}, w_{\varphi(i)+1} - \widehat{w} \rangle \le
\varepsilon$, where $\widehat{w} = P_{\mathrm{zer}(S + T)}(\hat{v})$. -/
theorem eventually_two_mul_inner_succ_le
    {S : H → Set H} {T : H → H} {L : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty) (vHat : H)
    {w res : ℕ → H} (hw_bdd : Bornology.IsBounded (Set.range w))
    (hres_mem : ∀ {n : ℕ}, 1 ≤ n → res n ∈ opAdd S (ofFun T) (w (n + 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hres_zero : Tendsto (fun i ↦ res (φ i)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    let wHat := Metric.nearestPointProj (zeroSet (opAdd S (ofFun T))) vHat
    ∀ᶠ i in atTop, 2 * ⟪vHat - wHat, w (φ i + 1) - wHat⟫_ℝ ≤ ε := by
  intro wHat; by_contra hnot
  have hfreq : ∃ᶠ i in atTop, 1 ≤ φ i ∧ ε < 2 * ⟪vHat - wHat, w (φ i + 1) - wHat⟫_ℝ :=
    (((Filter.not_eventually.mp hnot).mono fun _ hi ↦ not_le.mp hi).and_eventually
      (hφ.tendsto_atTop.eventually_ge_atTop 1)).mono fun _ hi ↦ ⟨hi.2, hi.1⟩
  obtain ⟨ψ, hψ_mono, hψ_prop⟩ := extraction_of_frequently_atTop hfreq
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range w)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hw_bdd
  obtain ⟨wStar, θ, hθ_mono, hw_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun j ↦ w (φ (ψ j) + 1)) fun _ ↦ mem_range_self _
  have hwStar_zero : wStar ∈ zeroSet (opAdd S (ofFun T)) :=
    mem_zeroSet_iff.mpr <|
      (isMaximalMonotone_opAdd_ofFun hS hT_mono hT_lip).mem_of_tendsto_toWeakSpace_of_tendsto
        hw_weak (hres_zero.comp (hψ_mono.comp hθ_mono).tendsto_atTop)
        fun k ↦ hres_mem (hψ_prop (θ k)).1
  have hvi : ⟪vHat - wHat, wStar - wHat⟫_ℝ ≤ 0 :=
    inner_sub_nearestPointProj_zeroSet_opAdd_nonpos hS hT_mono hT_lip hsol vHat hwStar_zero
  have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak)
    (innerSL ℝ (vHat - wHat))
  have hlim : Tendsto (fun k ↦ 2 * ⟪vHat - wHat, w (φ (ψ (θ k)) + 1) - wHat⟫_ℝ)
      atTop (𝓝 (2 * ⟪vHat - wHat, wStar - wHat⟫_ℝ)) :=
    (by simpa only [innerSL_apply_apply, inner_sub_right] using
      heval.sub_const ⟪vHat - wHat, wHat⟫_ℝ :
      Tendsto (fun k ↦ ⟪vHat - wHat, w (φ (ψ (θ k)) + 1) - wHat⟫_ℝ)
        atTop (𝓝 ⟪vHat - wHat, wStar - wHat⟫_ℝ)).const_mul 2
  linarith [ge_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ (hψ_prop (θ k)).2.le)]

/-- Viscosity specialization of `eventually_two_mul_inner_succ_le`: for a contraction $U$ and
$\widehat{w} = \mathrm{viscosityFixedPoint}\,S\,T\,U$, eventually
$2 \langle U(\widehat{w}) - \widehat{w}, w_{\varphi(i)+1} - \widehat{w} \rangle \le \varepsilon$
along every strictly increasing subsequence $\varphi$ with $(S + T)$-residuals tending to $0$. -/
theorem eventually_two_mul_inner_viscosityFixedPoint_succ_le
    {S : H → Set H} {T U : H → H} {L κBar : ℝ≥0}
    (hS : IsMaximalMonotone S) (hT_mono : IsMonotoneOperator T) (hT_lip : LipschitzWith L T)
    (hsol : (zeroSet (opAdd S (ofFun T))).Nonempty) (hU : ContractingWith κBar U)
    {w res : ℕ → H} (hw_bdd : Bornology.IsBounded (Set.range w))
    (hres_mem : ∀ {n : ℕ}, 1 ≤ n → res n ∈ opAdd S (ofFun T) (w (n + 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hres_zero : Tendsto (fun i ↦ res (φ i)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    let wHat := viscosityFixedPoint S T U
    ∀ᶠ i in atTop, 2 * ⟪U wHat - wHat, w (φ i + 1) - wHat⟫_ℝ ≤ ε := by
  intro wHat
  have hspec := viscosityFixedPoint_spec hS hT_mono hT_lip hsol hU
  have hev := eventually_two_mul_inner_succ_le hS hT_mono hT_lip hsol (U wHat) hw_bdd hres_mem
    hφ hres_zero hε
  dsimp only at hev
  rwa [hspec] at hev

end OneStepFRB

section ExtrapolationIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Difference-of-squares identity for an affine combination $a = \sigma u + (1 - \sigma) b$:
$\|a - \widehat{w}\|^2 - \|w_{\mathrm{next}} - a\|^2 = (1 - \sigma) \|b - \widehat{w}\|^2 +
\sigma \|u - \widehat{w}\|^2 - (1 - \sigma) \|w_{\mathrm{next}} - b\|^2 -
\sigma \|w_{\mathrm{next}} - u\|^2$. -/
theorem norm_combo_sub_sq_sub_norm_combo_sub_sq (σ : ℝ) (u b wHat wNext : H) :
    ‖(σ • u + (1 - σ) • b) - wHat‖ ^ 2 - ‖wNext - (σ • u + (1 - σ) • b)‖ ^ 2 =
      (1 - σ) * ‖b - wHat‖ ^ 2 + σ * ‖u - wHat‖ ^ 2 -
        (1 - σ) * ‖wNext - b‖ ^ 2 - σ * ‖wNext - u‖ ^ 2 := by
  have h1 : (σ • u + (1 - σ) • b) - wHat = σ • (u - wHat) + (1 - σ) • (b - wHat) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  have h2 : wNext - (σ • u + (1 - σ) • b) = σ • (wNext - u) + (1 - σ) • (wNext - b) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  have hd1 : (u - wHat) - (b - wHat) = u - b := by abel
  have hd2 : (wNext - u) - (wNext - b) = b - u := by abel
  rw [h1, h2, norm_smul_add_one_sub_smul_sq, norm_smul_add_one_sub_smul_sq, hd1, hd2,
    norm_sub_rev b u]
  ring

/-- Inertial extrapolation squared-distance identity for
$b = w_{\mathrm{curr}} + \vartheta (w_{\mathrm{curr}} - w_{\mathrm{prev}})$:
$\|b - \widehat{w}\|^2 = (1 + \vartheta) \|w_{\mathrm{curr}} - \widehat{w}\|^2 -
\vartheta \|w_{\mathrm{prev}} - \widehat{w}\|^2 +
\vartheta (1 + \vartheta) \|w_{\mathrm{curr}} - w_{\mathrm{prev}}\|^2$. -/
theorem norm_inertial_sub_sq (ϑ : ℝ) (wCurr wPrev wHat : H) :
    ‖(wCurr + ϑ • (wCurr - wPrev)) - wHat‖ ^ 2 =
      (1 + ϑ) * ‖wCurr - wHat‖ ^ 2 - ϑ * ‖wPrev - wHat‖ ^ 2 +
        ϑ * (1 + ϑ) * ‖wCurr - wPrev‖ ^ 2 := by
  have hcomb : (wCurr + ϑ • (wCurr - wPrev)) - wHat =
      (1 + ϑ) • (wCurr - wHat) + (1 - (1 + ϑ)) • (wPrev - wHat) := by
    rw [show 1 - (1 + ϑ) = -ϑ by ring]
    simp only [add_smul, one_smul, neg_smul, smul_sub]; abel
  have hdiff : (wCurr - wHat) - (wPrev - wHat) = wCurr - wPrev := by abel
  rw [hcomb, norm_smul_add_one_sub_smul_sq, hdiff]; ring

/-- Inertial residual lower bound for
$b = w_{\mathrm{curr}} + \vartheta (w_{\mathrm{curr}} - w_{\mathrm{prev}})$ with $\vartheta \ge 0$:
$(1 - \vartheta) \|w_{\mathrm{next}} - w_{\mathrm{curr}}\|^2 +
(\vartheta^2 - \vartheta) \|w_{\mathrm{curr}} - w_{\mathrm{prev}}\|^2 \le
\|w_{\mathrm{next}} - b\|^2$. -/
theorem norm_sub_inertial_sq_ge {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (wNext wCurr wPrev : H) :
    (1 - ϑ) * ‖wNext - wCurr‖ ^ 2 + (ϑ ^ 2 - ϑ) * ‖wCurr - wPrev‖ ^ 2 ≤
      ‖wNext - (wCurr + ϑ • (wCurr - wPrev))‖ ^ 2 := by
  have hsub : wNext - (wCurr + ϑ • (wCurr - wPrev)) =
      (wNext - wCurr) - ϑ • (wCurr - wPrev) := by abel
  have hexp := norm_sub_sq_real (wNext - wCurr) (ϑ • (wCurr - wPrev))
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hϑ, mul_pow] at hexp
  have hsq_nonneg : 0 ≤ ‖(wNext - wCurr) - (wCurr - wPrev)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq_nonneg
  rw [hsub, hexp]; nlinarith

end ExtrapolationIdentities

end Papers.arxiv_2208_06871
