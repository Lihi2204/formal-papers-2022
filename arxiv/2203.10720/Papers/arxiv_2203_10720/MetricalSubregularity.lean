module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Linear Convergence of
   Generalized Proximal Point Algorithms for Monotone Inclusion Problems", arXiv:2203.10720,
   https://arxiv.org/abs/2203.10720. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10720.Preliminaries

/-!
# Metrical Subregularity and Optimal Contraction Bounds for Relaxed Resolvents

This module formalizes the metrical subregularity theory and one-step contraction bounds for exact
and inexact relaxed resolvents of Hui Ouyang, *Linear Convergence of Generalized Proximal Point
Algorithms for Monotone Inclusion Problems* (`arXiv:2203.10720v1`), under standard Lean axioms:

- **Closed-ball metric subregularity at zero** (`IsSubregularAtZeroOnBall`), connecting
  `VariationalAnalysis.IsMetricallySubregularWithAt`,
  `VariationalAnalysis.IsMetricallySubregularAt`, `VariationalAnalysis.subregModulus`, and
  `Metric.infEDist`.
- **Resolvent characterization of metric subregularity**
  (`IsSubregularAtZeroOnBall.id_sub_resolvent`,
  `isMetricallySubregularAt_zero_iff_id_sub_resolvent`), relating metric subregularity of a
  maximally monotone operator $A$ at $\bar{x}$ for $0$ to that of $\mathrm{Id} - J_{\gamma A}$.
- **Distance contraction for exact and relaxed resolvents** (`infDist_resolvent_zeroSet_le`,
  `subregUpperRho`, `norm_relaxedResolvent_sub_nearestPointProj_le_subregUpperRho`,
  `norm_inexactRelaxedResolvent_sub_nearestPointProj_le_subregUpperRho`), together with strict
  rate comparison (`optimalRhoSq_lt_subregUpperRho_sq`, `optimalRho_lt_subregUpperRho`).
- **Lipschitz continuity of the inverse at zero** (`IsInvLipschitzAtZeroOnBall`,
  `IsInvLipschitzAtZeroWith`, `IsInvLipschitzAtZeroPos`), showing that Lipschitz continuity of
  $A^{-1}$ at $0$ with positive modulus implies metric subregularity of $A$, reducing their
  equivalence to the converse implication
  (`isMetricallySubregularAt_iff_isInvLipschitzAtZeroPos_iff_imp`), and establishing their
  equivalence for continuous monotone functions $f : \mathbb{R} \to \mathbb{R}$ with singleton zero
  set (`isMetricallySubregularAt_ofFun_real_iff_isInvLipschitzAtZeroPos`).
- **Optimal contraction factors for generalized proximal point steps** (`optimalRhoSqPiecewise`,
  `optimalRhoSq`, `optimalRho`, `norm_relaxedResolvent_sub_sq_le_optimalRhoSq`, and their exact and
  inexact norm bounds under metric subregularity and inverse Lipschitz continuity).

## Main declarations

- Subregularity on closed balls: `IsSubregularAtZeroOnBall`, `isSubregularAtZeroOnBall_def`,
  `isSubregularAtZeroOnBall_iff`, `IsSubregularAtZeroOnBall.mem_zeroSet`,
  `IsSubregularAtZeroOnBall.zeroSet_nonempty`,
  `IsSubregularAtZeroOnBall.isMetricallySubregularWithAt`,
  `IsSubregularAtZeroOnBall.isMetricallySubregularAt`, `IsSubregularAtZeroOnBall.subregModulus_le`,
  `IsSubregularAtZeroOnBall.infEDist_le`,
  `isMetricallySubregularAt_zero_iff_exists_isSubregularAtZeroOnBall`.
- Resolvent transfer and proximal distance bound: `IsSubregularAtZeroOnBall.id_sub_resolvent`,
  `IsSubregularAtZeroOnBall.infDist_fixedPoints_resolvent_le`,
  `IsSubregularAtZeroOnBall.infDist_zeroSet_le_id_sub_resolvent`,
  `isMetricallySubregularAt_zero_iff_id_sub_resolvent`, `infDist_resolvent_zeroSet_le`.
- Upper contraction factor and relaxed resolvent bounds: `subregUpperRho`, `subregUpperRho_def`,
  `subregUpperRho_eq_sqrt`, `subregUpperRho_mem_Ioo`, `subregUpperRho_mem_Icc`,
  `norm_relaxedResolvent_sub_nearestPointProj_le_subregUpperRho`,
  `infDist_relaxedResolvent_zeroSet_le_subregUpperRho`,
  `norm_inexactRelaxedResolvent_sub_nearestPointProj_le_subregUpperRho`.
- Inverse Lipschitz continuity and real continuous monotone equivalence:
  `IsInvLipschitzAtZeroOnBall`, `IsInvLipschitzAtZeroWith`, `IsInvLipschitzAtZeroPos`,
  `IsInvLipschitzAtZeroOnBall.isSubregularAtZeroOnBall`,
  `IsInvLipschitzAtZeroOnBall.subregModulus_le`,
  `IsInvLipschitzAtZeroPos.isMetricallySubregularAt`,
  `isMetricallySubregularAt_iff_isInvLipschitzAtZeroPos_iff_imp`,
  `isMonotoneOperator_real_iff_monotone`, `isMaximalMonotone_ofFun_real`,
  `exists_closedBall_preimage_subset_of_continuous_monotone`,
  `isMetricallySubregularAt_ofFun_real_iff_isInvLipschitzAtZeroPos`.
- Optimal contraction factors and exact/inexact step bounds: `optimalRhoSqPiecewise`,
  `optimalRhoSq`, `optimalRho`, `optimalRho_eq_sqrt`, `optimalRhoSq_lt_subregUpperRho_sq`,
  `optimalRho_lt_subregUpperRho`, `norm_relaxedResolvent_sub_sq_le_piecewise_of_le_one`,
  `norm_relaxedResolvent_sub_sq_le_of_one_le`, `optimalRhoSqPiecewise_eq_optimalRhoSq`,
  `optimalRhoSq_mem_Ioo`, `optimalRho_mem_Ioo`, `norm_relaxedResolvent_sub_sq_le_optimalRhoSq`,
  `mul_sq_div_le_one_sub_div_sub_sq`, `optimalRhoSq_le_max_linear_quad`,
  `norm_relaxedResolvent_sub_nearestPointProj_resolvent_le_optimalRho`,
  `norm_relaxedResolvent_sub_singleton_le_optimalRho`,
  `norm_inexactRelaxedResolvent_sub_nearestPointProj_resolvent_le_optimalRho`,
  `norm_inexactRelaxedResolvent_sub_singleton_le_optimalRho`,
  `norm_relaxedResolvent_sub_le_optimalRho_of_invLipschitz`,
  `norm_inexactRelaxedResolvent_sub_le_optimalRho_of_invLipschitz`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2203.10720v1`):
-  (`main.tex:562–570`):
  `VariationalAnalysis.IsMetricallySubregularWithAt`,
  `VariationalAnalysis.IsMetricallySubregularAt`, `VariationalAnalysis.subregModulus`,
  `IsSubregularAtZeroOnBall`, `isMetricallySubregularAt_zero_iff_exists_isSubregularAtZeroOnBall`.
-  (`main.tex:577–586`):
  `IsSubregularAtZeroOnBall.id_sub_resolvent`,
  `IsSubregularAtZeroOnBall.infDist_fixedPoints_resolvent_le`,
  `IsSubregularAtZeroOnBall.infDist_zeroSet_le_id_sub_resolvent`,
  `isMetricallySubregularAt_zero_iff_id_sub_resolvent`.
-  (`main.tex:593–602`): `infDist_resolvent_zeroSet_le`.
-  (`main.tex:632–653`,
  , ,
  ): `subregUpperRho`, `subregUpperRho_mem_Ioo`,
  `subregUpperRho_mem_Icc`, `norm_relaxedResolvent_sub_nearestPointProj_le_subregUpperRho`,
  `infDist_relaxedResolvent_zeroSet_le_subregUpperRho`,
  `norm_inexactRelaxedResolvent_sub_nearestPointProj_le_subregUpperRho`.
-  (`main.tex:681–689`): `optimalRhoSq_lt_subregUpperRho_sq`,
  `optimalRho_lt_subregUpperRho`.
-  (`main.tex:691–697`): `IsInvLipschitzAtZeroOnBall`,
  `IsInvLipschitzAtZeroWith`, `IsInvLipschitzAtZeroPos`.
-  (`main.tex:704–713`):
  `IsInvLipschitzAtZeroOnBall.isSubregularAtZeroOnBall`,
  `IsInvLipschitzAtZeroOnBall.subregModulus_le`,
  `IsInvLipschitzAtZeroPos.isMetricallySubregularAt`.
-  (`main.tex:739–747`):
  `isMetricallySubregularAt_iff_isInvLipschitzAtZeroPos_iff_imp`.
-  (`main.tex:751–761`,
  , ,
  ): `isMonotoneOperator_real_iff_monotone`,
  `isMaximalMonotone_ofFun_real`, `exists_closedBall_preimage_subset_of_continuous_monotone`,
  `isMetricallySubregularAt_ofFun_real_iff_isInvLipschitzAtZeroPos`.
-  (`main.tex:843–891`,
  , ,
  ): `optimalRhoSqPiecewise`, `optimalRhoSq`,
  `optimalRho`, `norm_relaxedResolvent_sub_sq_le_piecewise_of_le_one`,
  `norm_relaxedResolvent_sub_sq_le_of_one_le`, `optimalRhoSqPiecewise_eq_optimalRhoSq`,
  `optimalRhoSq_mem_Ioo`, `optimalRho_mem_Ioo`, `norm_relaxedResolvent_sub_sq_le_optimalRhoSq`.
-  (`main.tex:993–1010`):
  `mul_sq_div_le_one_sub_div_sub_sq`, `optimalRhoSq_le_max_linear_quad`.
-  (`main.tex:1012–1059`,
  ,
  ):
  `norm_relaxedResolvent_sub_nearestPointProj_resolvent_le_optimalRho`,
  `norm_relaxedResolvent_sub_singleton_le_optimalRho`,
  `norm_inexactRelaxedResolvent_sub_nearestPointProj_resolvent_le_optimalRho`,
  `norm_inexactRelaxedResolvent_sub_singleton_le_optimalRho`,
  `norm_relaxedResolvent_sub_le_optimalRho_of_invLipschitz`,
  `norm_inexactRelaxedResolvent_sub_le_optimalRho_of_invLipschitz`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2203_10720

/-! ### Closed-Ball Metric Subregularity at Zero -/

section MetricSubregularityAtZero

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [Zero Y]

/-- A set-valued operator $F : X \to \mathcal{P}(Y)$ is *metrically subregular at $\bar{x}$ for
$0$ on $\overline{B}(\bar{x}; \delta)$ with constant $\kappa$* if $0 \in F(\bar{x})$, $\kappa > 0$,
$\delta > 0$, and $\mathrm{infDist}(x, F^{-1}(0)) \le \kappa\,\mathrm{infDist}(0, F(x))$ for every
$x \in \overline{B}(\bar{x}; \delta)$ with $F(x) \neq \varnothing$. -/
def IsSubregularAtZeroOnBall (F : X → Set Y) (xBar : X) (κ δ : ℝ) : Prop :=
  (0 : Y) ∈ F xBar ∧ 0 < κ ∧ 0 < δ ∧
    ∀ x ∈ Metric.closedBall xBar δ, (F x).Nonempty →
      Metric.infDist x (MonotoneOperator.zeroSet F) ≤ κ * Metric.infDist (0 : Y) (F x)

/-- Definitional unfolding of `IsSubregularAtZeroOnBall`. -/
theorem isSubregularAtZeroOnBall_def (F : X → Set Y) (xBar : X) (κ δ : ℝ) :
    IsSubregularAtZeroOnBall F xBar κ δ =
      ((0 : Y) ∈ F xBar ∧ 0 < κ ∧ 0 < δ ∧
        ∀ x ∈ Metric.closedBall xBar δ, (F x).Nonempty →
          Metric.infDist x (MonotoneOperator.zeroSet F) ≤ κ * Metric.infDist (0 : Y) (F x)) :=
  rfl

@[simp, grind =]
theorem isSubregularAtZeroOnBall_iff {F : X → Set Y} {xBar : X} {κ δ : ℝ} :
    IsSubregularAtZeroOnBall F xBar κ δ ↔
      (0 : Y) ∈ F xBar ∧ 0 < κ ∧ 0 < δ ∧
        ∀ x ∈ Metric.closedBall xBar δ, (F x).Nonempty →
          Metric.infDist x (MonotoneOperator.zeroSet F) ≤ κ * Metric.infDist (0 : Y) (F x) :=
  Iff.rfl

/-- Under `IsSubregularAtZeroOnBall F xBar κ δ`, the reference point $\bar{x}$ belongs to
$\mathrm{zer}\, F$. -/
theorem IsSubregularAtZeroOnBall.mem_zeroSet {F : X → Set Y} {xBar : X} {κ δ : ℝ}
    (h : IsSubregularAtZeroOnBall F xBar κ δ) :
    xBar ∈ MonotoneOperator.zeroSet F :=
  h.1

/-- Under `IsSubregularAtZeroOnBall F xBar κ δ`, the zero set $\mathrm{zer}\, F$ is nonempty. -/
theorem IsSubregularAtZeroOnBall.zeroSet_nonempty {F : X → Set Y} {xBar : X} {κ δ : ℝ}
    (h : IsSubregularAtZeroOnBall F xBar κ δ) :
    (MonotoneOperator.zeroSet F).Nonempty :=
  ⟨xBar, h.1⟩

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
private lemma inv_zero_eq_zeroSet (F : X → Set Y) :
    SetValuedMap.inv F (0 : Y) = MonotoneOperator.zeroSet F :=
  rfl

/-- `IsSubregularAtZeroOnBall F xBar κ δ` implies
`VariationalAnalysis.IsMetricallySubregularWithAt F xBar 0 κ`. -/
theorem IsSubregularAtZeroOnBall.isMetricallySubregularWithAt {F : X → Set Y} {xBar : X} {κ δ : ℝ}
    (h : IsSubregularAtZeroOnBall F xBar κ δ) :
    VariationalAnalysis.IsMetricallySubregularWithAt F xBar 0 κ := by
  obtain ⟨hx0, hκ, hδ, hball⟩ := h
  exact VariationalAnalysis.isMetricallySubregularWithAt_iff_closedBall.mpr
    ⟨hx0, hκ.le, δ, hδ, hball⟩

/-- `IsSubregularAtZeroOnBall F xBar κ δ` implies
`VariationalAnalysis.IsMetricallySubregularAt F xBar 0`. -/
theorem IsSubregularAtZeroOnBall.isMetricallySubregularAt {F : X → Set Y} {xBar : X} {κ δ : ℝ}
    (h : IsSubregularAtZeroOnBall F xBar κ δ) :
    VariationalAnalysis.IsMetricallySubregularAt F xBar 0 :=
  ⟨κ, h.isMetricallySubregularWithAt⟩

/-- Under `IsSubregularAtZeroOnBall F xBar κ δ`, the metric subregularity modulus satisfies
$\mathrm{subreg}(F; \bar{x} \mid 0) \le \kappa$. -/
theorem IsSubregularAtZeroOnBall.subregModulus_le {F : X → Set Y} {xBar : X} {κ δ : ℝ}
    (h : IsSubregularAtZeroOnBall F xBar κ δ) :
    VariationalAnalysis.subregModulus F xBar 0 ≤ ENNReal.ofReal κ :=
  VariationalAnalysis.subregModulus_le_ofReal h.isMetricallySubregularWithAt

/-- Extended-distance metric subregularity bound on $\overline{B}(\bar{x}; \delta)$, holding for
all $x \in \overline{B}(\bar{x}; \delta)$ including points where $F(x) = \varnothing$. -/
theorem IsSubregularAtZeroOnBall.infEDist_le {F : X → Set Y} {xBar : X} {κ δ : ℝ}
    (h : IsSubregularAtZeroOnBall F xBar κ δ) {x : X} (hx : x ∈ Metric.closedBall xBar δ) :
    Metric.infEDist x (MonotoneOperator.zeroSet F) ≤
      ENNReal.ofReal κ * Metric.infEDist (0 : Y) (F x) := by
  obtain ⟨hx0, hκ, _, hball⟩ := h
  by_cases hFx : (F x).Nonempty
  · have hzer : (MonotoneOperator.zeroSet F).Nonempty := ⟨xBar, hx0⟩
    have hle := hball x hx hFx
    rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hzer),
      ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hFx), ← Metric.infDist, ← Metric.infDist,
      ← ENNReal.ofReal_mul hκ.le]
    exact ENNReal.ofReal_le_ofReal hle
  · rw [Set.not_nonempty_iff_eq_empty.mp hFx, Metric.infEDist_empty,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hκ).ne']
    exact le_top

/-- Equivalence between `VariationalAnalysis.IsMetricallySubregularAt F xBar 0` and the existence
of positive constants $\kappa, \delta > 0$ satisfying `IsSubregularAtZeroOnBall F xBar κ δ`. -/
theorem isMetricallySubregularAt_zero_iff_exists_isSubregularAtZeroOnBall
    {F : X → Set Y} {xBar : X} :
    VariationalAnalysis.IsMetricallySubregularAt F xBar 0 ↔
      ∃ κ δ : ℝ, IsSubregularAtZeroOnBall F xBar κ δ := by
  rw [VariationalAnalysis.isMetricallySubregularAt_iff_exists_pos_closedBall,
    inv_zero_eq_zeroSet]
  constructor
  · rintro ⟨hx0, κ, hκ, δ, hδ, hball⟩
    exact ⟨κ, δ, hx0, hκ, hδ, hball⟩
  · rintro ⟨κ, δ, hx0, hκ, hδ, hball⟩
    exact ⟨hx0, κ, hκ, δ, hδ, hball⟩

end MetricSubregularityAtZero

/-! ### Resolvent Characterization of Metric Subregularity and Proximal Contraction -/

section ResolventSubregularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma infDist_zero_apply_resolvent_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x : H) :
    Metric.infDist (0 : H) (A (MonotoneOperator.resolvent A γ x)) ≤
      γ⁻¹ * ‖x - MonotoneOperator.resolvent A γ x‖ := by
  have hmem : γ⁻¹ • (x - MonotoneOperator.resolvent A γ x) ∈
      A (MonotoneOperator.resolvent A γ x) := hA.sub_resolvent_mem hγ x
  calc Metric.infDist (0 : H) (A (MonotoneOperator.resolvent A γ x))
      ≤ dist (0 : H) (γ⁻¹ • (x - MonotoneOperator.resolvent A γ x)) :=
        Metric.infDist_le_dist_of_mem hmem
    _ = γ⁻¹ * ‖x - MonotoneOperator.resolvent A γ x‖ := by
        rw [dist_zero_left, norm_smul_of_nonneg (inv_nonneg.mpr hγ.le)]

private lemma norm_sub_resolvent_le_mul_infDist {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) {x : H}
    (hAx : (A x).Nonempty) :
    ‖x - MonotoneOperator.resolvent A γ x‖ ≤ γ * Metric.infDist (0 : H) (A x) := by
  set u := Metric.nearestPointProj (A x) 0
  have hu_mem : u ∈ A x := hA.nearestPointProj_apply_mem hAx 0
  have hu_norm : ‖u‖ = Metric.infDist (0 : H) (A x) :=
    norm_nearestPointProj_apply_zero_eq_infDist hA hAx
  have hres_eq : MonotoneOperator.resolvent A γ (x + γ • u) = x :=
    ((hA.eq_resolvent_iff hγ).mpr ⟨u, hu_mem, rfl⟩).symm
  have hlip : LipschitzWith 1 (MonotoneOperator.resolvent A γ) :=
    (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one
  have hdist := hlip.dist_le_mul (x + γ • u) x
  rw [hres_eq, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
    norm_smul_of_nonneg hγ.le, hu_norm] at hdist
  exact hdist

private lemma infDist_resolvent_zeroSet_le_div_mul_norm_sub {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {κ δ γ : ℝ}
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hγ : 0 < γ) {x : H}
    (hx : MonotoneOperator.resolvent A γ x ∈ Metric.closedBall xBar δ) :
    Metric.infDist (MonotoneOperator.resolvent A γ x) (MonotoneOperator.zeroSet A) ≤
      (κ / γ) * ‖x - MonotoneOperator.resolvent A γ x‖ := by
  obtain ⟨_, hκ, _, hball⟩ := hsub
  set Jx := MonotoneOperator.resolvent A γ x
  have hAJx_ne : (A Jx).Nonempty := ⟨γ⁻¹ • (x - Jx), hA.sub_resolvent_mem hγ x⟩
  calc Metric.infDist Jx (MonotoneOperator.zeroSet A)
      ≤ κ * Metric.infDist (0 : H) (A Jx) := hball Jx hx hAJx_ne
    _ ≤ κ * (γ⁻¹ * ‖x - Jx‖) :=
        mul_le_mul_of_nonneg_left (infDist_zero_apply_resolvent_le hA hγ x) hκ.le
    _ = (κ / γ) * ‖x - Jx‖ := by rw [div_eq_mul_inv, mul_assoc]

/-- Forward closed-ball transfer: if a maximally monotone operator $A$ is metrically subregular at
$\bar{x}$ for $0$ on $\overline{B}(\bar{x}; \delta)$ with constant $\kappa$, then for every
$\gamma > 0$ the single-valued residual $\mathrm{Id} - J_{\gamma A}$ is metrically subregular at
$\bar{x}$ for $0$ on $\overline{B}(\bar{x}; \delta)$ with constant $1 + \kappa / \gamma$. -/
theorem IsSubregularAtZeroOnBall.id_sub_resolvent {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {κ δ γ : ℝ}
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hγ : 0 < γ) :
    IsSubregularAtZeroOnBall
      (MonotoneOperator.ofFun (fun x ↦ x - MonotoneOperator.resolvent A γ x))
      xBar (1 + κ / γ) δ := by
  have hx0 := hsub.1
  have hκ := hsub.2.1
  have hδ := hsub.2.2.1
  have hxFix : MonotoneOperator.resolvent A γ xBar = xBar :=
    (hA.isFixedPt_resolvent_iff hγ).mpr hx0
  have hzer_eq : MonotoneOperator.zeroSet
      (MonotoneOperator.ofFun (fun x ↦ x - MonotoneOperator.resolvent A γ x)) =
      MonotoneOperator.zeroSet A := by
    obtain ⟨h1, h2⟩ := zeroSet_id_sub_resolvent_eq_fixedPoints_and_zeroSet hA hγ
    exact h1.trans h2
  refine ⟨?_, by positivity, hδ, fun x hx _ ↦ ?_⟩
  · simp [hxFix]
  · set Jx := MonotoneOperator.resolvent A γ x
    have hJx_ball : Jx ∈ Metric.closedBall xBar δ := by
      have hsq : ‖Jx - xBar‖ ^ 2 + ‖x - Jx‖ ^ 2 ≤ ‖x - xBar‖ ^ 2 :=
        norm_resolvent_sub_sq_add_norm_sub_resolvent_sq_le hA hγ x hx0
      have hsq_le : ‖Jx - xBar‖ ^ 2 ≤ ‖x - xBar‖ ^ 2 := by
        linarith [sq_nonneg ‖x - Jx‖]
      have hle : ‖Jx - xBar‖ ≤ ‖x - xBar‖ := le_of_sq_le_sq hsq_le (norm_nonneg _)
      rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
      exact hle.trans hx
    have hdist_Jx := infDist_resolvent_zeroSet_le_div_mul_norm_sub hA hsub hγ hJx_ball
    have htri : Metric.infDist x (MonotoneOperator.zeroSet A) ≤
        Metric.infDist Jx (MonotoneOperator.zeroSet A) + ‖x - Jx‖ := by
      simpa [dist_eq_norm] using
        Metric.infDist_le_infDist_add_dist (x := x) (y := Jx) (s := MonotoneOperator.zeroSet A)
    have hinf_rhs : Metric.infDist (0 : H)
        (MonotoneOperator.ofFun (fun y ↦ y - MonotoneOperator.resolvent A γ y) x) = ‖x - Jx‖ := by
      rw [MonotoneOperator.ofFun_def, Metric.infDist_singleton, dist_zero_left]
    rw [hzer_eq, hinf_rhs]
    linarith

/-- Explicit closed-ball bound for `Function.fixedPoints (MonotoneOperator.resolvent A γ)` under
`IsSubregularAtZeroOnBall A xBar κ δ`. -/
theorem IsSubregularAtZeroOnBall.infDist_fixedPoints_resolvent_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {κ δ γ : ℝ}
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hγ : 0 < γ)
    {x : H} (hx : x ∈ Metric.closedBall xBar δ) :
    Metric.infDist x (Function.fixedPoints (MonotoneOperator.resolvent A γ)) ≤
      (1 + κ / γ) * ‖x - MonotoneOperator.resolvent A γ x‖ := by
  have hid := (hsub.id_sub_resolvent hA hγ).2.2.2 x hx (Set.singleton_nonempty _)
  rw [(zeroSet_id_sub_resolvent_eq_fixedPoints_and_zeroSet hA hγ).1,
    MonotoneOperator.ofFun_def, Metric.infDist_singleton, dist_zero_left] at hid
  exact hid

/-- Explicit closed-ball bound for `MonotoneOperator.zeroSet A` in terms of the resolvent residual
`‖x - MonotoneOperator.resolvent A γ x‖` under `IsSubregularAtZeroOnBall A xBar κ δ`. -/
theorem IsSubregularAtZeroOnBall.infDist_zeroSet_le_id_sub_resolvent {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {κ δ γ : ℝ}
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hγ : 0 < γ)
    {x : H} (hx : x ∈ Metric.closedBall xBar δ) :
    Metric.infDist x (MonotoneOperator.zeroSet A) ≤
      (1 + κ / γ) * ‖x - MonotoneOperator.resolvent A γ x‖ := by
  rw [← (zeroSet_id_sub_resolvent_eq_fixedPoints_and_zeroSet hA hγ).2]
  exact hsub.infDist_fixedPoints_resolvent_le hA hγ hx

/-- Equivalence between metric subregularity of a maximally monotone operator $A$ at $\bar{x}$ for
$0$ and metric subregularity of $\mathrm{Id} - J_{\gamma A}$ at $\bar{x}$ for $0$ ($\gamma > 0$). -/
theorem isMetricallySubregularAt_zero_iff_id_sub_resolvent {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {γ : ℝ} (hγ : 0 < γ) :
    VariationalAnalysis.IsMetricallySubregularAt A xBar 0 ↔
      VariationalAnalysis.IsMetricallySubregularAt
        (MonotoneOperator.ofFun (fun x ↦ x - MonotoneOperator.resolvent A γ x)) xBar 0 := by
  rw [isMetricallySubregularAt_zero_iff_exists_isSubregularAtZeroOnBall,
    isMetricallySubregularAt_zero_iff_exists_isSubregularAtZeroOnBall]
  constructor
  · rintro ⟨κ, δ, hsub⟩
    exact ⟨1 + κ / γ, δ, hsub.id_sub_resolvent hA hγ⟩
  · rintro ⟨κ', δ, hx0_id, hκ', hδ, hball⟩
    have hzer_eq : MonotoneOperator.zeroSet
        (MonotoneOperator.ofFun (fun x ↦ x - MonotoneOperator.resolvent A γ x)) =
        MonotoneOperator.zeroSet A := by
      obtain ⟨h1, h2⟩ := zeroSet_id_sub_resolvent_eq_fixedPoints_and_zeroSet hA hγ
      exact h1.trans h2
    have hxBar_zer : xBar ∈ MonotoneOperator.zeroSet A := by
      have hmem : xBar ∈ MonotoneOperator.zeroSet
          (MonotoneOperator.ofFun (fun x ↦ x - MonotoneOperator.resolvent A γ x)) := hx0_id
      rwa [hzer_eq] at hmem
    refine ⟨κ' * γ, δ, hxBar_zer, mul_pos hκ' hγ, hδ, fun x hx hAx ↦ ?_⟩
    have h1 := hball x hx (Set.singleton_nonempty _)
    rw [hzer_eq, MonotoneOperator.ofFun_def, Metric.infDist_singleton, dist_zero_left] at h1
    have h2 := norm_sub_resolvent_le_mul_infDist hA hγ hAx
    calc Metric.infDist x (MonotoneOperator.zeroSet A)
        ≤ κ' * ‖x - MonotoneOperator.resolvent A γ x‖ := h1
      _ ≤ κ' * (γ * Metric.infDist (0 : H) (A x)) := mul_le_mul_of_nonneg_left h2 hκ'.le
      _ = (κ' * γ) * Metric.infDist (0 : H) (A x) := (mul_assoc κ' γ _).symm

/-- Proximal distance contraction under metric subregularity: if $A$ is maximally monotone and
metrically subregular at $\bar{x}$ for $0$ on $\overline{B}(\bar{x}; \delta)$ with constant
$\kappa$, $\gamma > 0$, and $J_{\gamma A} x \in \overline{B}(\bar{x}; \delta)$, then
$\mathrm{infDist}(J_{\gamma A} x, \mathrm{zer}\, A) \le (1 + \gamma^2 / \kappa^2)^{-1/2}
\mathrm{infDist}(x, \mathrm{zer}\, A)$. -/
theorem infDist_resolvent_zeroSet_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {κ δ γ : ℝ}
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hγ : 0 < γ) {x : H}
    (hx : MonotoneOperator.resolvent A γ x ∈ Metric.closedBall xBar δ) :
    Metric.infDist (MonotoneOperator.resolvent A γ x) (MonotoneOperator.zeroSet A) ≤
      1 / Real.sqrt (1 + γ ^ 2 / κ ^ 2) * Metric.infDist x (MonotoneOperator.zeroSet A) := by
  have hκ := hsub.2.1
  have hzer := hsub.zeroSet_nonempty
  set Jx := MonotoneOperator.resolvent A γ x
  set Px := Metric.nearestPointProj (MonotoneOperator.zeroSet A) x
  have hPx_mem : Px ∈ MonotoneOperator.zeroSet A := hA.nearestPointProj_zeroSet_mem hzer x
  have hPx_norm : ‖x - Px‖ = Metric.infDist x (MonotoneOperator.zeroSet A) :=
    norm_sub_nearestPointProj_zeroSet_eq_infDist hA hzer x
  have hd_Jx : Metric.infDist Jx (MonotoneOperator.zeroSet A) ≤ (κ / γ) * ‖x - Jx‖ :=
    infDist_resolvent_zeroSet_le_div_mul_norm_sub hA hsub hγ hx
  have hd_Jx_sq : Metric.infDist Jx (MonotoneOperator.zeroSet A) ^ 2 ≤
      (κ ^ 2 / γ ^ 2) * ‖x - Jx‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ Metric.infDist_nonneg hd_Jx 2
    rwa [mul_pow, div_pow] at hpow
  have hfne : ‖Jx - Px‖ ^ 2 + ‖x - Jx‖ ^ 2 ≤ ‖x - Px‖ ^ 2 :=
    norm_resolvent_sub_sq_add_norm_sub_resolvent_sq_le hA hγ x hPx_mem
  have hJx_Px : Metric.infDist Jx (MonotoneOperator.zeroSet A) ^ 2 ≤ ‖Jx - Px‖ ^ 2 := by
    have hle : Metric.infDist Jx (MonotoneOperator.zeroSet A) ≤ ‖Jx - Px‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hPx_mem
    exact pow_le_pow_left₀ Metric.infDist_nonneg hle 2
  have hcomb : (1 + κ ^ 2 / γ ^ 2) * Metric.infDist Jx (MonotoneOperator.zeroSet A) ^ 2 ≤
      (κ ^ 2 / γ ^ 2) * Metric.infDist x (MonotoneOperator.zeroSet A) ^ 2 := by
    have hstep1 : ‖x - Jx‖ ^ 2 ≤
        Metric.infDist x (MonotoneOperator.zeroSet A) ^ 2 -
          Metric.infDist Jx (MonotoneOperator.zeroSet A) ^ 2 := by
      rw [← hPx_norm]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep1 (show 0 ≤ κ ^ 2 / γ ^ 2 by positivity)
    linarith
  have hpos_den : 0 < 1 + γ ^ 2 / κ ^ 2 := by positivity
  have hpos_lhs : 0 < 1 + κ ^ 2 / γ ^ 2 := by positivity
  have hrat : (κ ^ 2 / γ ^ 2) / (1 + κ ^ 2 / γ ^ 2) = 1 / (1 + γ ^ 2 / κ ^ 2) := by
    have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ.ne'
    have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ.ne'
    field_simp [hκ2, hγ2, hpos_den.ne', hpos_lhs.ne']
    ring
  have hsq_final : Metric.infDist Jx (MonotoneOperator.zeroSet A) ^ 2 ≤
      (1 / Real.sqrt (1 + γ ^ 2 / κ ^ 2) * Metric.infDist x (MonotoneOperator.zeroSet A)) ^ 2 := by
    have hdiv : Metric.infDist Jx (MonotoneOperator.zeroSet A) ^ 2 ≤
        ((κ ^ 2 / γ ^ 2) / (1 + κ ^ 2 / γ ^ 2)) *
          Metric.infDist x (MonotoneOperator.zeroSet A) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos_lhs]
      linarith
    rw [hrat] at hdiv
    rwa [mul_pow, div_pow, one_pow, Real.sq_sqrt hpos_den.le]
  exact le_of_sq_le_sq hsq_final
    (mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) Metric.infDist_nonneg)

end ResolventSubregularity

/-! ### Upper Contraction Factor for Relaxed Resolvents -/

section SubregUpperBound

/-- Upper contraction factor
$\rho = \bigl(1 - \lambda(2 - \lambda)\frac{1}{(1 + \kappa / \gamma)^2}\bigr)^{1/2}$ for a relaxed
resolvent step under metric subregularity. -/
noncomputable def subregUpperRho (lam κ γ : ℝ) : ℝ :=
  (1 - lam * (2 - lam) * (1 / (1 + κ / γ) ^ 2)) ^ ((1 : ℝ) / 2)

/-- Definitional unfolding of `subregUpperRho`. -/
theorem subregUpperRho_def (lam κ γ : ℝ) :
    subregUpperRho lam κ γ = (1 - lam * (2 - lam) * (1 / (1 + κ / γ) ^ 2)) ^ ((1 : ℝ) / 2) :=
  rfl

/-- `subregUpperRho` expressed via `Real.sqrt`. -/
theorem subregUpperRho_eq_sqrt (lam κ γ : ℝ) :
    subregUpperRho lam κ γ = Real.sqrt (1 - lam * (2 - lam) * (1 / (1 + κ / γ) ^ 2)) := by
  rw [subregUpperRho_def, Real.sqrt_eq_rpow]

private lemma subregUpperRho_radicand_mem_Ioo {lam κ γ : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hκ : 0 < κ) (hγ : 0 < γ) :
    1 - lam * (2 - lam) * (1 / (1 + κ / γ) ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : 1 < 1 + κ / γ := lt_add_of_pos_right 1 (div_pos hκ hγ)
  have hsq : 1 < (1 + κ / γ) ^ 2 := by nlinarith
  have hinv_pos : 0 < 1 / (1 + κ / γ) ^ 2 := by positivity
  have hinv_lt : 1 / (1 + κ / γ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
  have hlam_pos : 0 < lam * (2 - lam) := mul_pos hlam.1 (sub_pos.mpr hlam.2)
  have hlam_le : lam * (2 - lam) ≤ 1 := by nlinarith [sq_nonneg (1 - lam)]
  refine ⟨?_, ?_⟩
  · have hprod_lt : lam * (2 - lam) * (1 / (1 + κ / γ) ^ 2) < 1 := by
      calc lam * (2 - lam) * (1 / (1 + κ / γ) ^ 2)
          ≤ 1 * (1 / (1 + κ / γ) ^ 2) := mul_le_mul_of_nonneg_right hlam_le hinv_pos.le
        _ < 1 := by simpa using hinv_lt
    linarith
  · linarith [mul_pos hlam_pos hinv_pos]

private lemma subregUpperRho_radicand_mem_Icc {lam κ γ : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 2)
    (hκ : 0 < κ) (hγ : 0 < γ) :
    1 - lam * (2 - lam) * (1 / (1 + κ / γ) ^ 2) ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : 1 < 1 + κ / γ := lt_add_of_pos_right 1 (div_pos hκ hγ)
  have hsq : 1 < (1 + κ / γ) ^ 2 := by nlinarith
  have hinv_nn : 0 ≤ 1 / (1 + κ / γ) ^ 2 := by positivity
  have hinv_le : 1 / (1 + κ / γ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hsq.le
  have hlam_nn : 0 ≤ lam * (2 - lam) := mul_nonneg hlam.1 (sub_nonneg.mpr hlam.2)
  have hlam_le : lam * (2 - lam) ≤ 1 := by nlinarith [sq_nonneg (1 - lam)]
  refine ⟨?_, ?_⟩
  · have hprod_le : lam * (2 - lam) * (1 / (1 + κ / γ) ^ 2) ≤ 1 := by
      calc lam * (2 - lam) * (1 / (1 + κ / γ) ^ 2)
          ≤ 1 * (1 / (1 + κ / γ) ^ 2) := mul_le_mul_of_nonneg_right hlam_le hinv_nn
        _ ≤ 1 := by simpa using hinv_le
    linarith
  · linarith [mul_nonneg hlam_nn hinv_nn]

/-- For $\lambda \in (0, 2)$, $\kappa > 0$, and $\gamma > 0$, `subregUpperRho lam κ γ ∈ (0, 1)`. -/
theorem subregUpperRho_mem_Ioo {lam κ γ : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hκ : 0 < κ) (hγ : 0 < γ) :
    subregUpperRho lam κ γ ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hrad_pos, hrad_lt⟩ := subregUpperRho_radicand_mem_Ioo hlam hκ hγ
  rw [subregUpperRho_eq_sqrt]
  exact ⟨Real.sqrt_pos.mpr hrad_pos, (Real.sqrt_lt_sqrt hrad_pos.le hrad_lt).trans_eq Real.sqrt_one⟩

/-- For $\lambda \in [0, 2]$, $\kappa > 0$, and $\gamma > 0$, `subregUpperRho lam κ γ ∈ [0, 1]`. -/
theorem subregUpperRho_mem_Icc {lam κ γ : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 2)
    (hκ : 0 < κ) (hγ : 0 < γ) :
    subregUpperRho lam κ γ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hrad_nn, hrad_le⟩ := subregUpperRho_radicand_mem_Icc hlam hκ hγ
  rw [subregUpperRho_eq_sqrt]
  exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hrad_le).trans_eq Real.sqrt_one⟩

section HilbertSubregUpperBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact relaxed-resolvent contraction to $P_{\mathrm{zer}\, A}(x)$ under metric subregularity:
for maximally monotone $A$, $\lambda \in [0, 2]$, $\gamma > 0$, and
$J_{\gamma A} x \in \overline{B}(\bar{x}; \delta)$,
$\|y_x - P_{\mathrm{zer}\, A}(x)\| \le \rho \|x - P_{\mathrm{zer}\, A}(x)\|$. -/
theorem norm_relaxedResolvent_sub_nearestPointProj_le_subregUpperRho {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {κ δ γ lam : ℝ}
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hγ : 0 < γ)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 2) {x : H}
    (hx : MonotoneOperator.resolvent A γ x ∈ Metric.closedBall xBar δ) :
    ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x -
        Metric.nearestPointProj (MonotoneOperator.zeroSet A) x‖ ≤
      subregUpperRho lam κ γ * ‖x - Metric.nearestPointProj (MonotoneOperator.zeroSet A) x‖ := by
  have hκ := hsub.2.1
  have hzer := hsub.zeroSet_nonempty
  set Jx := MonotoneOperator.resolvent A γ x
  set Px := Metric.nearestPointProj (MonotoneOperator.zeroSet A) x
  set PJx := Metric.nearestPointProj (MonotoneOperator.zeroSet A) Jx
  have hPx_mem : Px ∈ MonotoneOperator.zeroSet A := hA.nearestPointProj_zeroSet_mem hzer x
  have hPJx_mem : PJx ∈ MonotoneOperator.zeroSet A := hA.nearestPointProj_zeroSet_mem hzer Jx
  have hJx_dist : ‖Jx - PJx‖ ≤ (κ / γ) * ‖x - Jx‖ := by
    rw [norm_sub_nearestPointProj_zeroSet_eq_infDist hA hzer Jx]
    exact infDist_resolvent_zeroSet_le_div_mul_norm_sub hA hsub hγ hx
  have hx_Px_le : ‖x - Px‖ ≤ (1 + κ / γ) * ‖x - Jx‖ := by
    have h1 : ‖x - Px‖ ≤ ‖x - PJx‖ := by
      rw [norm_sub_nearestPointProj_zeroSet_eq_infDist hA hzer x]
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hPJx_mem
    have h2 : ‖x - PJx‖ ≤ ‖x - Jx‖ + ‖Jx - PJx‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x - Jx) (Jx - PJx)
    linarith
  have hpos_fac : 0 < 1 + κ / γ := by positivity
  have hx_Px_sq : 1 / (1 + κ / γ) ^ 2 * ‖x - Px‖ ^ 2 ≤ ‖x - Jx‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hx_Px_le 2
    rw [mul_pow] at hsq
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hpos_fac 2)]
    linarith
  have hyx_sq : ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - Px‖ ^ 2 ≤
      ‖x - Px‖ ^ 2 - lam * (2 - lam) * ‖x - Jx‖ ^ 2 :=
    norm_relaxedResolvent_sub_sq_le hA hlam.1 hγ x hPx_mem
  have hlam_nn : 0 ≤ lam * (2 - lam) := mul_nonneg hlam.1 (sub_nonneg.mpr hlam.2)
  have hcomb : ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - Px‖ ^ 2 ≤
      (1 - lam * (2 - lam) * (1 / (1 + κ / γ) ^ 2)) * ‖x - Px‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hx_Px_sq hlam_nn
    linarith
  obtain ⟨hrad_nn, _⟩ := subregUpperRho_radicand_mem_Icc hlam hκ hγ
  have hrho_nn : 0 ≤ subregUpperRho lam κ γ := (subregUpperRho_mem_Icc hlam hκ hγ).1
  have hrhs_sq : (subregUpperRho lam κ γ * ‖x - Px‖) ^ 2 =
      (1 - lam * (2 - lam) * (1 / (1 + κ / γ) ^ 2)) * ‖x - Px‖ ^ 2 := by
    rw [mul_pow, subregUpperRho_eq_sqrt, Real.sq_sqrt hrad_nn]
  rw [← hrhs_sq] at hcomb
  exact le_of_sq_le_sq hcomb (mul_nonneg hrho_nn (norm_nonneg _))

/-- Distance-to-zeros corollary of `norm_relaxedResolvent_sub_nearestPointProj_le_subregUpperRho`
for $\lambda \in [0, 2]$. -/
theorem infDist_relaxedResolvent_zeroSet_le_subregUpperRho {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {κ δ γ lam : ℝ}
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hγ : 0 < γ)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 2) {x : H}
    (hx : MonotoneOperator.resolvent A γ x ∈ Metric.closedBall xBar δ) :
    Metric.infDist (krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x)
        (MonotoneOperator.zeroSet A) ≤
      subregUpperRho lam κ γ * Metric.infDist x (MonotoneOperator.zeroSet A) := by
  have hzer := hsub.zeroSet_nonempty
  have hPx_mem := hA.nearestPointProj_zeroSet_mem hzer x
  calc Metric.infDist (krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x)
        (MonotoneOperator.zeroSet A)
      ≤ ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x -
          Metric.nearestPointProj (MonotoneOperator.zeroSet A) x‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hPx_mem
    _ ≤ subregUpperRho lam κ γ * ‖x - Metric.nearestPointProj (MonotoneOperator.zeroSet A) x‖ :=
        norm_relaxedResolvent_sub_nearestPointProj_le_subregUpperRho hA hsub hγ hlam hx
    _ = subregUpperRho lam κ γ * Metric.infDist x (MonotoneOperator.zeroSet A) := by
        rw [norm_sub_nearestPointProj_zeroSet_eq_infDist hA hzer x]

/-- Inexact relaxed-resolvent contraction to $P_{\mathrm{zer}\, A}(x)$ under metric subregularity
and relative step-error control $\|e\| \le \varepsilon \|x - z_x\|$ with $\eta \varepsilon < 1$. -/
theorem norm_inexactRelaxedResolvent_sub_nearestPointProj_le_subregUpperRho {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {κ δ γ lam η ε : ℝ}
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hγ : 0 < γ)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 2) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hηε : η * ε < 1)
    {x e : H} (hx : MonotoneOperator.resolvent A γ x ∈ Metric.closedBall xBar δ)
    (he : ‖e‖ ≤ ε * ‖x - inexactRelaxedStep lam η (MonotoneOperator.resolvent A γ) x e‖) :
    ‖inexactRelaxedStep lam η (MonotoneOperator.resolvent A γ) x e -
        Metric.nearestPointProj (MonotoneOperator.zeroSet A) x‖ ≤
      (subregUpperRho lam κ γ + η * ε) / (1 - η * ε) *
        ‖x - Metric.nearestPointProj (MonotoneOperator.zeroSet A) x‖ :=
  norm_inexactRelaxedStep_sub_le hη hε hηε he
    (norm_relaxedResolvent_sub_nearestPointProj_le_subregUpperRho hA hsub hγ hlam hx)

end HilbertSubregUpperBound

end SubregUpperBound

/-! ### Lipschitz Continuity of the Inverse at Zero and Continuous Monotone Real Maps -/

section InvLipschitzAndRealExample

section InvLipschitzDefs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- For a set-valued operator $F : X \to \mathcal{P}(Y)$ between normed groups, $F^{-1}$ is
*Lipschitz continuous at $0$ on $\overline{B}(0; \tau)$ with modulus $\alpha \ge 0$* around
$\bar{x}$ if $F^{-1}(0) = \{\bar{x}\}$, $\tau > 0$, and $\|x - \bar{x}\| \le \alpha \|w\|$ whenever
$w \in F(x)$ and $w \in \overline{B}(0; \tau)$. -/
def IsInvLipschitzAtZeroOnBall (F : X → Set Y) (xBar : X) (α τ : ℝ) : Prop :=
  MonotoneOperator.zeroSet F = {xBar} ∧ 0 ≤ α ∧ 0 < τ ∧
    ∀ x w, w ∈ F x → w ∈ Metric.closedBall (0 : Y) τ → ‖x - xBar‖ ≤ α * ‖w‖

/-- Definitional unfolding of `IsInvLipschitzAtZeroOnBall`. -/
theorem isInvLipschitzAtZeroOnBall_def (F : X → Set Y) (xBar : X) (α τ : ℝ) :
    IsInvLipschitzAtZeroOnBall F xBar α τ =
      (MonotoneOperator.zeroSet F = {xBar} ∧ 0 ≤ α ∧ 0 < τ ∧
        ∀ x w, w ∈ F x → w ∈ Metric.closedBall (0 : Y) τ → ‖x - xBar‖ ≤ α * ‖w‖) :=
  rfl

@[simp, grind =]
theorem isInvLipschitzAtZeroOnBall_iff {F : X → Set Y} {xBar : X} {α τ : ℝ} :
    IsInvLipschitzAtZeroOnBall F xBar α τ ↔
      MonotoneOperator.zeroSet F = {xBar} ∧ 0 ≤ α ∧ 0 < τ ∧
        ∀ x w, w ∈ F x → w ∈ Metric.closedBall (0 : Y) τ → ‖x - xBar‖ ≤ α * ‖w‖ :=
  Iff.rfl

/-- $F^{-1}$ is *Lipschitz continuous at $0$ with modulus $\alpha \ge 0$* around $\bar{x}$ if there
exists $\tau > 0$ satisfying `IsInvLipschitzAtZeroOnBall F xBar α τ`. -/
def IsInvLipschitzAtZeroWith (F : X → Set Y) (xBar : X) (α : ℝ) : Prop :=
  ∃ τ : ℝ, IsInvLipschitzAtZeroOnBall F xBar α τ

/-- Definitional unfolding of `IsInvLipschitzAtZeroWith`. -/
theorem isInvLipschitzAtZeroWith_def (F : X → Set Y) (xBar : X) (α : ℝ) :
    IsInvLipschitzAtZeroWith F xBar α = ∃ τ : ℝ, IsInvLipschitzAtZeroOnBall F xBar α τ :=
  rfl

@[simp, grind =]
theorem isInvLipschitzAtZeroWith_iff {F : X → Set Y} {xBar : X} {α : ℝ} :
    IsInvLipschitzAtZeroWith F xBar α ↔ ∃ τ : ℝ, IsInvLipschitzAtZeroOnBall F xBar α τ :=
  Iff.rfl

/-- $F^{-1}$ is *Lipschitz continuous at $0$ with a positive modulus* around $\bar{x}$ if there
exists $\alpha > 0$ satisfying `IsInvLipschitzAtZeroWith F xBar α`. -/
def IsInvLipschitzAtZeroPos (F : X → Set Y) (xBar : X) : Prop :=
  ∃ α > (0 : ℝ), IsInvLipschitzAtZeroWith F xBar α

/-- Definitional unfolding of `IsInvLipschitzAtZeroPos`. -/
theorem isInvLipschitzAtZeroPos_def (F : X → Set Y) (xBar : X) :
    IsInvLipschitzAtZeroPos F xBar = ∃ α > (0 : ℝ), IsInvLipschitzAtZeroWith F xBar α :=
  rfl

@[simp, grind =]
theorem isInvLipschitzAtZeroPos_iff {F : X → Set Y} {xBar : X} :
    IsInvLipschitzAtZeroPos F xBar ↔ ∃ α > (0 : ℝ), IsInvLipschitzAtZeroWith F xBar α :=
  Iff.rfl

end InvLipschitzDefs

section HilbertInvLipschitzToSubreg

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If $A$ is maximally monotone on a real Hilbert space and $A^{-1}$ is Lipschitz continuous at $0$
on $\overline{B}(0; \tau)$ with positive modulus $\alpha > 0$, then $A$ is metrically subregular at
$\bar{x}$ for $0$ on $\overline{B}(\bar{x}; \alpha \tau)$ with constant $\alpha$. -/
theorem IsInvLipschitzAtZeroOnBall.isSubregularAtZeroOnBall {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {α τ : ℝ}
    (hLip : IsInvLipschitzAtZeroOnBall A xBar α τ) (hα : 0 < α) :
    IsSubregularAtZeroOnBall A xBar α (α * τ) := by
  obtain ⟨hzer_eq, _, hτ, hbound⟩ := hLip
  have hxBar_mem : (0 : H) ∈ A xBar := by
    have : xBar ∈ MonotoneOperator.zeroSet A := hzer_eq.symm ▸ Set.mem_singleton xBar
    exact this
  refine ⟨hxBar_mem, hα, mul_pos hα hτ, fun x hx hAx ↦ ?_⟩
  rw [hzer_eq, Metric.infDist_singleton, dist_eq_norm]
  set y := Metric.nearestPointProj (A x) 0
  have hy_mem : y ∈ A x := hA.nearestPointProj_apply_mem hAx 0
  have hy_norm : ‖y‖ = Metric.infDist (0 : H) (A x) :=
    norm_nearestPointProj_apply_zero_eq_infDist hA hAx
  by_cases hy_ball : y ∈ Metric.closedBall (0 : H) τ
  · exact (hbound x y hy_mem hy_ball).trans_eq (by rw [hy_norm])
  · have hy_gt : τ < ‖y‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy_ball
      exact hy_ball
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    calc ‖x - xBar‖ ≤ α * τ := hx
      _ ≤ α * ‖y‖ := mul_le_mul_of_nonneg_left hy_gt.le hα.le
      _ = α * Metric.infDist (0 : H) (A x) := by rw [hy_norm]

/-- Under `IsInvLipschitzAtZeroOnBall A xBar α τ` with $\alpha > 0$ for maximally monotone $A$,
$\mathrm{subreg}(A; \bar{x} \mid 0) \le \alpha$. -/
theorem IsInvLipschitzAtZeroOnBall.subregModulus_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {α τ : ℝ}
    (hLip : IsInvLipschitzAtZeroOnBall A xBar α τ) (hα : 0 < α) :
    VariationalAnalysis.subregModulus A xBar 0 ≤ ENNReal.ofReal α :=
  (hLip.isSubregularAtZeroOnBall hA hα).subregModulus_le

/-- If $A$ is maximally monotone on a real Hilbert space and $A^{-1}$ is Lipschitz continuous at $0$
with a positive modulus around $\bar{x}$, then $A$ is metrically subregular at $\bar{x}$ for $0$. -/
theorem IsInvLipschitzAtZeroPos.isMetricallySubregularAt {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H}
    (hLip : IsInvLipschitzAtZeroPos A xBar) :
    VariationalAnalysis.IsMetricallySubregularAt A xBar 0 := by
  obtain ⟨α, hα, τ, hball⟩ := hLip
  exact (hball.isSubregularAtZeroOnBall hA hα).isMetricallySubregularAt

/-- For any maximally monotone operator $A : H \to \mathcal{P}(H)$ on a real Hilbert space,
equivalence between metric subregularity of $A$ at $\bar{x}$ for $0$ and Lipschitz continuity of
$A^{-1}$ at $0$ with a positive modulus around $\bar{x}$ holds if and only if metric subregularity
of $A$ at $\bar{x}$ for $0$ implies `IsInvLipschitzAtZeroPos A xBar`. -/
theorem isMetricallySubregularAt_iff_isInvLipschitzAtZeroPos_iff_imp {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} :
    (VariationalAnalysis.IsMetricallySubregularAt A xBar 0 ↔ IsInvLipschitzAtZeroPos A xBar) ↔
      (VariationalAnalysis.IsMetricallySubregularAt A xBar 0 → IsInvLipschitzAtZeroPos A xBar) :=
  ⟨Iff.mp, fun h ↦ ⟨h, fun hLip ↦ hLip.isMetricallySubregularAt hA⟩⟩

end HilbertInvLipschitzToSubreg

section RealMonotoneExample

private lemma real_inner_eq_mul (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  calc ⟪a, b⟫_ℝ = ⟪a • (1 : ℝ), b • (1 : ℝ)⟫_ℝ := by simp
    _ = a * (b * ⟪(1 : ℝ), (1 : ℝ)⟫_ℝ) := by rw [real_inner_smul_left, real_inner_smul_right]
    _ = a * b := by rw [real_inner_self_eq_norm_sq, norm_one]; ring

/-- On $\mathbb{R}$, inner-product operator monotonicity `IsMonotoneOperator f` is equivalent to
order monotonicity `Monotone f`. -/
theorem isMonotoneOperator_real_iff_monotone {f : ℝ → ℝ} :
    IsMonotoneOperator f ↔ Monotone f := by
  rw [isMonotoneOperator_iff]
  constructor
  · intro h x y hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hineq := h y x
      rw [real_inner_eq_mul] at hineq
      have hpos : 0 < y - x := sub_pos.mpr hlt
      have hnn : 0 ≤ f y - f x := nonneg_of_mul_nonneg_left hineq hpos
      exact sub_nonneg.mp hnn
  · intro hmono x y
    rw [real_inner_eq_mul]
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hxy)) (sub_nonpos.mpr hxy)
    · exact mul_nonneg (sub_nonneg.mpr (hmono hyx)) (sub_nonneg.mpr hyx)

/-- Every continuous order-monotone function $f : \mathbb{R} \to \mathbb{R}$ defines a maximally
monotone operator `MonotoneOperator.ofFun f`. -/
theorem isMaximalMonotone_ofFun_real {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun f) :=
  MonotoneOperator.isMaximalMonotone_ofFun_of_continuous
    (isMonotoneOperator_real_iff_monotone.mpr hf_mono) hf_cont

/-- For any continuous order-monotone function $f : \mathbb{R} \to \mathbb{R}$ with unique zero
$f^{-1}(\{0\}) = \{\bar{x}\}$ and every $\varepsilon > 0$, there exists $\delta > 0$ such that
$f(x) \in \overline{B}(0; \delta)$ implies $x \in \overline{B}(\bar{x}; \varepsilon)$. -/
theorem exists_closedBall_preimage_subset_of_continuous_monotone {f : ℝ → ℝ} {xBar : ℝ}
    (hf_cont : Continuous f) (hf_mono : Monotone f) (hzer : f ⁻¹' {0} = {xBar}) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x : ℝ,
      f x ∈ Metric.closedBall (0 : ℝ) δ → x ∈ Metric.closedBall xBar ε := by
  intro ε hε
  by_contra hnot
  push Not at hnot
  choose x hx_f hx_out using fun n : ℕ ↦
    hnot (1 / ((n : ℝ) + 1)) (by positivity)
  have hfx_lim : Tendsto (fun n : ℕ ↦ f (x n)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hn := hx_f n
    rw [Metric.mem_closedBall, dist_zero_right] at hn
    simpa using hn
  have hxBar0 : f xBar = 0 := by
    have hmem : xBar ∈ f ⁻¹' {0} := hzer.symm ▸ Set.mem_singleton xBar
    exact hmem
  have hleft_neg : f (xBar - 1) < 0 := by
    have hne : f (xBar - 1) ≠ 0 := fun h0 ↦ by
      have : xBar - 1 ∈ f ⁻¹' {0} := h0
      rw [hzer, Set.mem_singleton_iff] at this
      linarith
    exact lt_of_le_of_ne (hxBar0 ▸ hf_mono (by linarith)) hne
  have hright_pos : 0 < f (xBar + 1) := by
    have hne : f (xBar + 1) ≠ 0 := fun h0 ↦ by
      have : xBar + 1 ∈ f ⁻¹' {0} := h0
      rw [hzer, Set.mem_singleton_iff] at this
      linarith
    exact lt_of_le_of_ne (hxBar0 ▸ hf_mono (by linarith)) hne.symm
  have hev_in : ∀ᶠ n : ℕ in atTop, x n ∈ Set.Icc (xBar - 1) (xBar + 1) := by
    have hev_gt := (tendsto_order.mp hfx_lim).1 (f (xBar - 1)) hleft_neg
    have hev_lt := (tendsto_order.mp hfx_lim).2 (f (xBar + 1)) hright_pos
    filter_upwards [hev_gt, hev_lt] with n hgt hlt
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      linarith [hf_mono hle.le]
    · by_contra hge
      push Not at hge
      linarith [hf_mono hge.le]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_in
  obtain ⟨xHat, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_Icc (a := xBar - 1) (b := xBar + 1)).tendsto_subseq fun n : ℕ ↦
      hN (n + N) (Nat.le_add_left N n)
  have hshift_φ : StrictMono (fun n : ℕ ↦ φ n + N) := fun i j hij ↦
    Nat.add_lt_add_right (hφ_mono hij) N
  have hfxHat : f xHat = 0 := by
    have h1 : Tendsto (fun n : ℕ ↦ f (x (φ n + N))) atTop (𝓝 (f xHat)) :=
      (hf_cont.tendsto xHat).comp hφ_lim
    have h2 : Tendsto (fun n : ℕ ↦ f (x (φ n + N))) atTop (𝓝 0) :=
      hfx_lim.comp hshift_φ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hxHat_eq : xHat = xBar := by
    have : xHat ∈ f ⁻¹' {0} := hfxHat
    rwa [hzer, Set.mem_singleton_iff] at this
  rw [hxHat_eq] at hφ_lim
  have hev_ball : ∀ᶠ n : ℕ in atTop, x (φ n + N) ∈ Metric.ball xBar ε :=
    hφ_lim (Metric.ball_mem_nhds xBar hε)
  obtain ⟨m, hm⟩ := hev_ball.exists
  exact hx_out (φ m + N) (Metric.ball_subset_closedBall hm)

/-- For any continuous order-monotone function $f : \mathbb{R} \to \mathbb{R}$ with singleton zero
set $f^{-1}(\{0\}) = \{\bar{x}\}$, metric subregularity of $f$ at $\bar{x}$ for $0$ is equivalent
to Lipschitz continuity of $f^{-1}$ at $0$ with a positive modulus. -/
theorem isMetricallySubregularAt_ofFun_real_iff_isInvLipschitzAtZeroPos {f : ℝ → ℝ} {xBar : ℝ}
    (hf_cont : Continuous f) (hf_mono : Monotone f) (hzer : f ⁻¹' {0} = {xBar}) :
    VariationalAnalysis.IsMetricallySubregularAt (MonotoneOperator.ofFun f) xBar 0 ↔
      IsInvLipschitzAtZeroPos (MonotoneOperator.ofFun f) xBar := by
  have hA : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun f) :=
    isMaximalMonotone_ofFun_real hf_cont hf_mono
  have hzer_op : MonotoneOperator.zeroSet (MonotoneOperator.ofFun f) = {xBar} := by
    rw [MonotoneOperator.zeroSet_ofFun]
    exact hzer
  constructor
  · intro hsub
    obtain ⟨κ, δ, _, hκ, hδ, hball⟩ :=
      isMetricallySubregularAt_zero_iff_exists_isSubregularAtZeroOnBall.mp hsub
    obtain ⟨δ', hδ', hpre⟩ :=
      exists_closedBall_preimage_subset_of_continuous_monotone hf_cont hf_mono hzer δ hδ
    refine ⟨κ, hκ, δ', hzer_op, hκ.le, hδ', fun x w hw hw_ball ↦ ?_⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hw
    subst hw
    have hx_ball : x ∈ Metric.closedBall xBar δ := hpre x hw_ball
    have hineq := hball x hx_ball (Set.singleton_nonempty _)
    rw [hzer_op, MonotoneOperator.ofFun_def, Metric.infDist_singleton, Metric.infDist_singleton,
      dist_eq_norm, dist_zero_left] at hineq
    exact hineq
  · exact fun hLip ↦ hLip.isMetricallySubregularAt hA

end RealMonotoneExample

end InvLipschitzAndRealExample

/-! ### Optimal Contraction Bounds for Generalized Proximal Point Steps -/

section OptimalBounds

/-- Piecewise squared optimal contraction factor:
$(1 - \lambda / (t + 1))^2$ when $\lambda \le 1 - t^2$, and
$1 - \lambda(2 - \lambda)\frac{1}{1 + t^2}$ when $1 - t^2 < \lambda$. -/
noncomputable def optimalRhoSqPiecewise (lam t : ℝ) : ℝ :=
  if lam ≤ 1 - t ^ 2 then (1 - lam / (t + 1)) ^ 2 else 1 - lam * (2 - lam) * (1 / (1 + t ^ 2))

/-- Definitional unfolding of `optimalRhoSqPiecewise`. -/
theorem optimalRhoSqPiecewise_def (lam t : ℝ) :
    optimalRhoSqPiecewise lam t =
      if lam ≤ 1 - t ^ 2 then (1 - lam / (t + 1)) ^ 2
      else 1 - lam * (2 - lam) * (1 / (1 + t ^ 2)) :=
  rfl

/-- Maximum-form squared optimal contraction factor
$\max\{(1 - \lambda / (t + 1))^2,\, 1 - \lambda(2 - \lambda)\frac{1}{1 + t^2}\}$. -/
noncomputable def optimalRhoSq (lam t : ℝ) : ℝ :=
  max ((1 - lam / (t + 1)) ^ 2) (1 - lam * (2 - lam) * (1 / (1 + t ^ 2)))

/-- Definitional unfolding of `optimalRhoSq`. -/
theorem optimalRhoSq_def (lam t : ℝ) :
    optimalRhoSq lam t =
      max ((1 - lam / (t + 1)) ^ 2) (1 - lam * (2 - lam) * (1 / (1 + t ^ 2))) :=
  rfl

/-- Optimal contraction factor
$\rho = \max\{(1 - \lambda / (t + 1))^2,\, 1 - \lambda(2 - \lambda)\frac{1}{1 + t^2}\}^{1/2}$. -/
noncomputable def optimalRho (lam t : ℝ) : ℝ :=
  optimalRhoSq lam t ^ ((1 : ℝ) / 2)

/-- Definitional unfolding of `optimalRho`. -/
theorem optimalRho_def (lam t : ℝ) :
    optimalRho lam t = optimalRhoSq lam t ^ ((1 : ℝ) / 2) :=
  rfl

/-- `optimalRho` expressed via `Real.sqrt`. -/
theorem optimalRho_eq_sqrt (lam t : ℝ) :
    optimalRho lam t = Real.sqrt (optimalRhoSq lam t) := by
  rw [optimalRho_def, Real.sqrt_eq_rpow]

/-- Strict rate comparison: for $\lambda \in (0, 2)$, $\kappa > 0$, and $\gamma > 0$,
`optimalRhoSq lam (κ / γ) < 1 - lam * (2 - lam) * (1 / (1 + κ / γ) ^ 2)`. -/
theorem optimalRhoSq_lt_subregUpperRho_sq {lam κ γ : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hκ : 0 < κ) (hγ : 0 < γ) :
    optimalRhoSq lam (κ / γ) < 1 - lam * (2 - lam) * (1 / (1 + κ / γ) ^ 2) := by
  set t : ℝ := κ / γ
  have ht : 0 < t := div_pos hκ hγ
  have ht1 : 0 < t + 1 := by linarith
  rw [optimalRhoSq_def, max_lt_iff]
  refine ⟨?_, ?_⟩
  · have hdiff : (1 - lam * (2 - lam) * (1 / (1 + t) ^ 2)) - (1 - lam / (t + 1)) ^ 2 =
        2 * t * lam / (t + 1) ^ 2 := by
      have ht1_ne : t + 1 ≠ 0 := ht1.ne'
      have h1t_ne : 1 + t ≠ 0 := by linarith
      field_simp [ht1_ne, h1t_ne]
      ring
    have hpos : 0 < 2 * t * lam / (t + 1) ^ 2 := by
      have hlam0 : 0 < lam := hlam.1
      positivity
    linarith
  · have hlam_pos : 0 < lam * (2 - lam) := mul_pos hlam.1 (sub_pos.mpr hlam.2)
    have hden_lt : 1 + t ^ 2 < (1 + t) ^ 2 := by nlinarith
    have hinv_lt : 1 / (1 + t) ^ 2 < 1 / (1 + t ^ 2) :=
      one_div_lt_one_div_of_lt (by positivity) hden_lt
    linarith [mul_lt_mul_of_pos_left hinv_lt hlam_pos]

/-- Strict square-root rate comparison: for $\lambda \in (0, 2)$, $\kappa > 0$, and $\gamma > 0$,
`optimalRho lam (κ / γ) < subregUpperRho lam κ γ`. -/
theorem optimalRho_lt_subregUpperRho {lam κ γ : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hκ : 0 < κ) (hγ : 0 < γ) :
    optimalRho lam (κ / γ) < subregUpperRho lam κ γ := by
  have hsq_lt := optimalRhoSq_lt_subregUpperRho_sq hlam hκ hγ
  have hnn : 0 ≤ optimalRhoSq lam (κ / γ) :=
    (sq_nonneg _).trans (le_max_left _ _)
  rw [optimalRho_eq_sqrt, subregUpperRho_eq_sqrt]
  exact Real.sqrt_lt_sqrt hnn hsq_lt

/-- On $\lambda \in [0, 2]$ and $t > 0$, `optimalRhoSqPiecewise lam t = optimalRhoSq lam t`. -/
theorem optimalRhoSqPiecewise_eq_optimalRhoSq {lam t : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 2)
    (ht : 0 < t) :
    optimalRhoSqPiecewise lam t = optimalRhoSq lam t := by
  have ht_ne : t ≠ -1 := by linarith
  have hid := one_sub_div_add_one_sq_sub_eq ht_ne lam
  have hfac_nn : 0 ≤ 2 * t * lam / ((1 + t ^ 2) * (t + 1) ^ 2) :=
    div_nonneg (by nlinarith [hlam.1]) (by positivity)
  rw [optimalRhoSqPiecewise_def, optimalRhoSq_def]
  split_ifs with hcond
  · symm
    refine max_eq_left ?_
    have hmul : 0 ≤ 2 * t * lam / ((1 + t ^ 2) * (t + 1) ^ 2) * (1 - lam - t ^ 2) :=
      mul_nonneg hfac_nn (by linarith)
    linarith
  · symm
    refine max_eq_right ?_
    have hmul : 2 * t * lam / ((1 + t ^ 2) * (t + 1) ^ 2) * (1 - lam - t ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfac_nn (by linarith)
    linarith

/-- For $\lambda \in (0, 2)$ and $t > 0$, `optimalRhoSq lam t ∈ (0, 1)`. -/
theorem optimalRhoSq_mem_Ioo {lam t : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2) (ht : 0 < t) :
    optimalRhoSq lam t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlam_pos : 0 < lam * (2 - lam) := mul_pos hlam.1 (sub_pos.mpr hlam.2)
  have hlam_le : lam * (2 - lam) ≤ 1 := by nlinarith [sq_nonneg (1 - lam)]
  have hinv_pos : 0 < 1 / (1 + t ^ 2) := by positivity
  have hinv_lt : 1 / (1 + t ^ 2) < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have h2_pos : 0 < 1 - lam * (2 - lam) * (1 / (1 + t ^ 2)) := by
    have hprod_lt : lam * (2 - lam) * (1 / (1 + t ^ 2)) < 1 := by
      calc lam * (2 - lam) * (1 / (1 + t ^ 2))
          ≤ 1 * (1 / (1 + t ^ 2)) := mul_le_mul_of_nonneg_right hlam_le hinv_pos.le
        _ < 1 := by simpa using hinv_lt
    linarith
  have h2_lt : 1 - lam * (2 - lam) * (1 / (1 + t ^ 2)) < 1 := by
    linarith [mul_pos hlam_pos hinv_pos]
  have h1_lt : (1 - lam / (t + 1)) ^ 2 < 1 := by
    have hdiv_pos : 0 < lam / (t + 1) := div_pos hlam.1 (by linarith)
    have hdiv_lt2 : lam / (t + 1) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith [hlam.2])
    nlinarith
  rw [optimalRhoSq_def]
  exact ⟨h2_pos.trans_le (le_max_right _ _), max_lt h1_lt h2_lt⟩

/-- For $\lambda \in [0, 2]$ and $t > 0$, `optimalRhoSq lam t ∈ [0, 1]`. -/
theorem optimalRhoSq_mem_Icc {lam t : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 2) (ht : 0 < t) :
    optimalRhoSq lam t ∈ Set.Icc (0 : ℝ) 1 := by
  have hlam_nn : 0 ≤ lam * (2 - lam) := mul_nonneg hlam.1 (sub_nonneg.mpr hlam.2)
  have hinv_nn : 0 ≤ 1 / (1 + t ^ 2) := by positivity
  have h2_le : 1 - lam * (2 - lam) * (1 / (1 + t ^ 2)) ≤ 1 := by
    linarith [mul_nonneg hlam_nn hinv_nn]
  have h1_le : (1 - lam / (t + 1)) ^ 2 ≤ 1 := by
    have hdiv_nn : 0 ≤ lam / (t + 1) := div_nonneg hlam.1 (by linarith)
    have hdiv_le2 : lam / (t + 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith [hlam.2])
    nlinarith
  rw [optimalRhoSq_def]
  exact ⟨(sq_nonneg _).trans (le_max_left _ _), max_le h1_le h2_le⟩

/-- For $\lambda \in (0, 2)$ and $t > 0$, `optimalRho lam t ∈ (0, 1)`. -/
theorem optimalRho_mem_Ioo {lam t : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 2) (ht : 0 < t) :
    optimalRho lam t ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hpos, hlt⟩ := optimalRhoSq_mem_Ioo hlam ht
  rw [optimalRho_eq_sqrt]
  exact ⟨Real.sqrt_pos.mpr hpos, (Real.sqrt_lt_sqrt hpos.le hlt).trans_eq Real.sqrt_one⟩

/-- Algebraic rate-gap lower bound for $\lambda \ge 0$, $t > 0$, and $\lambda \le 1 - t^2$:
$0 \le \frac{\lambda t^2}{1 + t^2} \le
(1 - \frac{\lambda}{1 + t^2}) - (1 - \frac{\lambda}{t + 1})^2$. -/
theorem mul_sq_div_le_one_sub_div_sub_sq {lam t : ℝ} (hlam0 : 0 ≤ lam) (ht : 0 < t)
    (hlam1 : lam ≤ 1 - t ^ 2) :
    0 ≤ lam * t ^ 2 / (1 + t ^ 2) ∧
      lam * t ^ 2 / (1 + t ^ 2) ≤
        (1 - lam * (1 / (1 + t ^ 2))) - (1 - lam / (t + 1)) ^ 2 := by
  refine ⟨by positivity, ?_⟩
  have ht1 : t + 1 ≠ 0 := by linarith
  have ht2 : 1 + t ^ 2 ≠ 0 := by positivity
  have hid : ((1 - lam * (1 / (1 + t ^ 2))) - (1 - lam / (t + 1)) ^ 2) -
      lam * t ^ 2 / (1 + t ^ 2) = lam * (1 - t ^ 2 - lam) / (t + 1) ^ 2 := by
    field_simp [ht1, ht2]
    ring
  have hnn : 0 ≤ lam * (1 - t ^ 2 - lam) / (t + 1) ^ 2 :=
    div_nonneg (mul_nonneg hlam0 (by linarith)) (by positivity)
  linarith

/-- Comparison between `optimalRhoSq lam t` and
$\max\{1 - \frac{\lambda}{1 + t^2},\, 1 - \lambda(2 - \lambda)\frac{1}{1 + t^2}\}$ for all
$\lambda \in [0, 2]$ and $t > 0$. -/
theorem optimalRhoSq_le_max_linear_quad {lam t : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 2)
    (ht : 0 < t) :
    optimalRhoSq lam t ≤
      max (1 - lam * (1 / (1 + t ^ 2))) (1 - lam * (2 - lam) * (1 / (1 + t ^ 2))) := by
  rw [← optimalRhoSqPiecewise_eq_optimalRhoSq hlam ht, optimalRhoSqPiecewise_def]
  split_ifs with hcond
  · have hle : (1 - lam / (t + 1)) ^ 2 ≤ 1 - lam * (1 / (1 + t ^ 2)) := by
      obtain ⟨hnn, hgap⟩ := mul_sq_div_le_one_sub_div_sub_sq hlam.1 ht hcond
      linarith
    exact hle.trans (le_max_left _ _)
  · exact le_max_right _ _

section HilbertOptimalBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_resolvent_sub_sq_le_of_le_mul {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    {x z : H} (hz : z ∈ MonotoneOperator.zeroSet A)
    (hbound : ‖MonotoneOperator.resolvent A γ x - z‖ ≤
      t * ‖x - MonotoneOperator.resolvent A γ x‖) :
    ‖MonotoneOperator.resolvent A γ x - z‖ ^ 2 ≤
      t ^ 2 / (1 + t ^ 2) * ‖x - z‖ ^ 2 := by
  set Jx := MonotoneOperator.resolvent A γ x
  have hfne : ‖Jx - z‖ ^ 2 + ‖x - Jx‖ ^ 2 ≤ ‖x - z‖ ^ 2 :=
    norm_resolvent_sub_sq_add_norm_sub_resolvent_sq_le hA hγ x hz
  have hsq : ‖Jx - z‖ ^ 2 ≤ t ^ 2 * ‖x - Jx‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht
  have h1t2_pos : 0 < 1 + t ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h1t2_pos]
  have hmul := mul_le_mul_of_nonneg_left hfne ht2_pos.le
  linarith

/-- Under-relaxed ($\lambda \in [0, 1]$) piecewise squared-norm contraction bound for
$y_x = (1 - \lambda) x + \lambda J_{\gamma A} x$ when
$\|J_{\gamma A} x - z\| \le t \|x - J_{\gamma A} x\|$ at $z \in \mathrm{zer}\, A$ ($t > 0$,
$\gamma > 0$). -/
theorem norm_relaxedResolvent_sub_sq_le_piecewise_of_le_one {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ t lam : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {x z : H} (hz : z ∈ MonotoneOperator.zeroSet A)
    (hbound : ‖MonotoneOperator.resolvent A γ x - z‖ ≤
      t * ‖x - MonotoneOperator.resolvent A γ x‖) :
    ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - z‖ ^ 2 ≤
      optimalRhoSqPiecewise lam t * ‖x - z‖ ^ 2 := by
  set Jx := MonotoneOperator.resolvent A γ x
  have hyx_sub : krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - z =
      (1 - lam) • (x - z) + lam • (Jx - z) := by
    rw [krasnoselskiiAvg_apply]
    module
  rw [optimalRhoSqPiecewise_def]
  split_ifs with hcond
  · have hbound' : ‖Jx - z‖ ≤ t * ‖(x - z) - (Jx - z)‖ := by
      simpa only [sub_sub_sub_cancel_right] using hbound
    rw [hyx_sub]
    exact (norm_convexCombo_sq_le_of_le_one_sub_sq ht hbound' hlam.1 hcond).1
  · push Not at hcond
    have haff : ‖(1 - lam) • (x - z) + lam • (Jx - z)‖ ^ 2 =
        (1 - lam) * ‖x - z‖ ^ 2 + lam * ‖Jx - z‖ ^ 2 -
          lam * (1 - lam) * ‖x - Jx‖ ^ 2 := by
      have hid := norm_one_sub_smul_add_smul_sq lam (x - z) (Jx - z)
      simpa only [sub_sub_sub_cancel_right] using hid
    have hsq : (1 / t ^ 2) * ‖Jx - z‖ ^ 2 ≤ ‖x - Jx‖ ^ 2 := by
      have h1 : ‖Jx - z‖ ^ 2 ≤ t ^ 2 * ‖x - Jx‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hbound 2
      rw [one_div_mul_eq_div, div_le_iff₀ (sq_pos_of_pos ht)]
      linarith
    have hstep1 : ‖(1 - lam) • (x - z) + lam • (Jx - z)‖ ^ 2 ≤
        (1 - lam) * ‖x - z‖ ^ 2 + (lam - lam * (1 - lam) * (1 / t ^ 2)) * ‖Jx - z‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hlam.1 (sub_nonneg.mpr hlam.2))
      linarith
    have hcoeff_pos : 0 ≤ lam - lam * (1 - lam) * (1 / t ^ 2) := by
      have heq : lam - lam * (1 - lam) * (1 / t ^ 2) = lam * (t ^ 2 + lam - 1) / t ^ 2 := by
        field_simp [ht.ne']
        ring
      rw [heq]
      exact div_nonneg (mul_nonneg hlam.1 (by linarith)) (by positivity)
    have hJx_bound : ‖Jx - z‖ ^ 2 ≤ t ^ 2 / (1 + t ^ 2) * ‖x - z‖ ^ 2 :=
      norm_resolvent_sub_sq_le_of_le_mul hA hγ ht hz hbound
    have hstep2 : (lam - lam * (1 - lam) * (1 / t ^ 2)) * ‖Jx - z‖ ^ 2 ≤
        (lam - lam * (1 - lam) * (1 / t ^ 2)) * (t ^ 2 / (1 + t ^ 2) * ‖x - z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hJx_bound hcoeff_pos
    have halg : ((1 - lam) + (lam - lam * (1 - lam) * (1 / t ^ 2)) * (t ^ 2 / (1 + t ^ 2))) *
        ‖x - z‖ ^ 2 = (1 - lam * (2 - lam) * (1 / (1 + t ^ 2))) * ‖x - z‖ ^ 2 := by
      congr 1
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
      have h1t2 : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [ht2, h1t2]
      ring
    rw [hyx_sub]
    calc ‖(1 - lam) • (x - z) + lam • (Jx - z)‖ ^ 2
        ≤ (1 - lam) * ‖x - z‖ ^ 2 +
            (lam - lam * (1 - lam) * (1 / t ^ 2)) * ‖Jx - z‖ ^ 2 := hstep1
      _ ≤ (1 - lam) * ‖x - z‖ ^ 2 +
            (lam - lam * (1 - lam) * (1 / t ^ 2)) * (t ^ 2 / (1 + t ^ 2) * ‖x - z‖ ^ 2) :=
          add_le_add_right hstep2 _
      _ = ((1 - lam) + (lam - lam * (1 - lam) * (1 / t ^ 2)) * (t ^ 2 / (1 + t ^ 2))) *
            ‖x - z‖ ^ 2 := by ring
      _ = (1 - lam * (2 - lam) * (1 / (1 + t ^ 2))) * ‖x - z‖ ^ 2 := halg

/-- Over-relaxed ($\lambda \in [1, 2]$) squared-norm contraction bound for
$y_x = (1 - \lambda) x + \lambda J_{\gamma A} x$ when
$\|J_{\gamma A} x - z\| \le t \|x - J_{\gamma A} x\|$ at $z \in \mathrm{zer}\, A$ ($t > 0$,
$\gamma > 0$). -/
theorem norm_relaxedResolvent_sub_sq_le_of_one_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ t lam : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (hlam : lam ∈ Set.Icc (1 : ℝ) 2) {x z : H} (hz : z ∈ MonotoneOperator.zeroSet A)
    (hbound : ‖MonotoneOperator.resolvent A γ x - z‖ ≤
      t * ‖x - MonotoneOperator.resolvent A γ x‖) :
    ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - z‖ ^ 2 ≤
      (1 - lam * (2 - lam) * (1 / (1 + t ^ 2))) * ‖x - z‖ ^ 2 := by
  set Jx := MonotoneOperator.resolvent A γ x
  have hmono_inner : 0 ≤ ⟪x - Jx, Jx - z⟫_ℝ := by
    have hmem_Jx : γ⁻¹ • (x - Jx) ∈ A Jx := hA.sub_resolvent_mem hγ x
    have hmem_z : (0 : H) ∈ A z := hz
    have hmono := hA.isSetMonotone hmem_Jx hmem_z
    rw [sub_zero, real_inner_smul_right, real_inner_comm] at hmono
    exact nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hγ)
  have hyx_sub : krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - z =
      (1 - lam) • (x - z) + lam • (Jx - z) := by
    rw [krasnoselskiiAvg_apply]
    module
  have hexpand : ‖(1 - lam) • (x - z) + lam • (Jx - z)‖ ^ 2 =
      (1 - lam) ^ 2 * ‖x - z‖ ^ 2 + lam * (2 - lam) * ‖Jx - z‖ ^ 2 +
        2 * lam * (1 - lam) * ⟪x - Jx, Jx - z⟫_ℝ := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    have hsplit : x - z = (x - Jx) + (Jx - z) := by abel
    nth_rw 2 [hsplit]
    rw [inner_add_left, real_inner_self_eq_norm_sq]
    ring
  have hcross_nonpos : 2 * lam * (1 - lam) * ⟪x - Jx, Jx - z⟫_ℝ ≤ 0 := by
    have hcoeff_nonpos : 2 * lam * (1 - lam) ≤ 0 := by nlinarith [hlam.1]
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos hmono_inner
  have hJx_bound : ‖Jx - z‖ ^ 2 ≤ t ^ 2 / (1 + t ^ 2) * ‖x - z‖ ^ 2 :=
    norm_resolvent_sub_sq_le_of_le_mul hA hγ ht hz hbound
  have hlam2_nn : 0 ≤ lam * (2 - lam) := mul_nonneg (by linarith [hlam.1]) (by linarith [hlam.2])
  have hmul := mul_le_mul_of_nonneg_left hJx_bound hlam2_nn
  have halg : ((1 - lam) ^ 2 + lam * (2 - lam) * (t ^ 2 / (1 + t ^ 2))) * ‖x - z‖ ^ 2 =
      (1 - lam * (2 - lam) * (1 / (1 + t ^ 2))) * ‖x - z‖ ^ 2 := by
    congr 1
    have h1t2 : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [h1t2]
    ring
  rw [hyx_sub]
  calc ‖(1 - lam) • (x - z) + lam • (Jx - z)‖ ^ 2
      ≤ (1 - lam) ^ 2 * ‖x - z‖ ^ 2 + lam * (2 - lam) * ‖Jx - z‖ ^ 2 := by
          linarith [hexpand, hcross_nonpos]
    _ ≤ (1 - lam) ^ 2 * ‖x - z‖ ^ 2 + lam * (2 - lam) * (t ^ 2 / (1 + t ^ 2) * ‖x - z‖ ^ 2) :=
        add_le_add_right hmul _
    _ = ((1 - lam) ^ 2 + lam * (2 - lam) * (t ^ 2 / (1 + t ^ 2))) * ‖x - z‖ ^ 2 := by ring
    _ = (1 - lam * (2 - lam) * (1 / (1 + t ^ 2))) * ‖x - z‖ ^ 2 := halg

/-- Unified squared-norm contraction bound for $\lambda \in [0, 2]$, $\gamma > 0$, $t > 0$,
$z \in \mathrm{zer}\, A$, and $\|J_{\gamma A} x - z\| \le t \|x - J_{\gamma A} x\|$:
$\|y_x - z\|^2 \le \mathrm{optimalRhoSq}(\lambda, t) \|x - z\|^2$. -/
theorem norm_relaxedResolvent_sub_sq_le_optimalRhoSq {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ t lam : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 2) {x z : H} (hz : z ∈ MonotoneOperator.zeroSet A)
    (hbound : ‖MonotoneOperator.resolvent A γ x - z‖ ≤
      t * ‖x - MonotoneOperator.resolvent A γ x‖) :
    ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - z‖ ^ 2 ≤
      optimalRhoSq lam t * ‖x - z‖ ^ 2 := by
  rw [← optimalRhoSqPiecewise_eq_optimalRhoSq hlam ht]
  rcases le_or_gt lam 1 with hle1 | hgt1
  · exact norm_relaxedResolvent_sub_sq_le_piecewise_of_le_one hA hγ ht ⟨hlam.1, hle1⟩ hz hbound
  · have hcond : ¬ lam ≤ 1 - t ^ 2 := by nlinarith
    rw [optimalRhoSqPiecewise_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    exact norm_relaxedResolvent_sub_sq_le_of_one_le hA hγ ht ⟨hgt1.le, hlam.2⟩ hz hbound

private lemma norm_relaxedResolvent_sub_le_optimalRho_of_le_mul {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ t lam : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 2) {x z : H} (hz : z ∈ MonotoneOperator.zeroSet A)
    (hbound : ‖MonotoneOperator.resolvent A γ x - z‖ ≤
      t * ‖x - MonotoneOperator.resolvent A γ x‖) :
    ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - z‖ ≤
      optimalRho lam t * ‖x - z‖ := by
  have hsq := norm_relaxedResolvent_sub_sq_le_optimalRhoSq hA hγ ht hlam hz hbound
  have hnn := (optimalRhoSq_mem_Icc hlam ht).1
  have hrhs : (optimalRho lam t * ‖x - z‖) ^ 2 = optimalRhoSq lam t * ‖x - z‖ ^ 2 := by
    rw [mul_pow, optimalRho_eq_sqrt, Real.sq_sqrt hnn]
  rw [← hrhs] at hsq
  exact le_of_sq_le_sq hsq
    (mul_nonneg (by rw [optimalRho_eq_sqrt]; exact Real.sqrt_nonneg _) (norm_nonneg _))

/-- Exact relaxed-resolvent optimal contraction toward $P_{\mathrm{zer}\, A}(J_{\gamma A} x)$ under
metric subregularity: if $J_{\gamma A} x \in \overline{B}(\bar{x}; \delta)$ and
$\lambda \in [0, 2]$, then
$\|y_x - P_{\mathrm{zer}\, A}(J_{\gamma A} x)\| \le \mathrm{optimalRho}(\lambda, \kappa / \gamma)
\|x - P_{\mathrm{zer}\, A}(J_{\gamma A} x)\|$. -/
theorem norm_relaxedResolvent_sub_nearestPointProj_resolvent_le_optimalRho {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {κ δ γ lam : ℝ}
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hγ : 0 < γ)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 2) {x : H}
    (hx : MonotoneOperator.resolvent A γ x ∈ Metric.closedBall xBar δ) :
    ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x -
        Metric.nearestPointProj (MonotoneOperator.zeroSet A)
          (MonotoneOperator.resolvent A γ x)‖ ≤
      optimalRho lam (κ / γ) *
        ‖x - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
          (MonotoneOperator.resolvent A γ x)‖ := by
  have hκ := hsub.2.1
  have hzer := hsub.zeroSet_nonempty
  set Jx := MonotoneOperator.resolvent A γ x
  set PJx := Metric.nearestPointProj (MonotoneOperator.zeroSet A) Jx
  have hPJx_mem : PJx ∈ MonotoneOperator.zeroSet A := hA.nearestPointProj_zeroSet_mem hzer Jx
  have hbound : ‖Jx - PJx‖ ≤ (κ / γ) * ‖x - Jx‖ := by
    rw [norm_sub_nearestPointProj_zeroSet_eq_infDist hA hzer Jx]
    exact infDist_resolvent_zeroSet_le_div_mul_norm_sub hA hsub hγ hx
  exact norm_relaxedResolvent_sub_le_optimalRho_of_le_mul hA hγ (div_pos hκ hγ) hlam hPJx_mem
    hbound

private lemma nearestPointProj_eq_of_singleton {C : Set H} {xBar : H} (hC : C = {xBar}) (y : H) :
    Metric.nearestPointProj C y = xBar := by
  subst hC
  exact Set.mem_singleton_iff.mp
    (nearestPointProj_mem_of_isClosed_convex (Set.singleton_nonempty xBar) isClosed_singleton
      (convex_singleton xBar) y)

/-- Singleton-zero-set specialization of
`norm_relaxedResolvent_sub_nearestPointProj_resolvent_le_optimalRho`: if
$\mathrm{zer}\, A = \{\bar{x}\}$, then
$\|y_x - \bar{x}\| \le \mathrm{optimalRho}(\lambda, \kappa / \gamma) \|x - \bar{x}\|$. -/
theorem norm_relaxedResolvent_sub_singleton_le_optimalRho {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {κ δ γ lam : ℝ}
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hsingle : MonotoneOperator.zeroSet A = {xBar}) (hγ : 0 < γ)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 2) {x : H}
    (hx : MonotoneOperator.resolvent A γ x ∈ Metric.closedBall xBar δ) :
    ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - xBar‖ ≤
      optimalRho lam (κ / γ) * ‖x - xBar‖ := by
  simpa only [nearestPointProj_eq_of_singleton hsingle] using
    norm_relaxedResolvent_sub_nearestPointProj_resolvent_le_optimalRho hA hsub hγ hlam hx

/-- Inexact relaxed-resolvent optimal contraction toward $P_{\mathrm{zer}\, A}(J_{\gamma A} x)$
under metric subregularity and relative error control $\|e\| \le \varepsilon \|x - z_x\|$ with
$\eta \varepsilon < 1$. -/
theorem norm_inexactRelaxedResolvent_sub_nearestPointProj_resolvent_le_optimalRho {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {κ δ γ lam η ε : ℝ}
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ) (hγ : 0 < γ)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 2) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hηε : η * ε < 1)
    {x e : H} (hx : MonotoneOperator.resolvent A γ x ∈ Metric.closedBall xBar δ)
    (he : ‖e‖ ≤ ε * ‖x - inexactRelaxedStep lam η (MonotoneOperator.resolvent A γ) x e‖) :
    ‖inexactRelaxedStep lam η (MonotoneOperator.resolvent A γ) x e -
        Metric.nearestPointProj (MonotoneOperator.zeroSet A)
          (MonotoneOperator.resolvent A γ x)‖ ≤
      (optimalRho lam (κ / γ) + η * ε) / (1 - η * ε) *
        ‖x - Metric.nearestPointProj (MonotoneOperator.zeroSet A)
          (MonotoneOperator.resolvent A γ x)‖ :=
  norm_inexactRelaxedStep_sub_le hη hε hηε he
    (norm_relaxedResolvent_sub_nearestPointProj_resolvent_le_optimalRho hA hsub hγ hlam hx)

/-- Singleton-zero-set specialization of
`norm_inexactRelaxedResolvent_sub_nearestPointProj_resolvent_le_optimalRho`. -/
theorem norm_inexactRelaxedResolvent_sub_singleton_le_optimalRho {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {κ δ γ lam η ε : ℝ}
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hsingle : MonotoneOperator.zeroSet A = {xBar}) (hγ : 0 < γ)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 2) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hηε : η * ε < 1)
    {x e : H} (hx : MonotoneOperator.resolvent A γ x ∈ Metric.closedBall xBar δ)
    (he : ‖e‖ ≤ ε * ‖x - inexactRelaxedStep lam η (MonotoneOperator.resolvent A γ) x e‖) :
    ‖inexactRelaxedStep lam η (MonotoneOperator.resolvent A γ) x e - xBar‖ ≤
      (optimalRho lam (κ / γ) + η * ε) / (1 - η * ε) * ‖x - xBar‖ := by
  simpa only [nearestPointProj_eq_of_singleton hsingle] using
    norm_inexactRelaxedResolvent_sub_nearestPointProj_resolvent_le_optimalRho hA hsub hγ hlam hη hε
      hηε hx he

/-- Exact relaxed-resolvent optimal contraction under Lipschitz continuity of $A^{-1}$ at $0$: if
`IsInvLipschitzAtZeroOnBall A xBar α τ` with $\alpha > 0$, $\gamma > 0$, $\lambda \in [0, 2]$, and
$\gamma^{-1}(x - J_{\gamma A} x) \in \overline{B}(0; \tau)$, then
$\|y_x - \bar{x}\| \le \mathrm{optimalRho}(\lambda, \alpha / \gamma) \|x - \bar{x}\|$. -/
theorem norm_relaxedResolvent_sub_le_optimalRho_of_invLipschitz {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {α τ γ lam : ℝ}
    (hLip : IsInvLipschitzAtZeroOnBall A xBar α τ) (hα : 0 < α) (hγ : 0 < γ)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 2) {x : H}
    (hx : γ⁻¹ • (x - MonotoneOperator.resolvent A γ x) ∈ Metric.closedBall (0 : H) τ) :
    ‖krasnoselskiiAvg lam (MonotoneOperator.resolvent A γ) x - xBar‖ ≤
      optimalRho lam (α / γ) * ‖x - xBar‖ := by
  obtain ⟨hzer_eq, _, _, hbound_lip⟩ := hLip
  have hxBar_mem : xBar ∈ MonotoneOperator.zeroSet A := hzer_eq.symm ▸ Set.mem_singleton xBar
  set Jx := MonotoneOperator.resolvent A γ x
  have hmem : γ⁻¹ • (x - Jx) ∈ A Jx := hA.sub_resolvent_mem hγ x
  have hbound : ‖Jx - xBar‖ ≤ (α / γ) * ‖x - Jx‖ := by
    calc ‖Jx - xBar‖ ≤ α * ‖γ⁻¹ • (x - Jx)‖ := hbound_lip Jx _ hmem hx
      _ = α * (γ⁻¹ * ‖x - Jx‖) := by rw [norm_smul_of_nonneg (inv_nonneg.mpr hγ.le)]
      _ = (α / γ) * ‖x - Jx‖ := by rw [div_eq_mul_inv, mul_assoc]
  exact norm_relaxedResolvent_sub_le_optimalRho_of_le_mul hA hγ (div_pos hα hγ) hlam hxBar_mem
    hbound

/-- Inexact relaxed-resolvent optimal contraction under Lipschitz continuity of $A^{-1}$ at $0$ and
relative error control $\|e\| \le \varepsilon \|x - z_x\|$ with $\eta \varepsilon < 1$. -/
theorem norm_inexactRelaxedResolvent_sub_le_optimalRho_of_invLipschitz {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar : H} {α τ γ lam η ε : ℝ}
    (hLip : IsInvLipschitzAtZeroOnBall A xBar α τ) (hα : 0 < α) (hγ : 0 < γ)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 2) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hηε : η * ε < 1)
    {x e : H}
    (hx : γ⁻¹ • (x - MonotoneOperator.resolvent A γ x) ∈ Metric.closedBall (0 : H) τ)
    (he : ‖e‖ ≤ ε * ‖x - inexactRelaxedStep lam η (MonotoneOperator.resolvent A γ) x e‖) :
    ‖inexactRelaxedStep lam η (MonotoneOperator.resolvent A γ) x e - xBar‖ ≤
      (optimalRho lam (α / γ) + η * ε) / (1 - η * ε) * ‖x - xBar‖ :=
  norm_inexactRelaxedStep_sub_le hη hε hηε he
    (norm_relaxedResolvent_sub_le_optimalRho_of_invLipschitz hA hLip hα hγ hlam hx)

end HilbertOptimalBounds

end OptimalBounds

end Papers.arxiv_2203_10720
