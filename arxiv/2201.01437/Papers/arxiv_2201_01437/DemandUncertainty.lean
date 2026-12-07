module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baichuan Mo, Haris N. Koutsopoulos, Max
   Zuo-Jun Shen, Jinhua Zhao, "Robust Path Recommendations During Public Transit Disruptions
   Under Demand Uncertainty", arXiv:2201.01437v2, https://arxiv.org/abs/2201.01437, DOI:
   https://doi.org/10.1016/j.trb.2023.02.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.GaussianEllipsoid
public import PaperLib.Optimization.Conic.EllipsoidalPolyhedral
public import PaperLib.Optimization.VariationalAnalysis.SupportIntersection
public import Papers.arxiv_2201_01437.Benchmarks
public import Papers.arxiv_2201_01437.FirstOrderApproximation

/-!
# Demand Uncertainty Sets, Gaussian Chance Constraints, and Support-Function Duality

This module formalizes the ellipsoidal and polyhedral demand perturbation uncertainty sets, the
multivariate Gaussian chance-constraint equivalence for ellipsoidal demand uncertainty, and
intersected and polyhedral support-function duality from Baichuan Mo, Haris N. Koutsopoulos, Max
Zuo-Jun Shen, and Jinhua Zhao, *Robust Path Recommendations During Public Transit Disruptions Under
Demand Uncertainty* (`arXiv:2201.01437v2`).

## Main declarations

- **Uncertainty sets** (`Papers.arxiv_2201_01437`): `zEllipsoid`, `mem_zEllipsoid_iff`,
  `perturbedDemand`, `demandPathMatrix_mulVec_perturbedDemand`,
  `linearizedShareTime_perturbedDemand`, `zPolyBox`, `mem_zPolyBox_iff_perturbedDemand`,
  `periodSumMatrix`, `periodSumMatrix_mulVec`,
  `zPolyPeriod`, `mem_zPolyPeriod_iff_sum_bounds`, `zPolyBudget`, `mem_zPolyBudget_iff_sum_le`,
  `mem_zPolyBudget_iff_vecMul_le`, `mem_zPolyBudget_one_iff`, `onesRowMatrix`,
  `transpose_onesRowMatrix_mul_mulVec_eq_smul`, `combinedUncertaintySet`,
  `convex_combinedUncertaintySet`, `isClosed_combinedUncertaintySet`,
  `isCompact_combinedUncertaintySet`.
- **Gaussian chance constraints and Proposition 1** (`Papers.arxiv_2201_01437`):
  `transpose_demandPathMatrix_mulVec`, `map_demandCost_multivariateGaussian_of_posSemidef`,
  `map_demandCost_multivariateGaussian`, `demandCost_variance_eq_norm_sq`,
  `sqrt_demandCost_variance_eq_norm`, `prop_demand_uncertain_step1_of_pos_var`,
  `prop_demand_uncertain_step1`, `supportFun_zEllipsoid`,
  `fenchelConjugate_charIndicator_zEllipsoid`,
  `prop_demand_uncertain_zeroOneIndicator_fenchel_eq_top`, `prop_demand_uncertain_step2`,
  `prop_demand_uncertain`, `prop_demand_uncertain_counterexample_gt_half`.
- **Intersected and polyhedral support duality** (`Papers.arxiv_2201_01437`):
  `lemma_rc_supportFun_min`, `lemma_rc_constraint_iff`, `supportFun_polyhedral_eq_iInf`,
  `exists_dual_eq_supportFun_polyhedral`, `supportFun_zPolyBudget_eq`.

## Source correspondence

- `main.tex`, Section 3.4 (Demand uncertainty, lines 393–524):
  - Lines 393–447 (Proposition 1, Eqs. (10)–(13)): `zEllipsoid`, `perturbedDemand`,
    `map_demandCost_multivariateGaussian`, `prop_demand_uncertain_step1_of_pos_var`,
    `prop_demand_uncertain_step1`, `supportFun_zEllipsoid`,
    `fenchelConjugate_charIndicator_zEllipsoid`, `prop_demand_uncertain_step2`,
    `prop_demand_uncertain`.
  - Lines 455–497 (Eqs. (18)–(24), polyhedral and combined uncertainty sets):
    `zPolyBox`, `mem_zPolyBox_iff_perturbedDemand`, `periodSumMatrix`, `periodSumMatrix_mulVec`,
    `zPolyPeriod`, `mem_zPolyPeriod_iff_sum_bounds`, `zPolyBudget`, `mem_zPolyBudget_iff_sum_le`,
    `mem_zPolyBudget_iff_vecMul_le`, `mem_zPolyBudget_one_iff`, `combinedUncertaintySet`,
    `convex_combinedUncertaintySet`, `isCompact_combinedUncertaintySet`.
  - Lines 501–524 (Lemma 1, Eq. (25), and support-function duality): `lemma_rc_supportFun_min`,
    `lemma_rc_constraint_iff`, `supportFun_polyhedral_eq_iInf`,
    `exists_dual_eq_supportFun_polyhedral`, `supportFun_zPolyBudget_eq`.

## Formalization Notes

- `arXiv:2201.01437v2`, Section 3.4, Proposition 1 (lines 393–447):
  1. Proposition 1 states $\mathbb{P}[\boldsymbol{a}^T \boldsymbol{p} \le b] \ge 1 - \varepsilon$ is
     equivalent to $(\boldsymbol{A}\bar{\boldsymbol{d}} + \boldsymbol{A}\boldsymbol{D}
     \boldsymbol{z})^T \boldsymbol{p} \le b$ for all $\boldsymbol{z} \in \mathcal{Z}_{\mathrm{E}} =
     \{\boldsymbol{z} : \|\boldsymbol{z}\|_2 \le \rho_{1-\varepsilon}\}$ without restricting
     $\varepsilon$ to $(0, 1/2]$. For $\varepsilon \in (1/2, 1)$, $\rho_{1-\varepsilon} =
     \Phi^{-1}(1 - \varepsilon) < 0$, making $\mathcal{Z}_{\mathrm{E}} = \emptyset$ so the robust
     constraint holds vacuously while the chance constraint fails
     (`prop_demand_uncertain_counterexample_gt_half`). For $\varepsilon \in (0, 1/2]$,
     $\rho_{1-\varepsilon} \ge 0$ (matching line 732) and exact equivalence holds unconditionally
     (`prop_demand_uncertain_step1`, `prop_demand_uncertain`).
  2. Lines 428–441 write $\delta(\boldsymbol{z} \mid \mathcal{Z}_{\mathrm{E}}) \in \{1, 0\}$ instead
     of the $\{0, +\infty\}$ characteristic indicator; its Legendre–Fenchel conjugate is $+\infty$
     at every $\boldsymbol{y} \ne 0$ (`prop_demand_uncertain_zeroOneIndicator_fenchel_eq_top`),
     whereas `VariationalAnalysis.charIndicator` has conjugate
     $\rho_{1-\varepsilon} \|\boldsymbol{y}\|_2$ (`fenchelConjugate_charIndicator_zEllipsoid`).
-/

public section

namespace Papers.arxiv_2201_01437

open MeasureTheory Matrix Set VariationalAnalysis WithLp
open scoped BigOperators InnerProductSpace Matrix NNReal

private lemma inner_toLp_transpose_mulVec {κ ι : Type*} [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℝ) (x : κ → ℝ) (z : EuclideanSpace ℝ ι) :
    ⟪WithLp.toLp 2 (Mᵀ *ᵥ x), z⟫_ℝ = (M *ᵥ WithLp.ofLp z) ⬝ᵥ x := by
  rw [PiLp.inner_apply, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp [dotProduct, mul_comm]

private lemma twoSidedPoly_eq_inter {α ι : Type*} [Fintype ι] (M : Matrix α ι ℝ) (l u : α → ℝ) :
    {z : EuclideanSpace ℝ ι | l ≤ M *ᵥ WithLp.ofLp z ∧ M *ᵥ WithLp.ofLp z ≤ u} =
      PaperLib.Optimization.euclideanPolyhedron (-M) (-l) ∩
        PaperLib.Optimization.euclideanPolyhedron M u := by
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
    PaperLib.Optimization.mem_euclideanPolyhedron_iff, Matrix.neg_mulVec, Pi.le_def, Pi.neg_apply]
  exact ⟨fun ⟨hL, hU⟩ ↦ ⟨fun i ↦ neg_le_neg (hL i), hU⟩,
    fun ⟨hL, hU⟩ ↦ ⟨fun i ↦ neg_le_neg_iff.mp (hL i), hU⟩⟩

/-! ### 1. Demand perturbation carrier and uncertainty sets -/

section UncertaintySets

/-- Ellipsoidal perturbation set `Z_E = {z ∈ ℝ^{H × K} | ‖z‖_2 ≤ ρ}` as `Metric.closedBall 0 ρ`. -/
noncomputable def zEllipsoid (H_idx K_idx : Type*) [Fintype H_idx] [Fintype K_idx] (ρ : ℝ) :
    Set (EuclideanSpace ℝ (H_idx × K_idx)) := Metric.closedBall 0 ρ
theorem zEllipsoid_def (H_idx K_idx : Type*) [Fintype H_idx] [Fintype K_idx] (ρ : ℝ) :
    zEllipsoid H_idx K_idx ρ = Metric.closedBall 0 ρ := by rfl

/-- Period-aggregation matrix `S ∈ ℝ^{H × (H × K)}` summing OD demands within each period `h`. -/
noncomputable def periodSumMatrix (H_idx K_idx : Type*) [DecidableEq H_idx] :
    Matrix H_idx (H_idx × K_idx) ℝ := Matrix.of fun h hk' ↦ if h = hk'.1 then 1 else 0
theorem periodSumMatrix_def (H_idx K_idx : Type*) [DecidableEq H_idx] :
    periodSumMatrix H_idx K_idx = Matrix.of fun h hk' ↦ if h = hk'.1 then 1 else 0 := by rfl
@[simp, grind =] theorem periodSumMatrix_apply (H_idx K_idx : Type*) [DecidableEq H_idx]
    (h : H_idx) (hk' : H_idx × K_idx) :
    periodSumMatrix H_idx K_idx h hk' = if h = hk'.1 then 1 else 0 := by rfl

/-- All-ones `1 × |H × K|` row matrix `1ᵀ` indexed by `Unit` and `H_idx × K_idx`. -/
def onesRowMatrix (H_idx K_idx : Type*) : Matrix Unit (H_idx × K_idx) ℝ := Matrix.of fun _ _ ↦ 1
theorem onesRowMatrix_def (H_idx K_idx : Type*) :
    onesRowMatrix H_idx K_idx = Matrix.of fun _ _ ↦ 1 := by rfl
@[simp, grind =] theorem onesRowMatrix_apply (H_idx K_idx : Type*) (u : Unit)
    (hk : H_idx × K_idx) : onesRowMatrix H_idx K_idx u hk = 1 := by rfl

section FiniteUncertaintySets
variable {H_idx K_idx : Type*} [Fintype H_idx] [Fintype K_idx]

@[simp, grind =] theorem mem_zEllipsoid_iff {z : EuclideanSpace ℝ (H_idx × K_idx)} {ρ : ℝ} :
    z ∈ zEllipsoid H_idx K_idx ρ ↔ ‖z‖ ≤ ρ := by
  rw [zEllipsoid_def, Metric.mem_closedBall, dist_zero_right]

@[simp, grind =] theorem zEllipsoid_zero : zEllipsoid H_idx K_idx 0 = {0} := by
  rw [zEllipsoid_def, Metric.closedBall_zero]

/-- `zEllipsoid H_idx K_idx ρ` is convex in `EuclideanSpace ℝ (H_idx × K_idx)`. -/
theorem convex_zEllipsoid (ρ : ℝ) : Convex ℝ (zEllipsoid H_idx K_idx ρ) :=
  zEllipsoid_def H_idx K_idx ρ ▸ convex_closedBall 0 ρ

/-- `zEllipsoid H_idx K_idx ρ` is closed in `EuclideanSpace ℝ (H_idx × K_idx)`. -/
theorem isClosed_zEllipsoid (ρ : ℝ) : IsClosed (zEllipsoid H_idx K_idx ρ) :=
  zEllipsoid_def H_idx K_idx ρ ▸ Metric.isClosed_closedBall

/-- `zEllipsoid H_idx K_idx ρ` is compact in `EuclideanSpace ℝ (H_idx × K_idx)`. -/
theorem isCompact_zEllipsoid (ρ : ℝ) : IsCompact (zEllipsoid H_idx K_idx ρ) :=
  zEllipsoid_def H_idx K_idx ρ ▸ isCompact_closedBall 0 ρ

/-- Affine demand realization `d = dBar + D *ᵥ z` induced by `dBar`, `D`, and perturbation `z`. -/
noncomputable def perturbedDemand (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (z : EuclideanSpace ℝ (H_idx × K_idx)) : H_idx × K_idx → ℝ := dBar + D *ᵥ WithLp.ofLp z
theorem perturbedDemand_def (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (z : EuclideanSpace ℝ (H_idx × K_idx)) :
    perturbedDemand dBar D z = dBar + D *ᵥ WithLp.ofLp z := by rfl
@[simp, grind =] theorem perturbedDemand_apply (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (z : EuclideanSpace ℝ (H_idx × K_idx)) (hk : H_idx × K_idx) :
    perturbedDemand dBar D z hk = dBar hk + (D *ᵥ WithLp.ofLp z) hk := by rfl

@[simp, grind =] theorem perturbedDemand_zero (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) : perturbedDemand dBar D 0 = dBar := by
  ext hk; simp

/-- Action of `demandPathMatrix β` on `perturbedDemand dBar D z` splits into `A *ᵥ dBar` plus
`(A * D) *ᵥ z`. -/
theorem demandPathMatrix_mulVec_perturbedDemand [DecidableEq H_idx] [DecidableEq K_idx]
    {R : K_idx → Type*} (β : PathIndex H_idx K_idx R → ℝ) (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (z : EuclideanSpace ℝ (H_idx × K_idx)) :
    demandPathMatrix β *ᵥ perturbedDemand dBar D z =
      demandPathMatrix β *ᵥ dBar + (demandPathMatrix β * D) *ᵥ WithLp.ofLp z := by
  rw [perturbedDemand_def, Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-- Evaluating `linearizedShareTime` at `perturbedDemand dBar D z` adds `((A * D) *ᵥ z) ⬝ᵥ p`. -/
theorem linearizedShareTime_perturbedDemand [DecidableEq H_idx] [DecidableEq K_idx]
    {R : K_idx → Type*} [∀ k, Fintype (R k)] (Z_ref : ℝ) (f_ref β : PathIndex H_idx K_idx R → ℝ)
    (dBar : H_idx × K_idx → ℝ) (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (z : EuclideanSpace ℝ (H_idx × K_idx)) (p : PathIndex H_idx K_idx R → ℝ) :
    linearizedShareTime Z_ref f_ref β (perturbedDemand dBar D z) p =
      linearizedShareTime Z_ref f_ref β dBar p +
        ((demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p := by
  rw [linearizedShareTime_eq_dotProduct_sub, linearizedShareTime_eq_dotProduct_sub,
    demandPathMatrix_mulVec_perturbedDemand, add_dotProduct]; ring

/-- Box-bound polyhedral uncertainty set `Z_{P1} = {z | dL - dBar ≤ D *ᵥ z ≤ dU - dBar}`. -/
noncomputable def zPolyBox (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (dL dU : H_idx × K_idx → ℝ) :
    Set (EuclideanSpace ℝ (H_idx × K_idx)) :=
  {z | dL - dBar ≤ D *ᵥ WithLp.ofLp z ∧ D *ᵥ WithLp.ofLp z ≤ dU - dBar}
theorem zPolyBox_def (dBar : H_idx × K_idx → ℝ) (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (dL dU : H_idx × K_idx → ℝ) : zPolyBox dBar D dL dU =
      {z | dL - dBar ≤ D *ᵥ WithLp.ofLp z ∧ D *ᵥ WithLp.ofLp z ≤ dU - dBar} := by rfl
@[simp, grind =] theorem mem_zPolyBox_iff {dBar dL dU : H_idx × K_idx → ℝ}
    {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ} {z : EuclideanSpace ℝ (H_idx × K_idx)} :
    z ∈ zPolyBox dBar D dL dU ↔
      dL - dBar ≤ D *ᵥ WithLp.ofLp z ∧ D *ᵥ WithLp.ofLp z ≤ dU - dBar := by rfl

/-- Perturbation `z` lies in `zPolyBox dBar D dL dU` iff `dL ≤ perturbedDemand dBar D z ≤ dU`. -/
theorem mem_zPolyBox_iff_perturbedDemand {dBar dL dU : H_idx × K_idx → ℝ}
    {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ} {z : EuclideanSpace ℝ (H_idx × K_idx)} :
    z ∈ zPolyBox dBar D dL dU ↔
      dL ≤ perturbedDemand dBar D z ∧ perturbedDemand dBar D z ≤ dU := by
  simp only [mem_zPolyBox_iff, Pi.le_def, Pi.sub_apply, perturbedDemand_apply]
  exact ⟨fun ⟨hL, hU⟩ ↦ ⟨fun hk ↦ by linarith [hL hk], fun hk ↦ by linarith [hU hk]⟩,
    fun ⟨hL, hU⟩ ↦ ⟨fun hk ↦ by linarith [hL hk], fun hk ↦ by linarith [hU hk]⟩⟩

/-- `zPolyBox dBar D dL dU` is convex in `EuclideanSpace ℝ (H_idx × K_idx)`. -/
theorem convex_zPolyBox (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (dL dU : H_idx × K_idx → ℝ) :
    Convex ℝ (zPolyBox dBar D dL dU) := by
  rw [zPolyBox_def, twoSidedPoly_eq_inter]
  exact (PaperLib.Optimization.convex_euclideanPolyhedron _ _).inter
    (PaperLib.Optimization.convex_euclideanPolyhedron _ _)

/-- `zPolyBox dBar D dL dU` is closed in `EuclideanSpace ℝ (H_idx × K_idx)`. -/
theorem isClosed_zPolyBox (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (dL dU : H_idx × K_idx → ℝ) :
    IsClosed (zPolyBox dBar D dL dU) := by
  rw [zPolyBox_def, twoSidedPoly_eq_inter]
  exact (PaperLib.Optimization.isClosed_euclideanPolyhedron _ _).inter
    (PaperLib.Optimization.isClosed_euclideanPolyhedron _ _)

@[simp, grind =] theorem periodSumMatrix_mulVec [DecidableEq H_idx] (d : H_idx × K_idx → ℝ)
    (h : H_idx) : (periodSumMatrix H_idx K_idx *ᵥ d) h = ∑ k : K_idx, d (h, k) := by
  simp only [Matrix.mulVec, dotProduct, periodSumMatrix_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single h]
  · simp
  · intro h' hh'; simp [Ne.symm hh']

/-- Period-total polyhedral uncertainty set
`Z_{P2} = {z | dHL - S *ᵥ dBar ≤ (S * D) *ᵥ z ≤ dHU - S *ᵥ dBar}`. -/
noncomputable def zPolyPeriod [DecidableEq H_idx] (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (dHL dHU : H_idx → ℝ) :
    Set (EuclideanSpace ℝ (H_idx × K_idx)) :=
  {z | dHL - periodSumMatrix H_idx K_idx *ᵥ dBar ≤
        (periodSumMatrix H_idx K_idx * D) *ᵥ WithLp.ofLp z ∧
      (periodSumMatrix H_idx K_idx * D) *ᵥ WithLp.ofLp z ≤
        dHU - periodSumMatrix H_idx K_idx *ᵥ dBar}
theorem zPolyPeriod_def [DecidableEq H_idx] (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (dHL dHU : H_idx → ℝ) :
    zPolyPeriod dBar D dHL dHU =
      {z | dHL - periodSumMatrix H_idx K_idx *ᵥ dBar ≤
            (periodSumMatrix H_idx K_idx * D) *ᵥ WithLp.ofLp z ∧
          (periodSumMatrix H_idx K_idx * D) *ᵥ WithLp.ofLp z ≤
            dHU - periodSumMatrix H_idx K_idx *ᵥ dBar} := by rfl
@[simp, grind =] theorem mem_zPolyPeriod_iff [DecidableEq H_idx] {dBar : H_idx × K_idx → ℝ}
    {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ} {dHL dHU : H_idx → ℝ}
    {z : EuclideanSpace ℝ (H_idx × K_idx)} :
    z ∈ zPolyPeriod dBar D dHL dHU ↔
      dHL - periodSumMatrix H_idx K_idx *ᵥ dBar ≤
        (periodSumMatrix H_idx K_idx * D) *ᵥ WithLp.ofLp z ∧
      (periodSumMatrix H_idx K_idx * D) *ᵥ WithLp.ofLp z ≤
        dHU - periodSumMatrix H_idx K_idx *ᵥ dBar := by rfl

/-- Perturbation `z` lies in `zPolyPeriod dBar D dHL dHU` iff for every period `h`,
`dHL h ≤ ∑ k, perturbedDemand dBar D z (h, k) ≤ dHU h`. -/
theorem mem_zPolyPeriod_iff_sum_bounds [DecidableEq H_idx] {dBar : H_idx × K_idx → ℝ}
    {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ} {dHL dHU : H_idx → ℝ}
    {z : EuclideanSpace ℝ (H_idx × K_idx)} :
    z ∈ zPolyPeriod dBar D dHL dHU ↔
      ∀ h : H_idx, dHL h ≤ ∑ k : K_idx, perturbedDemand dBar D z (h, k) ∧
        ∑ k : K_idx, perturbedDemand dBar D z (h, k) ≤ dHU h := by
  rw [mem_zPolyPeriod_iff, ← Matrix.mulVec_mulVec]
  simp only [Pi.le_def, Pi.sub_apply, periodSumMatrix_mulVec, perturbedDemand_apply,
    Finset.sum_add_distrib, forall_and]
  exact ⟨fun ⟨hL, hU⟩ ↦ ⟨fun h ↦ by linarith [hL h], fun h ↦ by linarith [hU h]⟩,
    fun ⟨hL, hU⟩ ↦ ⟨fun h ↦ by linarith [hL h], fun h ↦ by linarith [hU h]⟩⟩

/-- `zPolyPeriod dBar D dHL dHU` is convex in `EuclideanSpace ℝ (H_idx × K_idx)`. -/
theorem convex_zPolyPeriod [DecidableEq H_idx] (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (dHL dHU : H_idx → ℝ) :
    Convex ℝ (zPolyPeriod dBar D dHL dHU) := by
  rw [zPolyPeriod_def, twoSidedPoly_eq_inter]
  exact (PaperLib.Optimization.convex_euclideanPolyhedron _ _).inter
    (PaperLib.Optimization.convex_euclideanPolyhedron _ _)

/-- `zPolyPeriod dBar D dHL dHU` is closed in `EuclideanSpace ℝ (H_idx × K_idx)`. -/
theorem isClosed_zPolyPeriod [DecidableEq H_idx] (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (dHL dHU : H_idx → ℝ) :
    IsClosed (zPolyPeriod dBar D dHL dHU) := by
  rw [zPolyPeriod_def, twoSidedPoly_eq_inter]
  exact (PaperLib.Optimization.isClosed_euclideanPolyhedron _ _).inter
    (PaperLib.Optimization.isClosed_euclideanPolyhedron _ _)

/-- Total-demand budget polyhedral uncertainty set
`Z_{P3} = {z | 1 ⬝ᵥ (dBar + D *ᵥ z) ≤ Γ * (1 ⬝ᵥ dBar)}`. -/
noncomputable def zPolyBudget (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (Γ : ℝ) :
    Set (EuclideanSpace ℝ (H_idx × K_idx)) :=
  {z | (1 : H_idx × K_idx → ℝ) ⬝ᵥ (dBar + D *ᵥ WithLp.ofLp z) ≤
    Γ * ((1 : H_idx × K_idx → ℝ) ⬝ᵥ dBar)}
theorem zPolyBudget_def (dBar : H_idx × K_idx → ℝ) (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (Γ : ℝ) : zPolyBudget dBar D Γ = {z | (1 : H_idx × K_idx → ℝ) ⬝ᵥ (dBar + D *ᵥ WithLp.ofLp z) ≤
      Γ * ((1 : H_idx × K_idx → ℝ) ⬝ᵥ dBar)} := by rfl
@[simp, grind =] theorem mem_zPolyBudget_iff {dBar : H_idx × K_idx → ℝ}
    {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ} {Γ : ℝ}
    {z : EuclideanSpace ℝ (H_idx × K_idx)} : z ∈ zPolyBudget dBar D Γ ↔
      (1 : H_idx × K_idx → ℝ) ⬝ᵥ (dBar + D *ᵥ WithLp.ofLp z) ≤
        Γ * ((1 : H_idx × K_idx → ℝ) ⬝ᵥ dBar) := by rfl

/-- Summation characterization of `zPolyBudget`: total perturbed demand is at most `Γ` times total
nominal demand. -/
theorem mem_zPolyBudget_iff_sum_le {dBar : H_idx × K_idx → ℝ}
    {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ} {Γ : ℝ}
    {z : EuclideanSpace ℝ (H_idx × K_idx)} : z ∈ zPolyBudget dBar D Γ ↔
      ∑ hk : H_idx × K_idx, perturbedDemand dBar D z hk ≤ Γ * ∑ hk : H_idx × K_idx, dBar hk := by
  rw [mem_zPolyBudget_iff]; simp [dotProduct]

/-- Centered half-space characterization `(1 ᵥ* D) ⬝ᵥ z ≤ (Γ - 1) * (1 ⬝ᵥ dBar)`. -/
theorem mem_zPolyBudget_iff_vecMul_le {dBar : H_idx × K_idx → ℝ}
    {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ} {Γ : ℝ}
    {z : EuclideanSpace ℝ (H_idx × K_idx)} : z ∈ zPolyBudget dBar D Γ ↔
      ((1 : H_idx × K_idx → ℝ) ᵥ* D) ⬝ᵥ WithLp.ofLp z ≤
        (Γ - 1) * ((1 : H_idx × K_idx → ℝ) ⬝ᵥ dBar) := by
  rw [mem_zPolyBudget_iff, dotProduct_add, Matrix.dotProduct_mulVec]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Nominal-sum budget specialization (`Γ = 1`). -/
theorem mem_zPolyBudget_one_iff {dBar : H_idx × K_idx → ℝ}
    {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ} {z : EuclideanSpace ℝ (H_idx × K_idx)} :
    z ∈ zPolyBudget dBar D 1 ↔
      ∑ hk : H_idx × K_idx, perturbedDemand dBar D z hk ≤ ∑ hk : H_idx × K_idx, dBar hk := by
  rw [mem_zPolyBudget_iff_sum_le, one_mul]

/-- Matrix-transpose identity `(1ᵀ D)ᵀ u₃ = u₃ • (Dᵀ *ᵥ 1)` for `onesRowMatrix H_idx K_idx * D`. -/
theorem transpose_onesRowMatrix_mul_mulVec_eq_smul
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (u3 : ℝ) :
    (onesRowMatrix H_idx K_idx * D)ᵀ *ᵥ (fun _ : Unit ↦ u3) =
      u3 • (Dᵀ *ᵥ (1 : H_idx × K_idx → ℝ)) := by
  ext hk; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]

private lemma zPolyBudget_eq_euclideanPolyhedron (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (Γ : ℝ) :
    zPolyBudget dBar D Γ =
      PaperLib.Optimization.euclideanPolyhedron (onesRowMatrix H_idx K_idx * D)
        (fun _ : Unit ↦ (Γ - 1) * ((1 : H_idx × K_idx → ℝ) ⬝ᵥ dBar)) := by
  have hrow : onesRowMatrix H_idx K_idx * D =
      Matrix.of fun (_ : Unit) hk ↦ ((1 : H_idx × K_idx → ℝ) ᵥ* D) hk := by
    ext ⟨⟩ hk; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  ext z; rw [mem_zPolyBudget_iff_vecMul_le, PaperLib.Optimization.mem_euclideanPolyhedron_iff,
    Pi.le_def, Unique.forall_iff, hrow]; rfl

/-- `zPolyBudget dBar D Γ` is convex in `EuclideanSpace ℝ (H_idx × K_idx)`. -/
theorem convex_zPolyBudget (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (Γ : ℝ) : Convex ℝ (zPolyBudget dBar D Γ) :=
  zPolyBudget_eq_euclideanPolyhedron dBar D Γ ▸
    PaperLib.Optimization.convex_euclideanPolyhedron _ _

/-- `zPolyBudget dBar D Γ` is closed in `EuclideanSpace ℝ (H_idx × K_idx)`. -/
theorem isClosed_zPolyBudget (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (Γ : ℝ) : IsClosed (zPolyBudget dBar D Γ) :=
  zPolyBudget_eq_euclideanPolyhedron dBar D Γ ▸
    PaperLib.Optimization.isClosed_euclideanPolyhedron _ _

/-- Combined demand perturbation uncertainty set `Z_E ∩ Z_{P1} ∩ Z_{P2} ∩ Z_{P3}`. -/
noncomputable def combinedUncertaintySet [DecidableEq H_idx] (ρ : ℝ)
    (dBar dL dU : H_idx × K_idx → ℝ) (dHL dHU : H_idx → ℝ) (Γ : ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) : Set (EuclideanSpace ℝ (H_idx × K_idx)) :=
  zEllipsoid H_idx K_idx ρ ∩ zPolyBox dBar D dL dU ∩
    zPolyPeriod dBar D dHL dHU ∩ zPolyBudget dBar D Γ
theorem combinedUncertaintySet_def [DecidableEq H_idx] (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ)
    (dHL dHU : H_idx → ℝ) (Γ : ℝ) (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) :
    combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D =
      zEllipsoid H_idx K_idx ρ ∩ zPolyBox dBar D dL dU ∩
        zPolyPeriod dBar D dHL dHU ∩ zPolyBudget dBar D Γ := by rfl
@[simp, grind =] theorem mem_combinedUncertaintySet_iff [DecidableEq H_idx]
    {ρ : ℝ} {dBar dL dU : H_idx × K_idx → ℝ} {dHL dHU : H_idx → ℝ} {Γ : ℝ}
    {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ} {z : EuclideanSpace ℝ (H_idx × K_idx)} :
    z ∈ combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D ↔
      z ∈ zEllipsoid H_idx K_idx ρ ∧ z ∈ zPolyBox dBar D dL dU ∧
        z ∈ zPolyPeriod dBar D dHL dHU ∧ z ∈ zPolyBudget dBar D Γ := by
  rw [combinedUncertaintySet_def]; simp only [Set.mem_inter_iff, and_assoc]

/-- `combinedUncertaintySet` is convex in `EuclideanSpace ℝ (H_idx × K_idx)`. -/
theorem convex_combinedUncertaintySet [DecidableEq H_idx] (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ)
    (dHL dHU : H_idx → ℝ) (Γ : ℝ) (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) :
    Convex ℝ (combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D) :=
  (((convex_zEllipsoid ρ).inter (convex_zPolyBox dBar D dL dU)).inter
    (convex_zPolyPeriod dBar D dHL dHU)).inter (convex_zPolyBudget dBar D Γ)

/-- `combinedUncertaintySet` is closed in `EuclideanSpace ℝ (H_idx × K_idx)`. -/
theorem isClosed_combinedUncertaintySet [DecidableEq H_idx] (ρ : ℝ) (dBar dL dU : H_idx × K_idx → ℝ)
    (dHL dHU : H_idx → ℝ) (Γ : ℝ) (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) :
    IsClosed (combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D) :=
  (((isClosed_zEllipsoid ρ).inter (isClosed_zPolyBox dBar D dL dU)).inter
    (isClosed_zPolyPeriod dBar D dHL dHU)).inter (isClosed_zPolyBudget dBar D Γ)

/-- `combinedUncertaintySet` is compact in `EuclideanSpace ℝ (H_idx × K_idx)` for every `ρ : ℝ`. -/
theorem isCompact_combinedUncertaintySet [DecidableEq H_idx] (ρ : ℝ)
    (dBar dL dU : H_idx × K_idx → ℝ) (dHL dHU : H_idx → ℝ) (Γ : ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) :
    IsCompact (combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D) :=
  (isCompact_zEllipsoid ρ).of_isClosed_subset
    (isClosed_combinedUncertaintySet ρ dBar dL dU dHL dHU Γ D)
    fun _ hz ↦ (mem_combinedUncertaintySet_iff.mp hz).1

end FiniteUncertaintySets
end UncertaintySets

/-! ### 2. Gaussian demand chance constraints and ellipsoidal counterpart -/

section GaussianDemandChance
section ProjectionAndCounterpart
variable {H_idx K_idx : Type*} [Fintype H_idx] [DecidableEq H_idx]
  [Fintype K_idx] [DecidableEq K_idx] {R : K_idx → Type*} [∀ k, Fintype (R k)]

/-- Action of `(demandPathMatrix β)ᵀ` on `p` sums `β ⟨hk, r⟩ * p ⟨hk, r⟩` over `r : R hk.2`. -/
@[simp, grind =] theorem transpose_demandPathMatrix_mulVec (β p : PathIndex H_idx K_idx R → ℝ)
    (hk : H_idx × K_idx) :
    ((demandPathMatrix β)ᵀ *ᵥ p) hk = ∑ r : R hk.2, β ⟨hk, r⟩ * p ⟨hk, r⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, demandPathMatrix_apply]
  rw [sum_pathIndex]; rcases hk with ⟨h, k⟩
  rw [Fintype.sum_eq_single h fun h' hh' ↦ Finset.sum_eq_zero fun k' _ ↦
    Finset.sum_eq_zero fun r _ ↦ by simp [Prod.ext_iff, hh']]
  rw [Fintype.sum_eq_single k fun k' hk' ↦
    Finset.sum_eq_zero fun r _ ↦ by simp [Prod.ext_iff, hk']]; simp

private lemma toEuclideanLin_transpose_demandCost (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (β p : PathIndex H_idx K_idx R → ℝ) :
    Matrix.toEuclideanLin Dᵀ (WithLp.toLp 2 ((demandPathMatrix β)ᵀ *ᵥ p)) =
      WithLp.toLp 2 ((demandPathMatrix β * D)ᵀ *ᵥ p) := by ext hk; simp [Matrix.toLpLin_apply]

private lemma dotProduct_demandPathMatrix_cov_eq
    (covMat : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (β p : PathIndex H_idx K_idx R → ℝ) :
    ((demandPathMatrix β)ᵀ *ᵥ p) ⬝ᵥ covMat *ᵥ ((demandPathMatrix β)ᵀ *ᵥ p) =
      p ⬝ᵥ (demandPathMatrix β * covMat * (demandPathMatrix β)ᵀ) *ᵥ p := by
  have hmul : (demandPathMatrix β)ᵀ *ᵥ p = p ᵥ* demandPathMatrix β :=
    Matrix.mulVec_transpose (demandPathMatrix β) p
  calc ((demandPathMatrix β)ᵀ *ᵥ p) ⬝ᵥ (covMat *ᵥ ((demandPathMatrix β)ᵀ *ᵥ p))
      = (p ᵥ* demandPathMatrix β) ⬝ᵥ (covMat *ᵥ ((demandPathMatrix β)ᵀ *ᵥ p)) := by nth_rw 1 [hmul]
    _ = p ⬝ᵥ (demandPathMatrix β *ᵥ (covMat *ᵥ ((demandPathMatrix β)ᵀ *ᵥ p))) :=
          (Matrix.dotProduct_mulVec p (demandPathMatrix β) _).symm
    _ = p ⬝ᵥ ((demandPathMatrix β * covMat * (demandPathMatrix β)ᵀ) *ᵥ p) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Univariate Gaussian projection of `(A *ᵥ d) ⬝ᵥ p` under `d ~ N(dBar, covMat)` for positive
semidefinite `covMat`. -/
theorem map_demandCost_multivariateGaussian_of_posSemidef (dBar : H_idx × K_idx → ℝ)
    {covMat : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ} (hcov : covMat.PosSemidef)
    (β p : PathIndex H_idx K_idx R → ℝ) :
    (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 dBar) covMat).map
        (fun d : EuclideanSpace ℝ (H_idx × K_idx) ↦ (demandPathMatrix β *ᵥ WithLp.ofLp d) ⬝ᵥ p) =
      ProbabilityTheory.gaussianReal ((demandPathMatrix β *ᵥ dBar) ⬝ᵥ p)
        (p ⬝ᵥ (demandPathMatrix β * covMat * (demandPathMatrix β)ᵀ) *ᵥ p).toNNReal := by
  let w : EuclideanSpace ℝ (H_idx × K_idx) := WithLp.toLp 2 ((demandPathMatrix β)ᵀ *ᵥ p)
  have hfun : (fun d : EuclideanSpace ℝ (H_idx × K_idx) ↦
      (demandPathMatrix β *ᵥ WithLp.ofLp d) ⬝ᵥ p) = fun d ↦ ⟪w, d⟫_ℝ :=
    funext fun d ↦ (inner_toLp_transpose_mulVec (demandPathMatrix β) p d).symm
  rw [hfun, Optimization.map_inner_multivariateGaussian hcov (WithLp.toLp 2 dBar) w,
    inner_toLp_transpose_mulVec (demandPathMatrix β) p (WithLp.toLp 2 dBar), WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, dotProduct_demandPathMatrix_cov_eq]

/-- Univariate Gaussian projection of `(A *ᵥ d) ⬝ᵥ p` under factored covariance `D * Dᵀ`. -/
theorem map_demandCost_multivariateGaussian (dBar : H_idx × K_idx → ℝ)
    (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ) (β p : PathIndex H_idx K_idx R → ℝ) :
    (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 dBar) (D * Dᵀ)).map
        (fun d : EuclideanSpace ℝ (H_idx × K_idx) ↦ (demandPathMatrix β *ᵥ WithLp.ofLp d) ⬝ᵥ p) =
      ProbabilityTheory.gaussianReal ((demandPathMatrix β *ᵥ dBar) ⬝ᵥ p)
        (p ⬝ᵥ (demandPathMatrix β * (D * Dᵀ) * (demandPathMatrix β)ᵀ) *ᵥ p).toNNReal :=
  map_demandCost_multivariateGaussian_of_posSemidef dBar
    (Optimization.posSemidef_mul_transpose_self D) β p

/-- Quadratic-form identity `pᵀ A (D Dᵀ) Aᵀ p = ‖(A D)ᵀ p‖_2^2`. -/
theorem demandCost_variance_eq_norm_sq (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (β p : PathIndex H_idx K_idx R → ℝ) :
    p ⬝ᵥ (demandPathMatrix β * (D * Dᵀ) * (demandPathMatrix β)ᵀ) *ᵥ p =
      ‖WithLp.toLp 2 ((demandPathMatrix β * D)ᵀ *ᵥ p)‖ ^ 2 := by
  rw [← dotProduct_demandPathMatrix_cov_eq, ← WithLp.ofLp_toLp 2 ((demandPathMatrix β)ᵀ *ᵥ p),
    Optimization.dotProduct_mul_transpose_self_mulVec D, toEuclideanLin_transpose_demandCost]

/-- Square-root identity `√(pᵀ A (D Dᵀ) Aᵀ p) = ‖(A D)ᵀ p‖_2`. -/
theorem sqrt_demandCost_variance_eq_norm (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (β p : PathIndex H_idx K_idx R → ℝ) :
    √(p ⬝ᵥ (demandPathMatrix β * (D * Dᵀ) * (demandPathMatrix β)ᵀ) *ᵥ p) =
      ‖WithLp.toLp 2 ((demandPathMatrix β * D)ᵀ *ᵥ p)‖ := by
  rw [demandCost_variance_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma demandCost_event_eq (β p : PathIndex H_idx K_idx R → ℝ) (b : ℝ) :
    {d : EuclideanSpace ℝ (H_idx × K_idx) | (demandPathMatrix β *ᵥ WithLp.ofLp d) ⬝ᵥ p ≤ b} =
      {d | ⟪WithLp.toLp 2 ((demandPathMatrix β)ᵀ *ᵥ p), d⟫_ℝ ≤ b} := by
  ext d; simp [inner_toLp_transpose_mulVec]

/-- Nondegenerate Gaussian chance-constraint equivalence across all `ε ∈ (0, 1)` when the projected
variance `pᵀ A (D Dᵀ) Aᵀ p` is strictly positive. -/
theorem prop_demand_uncertain_step1_of_pos_var {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (dBar : H_idx × K_idx → ℝ) {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ}
    {β p : PathIndex H_idx K_idx R → ℝ}
    (hvar : 0 < p ⬝ᵥ (demandPathMatrix β * (D * Dᵀ) * (demandPathMatrix β)ᵀ) *ᵥ p) (b : ℝ) :
    1 - ε ≤ (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 dBar) (D * Dᵀ)).real
        {d | (demandPathMatrix β *ᵥ WithLp.ofLp d) ⬝ᵥ p ≤ b} ↔
      (demandPathMatrix β *ᵥ dBar) ⬝ᵥ p + ProbabilityTheory.stdNormalQuantile (1 - ε) *
        ‖WithLp.toLp 2 ((demandPathMatrix β * D)ᵀ *ᵥ p)‖ ≤ b := by
  have hw_norm : ‖Matrix.toEuclideanLin Dᵀ (WithLp.toLp 2 ((demandPathMatrix β)ᵀ *ᵥ p))‖ ≠ 0 := by
    rw [toEuclideanLin_transpose_demandCost]; intro h0
    rw [demandCost_variance_eq_norm_sq, h0, zero_pow two_ne_zero] at hvar; exact lt_irrefl 0 hvar
  rw [demandCost_event_eq, Optimization.gaussian_chance_le_iff_of_norm_ne_zero hε0 hε1 hw_norm
      (WithLp.toLp 2 dBar) b,
    inner_toLp_transpose_mulVec (demandPathMatrix β) p (WithLp.toLp 2 dBar), WithLp.ofLp_toLp,
    toEuclideanLin_transpose_demandCost]

/-- Unconditional high-confidence Gaussian chance-constraint equivalence (`0 < ε`, `ε ≤ 1 / 2`). -/
theorem prop_demand_uncertain_step1 {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (dBar : H_idx × K_idx → ℝ) (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (β p : PathIndex H_idx K_idx R → ℝ) (b : ℝ) :
    1 - ε ≤ (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 dBar) (D * Dᵀ)).real
        {d | (demandPathMatrix β *ᵥ WithLp.ofLp d) ⬝ᵥ p ≤ b} ↔
      (demandPathMatrix β *ᵥ dBar) ⬝ᵥ p + ProbabilityTheory.stdNormalQuantile (1 - ε) *
        ‖WithLp.toLp 2 ((demandPathMatrix β * D)ᵀ *ᵥ p)‖ ≤ b := by
  rw [demandCost_event_eq, Optimization.gaussian_chance_le_iff_socp hε0 hε_half
      (WithLp.toLp 2 dBar) _ D b,
    inner_toLp_transpose_mulVec (demandPathMatrix β) p (WithLp.toLp 2 dBar), WithLp.ofLp_toLp,
    toEuclideanLin_transpose_demandCost]

end ProjectionAndCounterpart

section EllipsoidSupportAndProp1
variable {H_idx K_idx : Type*} [Fintype H_idx] [Fintype K_idx]

/-- Support function of `zEllipsoid H_idx K_idx ρ` for `ρ ≥ 0`: `σ_{Z_E}(y) = ρ ‖y‖_2`. -/
theorem supportFun_zEllipsoid {ρ : ℝ} (hρ : 0 ≤ ρ) (y : EuclideanSpace ℝ (H_idx × K_idx)) :
    supportFun (innerₗ (EuclideanSpace ℝ (H_idx × K_idx))) (zEllipsoid H_idx K_idx ρ) y =
      ((ρ * ‖y‖ : ℝ) : EReal) :=
  zEllipsoid_def H_idx K_idx ρ ▸ Optimization.supportFun_closedBall hρ y

/-- Legendre–Fenchel conjugate of `charIndicator (zEllipsoid H_idx K_idx ρ)` for `ρ ≥ 0`. -/
theorem fenchelConjugate_charIndicator_zEllipsoid {ρ : ℝ} (hρ : 0 ≤ ρ)
    (y : EuclideanSpace ℝ (H_idx × K_idx)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (H_idx × K_idx)))
      (charIndicator (zEllipsoid H_idx K_idx ρ)) y = ((ρ * ‖y‖ : ℝ) : EReal) := by
  rw [fenchelConjugate_charIndicator]; exact supportFun_zEllipsoid hρ y

/-- Divergence of the Legendre–Fenchel conjugate for the `{1, 0}`-valued membership function of
`zEllipsoid H_idx K_idx ρ` at every nonzero direction `y ≠ 0`. -/
theorem prop_demand_uncertain_zeroOneIndicator_fenchel_eq_top (ρ : ℝ)
    {y : EuclideanSpace ℝ (H_idx × K_idx)} (hy : y ≠ 0) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (H_idx × K_idx)))
      (fun z ↦ by classical exact if z ∈ zEllipsoid H_idx K_idx ρ then (1 : EReal) else 0) y =
      ⊤ := Optimization.fenchelConjugate_zeroOneIndicator_eq_top (zEllipsoid H_idx K_idx ρ) hy

/-- Ellipsoidal robust counterpart (`ρ ≥ 0`): `(A dBar + A D z)ᵀ p ≤ b` holds on `zEllipsoid` iff
`(A dBar)ᵀ p + ρ ‖(A D)ᵀ p‖_2 ≤ b`. -/
theorem prop_demand_uncertain_step2 [DecidableEq H_idx] [DecidableEq K_idx]
    {R : K_idx → Type*} [∀ k, Fintype (R k)] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (dBar : H_idx × K_idx → ℝ) (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (β p : PathIndex H_idx K_idx R → ℝ) (b : ℝ) :
    (∀ z ∈ zEllipsoid H_idx K_idx ρ,
        (demandPathMatrix β *ᵥ dBar + (demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p ≤ b) ↔
      (demandPathMatrix β *ᵥ dBar) ⬝ᵥ p +
        ρ * ‖WithLp.toLp 2 ((demandPathMatrix β * D)ᵀ *ᵥ p)‖ ≤ b := by
  let y : EuclideanSpace ℝ (H_idx × K_idx) := WithLp.toLp 2 ((demandPathMatrix β * D)ᵀ *ᵥ p)
  have hpoint : ∀ z : EuclideanSpace ℝ (H_idx × K_idx),
      ((demandPathMatrix β *ᵥ dBar + (demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p ≤ b) ↔
        ⟪z, y⟫_ℝ ≤ b - (demandPathMatrix β *ᵥ dBar) ⬝ᵥ p := fun z ↦ by
    rw [add_dotProduct, ← inner_toLp_transpose_mulVec (demandPathMatrix β * D) p z,
      real_inner_comm, ← le_sub_iff_add_le']
  simp_rw [zEllipsoid_def, hpoint]
  rw [Optimization.forall_mem_closedBall_inner_le_iff hρ y
    (b - (demandPathMatrix β *ᵥ dBar) ⬝ᵥ p), le_sub_iff_add_le']

/-- Exact equivalence between `P[(A d)ᵀ p ≤ b] ≥ 1 - ε` under `d ~ N(dBar, D Dᵀ)` and
`∀ z ∈ zEllipsoid H_idx K_idx (Φ⁻¹(1 - ε)), (A dBar + A D z)ᵀ p ≤ b` for `ε ∈ (0, 1 / 2]`. -/
theorem prop_demand_uncertain [DecidableEq H_idx] [DecidableEq K_idx]
    {R : K_idx → Type*} [∀ k, Fintype (R k)] {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (dBar : H_idx × K_idx → ℝ) (D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ)
    (β p : PathIndex H_idx K_idx R → ℝ) (b : ℝ) :
    1 - ε ≤ (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 dBar) (D * Dᵀ)).real
        {d | (demandPathMatrix β *ᵥ WithLp.ofLp d) ⬝ᵥ p ≤ b} ↔
      ∀ z ∈ zEllipsoid H_idx K_idx (ProbabilityTheory.stdNormalQuantile (1 - ε)),
        (demandPathMatrix β *ᵥ dBar + (demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p ≤ b := by
  have hρ : 0 ≤ ProbabilityTheory.stdNormalQuantile (1 - ε) :=
    (ProbabilityTheory.stdNormalQuantile_one_sub_nonneg_iff hε0
      (lt_of_le_of_lt hε_half (by norm_num))).mpr hε_half
  rw [prop_demand_uncertain_step1 hε0 hε_half, prop_demand_uncertain_step2 hρ]

end EllipsoidSupportAndProp1

private lemma const_beta_transpose_mulVec_of_validPathShares {H_idx K_idx : Type*}
    [Fintype H_idx] [DecidableEq H_idx] [Fintype K_idx] [DecidableEq K_idx]
    {R : K_idx → Type*} [∀ k, Fintype (R k)] {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (c : ℝ) :
    (demandPathMatrix (fun _ ↦ c))ᵀ *ᵥ p = fun _ ↦ c := by
  ext ⟨h, k⟩; rw [transpose_demandPathMatrix_mulVec, ← Finset.mul_sum, hp.sum_eq_one h k, mul_one]

/-- Concrete transit-network counterexample for `ε = 3 / 4 ∈ (1 / 2, 1)` on `H_idx = Fin 1`,
`K_idx = Fin 1`, `R _ = Fin 2` with valid uniform shares `p`, `dBar > 0`, `D = 1` (`D.PosDef`), and
`β > 0`: the ellipsoidal constraint holds vacuously while the Gaussian chance constraint fails. -/
theorem prop_demand_uncertain_counterexample_gt_half :
    let R : Fin 1 → Type := fun _ ↦ Fin 2
    let p : PathIndex (Fin 1) (Fin 1) R → ℝ := uniformPathShares R
    let dBar : Fin 1 × Fin 1 → ℝ := fun _ ↦ 1; let D : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
    let β : PathIndex (Fin 1) (Fin 1) R → ℝ := fun _ ↦ 1; let ε : ℝ := 3 / 4
    ValidPathShares R p ∧ (∀ hk, 0 < dBar hk) ∧ D.PosDef ∧ (∀ idx, 0 < β idx) ∧
      ε ∈ Set.Ioo (1 / 2) 1 ∧ ∃ b : ℝ,
        (∀ z ∈ zEllipsoid (Fin 1) (Fin 1) (ProbabilityTheory.stdNormalQuantile (1 - ε)),
          (demandPathMatrix β *ᵥ dBar + (demandPathMatrix β * D) *ᵥ WithLp.ofLp z) ⬝ᵥ p ≤ b) ∧
        ¬ (1 - ε ≤ (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 dBar) (D * Dᵀ)).real
            {d | (demandPathMatrix β *ᵥ WithLp.ofLp d) ⬝ᵥ p ≤ b}) := by
  extract_lets R p dBar D β ε
  have hp : ValidPathShares R p := validPathShares_uniformPathShares fun _ ↦ inferInstance
  have hρ_neg : ProbabilityTheory.stdNormalQuantile (1 - ε) < 0 :=
    (ProbabilityTheory.stdNormalQuantile_one_sub_neg_iff (by norm_num [ε]) (by norm_num [ε])).mpr
      (by norm_num [ε])
  have hvec : (demandPathMatrix β * D)ᵀ *ᵥ p = fun _ ↦ 1 :=
    (Matrix.mul_one (demandPathMatrix β)).symm ▸ const_beta_transpose_mulVec_of_validPathShares hp 1
  have hnorm : ‖WithLp.toLp 2 ((demandPathMatrix β * D)ᵀ *ᵥ p)‖ = 1 := by
    rw [hvec, PiLp.norm_eq_of_L2]; simp
  have hvar : 0 < p ⬝ᵥ (demandPathMatrix β * (D * Dᵀ) * (demandPathMatrix β)ᵀ) *ᵥ p := by
    rw [demandCost_variance_eq_norm_sq D β p, hnorm]; norm_num
  have hmean : (demandPathMatrix β *ᵥ dBar) ⬝ᵥ p = 1 := by
    rw [← WithLp.ofLp_toLp 2 dBar, ← inner_toLp_transpose_mulVec (demandPathMatrix β) p,
      const_beta_transpose_mulVec_of_validPathShares hp 1, PiLp.inner_apply]; simp [dBar]
  refine ⟨hp, fun _ ↦ zero_lt_one, Matrix.PosDef.one, fun _ ↦ zero_lt_one,
    ⟨by norm_num [ε], by norm_num [ε]⟩, ProbabilityTheory.stdNormalQuantile (1 - ε), ?_, ?_⟩
  · rw [zEllipsoid_def, Metric.closedBall_eq_empty.mpr hρ_neg]; exact fun _ hz ↦ False.elim hz
  · rw [prop_demand_uncertain_step1_of_pos_var (by norm_num [ε]) (by norm_num [ε]) dBar hvar,
      hmean, hnorm, mul_one]; linarith

end GaussianDemandChance

/-! ### 3. Intersected support functions and polyhedral support duality -/

section SupportDuality

/-- Support function of a `k`-fold convex intersection (`1 ≤ k`) with intersecting relative
interiors equals the attained minimum of `∑ i, supportFun (innerₗ _) (Z i) (y_part i)` over
`∑ i, y_part i = y`. -/
theorem lemma_rc_supportFun_min {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    {Z : Fin k → Set (EuclideanSpace ℝ ι)} (hconv : ∀ i, Convex ℝ (Z i))
    (hri : (⋂ i : Fin k, intrinsicInterior ℝ (Z i)).Nonempty) (y : EuclideanSpace ℝ ι) :
    IsLeast {val : EReal | ∃ y_part : Fin k → EuclideanSpace ℝ ι, (∑ i, y_part i = y) ∧
        val = ∑ i, supportFun (innerₗ (EuclideanSpace ℝ ι)) (Z i) (y_part i)}
      (supportFun (innerₗ (EuclideanSpace ℝ ι)) (⋂ i : Fin k, Z i) y) :=
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; Optimization.isLeast_sum_supportFun_of_iInter hconv hri y

/-- Exact robust-counterpart decomposition over `⋂ i : Fin k, Z i` (`1 ≤ k`) for a linear
inequality `(aBar + P *ᵥ z) ⬝ᵥ x ≤ b` under intersecting relative interiors. -/
theorem lemma_rc_constraint_iff {κ ι : Type*} [Fintype κ] [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    {Z : Fin k → Set (EuclideanSpace ℝ ι)} (hconv : ∀ i, Convex ℝ (Z i))
    (hri : (⋂ i : Fin k, intrinsicInterior ℝ (Z i)).Nonempty)
    (aBar : κ → ℝ) (P : Matrix κ ι ℝ) (x : κ → ℝ) (b : ℝ) :
    (∀ z ∈ ⋂ i : Fin k, Z i, (aBar + P *ᵥ WithLp.ofLp z) ⬝ᵥ x ≤ b) ↔
      ∃ y_part : Fin k → EuclideanSpace ℝ ι, (∑ i, y_part i = WithLp.toLp 2 (Pᵀ *ᵥ x)) ∧
        ((aBar ⬝ᵥ x : ℝ) : EReal) +
          ∑ i, supportFun (innerₗ (EuclideanSpace ℝ ι)) (Z i) (y_part i) ≤ (b : EReal) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hpoint : ∀ z : EuclideanSpace ℝ ι,
      (aBar + P *ᵥ WithLp.ofLp z) ⬝ᵥ x = aBar ⬝ᵥ x + ⟪WithLp.toLp 2 (Pᵀ *ᵥ x), z⟫_ℝ := fun z ↦ by
    rw [add_dotProduct, inner_toLp_transpose_mulVec P x z]
  simp_rw [hpoint]
  exact Optimization.forall_mem_iInter_add_inner_le_iff hconv hri (aBar ⬝ᵥ x) b
    (WithLp.toLp 2 (Pᵀ *ᵥ x))

/-- Dual infimum formula for the support function of a nonempty half-space polyhedron. -/
theorem supportFun_polyhedral_eq_iInf {l ι : Type*} [Fintype l] [Fintype ι] {H : Matrix l ι ℝ}
    {c : l → ℝ} (hne : ({z : EuclideanSpace ℝ ι | H *ᵥ WithLp.ofLp z ≤ c}).Nonempty)
    (y : EuclideanSpace ℝ ι) :
    supportFun (innerₗ (EuclideanSpace ℝ ι))
        {z : EuclideanSpace ℝ ι | H *ᵥ WithLp.ofLp z ≤ c} y =
      ⨅ u : {u : l → ℝ // 0 ≤ u ∧ Hᵀ *ᵥ u = WithLp.ofLp y}, ((c ⬝ᵥ u.1 : ℝ) : EReal) := by
  have hset : {z : EuclideanSpace ℝ ι | H *ᵥ WithLp.ofLp z ≤ c} =
      PaperLib.Optimization.euclideanPolyhedron H c := by ext z; simp
  rw [hset] at hne ⊢; exact PaperLib.Optimization.supportFun_euclideanPolyhedron_eq_iInf hne y

/-- Dual attainment for a finite polyhedral support function on a nonempty half-space polyhedron. -/
theorem exists_dual_eq_supportFun_polyhedral {l ι : Type*} [Fintype l] [Fintype ι]
    {H : Matrix l ι ℝ} {c : l → ℝ}
    (hne : ({z : EuclideanSpace ℝ ι | H *ᵥ WithLp.ofLp z ≤ c}).Nonempty)
    {y : EuclideanSpace ℝ ι} (hfin : supportFun (innerₗ (EuclideanSpace ℝ ι))
      {z : EuclideanSpace ℝ ι | H *ᵥ WithLp.ofLp z ≤ c} y ≠ ⊤) :
    ∃ u : l → ℝ, 0 ≤ u ∧ Hᵀ *ᵥ u = WithLp.ofLp y ∧
      supportFun (innerₗ (EuclideanSpace ℝ ι))
        {z : EuclideanSpace ℝ ι | H *ᵥ WithLp.ofLp z ≤ c} y = ((c ⬝ᵥ u : ℝ) : EReal) := by
  have hset : {z : EuclideanSpace ℝ ι | H *ᵥ WithLp.ofLp z ≤ c} =
      PaperLib.Optimization.euclideanPolyhedron H c := by ext z; simp
  rw [hset] at hne hfin ⊢
  exact PaperLib.Optimization.exists_dual_eq_supportFun_euclideanPolyhedron hne hfin

/-- Support function of the total-demand budget polyhedron `zPolyBudget dBar D Γ` when nonempty:
`σ_{Z_{P3}}(y₆) = ⨅ u₃ ≥ 0 with y₆ = u₃ • (Dᵀ *ᵥ 1), (Γ - 1) (1ᵀ dBar) u₃`. -/
theorem supportFun_zPolyBudget_eq {H_idx K_idx : Type*} [Fintype H_idx] [Fintype K_idx]
    {dBar : H_idx × K_idx → ℝ} {D : Matrix (H_idx × K_idx) (H_idx × K_idx) ℝ} {Γ : ℝ}
    (hne : (zPolyBudget dBar D Γ).Nonempty) (y₆ : EuclideanSpace ℝ (H_idx × K_idx)) :
    supportFun (innerₗ (EuclideanSpace ℝ (H_idx × K_idx))) (zPolyBudget dBar D Γ) y₆ =
      ⨅ u₃ : {u : ℝ // 0 ≤ u ∧ WithLp.ofLp y₆ = u • (Dᵀ *ᵥ 1)},
        ((((Γ - 1) * ((1 : H_idx × K_idx → ℝ) ⬝ᵥ dBar) * u₃.1) : ℝ) : EReal) := by
  let H₃ : Matrix Unit (H_idx × K_idx) ℝ := onesRowMatrix H_idx K_idx * D
  let c₃ : Unit → ℝ := fun _ ↦ (Γ - 1) * ((1 : H_idx × K_idx → ℝ) ⬝ᵥ dBar)
  have hset : zPolyBudget dBar D Γ = PaperLib.Optimization.euclideanPolyhedron H₃ c₃ :=
    zPolyBudget_eq_euclideanPolyhedron dBar D Γ
  rw [hset] at hne ⊢; rw [PaperLib.Optimization.supportFun_euclideanPolyhedron_eq_iInf hne y₆]
  have hpred : ∀ u : ℝ, (0 ≤ (fun _ : Unit ↦ u) ∧ H₃ᵀ *ᵥ (fun _ : Unit ↦ u) = WithLp.ofLp y₆) ↔
      (0 ≤ u ∧ WithLp.ofLp y₆ = u • (Dᵀ *ᵥ 1)) := fun u ↦ by
    rw [show (0 ≤ (fun _ : Unit ↦ u)) ↔ 0 ≤ u from ⟨fun h ↦ h (), fun h _ ↦ h⟩,
      transpose_onesRowMatrix_mul_mulVec_eq_smul D u, eq_comm]
  let e : {u : Unit → ℝ // 0 ≤ u ∧ H₃ᵀ *ᵥ u = WithLp.ofLp y₆} ≃
      {u : ℝ // 0 ≤ u ∧ WithLp.ofLp y₆ = u • (Dᵀ *ᵥ 1)} :=
    { toFun := fun v ↦ ⟨v.1 (), (hpred (v.1 ())).mp ⟨v.2.1, v.2.2⟩⟩
      invFun := fun u ↦ ⟨fun _ ↦ u.1, (hpred u.1).mpr u.2⟩
      left_inv := fun v ↦ Subtype.ext (funext fun u ↦ by cases u; rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← e.iInf_comp]; exact iInf_congr fun v ↦ by simp [e, c₃, dotProduct]

end SupportDuality
end Papers.arxiv_2201_01437
