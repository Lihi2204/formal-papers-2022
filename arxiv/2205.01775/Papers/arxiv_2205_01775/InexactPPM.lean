module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, "Proximal
   stabilized Interior Point Methods for quadratic programming and low-frequency-updates
   preconditioning techniques", arXiv:2205.01775v1, https://arxiv.org/abs/2205.01775. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01775.ConvexFormulation

import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Inexact Proximal Point Method for Convex Quadratic Programming

Formalization of the exact proximal point method (`\eqref{eq:PPM_TL}`, Section 2.1) and the inexact
proximal point method (`\eqref{eq:Inexat_crit}`–`\eqref{eq:rate_of_convergence}`, Section 2.2,
Definition 1 and Theorem 1 Items 1–4) of Cipolla and Gondzio (`arXiv:2205.01775v1`) under standard
Lean axioms (with Section 2.3 natural residuals and Algorithm 1 stopping rule in
`Papers/arxiv-2205.01775/NaturalResiduals.lean`).

## Main declarations

- **Subproblem operator and inexactness criteria**: `subproblemOperator`,
  `zero_mem_subproblemOperator_iff_eq_saddleProxOp`, `subproblemOperator_nonempty_iff`,
  `isClosed_subproblemOperator`, `infDist_eq_sInf_norm`, `InexactCriterionA`, `InexactCriterionB`,
  `inexactCriterionB_imp_inexactCriterionA`.
- **Global convergence and subdifferential residual criterion**:
  `norm_sub_saddleProxOp_le_of_mem_subproblemOperator`, `theorem1_item1_witness`, `theorem1_item1`,
  `theorem1_item2_isBounded_iff`, `theorem1_item2_convergence`, `exact_ppm_tendsto_zeroSet`.
- **Zero-Lipschitzness, polyhedrality, and Q-linear convergence rate**: `IsZeroLipschitzAtZero`,
  `theorem1_item3_linear_convergence_sigma`, `theorem1_item3_eventual_contraction_sigma`,
  `theorem1_item3_linear_convergence_euclidean_eq`,
  `exists_counterexample_theorem1_item3_unequal_reg`,
  `isPolyhedralMultifunction_inv_saddleOperator`,
  `exists_isZeroLipschitzAtZero_of_isPolyhedralMultifunction`,
  `theorem1_item4_polyhedral_zeroLipschitz`, `theorem1_unconditional_linear_convergence`.

## Source correspondence

- `Reg_Aug_IPM.tex`, Section 2.1 (`\eqref{eq:PPM_TL}`, lines 274–285): `exact_ppm_tendsto_zeroSet`.
- `Reg_Aug_IPM.tex`, Section 2.2 (lines 318–375): `InexactCriterionA`, `InexactCriterionB`,
  `infDist_eq_sInf_norm`, `subproblemOperator`, `theorem1_item1`, `theorem1_item2_isBounded_iff`,
  `theorem1_item2_convergence`, `IsZeroLipschitzAtZero`,
  `theorem1_item3_linear_convergence_sigma`, `theorem1_item3_eventual_contraction_sigma`,
  `theorem1_item3_linear_convergence_euclidean_eq`,
  `exists_counterexample_theorem1_item3_unequal_reg`,
  `isPolyhedralMultifunction_inv_saddleOperator`, `theorem1_item4_polyhedral_zeroLipschitz`,
  `theorem1_unconditional_linear_convergence`.

## Formalization notes

- **Weighted metric in the Q-linear convergence rate** (`Reg_Aug_IPM.tex`, line 362): the upper
  bound $a / (a^2 + (1 / \max\{\rho, \delta\})^2)^{1/2}$ on the asymptotic contraction ratio holds
  in the $\Sigma$-weighted metric `MonotoneOperator.metricInfDist (regMetricOp dFree dPos m ρ δ)`
  (`theorem1_item3_linear_convergence_sigma`) and in the unweighted Euclidean metric when
  $\rho = \delta$ (`theorem1_item3_linear_convergence_euclidean_eq`). When $\rho \neq \delta$, the
  unweighted Euclidean distance ratio can exceed $1$ infinitely often, as demonstrated by
  `exists_counterexample_theorem1_item3_unequal_reg` ($\rho = 1$, $\delta = 100$, ratio
  $\sqrt{101}/2 > 1$).
-/

public section

namespace Papers.arxiv_2205_01775

open Bornology Filter Set Topology
open scoped InnerProductSpace Matrix

/-! ### Subdifferential Residual Operator $S_k$, Distance, and Inexactness Criteria -/

section SubproblemAndCriteria

/-- The regularized subproblem set-valued operator
$S_k(z) = T_{\mathcal{L}}(z) + \Sigma(z - z_k)$ on `PrimalDualSpace dFree dPos m`. -/
noncomputable def subproblemOperator {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ) (zk z : PrimalDualSpace dFree dPos m) :
    Set (PrimalDualSpace dFree dPos m) :=
  MonotoneOperator.opAdd
    (saddleOperator H g A b)
    (MonotoneOperator.ofFun fun w ↦ regMetricOp dFree dPos m ρ δ (w - zk)) z

/-- Definitional unfolding of `subproblemOperator`. -/
theorem subproblemOperator_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ) (zk : PrimalDualSpace dFree dPos m) :
    subproblemOperator H g A b ρ δ zk =
      MonotoneOperator.opAdd
        (saddleOperator H g A b)
        (MonotoneOperator.ofFun fun w ↦ regMetricOp dFree dPos m ρ δ (w - zk)) := by
  rfl

/-- Membership characterization for `subproblemOperator`:
$w \in S_k(z) \iff w - \Sigma(z - z_k) \in T_{\mathcal{L}}(z)$. -/
@[simp, grind =]
theorem mem_subproblemOperator_iff {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ) (zk z w : PrimalDualSpace dFree dPos m) :
    w ∈ subproblemOperator H g A b ρ δ zk z ↔
      w - regMetricOp dFree dPos m ρ δ (z - zk) ∈ saddleOperator H g A b z := by
  rw [subproblemOperator_def, MonotoneOperator.mem_opAdd_iff]
  simp only [MonotoneOperator.mem_ofFun_iff]
  exact ⟨fun ⟨u, hu, _, rfl, huv⟩ ↦ by
      have hu_eq : u = w - regMetricOp dFree dPos m ρ δ (z - zk) := by rw [← huv]; abel
      rwa [← hu_eq],
    fun hw ↦ ⟨w - regMetricOp dFree dPos m ρ δ (z - zk), hw,
      regMetricOp dFree dPos m ρ δ (z - zk), rfl, sub_add_cancel _ _⟩⟩

/-- Exact subproblem optimality characterization:
$0 \in S_k(z) \iff z = \mathcal{P}(z_k)$ for $H \succeq 0$ and $\rho, \delta > 0$. -/
theorem zero_mem_subproblemOperator_iff_eq_saddleProxOp {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (zk z : PrimalDualSpace dFree dPos m) :
    (0 : PrimalDualSpace dFree dPos m) ∈ subproblemOperator H g A b ρ δ zk z ↔
      z = saddleProxOp H g A b ρ δ zk := by
  rw [subproblemOperator_def, ← eq_saddleProxOp_iff_regSaddle hH g A b hρ hδ z zk]

/-- Effective domain of `subproblemOperator H g A b ρ δ zk`:
$S_k(z)$ is nonempty if and only if $z \in D$. -/
theorem subproblemOperator_nonempty_iff {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ) (zk z : PrimalDualSpace dFree dPos m) :
    (subproblemOperator H g A b ρ δ zk z).Nonempty ↔ z ∈ primalDualDomain dFree dPos m := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hz ↦ ?_⟩
  · rw [mem_subproblemOperator_iff, mem_saddleOperator_iff,
      VariationalAnalysis.mem_convexNormalCone_iff] at hw
    exact hw.1
  · refine ⟨saddleAffineMap H g A b z + regMetricOp dFree dPos m ρ δ (z - zk), ?_⟩
    rw [mem_subproblemOperator_iff, mem_saddleOperator_iff]
    simpa [sub_add_cancel] using VariationalAnalysis.zero_mem_convexNormalCone hz

/-- For every $z$, the set $S_k(z)$ is closed in `PrimalDualSpace dFree dPos m`. -/
theorem isClosed_subproblemOperator {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ) (zk z : PrimalDualSpace dFree dPos m) :
    IsClosed (subproblemOperator H g A b ρ δ zk z) := by
  let c : PrimalDualSpace dFree dPos m :=
    saddleAffineMap H g A b z + regMetricOp dFree dPos m ρ δ (z - zk)
  have heq : subproblemOperator H g A b ρ δ zk z =
      (fun w ↦ w - c) ⁻¹'
        VariationalAnalysis.convexNormalCone (primalDualDomain dFree dPos m) z := by
    ext w
    rw [Set.mem_preimage, mem_subproblemOperator_iff, mem_saddleOperator_iff,
      show w - regMetricOp dFree dPos m ρ δ (z - zk) - saddleAffineMap H g A b z = w - c by
        dsimp only [c]; abel]
  rw [heq]
  exact (VariationalAnalysis.isClosed_convexNormalCone (primalDualDomain dFree dPos m) z).preimage
    (continuous_id.sub continuous_const)

/-- Infimal-norm characterization of `Metric.infDist z C` for any nonempty set `C` in a real
seminormed space. -/
theorem infDist_eq_sInf_norm {E : Type*} [SeminormedAddCommGroup E]
    (z : E) {C : Set E} (hC : C.Nonempty) :
    Metric.infDist z C = sInf ((fun c ↦ ‖z - c‖) '' C) := by
  refine le_antisymm (le_csInf (hC.image _) ?_) ((Metric.le_infDist hC).mpr fun c hc ↦ ?_)
  · rintro _ ⟨c, hc, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hc).trans_eq (dist_eq_norm z c)
  · rw [dist_eq_norm]
    exact csInf_le ⟨0, fun _ ⟨y, _, hy⟩ ↦ hy ▸ norm_nonneg _⟩ ⟨c, hc, rfl⟩

/-- Summable-error inexact proximal point criterion `(A)`:
$0 \le \varepsilon_k$ and $\|z_{k+1} - \mathcal{P}(z_k)\| \le \varepsilon_k$ for all
$k \in \mathbb{N}$. -/
def InexactCriterionA {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ) (z : ℕ → PrimalDualSpace dFree dPos m) (ε : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 ≤ ε k) ∧ ∀ k : ℕ, ‖z (k + 1) - saddleProxOp H g A b ρ δ (z k)‖ ≤ ε k

/-- Definitional unfolding of `InexactCriterionA`. -/
theorem inexactCriterionA_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ) (z : ℕ → PrimalDualSpace dFree dPos m) (ε : ℕ → ℝ) :
    InexactCriterionA H g A b ρ δ z ε ↔
      (∀ k : ℕ, 0 ≤ ε k) ∧ ∀ k : ℕ, ‖z (k + 1) - saddleProxOp H g A b ρ δ (z k)‖ ≤ ε k :=
  Iff.rfl

/-- Logical characterization of `InexactCriterionA`. -/
@[simp, grind =]
theorem inexactCriterionA_iff {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ) (z : ℕ → PrimalDualSpace dFree dPos m) (ε : ℕ → ℝ) :
    InexactCriterionA H g A b ρ δ z ε ↔
      (∀ k : ℕ, 0 ≤ ε k) ∧ ∀ k : ℕ, ‖z (k + 1) - saddleProxOp H g A b ρ δ (z k)‖ ≤ ε k :=
  Iff.rfl

/-- Relative-step inexact proximal point criterion `(B)`:
$0 \le \varepsilon_k$ and
$\|z_{k+1} - \mathcal{P}(z_k)\| \le \varepsilon_k \min\{1, \|z_{k+1} - z_k\|\}$
for all $k \in \mathbb{N}$. -/
def InexactCriterionB {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ) (z : ℕ → PrimalDualSpace dFree dPos m) (ε : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 ≤ ε k) ∧
    ∀ k : ℕ, ‖z (k + 1) - saddleProxOp H g A b ρ δ (z k)‖ ≤ ε k * min 1 ‖z (k + 1) - z k‖

/-- Definitional unfolding of `InexactCriterionB`. -/
theorem inexactCriterionB_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ) (z : ℕ → PrimalDualSpace dFree dPos m) (ε : ℕ → ℝ) :
    InexactCriterionB H g A b ρ δ z ε ↔
      (∀ k : ℕ, 0 ≤ ε k) ∧
        ∀ k : ℕ, ‖z (k + 1) - saddleProxOp H g A b ρ δ (z k)‖ ≤ ε k * min 1 ‖z (k + 1) - z k‖ :=
  Iff.rfl

/-- Logical characterization of `InexactCriterionB`. -/
@[simp, grind =]
theorem inexactCriterionB_iff {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ) (z : ℕ → PrimalDualSpace dFree dPos m) (ε : ℕ → ℝ) :
    InexactCriterionB H g A b ρ δ z ε ↔
      (∀ k : ℕ, 0 ≤ ε k) ∧
        ∀ k : ℕ, ‖z (k + 1) - saddleProxOp H g A b ρ δ (z k)‖ ≤ ε k * min 1 ‖z (k + 1) - z k‖ :=
  Iff.rfl

/-- Relative inexactness `InexactCriterionB` implies absolute inexactness `InexactCriterionA` with
the same tolerance sequence $\varepsilon_k$. -/
theorem inexactCriterionB_imp_inexactCriterionA {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    {g : PrimalSpace dFree dPos} {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ}
    {b : DualSpace m} {ρ δ : ℝ} {z : ℕ → PrimalDualSpace dFree dPos m} {ε : ℕ → ℝ}
    (hB : InexactCriterionB H g A b ρ δ z ε) :
    InexactCriterionA H g A b ρ δ z ε := by
  refine ⟨hB.1, fun k ↦ (hB.2 k).trans ?_⟩
  simpa using mul_le_mul_of_nonneg_left (min_le_left 1 ‖z (k + 1) - z k‖) (hB.1 k)

end SubproblemAndCriteria

/-! ### Convergence of the Inexact Proximal Point Method -/

section InexactPPMConvergence

/-- Pointwise subdifferential residual error bound: for any $w \in S_k(z_+)$,
$\|z_+ - \mathcal{P}(z_k)\| \le \frac{1}{\min\{\rho, \delta\}} \|w\|$. -/
theorem norm_sub_saddleProxOp_le_of_mem_subproblemOperator {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {zk zNext w : PrimalDualSpace dFree dPos m}
    (hw : w ∈ subproblemOperator H g A b ρ δ zk zNext) :
    ‖zNext - saddleProxOp H g A b ρ δ zk‖ ≤ (1 / min ρ δ) * ‖w‖ := by
  let M := regMetricOp dFree dPos m ρ δ
  have hM := isMetricOperator_regMetricOp dFree dPos m hρ hδ
  have hmetric := (isMaximalMonotone_saddleOperator hH g A b).metricNorm_sub_precondResolvent_le
    hM zero_lt_one (z := zk) ((mem_subproblemOperator_iff H g A b ρ δ zk zNext w).mp hw)
  rw [one_smul, add_sub_cancel] at hmetric
  have hmin_pos : 0 < min ρ δ := lt_min hρ hδ
  have hsqrt_pos : 0 < Real.sqrt (min ρ δ) := Real.sqrt_pos.mpr hmin_pos
  have hlow := MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM
    (zNext - saddleProxOp H g A b ρ δ zk)
  rw [saddleProxOp_apply] at hlow ⊢
  exact ((le_div_iff₀' hsqrt_pos).mpr (hlow.trans hmetric)).trans_eq
    (by rw [mul_div_right_comm, div_div, Real.mul_self_sqrt hmin_pos.le])

/-- Witness form of the subdifferential residual criterion: if there exists $w \in S_k(z_{k+1})$
with $\|w\| \le \min\{\rho, \delta\}\,\varepsilon_k \min\{1, \|z_{k+1} - z_k\|\}$, then
$\|z_{k+1} - \mathcal{P}(z_k)\| \le \varepsilon_k \min\{1, \|z_{k+1} - z_k\|\}$. -/
theorem theorem1_item1_witness {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {zk zNext : PrimalDualSpace dFree dPos m} {εk : ℝ}
    (hw : ∃ w ∈ subproblemOperator H g A b ρ δ zk zNext,
      ‖w‖ ≤ min ρ δ * εk * min 1 ‖zNext - zk‖) :
    ‖zNext - saddleProxOp H g A b ρ δ zk‖ ≤ εk * min 1 ‖zNext - zk‖ := by
  obtain ⟨w, hw_mem, hw_le⟩ := hw
  have hmin_pos : 0 < min ρ δ := lt_min hρ hδ
  exact (norm_sub_saddleProxOp_le_of_mem_subproblemOperator hH g A b hρ hδ hw_mem).trans <|
    (mul_le_mul_of_nonneg_left hw_le (one_div_nonneg.mpr hmin_pos.le)).trans_eq
      (by field_simp [hmin_pos.ne'])

/-- Subdifferential residual bound for `InexactCriterionB`: if $z_{k+1} \in D$ and
$\mathrm{dist}(0, S_k(z_{k+1})) \le \min\{\rho, \delta\}\,\varepsilon_k
\min\{1, \|z_{k+1} - z_k\|\}$, then
$\|z_{k+1} - \mathcal{P}(z_k)\| \le \varepsilon_k \min\{1, \|z_{k+1} - z_k\|\}$. -/
theorem theorem1_item1 {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {zk zNext : PrimalDualSpace dFree dPos m} {εk : ℝ}
    (hzNext : zNext ∈ primalDualDomain dFree dPos m)
    (hdist : Metric.infDist 0 (subproblemOperator H g A b ρ δ zk zNext) ≤
      min ρ δ * εk * min 1 ‖zNext - zk‖) :
    ‖zNext - saddleProxOp H g A b ρ δ zk‖ ≤ εk * min 1 ‖zNext - zk‖ := by
  have hne : (subproblemOperator H g A b ρ δ zk zNext).Nonempty :=
    (subproblemOperator_nonempty_iff H g A b ρ δ zk zNext).mpr hzNext
  obtain ⟨w, hw_mem, hw_dist⟩ :=
    (isClosed_subproblemOperator H g A b ρ δ zk zNext).exists_infDist_eq_dist hne 0
  rw [dist_zero_left] at hw_dist
  exact theorem1_item1_witness hH g A b hρ hδ ⟨w, hw_mem, hw_dist ▸ hdist⟩

private lemma finiteDimensional_primalDualSpace (dFree dPos m : ℕ) :
    FiniteDimensional ℝ (PrimalDualSpace dFree dPos m) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (PrimalSpace dFree dPos) (DualSpace m)).symm.toLinearEquiv.finiteDimensional

private lemma summable_sq_of_summable_nonneg {ε : ℕ → ℝ}
    (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε) : Summable (fun k ↦ ε k ^ 2) := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hε_sum.tendsto_atTop_zero 1 zero_lt_one
  refine (summable_nat_add_iff K).mp (Summable.of_nonneg_of_le
    (fun k ↦ sq_nonneg _) (fun k ↦ ?_) ((summable_nat_add_iff K).mpr hε_sum))
  have hle : ε (k + K) ≤ 1 := by
    have hd := hK (k + K) (Nat.le_add_left K k)
    rw [dist_zero_right, Real.norm_of_nonneg (hε_nn _)] at hd
    exact hd.le
  nlinarith [hε_nn (k + K)]

private lemma exists_zeroSet_of_isBounded_inexactPPM {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {z : ℕ → PrimalDualSpace dFree dPos m} {ε : ℕ → ℝ}
    (hε_sum : Summable ε) (hA : InexactCriterionA H g A b ρ δ z ε)
    (hbdd : Bornology.IsBounded (Set.range z)) :
    (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty := by
  have : FiniteDimensional ℝ (PrimalDualSpace dFree dPos m) :=
    finiteDimensional_primalDualSpace dFree dPos m
  let M := regMetricOp dFree dPos m ρ δ
  have hM := isMetricOperator_regMetricOp dFree dPos m hρ hδ
  have hT := isMaximalMonotone_saddleOperator hH g A b
  let p : ℕ → PrimalDualSpace dFree dPos m := fun j ↦ saddleProxOp H g A b ρ δ (z j)
  let e : ℕ → ℝ := fun j ↦ MonotoneOperator.metricNorm M (z (j + 1) - p j)
  have he_nn : ∀ j, 0 ≤ e j := fun j ↦ MonotoneOperator.metricNorm_nonneg M _
  have he_sum : Summable e := Summable.of_nonneg_of_le he_nn
    (fun j ↦ (MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM _).trans
      (mul_le_mul_of_nonneg_left (hA.2 j) (Real.sqrt_nonneg _))) (hε_sum.mul_left _)
  have he2_sum : Summable (fun j ↦ e j ^ 2) := summable_sq_of_summable_nonneg he_nn he_sum
  obtain ⟨Rz, hRz⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hRz_nn : 0 ≤ Rz := (norm_nonneg (z 0)).trans (hRz (z 0) (mem_range_self 0))
  let Rp : ℝ := Rz + ∑' j, ε j
  have hRp_nn : 0 ≤ Rp := add_nonneg hRz_nn (tsum_nonneg fun j ↦ hA.1 j)
  have hp_bdd : ∀ j, ‖p j‖ ≤ Rp := fun j ↦ by
    have htri : ‖p j‖ ≤ ‖z (j + 1)‖ + ‖z (j + 1) - p j‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (z (j + 1)) (z (j + 1) - p j)
    linarith [hRz (z (j + 1)) (mem_range_self (j + 1)),
      (hA.2 j).trans (hε_sum.le_tsum j fun i _ ↦ hA.1 i)]
  let pBar : ℕ → PrimalDualSpace dFree dPos m := fun N ↦
    ((N : ℝ)⁻¹) • ∑ j ∈ Finset.range N, p j
  have hpBar_ball : ∀ N : ℕ, pBar (N + 1) ∈ Metric.closedBall 0 Rp := fun N ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hN : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le), inv_mul_le_iff₀ hN]
    exact (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ hp_bdd j).trans_eq (by simp)
  obtain ⟨zStar, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : PrimalDualSpace dFree dPos m) Rp).tendsto_subseq hpBar_ball
  refine ⟨zStar, hT.mem_of_monotone fun y v hv ↦ ?_⟩
  let By : ℝ := Real.sqrt (max ρ δ) * (Rp + ‖y‖)
  have hBy : ∀ j, MonotoneOperator.metricNorm M (p j - y) ≤ By := fun j ↦
    (MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM _).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le (p j) y).trans
        (add_le_add (hp_bdd j) le_rfl)) (Real.sqrt_nonneg _))
  have hstep : ∀ j, 2 * ⟪p j - y, v⟫_ℝ ≤
      MonotoneOperator.metricNorm M (z j - y) ^ 2 -
        MonotoneOperator.metricNorm M (z (j + 1) - y) ^ 2 +
        (2 * By * e j + e j ^ 2) := fun j ↦ by
    have hp_mem : M (z j - p j) ∈ saddleOperator H g A b (p j) := by
      rw [← one_smul ℝ (M (z j - p j)), ← one_div_one]
      simpa only [p, saddleProxOp_apply] using hT.precondResolvent_mem hM zero_lt_one (z j)
    have hmono : 0 ≤ ⟪p j - y, M (z j - p j) - v⟫_ℝ := hT.isSetMonotone hp_mem hv
    rw [inner_sub_right] at hmono
    have hpol := MonotoneOperator.metricNorm_sub_sq hM (z j - p j) (y - p j)
    have hcomm : ⟪z j - p j, (regMetricOp dFree dPos m ρ δ) (y - p j)⟫_ℝ =
        -⟪p j - y, M (z j - p j)⟫_ℝ := by
      rw [show y - p j = -(p j - y) by abel, map_neg, inner_neg_right, hM.inner_comm]
    rw [show (z j - p j) - (y - p j) = z j - y by abel, hcomm,
      show y - p j = -(p j - y) by abel, MonotoneOperator.metricNorm_neg] at hpol
    have htri : MonotoneOperator.metricNorm M (z (j + 1) - y) ≤
        MonotoneOperator.metricNorm M (p j - y) + e j := by
      simpa [e, sub_add_sub_cancel, add_comm] using
        MonotoneOperator.metricNorm_add_le hM (z (j + 1) - p j) (p j - y)
    have hsq0 := pow_le_pow_left₀ (MonotoneOperator.metricNorm_nonneg M _) htri 2
    have hmul := mul_le_mul_of_nonneg_right (hBy j) (he_nn j)
    linarith [sq_nonneg (MonotoneOperator.metricNorm M (z j - p j))]
  let Ky : ℝ := MonotoneOperator.metricNorm M (z 0 - y) ^ 2 +
    (2 * By * (∑' j, e j) + ∑' j, e j ^ 2)
  have hsum_bd : ∀ N : ℕ, 2 * ∑ j ∈ Finset.range N, ⟪p j - y, v⟫_ℝ ≤ Ky := fun N ↦ by
    have h1 : 2 * ∑ j ∈ Finset.range N, ⟪p j - y, v⟫_ℝ ≤
        (MonotoneOperator.metricNorm M (z 0 - y) ^ 2 -
          MonotoneOperator.metricNorm M (z N - y) ^ 2) +
          (2 * By * ∑ j ∈ Finset.range N, e j + ∑ j ∈ Finset.range N, e j ^ 2) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j _ ↦ hstep j).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_range_sub'
        (fun j ↦ MonotoneOperator.metricNorm M (z j - y) ^ 2) N, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hBy_nn : 0 ≤ 2 * By := by
      have : 0 ≤ By := mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hRp_nn (norm_nonneg y))
      linarith
    nlinarith [sq_nonneg (MonotoneOperator.metricNorm M (z N - y)),
      he_sum.sum_le_tsum (Finset.range N) fun j _ ↦ he_nn j,
      he2_sum.sum_le_tsum (Finset.range N) fun j _ ↦ sq_nonneg _]
  have hinner_bd : ∀ n : ℕ, ⟪pBar (φ n + 1) - y, v⟫_ℝ ≤ Ky / (2 * ((φ n + 1 : ℕ) : ℝ)) :=
    fun n ↦ by
      have hN : (0 : ℝ) < (φ n + 1 : ℕ) := by positivity
      have hsub : pBar (φ n + 1) - y =
          ((φ n + 1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ Finset.range (φ n + 1), (p j - y) := by
        dsimp only [pBar]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
          ← Nat.cast_smul_eq_nsmul ℝ (φ n + 1) y, smul_smul, inv_mul_cancel₀ hN.ne', one_smul]
      rw [hsub, real_inner_smul_left, sum_inner,
        le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((φ n + 1 : ℕ) : ℝ))]
      have h2 := hsum_bd (φ n + 1)
      have hmul : (((φ n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (φ n + 1), ⟪p j - y, v⟫_ℝ) *
          (2 * ((φ n + 1 : ℕ) : ℝ)) = 2 * ∑ j ∈ Finset.range (φ n + 1), ⟪p j - y, v⟫_ℝ := by
        field_simp [hN.ne']
      linarith
  have hlim_rhs : Tendsto (fun n ↦ Ky / (2 * ((φ n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have htop : Tendsto (fun n ↦ 2 * ((φ n + 1 : ℕ) : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun n ↦ ((φ n : ℕ) : ℝ) + (1 : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      simpa [Nat.cast_add] using h1.const_mul_atTop zero_lt_two
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp htop).const_mul Ky
  have hle0 : ⟪zStar - y, v⟫_ℝ ≤ 0 :=
    le_of_tendsto_of_tendsto' ((hφ_tend.sub_const y).inner tendsto_const_nhds) hlim_rhs hinner_bd
  rw [inner_sub_right, inner_zero_right, zero_sub, neg_nonneg]
  exact hle0

/-- Characterization of iterate boundedness under `InexactCriterionA`:
the sequence $\{z_k\}$ is bounded if and only if $T_{\mathcal{L}}^{-1}(0)$ is nonempty. -/
theorem theorem1_item2_isBounded_iff {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {z : ℕ → PrimalDualSpace dFree dPos m} {ε : ℕ → ℝ}
    (hε_sum : Summable ε) (hA : InexactCriterionA H g A b ρ δ z ε) :
    Bornology.IsBounded (Set.range z) ↔
      (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty := by
  refine ⟨exists_zeroSet_of_isBounded_inexactPPM hH g A b hρ hδ hε_sum hA, fun hΛ ↦ ?_⟩
  let M := regMetricOp dFree dPos m ρ δ
  have hM := isMetricOperator_regMetricOp dFree dPos m hρ hδ
  exact MonotoneOperator.pppa_isBounded_range hM (isMaximalMonotone_saddleOperator hH g A b) hΛ
    (fun _ ↦ zero_lt_one) (fun k ↦ mul_nonneg (Real.sqrt_nonneg _) (hA.1 k))
    (hε_sum.mul_left _) fun k ↦ (MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM _).trans
      (mul_le_mul_of_nonneg_left (by simpa only [saddleProxOp_apply] using hA.2 k)
        (Real.sqrt_nonneg _))

/-- Global convergence of the inexact proximal point method under `InexactCriterionA`:
when $T_{\mathcal{L}}^{-1}(0)$ is nonempty, $\{z_k\}$ converges strongly (and hence weakly) to
some $z^* \in T_{\mathcal{L}}^{-1}(0)$, and both $\|z_k - \mathcal{P}(z_k)\|$ and
$\|z_{k+1} - z_k\|$ converge to $0$. -/
theorem theorem1_item2_convergence {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hΛ : (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty)
    {z : ℕ → PrimalDualSpace dFree dPos m} {ε : ℕ → ℝ}
    (hε_sum : Summable ε) (hA : InexactCriterionA H g A b ρ δ z ε) :
    ∃ zStar ∈ MonotoneOperator.zeroSet (saddleOperator H g A b),
      Tendsto z atTop (𝓝 zStar) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PrimalDualSpace dFree dPos m) (z k))
        atTop (𝓝 (toWeakSpace ℝ (PrimalDualSpace dFree dPos m) zStar)) ∧
      Tendsto (fun k ↦ ‖z k - saddleProxOp H g A b ρ δ (z k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
  have : FiniteDimensional ℝ (PrimalDualSpace dFree dPos m) :=
    finiteDimensional_primalDualSpace dFree dPos m
  let M := regMetricOp dFree dPos m ρ δ
  have hM := isMetricOperator_regMetricOp dFree dPos m hρ hδ
  obtain ⟨zStar, hzStar, hz_tend⟩ := MonotoneOperator.pppa_tendsto_zeroSet hM
    (isMaximalMonotone_saddleOperator hH g A b) hΛ zero_lt_one (fun _ ↦ le_rfl)
    (fun k ↦ mul_nonneg (Real.sqrt_nonneg _) (hA.1 k)) (hε_sum.mul_left _) fun k ↦
      (MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM _).trans
        (mul_le_mul_of_nonneg_left (by simpa only [saddleProxOp_apply] using hA.2 k)
          (Real.sqrt_nonneg _))
  refine ⟨zStar, hzStar, hz_tend,
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr
      fun f ↦ (f.continuous.tendsto zStar).comp hz_tend, ?_, ?_⟩
  · have hz_norm : Tendsto (fun k ↦ ‖z k - zStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hz_tend
    have hz1_norm : Tendsto (fun k ↦ ‖z (k + 1) - zStar‖) atTop (𝓝 0) :=
      hz_norm.comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (hz_norm.add hz1_norm).add hε_sum.tendsto_atTop_zero)
    have h1 : ‖z k - saddleProxOp H g A b ρ δ (z k)‖ ≤
        ‖z k - zStar‖ + ‖zStar - saddleProxOp H g A b ρ δ (z k)‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (z k - zStar) (zStar - saddleProxOp H g A b ρ δ (z k))
    have h2 : ‖zStar - saddleProxOp H g A b ρ δ (z k)‖ ≤
        ‖zStar - z (k + 1)‖ + ‖z (k + 1) - saddleProxOp H g A b ρ δ (z k)‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (zStar - z (k + 1)) (z (k + 1) - saddleProxOp H g A b ρ δ (z k))
    rw [norm_sub_rev zStar (z (k + 1))] at h2
    linarith [hA.2 k]
  · have hsub : Tendsto (fun k ↦ z (k + 1) - z k) atTop (𝓝 (zStar - zStar)) :=
      (hz_tend.comp (tendsto_add_atTop_nat 1)).sub hz_tend
    rw [sub_self] at hsub
    exact tendsto_zero_iff_norm_tendsto_zero.mp hsub

/-- Exact proximal point iteration: if $z_{k+1} = \mathcal{P}(z_k)$ for all $k$ and
$T_{\mathcal{L}}^{-1}(0)$ is nonempty, then $\{z_k\}$ converges to some
$z^* \in T_{\mathcal{L}}^{-1}(0)$ and $\|z_{k+1} - z_k\| \to 0$. -/
theorem exact_ppm_tendsto_zeroSet {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hΛ : (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty)
    {z : ℕ → PrimalDualSpace dFree dPos m}
    (hstep : ∀ k : ℕ, z (k + 1) = saddleProxOp H g A b ρ δ (z k)) :
    ∃ zStar ∈ MonotoneOperator.zeroSet (saddleOperator H g A b),
      Tendsto z atTop (𝓝 zStar) ∧ Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
  have hA : InexactCriterionA H g A b ρ δ z (fun _ ↦ 0) :=
    ⟨fun _ ↦ le_rfl, fun k ↦ by simp [hstep k]⟩
  obtain ⟨zStar, hzStar, hz_tend, _, _, hdiff⟩ :=
    theorem1_item2_convergence hH g A b hρ hδ hΛ summable_zero hA
  exact ⟨zStar, hzStar, hz_tend, hdiff⟩

end InexactPPMConvergence

/-! ### Zero-Lipschitzness, Polyhedrality, and Q-Linear Convergence Rate -/

section LinearConvergenceAndPolyhedrality

/-- Local Lipschitzness at $0$ (calmness / metric subregularity at $0$) of a set-valued operator
$F : E \to \mathcal{P}(G)$: there exist $a > 0$ and $\delta_0 > 0$ such that
$\mathrm{dist}(z, F^{-1}(0)) \le a \|w\|$ for all $w \in B(0, \delta_0)$ and $z \in F^{-1}(w)$.
-/
def IsZeroLipschitzAtZero {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    (F : E → Set G) (a δ₀ : ℝ) : Prop :=
  0 < a ∧ 0 < δ₀ ∧ ∀ w ∈ Metric.ball (0 : G) δ₀, ∀ z ∈ MonotoneOperator.opInv F w,
    Metric.infDist z (MonotoneOperator.zeroSet F) ≤ a * ‖w‖

/-- Definitional unfolding of `IsZeroLipschitzAtZero`. -/
theorem isZeroLipschitzAtZero_def {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    (F : E → Set G) (a δ₀ : ℝ) :
    IsZeroLipschitzAtZero F a δ₀ ↔
      0 < a ∧ 0 < δ₀ ∧ ∀ w ∈ Metric.ball (0 : G) δ₀, ∀ z ∈ MonotoneOperator.opInv F w,
        Metric.infDist z (MonotoneOperator.zeroSet F) ≤ a * ‖w‖ :=
  Iff.rfl

/-- Logical characterization of `IsZeroLipschitzAtZero`. -/
@[simp, grind =]
theorem isZeroLipschitzAtZero_iff {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    (F : E → Set G) (a δ₀ : ℝ) :
    IsZeroLipschitzAtZero F a δ₀ ↔
      0 < a ∧ 0 < δ₀ ∧ ∀ w ∈ Metric.ball (0 : G) δ₀, ∀ z ∈ MonotoneOperator.opInv F w,
        Metric.infDist z (MonotoneOperator.zeroSet F) ≤ a * ‖w‖ :=
  Iff.rfl

private lemma contraction_rate_lt_one {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    a / Real.sqrt (a ^ 2 + (1 / L) ^ 2) < 1 := by
  rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
  calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
    _ < Real.sqrt (a ^ 2 + (1 / L) ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith [sq_pos_of_pos (one_div_pos.mpr hL)])

private lemma contraction_rate_eq_prod {a L : ℝ} (hL : 0 < L) :
    (a * L) / Real.sqrt (1 + (a * L) ^ 2) = a / Real.sqrt (a ^ 2 + (1 / L) ^ 2) := by
  have hsqrt : Real.sqrt (1 + (a * L) ^ 2) = L * Real.sqrt (a ^ 2 + (1 / L) ^ 2) := by
    calc Real.sqrt (1 + (a * L) ^ 2)
        = Real.sqrt (L ^ 2 * (a ^ 2 + (1 / L) ^ 2)) := by congr 1; field_simp [hL.ne']; ring
      _ = Real.sqrt (L ^ 2) * Real.sqrt (a ^ 2 + (1 / L) ^ 2) := Real.sqrt_mul (sq_nonneg L) _
      _ = L * Real.sqrt (a ^ 2 + (1 / L) ^ 2) := by rw [Real.sqrt_sq hL.le]
  rw [hsqrt]
  field_simp [hL.ne']

private lemma eventual_sigma_contraction_factor {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hΛ : (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty)
    {z : ℕ → PrimalDualSpace dFree dPos m} {ε : ℕ → ℝ}
    (hε_sum : Summable ε) (hB : InexactCriterionB H g A b ρ δ z ε)
    {a δ₀ : ℝ} (hLip : IsZeroLipschitzAtZero (saddleOperator H g A b) a δ₀) :
    let M := regMetricOp dFree dPos m ρ δ
    let Λ := MonotoneOperator.zeroSet (saddleOperator H g A b)
    let θ := a / Real.sqrt (a ^ 2 + (1 / max ρ δ) ^ 2)
    ∃ μ : ℕ → ℝ, Tendsto μ atTop (𝓝 θ) ∧
      ∀ᶠ k in atTop, 0 ≤ μ k ∧
        MonotoneOperator.metricInfDist M (z (k + 1)) Λ ≤
          μ k * MonotoneOperator.metricInfDist M (z k) Λ := by
  intro M Λ θ
  obtain ⟨ha, hδ₀, hsubreg⟩ := hLip
  have hM := isMetricOperator_regMetricOp dFree dPos m hρ hδ
  have hT := isMaximalMonotone_saddleOperator hH g A b
  have hl_pos : 0 < min ρ δ := lt_min hρ hδ
  have hL_pos : 0 < max ρ δ := lt_of_lt_of_le hρ (le_max_left ρ δ)
  let c : ℝ := Real.sqrt (max ρ δ) / Real.sqrt (min ρ δ)
  have hc_nn : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let εHat : ℕ → ℝ := fun k ↦ c * ε k
  have hεHat_nn : ∀ k, 0 ≤ εHat k := fun k ↦ mul_nonneg hc_nn (hB.1 k)
  have hεHat_zero : Tendsto εHat atTop (𝓝 0) := by
    simpa [εHat] using hε_sum.tendsto_atTop_zero.const_mul c
  let μ : ℕ → ℝ := fun k ↦ εHat k / (1 - εHat k) + θ
  refine ⟨μ, ?_, ?_⟩
  · have hden : Tendsto (fun k ↦ 1 - εHat k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hεHat_zero
    simpa [μ] using (hεHat_zero.div hden one_ne_zero).add tendsto_const_nhds
  · obtain ⟨_, _, _, _, hp_diff_zero, _⟩ := theorem1_item2_convergence hH g A b hρ hδ hΛ
      hε_sum (inexactCriterionB_imp_inexactCriterionA hB)
    have hMp_zero : Tendsto (fun k ↦ ‖M (z k - saddleProxOp H g A b ρ δ (z k))‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ M.le_opNorm _)
        (by simpa using hp_diff_zero.const_mul ‖M‖)
    filter_upwards [hMp_zero.eventually (gt_mem_nhds hδ₀),
      hεHat_zero.eventually (gt_mem_nhds zero_lt_one)] with k hk_ball hk_eps
    set p := saddleProxOp H g A b ρ δ (z k)
    set zStar := MonotoneOperator.metricProj M Λ (z k)
    have hzStar_mem : zStar ∈ Λ :=
      MonotoneOperator.metricProj_mem hM hΛ (isClosed_zeroSet_saddleOperator hH g A b)
        (convex_zeroSet_saddleOperator hH g A b) (z k)
    have hdk_eq : MonotoneOperator.metricNorm M (z k - zStar) =
        MonotoneOperator.metricInfDist M (z k) Λ :=
      MonotoneOperator.metricNorm_sub_metricProj_eq_metricInfDist hM hΛ
        (isClosed_zeroSet_saddleOperator hH g A b) (convex_zeroSet_saddleOperator hH g A b) (z k)
    have hp_mem : M (z k - p) ∈ saddleOperator H g A b p := by
      rw [← one_smul ℝ (M (z k - p)), ← one_div_one]
      simpa only [p, saddleProxOp_apply] using hT.precondResolvent_mem hM zero_lt_one (z k)
    have hp_euc : Metric.infDist p Λ ≤ a * ‖M (z k - p)‖ :=
      hsubreg (M (z k - p)) (by simpa [Metric.mem_ball, dist_zero_right] using hk_ball) p
        (MonotoneOperator.mem_opInv_iff.mpr hp_mem)
    have hp_metric : MonotoneOperator.metricInfDist M p Λ ≤
        (a * max ρ δ) * MonotoneOperator.metricNorm M (z k - p) := by
      have h1 := MonotoneOperator.metricInfDist_le_sqrt_upper_mul_infDist hM hΛ p
      have h2 := MonotoneOperator.norm_apply_le_sqrt_upper_mul_metricNorm hM (z k - p)
      have hsq : Real.sqrt (max ρ δ) * (a * (Real.sqrt (max ρ δ) *
          MonotoneOperator.metricNorm M (z k - p))) =
          (a * max ρ δ) * MonotoneOperator.metricNorm M (z k - p) := by
        calc Real.sqrt (max ρ δ) * (a * (Real.sqrt (max ρ δ) *
              MonotoneOperator.metricNorm M (z k - p)))
            = a * (Real.sqrt (max ρ δ) * Real.sqrt (max ρ δ)) *
                MonotoneOperator.metricNorm M (z k - p) := by ring
          _ = (a * max ρ δ) * MonotoneOperator.metricNorm M (z k - p) := by
              rw [Real.mul_self_sqrt hL_pos.le]
      exact h1.trans <| (mul_le_mul_of_nonneg_left hp_euc (Real.sqrt_nonneg _)).trans <|
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 ha.le)
          (Real.sqrt_nonneg _)).trans_eq hsq
    have hfirm := firm_nonexpansive_saddleProxOp hH g A b hρ hδ (z k) zStar
    rw [(isFixedPt_saddleProxOp_iff hH g A b hρ hδ zStar).mpr hzStar_mem, sub_self, sub_zero]
      at hfirm
    have hfirm_d : MonotoneOperator.metricInfDist M p Λ ^ 2 +
        MonotoneOperator.metricNorm M (z k - p) ^ 2 ≤
        MonotoneOperator.metricInfDist M (z k) Λ ^ 2 := by
      rw [← hdk_eq]
      nlinarith [MonotoneOperator.metricInfDist_le_metricNorm M (x := p) hzStar_mem,
        MonotoneOperator.metricInfDist_nonneg M p Λ,
        MonotoneOperator.metricNorm_nonneg M (p - zStar)]
    have hθ_nn : 0 ≤ θ := div_nonneg ha.le (Real.sqrt_nonneg _)
    have hp_contr : MonotoneOperator.metricInfDist M p Λ ≤
        θ * MonotoneOperator.metricInfDist M (z k) Λ := by
      have hdenom_pos : 0 < 1 + (a * max ρ δ) ^ 2 := by positivity
      have hp_sq : MonotoneOperator.metricInfDist M p Λ ^ 2 ≤
          (a * max ρ δ) ^ 2 * MonotoneOperator.metricNorm M (z k - p) ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀
          (MonotoneOperator.metricInfDist_nonneg M p Λ) hp_metric 2
      have hdiv_sq : MonotoneOperator.metricInfDist M p Λ ^ 2 ≤
          (θ * MonotoneOperator.metricInfDist M (z k) Λ) ^ 2 := by
        dsimp only [θ]
        rw [(contraction_rate_eq_prod hL_pos).symm, mul_pow, div_pow, Real.sq_sqrt hdenom_pos.le,
          div_mul_eq_mul_div, le_div_iff₀ hdenom_pos, mul_comm]
        have hm := mul_le_mul_of_nonneg_left hfirm_d (sq_nonneg (a * max ρ δ))
        rw [mul_pow]; linarith
      nlinarith [MonotoneOperator.metricInfDist_nonneg M p Λ,
        mul_nonneg hθ_nn (MonotoneOperator.metricInfDist_nonneg M (z k) Λ)]
    have hzk_p_le : MonotoneOperator.metricNorm M (p - z k) ≤
        MonotoneOperator.metricInfDist M (z k) Λ := by
      rw [show p - z k = -(z k - p) by abel, MonotoneOperator.metricNorm_neg]
      nlinarith [sq_nonneg (MonotoneOperator.metricInfDist M p Λ),
        MonotoneOperator.metricNorm_nonneg M (z k - p),
        MonotoneOperator.metricInfDist_nonneg M (z k) Λ]
    have herr_step : MonotoneOperator.metricNorm M (z (k + 1) - p) ≤
        εHat k * MonotoneOperator.metricNorm M (z (k + 1) - z k) := by
      have hB_euc : ‖z (k + 1) - p‖ ≤ ε k * ‖z (k + 1) - z k‖ :=
        (hB.2 k).trans (mul_le_mul_of_nonneg_left (min_le_right 1 _) (hB.1 k))
      have hdiv : ‖z (k + 1) - z k‖ ≤
          MonotoneOperator.metricNorm M (z (k + 1) - z k) / Real.sqrt (min ρ δ) :=
        (le_div_iff₀' (Real.sqrt_pos.mpr hl_pos)).mpr
          (MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM _)
      have heq : Real.sqrt (max ρ δ) *
          (ε k * (MonotoneOperator.metricNorm M (z (k + 1) - z k) / Real.sqrt (min ρ δ))) =
          εHat k * MonotoneOperator.metricNorm M (z (k + 1) - z k) := by
        dsimp only [εHat, c]; ring
      exact (MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM _).trans <|
        (mul_le_mul_of_nonneg_left (hB_euc.trans (mul_le_mul_of_nonneg_left hdiv (hB.1 k)))
          (Real.sqrt_nonneg _)).trans_eq heq
    have htri : MonotoneOperator.metricNorm M (z (k + 1) - z k) ≤
        MonotoneOperator.metricNorm M (z (k + 1) - p) +
          MonotoneOperator.metricNorm M (p - z k) := by
      simpa [sub_add_sub_cancel] using
        MonotoneOperator.metricNorm_add_le hM (z (k + 1) - p) (p - z k)
    have h1me : 0 < 1 - εHat k := sub_pos.mpr hk_eps
    have herr_bd : MonotoneOperator.metricNorm M (z (k + 1) - p) ≤
        (εHat k / (1 - εHat k)) * MonotoneOperator.metricInfDist M (z k) Λ := by
      have h1 : MonotoneOperator.metricNorm M (z (k + 1) - p) ≤
          εHat k * (MonotoneOperator.metricNorm M (z (k + 1) - p) +
            MonotoneOperator.metricInfDist M (z k) Λ) :=
        herr_step.trans (mul_le_mul_of_nonneg_left (htri.trans (add_le_add_right hzk_p_le _))
          (hεHat_nn k))
      rw [div_mul_eq_mul_div, le_div_iff₀ h1me]
      linarith
    refine ⟨add_nonneg (div_nonneg (hεHat_nn k) h1me.le) hθ_nn, ?_⟩
    have htri2 := MonotoneOperator.metricInfDist_triangle hM hΛ (z (k + 1)) p
    linarith

/-- Q-linear convergence rate of the inexact proximal point method under `InexactCriterionB` and
zero-Lipschitzness in the $\Sigma$-weighted metric:
$\mathrm{dist}(z_k, T_{\mathcal{L}}^{-1}(0)) \to 0$,
$\frac{a}{\sqrt{a^2 + (1/\max\{\rho,\delta\})^2}} < 1$, and
$\limsup_{k \to \infty} \frac{\mathrm{dist}_\Sigma(z_{k+1}, T_{\mathcal{L}}^{-1}(0))}
{\mathrm{dist}_\Sigma(z_k, T_{\mathcal{L}}^{-1}(0))} \le
\frac{a}{\sqrt{a^2 + (1/\max\{\rho,\delta\})^2}}$. -/
theorem theorem1_item3_linear_convergence_sigma {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hΛ : (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty)
    {z : ℕ → PrimalDualSpace dFree dPos m} {ε : ℕ → ℝ}
    (hε_sum : Summable ε) (hB : InexactCriterionB H g A b ρ δ z ε)
    {a δ₀ : ℝ} (hLip : IsZeroLipschitzAtZero (saddleOperator H g A b) a δ₀) :
    let M := regMetricOp dFree dPos m ρ δ
    let Λ := MonotoneOperator.zeroSet (saddleOperator H g A b)
    Tendsto (fun k ↦ Metric.infDist (z k) Λ) atTop (𝓝 0) ∧
    a / Real.sqrt (a ^ 2 + (1 / max ρ δ) ^ 2) < 1 ∧
    Filter.limsup (fun k ↦
      MonotoneOperator.metricInfDist M (z (k + 1)) Λ /
        MonotoneOperator.metricInfDist M (z k) Λ) atTop ≤
      a / Real.sqrt (a ^ 2 + (1 / max ρ δ) ^ 2) := by
  intro M Λ
  obtain ⟨zStar, hzStar, hz_tend, _⟩ := theorem1_item2_convergence hH g A b hρ hδ hΛ
    hε_sum (inexactCriterionB_imp_inexactCriterionA hB)
  have hinf_zero : Tendsto (fun k ↦ Metric.infDist (z k) Λ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun k ↦ (Metric.infDist_le_dist_of_mem hzStar).trans_eq (dist_eq_norm _ _))
      (tendsto_iff_norm_sub_tendsto_zero.mp hz_tend)
  obtain ⟨μ, hμ_tend, hμ_ev⟩ :=
    eventual_sigma_contraction_factor hH g A b hρ hδ hΛ hε_sum hB hLip
  let ratio : ℕ → ℝ := fun k ↦
    MonotoneOperator.metricInfDist M (z (k + 1)) Λ / MonotoneOperator.metricInfDist M (z k) Λ
  have hratio_le : ∀ᶠ k in atTop, ratio k ≤ μ k := by
    filter_upwards [hμ_ev] with k ⟨hμ_nn, hk⟩
    rcases (MonotoneOperator.metricInfDist_nonneg M (z k) Λ).eq_or_lt with hdk0 | hdk_pos
    · simp [ratio, ← hdk0, hμ_nn]
    · exact (div_le_iff₀ hdk_pos).mpr hk
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop ratio := by
    refine ⟨0, fun a ha ↦ ?_⟩
    obtain ⟨k, hk⟩ := (Filter.eventually_map.mp ha).exists
    exact (div_nonneg
      (MonotoneOperator.metricInfDist_nonneg M (z (k + 1)) Λ)
      (MonotoneOperator.metricInfDist_nonneg M (z k) Λ)).trans hk
  exact ⟨hinf_zero, contraction_rate_lt_one hLip.1 (lt_of_lt_of_le hρ (le_max_left ρ δ)),
    (Filter.limsup_le_limsup hratio_le hcobdd hμ_tend.isBoundedUnder_le).trans_eq
      hμ_tend.limsup_eq⟩

/-- Non-dividing eventual contraction form of the Q-linear convergence bound in the
$\Sigma$-weighted metric. -/
theorem theorem1_item3_eventual_contraction_sigma {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hΛ : (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty)
    {z : ℕ → PrimalDualSpace dFree dPos m} {ε : ℕ → ℝ}
    (hε_sum : Summable ε) (hB : InexactCriterionB H g A b ρ δ z ε)
    {a δ₀ : ℝ} (hLip : IsZeroLipschitzAtZero (saddleOperator H g A b) a δ₀)
    {η : ℝ} (hη : a / Real.sqrt (a ^ 2 + (1 / max ρ δ) ^ 2) < η) :
    let M := regMetricOp dFree dPos m ρ δ
    let Λ := MonotoneOperator.zeroSet (saddleOperator H g A b)
    ∀ᶠ k in atTop,
      MonotoneOperator.metricInfDist M (z (k + 1)) Λ ≤
        η * MonotoneOperator.metricInfDist M (z k) Λ := by
  intro M Λ
  obtain ⟨μ, hμ_tend, hμ_ev⟩ :=
    eventual_sigma_contraction_factor hH g A b hρ hδ hΛ hε_sum hB hLip
  filter_upwards [hμ_ev, hμ_tend.eventually (gt_mem_nhds hη)] with k ⟨_, hk_contr⟩ hk_lt
  exact hk_contr.trans
    (mul_le_mul_of_nonneg_right hk_lt.le (MonotoneOperator.metricInfDist_nonneg M (z k) Λ))

/-- When $\rho = \delta$, the Q-linear convergence rate bound holds in the unweighted Euclidean
metric `Metric.infDist`. -/
theorem theorem1_item3_linear_convergence_euclidean_eq {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty)
    {z : ℕ → PrimalDualSpace dFree dPos m} {ε : ℕ → ℝ}
    (hε_sum : Summable ε) (hB : InexactCriterionB H g A b ρ ρ z ε)
    {a δ₀ : ℝ} (hLip : IsZeroLipschitzAtZero (saddleOperator H g A b) a δ₀) :
    let Λ := MonotoneOperator.zeroSet (saddleOperator H g A b)
    Filter.limsup (fun k ↦ Metric.infDist (z (k + 1)) Λ / Metric.infDist (z k) Λ) atTop ≤
      a / Real.sqrt (a ^ 2 + (1 / ρ) ^ 2) := by
  intro Λ
  obtain ⟨_, _, hlim⟩ :=
    theorem1_item3_linear_convergence_sigma hH g A b hρ hρ hΛ hε_sum hB hLip
  rw [max_self] at hlim
  let M := regMetricOp dFree dPos m ρ ρ
  have hM_dist : ∀ x : PrimalDualSpace dFree dPos m,
      MonotoneOperator.metricInfDist M x Λ = Real.sqrt ρ * Metric.infDist x Λ := fun x ↦
    le_antisymm
      ((MonotoneOperator.metricInfDist_le_sqrt_upper_mul_infDist
        (isMetricOperator_regMetricOp dFree dPos m hρ hρ) hΛ x).trans_eq (by rw [max_self]))
      ((MonotoneOperator.sqrt_lower_mul_infDist_le_metricInfDist
        (isMetricOperator_regMetricOp dFree dPos m hρ hρ) hΛ x).trans_eq' (by rw [min_self]))
  have hratio_eq : (fun k ↦ Metric.infDist (z (k + 1)) Λ / Metric.infDist (z k) Λ) =
      (fun k ↦ MonotoneOperator.metricInfDist M (z (k + 1)) Λ /
        MonotoneOperator.metricInfDist M (z k) Λ) := by
    funext k
    rw [hM_dist (z (k + 1)), hM_dist (z k), mul_div_mul_left _ _ (Real.sqrt_pos.mpr hρ).ne']
  exact hratio_eq ▸ hlim

private noncomputable def mkPD111 (x₁ x₂ y : ℝ) : PrimalDualSpace 1 1 1 :=
  WithLp.toLp 2
    (WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ x₁) (fun _ : Fin 1 ↦ x₂)),
     WithLp.toLp 2 (fun _ : Fin 1 ↦ y))

@[simp]
private lemma mkPD111_inl (x₁ x₂ y : ℝ) : (mkPD111 x₁ x₂ y).ofLp.1 (Sum.inl 0) = x₁ := rfl

@[simp]
private lemma mkPD111_inr (x₁ x₂ y : ℝ) : (mkPD111 x₁ x₂ y).ofLp.1 (Sum.inr 0) = x₂ := rfl

@[simp]
private lemma mkPD111_snd (x₁ x₂ y : ℝ) : (mkPD111 x₁ x₂ y).ofLp.2 0 = y := rfl

@[simp]
private lemma mkPD111_fst_inl (x₁ x₂ y : ℝ) :
    (WithLp.fst (mkPD111 x₁ x₂ y)).ofLp (Sum.inl 0) = x₁ := rfl

@[simp]
private lemma mkPD111_fst_inr (x₁ x₂ y : ℝ) :
    (WithLp.fst (mkPD111 x₁ x₂ y)).ofLp (Sum.inr 0) = x₂ := rfl

@[simp]
private lemma mkPD111_snd_zero (x₁ x₂ y : ℝ) :
    (WithLp.snd (mkPD111 x₁ x₂ y)).ofLp 0 = y := rfl

private lemma norm_mkPD111_sq (x₁ x₂ y : ℝ) :
    ‖mkPD111 x₁ x₂ y‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 + y ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fintype.sum_sum_type]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
    sq_abs]
  rfl

private lemma norm_mkPD111_zero_inr (x₁ y : ℝ) :
    ‖mkPD111 x₁ 0 y‖ = Real.sqrt (x₁ ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_mkPD111_sq]; ring_nf

/-- Sharpness counterexample showing that when $\rho \neq \delta$, the unweighted Euclidean
distance ratio $\mathrm{dist}(z_{k+1}, T_{\mathcal{L}}^{-1}(0)) /
\mathrm{dist}(z_k, T_{\mathcal{L}}^{-1}(0))$ can exceed $1$ infinitely often (here
$\sqrt{101}/2 > 1$), whereas the $\Sigma$-weighted ratio contracts below
$a / \sqrt{a^2 + (1/\max\{\rho, \delta\})^2} < 1$. -/
theorem exists_counterexample_theorem1_item3_unequal_reg :
    ∃ (H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (g : PrimalSpace 1 1)
      (A : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (b : DualSpace 1) (ρ δ : ℝ)
      (z : ℕ → PrimalDualSpace 1 1 1) (ε : ℕ → ℝ) (a δ₀ : ℝ),
      H.PosSemidef ∧ 0 < ρ ∧ 0 < δ ∧
      (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty ∧
      Summable ε ∧ InexactCriterionB H g A b ρ δ z ε ∧
      IsZeroLipschitzAtZero (saddleOperator H g A b) a δ₀ ∧
      (∀ n : ℕ,
        Metric.infDist (z (4 * n + 1)) (MonotoneOperator.zeroSet (saddleOperator H g A b)) /
          Metric.infDist (z (4 * n)) (MonotoneOperator.zeroSet (saddleOperator H g A b)) =
          Real.sqrt 101 / 2) ∧
      1 < Real.sqrt 101 / 2 ∧ a / Real.sqrt (a ^ 2 + (1 / max ρ δ) ^ 2) < 1 ∧
      1 < Filter.limsup (fun k ↦
        Metric.infDist (z (k + 1)) (MonotoneOperator.zeroSet (saddleOperator H g A b)) /
          Metric.infDist (z k) (MonotoneOperator.zeroSet (saddleOperator H g A b))) atTop := by
  let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 0
  let g : PrimalSpace 1 1 := 0
  let A : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.of (fun _ : Fin 1 ↦ Sum.elim (fun _ : Fin 1 ↦ (10 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)))
  let b : DualSpace 1 := 0
  let ρ : ℝ := 1
  let δ : ℝ := 100
  have hH : H.PosSemidef := Matrix.PosSemidef.zero
  have hρ : 0 < ρ := zero_lt_one
  have hδ : 0 < δ := by norm_num
  have hsaddle_eq : ∀ u : PrimalDualSpace 1 1 1,
      saddleAffineMap H g A b u =
        mkPD111 (-10 * u.ofLp.2 0) 0 (10 * u.ofLp.1 (Sum.inl 0)) := fun u ↦ by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · apply PiLp.ext; rintro (i | i) <;> fin_cases i
      · simp [saddleAffineMap_apply, H, g, A, Matrix.mulVec, dotProduct, Function.swap]
      · simp [saddleAffineMap_apply, H, g, A, Matrix.mulVec, dotProduct, Function.swap]
    · apply PiLp.ext; intro j; fin_cases j
      simp [saddleAffineMap_apply, b, A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hreg_eq : ∀ v : PrimalDualSpace 1 1 1,
      regMetricOp 1 1 1 ρ δ v =
        mkPD111 (ρ * v.ofLp.1 (Sum.inl 0)) (ρ * v.ofLp.1 (Sum.inr 0)) (δ * v.ofLp.2 0) :=
    fun v ↦ by
      rw [regMetricOp_apply]
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · apply PiLp.ext; rintro (i | i) <;> fin_cases i <;> rfl
      · apply PiLp.ext; intro j; fin_cases j; rfl
  let Λ := MonotoneOperator.zeroSet (saddleOperator H g A b)
  have hmem_zeroSet : ∀ u : PrimalDualSpace 1 1 1,
      u ∈ Λ ↔ u.ofLp.1 (Sum.inl 0) = 0 ∧ 0 ≤ u.ofLp.1 (Sum.inr 0) ∧ u.ofLp.2 0 = 0 := fun u ↦ by
    rw [mem_zeroSet_saddleOperator_iff_vi, hsaddle_eq, mem_convexNormalCone_primalDualDomain_iff]
    refine ⟨fun ⟨hnn, hinl, _, hsnd⟩ ↦ ?_, fun ⟨hx0, hnn0, hy0⟩ ↦ ?_⟩
    · have h1 := hinl 0; have h2 := hsnd 0
      simp only [WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply, mkPD111_inl,
        mkPD111_snd, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h1 h2
      exact ⟨h2, hnn 0, h1⟩
    · refine ⟨fun i ↦ by rw [Subsingleton.elim i 0]; exact hnn0,
        fun i ↦ by rw [Subsingleton.elim i 0]; change -(-10 * u.ofLp.2 0) = 0; rw [hy0]; norm_num,
        fun i ↦ by rw [Subsingleton.elim i 0]; simp,
        fun j ↦ by
          rw [Subsingleton.elim j 0]; change -(10 * u.ofLp.1 (Sum.inl 0)) = 0; rw [hx0]; norm_num⟩
  have hΛ : Λ.Nonempty := ⟨0, (hmem_zeroSet 0).mpr ⟨rfl, le_rfl, rfl⟩⟩
  have hLip : IsZeroLipschitzAtZero (saddleOperator H g A b) (1 / 10) 1 := by
    refine ⟨by norm_num, zero_lt_one, fun w _ u hu ↦ ?_⟩
    rw [MonotoneOperator.mem_opInv_iff, mem_saddleOperator_iff, hsaddle_eq,
      mem_convexNormalCone_primalDualDomain_iff] at hu
    rcases hu with ⟨hnn, hinl, _, hsnd⟩
    have h1 := hinl 0; have h2 := hsnd 0
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply, mkPD111_inl,
      mkPD111_snd] at h1 h2
    have hy_eq : u.ofLp.2 0 = -w.ofLp.1 (Sum.inl 0) / 10 := by linarith
    have hx_eq : u.ofLp.1 (Sum.inl 0) = w.ofLp.2 0 / 10 := by linarith
    let uStar : PrimalDualSpace 1 1 1 := mkPD111 0 (u.ofLp.1 (Sum.inr 0)) 0
    have huStar : uStar ∈ Λ := (hmem_zeroSet uStar).mpr ⟨rfl, hnn 0, rfl⟩
    have hdiff_eq : u - uStar = mkPD111 (w.ofLp.2 0 / 10) 0 (-w.ofLp.1 (Sum.inl 0) / 10) := by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · apply PiLp.ext; rintro (i | i) <;> fin_cases i
        · change u.ofLp.1 (Sum.inl 0) - 0 = w.ofLp.2 0 / 10; rw [hx_eq, sub_zero]
        · change u.ofLp.1 (Sum.inr 0) - u.ofLp.1 (Sum.inr 0) = 0; rw [sub_self]
      · apply PiLp.ext; intro j; fin_cases j
        change u.ofLp.2 0 - 0 = -w.ofLp.1 (Sum.inl 0) / 10; rw [hy_eq, sub_zero]
    have hw_sq : ‖w‖ ^ 2 =
        w.ofLp.1 (Sum.inl 0) ^ 2 + w.ofLp.1 (Sum.inr 0) ^ 2 + w.ofLp.2 0 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        Fintype.sum_sum_type]
      simp [Real.norm_eq_abs, sq_abs]
    have hdiff_sq : ‖u - uStar‖ ^ 2 ≤ ((1 / 10 : ℝ) * ‖w‖) ^ 2 := by
      rw [hdiff_eq, norm_mkPD111_sq, mul_pow, hw_sq]
      nlinarith [sq_nonneg (w.ofLp.1 (Sum.inr 0))]
    exact ((Metric.infDist_le_dist_of_mem huStar).trans_eq (dist_eq_norm u uStar)).trans
      (by nlinarith [norm_nonneg (u - uStar), norm_nonneg w])
  have hprox_step : ∀ x₁ y : ℝ,
      saddleProxOp H g A b ρ δ (mkPD111 x₁ 0 y) =
        mkPD111 ((1 / 2) * x₁ + 5 * y) 0 (-(1 / 20) * x₁ + (1 / 2) * y) := fun x₁ y ↦ by
    let z' := mkPD111 ((1 / 2) * x₁ + 5 * y) 0 (-(1 / 20) * x₁ + (1 / 2) * y)
    have hz'_inl : z'.ofLp.1 (Sum.inl 0) = (1 / 2) * x₁ + 5 * y := rfl
    have hz'_inr : z'.ofLp.1 (Sum.inr 0) = 0 := rfl
    have hz'_snd : z'.ofLp.2 0 = -(1 / 20) * x₁ + (1 / 2) * y := rfl
    symm
    change z' = saddleProxOp H g A b ρ δ (mkPD111 x₁ 0 y)
    rw [eq_saddleProxOp_iff_regVI hH g A b hρ hδ, hsaddle_eq, hreg_eq,
      mem_convexNormalCone_primalDualDomain_iff]
    refine ⟨fun i ↦ by rw [Subsingleton.elim i 0, hz'_inr], fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [Subsingleton.elim i 0]
      change -((-10 * z'.ofLp.2 0) + ρ * (z'.ofLp.1 (Sum.inl 0) - x₁)) = 0
      rw [hz'_inl, hz'_snd]; dsimp only [ρ]; ring
    · rw [Subsingleton.elim i 0, hz'_inr]
      refine ⟨fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ ?_⟩
      change -(0 + ρ * (z'.ofLp.1 (Sum.inr 0) - 0)) ≤ 0
      rw [hz'_inr]; norm_num
    · rw [Subsingleton.elim j 0]
      change -((10 * z'.ofLp.1 (Sum.inl 0)) + δ * (z'.ofLp.2 0 - y)) = 0
      rw [hz'_inl, hz'_snd]; dsimp only [δ]; ring
  let z : ℕ → PrimalDualSpace 1 1 1 :=
    Nat.rec (mkPD111 0 0 1) fun _ zk ↦ saddleProxOp H g A b ρ δ zk
  have hz_step : ∀ k : ℕ, z (k + 1) = saddleProxOp H g A b ρ δ (z k) := fun _ ↦ rfl
  have hB : InexactCriterionB H g A b ρ δ z (fun _ ↦ 0) :=
    ⟨fun _ ↦ le_rfl, fun k ↦ by simp [hz_step]⟩
  have hz_formula : ∀ n : ℕ,
      z (4 * n) = mkPD111 0 0 ((-1 / 4 : ℝ) ^ n) ∧
      z (4 * n + 1) = mkPD111 (5 * (-1 / 4 : ℝ) ^ n) 0 ((1 / 2) * (-1 / 4 : ℝ) ^ n) ∧
      z (4 * n + 2) = mkPD111 (5 * (-1 / 4 : ℝ) ^ n) 0 0 ∧
      z (4 * n + 3) = mkPD111 ((5 / 2) * (-1 / 4 : ℝ) ^ n) 0 (-(1 / 4) * (-1 / 4 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      have h0 : z 0 = mkPD111 0 0 1 := rfl
      have h1 : z 1 = mkPD111 5 0 (1 / 2) := by
        change saddleProxOp H g A b ρ δ (z 0) = _; rw [h0, hprox_step]; norm_num
      have h2 : z 2 = mkPD111 5 0 0 := by
        change saddleProxOp H g A b ρ δ (z 1) = _; rw [h1, hprox_step]; norm_num
      have h3 : z 3 = mkPD111 (5 / 2) 0 (-(1 / 4)) := by
        change saddleProxOp H g A b ρ δ (z 2) = _; rw [h2, hprox_step]; norm_num
      exact ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3⟩
    | succ n ih =>
      have h4 : z (4 * (n + 1)) = mkPD111 0 0 ((-1 / 4 : ℝ) ^ (n + 1)) := by
        rw [show 4 * (n + 1) = (4 * n + 3) + 1 by ring, hz_step (4 * n + 3), ih.2.2.2,
          hprox_step]
        congr 1; · ring
        · rw [pow_succ']; ring
      have h5 : z (4 * (n + 1) + 1) =
          mkPD111 (5 * (-1 / 4 : ℝ) ^ (n + 1)) 0 ((1 / 2) * (-1 / 4 : ℝ) ^ (n + 1)) := by
        rw [hz_step (4 * (n + 1)), h4, hprox_step]; congr 1 <;> ring
      have h6 : z (4 * (n + 1) + 2) = mkPD111 (5 * (-1 / 4 : ℝ) ^ (n + 1)) 0 0 := by
        rw [show 4 * (n + 1) + 2 = (4 * (n + 1) + 1) + 1 by ring,
          hz_step (4 * (n + 1) + 1), h5, hprox_step]
        congr 1 <;> ring
      have h7 : z (4 * (n + 1) + 3) =
          mkPD111 ((5 / 2) * (-1 / 4 : ℝ) ^ (n + 1)) 0 (-(1 / 4) * (-1 / 4 : ℝ) ^ (n + 1)) := by
        rw [show 4 * (n + 1) + 3 = (4 * (n + 1) + 2) + 1 by ring,
          hz_step (4 * (n + 1) + 2), h6, hprox_step]
        congr 1 <;> ring
      exact ⟨h4, h5, h6, h7⟩
  have hinf_mk : ∀ x₁ y : ℝ, Metric.infDist (mkPD111 x₁ 0 y) Λ = Real.sqrt (x₁ ^ 2 + y ^ 2) := by
    intro x₁ y
    refine le_antisymm
      ((Metric.infDist_le_dist_of_mem ((hmem_zeroSet 0).mpr ⟨rfl, le_rfl, rfl⟩)).trans_eq
        (by simpa [dist_zero_right] using norm_mkPD111_zero_inr x₁ y))
      ((Metric.le_infDist hΛ).mpr fun u hu ↦ ?_)
    obtain ⟨hx0, _, hy0⟩ := (hmem_zeroSet u).mp hu
    have hsub : mkPD111 x₁ 0 y - u = mkPD111 x₁ (-u.ofLp.1 (Sum.inr 0)) y := by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · apply PiLp.ext; rintro (i | i) <;> fin_cases i
        · change x₁ - u.ofLp.1 (Sum.inl 0) = x₁; rw [hx0, sub_zero]
        · change 0 - u.ofLp.1 (Sum.inr 0) = -u.ofLp.1 (Sum.inr 0); rw [zero_sub]
      · apply PiLp.ext; intro j; fin_cases j
        change y - u.ofLp.2 0 = y; rw [hy0, sub_zero]
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsub, norm_mkPD111_sq]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (-u.ofLp.1 (Sum.inr 0))])
  have hratio_n : ∀ n : ℕ, Metric.infDist (z (4 * n + 1)) Λ / Metric.infDist (z (4 * n)) Λ =
      Real.sqrt 101 / 2 := fun n ↦ by
    obtain ⟨hz0, hz1, _, _⟩ := hz_formula n
    rw [hz0, hz1, hinf_mk, hinf_mk]
    have hpow : Real.sqrt (((-1 / 4 : ℝ) ^ n) ^ 2) = (1 / 4 : ℝ) ^ n := by
      rw [Real.sqrt_sq_eq_abs, abs_pow, abs_div, abs_neg, abs_one, abs_of_pos (by norm_num)]
    have h1 : Real.sqrt ((5 * (-1 / 4 : ℝ) ^ n) ^ 2 + ((1 / 2) * (-1 / 4 : ℝ) ^ n) ^ 2) =
        (Real.sqrt 101 / 2) * (1 / 4 : ℝ) ^ n := by
      rw [show (5 * (-1 / 4 : ℝ) ^ n) ^ 2 + ((1 / 2) * (-1 / 4 : ℝ) ^ n) ^ 2 =
          (101 / 4 : ℝ) * ((-1 / 4 : ℝ) ^ n) ^ 2 by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], hpow]
    rw [show (0 : ℝ) ^ 2 + ((-1 / 4 : ℝ) ^ n) ^ 2 = ((-1 / 4 : ℝ) ^ n) ^ 2 by ring, hpow, h1,
      mul_div_cancel_right₀ _ (by positivity)]
  have hsqrt101_gt : 1 < Real.sqrt 101 / 2 := by
    have hlt : (2 : ℝ) < Real.sqrt 101 :=
      (Real.sqrt_sq (by norm_num)).symm.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
    linarith
  let ratio : ℕ → ℝ := fun k ↦ Metric.infDist (z (k + 1)) Λ / Metric.infDist (z k) Λ
  have hbdd_ratio : Filter.IsBoundedUnder (· ≤ ·) atTop ratio := by
    have hratio_le : ∀ x₁ y x₁' y' : ℝ, x₁' ^ 2 + y' ^ 2 ≤ 36 * (x₁ ^ 2 + y ^ 2) →
        Metric.infDist (mkPD111 x₁' 0 y') Λ / Metric.infDist (mkPD111 x₁ 0 y) Λ ≤ 6 := by
      intro x₁ y x₁' y' hsq
      rw [hinf_mk, hinf_mk]
      rcases (add_nonneg (sq_nonneg x₁) (sq_nonneg y)).eq_or_lt with h0 | hpos
      · have h0' : x₁' ^ 2 + y' ^ 2 = 0 :=
          le_antisymm (by linarith) (add_nonneg (sq_nonneg x₁') (sq_nonneg y'))
        rw [← h0, h0', Real.sqrt_zero, div_zero]; norm_num
      · rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
        exact (Real.sqrt_le_sqrt (show x₁' ^ 2 + y' ^ 2 ≤ 6 ^ 2 * (x₁ ^ 2 + y ^ 2) by
          linarith)).trans_eq <| by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    refine ⟨6, eventually_map.mpr <| Eventually.of_forall fun k ↦ ?_⟩
    set q := k / 4; set r := k % 4
    have hdiv : k = 4 * q + r := (Nat.div_add_mod k 4).symm
    have hr : r < 4 := Nat.mod_lt k (by norm_num)
    obtain ⟨hz0, hz1, hz2, hz3⟩ := hz_formula q
    have hpow_sq : 0 ≤ (-1 / 4 : ℝ) ^ (q * 2) := by rw [pow_mul]; exact sq_nonneg _
    dsimp only [ratio]
    interval_cases r
    · rw [hdiv, add_zero, hz0, hz1]; apply hratio_le; ring_nf
      exact mul_le_mul_of_nonneg_left (by norm_num) hpow_sq
    · rw [hdiv, show 4 * q + 1 + 1 = 4 * q + 2 by ring, hz1, hz2]
      apply hratio_le; ring_nf; exact mul_le_mul_of_nonneg_left (by norm_num) hpow_sq
    · rw [hdiv, show 4 * q + 2 + 1 = 4 * q + 3 by ring, hz2, hz3]
      apply hratio_le; ring_nf; exact mul_le_mul_of_nonneg_left (by norm_num) hpow_sq
    · rw [hdiv, show 4 * q + 3 + 1 = 4 * (q + 1) by ring, hz3, (hz_formula (q + 1)).1]
      apply hratio_le; rw [pow_succ']; ring_nf
      exact mul_le_mul_of_nonneg_left (by norm_num) hpow_sq
  have hfreq : ∃ᶠ k in atTop, Real.sqrt 101 / 2 ≤ ratio k :=
    Filter.frequently_atTop.mpr fun N ↦ ⟨4 * N, by omega, by simp only [ratio, hratio_n N, le_refl]⟩
  exact ⟨H, g, A, b, ρ, δ, z, fun _ ↦ 0, 1 / 10, 1, hH, hρ, hδ, hΛ, summable_zero, hB, hLip,
    hratio_n, hsqrt101_gt,
    contraction_rate_lt_one (by norm_num) (lt_of_lt_of_le hρ (le_max_left ρ δ)),
    hsqrt101_gt.trans_le (Filter.le_limsup_of_frequently_le hfreq hbdd_ratio)⟩

/-- The inverse saddle operator $T_{\mathcal{L}}^{-1}$ is a polyhedral multifunction. -/
theorem isPolyhedralMultifunction_inv_saddleOperator {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    MonotoneOperator.IsPolyhedralMultifunction
      (MonotoneOperator.opInv (saddleOperator H g A b)) :=
  (isPolyhedralMultifunction_saddleOperator H g A b).opInv

private lemma exists_norm_snd_mul_ge_one_of_disjoint_zero {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {P : Set (E × G)} (hP : TauCeti.IsConvexPolyhedron P) (hdisj : ∀ x : E, (x, (0 : G)) ∉ P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ P, 1 ≤ M * ‖p.2‖ := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E G
  obtain ⟨m, a, b, hP₂_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp
    (hP.preimage e.toContinuousLinearMap.toContinuousAffineMap)
  let a₁ : Fin m → E := fun i ↦ (a i).ofLp.1
  let a₂ : Fin m → G := fun i ↦ (a i).ofLp.2
  let gen : Option (Fin m) → E × ℝ := Option.elim' (0, 1) (fun i ↦ (a₁ i, b i))
  obtain ⟨c, f, hc_nn, hsum, hf_nn, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at (K := ℝ) gen none
  have hc_none_pos : 0 < c none := by
    by_contra hle; push Not at hle
    have hc_none_zero : c none = 0 := le_antisymm hle (hc_nn none)
    have hf1_pos : 0 < f (0, 1) := by simpa [gen, hc_none_zero] using hpos
    let g : E →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ -(f (0, 1))⁻¹ * f (u, 0)
        map_add' := fun u₁ u₂ ↦ by
          rw [show (u₁ + u₂, (0 : ℝ)) = (u₁, 0) + (u₂, 0) by ext <;> simp, map_add]; ring
        map_smul' := fun r u ↦ by
          rw [show (r • u, (0 : ℝ)) = r • (u, (0 : ℝ)) by ext <;> simp, map_smul]
          simp only [smul_eq_mul, RingHom.id_apply]; ring }
    let x : E := (InnerProductSpace.toDual ℝ E).symm g.toContinuousLinearMap
    refine hdisj x (show WithLp.toLp 2 (x, (0 : G)) ∈
        e.toContinuousLinearMap.toContinuousAffineMap ⁻¹' P by
      rw [hP₂_eq]; intro i
      have hsplit : f (a₁ i, b i) = f (a₁ i, 0) + b i * f (0, 1) := by
        rw [show (a₁ i, b i) = (a₁ i, 0) + b i • ((0 : E), (1 : ℝ)) by ext <;> simp,
          map_add, map_smul, smul_eq_mul]
      have hinner : ⟪a i, WithLp.toLp 2 (x, (0 : G))⟫_ℝ = -(f (0, 1))⁻¹ * f (a₁ i, 0) := by
        rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_right, add_zero, real_inner_comm]
        simp [x, g, a₁]
      rw [hinner]
      have hdiv := mul_nonneg (inv_nonneg.mpr hf1_pos.le) (hsplit ▸ hf_nn (some i))
      rw [mul_add, ← mul_assoc, mul_comm (f (0, 1))⁻¹ (b i), mul_assoc,
        inv_mul_cancel₀ hf1_pos.ne', mul_one] at hdiv
      linarith)
  let w : Fin m → ℝ := fun i ↦ c (some i) / c none
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (hc_nn (some i)) hc_none_pos.le
  have hw_fst : ∑ i : Fin m, w i • a₁ i = 0 := by
    have h1 := congrArg Prod.fst hsum
    simp only [Fintype.sum_option, gen, Option.elim'_none, Option.elim'_some, Prod.fst_add,
      Prod.fst_sum, Prod.smul_fst, smul_zero, zero_add, Prod.fst_zero] at h1
    calc ∑ i : Fin m, w i • a₁ i
        = (c none)⁻¹ • ∑ i : Fin m, c (some i) • a₁ i := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [w]; rw [smul_smul, div_eq_inv_mul]
      _ = 0 := by rw [h1, smul_zero]
  have hw_snd : ∑ i : Fin m, w i * b i = -1 := by
    have h2 := congrArg Prod.snd hsum
    simp only [Fintype.sum_option, gen, Option.elim'_none, Option.elim'_some, Prod.snd_add,
      Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_one, Prod.snd_zero] at h2
    calc ∑ i : Fin m, w i * b i
        = (∑ i : Fin m, c (some i) * b i) / c none := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [w]; ring
      _ = (-c none) / c none := by rw [show ∑ i : Fin m, c (some i) * b i = -c none by linarith]
      _ = -1 := by field_simp [hc_none_pos.ne']
  let v : G := ∑ i : Fin m, w i • a₂ i
  refine ⟨‖v‖, norm_nonneg v, fun ⟨x, y⟩ hxy ↦ ?_⟩
  have hxy₂ : WithLp.toLp 2 (x, y) ∈ e.toContinuousLinearMap.toContinuousAffineMap ⁻¹' P := hxy
  rw [hP₂_eq] at hxy₂
  have hsum_le : ∑ i : Fin m, w i * (⟪a₁ i, x⟫_ℝ + ⟪a₂ i, y⟫_ℝ) ≤ ∑ i : Fin m, w i * b i :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (by simpa [WithLp.prod_inner_apply, a₁, a₂] using hxy₂ i) (hw_nn i)
  have hlhs : ∑ i : Fin m, w i * (⟪a₁ i, x⟫_ℝ + ⟪a₂ i, y⟫_ℝ) = ⟪v, y⟫_ℝ := by
    simp only [mul_add, Finset.sum_add_distrib, v, sum_inner, real_inner_smul_left]
    have h0 := congrArg (fun u : E ↦ ⟪u, x⟫_ℝ) hw_fst
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h0
    rw [h0, zero_add]
  have hcs : -⟪v, y⟫_ℝ ≤ ‖v‖ * ‖y‖ := by
    simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-v) y
  linarith

/-- Every polyhedral multifunction $F : E \to \mathcal{P}(G)$ between finite-dimensional real
inner product spaces is locally Lipschitz at $0$ (`IsZeroLipschitzAtZero F a δ₀`). -/
theorem exists_isZeroLipschitzAtZero_of_isPolyhedralMultifunction {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {F : E → Set G} (hF : MonotoneOperator.IsPolyhedralMultifunction F) :
    ∃ a δ₀ : ℝ, IsZeroLipschitzAtZero F a δ₀ := by
  classical
  rw [MonotoneOperator.isPolyhedralMultifunction_def] at hF
  obtain ⟨s, hs, hgr⟩ := hF
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E G
  let π₂ : WithLp 2 (E × G) →L[ℝ] G :=
    (ContinuousLinearMap.snd ℝ E G).comp e.toContinuousLinearMap
  have hpiece : ∀ P : Set (E × G), ∃ c δP : ℝ, 0 < c ∧ 0 < δP ∧
      (P ∈ s → ∀ (x : E) (w : G), (x, w) ∈ P → ‖w‖ < δP →
        Metric.infDist x (MonotoneOperator.zeroSet F) ≤ c * ‖w‖) := fun P ↦ by
    by_cases hP : P ∈ s
    · let P₂ : Set (WithLp 2 (E × G)) := e ⁻¹' P
      have hP₂ : TauCeti.IsConvexPolyhedron P₂ :=
        (hs P hP).preimage e.toContinuousLinearMap.toContinuousAffineMap
      by_cases hmeet : ({p ∈ P₂ | π₂ p = 0}).Nonempty
      · obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound_inter_affine hP₂ π₂ 0 hmeet
        refine ⟨c, 1, hc_pos, zero_lt_one, fun _ x w hxw _ ↦ ?_⟩
        let S : Set (WithLp 2 (E × G)) := {p ∈ P₂ | π₂ p = 0}
        have hS_poly := TauCeti.isConvexPolyhedron_inter_affine hP₂ π₂ 0
        let u : WithLp 2 (E × G) := WithLp.toLp 2 (x, w)
        let pOpt := GameTheory.hilbertProjection S hmeet hS_poly.isClosed.isComplete
          hS_poly.convex u
        have hpOpt_mem : pOpt ∈ S :=
          GameTheory.hilbertProjection_mem S hmeet hS_poly.isClosed.isComplete hS_poly.convex u
        have hpOpt_zero : pOpt.ofLp.1 ∈ MonotoneOperator.zeroSet F := by
          rw [MonotoneOperator.mem_zeroSet_iff]
          refine (MonotoneOperator.mem_graph_iff (p := (pOpt.ofLp.1, 0))).mp ?_
          rw [hgr, Set.mem_iUnion₂]
          have hp2 : pOpt.ofLp.2 = 0 := hpOpt_mem.2
          have hp_eq : (pOpt.ofLp.1, (0 : G)) = pOpt.ofLp := Prod.ext rfl hp2.symm
          exact ⟨P, hP, hp_eq.symm ▸ hpOpt_mem.1⟩
        have hfst_le : ‖x - pOpt.ofLp.1‖ ≤ ‖u - pOpt‖ := by
          have hsq : ‖x - pOpt.ofLp.1‖ ^ 2 ≤ ‖u - pOpt‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
          nlinarith [norm_nonneg (x - pOpt.ofLp.1), norm_nonneg (u - pOpt)]
        have hcu : ‖u - pOpt‖ ≤ c * ‖π₂ u - 0‖ := hc u hxw
        have hπu : π₂ u - 0 = w := sub_zero w
        rw [hπu] at hcu
        exact ((Metric.infDist_le_dist_of_mem hpOpt_zero).trans_eq
          (dist_eq_norm x pOpt.ofLp.1)).trans (hfst_le.trans hcu)
      · obtain ⟨M, hM_nn, hM⟩ := exists_norm_snd_mul_ge_one_of_disjoint_zero (hs P hP)
          fun x hx ↦ hmeet ⟨WithLp.toLp 2 (x, (0 : G)), hx, rfl⟩
        refine ⟨1, 1 / (M + 1), zero_lt_one, by positivity, fun _ x w hxw hw_lt ↦ ?_⟩
        have h1 : 1 ≤ M * ‖w‖ := hM (x, w) hxw
        have h2 : M * ‖w‖ ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left hw_lt.le hM_nn
        have h3 : M * (1 / (M + 1)) < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]; linarith
        linarith
    · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun h ↦ absurd h hP⟩
  choose c δP hc_pos hδP_pos hc_bound using hpiece
  let a : ℝ := 1 + ∑ P ∈ s, c P
  let δ₀ : ℝ := (1 + ∑ P ∈ s, (δP P)⁻¹)⁻¹
  refine ⟨a, δ₀, add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun P _ ↦ (hc_pos P).le),
    inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun P _ ↦ inv_nonneg.mpr (hδP_pos P).le)), fun w hw z hz ↦ ?_⟩
  have hgr_mem : (z, w) ∈ MonotoneOperator.graph F :=
    MonotoneOperator.mem_graph_iff.mpr (MonotoneOperator.mem_opInv_iff.mp hz)
  rw [hgr, Set.mem_iUnion₂] at hgr_mem
  obtain ⟨P, hPs, hzP⟩ := hgr_mem
  have hw_lt : ‖w‖ < δP P := by
    have hw_lt₀ : ‖w‖ < δ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hsum_le : (δP P)⁻¹ ≤ 1 + ∑ Q ∈ s, (δP Q)⁻¹ := by
      have hsingle := Finset.single_le_sum (fun Q _ ↦ inv_nonneg.mpr (hδP_pos Q).le) hPs
      linarith
    exact hw_lt₀.trans_le (inv_le_of_inv_le₀ (hδP_pos P) hsum_le)
  have hc_le : c P ≤ a := by
    have hsingle := Finset.single_le_sum (fun Q _ ↦ (hc_pos Q).le) hPs
    dsimp only [a]; linarith
  exact (hc_bound P hPs z w hzP hw_lt).trans (mul_le_mul_of_nonneg_right hc_le (norm_nonneg w))

/-- Every QP saddle operator `saddleOperator H g A b` is locally Lipschitz at $0$
(`∃ a δ₀, IsZeroLipschitzAtZero (saddleOperator H g A b) a δ₀`). -/
theorem theorem1_item4_polyhedral_zeroLipschitz {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    ∃ a δ₀ : ℝ, IsZeroLipschitzAtZero (saddleOperator H g A b) a δ₀ := by
  have : FiniteDimensional ℝ (PrimalDualSpace dFree dPos m) :=
    finiteDimensional_primalDualSpace dFree dPos m
  exact exists_isZeroLipschitzAtZero_of_isPolyhedralMultifunction
    (isPolyhedralMultifunction_saddleOperator H g A b)

/-- Unconditional Q-linear convergence of the inexact proximal point method for convex quadratic
programming under `InexactCriterionB`: whenever $H \succeq 0$, $\rho, \delta > 0$,
$T_{\mathcal{L}}^{-1}(0) \neq \varnothing$, $\sum_{k=0}^\infty \varepsilon_k < \infty$, and
`InexactCriterionB` holds, there exists $a > 0$ such that
$\mathrm{dist}(z_k, T_{\mathcal{L}}^{-1}(0)) \to 0$ and
$\limsup_{k \to \infty} \frac{\mathrm{dist}_\Sigma(z_{k+1}, T_{\mathcal{L}}^{-1}(0))}
{\mathrm{dist}_\Sigma(z_k, T_{\mathcal{L}}^{-1}(0))} \le
\frac{a}{\sqrt{a^2 + (1/\max\{\rho,\delta\})^2}} < 1$. -/
theorem theorem1_unconditional_linear_convergence {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hΛ : (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty)
    {z : ℕ → PrimalDualSpace dFree dPos m} {ε : ℕ → ℝ}
    (hε_sum : Summable ε) (hB : InexactCriterionB H g A b ρ δ z ε) :
    let M := regMetricOp dFree dPos m ρ δ
    let Λ := MonotoneOperator.zeroSet (saddleOperator H g A b)
    ∃ a > 0,
      Tendsto (fun k ↦ Metric.infDist (z k) Λ) atTop (𝓝 0) ∧
      a / Real.sqrt (a ^ 2 + (1 / max ρ δ) ^ 2) < 1 ∧
      Filter.limsup (fun k ↦
        MonotoneOperator.metricInfDist M (z (k + 1)) Λ /
          MonotoneOperator.metricInfDist M (z k) Λ) atTop ≤
        a / Real.sqrt (a ^ 2 + (1 / max ρ δ) ^ 2) := by
  obtain ⟨a, δ₀, hLip⟩ := theorem1_item4_polyhedral_zeroLipschitz H g A b
  obtain ⟨hinf, hlt, hlim⟩ :=
    theorem1_item3_linear_convergence_sigma hH g A b hρ hδ hΛ hε_sum hB hLip
  exact ⟨a, hLip.1, hinf, hlt, hlim⟩

end LinearConvergenceAndPolyhedrality

end Papers.arxiv_2205_01775

end
