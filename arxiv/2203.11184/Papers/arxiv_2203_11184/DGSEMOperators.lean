module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.Accuracy
public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.Nonconservative
public import Papers.arxiv_2203_11184.ECFluctuations

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Semi-Discrete Curvilinear DGSEM Operators and Metric Identities

Formalization of the Section 3 spatial operators and metric identities of Abgrall, Rai, Renac
(`arXiv:2203.11184`, eqs. (15)–(21), (26), (29), (32)–(33)) under standard Lean axioms:
- Tensor-product 2D GLL Lagrange basis (`lagrange2D`, eqs. (15)–(16)), GLL summation-by-parts
  identity (`gllSBP`, eq. (19)), element volume and cell average (`elementVolume`, `cellAverage`,
  eq. (17)), quadrature face indexing (`QuadEdge`, `edgeNode`, `phiEdge`, `sum_phiEdge`),
  edge-volume metric links (`EdgeMetricLink`, eq. (21)), and averaged contravariant normals
  (`normalAvgXi`, `normalAvgEta`, eq. (29); `eq_metId4nor`, eq. (33)).
- Semi-discrete DGSEM residual, ODE system, and entropy numerical flux (`dgsemSpatialResidual`,
  `dgsemSemiDiscrete`, `entropyNumerFlux`, eqs. (26), (32)). Theorem 3.1 (i)–(iii) and Remark 3.2
  are proved in `SemiDiscreteDGSEM.lean`, and Theorem 3.1 (iv) in `DGSEMEntropy.lean`.
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped ContDiff Matrix Topology
open NumericalAnalysis.SummationByParts

/-! ### Section 3.1: 2D GLL Basis, Quadrature, SBP Property, and Metric Links -/

/-- Reference 2D tensor-product GLL Lagrange basis function `φ^{ij}(ξ, η) = ℓ_i(ξ) ℓ_j(η)`
(eq. (15)). -/
def lagrange2D (P : ℕ) (i j : Fin (P + 1)) (ξ η : ℝ) : ℝ :=
  NumericalAnalysis.DiscontinuousGalerkin.tensorLagrange2D
    (gllRefNodes P) (gllRefNodes P) (i, j) ξ η

lemma lagrange2D_def (P : ℕ) (i j : Fin (P + 1)) :
    lagrange2D P i j = fun ξ η =>
      NumericalAnalysis.DiscontinuousGalerkin.tensorLagrange2D
        (gllRefNodes P) (gllRefNodes P) (i, j) ξ η := by
  rfl

@[simp]
lemma lagrange2D_apply (P : ℕ) (i j : Fin (P + 1)) (ξ η : ℝ) :
    lagrange2D P i j ξ η =
      NumericalAnalysis.DiscontinuousGalerkin.tensorLagrange2D
        (gllRefNodes P) (gllRefNodes P) (i, j) ξ η := by
  rfl

/-- Cardinality property `φ^{ij}(ξ_{i'}, η_{j'}) = δ_{ii'} δ_{jj'}` at GLL nodes (eq. (16)). -/
theorem lagrange2D_node (P : ℕ) (i j i' j' : Fin (P + 1)) :
    lagrange2D P i j (gllRefNodes P i') (gllRefNodes P j') =
      if i = i' ∧ j = j' then 1 else 0 := by
  rw [lagrange2D_apply, NumericalAnalysis.DiscontinuousGalerkin.tensorLagrange2D_node
    (injective_gllRefNodes P) (injective_gllRefNodes P) (i, j) (i', j')]
  simp [Prod.ext_iff]

/-- Partition of unity `∑_{i,j} φ^{ij}(ξ, η) = 1`. -/
theorem sum_lagrange2D (P : ℕ) (ξ η : ℝ) :
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), lagrange2D P i j ξ η = 1 := by
  simpa [Fintype.sum_prod_type, lagrange2D_apply] using
    NumericalAnalysis.DiscontinuousGalerkin.sum_tensorLagrange2D
      (injective_gllRefNodes P) (injective_gllRefNodes P) ξ η

/-- Componentwise GLL summation-by-parts identity `ω_k D_{kl} + ω_l D_{lk} = δ_{kp}δ_{lp} -
δ_{k0}δ_{l0}` for `1 ≤ P` (eq. (19)). -/
theorem gllSBP {P : ℕ} (hP : 1 ≤ P) (k l : Fin (P + 1)) :
    NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P k * gllDiffMatrix P k l +
        NumericalAnalysis.DiscontinuousGalerkin.gllRefWeights P l * gllDiffMatrix P l k =
      (if k = Fin.last P ∧ l = Fin.last P then 1 else 0) -
        (if k = 0 ∧ l = 0 then 1 else 0) := by
  have hmat := congr_fun (congr_fun (gll_sbp_identity hP) k) l
  rw [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply, stiffnessMatrix_apply,
    sbpBoundaryOp_apply_of_two_le (by omega : 2 ≤ P + 1)] at hmat
  rw [hmat]
  have hkLast : (k.1 = (P + 1) - 1) ↔ k = Fin.last P := by
    rw [Fin.ext_iff, Fin.val_last, Nat.add_sub_cancel]
  have hkZero : (k.1 = 0) ↔ k = 0 := by
    rw [Fin.ext_iff, Fin.val_zero]
  by_cases hkl : k = l
  · subst hkl
    by_cases hk0 : k = 0
    · subst hk0
      have hne : (0 : Fin (P + 1)) ≠ Fin.last P := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      simp only [Fin.val_zero, ↓reduceIte, hne, and_self, zero_sub]
    · by_cases hkP : k = Fin.last P
      · subst hkP
        have hP0 : (Fin.last P : Fin (P + 1)) ≠ 0 := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        have hne0 : (Fin.last P : Fin (P + 1)).1 ≠ 0 := fun h => hP0 (hkZero.mp h)
        have heqLast : (Fin.last P : Fin (P + 1)).1 = P + 1 - 1 := hkLast.mpr rfl
        split_ifs with ha hb hc hd he <;> simp_all
      · have h1 : k.1 ≠ 0 := fun h => hk0 (hkZero.mp h)
        have h2 : k.1 ≠ P + 1 - 1 := fun h => hkP (hkLast.mp h)
        simp only [↓reduceIte, h1, h2, hk0, hkP, and_self, sub_zero]
  · have hnot0 : ¬(k = 0 ∧ l = 0) := fun ⟨h1, h2⟩ => hkl (h1.trans h2.symm)
    have hnotP : ¬(k = Fin.last P ∧ l = Fin.last P) := fun ⟨h1, h2⟩ => hkl (h1.trans h2.symm)
    simp only [hkl, ↓reduceIte, hnotP, hnot0, sub_zero]

/-- Discrete element volume `|κ| = ∑_{i,j} ω_i ω_j J^{ij}_κ` (eq. (17)). -/
def elementVolume {P : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) : ℝ :=
  ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), w i * w j * jac i j

lemma elementVolume_def {P : ℕ} :
    @elementVolume P = fun w jac =>
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), w i * w j * jac i j := by
  rfl

lemma elementVolume_apply {P : ℕ} (w : Fin (P + 1) → ℝ)
    (jac : Fin (P + 1) → Fin (P + 1) → ℝ) :
    elementVolume w jac =
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), w i * w j * jac i j := by
  rfl

/-- Cell-averaged nodal quantity `⟨U⟩_κ = ∑_{i,j} (ω_i ω_j J^{ij}_κ / |κ|) U^{ij}`
(eq. (17)). -/
def cellAverage {P : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → E) : E :=
  ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
    (w i * w j * jac i j / elementVolume w jac) • U i j

lemma cellAverage_def {P : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    @cellAverage P E _ _ = fun w jac U =>
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        (w i * w j * jac i j / elementVolume w jac) • U i j := by
  rfl

lemma cellAverage_apply {P : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (U : Fin (P + 1) → Fin (P + 1) → E) :
    cellAverage w jac U =
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1),
        (w i * w j * jac i j / elementVolume w jac) • U i j := by
  rfl

theorem elementVolume_pos {P : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i, 0 < w i) (hjac : ∀ i j, 0 < jac i j) :
    0 < elementVolume w jac := by
  rw [elementVolume_apply]
  exact Finset.sum_pos
    (fun i _ => Finset.sum_pos (fun j _ => mul_pos (mul_pos (hw i) (hw j)) (hjac i j))
      Finset.univ_nonempty)
    Finset.univ_nonempty

theorem elementVolume_ne_zero {P : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i, 0 < w i) (hjac : ∀ i j, 0 < jac i j) :
    elementVolume w jac ≠ 0 :=
  (elementVolume_pos hw hjac).ne'

theorem cellAverage_weight_pos {P : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hw : ∀ i, 0 < w i) (hjac : ∀ i j, 0 < jac i j) (i j : Fin (P + 1)) :
    0 < w i * w j * jac i j / elementVolume w jac :=
  div_pos (mul_pos (mul_pos (hw i) (hw j)) (hjac i j)) (elementVolume_pos hw hjac)

theorem sum_cellAverage_weights {P : ℕ} {w : Fin (P + 1) → ℝ}
    {jac : Fin (P + 1) → Fin (P + 1) → ℝ} (hVol : elementVolume w jac ≠ 0) :
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), w i * w j * jac i j / elementVolume w jac = 1 := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← elementVolume_apply, mul_inv_cancel₀ hVol]

theorem elementVolume_smul_cellAverage {P : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hVol : elementVolume w jac ≠ 0) (U : Fin (P + 1) → Fin (P + 1) → E) :
    elementVolume w jac • cellAverage w jac U =
      ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), (w i * w j * jac i j) • U i j := by
  rw [cellAverage_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul_div_cancel₀ _ hVol]

theorem cellAverage_const {P : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {w : Fin (P + 1) → ℝ} {jac : Fin (P + 1) → Fin (P + 1) → ℝ}
    (hVol : elementVolume w jac ≠ 0) (u₀ : E) :
    cellAverage w jac (fun _ _ => u₀) = u₀ := by
  rw [cellAverage_apply]
  simp_rw [← Finset.sum_smul]
  rw [sum_cellAverage_weights hVol, one_smul]

/-- The four edges of the reference quadrilateral `I^2 = [-1, 1]^2` (`fig: chap 3 mesh`). -/
inductive QuadEdge : Type
  | xiNeg
  | xiPos
  | etaNeg
  | etaPos
  deriving DecidableEq

instance : Fintype QuadEdge where
  elems := {.xiNeg, .xiPos, .etaNeg, .etaPos}
  complete e := by cases e <;> simp

theorem sum_quadEdge {M : Type*} [AddCommMonoid M] (f : QuadEdge → M) :
    ∑ e : QuadEdge, f e = f .xiNeg + f .xiPos + f .etaNeg + f .etaPos := by
  change Finset.sum ({.xiNeg, .xiPos, .etaNeg, .etaPos} : Finset QuadEdge) f = _
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  abel

/-- Map from boundary quadrature index `(e, k)` to volume GLL index `(i, j)`. -/
def edgeNode (P : ℕ) (e : QuadEdge) (k : Fin (P + 1)) : Fin (P + 1) × Fin (P + 1) :=
  match e with
  | .xiNeg => (0, k)
  | .xiPos => (Fin.last P, k)
  | .etaNeg => (k, 0)
  | .etaPos => (k, Fin.last P)

lemma edgeNode_def (P : ℕ) :
    edgeNode P = fun e k => match e with
      | .xiNeg => (0, k)
      | .xiPos => (Fin.last P, k)
      | .etaNeg => (k, 0)
      | .etaPos => (k, Fin.last P) := by
  rfl

@[simp]
lemma edgeNode_xiNeg (P : ℕ) (k : Fin (P + 1)) : edgeNode P .xiNeg k = (0, k) := by
  rw [edgeNode_def]

@[simp]
lemma edgeNode_xiPos (P : ℕ) (k : Fin (P + 1)) : edgeNode P .xiPos k = (Fin.last P, k) := by
  rw [edgeNode_def]

@[simp]
lemma edgeNode_etaNeg (P : ℕ) (k : Fin (P + 1)) : edgeNode P .etaNeg k = (k, 0) := by
  rw [edgeNode_def]

@[simp]
lemma edgeNode_etaPos (P : ℕ) (k : Fin (P + 1)) : edgeNode P .etaPos k = (k, Fin.last P) := by
  rw [edgeNode_def]

/-- Boundary trace `u_h^-(x_e^k)` extracted from element nodal values `U`. -/
def edgeState (P : ℕ) {E : Type*} (U : Fin (P + 1) → Fin (P + 1) → E)
    (e : QuadEdge) (k : Fin (P + 1)) : E :=
  U (edgeNode P e k).1 (edgeNode P e k).2

lemma edgeState_def (P : ℕ) {E : Type*} (U : Fin (P + 1) → Fin (P + 1) → E) :
    edgeState P U = fun e k => U (edgeNode P e k).1 (edgeNode P e k).2 := by
  rfl

@[simp]
lemma edgeState_apply (P : ℕ) {E : Type*} (U : Fin (P + 1) → Fin (P + 1) → E)
    (e : QuadEdge) (k : Fin (P + 1)) :
    edgeState P U e k = U (edgeNode P e k).1 (edgeNode P e k).2 := by
  rfl

/-- Kronecker trace weight `φ^{ij}(x_e^k) = 1` iff `edgeNode P e k = (i, j)` (eq. (26)). -/
def phiEdge (P : ℕ) (e : QuadEdge) (i j k : Fin (P + 1)) : ℝ :=
  if edgeNode P e k = (i, j) then 1 else 0

lemma phiEdge_def (P : ℕ) (e : QuadEdge) :
    phiEdge P e = fun i j k => if edgeNode P e k = (i, j) then 1 else 0 := by
  rfl

@[simp]
lemma phiEdge_apply (P : ℕ) (e : QuadEdge) (i j k : Fin (P + 1)) :
    phiEdge P e i j k = if edgeNode P e k = (i, j) then 1 else 0 := by
  rfl

/-- Connection between `phiEdge` and `lagrange2D` via the cardinality relation eq. (16). -/
theorem phiEdge_eq_lagrange2D (P : ℕ) (e : QuadEdge) (i j k : Fin (P + 1)) :
    lagrange2D P i j (gllRefNodes P (edgeNode P e k).1) (gllRefNodes P (edgeNode P e k).2) =
      phiEdge P e i j k := by
  rw [lagrange2D_node, phiEdge_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (Prod.ext h1.1.symm h1.2.symm) h2
  · exact absurd ⟨(congrArg Prod.fst h3).symm, (congrArg Prod.snd h3).symm⟩ h1
  · rfl

theorem sum_phiEdge_smul {P : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : QuadEdge → Fin (P + 1) → E) :
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        phiEdge P e i j k • f e k =
      ∑ e : QuadEdge, ∑ k : Fin (P + 1), f e k := by
  calc
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        phiEdge P e i j k • f e k
      = ∑ ij : Fin (P + 1) × Fin (P + 1), ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          phiEdge P e ij.1 ij.2 k • f e k := by
        rw [Fintype.sum_prod_type]
    _ = ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          ∑ ij : Fin (P + 1) × Fin (P + 1), phiEdge P e ij.1 ij.2 k • f e k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ e : QuadEdge, ∑ k : Fin (P + 1), f e k := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single (edgeNode P e k)]
        · simp [phiEdge_apply]
        · intro ij _ hij
          simp [phiEdge_apply, hij.symm]
        · intro hmem
          exact absurd (Finset.mem_univ (edgeNode P e k)) hmem

theorem sum_phiEdge {P : ℕ} (f : QuadEdge → Fin (P + 1) → ℝ) :
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        phiEdge P e i j k * f e k =
      ∑ e : QuadEdge, ∑ k : Fin (P + 1), f e k := by
  simpa only [smul_eq_mul] using sum_phiEdge_smul f

theorem sum_phiEdge_nodal_smul {P : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (U : Fin (P + 1) → Fin (P + 1) → E)
    (F : E → QuadEdge → Fin (P + 1) → E) :
    ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ e : QuadEdge, ∑ k : Fin (P + 1),
        phiEdge P e i j k • F (U i j) e k =
      ∑ e : QuadEdge, ∑ k : Fin (P + 1), F (edgeState P U e k) e k := by
  have hcongr :
      (∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          phiEdge P e i j k • F (U i j) e k) =
        ∑ i : Fin (P + 1), ∑ j : Fin (P + 1), ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          phiEdge P e i j k • F (edgeState P U e k) e k := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases h : edgeNode P e k = (i, j)
    · have hi : (edgeNode P e k).1 = i := congrArg Prod.fst h
      have hj : (edgeNode P e k).2 = j := congrArg Prod.snd h
      simp [edgeState_apply, hi, hj]
    · simp [phiEdge_apply, h]
  rw [hcongr]
  exact sum_phiEdge_smul (fun e k => F (edgeState P U e k) e k)

/-- Volume-to-edge metric link on element boundaries (eq. (21), `eq:link_vol_surf_metric`). -/
@[expose] def EdgeMetricLink {P d : ℕ}
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ)) : Prop :=
  (∀ j : Fin (P + 1),
    metricXi (Fin.last P) j = JEdge .xiPos j • nEdge .xiPos j ∧
    metricXi 0 j = -(JEdge .xiNeg j • nEdge .xiNeg j)) ∧
  (∀ i : Fin (P + 1),
    metricEta i (Fin.last P) = JEdge .etaPos i • nEdge .etaPos i ∧
    metricEta i 0 = -(JEdge .etaNeg i • nEdge .etaNeg i))

lemma EdgeMetricLink_def {P d : ℕ}
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ)) :
    EdgeMetricLink metricXi metricEta JEdge nEdge =
      ((∀ j : Fin (P + 1),
        metricXi (Fin.last P) j = JEdge .xiPos j • nEdge .xiPos j ∧
        metricXi 0 j = -(JEdge .xiNeg j • nEdge .xiNeg j)) ∧
      (∀ i : Fin (P + 1),
        metricEta i (Fin.last P) = JEdge .etaPos i • nEdge .etaPos i ∧
        metricEta i 0 = -(JEdge .etaNeg i • nEdge .etaNeg i))) := by
  rfl

@[simp]
lemma EdgeMetricLink_iff {P d : ℕ}
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ)) :
    EdgeMetricLink metricXi metricEta JEdge nEdge ↔
      ((∀ j : Fin (P + 1),
        metricXi (Fin.last P) j = JEdge .xiPos j • nEdge .xiPos j ∧
        metricXi 0 j = -(JEdge .xiNeg j • nEdge .xiNeg j)) ∧
      (∀ i : Fin (P + 1),
        metricEta i (Fin.last P) = JEdge .etaPos i • nEdge .etaPos i ∧
        metricEta i 0 = -(JEdge .etaNeg i • nEdge .etaNeg i))) := by
  exact Iff.rfl

/-- Averaged contravariant `ξ`-normal `n_{(i,k)j}` (eq. (29)). -/
def normalAvgXi {P d : ℕ}
    (metricXi : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (i k j : Fin (P + 1)) : Fin d → ℝ :=
  (1 / 2 : ℝ) • (metricXi i j + metricXi k j)

/-- Averaged contravariant `η`-normal `n_{i(j,k)}` (eq. (29)). -/
def normalAvgEta {P d : ℕ}
    (metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (i j k : Fin (P + 1)) : Fin d → ℝ :=
  (1 / 2 : ℝ) • (metricEta i j + metricEta i k)

lemma normalAvgXi_def {P d : ℕ}
    (metricXi : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ)) :
    normalAvgXi metricXi = fun i k j => (1 / 2 : ℝ) • (metricXi i j + metricXi k j) := by
  rfl

lemma normalAvgEta_def {P d : ℕ}
    (metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ)) :
    normalAvgEta metricEta = fun i j k => (1 / 2 : ℝ) • (metricEta i j + metricEta i k) := by
  rfl

@[simp]
lemma normalAvgXi_apply {P d : ℕ}
    (metricXi : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ)) (i k j : Fin (P + 1)) :
    normalAvgXi metricXi i k j = (1 / 2 : ℝ) • (metricXi i j + metricXi k j) := by
  rfl

@[simp]
lemma normalAvgEta_apply {P d : ℕ}
    (metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ)) (i j k : Fin (P + 1)) :
    normalAvgEta metricEta i j k = (1 / 2 : ℝ) • (metricEta i j + metricEta i k) := by
  rfl

lemma normalAvgXi_self {P d : ℕ}
    (metricXi : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ)) (i j : Fin (P + 1)) :
    normalAvgXi metricXi i i j = metricXi i j := by
  rw [normalAvgXi_apply, ← two_smul ℝ (metricXi i j), smul_smul]
  norm_num

lemma normalAvgEta_self {P d : ℕ}
    (metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ)) (i j : Fin (P + 1)) :
    normalAvgEta metricEta i j j = metricEta i j := by
  rw [normalAvgEta_apply, ← two_smul ℝ (metricEta i j), smul_smul]
  norm_num

lemma normalAvgXi_swap {P d : ℕ}
    (metricXi : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ)) (i k j : Fin (P + 1)) :
    normalAvgXi metricXi k i j = normalAvgXi metricXi i k j := by
  simp only [normalAvgXi_apply, add_comm]

lemma normalAvgEta_swap {P d : ℕ}
    (metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ)) (i j k : Fin (P + 1)) :
    normalAvgEta metricEta i k j = normalAvgEta metricEta i j k := by
  simp only [normalAvgEta_apply, add_comm]

/-- Averaged-normal metric identity (eq. (33), `eq:metId4nor`) derived from eq. (20). -/
theorem eq_metId4nor {P d : ℕ}
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (hMet20 : ∀ i j : Fin (P + 1),
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (i j : Fin (P + 1)) :
    ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • normalAvgXi metricXi i k j +
        gllDiffMatrix P j k • normalAvgEta metricEta i j k) = 0 := by
  simpa only [normalAvgXi_def, normalAvgEta_def] using
    metricIdentity_avgNormals metricXi metricEta hMet20 i j

/-! ### Section 3.2: Semi-Discrete DGSEM Residual, Theorem 3.1, and Remark 3.2 -/

/-- Spatial residual `R^{ij}_κ(u_h)` at node `(i, j)` in eq. (26) (`eqn: chap 5 modified DG
semi-discrete`), combining the curvilinear volume fluctuation sums and boundary interface
fluctuation terms:
`R^{ij}_κ = ω_i ω_j ∑_k (D_{ik} \tilde{D}_X(U^{ij}, U^{kj}, n_{(i,k)j}) +
D_{jk} \tilde{D}_X(U^{ij}, U^{ik}, n_{i(j,k)})) +
  ∑_{e,k} φ^{ij}(x_e^k) ω_k J_e^k D^-(U^{ij}, u^+_e^k, n_e^k)`. -/
def dgsemSpatialResidual {P d : ℕ}
    (w : Fin (P + 1) → ℝ)
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (hBnd dBndMinus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ))
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (uPlus : QuadEdge → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (i j : Fin (P + 1)) : Fin (d + 4) → ℝ :=
  (w i * w j) • dgsemVolumeFluctSum hVol dVolMinus dVolPlus U
      (normalAvgXi metricXi) (normalAvgEta metricEta) i j +
    ∑ e : QuadEdge, ∑ k : Fin (P + 1),
      (phiEdge P e i j k * w k * JEdge e k) •
        fluctMinus hBnd dBndMinus (U i j) (uPlus e k) (nEdge e k)

lemma dgsemSpatialResidual_def {P d : ℕ}
    (w : Fin (P + 1) → ℝ)
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (hBnd dBndMinus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ))
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (uPlus : QuadEdge → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (i j : Fin (P + 1)) :
    dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd dBndMinus
        metricXi metricEta JEdge nEdge U uPlus i j =
      (w i * w j) • dgsemVolumeFluctSum hVol dVolMinus dVolPlus U
          (normalAvgXi metricXi) (normalAvgEta metricEta) i j +
        ∑ e : QuadEdge, ∑ k : Fin (P + 1),
          (phiEdge P e i j k * w k * JEdge e k) •
            fluctMinus hBnd dBndMinus (U i j) (uPlus e k) (nEdge e k) := by
  rfl

/-- Semi-discrete DGSEM time-evolution equation (eq. (26)):
`ω_i ω_j J^{ij}_κ d/dt U^{ij}_κ(t) + R^{ij}_κ(u_h(t)) = 0`. -/
def dgsemSemiDiscrete {P d : ℕ}
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (hBnd dBndMinus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ))
    (U : ℝ → Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (dU : ℝ → Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (uPlus : ℝ → QuadEdge → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (t : ℝ) : Prop :=
  ∀ i j : Fin (P + 1),
    (w i * w j * jac i j) • dU t i j +
      dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd dBndMinus
        metricXi metricEta JEdge nEdge (U t) (uPlus t) i j = 0

lemma dgsemSemiDiscrete_def {P d : ℕ}
    (w : Fin (P + 1) → ℝ) (jac : Fin (P + 1) → Fin (P + 1) → ℝ)
    (hVol dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (hBnd dBndMinus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (JEdge : QuadEdge → Fin (P + 1) → ℝ)
    (nEdge : QuadEdge → Fin (P + 1) → (Fin d → ℝ))
    (U dU : ℝ → Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (uPlus : ℝ → QuadEdge → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (t : ℝ) :
    dgsemSemiDiscrete w jac hVol dVolMinus dVolPlus hBnd dBndMinus
        metricXi metricEta JEdge nEdge U dU uPlus t =
      (∀ i j : Fin (P + 1),
        (w i * w j * jac i j) • dU t i j +
          dgsemSpatialResidual w hVol dVolMinus dVolPlus hBnd dBndMinus
            metricXi metricEta JEdge nEdge (U t) (uPlus t) i j = 0) := by
  rfl

/-- Interface numerical entropy flux `Q(u^-, u^+, n)` (eq. (32), `eq:entropy_numer_flux`). -/
def entropyNumerFlux {d : ℕ}
    (qVec : (Fin (d + 4) → ℝ) → (Fin d → ℝ))
    (vEnt : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ))
    (dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (uMinus uPlus : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((qVec uMinus + qVec uPlus) ⬝ᵥ n) +
    (1 / 2 : ℝ) * (vEnt uMinus ⬝ᵥ dMinus uMinus uPlus n) -
    (1 / 2 : ℝ) * (vEnt uPlus ⬝ᵥ dPlus uMinus uPlus n)

lemma entropyNumerFlux_def {d : ℕ}
    (qVec : (Fin (d + 4) → ℝ) → (Fin d → ℝ))
    (vEnt : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ))
    (dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (uMinus uPlus : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    entropyNumerFlux qVec vEnt dMinus dPlus uMinus uPlus n =
      (1 / 2 : ℝ) * ((qVec uMinus + qVec uPlus) ⬝ᵥ n) +
        (1 / 2 : ℝ) * (vEnt uMinus ⬝ᵥ dMinus uMinus uPlus n) -
        (1 / 2 : ℝ) * (vEnt uPlus ⬝ᵥ dPlus uMinus uPlus n) := by
  rfl

theorem entropyNumerFlux_self {d : ℕ}
    (qVec : (Fin (d + 4) → ℝ) → (Fin d → ℝ))
    (vEnt : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ))
    (dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ)
    (hdM : dMinus u u n = 0) (hdP : dPlus u u n = 0) :
    entropyNumerFlux qVec vEnt dMinus dPlus u u n = qVec u ⬝ᵥ n := by
  rw [entropyNumerFlux_def, hdM, hdP, dotProduct_zero]
  rw [← two_smul ℝ (qVec u), smul_dotProduct, smul_eq_mul]
  ring

/-- Consistency condition (eqs. (22) and (27)) for fluctuation pairs `(hFlux, dMinus, dPlus)`. -/
@[expose] def ConsistentFluctuations {d : ℕ} (Ω : Set (Fin (d + 4) → ℝ))
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ)) : Prop :=
  ∀ u ∈ Ω, ∀ n : Fin d → ℝ,
    hFlux u u n = physFluxDot u n ∧ dMinus u u n = 0 ∧ dPlus u u n = 0

/-- Structural factorization condition (eq. (28), `eqn: high-order approximation proof`)
on volume nonconservative fluctuations `d^±_X(u^-, u^+, n) = C^±(u^-, u^+, n)(u^+ - u^-)`. -/
@[expose] def StructuralMatrixCondition {d : ℕ} (Ω : Set (Fin (d + 4) → ℝ))
    (dVolMinus dVolPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (cMinus cPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) →
        Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ) : Prop :=
  (∀ uMinus uPlus : Fin (d + 4) → ℝ, ∀ n : Fin d → ℝ,
    dVolMinus uMinus uPlus n = cMinus uMinus uPlus n *ᵥ (uPlus - uMinus) ∧
    dVolPlus uMinus uPlus n = cPlus uMinus uPlus n *ᵥ (uPlus - uMinus)) ∧
  (∀ uMinus uPlus : Fin (d + 4) → ℝ, ∀ n : Fin d → ℝ,
    (cPlus uMinus uPlus n + cMinus uMinus uPlus n) +
      (cPlus uPlus uMinus n + cMinus uPlus uMinus n) =
        nonconsMatrix uMinus n + nonconsMatrix uPlus n) ∧
  (∀ u ∈ Ω, ∀ n : Fin d → ℝ,
    cPlus u u n + cMinus u u n = nonconsMatrix u n)

/-- Entropy conservation condition (eq. (24), `Eqn: chap 3 entropy conserv defn nc`) for
volume fluctuations `D^±_X`. -/
@[expose] def EntropyConservativeFluct {d : ℕ} (Ω : Set (Fin (d + 4) → ℝ))
    (qVec : (Fin (d + 4) → ℝ) → (Fin d → ℝ))
    (vEnt : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ))
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ)) : Prop :=
  ∀ uMinus ∈ Ω, ∀ uPlus ∈ Ω, ∀ n : Fin d → ℝ,
    vEnt uMinus ⬝ᵥ fluctMinus hFlux dMinus uMinus uPlus n +
      vEnt uPlus ⬝ᵥ fluctPlus hFlux dPlus uMinus uPlus n =
        (qVec uPlus - qVec uMinus) ⬝ᵥ n

/-- Entropy stability condition (eq. (25), `Eqn: chap 3 entropy stable defn nc`) for
interface fluctuations `D^±`. -/
@[expose] def EntropyStableFluct {d : ℕ} (Ω : Set (Fin (d + 4) → ℝ))
    (qVec : (Fin (d + 4) → ℝ) → (Fin d → ℝ))
    (vEnt : (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ))
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ)) : Prop :=
  ∀ uMinus ∈ Ω, ∀ uPlus ∈ Ω, ∀ n : Fin d → ℝ,
    (qVec uPlus - qVec uMinus) ⬝ᵥ n ≤
      vEnt uMinus ⬝ᵥ fluctMinus hFlux dMinus uMinus uPlus n +
        vEnt uPlus ⬝ᵥ fluctPlus hFlux dPlus uMinus uPlus n


end

end Papers.arxiv_2203_11184
