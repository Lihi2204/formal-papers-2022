module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Killian Wood and Emiliano Dall'Anese, "Online Saddle Point Tracking with Decision-Dependent Data",
arXiv:2212.02693, https://arxiv.org/abs/2212.02693. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Optimization.Performative.Sensitivity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Optimization.Minimax.DanskinEnvelope
import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Convex.Strong

/-!
# Equilibrium Points, Decoupled Gradient Maps, and Variational Equivalences

Foundational definitions and calculus bridges for decision-dependent online saddle point tracking
from *Online Saddle Point Tracking with Decision-Dependent Data* (`arXiv:2212.02693`), Sections 1–2
(`preprint.tex`; no separate version metadata file is present in
`arXiv:2212.02693`):

* **Product Hilbert constraint set (`Papers.arxiv_2212_02693.saddleProdSet`)**: the `L²`-product
  domain $\mathcal{X} \times \mathcal{Y} \subseteq \mathrm{WithLp}\ 2\ (E \times F)$, preserving
  nonemptiness, convexity, closedness, compactness, and completeness.
* **Equilibrium points (`Papers.arxiv_2212_02693.IsEquilibriumPoint`,
  `Papers.arxiv_2212_02693.IsEquilibriumSeq`)**: fixed points of repeated minimax/maximin
  retraining (Definition 1).
* **Stochastic saddle gradients and decoupled gradient map (`Papers.arxiv_2212_02693.saddleGrad`,
  `Papers.arxiv_2212_02693.decoupledGrad`, `Papers.arxiv_2212_02693.gradMap`)**: the operator
  $g(z, w) = (\nabla_x f(x, y, w), -\nabla_y f(x, y, w))$ and its expected and diagonal
  counterparts $G(z; z') = \mathbb{E}_{w \sim D(z')}[g(z, w)]$ and $G(z) = G(z; z)$.
* **Theoretical framework assumptions (`Papers.arxiv_2212_02693.IsStronglyConvexConcave`,
  `Papers.arxiv_2212_02693.IsJointlySmoothSaddleGrad`)**: $C^1$ strong convexity–strong concavity
  and joint gradient Lipschitz smoothness.
* **Differentiation under the integral, minimax/VI equivalences, and Lemma 2.3**: expected
  partial gradients, equivalence of equilibrium points with saddle points and Stampacchia
  variational inequality solutions, gradient deviation, strong monotonicity, and Lipschitz
  continuity of $G$.

## Main declarations

* `Papers.arxiv_2212_02693.saddleProdSet`, `Papers.arxiv_2212_02693.mem_saddleProdSet_iff`:
  product constraint set in `WithLp 2 (E × F)` with nonemptiness, convexity, closedness,
  compactness, and completeness APIs.
* `Papers.arxiv_2212_02693.expectedObj`, `Papers.arxiv_2212_02693.IsEquilibriumPoint`,
  `Papers.arxiv_2212_02693.IsEquilibriumSeq`: expected saddle objective and Definition 1
  equilibrium points and sequences.
* `Papers.arxiv_2212_02693.saddleGrad`, `Papers.arxiv_2212_02693.decoupledGrad`,
  `Papers.arxiv_2212_02693.gradMap`: stochastic saddle gradient and decoupled/diagonal expected
  gradient operators.
* `Papers.arxiv_2212_02693.IsStronglyConvexConcave`,
  `Papers.arxiv_2212_02693.IsJointlySmoothSaddleGrad`: Assumptions 1 and 2.
* `Papers.arxiv_2212_02693.hasFDerivAt_expectedObj_fst`,
  `Papers.arxiv_2212_02693.hasFDerivAt_expectedObj_snd`,
  `Papers.arxiv_2212_02693.isEquilibriumPoint_iff_isSaddlePointOn`,
  `Papers.arxiv_2212_02693.isEquilibriumPoint_iff_isVariationalInequalitySol`: variational
  reformulation of equilibrium points via Sion minimax duality and dominated parametric
  differentiation.
* `Papers.arxiv_2212_02693.decoupledGrad_lipschitz_dist`,
  `Papers.arxiv_2212_02693.isStronglyMonotoneOperatorOn_gradMap`,
  `Papers.arxiv_2212_02693.gradMap_lipschitz`,
  `Papers.arxiv_2212_02693.strongMonotone_le_lipschitz`: Lemma 2.3 and monotonicity-vs-Lipschitz
  compatibility.

## Source correspondence

* Section 1 (`\eqref{eq:problem_statement}`): `Papers.arxiv_2212_02693.expectedObj`.
* Section 2, Definition 1:
  `Papers.arxiv_2212_02693.IsEquilibriumPoint`, `Papers.arxiv_2212_02693.IsEquilibriumSeq`.
* Section 2.1, Assumptions 1–3: `Papers.arxiv_2212_02693.IsStronglyConvexConcave`,
  `Papers.arxiv_2212_02693.IsJointlySmoothSaddleGrad`, `Performative.IsEpsilonSensitive`.
* Section 2.1, `\eqref{eqn:equilirbium_gradient}` and Lemma 2.3: `saddleGrad`,
  `Papers.arxiv_2212_02693.decoupledGrad`, `Papers.arxiv_2212_02693.gradMap`,
  `Papers.arxiv_2212_02693.decoupledGrad_lipschitz_dist`,
  `Papers.arxiv_2212_02693.isStronglyMonotoneOperatorOn_gradMap`,
  `Papers.arxiv_2212_02693.gradMap_lipschitz`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_02693

open Filter MeasureTheory Optimization Set
open scoped InnerProductSpace Topology

/-! ### Product Hilbert constraint set in `WithLp 2 (E × F)` -/

section SaddleProdSet

variable {E F : Type*}

/-- The Cartesian product constraint set `X × Y` embedded in the `L²` product space
`WithLp 2 (E × F)`. -/
def saddleProdSet (X : Set E) (Y : Set F) : Set (WithLp 2 (E × F)) :=
  {z | z.fst ∈ X ∧ z.snd ∈ Y}

/-- Definitional unfolding of `Papers.arxiv_2212_02693.saddleProdSet`. -/
theorem saddleProdSet_def (X : Set E) (Y : Set F) :
    saddleProdSet X Y = {z : WithLp 2 (E × F) | z.fst ∈ X ∧ z.snd ∈ Y} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2212_02693.saddleProdSet`. -/
@[simp, grind =]
theorem mem_saddleProdSet_iff {X : Set E} {Y : Set F} {z : WithLp 2 (E × F)} :
    z ∈ saddleProdSet X Y ↔ z.fst ∈ X ∧ z.snd ∈ Y :=
  Iff.rfl

/-- `WithLp.toLp 2 (x, y)` lies in `saddleProdSet X Y` if and only if `x ∈ X` and `y ∈ Y`. -/
theorem toLp_mem_saddleProdSet_iff {X : Set E} {Y : Set F} {x : E} {y : F} :
    WithLp.toLp 2 (x, y) ∈ saddleProdSet X Y ↔ x ∈ X ∧ y ∈ Y :=
  Iff.rfl

/-- Nonemptiness of `Papers.arxiv_2212_02693.saddleProdSet X Y`. -/
theorem saddleProdSet_nonempty_iff {X : Set E} {Y : Set F} :
    (saddleProdSet X Y).Nonempty ↔ X.Nonempty ∧ Y.Nonempty := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z.fst, hz.1⟩, ⟨z.snd, hz.2⟩⟩, ?_⟩
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  exact ⟨WithLp.toLp 2 (x, y), hx, hy⟩

/-- `Papers.arxiv_2212_02693.saddleProdSet X Y` is convex when both factors are convex. -/
theorem convex_saddleProdSet [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {X : Set E} {Y : Set F} (hX : Convex ℝ X) (hY : Convex ℝ Y) :
    Convex ℝ (saddleProdSet X Y) := by
  have heq : saddleProdSet X Y = (WithLp.linearEquiv 2 ℝ (E × F)) ⁻¹' (X ×ˢ Y) := rfl
  rw [heq]
  exact (hX.prod hY).linear_preimage (WithLp.linearEquiv 2 ℝ (E × F)).toLinearMap

/-- `Papers.arxiv_2212_02693.saddleProdSet X Y` is compact when both factors are compact. -/
theorem isCompact_saddleProdSet [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {Y : Set F} (hX : IsCompact X) (hY : IsCompact Y) :
    IsCompact (saddleProdSet X Y) := by
  have heq : saddleProdSet X Y = (WithLp.homeomorphProd 2 E F) ⁻¹' (X ×ˢ Y) := rfl
  rw [heq]
  exact (WithLp.homeomorphProd 2 E F).isClosedEmbedding.isCompact_preimage (hX.prod hY)

/-- `Papers.arxiv_2212_02693.saddleProdSet X Y` is closed when both factors are closed. -/
theorem isClosed_saddleProdSet [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {Y : Set F} (hX : IsClosed X) (hY : IsClosed Y) :
    IsClosed (saddleProdSet X Y) := by
  have heq : saddleProdSet X Y = (WithLp.homeomorphProd 2 E F) ⁻¹' (X ×ˢ Y) := rfl
  rw [heq]
  exact (hX.prod hY).preimage (WithLp.homeomorphProd 2 E F).continuous

/-- `Papers.arxiv_2212_02693.saddleProdSet X Y` is complete when both factors are complete. -/
theorem isComplete_saddleProdSet [UniformSpace E] [UniformSpace F]
    {X : Set E} {Y : Set F} (hX : IsComplete X) (hY : IsComplete Y) :
    IsComplete (saddleProdSet X Y) := by
  have himg : (WithLp.uniformEquivProd 2 E F) '' saddleProdSet X Y = X ×ˢ Y := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, saddleProdSet_def, Set.mem_ofPred_eq, Set.mem_prod]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have hfst : z.fst = x := congrArg Prod.fst hzx
      have hsnd : z.snd = y := congrArg Prod.snd hzx
      exact ⟨hfst ▸ hz.1, hsnd ▸ hz.2⟩
    · exact fun hxy ↦ ⟨WithLp.toLp 2 (x, y), hxy, rfl⟩
  rw [← (WithLp.uniformEquivProd 2 E F).isUniformInducing.isComplete_iff, himg]
  intro l hl hle
  have hX_mem : l.map Prod.fst ≤ 𝓟 X := Filter.le_principal_iff.mpr
    (Filter.mem_map.mpr (Filter.mem_of_superset (Filter.le_principal_iff.mp hle) fun _ h ↦ h.1))
  have hY_mem : l.map Prod.snd ≤ 𝓟 Y := Filter.le_principal_iff.mpr
    (Filter.mem_map.mpr (Filter.mem_of_superset (Filter.le_principal_iff.mp hle) fun _ h ↦ h.2))
  obtain ⟨x, hx, hxl⟩ := hX (l.map Prod.fst) (hl.map uniformContinuous_fst) hX_mem
  obtain ⟨y, hy, hyl⟩ := hY (l.map Prod.snd) (hl.map uniformContinuous_snd) hY_mem
  refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
  rw [nhds_prod_eq]
  exact Filter.le_prod.mpr ⟨hxl, hyl⟩

end SaddleProdSet

/-! ### Expected objectives and equilibrium points (Definition 1) -/

section EquilibriumDefs

variable {E F M : Type*} [MeasurableSpace M]

/-- The expected saddle objective $(x, y) \mapsto \mathbb{E}_{w \sim D(z')}[f(x, y, w)]$ evaluated
at a fixed distribution anchor $z' \in \mathrm{WithLp}\ 2\ (E \times F)$. -/
noncomputable def expectedObj (f : E → F → M → ℝ) (D : WithLp 2 (E × F) → Measure M)
    (z' : WithLp 2 (E × F)) (x : E) (y : F) : ℝ :=
  ∫ w, f x y w ∂(D z')

/-- Definitional unfolding of `Papers.arxiv_2212_02693.expectedObj`. -/
theorem expectedObj_def (f : E → F → M → ℝ) (D : WithLp 2 (E × F) → Measure M)
    (z' : WithLp 2 (E × F)) (x : E) (y : F) :
    expectedObj f D z' x y = ∫ w, f x y w ∂(D z') :=
  rfl

/-- An equilibrium point $(\bar{x}, \bar{y}) \in \mathcal{X} \times \mathcal{Y}$ (Definition 1):
a fixed point of repeated minimax/maximin retraining under its own induced distribution
$D(\bar{x}, \bar{y})$. -/
def IsEquilibriumPoint (X : Set E) (Y : Set F) (f : E → F → M → ℝ)
    (D : WithLp 2 (E × F) → Measure M) (zBar : WithLp 2 (E × F)) : Prop :=
  zBar.fst ∈ X ∧ zBar.snd ∈ Y ∧
    IsMinOn (fun x ↦ sSup ((fun y ↦ expectedObj f D zBar x y) '' Y)) X zBar.fst ∧
    IsMaxOn (fun y ↦ sInf ((fun x ↦ expectedObj f D zBar x y) '' X)) Y zBar.snd

/-- Definitional unfolding of `Papers.arxiv_2212_02693.IsEquilibriumPoint`. -/
theorem isEquilibriumPoint_def (X : Set E) (Y : Set F) (f : E → F → M → ℝ)
    (D : WithLp 2 (E × F) → Measure M) (zBar : WithLp 2 (E × F)) :
    IsEquilibriumPoint X Y f D zBar =
      (zBar.fst ∈ X ∧ zBar.snd ∈ Y ∧
        IsMinOn (fun x ↦ sSup ((fun y ↦ expectedObj f D zBar x y) '' Y)) X zBar.fst ∧
        IsMaxOn (fun y ↦ sInf ((fun x ↦ expectedObj f D zBar x y) '' X)) Y zBar.snd) :=
  rfl

/-- Equivalence unfolding `Papers.arxiv_2212_02693.IsEquilibriumPoint`. -/
@[simp, grind =]
theorem isEquilibriumPoint_iff {X : Set E} {Y : Set F} {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M} {zBar : WithLp 2 (E × F)} :
    IsEquilibriumPoint X Y f D zBar ↔
      zBar.fst ∈ X ∧ zBar.snd ∈ Y ∧
        IsMinOn (fun x ↦ sSup ((fun y ↦ expectedObj f D zBar x y) '' Y)) X zBar.fst ∧
        IsMaxOn (fun y ↦ sInf ((fun x ↦ expectedObj f D zBar x y) '' X)) Y zBar.snd :=
  Iff.rfl

/-- The primal coordinate of an equilibrium point lies in `X`. -/
theorem IsEquilibriumPoint.mem_fst {X : Set E} {Y : Set F} {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M} {zBar : WithLp 2 (E × F)}
    (h : IsEquilibriumPoint X Y f D zBar) : zBar.fst ∈ X :=
  h.1

/-- The dual coordinate of an equilibrium point lies in `Y`. -/
theorem IsEquilibriumPoint.mem_snd {X : Set E} {Y : Set F} {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M} {zBar : WithLp 2 (E × F)}
    (h : IsEquilibriumPoint X Y f D zBar) : zBar.snd ∈ Y :=
  h.2.1

/-- Any equilibrium point belongs to `Papers.arxiv_2212_02693.saddleProdSet X Y`. -/
theorem IsEquilibriumPoint.mem_saddleProdSet {X : Set E} {Y : Set F} {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M} {zBar : WithLp 2 (E × F)}
    (h : IsEquilibriumPoint X Y f D zBar) : zBar ∈ saddleProdSet X Y :=
  ⟨h.1, h.2.1⟩

/-- A sequence $(z_t)_{t \in \mathbb{N}}$ is an equilibrium point sequence for the time-varying
problems $(X_t, Y_t, f_t, D_t)$ if each $z_t$ is an equilibrium point at time $t$. -/
def IsEquilibriumSeq (X : ℕ → Set E) (Y : ℕ → Set F) (f : ℕ → E → F → M → ℝ)
    (D : ℕ → WithLp 2 (E × F) → Measure M) (zBar : ℕ → WithLp 2 (E × F)) : Prop :=
  ∀ t : ℕ, IsEquilibriumPoint (X t) (Y t) (f t) (D t) (zBar t)

/-- Definitional unfolding of `Papers.arxiv_2212_02693.IsEquilibriumSeq`. -/
theorem isEquilibriumSeq_def (X : ℕ → Set E) (Y : ℕ → Set F) (f : ℕ → E → F → M → ℝ)
    (D : ℕ → WithLp 2 (E × F) → Measure M) (zBar : ℕ → WithLp 2 (E × F)) :
    IsEquilibriumSeq X Y f D zBar =
      (∀ t : ℕ, IsEquilibriumPoint (X t) (Y t) (f t) (D t) (zBar t)) :=
  rfl

/-- Equivalence unfolding `Papers.arxiv_2212_02693.IsEquilibriumSeq`. -/
@[simp, grind =]
theorem isEquilibriumSeq_iff {X : ℕ → Set E} {Y : ℕ → Set F} {f : ℕ → E → F → M → ℝ}
    {D : ℕ → WithLp 2 (E × F) → Measure M} {zBar : ℕ → WithLp 2 (E × F)} :
    IsEquilibriumSeq X Y f D zBar ↔
      ∀ t : ℕ, IsEquilibriumPoint (X t) (Y t) (f t) (D t) (zBar t) :=
  Iff.rfl

/-- Any feasible saddle point of `expectedObj f D zBar` on `X × Y` under slice-boundedness
is an equilibrium point (`Papers.arxiv_2212_02693.IsEquilibriumPoint`). -/
theorem isEquilibriumPoint_of_isSaddlePointOn {X : Set E} {Y : Set F} {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M} {zBar : WithLp 2 (E × F)}
    (hx : zBar.fst ∈ X) (hy : zBar.snd ∈ Y)
    (hsaddle : IsSaddlePointOn X Y (expectedObj f D zBar) zBar.fst zBar.snd)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ expectedObj f D zBar x y) '' X))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ expectedObj f D zBar x y) '' Y)) :
    IsEquilibriumPoint X Y f D zBar := by
  refine ⟨hx, hy, ?_, ?_⟩
  · have hsup_eq : sSup ((fun y ↦ expectedObj f D zBar zBar.fst y) '' Y) =
        expectedObj f D zBar zBar.fst zBar.snd := by
      refine le_antisymm ?_ (le_csSup (hbdd_above zBar.fst hx) ⟨zBar.snd, hy, rfl⟩)
      refine csSup_le (Set.Nonempty.image _ ⟨zBar.snd, hy⟩) ?_
      rintro _ ⟨y, hy', rfl⟩
      exact hsaddle zBar.fst hx y hy'
    intro x hx'
    change sSup ((fun y ↦ expectedObj f D zBar zBar.fst y) '' Y) ≤
      sSup ((fun y ↦ expectedObj f D zBar x y) '' Y)
    rw [hsup_eq]
    exact (hsaddle x hx' zBar.snd hy).trans
      (le_csSup (hbdd_above x hx') ⟨zBar.snd, hy, rfl⟩)
  · have hinf_eq : sInf ((fun x ↦ expectedObj f D zBar x zBar.snd) '' X) =
        expectedObj f D zBar zBar.fst zBar.snd := by
      refine le_antisymm (csInf_le (hbdd_below zBar.snd hy) ⟨zBar.fst, hx, rfl⟩) ?_
      refine le_csInf (Set.Nonempty.image _ ⟨zBar.fst, hx⟩) ?_
      rintro _ ⟨x, hx', rfl⟩
      exact hsaddle x hx' zBar.snd hy
    intro y hy'
    change sInf ((fun x ↦ expectedObj f D zBar x y) '' X) ≤
      sInf ((fun x ↦ expectedObj f D zBar x zBar.snd) '' X)
    rw [hinf_eq]
    exact (csInf_le (hbdd_below y hy') ⟨zBar.fst, hx, rfl⟩).trans
      (hsaddle zBar.fst hx y hy')

/-- Under strong minimax equality (`maximinValue = minimaxValue`) and slice boundedness, an
equilibrium point is equivalent to being a feasible saddle point of `expectedObj f D zBar`. -/
theorem isEquilibriumPoint_iff_isSaddlePointOn_of_minimax {X : Set E} {Y : Set F}
    {f : E → F → M → ℝ} {D : WithLp 2 (E × F) → Measure M} {zBar : WithLp 2 (E × F)}
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ expectedObj f D zBar x y) '' X))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ expectedObj f D zBar x y) '' Y))
    (hminimax : GameTheory.maximinValue X Y (expectedObj f D zBar) =
      GameTheory.minimaxValue X Y (expectedObj f D zBar)) :
    IsEquilibriumPoint X Y f D zBar ↔
      zBar ∈ saddleProdSet X Y ∧
        IsSaddlePointOn X Y (expectedObj f D zBar) zBar.fst zBar.snd := by
  refine ⟨fun ⟨hx, hy, hmin, hmax⟩ ↦ ⟨⟨hx, hy⟩, ?_⟩,
    fun ⟨⟨hx, hy⟩, hs⟩ ↦ isEquilibriumPoint_of_isSaddlePointOn hx hy hs hbdd_below hbdd_above⟩
  let φ := expectedObj f D zBar
  have hsup_eq : sSup ((fun y ↦ φ zBar.fst y) '' Y) = GameTheory.minimaxValue X Y φ := by
    rw [GameTheory.minimaxValue_def]
    refine le_antisymm ?_ (csInf_le ⟨sSup ((fun y ↦ φ zBar.fst y) '' Y), by
      rintro _ ⟨x, hx', rfl⟩
      exact hmin hx'⟩ ⟨zBar.fst, hx, rfl⟩)
    refine le_csInf (Set.Nonempty.image _ ⟨zBar.fst, hx⟩) ?_
    rintro _ ⟨x, hx', rfl⟩
    exact hmin hx'
  have hinf_eq : sInf ((fun x ↦ φ x zBar.snd) '' X) = GameTheory.maximinValue X Y φ := by
    rw [GameTheory.maximinValue_def]
    refine le_antisymm (le_csSup ⟨sInf ((fun x ↦ φ x zBar.snd) '' X), by
      rintro _ ⟨y, hy', rfl⟩
      exact hmax hy'⟩ ⟨zBar.snd, hy, rfl⟩) ?_
    refine csSup_le (Set.Nonempty.image _ ⟨zBar.snd, hy⟩) ?_
    rintro _ ⟨y, hy', rfl⟩
    exact hmax hy'
  have hle_val : φ zBar.fst zBar.snd ≤ GameTheory.minimaxValue X Y φ := by
    rw [← hsup_eq]
    exact le_csSup (hbdd_above zBar.fst hx) ⟨zBar.snd, hy, rfl⟩
  have hval_ge : GameTheory.maximinValue X Y φ ≤ φ zBar.fst zBar.snd := by
    rw [← hinf_eq]
    exact csInf_le (hbdd_below zBar.snd hy) ⟨zBar.fst, hx, rfl⟩
  have heq_val : φ zBar.fst zBar.snd = GameTheory.minimaxValue X Y φ :=
    le_antisymm hle_val (hminimax ▸ hval_ge)
  intro x hx' y hy'
  have hy_le : φ zBar.fst y ≤ φ zBar.fst zBar.snd := by
    rw [heq_val, ← hsup_eq]
    exact le_csSup (hbdd_above zBar.fst hx) ⟨y, hy', rfl⟩
  have hx_ge : φ zBar.fst zBar.snd ≤ φ x zBar.snd := by
    rw [heq_val, ← hminimax, ← hinf_eq]
    exact csInf_le (hbdd_below zBar.snd hy) ⟨x, hx', rfl⟩
  exact hy_le.trans hx_ge

/-- Over real inner product spaces with nonempty compact convex `X` and `Y`, if `expectedObj`
is convex-concave and separately continuous under `D zBar`, then `zBar` is an equilibrium point
if and only if it belongs to `X × Y` and is a saddle point of `expectedObj f D zBar`. -/
theorem isEquilibriumPoint_iff_isSaddlePointOn
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set E} {Y : Set F} {f : E → F → M → ℝ} {D : WithLp 2 (E × F) → Measure M}
    {zBar : WithLp 2 (E × F)}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ expectedObj f D zBar x y) X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ expectedObj f D zBar x y))
    (hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ expectedObj f D zBar x y) Y)
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ expectedObj f D zBar x y)) :
    IsEquilibriumPoint X Y f D zBar ↔
      zBar ∈ saddleProdSet X Y ∧
        IsSaddlePointOn X Y (expectedObj f D zBar) zBar.fst zBar.snd := by
  have hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ expectedObj f D zBar x y) '' X) :=
    fun y hy ↦ (hX_comp.image_of_continuousOn (hcont_x y hy)).bddBelow
  have hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ expectedObj f D zBar x y) '' Y) :=
    fun x hx ↦ (hY_comp.image_of_continuousOn (hcont_y x hx)).bddAbove
  have hminimax : GameTheory.maximinValue X Y (expectedObj f D zBar) =
      GameTheory.minimaxValue X Y (expectedObj f D zBar) :=
    maximinValue_eq_minimaxValue_of_convexOn_concaveOn
      hX_ne hY_ne hY_comp hbdd_below hcont_x hconv hcont_y hconc
  exact isEquilibriumPoint_iff_isSaddlePointOn_of_minimax hbdd_below hbdd_above hminimax

end EquilibriumDefs

/-! ### Saddle gradient operators and Assumptions 1–2 -/

section StrongConvexityAssumption

variable {E F M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Assumption 1 (Strong-Convexity-Strong-Concavity)**: for every `w : M`, `(x, y) ↦ f x y w`
is continuously differentiable on `WithLp 2 (E × F)`, `γ`-strongly convex in `x` on `Set.univ`
for every `y`, and `γ`-strongly concave in `y` on `Set.univ` for every `x`. -/
def IsStronglyConvexConcave (γ : ℝ) (f : E → F → M → ℝ) : Prop :=
  (∀ w : M, ContDiff ℝ 1 (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd w)) ∧
  (∀ (y : F) (w : M), StrongConvexOn Set.univ γ (fun x ↦ f x y w)) ∧
  (∀ (x : E) (w : M), StrongConcaveOn Set.univ γ (fun y ↦ f x y w))

/-- Definitional unfolding of `Papers.arxiv_2212_02693.IsStronglyConvexConcave`. -/
theorem isStronglyConvexConcave_def (γ : ℝ) (f : E → F → M → ℝ) :
    IsStronglyConvexConcave γ f =
      ((∀ w : M, ContDiff ℝ 1 (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd w)) ∧
       (∀ (y : F) (w : M), StrongConvexOn Set.univ γ (fun x ↦ f x y w)) ∧
       (∀ (x : E) (w : M), StrongConcaveOn Set.univ γ (fun y ↦ f x y w))) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2212_02693.IsStronglyConvexConcave`. -/
@[simp, grind =]
theorem isStronglyConvexConcave_iff {γ : ℝ} {f : E → F → M → ℝ} :
    IsStronglyConvexConcave γ f ↔
      (∀ w : M, ContDiff ℝ 1 (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd w)) ∧
      (∀ (y : F) (w : M), StrongConvexOn Set.univ γ (fun x ↦ f x y w)) ∧
      (∀ (x : E) (w : M), StrongConcaveOn Set.univ γ (fun y ↦ f x y w)) :=
  Iff.rfl

end StrongConvexityAssumption

section GradientAndAssumptions

variable {E F M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The stochastic primal-dual gradient operator
$g(z, w) = (\nabla_x f(x, y, w), -\nabla_y f(x, y, w))$ on `WithLp 2 (E × F)`. -/
noncomputable def saddleGrad (f : E → F → M → ℝ) (z : WithLp 2 (E × F)) (w : M) :
    WithLp 2 (E × F) :=
  WithLp.toLp 2 (gradient (fun x ↦ f x z.snd w) z.fst, -gradient (fun y ↦ f z.fst y w) z.snd)

/-- Definitional unfolding of `Papers.arxiv_2212_02693.saddleGrad`. -/
theorem saddleGrad_def (f : E → F → M → ℝ) (z : WithLp 2 (E × F)) (w : M) :
    saddleGrad f z w = WithLp.toLp 2
      (gradient (fun x ↦ f x z.snd w) z.fst, -gradient (fun y ↦ f z.fst y w) z.snd) :=
  rfl

/-- Primal coordinate of `Papers.arxiv_2212_02693.saddleGrad`. -/
@[simp, grind =]
theorem saddleGrad_fst (f : E → F → M → ℝ) (z : WithLp 2 (E × F)) (w : M) :
    (saddleGrad f z w).fst = gradient (fun x ↦ f x z.snd w) z.fst :=
  rfl

/-- Dual coordinate of `Papers.arxiv_2212_02693.saddleGrad`. -/
@[simp, grind =]
theorem saddleGrad_snd (f : E → F → M → ℝ) (z : WithLp 2 (E × F)) (w : M) :
    (saddleGrad f z w).snd = -gradient (fun y ↦ f z.fst y w) z.snd :=
  rfl

/-- The decoupled gradient map $G(z; z') = \mathbb{E}_{w \sim D(z')}[g(z, w)]$. -/
noncomputable def decoupledGrad [MeasurableSpace M] (f : E → F → M → ℝ)
    (D : WithLp 2 (E × F) → Measure M) (z z' : WithLp 2 (E × F)) : WithLp 2 (E × F) :=
  ∫ w, saddleGrad f z w ∂(D z')

/-- Definitional unfolding of `Papers.arxiv_2212_02693.decoupledGrad`. -/
theorem decoupledGrad_def [MeasurableSpace M] (f : E → F → M → ℝ)
    (D : WithLp 2 (E × F) → Measure M) (z z' : WithLp 2 (E × F)) :
    decoupledGrad f D z z' = ∫ w, saddleGrad f z w ∂(D z') :=
  rfl

/-- The coupled (diagonal) gradient map $G(z) = G(z; z)$. -/
noncomputable def gradMap [MeasurableSpace M] (f : E → F → M → ℝ)
    (D : WithLp 2 (E × F) → Measure M) (z : WithLp 2 (E × F)) : WithLp 2 (E × F) :=
  decoupledGrad f D z z

/-- Definitional unfolding of `Papers.arxiv_2212_02693.gradMap`. -/
theorem gradMap_def [MeasurableSpace M] (f : E → F → M → ℝ)
    (D : WithLp 2 (E × F) → Measure M) (z : WithLp 2 (E × F)) :
    gradMap f D z = decoupledGrad f D z z :=
  rfl

/-- Primal coordinate of `Papers.arxiv_2212_02693.decoupledGrad` under integrability of
`saddleGrad f z ·` .
-/
theorem decoupledGrad_fst [MeasurableSpace M] {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M} {z z' : WithLp 2 (E × F)}
    (hint : Integrable (fun w ↦ saddleGrad f z w) (D z')) :
    (decoupledGrad f D z z').fst = ∫ w, (saddleGrad f z w).fst ∂(D z') := by
  change (WithLp.fstL 2 ℝ E F) (decoupledGrad f D z z') = _
  rw [decoupledGrad_def, ← (WithLp.fstL 2 ℝ E F).integral_comp_comm hint]
  rfl

/-- Dual coordinate of `Papers.arxiv_2212_02693.decoupledGrad` under integrability of
`saddleGrad f z ·` . -/
theorem decoupledGrad_snd [MeasurableSpace M] {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M} {z z' : WithLp 2 (E × F)}
    (hint : Integrable (fun w ↦ saddleGrad f z w) (D z')) :
    (decoupledGrad f D z z').snd = ∫ w, (saddleGrad f z w).snd ∂(D z') := by
  change (WithLp.sndL 2 ℝ E F) (decoupledGrad f D z z') = _
  rw [decoupledGrad_def, ← (WithLp.sndL 2 ℝ E F).integral_comp_comm hint]
  rfl

/-- **Assumption 2 (Joint Smoothness)**: `0 ≤ L` and `saddleGrad f` is `L`-Lipschitz in both
the decision variable `z : WithLp 2 (E × F)` and the random parameter `w : M`. -/
def IsJointlySmoothSaddleGrad [PseudoMetricSpace M] (L : ℝ) (f : E → F → M → ℝ) : Prop :=
  0 ≤ L ∧
  (∀ (z z' : WithLp 2 (E × F)) (w : M),
    ‖saddleGrad f z w - saddleGrad f z' w‖ ≤ L * ‖z - z'‖) ∧
  (∀ (z : WithLp 2 (E × F)) (w w' : M),
    ‖saddleGrad f z w - saddleGrad f z w'‖ ≤ L * dist w w')

/-- Definitional unfolding of `Papers.arxiv_2212_02693.IsJointlySmoothSaddleGrad`. -/
theorem isJointlySmoothSaddleGrad_def [PseudoMetricSpace M] (L : ℝ) (f : E → F → M → ℝ) :
    IsJointlySmoothSaddleGrad L f =
      (0 ≤ L ∧
       (∀ (z z' : WithLp 2 (E × F)) (w : M),
         ‖saddleGrad f z w - saddleGrad f z' w‖ ≤ L * ‖z - z'‖) ∧
       (∀ (z : WithLp 2 (E × F)) (w w' : M),
         ‖saddleGrad f z w - saddleGrad f z w'‖ ≤ L * dist w w')) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2212_02693.IsJointlySmoothSaddleGrad`. -/
@[simp, grind =]
theorem isJointlySmoothSaddleGrad_iff [PseudoMetricSpace M] {L : ℝ} {f : E → F → M → ℝ} :
    IsJointlySmoothSaddleGrad L f ↔
      0 ≤ L ∧
      (∀ (z z' : WithLp 2 (E × F)) (w : M),
        ‖saddleGrad f z w - saddleGrad f z' w‖ ≤ L * ‖z - z'‖) ∧
      (∀ (z : WithLp 2 (E × F)) (w w' : M),
        ‖saddleGrad f z w - saddleGrad f z w'‖ ≤ L * dist w w') :=
  Iff.rfl

omit [CompleteSpace E] [CompleteSpace F] in
private lemma differentiable_fst_of_contDiff {f : E → F → M → ℝ}
    (hcd : ∀ w : M, ContDiff ℝ 1 (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd w))
    (y : F) (w : M) : Differentiable ℝ (fun x ↦ f x y w) := by
  have hcomp : (fun x : E ↦ f x y w) =
      (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd w) ∘ fun x ↦ WithLp.toLp 2 (x, y) := rfl
  rw [hcomp]
  have hlin : Differentiable ℝ (fun x : E ↦ WithLp.toLp 2 (x, y)) := by
    have heq : (fun x : E ↦ WithLp.toLp 2 (x, y)) =
        fun x ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm (x, 0) +
          WithLp.toLp 2 (0, y) := by
      ext x
      apply (WithLp.equiv 2 (E × F)).injective
      ext <;> simp
    rw [heq]
    exact (((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E F)).differentiable).add_const _
  exact ((hcd w).differentiable one_ne_zero).comp hlin

omit [CompleteSpace E] [CompleteSpace F] in
private lemma differentiable_snd_of_contDiff {f : E → F → M → ℝ}
    (hcd : ∀ w : M, ContDiff ℝ 1 (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd w))
    (x : E) (w : M) : Differentiable ℝ (fun y ↦ f x y w) := by
  have hcomp : (fun y : F ↦ f x y w) =
      (fun z : WithLp 2 (E × F) ↦ f z.fst z.snd w) ∘ fun y ↦ WithLp.toLp 2 (x, y) := rfl
  rw [hcomp]
  have hlin : Differentiable ℝ (fun y : F ↦ WithLp.toLp 2 (x, y)) := by
    have heq : (fun y : F ↦ WithLp.toLp 2 (x, y)) =
        fun y ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm (0, y) +
          WithLp.toLp 2 (x, 0) := by
      ext y
      apply (WithLp.equiv 2 (E × F)).injective
      ext <;> simp
    rw [heq]
    exact (((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E F)).differentiable).add_const _
  exact ((hcd w).differentiable one_ne_zero).comp hlin

private lemma continuous_saddleGrad [PseudoMetricSpace M] {L : ℝ} {f : E → F → M → ℝ}
    (hf : IsJointlySmoothSaddleGrad L f) (z : WithLp 2 (E × F)) :
    Continuous (fun w ↦ saddleGrad f z w) :=
  continuous_iff_continuousAt.mpr fun w₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ by
    by_cases hL : L = 0
    · refine ⟨1, one_pos, fun {w} _ ↦ ?_⟩
      rw [dist_eq_norm]
      exact (hf.2.2 z w w₀).trans_lt (by simpa [hL] using hε)
    · have hLpos : 0 < L := lt_of_le_of_ne hf.1 (Ne.symm hL)
      refine ⟨ε / L, div_pos hε hLpos, fun {w} hw ↦ ?_⟩
      rw [dist_eq_norm]
      calc ‖saddleGrad f z w - saddleGrad f z w₀‖ ≤ L * dist w w₀ := hf.2.2 z w w₀
        _ < L * (ε / L) := mul_lt_mul_of_pos_left hw hLpos
        _ = ε := mul_div_cancel₀ ε hLpos.ne'

/-- Pointwise strong monotonicity of `saddleGrad f · w` under Assumption 1. -/
theorem saddleGrad_strong_monotone {γ : ℝ} {f : E → F → M → ℝ}
    (hf : IsStronglyConvexConcave γ f) (w : M) (z₁ z₂ : WithLp 2 (E × F)) :
    γ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪saddleGrad f z₁ w - saddleGrad f z₂ w, z₁ - z₂⟫_ℝ := by
  have hx₁ : HasFDerivAt (fun x ↦ f x z₁.snd w)
      (innerSL ℝ (saddleGrad f z₁ w).fst) z₁.fst := by
    simpa [saddleGrad_fst] using
      hasGradientAt_iff_hasFDerivAt_innerSL.mp
        ((differentiable_fst_of_contDiff hf.1 z₁.snd w).differentiableAt.hasGradientAt)
  have hx₂ : HasFDerivAt (fun x ↦ f x z₂.snd w)
      (innerSL ℝ (saddleGrad f z₂ w).fst) z₂.fst := by
    simpa [saddleGrad_fst] using
      hasGradientAt_iff_hasFDerivAt_innerSL.mp
        ((differentiable_fst_of_contDiff hf.1 z₂.snd w).differentiableAt.hasGradientAt)
  have hy₁ : HasFDerivAt (fun y ↦ f z₁.fst y w)
      (innerSL ℝ (-(saddleGrad f z₁ w).snd)) z₁.snd := by
    simpa [saddleGrad_snd, neg_neg] using
      hasGradientAt_iff_hasFDerivAt_innerSL.mp
        ((differentiable_snd_of_contDiff hf.1 z₁.fst w).differentiableAt.hasGradientAt)
  have hy₂ : HasFDerivAt (fun y ↦ f z₂.fst y w)
      (innerSL ℝ (-(saddleGrad f z₂ w).snd)) z₂.snd := by
    simpa [saddleGrad_snd, neg_neg] using
      hasGradientAt_iff_hasFDerivAt_innerSL.mp
        ((differentiable_snd_of_contDiff hf.1 z₂.fst w).differentiableAt.hasGradientAt)
  have hc₁ := (hf.2.1 z₁.snd w).add_add_le_of_hasFDerivWithinAt
    (mem_univ z₁.fst) (mem_univ z₂.fst) hx₁.hasFDerivWithinAt
  have hc₂ := (hf.2.1 z₂.snd w).add_add_le_of_hasFDerivWithinAt
    (mem_univ z₂.fst) (mem_univ z₁.fst) hx₂.hasFDerivWithinAt
  have hd₁ := le_add_inner_sub_half_of_strongConcaveOn (hf.2.2 z₁.fst w)
    (mem_univ z₁.snd) (mem_univ z₂.snd) hy₁
  have hd₂ := le_add_inner_sub_half_of_strongConcaveOn (hf.2.2 z₂.fst w)
    (mem_univ z₂.snd) (mem_univ z₁.snd) hy₂
  simp only [innerSL_apply_apply] at hc₁ hc₂
  rw [norm_sub_rev z₂.fst z₁.fst] at hc₁
  rw [norm_sub_rev z₂.snd z₁.snd] at hd₁
  have hx_inner : ⟪(saddleGrad f z₁ w).fst - (saddleGrad f z₂ w).fst, z₁.fst - z₂.fst⟫_ℝ =
      -⟪(saddleGrad f z₁ w).fst, z₂.fst - z₁.fst⟫_ℝ -
        ⟪(saddleGrad f z₂ w).fst, z₁.fst - z₂.fst⟫_ℝ := by
    have hneg : z₂.fst - z₁.fst = -(z₁.fst - z₂.fst) := by abel
    rw [hneg, inner_neg_right, inner_sub_left]
    ring
  have hy_inner : ⟪(saddleGrad f z₁ w).snd - (saddleGrad f z₂ w).snd, z₁.snd - z₂.snd⟫_ℝ =
      ⟪-(saddleGrad f z₁ w).snd, z₂.snd - z₁.snd⟫_ℝ +
        ⟪-(saddleGrad f z₂ w).snd, z₁.snd - z₂.snd⟫_ℝ := by
    have hneg : z₂.snd - z₁.snd = -(z₁.snd - z₂.snd) := by abel
    rw [hneg, inner_neg_left, inner_neg_left, inner_neg_right, inner_sub_left]
    ring
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
  have hfst_z : (z₁ - z₂).fst = z₁.fst - z₂.fst := by simp
  have hsnd_z : (z₁ - z₂).snd = z₁.snd - z₂.snd := by simp
  have hfst_g : (saddleGrad f z₁ w - saddleGrad f z₂ w).ofLp.1 =
      (saddleGrad f z₁ w).fst - (saddleGrad f z₂ w).fst := by simp
  have hsnd_g : (saddleGrad f z₁ w - saddleGrad f z₂ w).ofLp.2 =
      (saddleGrad f z₁ w).snd - (saddleGrad f z₂ w).snd := by simp
  change γ * (‖(z₁ - z₂).fst‖ ^ 2 + ‖(z₁ - z₂).snd‖ ^ 2) ≤
    ⟪(saddleGrad f z₁ w - saddleGrad f z₂ w).ofLp.1, (z₁ - z₂).ofLp.1⟫_ℝ +
      ⟪(saddleGrad f z₁ w - saddleGrad f z₂ w).ofLp.2, (z₁ - z₂).ofLp.2⟫_ℝ
  have hfst_z' : (z₁ - z₂).ofLp.1 = z₁.fst - z₂.fst := hfst_z
  have hsnd_z' : (z₁ - z₂).ofLp.2 = z₁.snd - z₂.snd := hsnd_z
  rw [hfst_z, hsnd_z, hfst_g, hsnd_g, hfst_z', hsnd_z']
  linarith

/-- Under Assumption 2 (`Papers.arxiv_2212_02693.IsJointlySmoothSaddleGrad`) and a finite first
moment for
`μ`, `w ↦ saddleGrad f z w` is Bochner integrable against `μ`. -/
theorem integrable_saddleGrad [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [SecondCountableTopology M] {L : ℝ} {f : E → F → M → ℝ}
    (hf : IsJointlySmoothSaddleGrad L f) {μ : Measure M} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (z : WithLp 2 (E × F)) :
    Integrable (fun w ↦ saddleGrad f z w) μ := by
  rw [TauCeti.hasFiniteMoment_def] at hμ
  obtain ⟨w₀, hw₀⟩ := hμ
  have hint : Integrable (fun w ↦ dist w w₀) μ :=
    memLp_one_iff_integrable.1 (memLp_dist_iff_memLp_edist.2 hw₀)
  refine ((integrable_const ‖saddleGrad f z w₀‖).add (hint.const_mul L)).mono'
    (continuous_saddleGrad hf z).stronglyMeasurable.aestronglyMeasurable (.of_forall fun w ↦ ?_)
  calc ‖saddleGrad f z w‖ ≤ ‖saddleGrad f z w - saddleGrad f z w₀‖ + ‖saddleGrad f z w₀‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ L * dist w w₀ + ‖saddleGrad f z w₀‖ := by
      gcongr
      exact hf.2.2 z w w₀
    _ = ‖saddleGrad f z w₀‖ + L * dist w w₀ := add_comm _ _

/-- Differentiation under the integral sign for the primal expected objective
`x ↦ expectedObj f D z' x y`. -/
theorem hasFDerivAt_expectedObj_fst [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] {γ L : ℝ} {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M}
    (hf₁ : IsStronglyConvexConcave γ f) (hf₂ : IsJointlySmoothSaddleGrad L f)
    {z' : WithLp 2 (E × F)} [IsProbabilityMeasure (D z')]
    (hD_mom : TauCeti.HasFiniteMoment 1 (D z'))
    (hintf : ∀ (x : E) (y : F), Integrable (fun w ↦ f x y w) (D z')) (x₀ : E) (y : F) :
    HasFDerivAt (fun x ↦ expectedObj f D z' x y)
      (innerSL ℝ (decoupledGrad f D (WithLp.toLp 2 (x₀, y)) z').fst) x₀ := by
  let φ' : E → M → (E →L[ℝ] ℝ) :=
    fun x w ↦ innerSL ℝ (saddleGrad f (WithLp.toLp 2 (x, y)) w).fst
  rw [TauCeti.hasFiniteMoment_def] at hD_mom
  obtain ⟨w₀, hw₀⟩ := hD_mom
  have hdist_int : Integrable (fun w ↦ dist w w₀) (D z') :=
    memLp_one_iff_integrable.1 (memLp_dist_iff_memLp_edist.2 hw₀)
  have hφ'_meas : AEStronglyMeasurable (φ' x₀) (D z') := by
    have hcont : Continuous (φ' x₀) :=
      (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).continuous.comp
        ((WithLp.fstL 2 ℝ E F).continuous.comp
          (continuous_saddleGrad hf₂ (WithLp.toLp 2 (x₀, y))))
    exact hcont.stronglyMeasurable.aestronglyMeasurable
  have hbound : ∀ᵐ w ∂(D z'), ∀ x ∈ Metric.ball x₀ 1,
      ‖φ' x w‖ ≤ (L + ‖saddleGrad f (WithLp.toLp 2 (x₀, y)) w₀‖) + L * dist w w₀ := by
    refine Eventually.of_forall fun w x hx ↦ ?_
    have hinner_le : ‖φ' x w‖ ≤ ‖(saddleGrad f (WithLp.toLp 2 (x, y)) w).fst‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      simpa [φ'] using abs_real_inner_le_norm (saddleGrad f (WithLp.toLp 2 (x, y)) w).fst v
    have hdiff_z : WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x₀, y) = WithLp.toLp 2 (x - x₀, 0) := by
      apply (WithLp.equiv 2 (E × F)).injective
      ext <;> simp
    have hnorm_z : ‖WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x₀, y)‖ = ‖x - x₀‖ := by
      rw [hdiff_z, WithLp.norm_toLp_fst]
    have hnorm_x : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    calc ‖φ' x w‖ ≤ ‖(saddleGrad f (WithLp.toLp 2 (x, y)) w).fst‖ := hinner_le
      _ ≤ ‖saddleGrad f (WithLp.toLp 2 (x, y)) w‖ := WithLp.norm_fst_le E _
      _ ≤ ‖saddleGrad f (WithLp.toLp 2 (x, y)) w - saddleGrad f (WithLp.toLp 2 (x₀, y)) w‖ +
            ‖saddleGrad f (WithLp.toLp 2 (x₀, y)) w‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖saddleGrad f (WithLp.toLp 2 (x, y)) w - saddleGrad f (WithLp.toLp 2 (x₀, y)) w‖ +
            (‖saddleGrad f (WithLp.toLp 2 (x₀, y)) w - saddleGrad f (WithLp.toLp 2 (x₀, y)) w₀‖ +
              ‖saddleGrad f (WithLp.toLp 2 (x₀, y)) w₀‖) := by
          gcongr
          exact norm_le_norm_sub_add _ _
      _ ≤ L * ‖WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x₀, y)‖ +
            (L * dist w w₀ + ‖saddleGrad f (WithLp.toLp 2 (x₀, y)) w₀‖) := by
          gcongr
          · exact hf₂.2.1 _ _ w
          · exact hf₂.2.2 _ w w₀
      _ ≤ L * 1 + (L * dist w w₀ + ‖saddleGrad f (WithLp.toLp 2 (x₀, y)) w₀‖) := by
          rw [hnorm_z]
          gcongr
          exact hf₂.1
      _ = (L + ‖saddleGrad f (WithLp.toLp 2 (x₀, y)) w₀‖) + L * dist w w₀ := by ring
  have hderiv : ∀ᵐ w ∂(D z'), ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (fun x' ↦ f x' y w) (φ' x w) x :=
    Eventually.of_forall fun w x _ ↦ by
      simpa [φ', saddleGrad_fst] using hasGradientAt_iff_hasFDerivAt_innerSL.mp
        ((differentiable_fst_of_contDiff hf₁.1 y w).differentiableAt.hasGradientAt)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x ↦ (hintf x y).aestronglyMeasurable)
    (hintf x₀ y) hφ'_meas hbound
    ((integrable_const _).add (hdist_int.const_mul L)) hderiv
  have hint_g : Integrable (fun w ↦ (saddleGrad f (WithLp.toLp 2 (x₀, y)) w).fst) (D z') :=
    (WithLp.fstL 2 ℝ E F).integrable_comp (integrable_saddleGrad hf₂
      (TauCeti.hasFiniteMoment_def.mpr ⟨w₀, hw₀⟩) (WithLp.toLp 2 (x₀, y)))
  have heq : ∫ w, φ' x₀ w ∂(D z') =
      innerSL ℝ (decoupledGrad f D (WithLp.toLp 2 (x₀, y)) z').fst := by
    have hcomm : ∫ w, (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ))
          (saddleGrad f (WithLp.toLp 2 (x₀, y)) w).fst ∂(D z') =
        (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ))
          (∫ w, (saddleGrad f (WithLp.toLp 2 (x₀, y)) w).fst ∂(D z')) :=
      (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).integral_comp_comm hint_g
    change ∫ w, (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ))
          (saddleGrad f (WithLp.toLp 2 (x₀, y)) w).fst ∂(D z') = _
    rw [hcomm, ← decoupledGrad_fst (integrable_saddleGrad hf₂
      (TauCeti.hasFiniteMoment_def.mpr ⟨w₀, hw₀⟩) (WithLp.toLp 2 (x₀, y)))]
  exact heq ▸ hmain

/-- Differentiation under the integral sign for the dual expected objective
`y ↦ expectedObj f D z' x y`. -/
theorem hasFDerivAt_expectedObj_snd [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] {γ L : ℝ} {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M}
    (hf₁ : IsStronglyConvexConcave γ f) (hf₂ : IsJointlySmoothSaddleGrad L f)
    {z' : WithLp 2 (E × F)} [IsProbabilityMeasure (D z')]
    (hD_mom : TauCeti.HasFiniteMoment 1 (D z'))
    (hintf : ∀ (x : E) (y : F), Integrable (fun w ↦ f x y w) (D z')) (x : E) (y₀ : F) :
    HasFDerivAt (fun y ↦ expectedObj f D z' x y)
      (innerSL ℝ (-(decoupledGrad f D (WithLp.toLp 2 (x, y₀)) z').snd)) y₀ := by
  let ψ' : F → M → (F →L[ℝ] ℝ) :=
    fun y w ↦ innerSL ℝ (-(saddleGrad f (WithLp.toLp 2 (x, y)) w).snd)
  rw [TauCeti.hasFiniteMoment_def] at hD_mom
  obtain ⟨w₀, hw₀⟩ := hD_mom
  have hdist_int : Integrable (fun w ↦ dist w w₀) (D z') :=
    memLp_one_iff_integrable.1 (memLp_dist_iff_memLp_edist.2 hw₀)
  have hψ'_meas : AEStronglyMeasurable (ψ' y₀) (D z') := by
    have hcont : Continuous (ψ' y₀) :=
      (innerSL ℝ : F →L[ℝ] (F →L[ℝ] ℝ)).continuous.comp
        (((WithLp.sndL 2 ℝ E F).continuous.comp
          (continuous_saddleGrad hf₂ (WithLp.toLp 2 (x, y₀)))).neg)
    exact hcont.stronglyMeasurable.aestronglyMeasurable
  have hbound : ∀ᵐ w ∂(D z'), ∀ y ∈ Metric.ball y₀ 1,
      ‖ψ' y w‖ ≤ (L + ‖saddleGrad f (WithLp.toLp 2 (x, y₀)) w₀‖) + L * dist w w₀ := by
    refine Eventually.of_forall fun w y hy ↦ ?_
    have hinner_le : ‖ψ' y w‖ ≤ ‖(saddleGrad f (WithLp.toLp 2 (x, y)) w).snd‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      simpa [ψ', inner_neg_left, abs_neg] using
        abs_real_inner_le_norm (saddleGrad f (WithLp.toLp 2 (x, y)) w).snd v
    have hdiff_z : WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x, y₀) = WithLp.toLp 2 (0, y - y₀) := by
      apply (WithLp.equiv 2 (E × F)).injective
      ext <;> simp
    have hnorm_z : ‖WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x, y₀)‖ = ‖y - y₀‖ := by
      rw [hdiff_z, WithLp.norm_toLp_snd]
    have hnorm_y : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    calc ‖ψ' y w‖ ≤ ‖(saddleGrad f (WithLp.toLp 2 (x, y)) w).snd‖ := hinner_le
      _ ≤ ‖saddleGrad f (WithLp.toLp 2 (x, y)) w‖ := WithLp.norm_snd_le E _
      _ ≤ ‖saddleGrad f (WithLp.toLp 2 (x, y)) w - saddleGrad f (WithLp.toLp 2 (x, y₀)) w‖ +
            ‖saddleGrad f (WithLp.toLp 2 (x, y₀)) w‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖saddleGrad f (WithLp.toLp 2 (x, y)) w - saddleGrad f (WithLp.toLp 2 (x, y₀)) w‖ +
            (‖saddleGrad f (WithLp.toLp 2 (x, y₀)) w - saddleGrad f (WithLp.toLp 2 (x, y₀)) w₀‖ +
              ‖saddleGrad f (WithLp.toLp 2 (x, y₀)) w₀‖) := by
          gcongr
          exact norm_le_norm_sub_add _ _
      _ ≤ L * ‖WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x, y₀)‖ +
            (L * dist w w₀ + ‖saddleGrad f (WithLp.toLp 2 (x, y₀)) w₀‖) := by
          gcongr
          · exact hf₂.2.1 _ _ w
          · exact hf₂.2.2 _ w w₀
      _ ≤ L * 1 + (L * dist w w₀ + ‖saddleGrad f (WithLp.toLp 2 (x, y₀)) w₀‖) := by
          rw [hnorm_z]
          gcongr
          exact hf₂.1
      _ = (L + ‖saddleGrad f (WithLp.toLp 2 (x, y₀)) w₀‖) + L * dist w w₀ := by ring
  have hderiv : ∀ᵐ w ∂(D z'), ∀ y ∈ Metric.ball y₀ 1,
      HasFDerivAt (fun y' ↦ f x y' w) (ψ' y w) y :=
    Eventually.of_forall fun w y _ ↦ by
      simpa [ψ', saddleGrad_snd, neg_neg] using hasGradientAt_iff_hasFDerivAt_innerSL.mp
        ((differentiable_snd_of_contDiff hf₁.1 x w).differentiableAt.hasGradientAt)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds y₀ one_pos)
    (Eventually.of_forall fun y ↦ (hintf x y).aestronglyMeasurable)
    (hintf x y₀) hψ'_meas hbound
    ((integrable_const _).add (hdist_int.const_mul L)) hderiv
  have hint_g : Integrable (fun w ↦ (saddleGrad f (WithLp.toLp 2 (x, y₀)) w).snd) (D z') :=
    (WithLp.sndL 2 ℝ E F).integrable_comp (integrable_saddleGrad hf₂
      (TauCeti.hasFiniteMoment_def.mpr ⟨w₀, hw₀⟩) (WithLp.toLp 2 (x, y₀)))
  have heq : ∫ w, ψ' y₀ w ∂(D z') =
      innerSL ℝ (-(decoupledGrad f D (WithLp.toLp 2 (x, y₀)) z').snd) := by
    have hcomm : ∫ w, (innerSL ℝ : F →L[ℝ] (F →L[ℝ] ℝ))
          (-(saddleGrad f (WithLp.toLp 2 (x, y₀)) w).snd) ∂(D z') =
        (innerSL ℝ : F →L[ℝ] (F →L[ℝ] ℝ))
          (∫ w, -(saddleGrad f (WithLp.toLp 2 (x, y₀)) w).snd ∂(D z')) :=
      (innerSL ℝ : F →L[ℝ] (F →L[ℝ] ℝ)).integral_comp_comm hint_g.neg
    change ∫ w, (innerSL ℝ : F →L[ℝ] (F →L[ℝ] ℝ))
          (-(saddleGrad f (WithLp.toLp 2 (x, y₀)) w).snd) ∂(D z') = _
    rw [hcomm, integral_neg, ← decoupledGrad_snd (integrable_saddleGrad hf₂
      (TauCeti.hasFiniteMoment_def.mpr ⟨w₀, hw₀⟩) (WithLp.toLp 2 (x, y₀)))]
  exact heq ▸ hmain

/-- Under Assumptions 1–2 and `0 ≤ γ`, a point `z` is an equilibrium point if and only if it solves
the Stampacchia variational inequality `VI(saddleProdSet X Y, gradMap f D)`. -/
theorem isEquilibriumPoint_iff_isVariationalInequalitySol
    [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [SecondCountableTopology M] {γ L : ℝ} {X : Set E} {Y : Set F} {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (hf₁ : IsStronglyConvexConcave γ f) (hf₂ : IsJointlySmoothSaddleGrad L f)
    (hγ : 0 ≤ γ) (hprob : ∀ z, IsProbabilityMeasure (D z))
    (hD_mom : ∀ z, TauCeti.HasFiniteMoment 1 (D z))
    (hintf : ∀ (z' : WithLp 2 (E × F)) (x : E) (y : F), Integrable (fun w ↦ f x y w) (D z'))
    {zBar : WithLp 2 (E × F)} :
    IsEquilibriumPoint X Y f D zBar ↔
      GameTheory.IsVariationalInequalitySol (saddleProdSet X Y) (gradMap f D) zBar := by
  have := hprob zBar
  have hcont_x : ∀ y ∈ Y, ContinuousOn (fun x ↦ expectedObj f D zBar x y) X := fun y _ ↦
    continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun x ↦
      (hasFDerivAt_expectedObj_fst hf₁ hf₂ (hD_mom zBar) (hintf zBar) x.1 y).continuousAt.comp
        continuous_subtype_val.continuousAt)
  have hcont_y : ∀ x ∈ X, ContinuousOn (fun y ↦ expectedObj f D zBar x y) Y := fun x _ ↦
    continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun y ↦
      (hasFDerivAt_expectedObj_snd hf₁ hf₂ (hD_mom zBar) (hintf zBar) x y.1).continuousAt.comp
        continuous_subtype_val.continuousAt)
  have hstrong_x : ∀ y ∈ Y, StrongConvexOn X γ (fun x ↦ expectedObj f D zBar x y) := by
    intro y _
    exact Performative.strongConvexOn_integral hX_conv
      (fun w ↦ ⟨hX_conv, fun x _ x' _ a b ha hb hab ↦
        (hf₁.2.1 y w).2 (mem_univ x) (mem_univ x') ha hb hab⟩)
      fun x _ ↦ hintf zBar x y
  have hconv_x : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ expectedObj f D zBar x y) :=
    fun y hy ↦ (hstrong_x y hy).convexOn (fun _ ↦ by positivity)
  have hstrong_y : ∀ x ∈ X, StrongConvexOn Y γ (fun y ↦ -expectedObj f D zBar x y) := by
    intro x _
    have hsc := Performative.strongConvexOn_integral hY_conv
      (fun w ↦ ⟨hY_conv, fun y _ y' _ a b ha hb hab ↦
        (strongConcaveOn_iff_strongConvexOn_neg.mp (hf₁.2.2 x w)).2
          (mem_univ y) (mem_univ y') ha hb hab⟩)
      fun y _ ↦ (hintf zBar x y).neg
    convert hsc using 2 with y
    simp only [expectedObj_def, Pi.neg_apply, integral_neg]
  have hconc_y : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ expectedObj f D zBar x y) :=
    fun x hx ↦ (strongConcaveOn_iff_strongConvexOn_neg.mpr (hstrong_y x hx)).concaveOn
      (fun _ ↦ by positivity)
  rw [isEquilibriumPoint_iff_isSaddlePointOn hX_ne hX_comp hY_ne hY_comp
    hcont_x hconv_x hcont_y hconc_y, GameTheory.isVariationalInequalitySol_iff]
  have hto : WithLp.toLp 2 (zBar.fst, zBar.snd) = zBar := rfl
  have hdx := hasFDerivAt_expectedObj_fst hf₁ hf₂ (hD_mom zBar) (hintf zBar) zBar.fst zBar.snd
  have hdy := hasFDerivAt_expectedObj_snd hf₁ hf₂ (hD_mom zBar) (hintf zBar) zBar.fst zBar.snd
  rw [hto] at hdx hdy
  change _ ↔ zBar ∈ saddleProdSet X Y ∧
    ∀ u ∈ saddleProdSet X Y, 0 ≤ ⟪gradMap f D zBar, u - zBar⟫_ℝ
  refine and_congr_right fun hzmem ↦ ?_
  rcases hzmem with ⟨hx, hy⟩
  constructor
  · intro hsaddle u hu
    have hmin : IsMinOn (fun x ↦ expectedObj f D zBar x zBar.snd) X zBar.fst :=
      fun x hx' ↦ hsaddle x hx' zBar.snd hy
    have hmax : IsMaxOn (fun y ↦ expectedObj f D zBar zBar.fst y) Y zBar.snd :=
      fun y hy' ↦ hsaddle zBar.fst hx y hy'
    have hopt_x := Performative.isFirstOrderOptimalOn_of_isMinOn
      (g := fun _ ↦ (decoupledGrad f D zBar zBar).fst) hX_conv hx hmin hdx
    have hopt_y := inner_sub_nonpos_of_isMaxOn hY_conv hmax hy hdy
    have h1 : 0 ≤ ⟪(gradMap f D zBar).fst, u.fst - zBar.fst⟫_ℝ := hopt_x.2 u.fst hu.1
    have h2 : 0 ≤ ⟪(gradMap f D zBar).snd, u.snd - zBar.snd⟫_ℝ := by
      have hneg := hopt_y u.snd hu.2
      rwa [inner_neg_left, neg_nonpos] at hneg
    rw [WithLp.prod_inner_apply]
    exact add_nonneg h1 h2
  · intro hvi x hx' y hy'
    have hopt_x :
        Performative.IsFirstOrderOptimalOn X (fun _ ↦ (gradMap f D zBar).fst) zBar.fst := by
      refine ⟨hx, fun x₀ hx₀ ↦ ?_⟩
      have hvi_x := hvi (WithLp.toLp 2 (x₀, zBar.snd)) ⟨hx₀, hy⟩
      have hsub_x : WithLp.toLp 2 (x₀, zBar.snd) - zBar = WithLp.toLp 2 (x₀ - zBar.fst, 0) := by
        apply (WithLp.equiv 2 (E × F)).injective
        ext <;> simp
      rw [hsub_x, WithLp.prod_inner_apply] at hvi_x
      simp only [inner_zero_right, add_zero] at hvi_x
      exact hvi_x
    have hopt_y :
        Performative.IsFirstOrderOptimalOn Y (fun _ ↦ (gradMap f D zBar).snd) zBar.snd := by
      refine ⟨hy, fun y₀ hy₀ ↦ ?_⟩
      have hvi_y := hvi (WithLp.toLp 2 (zBar.fst, y₀)) ⟨hx, hy₀⟩
      have hsub_y : WithLp.toLp 2 (zBar.fst, y₀) - zBar = WithLp.toLp 2 (0, y₀ - zBar.snd) := by
        apply (WithLp.equiv 2 (E × F)).injective
        ext <;> simp
      rw [hsub_y, WithLp.prod_inner_apply] at hvi_y
      simp only [inner_zero_right, zero_add] at hvi_y
      exact hvi_y
    have hmin_x :=
      Performative.isMinOn_of_isFirstOrderOptimalOn hγ (hstrong_x zBar.snd hy) hdx hopt_x
    have hdy_neg : HasFDerivAt (fun y' ↦ -expectedObj f D zBar zBar.fst y')
        (innerSL ℝ (gradMap f D zBar).snd) zBar.snd := by
      convert hdy.neg using 1
      ext v
      simp [gradMap_def]
    have hmin_y :=
      Performative.isMinOn_of_isFirstOrderOptimalOn hγ (hstrong_y zBar.fst hx) hdy_neg hopt_y
    have hle_x : expectedObj f D zBar zBar.fst zBar.snd ≤ expectedObj f D zBar x zBar.snd :=
      isMinOn_iff.mp hmin_x x hx'
    have hle_y : -expectedObj f D zBar zBar.fst zBar.snd ≤ -expectedObj f D zBar zBar.fst y :=
      isMinOn_iff.mp hmin_y y hy'
    linarith

end GradientAndAssumptions

/-! ### Lemma 2.3: Gradient deviation, strong monotonicity, and Lipschitz continuity -/

section GradientCharacterization

variable {E F M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]

/-- **Lemma 2.3(1) (Gradient Deviation)**: for any fixed `zHat`, `z' ↦ decoupledGrad f D zHat z'`
is `ε * L`-Lipschitz continuous. -/
theorem decoupledGrad_lipschitz_dist {L ε : ℝ} {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M}
    (hf₂ : IsJointlySmoothSaddleGrad L f) (hD : Performative.IsEpsilonSensitive D ε)
    (hD_mom : ∀ z, TauCeti.HasFiniteMoment 1 (D z))
    (hprob : ∀ z, IsProbabilityMeasure (D z))
    (zHat z₁ z₂ : WithLp 2 (E × F)) :
    ‖decoupledGrad f D zHat z₁ - decoupledGrad f D zHat z₂‖ ≤ ε * L * ‖z₁ - z₂‖ := by
  have := hprob z₁
  have := hprob z₂
  have h := Performative.norm_integral_grad_sub_le_of_isEpsilonSensitive hD hf₂.1
    (fun w₁ w₂ ↦ hf₂.2.2 zHat w₁ w₂) measurable_edist
    (integrable_saddleGrad hf₂ (hD_mom z₁) zHat) (integrable_saddleGrad hf₂ (hD_mom z₂) zHat)
  simpa only [decoupledGrad_def, dist_eq_norm, mul_comm L ε] using h

/-- **Lemma 2.3(2) (Strong Monotonicity)**: under Assumptions 1–3, the coupled gradient map
`gradMap f D` is `(γ - ε * L)`-strongly monotone on `Set.univ`. -/
theorem isStronglyMonotoneOperatorOn_gradMap {γ L ε : ℝ} {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M}
    (hf₁ : IsStronglyConvexConcave γ f) (hf₂ : IsJointlySmoothSaddleGrad L f)
    (hD : Performative.IsEpsilonSensitive D ε)
    (hD_mom : ∀ z, TauCeti.HasFiniteMoment 1 (D z))
    (hprob : ∀ z, IsProbabilityMeasure (D z)) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ (γ - ε * L) (gradMap f D) := by
  intro z₁ _ z₂ _
  have := hprob z₂
  have hint₁ := integrable_saddleGrad hf₂ (hD_mom z₂) z₁
  have hint₂ := integrable_saddleGrad hf₂ (hD_mom z₂) z₂
  have hsplit : gradMap f D z₁ - gradMap f D z₂ =
      (decoupledGrad f D z₁ z₁ - decoupledGrad f D z₁ z₂) +
        (decoupledGrad f D z₁ z₂ - decoupledGrad f D z₂ z₂) := by
    rw [gradMap_def, gradMap_def]
    abel
  have hmono_pt : γ * ‖z₁ - z₂‖ ^ 2 ≤
      ⟪decoupledGrad f D z₁ z₂ - decoupledGrad f D z₂ z₂, z₁ - z₂⟫_ℝ := by
    have hcomm : ⟪decoupledGrad f D z₁ z₂ - decoupledGrad f D z₂ z₂, z₁ - z₂⟫_ℝ =
        ∫ w, ⟪saddleGrad f z₁ w - saddleGrad f z₂ w, z₁ - z₂⟫_ℝ ∂(D z₂) := by
      rw [real_inner_comm (z₁ - z₂), decoupledGrad_def, decoupledGrad_def,
        ← integral_sub hint₁ hint₂]
      change (innerSL ℝ (z₁ - z₂)) (∫ w, ((fun w ↦ saddleGrad f z₁ w) -
          fun w ↦ saddleGrad f z₂ w) w ∂(D z₂)) = _
      rw [← (innerSL ℝ (z₁ - z₂)).integral_comp_comm (hint₁.sub hint₂)]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [innerSL_apply_apply, Pi.sub_apply, real_inner_comm]
    rw [hcomm]
    have hint_in : Integrable (fun w ↦ ⟪saddleGrad f z₁ w - saddleGrad f z₂ w, z₁ - z₂⟫_ℝ)
        (D z₂) := by
      refine ((innerSL ℝ (z₁ - z₂)).integrable_comp (hint₁.sub hint₂)).congr
        (Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [innerSL_apply_apply, Pi.sub_apply, real_inner_comm]
    have hle := integral_mono (integrable_const (γ * ‖z₁ - z₂‖ ^ 2)) hint_in
      fun w ↦ saddleGrad_strong_monotone hf₁ w z₁ z₂
    simpa only [integral_const, probReal_univ, one_smul] using hle
  have hdev_in : -(ε * L * ‖z₁ - z₂‖ ^ 2) ≤
      ⟪decoupledGrad f D z₁ z₁ - decoupledGrad f D z₁ z₂, z₁ - z₂⟫_ℝ := by
    have hcs := abs_real_inner_le_norm (decoupledGrad f D z₁ z₁ - decoupledGrad f D z₁ z₂) (z₁ - z₂)
    have hdev := decoupledGrad_lipschitz_dist hf₂ hD hD_mom hprob z₁ z₁ z₂
    have hmul : ‖decoupledGrad f D z₁ z₁ - decoupledGrad f D z₁ z₂‖ * ‖z₁ - z₂‖ ≤
        ε * L * ‖z₁ - z₂‖ ^ 2 := by
      calc ‖decoupledGrad f D z₁ z₁ - decoupledGrad f D z₁ z₂‖ * ‖z₁ - z₂‖
          ≤ (ε * L * ‖z₁ - z₂‖) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hdev (norm_nonneg _)
        _ = ε * L * ‖z₁ - z₂‖ ^ 2 := by ring
    linarith [(abs_le.mp (hcs.trans hmul)).1]
  rw [hsplit, inner_add_left]
  linarith

/-- **Lemma 2.3(3) (Lipschitz Continuity)**: under Assumptions 2–3, the coupled gradient map
`gradMap f D` is `(L + ε * L)`-Lipschitz continuous on `WithLp 2 (E × F)`. -/
theorem gradMap_lipschitz {L ε : ℝ} {f : E → F → M → ℝ}
    {D : WithLp 2 (E × F) → Measure M}
    (hf₂ : IsJointlySmoothSaddleGrad L f) (hD : Performative.IsEpsilonSensitive D ε)
    (hD_mom : ∀ z, TauCeti.HasFiniteMoment 1 (D z))
    (hprob : ∀ z, IsProbabilityMeasure (D z))
    (z₁ z₂ : WithLp 2 (E × F)) :
    ‖gradMap f D z₁ - gradMap f D z₂‖ ≤ (L + ε * L) * ‖z₁ - z₂‖ := by
  have := hprob z₂
  have h1 := decoupledGrad_lipschitz_dist hf₂ hD hD_mom hprob z₁ z₁ z₂
  have h2 := Performative.norm_integral_sub_integral_le_of_pointwise
    (μ := D z₂) (g := fun z w ↦ saddleGrad f z w) (β := L)
    (fun w ↦ hf₂.2.1 z₁ z₂ w)
    (integrable_saddleGrad hf₂ (hD_mom z₂) z₁) (integrable_saddleGrad hf₂ (hD_mom z₂) z₂)
  change ‖gradMap f D z₁ - gradMap f D z₂‖ ≤ _
  have hsplit : gradMap f D z₁ - gradMap f D z₂ =
      (decoupledGrad f D z₁ z₁ - decoupledGrad f D z₁ z₂) +
        (decoupledGrad f D z₁ z₂ - decoupledGrad f D z₂ z₂) := by
    rw [gradMap_def, gradMap_def]
    abel
  rw [hsplit]
  calc ‖(decoupledGrad f D z₁ z₁ - decoupledGrad f D z₁ z₂) +
        (decoupledGrad f D z₁ z₂ - decoupledGrad f D z₂ z₂)‖
      ≤ ‖decoupledGrad f D z₁ z₁ - decoupledGrad f D z₁ z₂‖ +
          ‖decoupledGrad f D z₁ z₂ - decoupledGrad f D z₂ z₂‖ := norm_add_le _ _
    _ ≤ ε * L * ‖z₁ - z₂‖ + L * ‖z₁ - z₂‖ := add_le_add h1 h2
    _ = (L + ε * L) * ‖z₁ - z₂‖ := by ring

/-- On any nontrivial real inner product space, the strong monotonicity constant of an operator on
`Set.univ` never exceeds its global Lipschitz constant. -/
theorem strongMonotone_le_lipschitz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {μ M₀ : ℝ} {G : H → H}
    (hmono : GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ G)
    (hlip : ∀ z₁ z₂ : H, ‖G z₁ - G z₂‖ ≤ M₀ * ‖z₁ - z₂‖) :
    μ ≤ M₀ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hm := hmono v (mem_univ v) 0 (mem_univ 0)
  have hl := hlip v 0
  rw [sub_zero] at hm hl
  have hcs := real_inner_le_norm (G v - G 0) v
  have hmul : μ * ‖v‖ ^ 2 ≤ M₀ * ‖v‖ ^ 2 := by
    calc μ * ‖v‖ ^ 2 ≤ ⟪G v - G 0, v⟫_ℝ := hm
      _ ≤ ‖G v - G 0‖ * ‖v‖ := hcs
      _ ≤ (M₀ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg v)
      _ = M₀ * ‖v‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right hmul hpos

end GradientCharacterization

end Papers.arxiv_2212_02693
