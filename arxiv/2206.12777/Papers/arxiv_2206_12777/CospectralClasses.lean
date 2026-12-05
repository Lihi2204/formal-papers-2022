module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Jun Yuan, Shaowei Sun, Dijian Wang,
   "Hermitian adjacency matrices of mixed multigraphs", arXiv:2206.12777 (v1),
   https://arxiv.org/abs/2206.12777. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2206_12777.SwitchingCharacterization

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Converse, Switching Equivalence, Essential Vectors, and Cospectral Class Bounds

Converse of a mixed multigraph, switching equivalence, global cycle and fundamental-cycle
characterizations, essential vectors,
class counts $n_c(G), n_s(G)$, the Theorem 4.4 bound
$n_c(G) \le n_s(G) \le 6^k/2 + 2^{k-1}$, and the $C_3$ sharpness witness (`main.tex:587-741`),
adapted from Bo-Jun Yuan, Shaowei Sun, and Dijian Wang, *Hermitian adjacency matrices of mixed
multigraphs* (`arXiv:2206.12777v1`).

## Main declarations

* `MixedMultigraph.converse`, `converse_hermitianAdjMatrix`, `converse_areCospectral`,
  `converse_cycle_walkWeight`, `MixedMultigraphOn`, `MixedMultigraph.AreSwitchingEquiv`,
  `equivalence_areSwitchingEquiv`, `areSwitchingEquiv_iff_threeWay_or_converse_threeWay`.
* `areSwitchingEquiv_iff_forall_isCycle_walkWeight_eq_or_star`,
  `areSwitchingEquiv_iff_forall_fundamentalCycle`,
  `forall_isCycle_walkWeight_eq_iff_forall_fundamentalCycle`.
* `cospectralClassCount`, `switchingClassCount`, `essentialVector`, `AreConjugateEquiv`,
  `cospectralClassCount_le_bound`, `switchingClassCount_le_bound`,
  `cycleThreeGraph_cospectralClassCount_and_switchingClassCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12777

open Set
open scoped Graph Matrix

universe u v

private theorem sixthRootsSubgroup_coe_inj :
    Function.Injective (fun u : sixthRootsSubgroup ↦ ((u : ℂˣ) : ℂ)) :=
  fun _ _ h ↦ Subtype.ext (Units.ext h)

private theorem sixthRootsSubgroup_inv_coe_star (u : sixthRootsSubgroup) :
    (((u⁻¹ : sixthRootsSubgroup) : ℂˣ) : ℂ) = star ((u : ℂˣ) : ℂ) := by
  change ((u : ℂˣ)⁻¹ : ℂˣ).val = star ((u : ℂˣ) : ℂ)
  rw [Units.val_inv_eq_inv_val]
  exact inv_eq_star_of_mem_sixthRootsSet ((mem_sixthRootsSubgroup_iff).mp u.2)

namespace MixedMultigraph

section Converse

variable {α : Type u} {β : Type v}

/-- The converse $M^T$ of a mixed multigraph `M` (Definition 3.7), reversing
every directed arc while retaining the underlying multigraph and undirected edges. -/
def converse (M : MixedMultigraph α β) : MixedMultigraph α β where
  underlyingGraph := M.underlyingGraph
  isArc e u v := M.isArc e v u
  loopless := M.loopless
  isArc_isLink _ _ _ h := (M.isArc_isLink h).symm
  no_digon _ _ _ _ h₁ h₂ := M.no_digon h₂ h₁

@[simp, grind =] theorem converse_underlyingGraph (M : MixedMultigraph α β) :
    M.converse.underlyingGraph = M.underlyingGraph := (rfl)
@[simp, grind =] theorem converse_isArc (M : MixedMultigraph α β) (e : β) (u v : α) :
    M.converse.isArc e u v ↔ M.isArc e v u := Iff.rfl
theorem converse_vertexSet (M : MixedMultigraph α β) :
    M.converse.vertexSet = M.vertexSet := by simp [vertexSet_def]
theorem converse_edgeSet (M : MixedMultigraph α β) :
    M.converse.edgeSet = M.edgeSet := by simp [edgeSet_def]
@[simp] theorem converse_arcSet (M : MixedMultigraph α β) : M.converse.arcSet = M.arcSet := by
  ext e; simp only [mem_arcSet_iff, converse_isArc]
  exact ⟨fun ⟨u, v, h⟩ ↦ ⟨v, u, h⟩, fun ⟨u, v, h⟩ ↦ ⟨v, u, h⟩⟩
@[simp, grind =] theorem converse_isUndir (M : MixedMultigraph α β) (e : β) (u v : α) :
    M.converse.isUndir e u v ↔ M.isUndir e u v := by simp [isUndir_def]
@[simp] theorem converse_converse (M : MixedMultigraph α β) : M.converse.converse = M :=
  ext_of_underlyingGraph_eq (rfl) fun _ _ _ ↦ Iff.rfl
@[simp] theorem converse_undirEdgeCount (M : MixedMultigraph α β) (u v : α) :
    M.converse.undirEdgeCount u v = M.undirEdgeCount u v := by simp [undirEdgeCount_def]
@[simp] theorem converse_arcCount (M : MixedMultigraph α β) (u v : α) :
    M.converse.arcCount u v = M.arcCount v u := by simp [arcCount_def]

@[simp, grind =] theorem converse_edgeWeight (M : MixedMultigraph α β) (e : β) (u v : α) :
    M.converse.edgeWeight e u v = star (M.edgeWeight e u v) := by
  by_cases hlink : M.underlyingGraph.IsLink e u v
  · rcases M.isLink_trichotomy hlink with hu | hf | hb
    · rw [M.converse.edgeWeight_of_isUndir ((M.converse_isUndir e u v).mpr hu),
        M.edgeWeight_of_isUndir hu, star_one]
    · rw [M.converse.edgeWeight_of_isArc_rev ((M.converse_isArc e v u).mpr hf),
        M.edgeWeight_of_isArc hf]
    · rw [M.converse.edgeWeight_of_isArc ((M.converse_isArc e u v).mpr hb),
        M.edgeWeight_of_isArc_rev hb, star_star]
  · rw [M.converse.edgeWeight_of_not_isLink (by simpa using hlink),
      M.edgeWeight_of_not_isLink hlink, star_zero]

theorem converse_edgeWeight_eq_rev (M : MixedMultigraph α β) (e : β) (u v : α) :
    M.converse.edgeWeight e u v = M.edgeWeight e v u := by
  rw [converse_edgeWeight, M.edgeWeight_symm e u v]

/-- Taking the converse conjugates every walk weight. -/
theorem converse_walkWeight (M : MixedMultigraph α β) {u v : α}
    (p : M.underlyingGraph.Walk u v) :
    M.converse.walkWeight (p.mapLe M.converse_underlyingGraph.symm.le) =
      star (M.walkWeight p) := by
  induction p with
  | nil => simp
  | cons _ _ _ ih =>
    rw [Graph.Walk.mapLe_cons, walkWeight_cons, walkWeight_cons, ih, converse_edgeWeight,
      star_mul, mul_comm]

/-- Proposition 3.8: Corresponding mixed cycles in `M` and `M.converse`
have complex-conjugate weights. -/
theorem converse_cycle_walkWeight (M : MixedMultigraph α β) {v : α}
    (c : M.underlyingGraph.Walk v v) (_hc : c.IsCycle) :
    M.walkWeight c =
      star (M.converse.walkWeight (c.mapLe M.converse_underlyingGraph.symm.le)) := by
  rw [converse_walkWeight, star_star]

/-- Entrywise identity $N(M^T)_{uv} = \overline{N(M)_{uv}}$. -/
theorem converse_hermitianAdjMatrix (M : MixedMultigraph α β) (u v : M.vertexSet) :
    M.converse.hermitianAdjMatrix
        ⟨u.1, M.converse_vertexSet.symm ▸ u.2⟩ ⟨v.1, M.converse_vertexSet.symm ▸ v.2⟩ =
      star (M.hermitianAdjMatrix u v) := by
  simp only [hermitianAdjMatrix_apply, converse_undirEdgeCount, converse_arcCount,
    star_add, star_mul, star_natCast, star_star]; ring

/-- Matrix identity $N(M^T) = N(M)^T$ up to vertex-set transport between `M` and `M^T`. -/
theorem converse_hermitianAdjMatrix_eq_transpose (M : MixedMultigraph α β) :
    Matrix.reindex (vertexEquivOfUnderlyingGraphEq M.converse_underlyingGraph)
        (vertexEquivOfUnderlyingGraphEq M.converse_underlyingGraph)
        M.converse.hermitianAdjMatrix = (M.hermitianAdjMatrix)ᵀ := by
  ext u v
  have hre (x : M.vertexSet) :
      (vertexEquivOfUnderlyingGraphEq M.converse_underlyingGraph).symm x =
        ⟨x.1, M.converse_vertexSet.symm ▸ x.2⟩ :=
    Subtype.ext (vertexEquivOfUnderlyingGraphEq_symm_val _ x)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hre, hre,
    converse_hermitianAdjMatrix, Matrix.transpose_apply]
  exact M.isHermitian_hermitianAdjMatrix.apply v u

/-- Finite vertex set is preserved by taking the converse. -/
scoped instance instFiniteConverseVertexSet (M : MixedMultigraph α β) [Finite M.vertexSet] :
    Finite M.converse.vertexSet :=
  M.converse_vertexSet ▸ ‹Finite M.vertexSet›

/-- Every finite-vertex mixed multigraph is cospectral with its converse. -/
theorem converse_areCospectral (M : MixedMultigraph α β) [Finite M.vertexSet] :
    M.AreCospectral M.converse := by
  let _ := Fintype.ofFinite M.vertexSet; let _ := Classical.decEq M.vertexSet
  let _ := Fintype.ofFinite M.converse.vertexSet; let _ := Classical.decEq M.converse.vertexSet
  rw [areCospectral_iff_charpoly_eq, M.charpoly_eq_matrix_charpoly,
    M.converse.charpoly_eq_matrix_charpoly,
    (Matrix.charpoly_transpose M.hermitianAdjMatrix).symm,
    ← converse_hermitianAdjMatrix_eq_transpose, Matrix.charpoly_reindex]

end Converse

end MixedMultigraph

section SwitchingEquivalence

variable {α : Type u} {β : Type v}

/-- The set $\mathscr{M}(G)$ of all mixed multigraphs with underlying multigraph `G`. -/
abbrev MixedMultigraphOn (G : Graph α β) : Type (max u v) :=
  {M : MixedMultigraph α β // M.underlyingGraph = G}

/-- The converse of a mixed orientation in $\mathscr{M}(G)$ stays in $\mathscr{M}(G)$. -/
def MixedMultigraphOn.converse {G : Graph α β} (M : MixedMultigraphOn G) : MixedMultigraphOn G :=
  ⟨M.1.converse, M.1.converse_underlyingGraph.trans M.2⟩
@[simp] theorem MixedMultigraphOn.coe_converse {G : Graph α β} (M : MixedMultigraphOn G) :
    M.converse.1 = M.1.converse := (rfl)

instance instFiniteMixedMultigraphOn (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    Finite (MixedMultigraphOn G) := by
  let f : MixedMultigraphOn G → (E(G) × V(G) × V(G) → Prop) :=
    fun M p ↦ M.1.isArc p.1.1 p.2.1.1 p.2.2.1
  refine Finite.of_injective f fun M₁ M₂ hf ↦ Subtype.ext ?_
  refine MixedMultigraph.ext_of_underlyingGraph_eq (M₁.2.trans M₂.2.symm) fun e u v ↦ ?_
  have hr {A B : MixedMultigraphOn G} (hAB : ∀ p, f A p = f B p) (ha : A.1.isArc e u v) :
      B.1.isArc e u v := by
    have hl : G.IsLink e u v := A.2 ▸ A.1.isArc_isLink ha
    have heq : A.1.isArc e u v = B.1.isArc e u v :=
      hAB (⟨e, hl.edge_mem⟩, ⟨u, hl.left_mem⟩, ⟨v, hl.right_mem⟩)
    exact heq ▸ ha
  exact ⟨hr (congrFun hf), hr fun p ↦ (congrFun hf p).symm⟩

namespace MixedMultigraph

/-- Single generator step for switching equivalence: three-way switching or converse. -/
def SwitchingStep (M' M'' : MixedMultigraph α β) : Prop :=
  M'.AreThreeWaySwitching M'' ∨ M'' = M'.converse
theorem switchingStep_def (M' M'' : MixedMultigraph α β) :
    M'.SwitchingStep M'' ↔ M'.AreThreeWaySwitching M'' ∨ M'' = M'.converse := Iff.rfl

/-- Switching equivalence (Definition 3.9): equivalence relation generated by
three-way switchings and taking the converse. -/
def AreSwitchingEquiv (M' M'' : MixedMultigraph α β) : Prop := Relation.EqvGen SwitchingStep M' M''
theorem areSwitchingEquiv_def (M' M'' : MixedMultigraph α β) :
    M'.AreSwitchingEquiv M'' ↔ Relation.EqvGen SwitchingStep M' M'' := Iff.rfl

/-- Three-way switching commutes with taking the converse (by conjugating vertex weights). -/
theorem AreThreeWaySwitching.converse {M' M'' : MixedMultigraph α β}
    (h : M'.AreThreeWaySwitching M'') : M'.converse.AreThreeWaySwitching M''.converse := by
  rcases (areThreeWaySwitching_def _ _).mp h with ⟨hg, f, hf⟩
  refine (areThreeWaySwitching_def _ _).mpr ⟨hg, fun x ↦ (f x)⁻¹, fun e u v he ↦ ?_⟩
  have h1 := congrArg star (hf (M'.converse_underlyingGraph ▸ he))
  rw [star_mul, star_mul, ← converse_edgeWeight, ← converse_edgeWeight] at h1
  rw [sixthRootsSubgroup_inv_coe_star, sixthRootsSubgroup_inv_coe_star, ← star_inv₀]
  linear_combination h1

theorem areThreeWaySwitching_converse_comm (M' M'' : MixedMultigraph α β) :
    M'.converse.AreThreeWaySwitching M'' ↔ M'.AreThreeWaySwitching M''.converse :=
  ⟨fun h ↦ by simpa [converse_converse] using h.converse,
   fun h ↦ by simpa [converse_converse] using h.converse⟩

/-- Matrix commutation identity $D \overline{A} D^{-1} = \overline{D^{-1} A D}$ underlying
Theorem 3.10. -/
theorem switchingDiag_converse_conj (M : MixedMultigraph α β) [DecidableEq M.vertexSet]
    [Fintype M.vertexSet] (f : α → sixthRootsSubgroup) (A : Matrix M.vertexSet M.vertexSet ℂ) :
    (M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ) * A.map star *
        (M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ)⁻¹ =
      ((M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ)⁻¹ * A *
        (M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ)).map star := by
  have hinv : (M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ)⁻¹ =
      Matrix.diagonal (fun x : M.vertexSet ↦ ((f x.1 : ℂˣ) : ℂ)⁻¹) := by
    ext i j; rw [switchingDiag_inv_apply, Matrix.diagonal_apply]
  have hdiag : (M.switchingDiag f : Matrix M.vertexSet M.vertexSet ℂ) =
      Matrix.diagonal (fun x : M.vertexSet ↦ ((f x.1 : ℂˣ) : ℂ)) := by
    ext i j; rw [switchingDiag_apply, Matrix.diagonal_apply]
  have hsu (u : M.vertexSet) : star ((f u.1 : ℂˣ) : ℂ)⁻¹ = ((f u.1 : ℂˣ) : ℂ) := by
    rw [inv_eq_star_of_mem_sixthRootsSet ((mem_sixthRootsSubgroup_iff).mp (f u.1).2), star_star]
  have hsv (v : M.vertexSet) : star ((f v.1 : ℂˣ) : ℂ) = ((f v.1 : ℂˣ) : ℂ)⁻¹ :=
    (inv_eq_star_of_mem_sixthRootsSet ((mem_sixthRootsSubgroup_iff).mp (f v.1).2)).symm
  ext u v; rw [Matrix.map_apply, hinv, hdiag, Matrix.mul_assoc, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.map_apply, star_mul, star_mul, hsu u, hsv v]; ring

/-- Remark 3.11: Any sequence of three-way switchings and converses
reduces to a single three-way switching from `M'` or from `M'.converse`. -/
theorem areSwitchingEquiv_iff_threeWay_or_converse_threeWay {M' M'' : MixedMultigraph α β} :
    M'.AreSwitchingEquiv M'' ↔
      M'.AreThreeWaySwitching M'' ∨ M'.converse.AreThreeWaySwitching M'' := by
  let R (A B : MixedMultigraph α β) :=
    A.AreThreeWaySwitching B ∨ A.converse.AreThreeWaySwitching B
  have hR_symm : ∀ {A B}, R A B → R B A := fun {A B} h ↦
    h.elim (fun h ↦ Or.inl h.symm)
      fun h ↦ Or.inr ((areThreeWaySwitching_converse_comm A B).mp h).symm
  have hR_trans : ∀ {A B C}, R A B → R B C → R A C := by
    rintro A B C (h | h) (h' | h')
    exacts [Or.inl (h.trans h'), Or.inr (h.converse.trans h'), Or.inr (h.trans h'),
      Or.inl (((areThreeWaySwitching_converse_comm A B).mp h).trans h')]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ hs => rcases hs with h3 | rfl <;> [exact Or.inl h3; exact Or.inr (.refl _)]
    | refl _ => exact Or.inl (.refl _)
    | symm _ _ _ ih => exact hR_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact hR_trans ih₁ ih₂
  · rcases h with h | h
    · exact Relation.EqvGen.rel _ _ (Or.inl h)
    · exact Relation.EqvGen.trans _ M'.converse _
        (Relation.EqvGen.rel _ _ (Or.inr rfl)) (Relation.EqvGen.rel _ _ (Or.inl h))

theorem AreSwitchingEquiv.refl (M : MixedMultigraph α β) : M.AreSwitchingEquiv M :=
  Relation.EqvGen.refl M
theorem AreSwitchingEquiv.symm {M' M'' : MixedMultigraph α β}
    (h : M'.AreSwitchingEquiv M'') : M''.AreSwitchingEquiv M' := Relation.EqvGen.symm _ _ h
theorem AreSwitchingEquiv.trans {M₁ M₂ M₃ : MixedMultigraph α β}
    (h₁₂ : M₁.AreSwitchingEquiv M₂) (h₂₃ : M₂.AreSwitchingEquiv M₃) :
    M₁.AreSwitchingEquiv M₃ := Relation.EqvGen.trans _ _ _ h₁₂ h₂₃
theorem AreSwitchingEquiv.underlyingGraph_eq {M' M'' : MixedMultigraph α β}
    (h : M'.AreSwitchingEquiv M'') : M'.underlyingGraph = M''.underlyingGraph :=
  (areSwitchingEquiv_iff_threeWay_or_converse_threeWay.mp h).elim
    (fun h1 ↦ h1.underlyingGraph_eq)
    fun h2 ↦ M'.converse_underlyingGraph.symm.trans h2.underlyingGraph_eq

/-- Switching equivalent finite-vertex mixed multigraphs are cospectral. -/
theorem AreSwitchingEquiv.areCospectral {M' M'' : MixedMultigraph α β}
    [Finite M'.vertexSet] [Finite M''.vertexSet] (h : M'.AreSwitchingEquiv M'') :
    M'.AreCospectral M'' :=
  (areSwitchingEquiv_iff_threeWay_or_converse_threeWay.mp h).elim
    (fun h3 ↦ h3.areCospectral) fun hc ↦ M'.converse_areCospectral.trans hc.areCospectral

end MixedMultigraph

/-- Theorem 3.10: Switching equivalence forms an equivalence relation on
$\mathscr{M}(G)$. -/
theorem equivalence_areSwitchingEquiv (G : Graph α β) :
    Equivalence (fun M' M'' : MixedMultigraphOn G ↦ M'.1.AreSwitchingEquiv M''.1) :=
  ⟨fun M ↦ .refl M.1, fun h ↦ h.symm, fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

end SwitchingEquivalence

namespace MixedMultigraph

section CycleCharacterizations

variable {α : Type u} {β : Type v}

private theorem walkWeight_converse_mapLe {M' M'' : MixedMultigraph α β}
    (hg : M'.underlyingGraph = M''.underlyingGraph) {v : α} (c : M'.underlyingGraph.Walk v v) :
    M''.converse.walkWeight (c.mapLe (hg.trans M''.converse_underlyingGraph.symm).le) =
      star (M''.walkWeight (c.mapLe hg.le)) := by
  rw [← Graph.Walk.mapLe_mapLe (hGH := hg.le) (hHK := M''.converse_underlyingGraph.symm.le),
    converse_walkWeight]

/-- Theorem 3.12 (`\label{mai}`, general multigraph case): Two mixed multigraphs with the same
underlying graph are switching equivalent iff all corresponding mixed cycles have globally equal
weights or globally conjugate weights. -/
theorem areSwitchingEquiv_iff_forall_isCycle_walkWeight_eq_or_star
    {M' M'' : MixedMultigraph α β} (hg : M'.underlyingGraph = M''.underlyingGraph) :
    M'.AreSwitchingEquiv M'' ↔
      (∀ ⦃v : α⦄ (c : M'.underlyingGraph.Walk v v), c.IsCycle →
        M'.walkWeight c = M''.walkWeight (c.mapLe hg.le)) ∨
      (∀ ⦃v : α⦄ (c : M'.underlyingGraph.Walk v v), c.IsCycle →
        M'.walkWeight c = star (M''.walkWeight (c.mapLe hg.le))) := by
  rw [areSwitchingEquiv_iff_threeWay_or_converse_threeWay, areThreeWaySwitching_converse_comm,
    areThreeWaySwitching_iff_forall_isCycle_walkWeight_eq hg,
    areThreeWaySwitching_iff_forall_isCycle_walkWeight_eq
      (hg.trans M''.converse_underlyingGraph.symm)]
  simp_rw [walkWeight_converse_mapLe hg]

/-- Theorem 3.12 (`\label{mai}`, connected case): Connected characterization of switching
equivalence via global equality or global conjugation of cycle weights. -/
theorem areSwitchingEquiv_iff_forall_isCycle_walkWeight_eq_or_star_of_connected
    {M' M'' : MixedMultigraph α β} (hg : M'.underlyingGraph = M''.underlyingGraph)
    (hconn : M'.underlyingGraph.Connected) :
    M'.AreSwitchingEquiv M'' ↔
      (∀ ⦃v : α⦄ (c : M'.underlyingGraph.Walk v v), c.IsCycle →
        M'.walkWeight c = M''.walkWeight (c.mapLe hg.le)) ∨
      (∀ ⦃v : α⦄ (c : M'.underlyingGraph.Walk v v), c.IsCycle →
        M'.walkWeight c = star (M''.walkWeight (c.mapLe hg.le))) := by
  rw [areSwitchingEquiv_iff_threeWay_or_converse_threeWay, areThreeWaySwitching_converse_comm,
    areThreeWaySwitching_iff_forall_isCycle_walkWeight_eq_of_connected hg hconn,
    areThreeWaySwitching_iff_forall_isCycle_walkWeight_eq_of_connected
      (hg.trans M''.converse_underlyingGraph.symm) hconn]
  simp_rw [walkWeight_converse_mapLe hg]

/-- Theorem 4.1: Two connected mixed multigraphs with the same underlying
graph are switching equivalent iff all corresponding fundamental cycles `C_T(e)` have globally
equal weights or globally conjugate weights. -/
theorem areSwitchingEquiv_iff_forall_fundamentalCycle
    {M' M'' : MixedMultigraph α β} (hg : M'.underlyingGraph = M''.underlyingGraph)
    {T : Graph α β} (hT : T.IsSpanningTree M'.underlyingGraph) :
    M'.AreSwitchingEquiv M'' ↔
      (∀ ⦃e : β⦄ (he : e ∈ E(M'.underlyingGraph) \ E(T)),
        M'.walkWeight (fundamentalCycle hT he) =
          M''.walkWeight ((fundamentalCycle hT he).mapLe hg.le)) ∨
      (∀ ⦃e : β⦄ (he : e ∈ E(M'.underlyingGraph) \ E(T)),
        M'.walkWeight (fundamentalCycle hT he) =
          star (M''.walkWeight ((fundamentalCycle hT he).mapLe hg.le))) := by
  rw [areSwitchingEquiv_iff_threeWay_or_converse_threeWay, areThreeWaySwitching_converse_comm,
    areThreeWaySwitching_iff_forall_fundamentalCycle hg hT,
    areThreeWaySwitching_iff_forall_fundamentalCycle
      (hg.trans M''.converse_underlyingGraph.symm) hT]
  simp_rw [walkWeight_converse_mapLe hg]

/-- Remark 4.3 (`\label{Remarkend}`, equality branch): Global equality of cycle weights holds on
all cycles iff it holds on all fundamental cycles in `B_T(G)`. -/
theorem forall_isCycle_walkWeight_eq_iff_forall_fundamentalCycle
    {M' M'' : MixedMultigraph α β} (hg : M'.underlyingGraph = M''.underlyingGraph)
    {T : Graph α β} (hT : T.IsSpanningTree M'.underlyingGraph) :
    (∀ ⦃v : α⦄ (c : M'.underlyingGraph.Walk v v), c.IsCycle →
        M'.walkWeight c = M''.walkWeight (c.mapLe hg.le)) ↔
      (∀ ⦃e : β⦄ (he : e ∈ E(M'.underlyingGraph) \ E(T)),
        M'.walkWeight (fundamentalCycle hT he) =
          M''.walkWeight ((fundamentalCycle hT he).mapLe hg.le)) := by
  rw [← areThreeWaySwitching_iff_forall_isCycle_walkWeight_eq_of_connected hg hT.connected,
    ← areThreeWaySwitching_iff_forall_fundamentalCycle hg hT]

/-- Remark 4.3 (`\label{Remarkend}`, conjugation branch): Global conjugation of cycle weights
holds on all cycles iff it holds on all fundamental cycles in `B_T(G)`. -/
theorem forall_isCycle_walkWeight_eq_star_iff_forall_fundamentalCycle
    {M' M'' : MixedMultigraph α β} (hg : M'.underlyingGraph = M''.underlyingGraph)
    {T : Graph α β} (hT : T.IsSpanningTree M'.underlyingGraph) :
    (∀ ⦃v : α⦄ (c : M'.underlyingGraph.Walk v v), c.IsCycle →
        M'.walkWeight c = star (M''.walkWeight (c.mapLe hg.le))) ↔
      (∀ ⦃e : β⦄ (he : e ∈ E(M'.underlyingGraph) \ E(T)),
        M'.walkWeight (fundamentalCycle hT he) =
          star (M''.walkWeight ((fundamentalCycle hT he).mapLe hg.le))) := by
  have h := forall_isCycle_walkWeight_eq_iff_forall_fundamentalCycle
    (hg.trans M''.converse_underlyingGraph.symm) hT
  simp_rw [walkWeight_converse_mapLe hg] at h; exact h

end CycleCharacterizations

end MixedMultigraph

section ClassCountsAndBound

variable {α : Type u} {β : Type v}

private theorem finite_vertexSet_of_mem {G : Graph α β} [Finite V(G)]
    (M : MixedMultigraphOn G) : Finite M.1.vertexSet := by
  rw [M.1.vertexSet_def, M.2]; infer_instance

/-- Setoid of cospectrality on $\mathscr{M}(G)$ for a finite-vertex multigraph `G`. -/
def cospectralSetoid (G : Graph α β) [Finite V(G)] : Setoid (MixedMultigraphOn G) where
  r M₁ M₂ := @MixedMultigraph.AreCospectral _ _ _ _ M₁.1 M₂.1
    (finite_vertexSet_of_mem M₁) (finite_vertexSet_of_mem M₂)
  iseqv :=
    ⟨fun M ↦ @MixedMultigraph.AreCospectral.refl _ _ M.1 (finite_vertexSet_of_mem M),
     fun {M₁ M₂} h ↦ @MixedMultigraph.AreCospectral.symm _ _ _ _ M₁.1 M₂.1
       (finite_vertexSet_of_mem M₁) (finite_vertexSet_of_mem M₂) h,
     fun {M₁ M₂ M₃} h₁₂ h₂₃ ↦ @MixedMultigraph.AreCospectral.trans _ _ _ _ _ _ M₁.1 M₂.1 M₃.1
       (finite_vertexSet_of_mem M₁) (finite_vertexSet_of_mem M₂) (finite_vertexSet_of_mem M₃)
       h₁₂ h₂₃⟩

theorem cospectralSetoid_r_iff {G : Graph α β} [Finite V(G)] (M₁ M₂ : MixedMultigraphOn G)
    [Finite M₁.1.vertexSet] [Finite M₂.1.vertexSet] :
    (cospectralSetoid G).r M₁ M₂ ↔ M₁.1.AreCospectral M₂.1 := by
  change @MixedMultigraph.AreCospectral _ _ _ _ M₁.1 M₂.1
    (finite_vertexSet_of_mem M₁) (finite_vertexSet_of_mem M₂) ↔ M₁.1.AreCospectral M₂.1
  rw [Subsingleton.elim (finite_vertexSet_of_mem M₁) ‹_›,
    Subsingleton.elim (finite_vertexSet_of_mem M₂) ‹_›]

/-- Setoid of switching equivalence on $\mathscr{M}(G)$. -/
def switchingSetoid (G : Graph α β) : Setoid (MixedMultigraphOn G) where
  r M₁ M₂ := M₁.1.AreSwitchingEquiv M₂.1; iseqv := equivalence_areSwitchingEquiv G
theorem switchingSetoid_r_iff {G : Graph α β} (M₁ M₂ : MixedMultigraphOn G) :
    (switchingSetoid G).r M₁ M₂ ↔ M₁.1.AreSwitchingEquiv M₂.1 := Iff.rfl

/-- The number $n_c(G)$ of cospectral equivalence classes in $\mathscr{M}(G)$. -/
noncomputable def cospectralClassCount (G : Graph α β) [Finite V(G)] : ℕ :=
  Nat.card (Quotient (cospectralSetoid G))
/-- The number $n_s(G)$ of switching equivalence classes in $\mathscr{M}(G)$. -/
noncomputable def switchingClassCount (G : Graph α β) : ℕ :=
  Nat.card (Quotient (switchingSetoid G))
theorem cospectralClassCount_eq_natCard (G : Graph α β) [Finite V(G)] :
    cospectralClassCount G = Nat.card (Quotient (cospectralSetoid G)) := (rfl)
theorem switchingClassCount_eq_natCard (G : Graph α β) :
    switchingClassCount G = Nat.card (Quotient (switchingSetoid G)) := (rfl)

/-- Every switching equivalence class is contained in a single cospectral class ($n_c \le n_s$). -/
theorem cospectralClassCount_le_switchingClassCount (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    cospectralClassCount G ≤ switchingClassCount G := by
  let q : Quotient (switchingSetoid G) → Quotient (cospectralSetoid G) :=
    Quotient.lift (fun M ↦ ⟦M⟧) fun M₁ M₂ h ↦ Quotient.sound
      (@MixedMultigraph.AreSwitchingEquiv.areCospectral _ _ M₁.1 M₂.1
        (finite_vertexSet_of_mem M₁) (finite_vertexSet_of_mem M₂) h)
  refine Nat.card_le_card_of_surjective q fun x ↦ ?_
  obtain ⟨M, rfl⟩ := Quotient.exists_rep x; exact ⟨⟦M⟧, rfl⟩

/-- The essential vector $\mathfrak{s}(M)$ of `M : MixedMultigraphOn G` with respect to a
spanning tree `T`, recording the fundamental-cycle weights in $\mathfrak{W}$. -/
noncomputable def essentialVector {G T : Graph α β} (hT : T.IsSpanningTree G)
    (M : MixedMultigraphOn G) : (E(G) \ E(T) : Set β) → sixthRootsSubgroup :=
  fun e ↦
    let w := M.1.walkWeight ((fundamentalCycle hT e.2).mapLe M.2.symm.le)
    ⟨Units.mk0 w (M.1.walkWeight_ne_zero _),
      (mem_sixthRootsSubgroup_iff).mpr (M.1.walkWeight_mem_sixthRootsSet _)⟩

@[simp] theorem coe_essentialVector_apply {G T : Graph α β} (hT : T.IsSpanningTree G)
    (M : MixedMultigraphOn G) (e : (E(G) \ E(T) : Set β)) :
    ((essentialVector hT M e : ℂˣ) : ℂ) =
      M.1.walkWeight ((fundamentalCycle hT e.2).mapLe M.2.symm.le) := (rfl)

/-- The set $\mathcal{S}(G)$ of essential vectors of all mixed orientations in $\mathscr{M}(G)$. -/
noncomputable def essentialVectorSet {G T : Graph α β} (hT : T.IsSpanningTree G) :
    Set ((E(G) \ E(T) : Set β) → sixthRootsSubgroup) := Set.range (essentialVector hT)
theorem mem_essentialVectorSet_iff {G T : Graph α β} (hT : T.IsSpanningTree G)
    (v : (E(G) \ E(T) : Set β) → sixthRootsSubgroup) :
    v ∈ essentialVectorSet hT ↔ ∃ M : MixedMultigraphOn G, essentialVector hT M = v := Iff.rfl

/-- Two essential vectors are conjugate-equivalent if equal or entrywise inverses in
$\mathfrak{W}$. -/
def AreConjugateEquiv {ι : Type*} (v₁ v₂ : ι → sixthRootsSubgroup) : Prop :=
  v₁ = v₂ ∨ v₁ = fun i ↦ (v₂ i)⁻¹
theorem areConjugateEquiv_def {ι : Type*} (v₁ v₂ : ι → sixthRootsSubgroup) :
    AreConjugateEquiv v₁ v₂ ↔ v₁ = v₂ ∨ v₁ = fun i ↦ (v₂ i)⁻¹ := Iff.rfl
theorem equivalence_areConjugateEquiv (ι : Type*) : Equivalence (AreConjugateEquiv (ι := ι)) where
  refl _ := Or.inl rfl
  symm h := h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr (funext fun i ↦ by rw [h, inv_inv])
  trans h₁₂ h₂₃ := by
    rcases h₁₂ with rfl | rfl <;> rcases h₂₃ with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (funext fun i ↦ inv_inv _)]

/-- Conjugate-equivalence setoid on `ι → sixthRootsSubgroup`. -/
def conjugateEquivSetoid (ι : Type*) : Setoid (ι → sixthRootsSubgroup) where
  r := AreConjugateEquiv; iseqv := equivalence_areConjugateEquiv ι

/-- Restricted conjugate-equivalence setoid on any subset `S` of `ι → sixthRootsSubgroup`. -/
def subtypeConjugateEquivSetoid {ι : Type*} (S : Set (ι → sixthRootsSubgroup)) : Setoid S where
  r x y := AreConjugateEquiv x.1 y.1
  iseqv := ⟨fun x ↦ (equivalence_areConjugateEquiv ι).refl x.1,
    fun h ↦ (equivalence_areConjugateEquiv ι).symm h,
    fun h₁₂ h₂₃ ↦ (equivalence_areConjugateEquiv ι).trans h₁₂ h₂₃⟩

/-- Switching equivalence in $\mathscr{M}(G)$ coincides with conjugate equivalence of essential
vectors. -/
theorem areSwitchingEquiv_iff_areConjugateEquiv_essentialVector {G T : Graph α β}
    (hT : T.IsSpanningTree G) (M₁ M₂ : MixedMultigraphOn G) :
    M₁.1.AreSwitchingEquiv M₂.1 ↔
      AreConjugateEquiv (essentialVector hT M₁) (essentialVector hT M₂) := by
  rcases M₁ with ⟨M₁, rfl⟩
  rw [MixedMultigraph.areSwitchingEquiv_iff_forall_fundamentalCycle M₂.2.symm hT,
    areConjugateEquiv_def]
  refine or_congr ⟨fun h ↦ funext fun e ↦ sixthRootsSubgroup_coe_inj ?_, fun h e he ↦ ?_⟩
    ⟨fun h ↦ funext fun e ↦ sixthRootsSubgroup_coe_inj ?_, fun h e he ↦ ?_⟩
  · simpa [Graph.Walk.mapLe_rfl] using h e.2
  · have h' := congrArg (fun u : sixthRootsSubgroup ↦ ((u : ℂˣ) : ℂ)) (congrFun h ⟨e, he⟩)
    rwa [coe_essentialVector_apply, coe_essentialVector_apply, Graph.Walk.mapLe_rfl] at h'
  · dsimp only; rw [sixthRootsSubgroup_inv_coe_star, coe_essentialVector_apply,
      coe_essentialVector_apply, Graph.Walk.mapLe_rfl]; exact h e.2
  · have h' := congrArg (fun u : sixthRootsSubgroup ↦ ((u : ℂˣ) : ℂ)) (congrFun h ⟨e, he⟩)
    rwa [sixthRootsSubgroup_inv_coe_star, coe_essentialVector_apply, coe_essentialVector_apply,
      Graph.Walk.mapLe_rfl] at h'

/-- The number of switching classes $n_s(G)$ equals the number of conjugate-equivalence classes
in the essential vector set $\mathcal{S}(G)$. -/
theorem switchingClassCount_eq_card_quotient_essentialVectorSet {G T : Graph α β}
    (hT : T.IsSpanningTree G) :
    switchingClassCount G =
      Nat.card (Quotient (subtypeConjugateEquivSetoid (essentialVectorSet hT))) := by
  rw [switchingClassCount_eq_natCard]
  let f : Quotient (switchingSetoid G) →
      Quotient (subtypeConjugateEquivSetoid (essentialVectorSet hT)) :=
    Quotient.lift (fun M ↦ ⟦⟨essentialVector hT M, Set.mem_range_self M⟩⟧) fun M₁ M₂ h ↦
      Quotient.sound ((areSwitchingEquiv_iff_areConjugateEquiv_essentialVector hT M₁ M₂).mp h)
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun x y hxy ↦ ?_, fun q ↦ ?_⟩)
  · obtain ⟨M₁, rfl⟩ := Quotient.exists_rep x; obtain ⟨M₂, rfl⟩ := Quotient.exists_rep y
    exact Quotient.sound ((areSwitchingEquiv_iff_areConjugateEquiv_essentialVector hT M₁ M₂).mpr
      (Quotient.exact hxy))
  · obtain ⟨⟨_, M, rfl⟩, rfl⟩ := Quotient.exists_rep q; exact ⟨⟦M⟧, rfl⟩

private noncomputable def conjVecMap (k : ℕ) (v : Fin k → sixthRootsSubgroup) :
    Fin k → sixthRootsSubgroup := fun i ↦ (v i)⁻¹
private theorem conjVecMap_eq_self_iff (k : ℕ) (v : Fin k → sixthRootsSubgroup) :
    conjVecMap k v = v ↔ ∀ i : Fin k, ((v i : ℂˣ) : ℂ) = star ((v i : ℂˣ) : ℂ) := by
  refine ⟨fun hv i ↦ ?_, fun hv ↦ funext fun i ↦ sixthRootsSubgroup_coe_inj ?_⟩
  · rw [← sixthRootsSubgroup_inv_coe_star]
    exact congrArg (fun u : sixthRootsSubgroup ↦ ((u : ℂˣ) : ℂ)) (congrFun hv i).symm
  · dsimp only [conjVecMap]; rw [sixthRootsSubgroup_inv_coe_star]; exact (hv i).symm

/-- Exact orbit count for conjugate equivalence on `Fin k → sixthRootsSubgroup`:
`2 * card Quotient = 6^k + 2^k`. -/
theorem two_mul_card_quotient_conjugateEquivSetoid_fin (k : ℕ) :
    2 * Nat.card (Quotient (conjugateEquivSetoid (Fin k))) = 6 ^ k + 2 ^ k := by
  classical
  let V := Fin k → sixthRootsSubgroup; let Q := Quotient (conjugateEquivSetoid (Fin k))
  let Fixed := {v : V // conjVecMap k v = v}
  have hFixed_eqv : Fixed ≃
      (Fin k → {u : sixthRootsSubgroup // ((u : ℂˣ) : ℂ) = star ((u : ℂˣ) : ℂ)}) :=
    ⟨fun v i ↦ ⟨v.1 i, (conjVecMap_eq_self_iff k v.1).mp v.2 i⟩,
     fun f ↦ ⟨fun i ↦ (f i).1, (conjVecMap_eq_self_iff k _).mpr fun i ↦ (f i).2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcardV : Fintype.card V = 6 ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, card_sixthRootsSubgroup]
  have hcardFixed : Fintype.card Fixed = 2 ^ k := by
    rw [Fintype.card_congr hFixed_eqv, Fintype.card_fun, Fintype.card_fin,
      card_real_sixthRootsSubgroup]
  have hfiber : ∀ q : Q, (Finset.univ.filter fun v : V ↦ (⟦v⟧ : Q) = q).card +
      (Finset.univ.filter fun x : Fixed ↦ (⟦x.1⟧ : Q) = q).card = 2 := by
    intro q; obtain ⟨v₀, rfl⟩ := Quotient.exists_rep q
    by_cases hfix : conjVecMap k v₀ = v₀
    · have hV1 : (Finset.univ.filter fun v : V ↦ (⟦v⟧ : Q) = ⟦v₀⟧) = {v₀} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hv ↦ by rcases Quotient.exact hv with rfl | rfl <;> [rfl; exact hfix],
          fun hv ↦ hv ▸ rfl⟩
      have hF1 : (Finset.univ.filter fun x : Fixed ↦ (⟦x.1⟧ : Q) = ⟦v₀⟧) = {⟨v₀, hfix⟩} := by
        ext ⟨v, hv⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hqv ↦ Subtype.ext <| by
          rcases Quotient.exact hqv with h | h <;> [exact h; exact h.trans hfix],
          fun hveq ↦ by cases hveq; rfl⟩
      rw [hV1, hF1, Finset.card_singleton, Finset.card_singleton]
    · have hV2 : (Finset.univ.filter fun v : V ↦ (⟦v⟧ : Q) = ⟦v₀⟧) = {v₀, conjVecMap k v₀} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun hv ↦ Quotient.exact hv,
          fun hv ↦ by rcases hv with rfl | rfl <;> [rfl; exact Quotient.sound (Or.inr rfl)]⟩
      have hF0 : (Finset.univ.filter fun x : Fixed ↦ (⟦x.1⟧ : Q) = ⟦v₀⟧) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨v, hv⟩ _ hqv; apply hfix
        rcases Quotient.exact hqv with rfl | h
        · exact hv
        · have h' : conjVecMap k v₀ = v := h.symm
          rw [← h', show conjVecMap k (conjVecMap k v₀) = v₀ from funext fun _ ↦ inv_inv _] at hv
          exact hv.symm
      rw [hV2, hF0, Finset.card_pair (Ne.symm hfix), Finset.card_empty]
  have hsum : ∀ (γ : Type) [Fintype γ] (f : γ → Q),
      Fintype.card γ = ∑ q : Q, (Finset.univ.filter fun a : γ ↦ f a = q).card := fun γ _ f ↦ by
    rw [← Finset.card_univ]; exact Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  have htot : 2 * Fintype.card Q = Fintype.card V + Fintype.card Fixed := by
    rw [hsum V (⟦·⟧), hsum Fixed (⟦·.1⟧), ← Finset.sum_add_distrib]
    simp_rw [hfiber]; simp [Finset.sum_const, mul_comm]
  rw [Nat.card_eq_fintype_card, htot, hcardV, hcardFixed]

/-- Exact formula for conjugate-equivalence classes on `Fin k → sixthRootsSubgroup` (`1 ≤ k`),
equal to $6^k/2 + 2^{k-1}$. -/
theorem card_quotient_conjugateEquivSetoid_fin {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (Quotient (conjugateEquivSetoid (Fin k))) = 6 ^ k / 2 + 2 ^ (k - 1) := by
  have h2 := two_mul_card_quotient_conjugateEquivSetoid_fin k
  have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have h6 : 6 ^ k = 6 * 6 ^ (k - 1) := by (conv_lhs => rw [hk', Nat.pow_succ]); ring
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by (conv_lhs => rw [hk', Nat.pow_succ]); ring
  omega

/-- Binomial decomposition from Section 4:
$2^k + \sum_{i=1}^k \frac{1}{2}\binom{k}{i}2^{k+i} = 6^k/2 + 2^{k-1}$ for `1 ≤ k`. -/
theorem binomial_sum_eq_bound {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k + ∑ i ∈ Finset.Icc 1 k, (Nat.choose k i * 2 ^ (k + i)) / 2 =
      6 ^ k / 2 + 2 ^ (k - 1) := by
  have hexp : ∑ i ∈ Finset.range (k + 1), Nat.choose k i * 2 ^ (k + i) = 6 ^ k := by
    have h := add_pow (4 : ℕ) 2 k; rw [show (4 : ℕ) + 2 = 6 by norm_num] at h; rw [h]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); simp only [Nat.cast_id]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add,
      show 2 * i + (k - i) = k + i by omega, mul_comm]
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), Nat.choose_zero_right, one_mul, add_zero] at hexp
  have hdiv : 2 * ∑ i ∈ Finset.Icc 1 k, (Nat.choose k i * 2 ^ (k + i)) / 2 =
      ∑ i ∈ Finset.Icc 1 k, Nat.choose k i * 2 ^ (k + i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ Nat.mul_div_cancel' ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    exact dvd_mul_of_dvd_right ⟨2 ^ (k + i - 1), by
      rw [← pow_succ', show k + i - 1 + 1 = k + i by omega]⟩ _
  have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have h6 : 6 ^ k = 6 * 6 ^ (k - 1) := by (conv_lhs => rw [hk', Nat.pow_succ]); ring
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by (conv_lhs => rw [hk', Nat.pow_succ]); ring
  omega

/-- Theorem 4.4 (`\label{mai00}`, switching classes): For any connected finite multigraph `G` with
cyclomatic number `1 ≤ G.cyclomaticNumber`, $n_s(G) \le 6^k/2 + 2^{k-1}$. -/
theorem switchingClassCount_le_bound (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) (hk : 1 ≤ G.cyclomaticNumber) :
    switchingClassCount G ≤ 6 ^ G.cyclomaticNumber / 2 + 2 ^ (G.cyclomaticNumber - 1) := by
  obtain ⟨T, hT⟩ := hconn.exists_isSpanningTree
  rw [switchingClassCount_eq_card_quotient_essentialVectorSet hT,
    ← card_quotient_conjugateEquivSetoid_fin hk]
  let _ : Finite (E(G) \ E(T) : Set β) := ((Set.toFinite E(G)).sdiff).to_subtype
  have hcard : Nat.card (E(G) \ E(T) : Set β) = G.cyclomaticNumber := by
    rw [Nat.card_coe_set_eq]; exact hT.isSpanningForest.ncard_sdiff_edgeSet_eq_cyclomaticNumber
  let e : (E(G) \ E(T) : Set β) ≃ Fin G.cyclomaticNumber := Finite.equivFinOfCardEq hcard
  let g : Quotient (subtypeConjugateEquivSetoid (essentialVectorSet hT)) →
      Quotient (conjugateEquivSetoid (Fin G.cyclomaticNumber)) :=
    Quotient.lift (fun x ↦ ⟦fun i ↦ x.1 (e.symm i)⟧) fun x y hxy ↦ Quotient.sound <|
      hxy.elim (fun h ↦ Or.inl (funext fun i ↦ congrFun h (e.symm i)))
        (fun h ↦ Or.inr (funext fun i ↦ congrFun h (e.symm i)))
  refine Nat.card_le_card_of_injective g fun q₁ q₂ hq ↦ ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  exact Quotient.sound <| (Quotient.exact hq).elim
    (fun h ↦ Or.inl (funext fun j ↦ by simpa using congrFun h (e j)))
    fun h ↦ Or.inr (funext fun j ↦ by simpa using congrFun h (e j))

/-- Theorem 4.4 (`\label{mai00}`, cospectral classes): For any connected finite multigraph `G` with
cyclomatic number `1 ≤ G.cyclomaticNumber`, $n_c(G) \le 6^k/2 + 2^{k-1}$. -/
theorem cospectralClassCount_le_bound (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) (hk : 1 ≤ G.cyclomaticNumber) :
    cospectralClassCount G ≤ 6 ^ G.cyclomaticNumber / 2 + 2 ^ (G.cyclomaticNumber - 1) :=
  (cospectralClassCount_le_switchingClassCount G).trans (switchingClassCount_le_bound G hconn hk)

/-- Combined statement of Theorem 4.4:
$n_c(G) \le n_s(G) \le 6^k/2 + 2^{k-1}$. -/
theorem cospectralClassCount_le_switchingClassCount_le_bound (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (hconn : G.Connected) (hk : 1 ≤ G.cyclomaticNumber) :
    cospectralClassCount G ≤ switchingClassCount G ∧
      switchingClassCount G ≤ 6 ^ G.cyclomaticNumber / 2 + 2 ^ (G.cyclomaticNumber - 1) :=
  ⟨cospectralClassCount_le_switchingClassCount G, switchingClassCount_le_bound G hconn hk⟩

end ClassCountsAndBound

section C3Sharpness

private def c3IsLink (e u v : Fin 3) : Prop := (u = e ∧ v = e + 1) ∨ (v = e ∧ u = e + 1)

/-- The simple 3-cycle $C_3$ on `Fin 3` with edges `0 : 0-1`, `1 : 1-2`, `2 : 2-0`. -/
def cycleThreeGraph : Graph (Fin 3) (Fin 3) where
  vertexSet := Set.univ; edgeSet := Set.univ; IsLink := c3IsLink
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e u v w z (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e, e + 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

theorem cycleThreeGraph_vertexSet : V(cycleThreeGraph) = Set.univ := (rfl)
theorem cycleThreeGraph_edgeSet : E(cycleThreeGraph) = Set.univ := (rfl)
theorem cycleThreeGraph_isLink (e u v : Fin 3) :
    cycleThreeGraph.IsLink e u v ↔ (u = e ∧ v = e + 1) ∨ (v = e ∧ u = e + 1) := Iff.rfl

theorem cycleThreeGraph_loopless : cycleThreeGraph.Loopless where
  not_isLoopAt e x h := by
    have hl : c3IsLink e x x := (Graph.isLink_self_iff).mp h
    fin_cases e <;> fin_cases x <;> simp [c3IsLink] at hl

theorem cycleThreeGraph_connected : cycleThreeGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]; refine ⟨⟨0, Set.mem_univ 0⟩, fun x y _ _ ↦ ?_⟩
  have h01 : cycleThreeGraph.IsLink 0 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : cycleThreeGraph.IsLink 1 1 2 := Or.inl ⟨rfl, rfl⟩
  have h20 : cycleThreeGraph.IsLink 2 2 0 := Or.inl ⟨rfl, rfl⟩
  fin_cases x <;> fin_cases y <;> first
    | exact Graph.Reachable.refl (Set.mem_univ _) | exact h01.reachable
    | exact h01.symm.reachable | exact h12.reachable | exact h12.symm.reachable
    | exact h20.reachable | exact h20.symm.reachable

theorem cycleThreeGraph_cyclomaticNumber : cycleThreeGraph.cyclomaticNumber = 1 := by
  rw [Graph.cyclomaticNumber_def,
    show V(cycleThreeGraph).ncard = 3 by change (Set.univ : Set (Fin 3)).ncard = 3; simp,
    show E(cycleThreeGraph).ncard = 3 by change (Set.univ : Set (Fin 3)).ncard = 3; simp,
    Graph.componentCount_eq_one_iff.mpr cycleThreeGraph_connected]

private def cycleThreeOfArcs (k : ℕ) : MixedMultigraphOn cycleThreeGraph :=
  ⟨{ underlyingGraph := cycleThreeGraph, isArc := fun e u v ↦ e.1 < k ∧ u = e ∧ v = e + 1
     loopless := cycleThreeGraph_loopless
     isArc_isLink := fun _ _ _ ⟨_, h1, h2⟩ ↦ Or.inl ⟨h1, h2⟩
     no_digon := fun e₁ e₂ _ _ ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ ↦ by
       have h : e₁ = e₂ + 1 ∧ e₁ + 1 = e₂ := ⟨h1 ▸ h4, h2 ▸ h3⟩
       fin_cases e₁ <;> fin_cases e₂ <;> simp at h }, rfl⟩

/-- Orientation of $C_3$ with all three edges undirected (cycle weight $1$). -/
def cycleThreeUndir : MixedMultigraphOn cycleThreeGraph :=
  ⟨@MixedMultigraph.ofGraph (Fin 3) (Fin 3) cycleThreeGraph cycleThreeGraph_loopless,
    @MixedMultigraph.ofGraph_underlyingGraph _ _ cycleThreeGraph cycleThreeGraph_loopless⟩
/-- Orientation of $C_3$ with one arc `0 → 1` (cycle weight $\omega$). -/
def cycleThreeOneArc : MixedMultigraphOn cycleThreeGraph := cycleThreeOfArcs 1
/-- Orientation of $C_3$ with two arcs `0 → 1` and `1 → 2` (cycle weight $\omega^2$). -/
def cycleThreeTwoArc : MixedMultigraphOn cycleThreeGraph := cycleThreeOfArcs 2
/-- Orientation of $C_3$ with three directed arcs `0 → 1 → 2 → 0` (cycle weight $-1$). -/
def cycleThreeThreeArc : MixedMultigraphOn cycleThreeGraph := cycleThreeOfArcs 3

theorem cycleThreeThreeArc_isArc (e u v : Fin 3) :
    cycleThreeThreeArc.1.isArc e u v ↔ u = e ∧ v = e + 1 := by
  simp [cycleThreeThreeArc, cycleThreeOfArcs]

private local instance instFiniteCycleThreeVertexSet (M : MixedMultigraphOn cycleThreeGraph) :
    Finite M.1.vertexSet := finite_vertexSet_of_mem M

private theorem cycleThree_mem (M : MixedMultigraphOn cycleThreeGraph) (i : Fin 3) :
    i ∈ M.1.vertexSet := by rw [M.1.vertexSet_def, M.2]; exact Set.mem_univ i

private theorem cycleThree_entry_eq_edgeWeight (M : MixedMultigraphOn cycleThreeGraph)
    (e : Fin 3) :
    M.1.hermitianAdjMatrix ⟨e, cycleThree_mem M e⟩ ⟨e + 1, cycleThree_mem M (e + 1)⟩ =
      M.1.edgeWeight e e (e + 1) := by
  have hfinE : Finite M.1.edgeSet := by
    rw [M.1.edgeSet_def, M.2]; exact Set.toFinite E(cycleThreeGraph)
  rw [@MixedMultigraph.hermitianAdjMatrix_apply_eq_sum_edgeWeight _ _ M.1 hfinE]
  have hset : ((M.1.underlyingGraph.finite_linkEdgeSet
      (M.1.edgeSet_def ▸ Set.toFinite M.1.edgeSet) e (e + 1)).toFinset) = {e} := by
    ext e'; simp only [Set.Finite.mem_toFinset, Graph.mem_linkEdgeSet_iff, Finset.mem_singleton]
    rw [M.2]; refine ⟨fun he' ↦ ?_, fun he' ↦ he' ▸ Or.inl ⟨rfl, rfl⟩⟩
    fin_cases e <;> fin_cases e' <;> simp_all [cycleThreeGraph, c3IsLink]
  rw [hset, Finset.sum_singleton]

private theorem cycleThree_charpoly_eval_zero (M : MixedMultigraphOn cycleThreeGraph) :
    M.1.charpoly.eval 0 =
      -(M.1.edgeWeight 0 0 1 * M.1.edgeWeight 1 1 2 * M.1.edgeWeight 2 2 0 +
        star (M.1.edgeWeight 0 0 1 * M.1.edgeWeight 1 1 2 * M.1.edgeWeight 2 2 0)) := by
  let _ := Fintype.ofFinite M.1.vertexSet; let _ := Classical.decEq M.1.vertexSet
  let ev : M.1.vertexSet ≃ Fin 3 :=
    ⟨fun x ↦ x.1, fun i ↦ ⟨i, cycleThree_mem M i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [M.1.charpoly_eq_matrix_charpoly, ← Matrix.charpoly_reindex ev M.1.hermitianAdjMatrix,
    Matrix.eval_charpoly, show Matrix.scalar (Fin 3) (0 : ℂ) = 0 by ext i j; simp,
    zero_sub, Matrix.det_neg, Fintype.card_fin]
  let A := Matrix.reindex ev ev M.1.hermitianAdjMatrix
  change (-1 : ℂ) ^ 3 * Matrix.det A = _
  have hdiag (i : Fin 3) : A i i = 0 := M.1.hermitianAdjMatrix_apply_self _
  have hsym (i j : Fin 3) : A j i = star (A i j) :=
    (M.1.isHermitian_hermitianAdjMatrix.apply _ _).symm
  have h01 : A 0 1 = M.1.edgeWeight 0 0 1 := by
    dsimp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, ev]
    have h := cycleThree_entry_eq_edgeWeight M 0
    rwa [show (0 : Fin 3) + 1 = 1 by decide] at h
  have h12 : A 1 2 = M.1.edgeWeight 1 1 2 := by
    dsimp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, ev]
    have h := cycleThree_entry_eq_edgeWeight M 1
    rwa [show (1 : Fin 3) + 1 = 2 by decide] at h
  have h20 : A 2 0 = M.1.edgeWeight 2 2 0 := by
    dsimp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, ev]
    have h := cycleThree_entry_eq_edgeWeight M 2
    rwa [show (2 : Fin 3) + 1 = 0 by decide] at h
  rw [Matrix.det_fin_three, hdiag 0, hdiag 1, hdiag 2, hsym 0 1, hsym 1 2, hsym 2 0,
    h01, h12, h20]
  simp only [star_mul]; ring

private theorem cycleThreeOfArcs_prod (k : ℕ) :
    (cycleThreeOfArcs k).1.edgeWeight 0 0 1 * (cycleThreeOfArcs k).1.edgeWeight 1 1 2 *
      (cycleThreeOfArcs k).1.edgeWeight 2 2 0 =
      (if 0 < k then sixthRootOmega else 1) * (if 1 < k then sixthRootOmega else 1) *
        (if 2 < k then sixthRootOmega else 1) := by
  have hw (e v : Fin 3) (hv : e + 1 = v) : (cycleThreeOfArcs k).1.edgeWeight e e v =
      if e.1 < k then sixthRootOmega else 1 := by
    subst hv; split_ifs with h
    · exact (cycleThreeOfArcs k).1.edgeWeight_of_isArc ⟨h, rfl, rfl⟩
    · refine (cycleThreeOfArcs k).1.edgeWeight_of_isUndir ?_
      rw [(cycleThreeOfArcs k).1.isUndir_iff]; refine ⟨Or.inl ⟨rfl, rfl⟩, fun hm ↦ ?_⟩
      rcases ((cycleThreeOfArcs k).1.mem_arcSet_iff e).mp hm with ⟨_, _, hlt, h1, _⟩
      exact h (h1 ▸ hlt)
  rw [hw 0 1 rfl, hw 1 2 rfl, hw 2 0 rfl]; rfl

/-- Sharpness of Theorem 4.4 (`k = 1`) on $C_3$: $n_c(C_3) = n_s(C_3) = 4 = 6^1/2 + 2^{1-1}$,
witnessed by `cycleThreeUndir`, `cycleThreeOneArc`, `cycleThreeTwoArc`, and
`cycleThreeThreeArc`. -/
theorem cycleThreeGraph_cospectralClassCount_and_switchingClassCount :
    cospectralClassCount cycleThreeGraph = 4 ∧ switchingClassCount cycleThreeGraph = 4 := by
  have hup_s : switchingClassCount cycleThreeGraph ≤ 4 := by
    have hb := switchingClassCount_le_bound cycleThreeGraph cycleThreeGraph_connected
      (by rw [cycleThreeGraph_cyclomaticNumber])
    rw [cycleThreeGraph_cyclomaticNumber] at hb; norm_num at hb; exact hb
  have hlow_c : 4 ≤ cospectralClassCount cycleThreeGraph := by
    rw [cospectralClassCount_eq_natCard]
    let f : Fin 4 → Quotient (cospectralSetoid cycleThreeGraph) := fun
      | 0 => ⟦cycleThreeUndir⟧ | 1 => ⟦cycleThreeOneArc⟧
      | 2 => ⟦cycleThreeTwoArc⟧ | _ => ⟦cycleThreeThreeArc⟧
    have hinj : Function.Injective f := by
      let ev0 : Quotient (cospectralSetoid cycleThreeGraph) → ℂ :=
        Quotient.lift (fun M ↦ M.1.charpoly.eval 0) fun M₁ M₂ h ↦ congrArg (Polynomial.eval 0)
          ((MixedMultigraph.areCospectral_iff_charpoly_eq M₁.1 M₂.1).mp h)
      have hvals : ∀ i : Fin 4, ev0 (f i) = (![-2, -1, 1, 2] : Fin 4 → ℂ) i := fun i ↦ by
        fin_cases i
        · change cycleThreeUndir.1.charpoly.eval 0 = -2
          rw [cycleThree_charpoly_eval_zero, cycleThreeUndir]
          have hw (e v : Fin 3) (hv : e + 1 = v) := @MixedMultigraph.ofGraph_edgeWeight _ _
            cycleThreeGraph cycleThreeGraph_loopless e e v (Or.inl ⟨rfl, hv.symm⟩)
          dsimp only; rw [hw 0 1 rfl, hw 1 2 rfl, hw 2 0 rfl]; norm_num
        · change cycleThreeOneArc.1.charpoly.eval 0 = -1
          rw [cycleThree_charpoly_eval_zero, cycleThreeOneArc, cycleThreeOfArcs_prod]
          simp only [Nat.reduceLT, ↓reduceIte, mul_one]
          rw [show -(sixthRootOmega + star sixthRootOmega) = -1 by rw [sixthRootOmega_add_star]]
        · change cycleThreeTwoArc.1.charpoly.eval 0 = 1
          rw [cycleThree_charpoly_eval_zero, cycleThreeTwoArc, cycleThreeOfArcs_prod]
          simp only [Nat.reduceLT, ↓reduceIte, mul_one, ← pow_two, sixthRootOmega_sq,
            star_sub, star_one]
          rw [show -(sixthRootOmega - 1 + (star sixthRootOmega - 1)) =
            -(sixthRootOmega + star sixthRootOmega - 2) by ring, sixthRootOmega_add_star]
          norm_num
        · change cycleThreeThreeArc.1.charpoly.eval 0 = 2
          rw [cycleThree_charpoly_eval_zero, cycleThreeThreeArc, cycleThreeOfArcs_prod]
          simp [← pow_two, ← pow_succ, sixthRootOmega_pow_three]; norm_num
      intro i j hij; have hev := (hvals i).symm.trans ((congrArg ev0 hij).trans (hvals j))
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hev
    simpa using Nat.card_le_card_of_injective f hinj
  have hle := cospectralClassCount_le_switchingClassCount cycleThreeGraph; omega

end C3Sharpness

end Papers.arxiv_2206_12777
