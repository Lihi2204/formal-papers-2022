module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Porras, Concepción Domínguez, Juan
   M. Morales, Salvador Pineda, "Tight and Compact Sample Average Approximation for Joint
   Chance-constrained Problems with Applications to Optimal Power Flow", arXiv:2205.03370,
   https://arxiv.org/abs/2205.03370. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2205_03370.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact

/-!
# Multidimensional Rank-$q_j$ Extension and $k$-Belt Boundary

This module formalizes the multidimensional rank-$q_j$ extension, hyperplane $k$-envelopes, and
$k$-belt boundary results from Appendix B (`\ref{sec:anexoExtensionMultidim}`, `arXiv.tex`, lines
930–968) of Porras, Domínguez, Morales, and Pineda (`arXiv:2205.03370`). ($k$-sets and planar
point–line duality appear in `KSetsDuality.lean`.)

## Source correspondence

- Multidimensional rank-$q_j$ chance-constrained model, projected variables $z_j = A_j^\top x$,
  induced componentwise bounds $z_j^d, z_j^u$, bounding box
  $B(z_j^d, z_j^u) = \bigtimes_{i=1}^{q_j} [z_{ji}^d, z_{ji}^u]$ (`\eqref{eq:setplanesLj}`,
  `arXiv.tex`, lines 933–940), and exact equivalence to `RankOneJCCPProblem` when
  $Q = \text{fun } \_ \mapsto \mathrm{Fin}\,1$: `MultidimJCCPProblem`,
  `MultidimJCCPProblem.rowVec`, `MultidimJCCPProblem.projZ`, `MultidimJCCPProblem.zLowerMulti`,
  `MultidimJCCPProblem.zUpperMulti`, `MultidimJCCPProblem.boundingBox`,
  `MultidimJCCPProblem.projZ_mem_boundingBox`, `MultidimJCCPProblem.toSAAMIPProblem`,
  `RankOneJCCPProblem.toMultidimJCCPProblem`, `MultidimJCCPProblem.toRankOneJCCPProblem`,
  `RankOneJCCPProblem.equivMultidimFinOne`.
- Definition B.1 (`arXiv.tex`, lines 943–945): $q$-dimensional affine hyperplane evaluations,
  lower and upper hyperplane scores, geometric $k$-lower ($k$-level) and $k$-upper envelopes,
  order-statistic functions, continuity, graph equality for pairwise distinct hyperplanes, and
  the multidimensional $(p+1)$-upper-envelope valid inequality: `affineHyperplaneEval`,
  `lowerHyperplaneScore`, `upperHyperplaneScore`, `PointBelongsToHyperplanes`,
  `kLowerEnvelopeHyperplaneSet`, `kUpperEnvelopeHyperplaneSet`, `kUpperEnvelopeHyperplaneFun`,
  `kLowerEnvelopeHyperplaneFun`, `kUpperEnvelopeHyperplaneSet_eq_graph`,
  `kLowerEnvelopeHyperplaneSet_eq_graph`,
  `MultidimJCCPProblem.upperEnvelopeHyperplane_valid_of_isMIPFeasible`.
- Definition B.2 and $k$-belt boundary (`arXiv.tex`, lines 949–951, 962): geometric $k$-belt
  `kBeltSet`, exact band and open-interior characterizations, unconditional boundary identity
  `frontier (kBeltSet Ω b k) = kUpperEnvelopeHyperplaneSet Ω b k ∪`
  `kLowerEnvelopeHyperplaneSet Ω b k` for pairwise distinct hyperplanes when $2 k \le |\Pi|$,
  and the genuine general-position counterexample at $|\Pi| = 3$, $k = \lceil 3 / 2 \rceil = 2$
  where the $2$-belt is empty while the $2$-envelopes are nonempty: `kBeltSet`, `kBeltSet_zero`,
  `frontier_kBeltSet_zero`, `kBeltSet_eq_Icc_envelopes`, `interior_kBeltSet_eq_Ioo_envelopes`,
  `frontier_kBeltSet_eq_union_envelopes`, `frontier_kBeltSet_eq_union_envelopes_of_two_mul_le`,
  `oddBeltCounterexampleΩ`, `oddBeltCounterexampleB`, `oddBeltCounterexample_frontier_ne_union`.

All results in this module rely only on the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_03370

open scoped Matrix

/-! ### Private continuity, cardinality, and density helpers -/

private lemma continuous_dotProduct_left {D : Type*} [Fintype D] (ω : D → ℝ) :
    Continuous (fun z : D → ℝ ↦ ω ⬝ᵥ z) := by
  simp only [dotProduct]; fun_prop

private lemma continuous_mulVec_const {ι Q : Type*} [Fintype ι] (M : Matrix Q ι ℝ) (q : Q) :
    Continuous (fun x : ι → ℝ ↦ (M *ᵥ x) q) := by
  simp only [Matrix.mulVec, dotProduct]; fun_prop

private lemma ncard_setOf_eq_card_filter_multi {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    Set.ncard {a : α | p a} = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset (Finset.univ.filter p)]; congr 1; ext a; simp

private lemma dense_biInter_of_isOpen {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {U : ι → Set X} (ho : ∀ i ∈ s, IsOpen (U i)) (hd : ∀ i ∈ s, Dense (U i)) :
    Dense (⋂ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dense_univ]
  | insert a s _ ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at ho hd
    rw [Finset.set_biInter_insert, dense_iff_inter_open]
    intro O hO hOne
    obtain ⟨x, ⟨hxO, hxU⟩, hxS⟩ :=
      (ih ho.2 hd.2).inter_open_nonempty (O ∩ U a) (hO.inter ho.1)
        (hd.1.inter_open_nonempty O hO hOne)
    exact ⟨x, hxO, hxU, hxS⟩

/-! ### 1. Multidimensional Rank-$q_j$ Joint Chance-Constrained Problem -/

/-- Multidimensional joint linear chance-constrained problem data where each constraint row `j`
has rank parameter type `Q j`, baseline vector `aZero j`, factor matrix `A j`, and scenario
realization vectors `Ω j s : Q j → ℝ`. -/
@[ext]
structure MultidimJCCPProblem (ι J S : Type*) (Q : J → Type*) where
  /-- Objective function `f(x)` to be minimized. -/
  f : (ι → ℝ) → ℝ
  /-- Deterministic constraint set `X`. -/
  X : Set (ι → ℝ)
  /-- Deterministic baseline row vector `a_j^0`. -/
  aZero : J → (ι → ℝ)
  /-- Factor matrix `A_j` mapping scenario realizations in `Q j → ℝ` to `ι → ℝ`. -/
  A : ∀ j : J, Matrix ι (Q j) ℝ
  /-- Multidimensional scenario realization vectors `Ω_{js} : Q j → ℝ`. -/
  Ω : ∀ j : J, S → (Q j → ℝ)
  /-- Scenario right-hand side scalars `b_{js}`. -/
  b : J → S → ℝ
  /-- Maximum allowed number `p` of violated scenarios. -/
  p : ℕ

namespace MultidimJCCPProblem

section RowAndSAA
variable {ι J S : Type*} {Q : J → Type*} [∀ j, Fintype (Q j)]

/-- Realized constraint row vector `aZero j + A j *ᵥ Ω j s` for row `j` and scenario `s`. -/
def rowVec (P : MultidimJCCPProblem ι J S Q) (j : J) (s : S) : ι → ℝ :=
  P.aZero j + P.A j *ᵥ P.Ω j s

theorem rowVec_def (P : MultidimJCCPProblem ι J S Q) :
    P.rowVec = fun j s ↦ P.aZero j + P.A j *ᵥ P.Ω j s := by rfl

@[simp, grind =] theorem rowVec_apply (P : MultidimJCCPProblem ι J S Q) (j : J) (s : S) (i : ι) :
    P.rowVec j s i = P.aZero j i + (P.A j *ᵥ P.Ω j s) i := by rfl

theorem rowVec_eq (P : MultidimJCCPProblem ι J S Q) (j : J) (s : S) :
    P.rowVec j s = P.aZero j + P.A j *ᵥ P.Ω j s := by rfl

/-- Embedding of a multidimensional JCCP instance into a general `SAAMIPProblem`. -/
def toSAAMIPProblem (P : MultidimJCCPProblem ι J S Q) : SAAMIPProblem ι J S :=
  ⟨P.f, P.X, P.rowVec, P.b, P.p⟩

theorem toSAAMIPProblem_def (P : MultidimJCCPProblem ι J S Q) :
    P.toSAAMIPProblem = ⟨P.f, P.X, P.rowVec, P.b, P.p⟩ := by rfl

@[simp, grind =] theorem toSAAMIPProblem_f (P : MultidimJCCPProblem ι J S Q) :
    P.toSAAMIPProblem.f = P.f := by rfl
@[simp, grind =] theorem toSAAMIPProblem_X (P : MultidimJCCPProblem ι J S Q) :
    P.toSAAMIPProblem.X = P.X := by rfl
@[simp, grind =] theorem toSAAMIPProblem_a (P : MultidimJCCPProblem ι J S Q) :
    P.toSAAMIPProblem.a = P.rowVec := by rfl
@[simp, grind =] theorem toSAAMIPProblem_b (P : MultidimJCCPProblem ι J S Q) :
    P.toSAAMIPProblem.b = P.b := by rfl
@[simp, grind =] theorem toSAAMIPProblem_p (P : MultidimJCCPProblem ι J S Q) :
    P.toSAAMIPProblem.p = P.p := by rfl

end RowAndSAA

section ProjectionAndBounds
variable {ι J S : Type*} {Q : J → Type*} [Fintype ι]

/-- Projected low-dimensional variable `z_j = (A_j)ᵀ *ᵥ x` in `Q j → ℝ`. -/
def projZ (P : MultidimJCCPProblem ι J S Q) (j : J) (x : ι → ℝ) : Q j → ℝ := (P.A j)ᵀ *ᵥ x

theorem projZ_def (P : MultidimJCCPProblem ι J S Q) : P.projZ = fun j x ↦ (P.A j)ᵀ *ᵥ x := by rfl

@[simp, grind =] theorem projZ_apply (P : MultidimJCCPProblem ι J S Q) (j : J) (x : ι → ℝ) :
    P.projZ j x = (P.A j)ᵀ *ᵥ x := by rfl

@[simp, grind =]
theorem rowVec_dotProduct [∀ j, Fintype (Q j)] (P : MultidimJCCPProblem ι J S Q)
    (j : J) (s : S) (x : ι → ℝ) :
    P.rowVec j s ⬝ᵥ x = P.aZero j ⬝ᵥ x + P.Ω j s ⬝ᵥ P.projZ j x := by
  rw [rowVec_eq, add_dotProduct, dotProduct_comm (P.A j *ᵥ P.Ω j s) x,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm ((P.A j)ᵀ *ᵥ x) (P.Ω j s), projZ_apply]

/-- Componentwise lower bound `z_{ji}^d = inf_{x ∈ X} (projZ j x) i` induced by `P.X`. -/
noncomputable def zLowerMulti (P : MultidimJCCPProblem ι J S Q) (j : J) (i : Q j) : ℝ :=
  sInf ((fun x ↦ P.projZ j x i) '' P.X)

theorem zLowerMulti_def (P : MultidimJCCPProblem ι J S Q) :
    P.zLowerMulti = fun j i ↦ sInf ((fun x ↦ P.projZ j x i) '' P.X) := by rfl

theorem zLowerMulti_apply (P : MultidimJCCPProblem ι J S Q) (j : J) (i : Q j) :
    P.zLowerMulti j i = sInf ((fun x ↦ P.projZ j x i) '' P.X) := by rfl

/-- Componentwise upper bound `z_{ji}^u = sup_{x ∈ X} (projZ j x) i` induced by `P.X`. -/
noncomputable def zUpperMulti (P : MultidimJCCPProblem ι J S Q) (j : J) (i : Q j) : ℝ :=
  sSup ((fun x ↦ P.projZ j x i) '' P.X)

theorem zUpperMulti_def (P : MultidimJCCPProblem ι J S Q) :
    P.zUpperMulti = fun j i ↦ sSup ((fun x ↦ P.projZ j x i) '' P.X) := by rfl

theorem zUpperMulti_apply (P : MultidimJCCPProblem ι J S Q) (j : J) (i : Q j) :
    P.zUpperMulti j i = sSup ((fun x ↦ P.projZ j x i) '' P.X) := by rfl

/-- Axis-aligned bounding box `B(z_j^d, z_j^u) = Set.Icc (zLowerMulti j) (zUpperMulti j)`. -/
noncomputable def boundingBox (P : MultidimJCCPProblem ι J S Q) (j : J) : Set (Q j → ℝ) :=
  Set.Icc (P.zLowerMulti j) (P.zUpperMulti j)

theorem boundingBox_def (P : MultidimJCCPProblem ι J S Q) :
    P.boundingBox = fun j ↦ Set.Icc (P.zLowerMulti j) (P.zUpperMulti j) := by rfl

@[simp, grind =] theorem mem_boundingBox_iff (P : MultidimJCCPProblem ι J S Q) (j : J)
    (z : Q j → ℝ) : z ∈ P.boundingBox j ↔ P.zLowerMulti j ≤ z ∧ z ≤ P.zUpperMulti j := by rfl

theorem boundingBox_eq_univ_pi (P : MultidimJCCPProblem ι J S Q) (j : J) :
    P.boundingBox j =
      Set.pi Set.univ fun i : Q j ↦ Set.Icc (P.zLowerMulti j i) (P.zUpperMulti j i) := by
  ext z; simp [Pi.le_def]

theorem zLowerMulti_le_projZ (P : MultidimJCCPProblem ι J S Q) (hX : IsCompact P.X)
    {x : ι → ℝ} (hx : x ∈ P.X) (j : J) (i : Q j) : P.zLowerMulti j i ≤ P.projZ j x i := by
  rw [zLowerMulti_apply]
  exact csInf_le (hX.image (continuous_mulVec_const (P.A j)ᵀ i)).bddBelow ⟨x, hx, rfl⟩

theorem projZ_le_zUpperMulti (P : MultidimJCCPProblem ι J S Q) (hX : IsCompact P.X)
    {x : ι → ℝ} (hx : x ∈ P.X) (j : J) (i : Q j) : P.projZ j x i ≤ P.zUpperMulti j i := by
  rw [zUpperMulti_apply]
  exact le_csSup (hX.image (continuous_mulVec_const (P.A j)ᵀ i)).bddAbove ⟨x, hx, rfl⟩

/-- Every deterministic decision vector `x ∈ P.X` projects into `P.boundingBox j` when `P.X` is
compact. -/
theorem projZ_mem_boundingBox (P : MultidimJCCPProblem ι J S Q) (hX : IsCompact P.X)
    {x : ι → ℝ} (hx : x ∈ P.X) (j : J) : P.projZ j x ∈ P.boundingBox j :=
  ⟨fun i ↦ P.zLowerMulti_le_projZ hX hx j i, fun i ↦ P.projZ_le_zUpperMulti hX hx j i⟩

theorem boundingBox_nonempty (P : MultidimJCCPProblem ι J S Q)
    (hX : IsCompact P.X) (hne : P.X.Nonempty) (j : J) : (P.boundingBox j).Nonempty := by
  rcases hne with ⟨x, hx⟩; exact ⟨P.projZ j x, P.projZ_mem_boundingBox hX hx j⟩

end ProjectionAndBounds

/-- Projection of a `Fin 1`-dimensional `MultidimJCCPProblem` back to `RankOneJCCPProblem`. -/
def toRankOneJCCPProblem {ι J S : Type*}
    (P : MultidimJCCPProblem ι J S (fun _ ↦ Fin 1)) : RankOneJCCPProblem ι J S :=
  ⟨P.f, P.X, P.aZero, fun j i ↦ P.A j i 0, fun j s ↦ P.Ω j s 0, P.b, P.p⟩

theorem toRankOneJCCPProblem_def {ι J S : Type*}
    (P : MultidimJCCPProblem ι J S (fun _ ↦ Fin 1)) :
    P.toRankOneJCCPProblem =
      ⟨P.f, P.X, P.aZero, fun j i ↦ P.A j i 0, fun j s ↦ P.Ω j s 0, P.b, P.p⟩ := by rfl

@[simp] theorem toRankOneJCCPProblem_rowVec {ι J S : Type*}
    (P : MultidimJCCPProblem ι J S (fun _ ↦ Fin 1)) :
    P.toRankOneJCCPProblem.rowVec = P.rowVec := by
  ext j s i; simp [toRankOneJCCPProblem, Matrix.mulVec, dotProduct, mul_comm]

@[simp] theorem toRankOneJCCPProblem_toSAAMIPProblem {ι J S : Type*}
    (P : MultidimJCCPProblem ι J S (fun _ ↦ Fin 1)) :
    P.toRankOneJCCPProblem.toSAAMIPProblem = P.toSAAMIPProblem := by
  rw [RankOneJCCPProblem.toSAAMIPProblem_def, toSAAMIPProblem_def, toRankOneJCCPProblem_rowVec]
  rfl

end MultidimJCCPProblem

namespace RankOneJCCPProblem

/-- Canonical embedding of a `RankOneJCCPProblem` into a `MultidimJCCPProblem` with
one-dimensional uncertainty factors `Q = fun _ ↦ Fin 1`. -/
def toMultidimJCCPProblem {ι J S : Type*} (P : RankOneJCCPProblem ι J S) :
    MultidimJCCPProblem ι J S (fun _ ↦ Fin 1) :=
  ⟨P.f, P.X, P.aZero, fun j ↦ Matrix.of fun i _ ↦ P.aHat j i, fun j s _ ↦ P.Ω j s, P.b, P.p⟩

theorem toMultidimJCCPProblem_def {ι J S : Type*} (P : RankOneJCCPProblem ι J S) :
    P.toMultidimJCCPProblem =
      ⟨P.f, P.X, P.aZero, fun j ↦ Matrix.of fun i _ ↦ P.aHat j i,
        fun j s _ ↦ P.Ω j s, P.b, P.p⟩ := by rfl

@[simp] theorem toMultidimJCCPProblem_rowVec {ι J S : Type*} (P : RankOneJCCPProblem ι J S) :
    P.toMultidimJCCPProblem.rowVec = P.rowVec := by
  ext j s i; simp [toMultidimJCCPProblem, Matrix.mulVec, dotProduct, mul_comm]

@[simp] theorem toMultidimJCCPProblem_toSAAMIPProblem {ι J S : Type*}
    (P : RankOneJCCPProblem ι J S) :
    P.toMultidimJCCPProblem.toSAAMIPProblem = P.toSAAMIPProblem := by
  rw [MultidimJCCPProblem.toSAAMIPProblem_def, toSAAMIPProblem_def, toMultidimJCCPProblem_rowVec]
  rfl

@[simp] theorem toMultidimJCCPProblem_projZ {ι J S : Type*} [Fintype ι]
    (P : RankOneJCCPProblem ι J S) (j : J) (x : ι → ℝ) (k : Fin 1) :
    P.toMultidimJCCPProblem.projZ j x k = P.aHat j ⬝ᵥ x := by
  simp [toMultidimJCCPProblem, Matrix.mulVec, dotProduct]

@[simp] theorem toMultidimJCCPProblem_zLowerMulti {ι J S : Type*} [Fintype ι]
    (P : RankOneJCCPProblem ι J S) (j : J) (k : Fin 1) :
    P.toMultidimJCCPProblem.zLowerMulti j k = P.zLower j := by
  have hX : P.toMultidimJCCPProblem.X = P.X := rfl
  simp [MultidimJCCPProblem.zLowerMulti_apply, zLower_apply, hX]

@[simp] theorem toMultidimJCCPProblem_zUpperMulti {ι J S : Type*} [Fintype ι]
    (P : RankOneJCCPProblem ι J S) (j : J) (k : Fin 1) :
    P.toMultidimJCCPProblem.zUpperMulti j k = P.zUpper j := by
  have hX : P.toMultidimJCCPProblem.X = P.X := rfl
  simp [MultidimJCCPProblem.zUpperMulti_apply, zUpper_apply, hX]

/-- Exact equivalence between `RankOneJCCPProblem` and `MultidimJCCPProblem` with
`Q = fun _ ↦ Fin 1`. -/
def equivMultidimFinOne (ι J S : Type*) :
    RankOneJCCPProblem ι J S ≃ MultidimJCCPProblem ι J S (fun _ ↦ Fin 1) where
  toFun := toMultidimJCCPProblem
  invFun := MultidimJCCPProblem.toRankOneJCCPProblem
  left_inv P := by ext : 1 <;> rfl
  right_inv P := by ext : 1 <;> first | rfl | (ext _ _ k; fin_cases k; rfl)

@[simp] theorem equivMultidimFinOne_apply {ι J S : Type*} (P : RankOneJCCPProblem ι J S) :
    equivMultidimFinOne ι J S P = P.toMultidimJCCPProblem := by rfl

@[simp] theorem equivMultidimFinOne_symm_apply {ι J S : Type*}
    (P : MultidimJCCPProblem ι J S (fun _ ↦ Fin 1)) :
    (equivMultidimFinOne ι J S).symm P = P.toRankOneJCCPProblem := by rfl

end RankOneJCCPProblem

/-! ### 2. $q$-Dimensional Hyperplane Scores, $k$-Envelopes, and Valid Inequality -/

/-- Evaluation `ω ⬝ᵥ z - b` of an affine hyperplane with normal vector `ω : D → ℝ` and intercept
shift `b : ℝ` at `z : D → ℝ`. -/
def affineHyperplaneEval {D : Type*} [Fintype D] (ω : D → ℝ) (b : ℝ) (z : D → ℝ) : ℝ :=
  ω ⬝ᵥ z - b

theorem affineHyperplaneEval_def {D : Type*} [Fintype D] :
    affineHyperplaneEval (D := D) = fun ω b z ↦ ω ⬝ᵥ z - b := by rfl

@[simp, grind =]
theorem affineHyperplaneEval_apply {D : Type*} [Fintype D] (ω : D → ℝ) (b : ℝ) (z : D → ℝ) :
    affineHyperplaneEval ω b z = ω ⬝ᵥ z - b := by rfl

theorem continuous_affineHyperplaneEval {D : Type*} [Fintype D] (ω : D → ℝ) (b : ℝ) :
    Continuous (affineHyperplaneEval ω b) := by
  rw [affineHyperplaneEval_def]; exact (continuous_dotProduct_left ω).sub continuous_const

theorem affineHyperplaneEval_finOne (ω : Fin 1 → ℝ) (b : ℝ) (z : Fin 1 → ℝ) :
    affineHyperplaneEval ω b z = affineLineEval (ω 0) b (z 0) := by
  simp [dotProduct]

section HyperplaneEnvelopeDefs
variable {D S : Type*} [Fintype D]

/-- Lower score of `pt : (D → ℝ) × ℝ`: number of hyperplanes lying strictly below `pt`. -/
noncomputable def lowerHyperplaneScore (Ω : S → D → ℝ) (b : S → ℝ) (pt : (D → ℝ) × ℝ) : ℕ :=
  Set.ncard {s : S | affineHyperplaneEval (Ω s) (b s) pt.1 < pt.2}

theorem lowerHyperplaneScore_def (Ω : S → D → ℝ) (b : S → ℝ) :
    lowerHyperplaneScore Ω b =
      fun pt ↦ Set.ncard {s : S | affineHyperplaneEval (Ω s) (b s) pt.1 < pt.2} := by rfl

@[simp, grind =]
theorem lowerHyperplaneScore_apply (Ω : S → D → ℝ) (b : S → ℝ) (pt : (D → ℝ) × ℝ) :
    lowerHyperplaneScore Ω b pt =
      Set.ncard {s : S | affineHyperplaneEval (Ω s) (b s) pt.1 < pt.2} := by rfl

/-- Upper score of `pt : (D → ℝ) × ℝ`: number of hyperplanes lying strictly above `pt`. -/
noncomputable def upperHyperplaneScore (Ω : S → D → ℝ) (b : S → ℝ) (pt : (D → ℝ) × ℝ) : ℕ :=
  Set.ncard {s : S | pt.2 < affineHyperplaneEval (Ω s) (b s) pt.1}

theorem upperHyperplaneScore_def (Ω : S → D → ℝ) (b : S → ℝ) :
    upperHyperplaneScore Ω b =
      fun pt ↦ Set.ncard {s : S | pt.2 < affineHyperplaneEval (Ω s) (b s) pt.1} := by rfl

@[simp, grind =]
theorem upperHyperplaneScore_apply (Ω : S → D → ℝ) (b : S → ℝ) (pt : (D → ℝ) × ℝ) :
    upperHyperplaneScore Ω b pt =
      Set.ncard {s : S | pt.2 < affineHyperplaneEval (Ω s) (b s) pt.1} := by rfl

/-- Point `pt` belongs to `(Ω, b)` if at least one hyperplane in the family contains `pt`. -/
def PointBelongsToHyperplanes (Ω : S → D → ℝ) (b : S → ℝ) (pt : (D → ℝ) × ℝ) : Prop :=
  ∃ s : S, pt.2 = affineHyperplaneEval (Ω s) (b s) pt.1

theorem pointBelongsToHyperplanes_def (Ω : S → D → ℝ) (b : S → ℝ) :
    PointBelongsToHyperplanes Ω b =
      fun pt ↦ ∃ s : S, pt.2 = affineHyperplaneEval (Ω s) (b s) pt.1 := by rfl

@[simp, grind =]
theorem pointBelongsToHyperplanes_iff (Ω : S → D → ℝ) (b : S → ℝ) (pt : (D → ℝ) × ℝ) :
    PointBelongsToHyperplanes Ω b pt ↔
      ∃ s : S, pt.2 = affineHyperplaneEval (Ω s) (b s) pt.1 := by rfl

/-- Geometric `k`-lower envelope (`k`-level) of the hyperplane family `(Ω, b)`. -/
def kLowerEnvelopeHyperplaneSet (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ) : Set ((D → ℝ) × ℝ) :=
  closure {pt | PointBelongsToHyperplanes Ω b pt ∧ lowerHyperplaneScore Ω b pt + 1 = k}

theorem kLowerEnvelopeHyperplaneSet_def (Ω : S → D → ℝ) (b : S → ℝ) :
    kLowerEnvelopeHyperplaneSet Ω b = fun k ↦
      closure {pt | PointBelongsToHyperplanes Ω b pt ∧ lowerHyperplaneScore Ω b pt + 1 = k} := by
  rfl

@[simp, grind =]
theorem mem_kLowerEnvelopeHyperplaneSet_iff (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ)
    (pt : (D → ℝ) × ℝ) :
    pt ∈ kLowerEnvelopeHyperplaneSet Ω b k ↔
      pt ∈ closure {q | PointBelongsToHyperplanes Ω b q ∧ lowerHyperplaneScore Ω b q + 1 = k} := by
  rfl

theorem isClosed_kLowerEnvelopeHyperplaneSet (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ) :
    IsClosed (kLowerEnvelopeHyperplaneSet Ω b k) := by
  rw [kLowerEnvelopeHyperplaneSet_def]; exact isClosed_closure

@[simp] theorem kLowerEnvelopeHyperplaneSet_zero (Ω : S → D → ℝ) (b : S → ℝ) :
    kLowerEnvelopeHyperplaneSet Ω b 0 = ∅ := by simp [kLowerEnvelopeHyperplaneSet_def]

/-- Geometric `k`-upper envelope of the hyperplane family `(Ω, b)`. -/
def kUpperEnvelopeHyperplaneSet (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ) : Set ((D → ℝ) × ℝ) :=
  closure {pt | PointBelongsToHyperplanes Ω b pt ∧ upperHyperplaneScore Ω b pt + 1 = k}

theorem kUpperEnvelopeHyperplaneSet_def (Ω : S → D → ℝ) (b : S → ℝ) :
    kUpperEnvelopeHyperplaneSet Ω b = fun k ↦
      closure {pt | PointBelongsToHyperplanes Ω b pt ∧ upperHyperplaneScore Ω b pt + 1 = k} := by
  rfl

@[simp, grind =]
theorem mem_kUpperEnvelopeHyperplaneSet_iff (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ)
    (pt : (D → ℝ) × ℝ) :
    pt ∈ kUpperEnvelopeHyperplaneSet Ω b k ↔
      pt ∈ closure {q | PointBelongsToHyperplanes Ω b q ∧ upperHyperplaneScore Ω b q + 1 = k} := by
  rfl

theorem isClosed_kUpperEnvelopeHyperplaneSet (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ) :
    IsClosed (kUpperEnvelopeHyperplaneSet Ω b k) := by
  rw [kUpperEnvelopeHyperplaneSet_def]; exact isClosed_closure

@[simp] theorem kUpperEnvelopeHyperplaneSet_zero (Ω : S → D → ℝ) (b : S → ℝ) :
    kUpperEnvelopeHyperplaneSet Ω b 0 = ∅ := by simp [kUpperEnvelopeHyperplaneSet_def]

/-- Order-statistic `k`-upper envelope function (`k`-th largest hyperplane value at `z`). -/
noncomputable def kUpperEnvelopeHyperplaneFun (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ)
    (z : D → ℝ) : ℝ :=
  sSup {t : ℝ | k ≤ Set.ncard {s : S | t ≤ affineHyperplaneEval (Ω s) (b s) z}}

theorem kUpperEnvelopeHyperplaneFun_def (Ω : S → D → ℝ) (b : S → ℝ) :
    kUpperEnvelopeHyperplaneFun Ω b = fun k z ↦
      sSup {t : ℝ | k ≤ Set.ncard {s : S | t ≤ affineHyperplaneEval (Ω s) (b s) z}} := by rfl

theorem kUpperEnvelopeHyperplaneFun_apply (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ) (z : D → ℝ) :
    kUpperEnvelopeHyperplaneFun Ω b k z =
      sSup {t : ℝ | k ≤ Set.ncard {s : S | t ≤ affineHyperplaneEval (Ω s) (b s) z}} := by rfl

@[simp] theorem kUpperEnvelopeHyperplaneFun_zero (Ω : S → D → ℝ) (b : S → ℝ) (z : D → ℝ) :
    kUpperEnvelopeHyperplaneFun Ω b 0 z = 0 := by simp [kUpperEnvelopeHyperplaneFun_apply]

/-- Order-statistic `k`-lower envelope function (`k`-th smallest hyperplane value at `z`). -/
noncomputable def kLowerEnvelopeHyperplaneFun (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ)
    (z : D → ℝ) : ℝ :=
  sInf {t : ℝ | k ≤ Set.ncard {s : S | affineHyperplaneEval (Ω s) (b s) z ≤ t}}

theorem kLowerEnvelopeHyperplaneFun_def (Ω : S → D → ℝ) (b : S → ℝ) :
    kLowerEnvelopeHyperplaneFun Ω b = fun k z ↦
      sInf {t : ℝ | k ≤ Set.ncard {s : S | affineHyperplaneEval (Ω s) (b s) z ≤ t}} := by rfl

theorem kLowerEnvelopeHyperplaneFun_apply (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ) (z : D → ℝ) :
    kLowerEnvelopeHyperplaneFun Ω b k z =
      sInf {t : ℝ | k ≤ Set.ncard {s : S | affineHyperplaneEval (Ω s) (b s) z ≤ t}} := by rfl

@[simp] theorem kLowerEnvelopeHyperplaneFun_zero (Ω : S → D → ℝ) (b : S → ℝ) (z : D → ℝ) :
    kLowerEnvelopeHyperplaneFun Ω b 0 z = 0 := by simp [kLowerEnvelopeHyperplaneFun_apply]

private lemma kUpperEnvelopeHyperplaneFun_eq_line (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ)
    (z : D → ℝ) :
    kUpperEnvelopeHyperplaneFun Ω b k z = kUpperEnvelopeFun (fun s ↦ Ω s ⬝ᵥ z) b k 1 := by
  simp [kUpperEnvelopeHyperplaneFun_apply, kUpperEnvelopeFun_apply]

private lemma kLowerEnvelopeHyperplaneFun_eq_line (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ)
    (z : D → ℝ) :
    kLowerEnvelopeHyperplaneFun Ω b k z = kLowerEnvelopeFun (fun s ↦ Ω s ⬝ᵥ z) b k 1 := by
  simp [kLowerEnvelopeHyperplaneFun_apply, kLowerEnvelopeFun_apply]

end HyperplaneEnvelopeDefs

section HyperplaneEnvelopesFintype
variable {D S : Type*} [Fintype D] [Fintype S]

theorem lowerHyperplaneScore_add_onHyperplane_add_upperHyperplaneScore
    (Ω : S → D → ℝ) (b : S → ℝ) (pt : (D → ℝ) × ℝ) :
    lowerHyperplaneScore Ω b pt +
        Set.ncard {s : S | pt.2 = affineHyperplaneEval (Ω s) (b s) pt.1} +
        upperHyperplaneScore Ω b pt = Fintype.card S := by
  simpa [lowerHyperplaneScore_apply, upperHyperplaneScore_apply, lowerLineScore_apply,
    upperLineScore_apply, pointLiesOnLine_iff] using
    lowerLineScore_add_onLine_add_upperLineScore (fun s ↦ Ω s ⬝ᵥ pt.1) b (1, pt.2)

@[simp] theorem kUpperEnvelopeHyperplaneFun_of_card_lt (Ω : S → D → ℝ) (b : S → ℝ)
    {k : ℕ} (hk : Fintype.card S < k) (z : D → ℝ) :
    kUpperEnvelopeHyperplaneFun Ω b k z = 0 := by
  rw [kUpperEnvelopeHyperplaneFun_eq_line]; exact kUpperEnvelopeFun_of_card_lt _ b hk 1

@[simp] theorem kLowerEnvelopeHyperplaneFun_of_card_lt (Ω : S → D → ℝ) (b : S → ℝ)
    {k : ℕ} (hk : Fintype.card S < k) (z : D → ℝ) :
    kLowerEnvelopeHyperplaneFun Ω b k z = 0 := by
  rw [kLowerEnvelopeHyperplaneFun_eq_line]; exact kLowerEnvelopeFun_of_card_lt _ b hk 1

theorem le_kUpperEnvelopeHyperplaneFun_iff (Ω : S → D → ℝ) (b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : D → ℝ) (t : ℝ) :
    t ≤ kUpperEnvelopeHyperplaneFun Ω b k z ↔
      k ≤ Set.ncard {s : S | t ≤ affineHyperplaneEval (Ω s) (b s) z} := by
  rw [kUpperEnvelopeHyperplaneFun_eq_line, le_kUpperEnvelopeFun_iff _ b hk1 hk2]; simp

theorem kUpperEnvelopeHyperplaneFun_le_iff (Ω : S → D → ℝ) (b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : D → ℝ) (t : ℝ) :
    kUpperEnvelopeHyperplaneFun Ω b k z ≤ t ↔
      Set.ncard {s : S | t < affineHyperplaneEval (Ω s) (b s) z} < k := by
  rw [kUpperEnvelopeHyperplaneFun_eq_line, kUpperEnvelopeFun_le_iff _ b hk1 hk2]; simp

theorem exists_eq_kUpperEnvelopeHyperplaneFun (Ω : S → D → ℝ) (b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : D → ℝ) :
    ∃ s : S, kUpperEnvelopeHyperplaneFun Ω b k z = affineHyperplaneEval (Ω s) (b s) z := by
  rw [kUpperEnvelopeHyperplaneFun_eq_line]
  simpa using exists_eq_kUpperEnvelopeFun (fun s ↦ Ω s ⬝ᵥ z) b hk1 hk2 1

theorem kLowerEnvelopeHyperplaneFun_eq_kUpperEnvelopeHyperplaneFun (Ω : S → D → ℝ) (b : S → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : D → ℝ) :
    kLowerEnvelopeHyperplaneFun Ω b k z =
      kUpperEnvelopeHyperplaneFun Ω b (Fintype.card S + 1 - k) z := by
  rw [kLowerEnvelopeHyperplaneFun_eq_line, kUpperEnvelopeHyperplaneFun_eq_line]
  exact kLowerEnvelopeFun_eq_kUpperEnvelopeFun (fun s ↦ Ω s ⬝ᵥ z) b hk1 hk2 1

theorem kLowerEnvelopeHyperplaneFun_le_iff (Ω : S → D → ℝ) (b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : D → ℝ) (t : ℝ) :
    kLowerEnvelopeHyperplaneFun Ω b k z ≤ t ↔
      k ≤ Set.ncard {s : S | affineHyperplaneEval (Ω s) (b s) z ≤ t} := by
  rw [kLowerEnvelopeHyperplaneFun_eq_line, kLowerEnvelopeFun_le_iff _ b hk1 hk2]; simp

theorem le_kLowerEnvelopeHyperplaneFun_iff (Ω : S → D → ℝ) (b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : D → ℝ) (t : ℝ) :
    t ≤ kLowerEnvelopeHyperplaneFun Ω b k z ↔
      Set.ncard {s : S | affineHyperplaneEval (Ω s) (b s) z < t} < k := by
  rw [kLowerEnvelopeHyperplaneFun_eq_line, le_kLowerEnvelopeFun_iff _ b hk1 hk2]; simp

theorem exists_eq_kLowerEnvelopeHyperplaneFun (Ω : S → D → ℝ) (b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : D → ℝ) :
    ∃ s : S, kLowerEnvelopeHyperplaneFun Ω b k z = affineHyperplaneEval (Ω s) (b s) z := by
  rw [kLowerEnvelopeHyperplaneFun_eq_line]
  simpa using exists_eq_kLowerEnvelopeFun (fun s ↦ Ω s ⬝ᵥ z) b hk1 hk2 1

theorem kUpperEnvelopeHyperplaneFun_antitone (Ω : S → D → ℝ) (b : S → ℝ)
    {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ Fintype.card S) (z : D → ℝ) :
    kUpperEnvelopeHyperplaneFun Ω b k₂ z ≤ kUpperEnvelopeHyperplaneFun Ω b k₁ z := by
  rw [le_kUpperEnvelopeHyperplaneFun_iff Ω b hk1 (hk12.trans hk2)]
  exact hk12.trans ((le_kUpperEnvelopeHyperplaneFun_iff Ω b (hk1.trans hk12) hk2 z _).mp le_rfl)

theorem kLowerEnvelopeHyperplaneFun_le_kUpperEnvelopeHyperplaneFun (Ω : S → D → ℝ) (b : S → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ Fintype.card S) (z : D → ℝ) :
    kLowerEnvelopeHyperplaneFun Ω b k z ≤ kUpperEnvelopeHyperplaneFun Ω b k z := by
  rw [kLowerEnvelopeHyperplaneFun_eq_kUpperEnvelopeHyperplaneFun Ω b hk1 (by omega)]
  exact kUpperEnvelopeHyperplaneFun_antitone Ω b hk1 (by omega) (by omega) z

omit [Fintype S] in
/-- Continuity of `z ↦ kUpperEnvelopeHyperplaneFun Ω b k z` on `D → ℝ`. -/
theorem continuous_kUpperEnvelopeHyperplaneFun [Finite S] (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ) :
    Continuous (kUpperEnvelopeHyperplaneFun Ω b k) := by
  let _ : Fintype S := Fintype.ofFinite S
  classical
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show kUpperEnvelopeHyperplaneFun Ω b 0 = fun _ ↦ 0 from
        funext (kUpperEnvelopeHyperplaneFun_zero Ω b)]
    exact continuous_const
  · rcases lt_or_ge (Fintype.card S) k with hk | hk2
    · rw [show kUpperEnvelopeHyperplaneFun Ω b k = fun _ ↦ 0 from
          funext (kUpperEnvelopeHyperplaneFun_of_card_lt Ω b hk)]
      exact continuous_const
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      let F := (Finset.univ : Finset S).powersetCard k
      have hF : F.attach.Nonempty :=
        Finset.attach_nonempty_iff.mpr (Finset.powersetCard_nonempty.mpr (by simpa using hk2))
      have hminimax : ∀ z : D → ℝ, kUpperEnvelopeHyperplaneFun Ω b k z =
          F.attach.sup' hF (fun T ↦
            T.1.inf' (Finset.card_pos.mp (by have hc := (Finset.mem_powersetCard.mp T.2).2; omega))
              (fun s ↦ affineHyperplaneEval (Ω s) (b s) z)) := by
        intro z
        let g : {T // T ∈ F} → ℝ := fun T ↦
          T.1.inf' (Finset.card_pos.mp (by have hc := (Finset.mem_powersetCard.mp T.2).2; omega))
            (fun s ↦ affineHyperplaneEval (Ω s) (b s) z)
        apply le_antisymm
        · rw [kUpperEnvelopeHyperplaneFun_le_iff Ω b hk1 hk2]
          by_contra! hge
          rw [ncard_setOf_eq_card_filter_multi] at hge
          obtain ⟨T, hTU, hc⟩ := Finset.exists_subset_card_eq hge
          have hTF : T ∈ F := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hc⟩
          have hle : g ⟨T, hTF⟩ ≤ F.attach.sup' hF g :=
            Finset.le_sup' g (Finset.mem_attach F ⟨T, hTF⟩)
          have hlt : F.attach.sup' hF g < g ⟨T, hTF⟩ :=
            (Finset.lt_inf'_iff _).mpr fun s hs ↦ (Finset.mem_filter.mp (hTU hs)).2
          exact (hle.trans_lt hlt).false
        · rw [le_kUpperEnvelopeHyperplaneFun_iff Ω b hk1 hk2, ncard_setOf_eq_card_filter_multi]
          obtain ⟨⟨T, hTF⟩, _, hsup⟩ := Finset.exists_mem_eq_sup' hF g
          rw [hsup]
          have hc : T.card = k := (Finset.mem_powersetCard.mp hTF).2
          exact hc ▸ Finset.card_le_card fun s hs ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ s, Finset.inf'_le _ hs⟩
      rw [funext hminimax]
      exact Continuous.finset_sup'_apply _ fun T _ ↦
        Continuous.finset_inf'_apply _ fun s _ ↦ continuous_affineHyperplaneEval (Ω s) (b s)

omit [Fintype S] in
/-- Continuity of `z ↦ kLowerEnvelopeHyperplaneFun Ω b k z` on `D → ℝ`. -/
theorem continuous_kLowerEnvelopeHyperplaneFun [Finite S] (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ) :
    Continuous (kLowerEnvelopeHyperplaneFun Ω b k) := by
  let _ : Fintype S := Fintype.ofFinite S
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show kLowerEnvelopeHyperplaneFun Ω b 0 = fun _ ↦ 0 from
        funext (kLowerEnvelopeHyperplaneFun_zero Ω b)]
    exact continuous_const
  · rcases lt_or_ge (Fintype.card S) k with hk | hk2
    · rw [show kLowerEnvelopeHyperplaneFun Ω b k = fun _ ↦ 0 from
          funext (kLowerEnvelopeHyperplaneFun_of_card_lt Ω b hk)]
      exact continuous_const
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      rw [show kLowerEnvelopeHyperplaneFun Ω b k =
          kUpperEnvelopeHyperplaneFun Ω b (Fintype.card S + 1 - k) from
        funext (kLowerEnvelopeHyperplaneFun_eq_kUpperEnvelopeHyperplaneFun Ω b hk1 hk2)]
      exact continuous_kUpperEnvelopeHyperplaneFun Ω b (Fintype.card S + 1 - k)

omit [Fintype S] in
private lemma affineHyperplaneEval_neg (Ω : S → D → ℝ) (b : S → ℝ) (s : S) (z : D → ℝ) :
    affineHyperplaneEval ((-Ω) s) ((-b) s) z = -affineHyperplaneEval (Ω s) (b s) z := by
  simp only [affineHyperplaneEval_apply, Pi.neg_apply, neg_dotProduct]; ring

private lemma kLowerEnvelopeHyperplaneFun_eq_neg_upper (Ω : S → D → ℝ) (b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (z : D → ℝ) :
    kLowerEnvelopeHyperplaneFun Ω b k z = -kUpperEnvelopeHyperplaneFun (-Ω) (-b) k z := by
  let u := kUpperEnvelopeHyperplaneFun (-Ω) (-b) k z
  apply le_antisymm
  · rw [kLowerEnvelopeHyperplaneFun_le_iff Ω b hk1 hk2]
    have h := (le_kUpperEnvelopeHyperplaneFun_iff (-Ω) (-b) hk1 hk2 z u).mp le_rfl
    have heq : {s : S | affineHyperplaneEval (Ω s) (b s) z ≤ -u} =
        {s : S | u ≤ affineHyperplaneEval ((-Ω) s) ((-b) s) z} := by
      ext s; simp only [Set.mem_ofPred, affineHyperplaneEval_neg]; exact le_neg
    rwa [heq]
  · rw [le_kLowerEnvelopeHyperplaneFun_iff Ω b hk1 hk2]
    have h := (kUpperEnvelopeHyperplaneFun_le_iff (-Ω) (-b) hk1 hk2 z u).mp le_rfl
    have heq : {s : S | affineHyperplaneEval (Ω s) (b s) z < -u} =
        {s : S | u < affineHyperplaneEval ((-Ω) s) ((-b) s) z} := by
      ext s; simp only [Set.mem_ofPred, affineHyperplaneEval_neg]; exact lt_neg
    rwa [heq]

theorem eq_kUpperEnvelopeHyperplaneFun_of_upperHyperplaneScore (Ω : S → D → ℝ) (b : S → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) {pt : (D → ℝ) × ℝ}
    (hmem : PointBelongsToHyperplanes Ω b pt) (hscore : upperHyperplaneScore Ω b pt + 1 = k) :
    pt.2 = kUpperEnvelopeHyperplaneFun Ω b k pt.1 := by
  apply le_antisymm
  · rw [le_kUpperEnvelopeHyperplaneFun_iff Ω b hk1 hk2]
    rcases (pointBelongsToHyperplanes_iff Ω b pt).mp hmem with ⟨s₀, hs₀⟩
    let U : Set S := {s : S | pt.2 < affineHyperplaneEval (Ω s) (b s) pt.1}
    have hs₀_not : s₀ ∉ U := by simp [U, hs₀]
    have hcard : (insert s₀ U).ncard = k := by
      rw [Set.ncard_insert_of_notMem hs₀_not (Set.toFinite U)]
      rw [upperHyperplaneScore_apply] at hscore; exact hscore
    refine hcard ▸ Set.ncard_le_ncard fun s hs ↦ ?_
    rcases Set.mem_insert_iff.mp hs with rfl | (hlt : pt.2 < _)
    · exact hs₀.le
    · exact hlt.le
  · rw [kUpperEnvelopeHyperplaneFun_le_iff Ω b hk1 hk2]
    rw [upperHyperplaneScore_apply] at hscore; omega

theorem eq_kLowerEnvelopeHyperplaneFun_of_lowerHyperplaneScore (Ω : S → D → ℝ) (b : S → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) {pt : (D → ℝ) × ℝ}
    (hmem : PointBelongsToHyperplanes Ω b pt) (hscore : lowerHyperplaneScore Ω b pt + 1 = k) :
    pt.2 = kLowerEnvelopeHyperplaneFun Ω b k pt.1 := by
  have hmem' : PointBelongsToHyperplanes (-Ω) (-b) (pt.1, -pt.2) := by
    rcases (pointBelongsToHyperplanes_iff Ω b pt).mp hmem with ⟨s, hs⟩
    exact ⟨s, by rw [affineHyperplaneEval_neg, ← hs]⟩
  have hset : {s : S | -pt.2 < affineHyperplaneEval ((-Ω) s) ((-b) s) pt.1} =
      {s : S | affineHyperplaneEval (Ω s) (b s) pt.1 < pt.2} := by
    ext s; simp only [Set.mem_ofPred, affineHyperplaneEval_neg, neg_lt_neg_iff]
  have hscore' : upperHyperplaneScore (-Ω) (-b) (pt.1, -pt.2) + 1 = k := by
    rw [upperHyperplaneScore_apply]; dsimp only; rw [hset]
    rw [lowerHyperplaneScore_apply] at hscore; exact hscore
  have heq := eq_kUpperEnvelopeHyperplaneFun_of_upperHyperplaneScore (-Ω) (-b) hk1 hk2 hmem' hscore'
  rw [kLowerEnvelopeHyperplaneFun_eq_neg_upper Ω b hk1 hk2]; dsimp at heq; linarith

theorem kUpperEnvelopeHyperplaneSet_subset_graph (Ω : S → D → ℝ) (b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    kUpperEnvelopeHyperplaneSet Ω b k ⊆
      {pt : (D → ℝ) × ℝ | pt.2 = kUpperEnvelopeHyperplaneFun Ω b k pt.1} := by
  rw [kUpperEnvelopeHyperplaneSet_def]
  exact closure_minimal
    (fun _ ⟨hm, hs⟩ ↦ eq_kUpperEnvelopeHyperplaneFun_of_upperHyperplaneScore Ω b hk1 hk2 hm hs)
    (isClosed_eq continuous_snd
      ((continuous_kUpperEnvelopeHyperplaneFun Ω b k).comp continuous_fst))

theorem kLowerEnvelopeHyperplaneSet_subset_graph (Ω : S → D → ℝ) (b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    kLowerEnvelopeHyperplaneSet Ω b k ⊆
      {pt : (D → ℝ) × ℝ | pt.2 = kLowerEnvelopeHyperplaneFun Ω b k pt.1} := by
  rw [kLowerEnvelopeHyperplaneSet_def]
  exact closure_minimal
    (fun _ ⟨hm, hs⟩ ↦ eq_kLowerEnvelopeHyperplaneFun_of_lowerHyperplaneScore Ω b hk1 hk2 hm hs)
    (isClosed_eq continuous_snd
      ((continuous_kLowerEnvelopeHyperplaneFun Ω b k).comp continuous_fst))

omit [Fintype S] in
private lemma dense_injective_hyperplane_eval [Finite S] {Ω : S → D → ℝ} {b : S → ℝ}
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s)) :
    Dense {z : D → ℝ | Function.Injective fun s : S ↦ affineHyperplaneEval (Ω s) (b s) z} := by
  let _ : Fintype S := Fintype.ofFinite S
  classical
  let P : Finset (S × S) := Finset.univ.filter (fun p : S × S ↦ p.1 ≠ p.2)
  let U : S × S → Set (D → ℝ) := fun p ↦
    {z : D → ℝ | affineHyperplaneEval (Ω p.1) (b p.1) z ≠ affineHyperplaneEval (Ω p.2) (b p.2) z}
  have heq : {z : D → ℝ | Function.Injective fun s : S ↦ affineHyperplaneEval (Ω s) (b s) z} =
      ⋂ p ∈ P, U p := by
    ext z
    simp only [Set.mem_ofPred, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, P, U]
    exact ⟨fun h ⟨s₁, s₂⟩ hne heval ↦ hne (h heval),
      fun h s₁ s₂ heval ↦ by_contra fun hne ↦ h (s₁, s₂) hne heval⟩
  rw [heq]
  refine dense_biInter_of_isOpen P (fun p _ ↦ isOpen_ne_fun
    (continuous_affineHyperplaneEval (Ω p.1) (b p.1))
    (continuous_affineHyperplaneEval (Ω p.2) (b p.2))) fun ⟨s₁, s₂⟩ hp ↦ ?_
  have hne : s₁ ≠ s₂ := (Finset.mem_filter.mp hp).2
  rw [dense_iff_inter_open]
  intro O hO ⟨z, hzO⟩
  by_cases hzU : z ∈ U (s₁, s₂)
  · exact ⟨z, hzO, hzU⟩
  · simp only [U, Set.mem_ofPred, not_not, affineHyperplaneEval_apply] at hzU
    have hω : Ω s₁ ≠ Ω s₂ := fun hωeq ↦ hne <| hinj <| Prod.ext hωeq (by rw [hωeq] at hzU; linarith)
    obtain ⟨d, hd⟩ := Function.ne_iff.mp hω
    let γ : ℝ → (D → ℝ) := fun t ↦ z + t • Pi.single d 1
    have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hO.preimage hγ) 0 (by simp [γ, hzO])
    have hmem : ε / 2 ∈ γ ⁻¹' O := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    refine ⟨γ (ε / 2), hmem, ?_⟩
    simp only [U, Set.mem_ofPred, affineHyperplaneEval_apply, γ, dotProduct_add, dotProduct_smul,
      dotProduct_single, mul_one, smul_eq_mul]
    intro heq_eval
    rcases mul_eq_zero.mp (by linarith : (ε / 2) * (Ω s₁ d - Ω s₂ d) = 0) with hε0 | hd0
    · linarith
    · exact hd (sub_eq_zero.mp hd0)

private lemma upperHyperplaneScore_of_injective_eval (Ω : S → D → ℝ) (b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) {z : D → ℝ}
    (hinj : Function.Injective fun s : S ↦ affineHyperplaneEval (Ω s) (b s) z) :
    upperHyperplaneScore Ω b (z, kUpperEnvelopeHyperplaneFun Ω b k z) + 1 = k := by
  set t := kUpperEnvelopeHyperplaneFun Ω b k z
  obtain ⟨s₀, hs₀⟩ := exists_eq_kUpperEnvelopeHyperplaneFun Ω b hk1 hk2 z
  have hlt := (kUpperEnvelopeHyperplaneFun_le_iff Ω b hk1 hk2 z t).mp le_rfl
  have hge := (le_kUpperEnvelopeHyperplaneFun_iff Ω b hk1 hk2 z t).mp le_rfl
  have heq_set : {s : S | t ≤ affineHyperplaneEval (Ω s) (b s) z} =
      insert s₀ {s : S | t < affineHyperplaneEval (Ω s) (b s) z} := by
    ext s; simp only [Set.mem_ofPred, Set.mem_insert_iff]
    exact ⟨fun hle ↦ (eq_or_lt_of_le hle).imp (fun h ↦ hinj (h.symm.trans hs₀)) id,
      fun h ↦ h.elim (fun e ↦ e ▸ hs₀.le) le_of_lt⟩
  have hs₀_not : s₀ ∉ {s : S | t < affineHyperplaneEval (Ω s) (b s) z} :=
    fun hm ↦ (lt_irrefl t) (hm.trans_eq hs₀.symm)
  rw [heq_set, Set.ncard_insert_of_notMem hs₀_not (Set.toFinite _)] at hge
  rw [upperHyperplaneScore_apply]; dsimp; omega

private lemma lowerHyperplaneScore_of_injective_eval (Ω : S → D → ℝ) (b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) {z : D → ℝ}
    (hinj : Function.Injective fun s : S ↦ affineHyperplaneEval (Ω s) (b s) z) :
    lowerHyperplaneScore Ω b (z, kLowerEnvelopeHyperplaneFun Ω b k z) + 1 = k := by
  have hinj' : Function.Injective fun s : S ↦ affineHyperplaneEval ((-Ω) s) ((-b) s) z := by
    intro s₁ s₂ h; dsimp only at h
    rw [affineHyperplaneEval_neg, affineHyperplaneEval_neg] at h; exact hinj (by linarith)
  have hu := upperHyperplaneScore_of_injective_eval (-Ω) (-b) hk1 hk2 hinj'
  have hset : {s : S | affineHyperplaneEval (Ω s) (b s) z < kLowerEnvelopeHyperplaneFun Ω b k z} =
      {s : S | kUpperEnvelopeHyperplaneFun (-Ω) (-b) k z <
        affineHyperplaneEval ((-Ω) s) ((-b) s) z} := by
    ext s; simp only [Set.mem_ofPred, kLowerEnvelopeHyperplaneFun_eq_neg_upper Ω b hk1 hk2,
      affineHyperplaneEval_neg]
    exact lt_neg
  rw [lowerHyperplaneScore_apply]; dsimp only; rw [hset]
  rw [upperHyperplaneScore_apply] at hu; exact hu

/-- When all hyperplanes `(Ω s, b s)` are pairwise distinct and `1 ≤ k ≤ Fintype.card S`, the
geometric `k`-upper envelope equals the graph of `kUpperEnvelopeHyperplaneFun Ω b k`. -/
theorem kUpperEnvelopeHyperplaneSet_eq_graph (Ω : S → D → ℝ) (b : S → ℝ)
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    kUpperEnvelopeHyperplaneSet Ω b k =
      {pt : (D → ℝ) × ℝ | pt.2 = kUpperEnvelopeHyperplaneFun Ω b k pt.1} := by
  apply Set.Subset.antisymm (kUpperEnvelopeHyperplaneSet_subset_graph Ω b hk1 hk2)
  have huniv : Set.univ ⊆
      (fun z : D → ℝ ↦ (z, kUpperEnvelopeHyperplaneFun Ω b k z)) ⁻¹'
        kUpperEnvelopeHyperplaneSet Ω b k := by
    rw [← (dense_injective_hyperplane_eval hinj).closure_eq]
    refine closure_minimal (fun z hz ↦ subset_closure
      ⟨(pointBelongsToHyperplanes_iff Ω b _).mpr
          (exists_eq_kUpperEnvelopeHyperplaneFun Ω b hk1 hk2 z),
        upperHyperplaneScore_of_injective_eval Ω b hk1 hk2 hz⟩)
      ((isClosed_kUpperEnvelopeHyperplaneSet Ω b k).preimage
        (continuous_id.prodMk (continuous_kUpperEnvelopeHyperplaneFun Ω b k)))
  rintro ⟨z, t⟩ ht; dsimp at ht; subst ht; exact huniv (Set.mem_univ z)

/-- When all hyperplanes `(Ω s, b s)` are pairwise distinct and `1 ≤ k ≤ Fintype.card S`, the
geometric `k`-lower envelope equals the graph of `kLowerEnvelopeHyperplaneFun Ω b k`. -/
theorem kLowerEnvelopeHyperplaneSet_eq_graph (Ω : S → D → ℝ) (b : S → ℝ)
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    kLowerEnvelopeHyperplaneSet Ω b k =
      {pt : (D → ℝ) × ℝ | pt.2 = kLowerEnvelopeHyperplaneFun Ω b k pt.1} := by
  apply Set.Subset.antisymm (kLowerEnvelopeHyperplaneSet_subset_graph Ω b hk1 hk2)
  have huniv : Set.univ ⊆
      (fun z : D → ℝ ↦ (z, kLowerEnvelopeHyperplaneFun Ω b k z)) ⁻¹'
        kLowerEnvelopeHyperplaneSet Ω b k := by
    rw [← (dense_injective_hyperplane_eval hinj).closure_eq]
    refine closure_minimal (fun z hz ↦ subset_closure
      ⟨(pointBelongsToHyperplanes_iff Ω b _).mpr
          (exists_eq_kLowerEnvelopeHyperplaneFun Ω b hk1 hk2 z),
        lowerHyperplaneScore_of_injective_eval Ω b hk1 hk2 hz⟩)
      ((isClosed_kLowerEnvelopeHyperplaneSet Ω b k).preimage
        (continuous_id.prodMk (continuous_kLowerEnvelopeHyperplaneFun Ω b k)))
  rintro ⟨z, t⟩ ht; dsimp at ht; subst ht; exact huniv (Set.mem_univ z)

end HyperplaneEnvelopesFintype

namespace MultidimJCCPProblem

section ValidInequality
variable {ι J S : Type*} {Q : J → Type*} [Fintype ι] [Fintype S] [∀ j, Fintype (Q j)]

/-- Multidimensional valid inequality: for any Big-$M$ constants `M` and any `(x, y)` feasible
for `P.toSAAMIPProblem`, the `(P.p + 1)`-upper hyperplane envelope at `P.projZ j x` satisfies
`kUpperEnvelopeHyperplaneFun (P.Ω j) (P.b j) (P.p + 1) (P.projZ j x) + (x ⬝ᵥ P.aZero j) ≤ 0`. -/
theorem upperEnvelopeHyperplane_valid_of_isMIPFeasible (P : MultidimJCCPProblem ι J S Q) (j : J)
    {M : J → S → ℝ} {x : ι → ℝ} {y : S → ℝ}
    (hp : P.p < Fintype.card S) (hfeas : P.toSAAMIPProblem.IsMIPFeasible M x y) :
    kUpperEnvelopeHyperplaneFun (P.Ω j) (P.b j) (P.p + 1) (P.projZ j x) + (x ⬝ᵥ P.aZero j) ≤ 0 := by
  classical
  rcases (SAAMIPProblem.isMIPFeasible_iff P.toSAAMIPProblem M x y).mp hfeas with
    ⟨_, hbigM, hsum, hbin⟩
  by_contra! hgt
  set z := P.projZ j x
  set u := kUpperEnvelopeHyperplaneFun (P.Ω j) (P.b j) (P.p + 1) z
  have hcard : P.p + 1 ≤ Set.ncard {s : S | u ≤ affineHyperplaneEval (P.Ω j s) (P.b j s) z} :=
    (le_kUpperEnvelopeHyperplaneFun_iff (P.Ω j) (P.b j) (by omega) (by omega) z u).mp le_rfl
  rw [ncard_setOf_eq_card_filter_multi] at hcard
  let T : Finset S := Finset.univ.filter
    (fun s ↦ u ≤ affineHyperplaneEval (P.Ω j s) (P.b j s) z)
  have hy_one : ∀ s ∈ T, y s = 1 := fun s hs ↦ by
    have hle : u ≤ P.Ω j s ⬝ᵥ z - P.b j s := by
      simpa [affineHyperplaneEval_apply] using (Finset.mem_filter.mp hs).2
    have hrow := hbigM j s
    simp only [toSAAMIPProblem_a, toSAAMIPProblem_b, rowVec_dotProduct,
      dotProduct_comm (P.aZero j) x] at hrow
    have hpos : 0 < M j s * y s := by linarith
    exact (hbin s).eq_one_of_ne_zero fun hy0 ↦
      lt_irrefl (0 : ℝ) (by rw [hy0, mul_zero] at hpos; exact hpos)
  have hsum_ge : ((P.p + 1 : ℕ) : ℝ) ≤ ∑ s : S, y s := calc
    ((P.p + 1 : ℕ) : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hcard
    _ = ∑ _s ∈ T, (1 : ℝ) := by simp
    _ = ∑ s ∈ T, y s := Finset.sum_congr rfl fun s hs ↦ (hy_one s hs).symm
    _ ≤ ∑ s : S, y s := Finset.sum_le_univ_sum_of_nonneg fun s ↦ (hbin s).nonneg
  simp only [toSAAMIPProblem_p] at hsum; push_cast at hsum_ge; linarith

theorem upperEnvelopeHyperplane_valid_of_mem_feasibleRegion (P : MultidimJCCPProblem ι J S Q)
    (j : J) {x : ι → ℝ} (hp : P.p < Fintype.card S) (hx : x ∈ P.toSAAMIPProblem.feasibleRegion) :
    kUpperEnvelopeHyperplaneFun (P.Ω j) (P.b j) (P.p + 1) (P.projZ j x) + (x ⬝ᵥ P.aZero j) ≤ 0 := by
  rcases (SAAMIPProblem.mem_feasibleRegion_iff P.toSAAMIPProblem x).mp hx with ⟨_, hviol⟩
  by_contra! hgt
  set z := P.projZ j x
  set u := kUpperEnvelopeHyperplaneFun (P.Ω j) (P.b j) (P.p + 1) z
  have hcard : P.p + 1 ≤ Set.ncard {s : S | u ≤ affineHyperplaneEval (P.Ω j s) (P.b j s) z} :=
    (le_kUpperEnvelopeHyperplaneFun_iff (P.Ω j) (P.b j) (by omega) (by omega) z u).mp le_rfl
  have hsub : {s : S | u ≤ affineHyperplaneEval (P.Ω j s) (P.b j s) z} ⊆
      {s : S | x ∉ P.toSAAMIPProblem.scenarioSet s} := by
    intro s (hle : u ≤ P.Ω j s ⬝ᵥ z - P.b j s) hmem
    have hsat := (SAAMIPProblem.mem_scenarioSet_iff P.toSAAMIPProblem s x).mp hmem j
    simp only [toSAAMIPProblem_a, toSAAMIPProblem_b, rowVec_dotProduct,
      dotProduct_comm (P.aZero j) x] at hsat
    linarith
  have hle := (hcard.trans (Set.ncard_le_ncard hsub)).trans hviol
  simp only [toSAAMIPProblem_p] at hle; omega

end ValidInequality

end MultidimJCCPProblem

/-! ### 3. The $k$-Belt, Its Exact Boundary, and the Odd-$|\Pi|$ Counterexample -/

section KBeltDefs
variable {D S : Type*} [Fintype D]

/-- The `k`-belt of a hyperplane family `(Ω, b)`: closure of the set of points in `(D → ℝ) × ℝ`
whose lower and upper hyperplane scores are both at least `k`. -/
def kBeltSet (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ) : Set ((D → ℝ) × ℝ) :=
  closure {pt | k ≤ lowerHyperplaneScore Ω b pt ∧ k ≤ upperHyperplaneScore Ω b pt}

theorem kBeltSet_def (Ω : S → D → ℝ) (b : S → ℝ) :
    kBeltSet Ω b =
      fun k ↦ closure {pt | k ≤ lowerHyperplaneScore Ω b pt ∧ k ≤ upperHyperplaneScore Ω b pt} := by
  rfl

@[simp, grind =]
theorem mem_kBeltSet_iff (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ) (pt : (D → ℝ) × ℝ) :
    pt ∈ kBeltSet Ω b k ↔
      pt ∈ closure {q | k ≤ lowerHyperplaneScore Ω b q ∧ k ≤ upperHyperplaneScore Ω b q} := by
  rfl

theorem isClosed_kBeltSet (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ) :
    IsClosed (kBeltSet Ω b k) := by rw [kBeltSet_def]; exact isClosed_closure

@[simp]
theorem kBeltSet_zero (Ω : S → D → ℝ) (b : S → ℝ) : kBeltSet Ω b 0 = Set.univ := by
  simp [kBeltSet_def]

theorem frontier_kBeltSet_zero (Ω : S → D → ℝ) (b : S → ℝ) :
    frontier (kBeltSet Ω b 0) = ∅ := by simp

theorem frontier_kBeltSet_zero_eq_union (Ω : S → D → ℝ) (b : S → ℝ) :
    frontier (kBeltSet Ω b 0) =
      kUpperEnvelopeHyperplaneSet Ω b 0 ∪ kLowerEnvelopeHyperplaneSet Ω b 0 := by simp

end KBeltDefs

section KBeltBoundary
variable {D S : Type*} [Fintype D] [Fintype S]

private lemma setOf_scores_ge_eq_Ioo_envelopes (Ω : S → D → ℝ) (b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    {pt : (D → ℝ) × ℝ | k ≤ lowerHyperplaneScore Ω b pt ∧ k ≤ upperHyperplaneScore Ω b pt} =
      {pt : (D → ℝ) × ℝ | kLowerEnvelopeHyperplaneFun Ω b k pt.1 < pt.2 ∧
        pt.2 < kUpperEnvelopeHyperplaneFun Ω b k pt.1} := by
  ext ⟨z, t⟩
  simp only [Set.mem_ofPred, lowerHyperplaneScore_apply, upperHyperplaneScore_apply]
  have h1 := le_kLowerEnvelopeHyperplaneFun_iff Ω b hk1 hk2 z t
  have h2 := kUpperEnvelopeHyperplaneFun_le_iff Ω b hk1 hk2 z t
  exact and_congr (not_lt.symm.trans ((not_congr h1.symm).trans not_le))
    (not_lt.symm.trans ((not_congr h2.symm).trans not_le))

private lemma strict_lt_envelopes_of_injective_eval (Ω : S → D → ℝ) (b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ Fintype.card S) {z : D → ℝ}
    (hinj : Function.Injective fun s : S ↦ affineHyperplaneEval (Ω s) (b s) z) :
    kLowerEnvelopeHyperplaneFun Ω b k z < kUpperEnvelopeHyperplaneFun Ω b k z := by
  refine lt_of_le_of_ne (kLowerEnvelopeHyperplaneFun_le_kUpperEnvelopeHyperplaneFun Ω b hk1 hk2 z)
    fun heq ↦ ?_
  let t := kUpperEnvelopeHyperplaneFun Ω b k z
  have hu : upperHyperplaneScore Ω b (z, t) + 1 = k :=
    upperHyperplaneScore_of_injective_eval Ω b hk1 (by omega) hinj
  have hl : lowerHyperplaneScore Ω b (z, t) + 1 = k := by
    change lowerHyperplaneScore Ω b (z, kUpperEnvelopeHyperplaneFun Ω b k z) + 1 = k
    rw [← heq]; exact lowerHyperplaneScore_of_injective_eval Ω b hk1 (by omega) hinj
  obtain ⟨s₀, hs₀⟩ := exists_eq_kUpperEnvelopeHyperplaneFun Ω b hk1 (by omega) z
  have hon : {s : S | (z, t).2 = affineHyperplaneEval (Ω s) (b s) (z, t).1} = {s₀} := by
    ext s; simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    exact ⟨fun hs ↦ hinj (hs.symm.trans hs₀), fun e ↦ e ▸ hs₀⟩
  have hsum := lowerHyperplaneScore_add_onHyperplane_add_upperHyperplaneScore Ω b (z, t)
  rw [hon, Set.ncard_singleton] at hsum; omega

private def kBeltOpenBand (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ) : Set ((D → ℝ) × ℝ) :=
  {pt | kLowerEnvelopeHyperplaneFun Ω b k pt.1 < pt.2 ∧
    pt.2 < kUpperEnvelopeHyperplaneFun Ω b k pt.1}

private def kBeltClosedBand (Ω : S → D → ℝ) (b : S → ℝ) (k : ℕ) : Set ((D → ℝ) × ℝ) :=
  {pt | kLowerEnvelopeHyperplaneFun Ω b k pt.1 ≤ pt.2 ∧
    pt.2 ≤ kUpperEnvelopeHyperplaneFun Ω b k pt.1}

/-- When all hyperplanes `(Ω s, b s)` are pairwise distinct, `1 ≤ k`, and `2 * k ≤ Fintype.card S`,
`kBeltSet Ω b k` equals the closed band between `kLowerEnvelopeHyperplaneFun` and
`kUpperEnvelopeHyperplaneFun`. -/
theorem kBeltSet_eq_Icc_envelopes (Ω : S → D → ℝ) (b : S → ℝ)
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ Fintype.card S) :
    kBeltSet Ω b k =
      {pt : (D → ℝ) × ℝ | kLowerEnvelopeHyperplaneFun Ω b k pt.1 ≤ pt.2 ∧
        pt.2 ≤ kUpperEnvelopeHyperplaneFun Ω b k pt.1} := by
  change kBeltSet Ω b k = kBeltClosedBand Ω b k
  rw [kBeltSet_def]; dsimp only
  rw [setOf_scores_ge_eq_Ioo_envelopes Ω b hk1 (by omega)]
  change closure (kBeltOpenBand Ω b k) = kBeltClosedBand Ω b k
  have hBandClosed : IsClosed (kBeltClosedBand Ω b k) :=
    (isClosed_le ((continuous_kLowerEnvelopeHyperplaneFun Ω b k).comp continuous_fst)
      continuous_snd).inter
      (isClosed_le continuous_snd
        ((continuous_kUpperEnvelopeHyperplaneFun Ω b k).comp continuous_fst))
  have hsub : kBeltOpenBand Ω b k ⊆ kBeltClosedBand Ω b k := fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩
  apply Set.Subset.antisymm (closure_minimal hsub hBandClosed)
  rintro ⟨z₀, t₀⟩ ⟨hLt₀, ht₀U⟩
  let φ : (D → ℝ) → ℝ := fun z ↦
    max (kLowerEnvelopeHyperplaneFun Ω b k z) (min t₀ (kUpperEnvelopeHyperplaneFun Ω b k z))
  have hφ_cont : Continuous φ :=
    (continuous_kLowerEnvelopeHyperplaneFun Ω b k).max
      (continuous_const.min (continuous_kUpperEnvelopeHyperplaneFun Ω b k))
  have hφ_z₀ : φ z₀ = t₀ := by simp [φ, min_eq_left ht₀U, max_eq_right hLt₀]
  have huniv : Set.univ ⊆ (fun z : D → ℝ ↦ (z, φ z)) ⁻¹' closure (kBeltOpenBand Ω b k) := by
    rw [← (dense_injective_hyperplane_eval hinj).closure_eq]
    refine closure_minimal ?_ (isClosed_closure.preimage (continuous_id.prodMk hφ_cont))
    intro z hz
    have hlt := strict_lt_envelopes_of_injective_eval Ω b hk1 hk2 hz
    have hLφ : kLowerEnvelopeHyperplaneFun Ω b k z ≤ φ z := le_max_left _ _
    have hφU : φ z ≤ kUpperEnvelopeHyperplaneFun Ω b k z := max_le hlt.le (min_le_right _ _)
    let m : ℝ := (kLowerEnvelopeHyperplaneFun Ω b k z + kUpperEnvelopeHyperplaneFun Ω b k z) / 2
    let ψ : ℝ → (D → ℝ) × ℝ := fun u ↦ (z, (1 - u) * φ z + u * m)
    have hψ_cont : Continuous ψ :=
      continuous_const.prodMk
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))
    have hIcc : Set.Icc (0 : ℝ) 1 ⊆ ψ ⁻¹' closure (kBeltOpenBand Ω b k) := by
      rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
      refine closure_minimal (fun u hu ↦ subset_closure ?_) (isClosed_closure.preimage hψ_cont)
      change kLowerEnvelopeHyperplaneFun Ω b k z < (1 - u) * φ z + u * m ∧
        (1 - u) * φ z + u * m < kUpperEnvelopeHyperplaneFun Ω b k z
      dsimp only [m]; exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    simpa [ψ] using hIcc ⟨le_rfl, zero_le_one⟩
  simpa [hφ_z₀] using huniv (Set.mem_univ z₀)

/-- When all hyperplanes `(Ω s, b s)` are pairwise distinct, `1 ≤ k`, and `2 * k ≤ Fintype.card S`,
`interior (kBeltSet Ω b k)` is the strict open band between `kLowerEnvelopeHyperplaneFun` and
`kUpperEnvelopeHyperplaneFun`. -/
theorem interior_kBeltSet_eq_Ioo_envelopes (Ω : S → D → ℝ) (b : S → ℝ)
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ Fintype.card S) :
    interior (kBeltSet Ω b k) =
      {pt : (D → ℝ) × ℝ | kLowerEnvelopeHyperplaneFun Ω b k pt.1 < pt.2 ∧
        pt.2 < kUpperEnvelopeHyperplaneFun Ω b k pt.1} := by
  rw [kBeltSet_eq_Icc_envelopes Ω b hinj hk1 hk2]
  change interior (kBeltClosedBand Ω b k) = kBeltOpenBand Ω b k
  have hOpen : IsOpen (kBeltOpenBand Ω b k) :=
    (isOpen_lt ((continuous_kLowerEnvelopeHyperplaneFun Ω b k).comp continuous_fst)
      continuous_snd).inter
      (isOpen_lt continuous_snd
        ((continuous_kUpperEnvelopeHyperplaneFun Ω b k).comp continuous_fst))
  have hsub : kBeltOpenBand Ω b k ⊆ kBeltClosedBand Ω b k := fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩
  apply Set.Subset.antisymm ?_ (interior_maximal hsub hOpen)
  rintro ⟨z₀, t₀⟩ hmem
  let v : ℝ → (D → ℝ) × ℝ := fun s ↦ (z₀, t₀ + s)
  have hv : Continuous v := continuous_const.prodMk (continuous_const.add continuous_id)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_interior.preimage hv) 0 (by simpa [v] using hmem)
  have hpos := interior_subset <| hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  have hneg := interior_subset <| hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]; linarith)
  change kLowerEnvelopeHyperplaneFun Ω b k (v (ε / 2)).1 ≤ (v (ε / 2)).2 ∧
    (v (ε / 2)).2 ≤ kUpperEnvelopeHyperplaneFun Ω b k (v (ε / 2)).1 at hpos
  change kLowerEnvelopeHyperplaneFun Ω b k (v (-(ε / 2))).1 ≤ (v (-(ε / 2))).2 ∧
    (v (-(ε / 2))).2 ≤ kUpperEnvelopeHyperplaneFun Ω b k (v (-(ε / 2))).1 at hneg
  dsimp only [v] at hpos hneg
  exact ⟨by linarith [hneg.1], by linarith [hpos.2]⟩

/-- When all hyperplanes `(Ω s, b s)` are pairwise distinct, `1 ≤ k`, and `2 * k ≤ Fintype.card S`,
`frontier (kBeltSet Ω b k)` is the union of the `k`-upper and `k`-lower envelopes. -/
theorem frontier_kBeltSet_eq_union_envelopes (Ω : S → D → ℝ) (b : S → ℝ)
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ Fintype.card S) :
    frontier (kBeltSet Ω b k) =
      kUpperEnvelopeHyperplaneSet Ω b k ∪ kLowerEnvelopeHyperplaneSet Ω b k := by
  rw [(isClosed_kBeltSet Ω b k).frontier_eq, interior_kBeltSet_eq_Ioo_envelopes Ω b hinj hk1 hk2,
    kBeltSet_eq_Icc_envelopes Ω b hinj hk1 hk2,
    kUpperEnvelopeHyperplaneSet_eq_graph Ω b hinj hk1 (by omega),
    kLowerEnvelopeHyperplaneSet_eq_graph Ω b hinj hk1 (by omega)]
  ext ⟨z, t⟩
  simp only [Set.mem_sdiff, Set.mem_ofPred, Set.mem_union]
  have hLU := kLowerEnvelopeHyperplaneFun_le_kUpperEnvelopeHyperplaneFun Ω b hk1 hk2 z
  constructor
  · rintro ⟨⟨hL, hU⟩, hnot⟩
    rcases eq_or_lt_of_le hL with rfl | hLlt
    · exact Or.inr rfl
    · exact (eq_or_lt_of_le hU).elim Or.inl fun hUlt ↦ False.elim (hnot ⟨hLlt, hUlt⟩)
  · rintro (rfl | rfl)
    · exact ⟨⟨hLU, le_rfl⟩, fun h ↦ lt_irrefl _ h.2⟩
    · exact ⟨⟨le_rfl, hLU⟩, fun h ↦ lt_irrefl _ h.1⟩

/-- Unified boundary identity for all `k` with `2 * k ≤ Fintype.card S` (including `k = 0`). -/
theorem frontier_kBeltSet_eq_union_envelopes_of_two_mul_le (Ω : S → D → ℝ) (b : S → ℝ)
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s))
    {k : ℕ} (hk : 2 * k ≤ Fintype.card S) :
    frontier (kBeltSet Ω b k) =
      kUpperEnvelopeHyperplaneSet Ω b k ∪ kLowerEnvelopeHyperplaneSet Ω b k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact frontier_kBeltSet_zero_eq_union Ω b
  · exact frontier_kBeltSet_eq_union_envelopes Ω b hinj (Nat.one_le_iff_ne_zero.mpr hk0) hk

/-- Whenever `Fintype.card S < 2 * k`, no point can have both lower and upper score at least `k`,
so `kBeltSet Ω b k = ∅`. -/
theorem kBeltSet_eq_empty_of_card_lt_two_mul (Ω : S → D → ℝ) (b : S → ℝ)
    {k : ℕ} (hk : Fintype.card S < 2 * k) :
    kBeltSet Ω b k = ∅ := by
  have hempty :
      {pt : (D → ℝ) × ℝ | k ≤ lowerHyperplaneScore Ω b pt ∧ k ≤ upperHyperplaneScore Ω b pt} =
        ∅ := by
    ext pt; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
    intro hl hu
    have hsum := lowerHyperplaneScore_add_onHyperplane_add_upperHyperplaneScore Ω b pt
    omega
  rw [kBeltSet_def]; dsimp only; rw [hempty, closure_empty]

end KBeltBoundary

/-- Normal vectors of three general-position lines on `Fin 1 → ℝ`:
`L_0(z) = z 0 + 1`, `L_1(z) = 0`, and `L_2(z) = -z 0 - 2`. -/
def oddBeltCounterexampleΩ : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ -1]

/-- Intercept shifts of the three general-position lines on `Fin 1 → ℝ`:
`L_0(z) = z 0 + 1`, `L_1(z) = 0`, and `L_2(z) = -z 0 - 2`. -/
def oddBeltCounterexampleB : Fin 3 → ℝ := ![-1, 0, 2]

theorem oddBeltCounterexample_ceil_half_card :
    ⌈(Fintype.card (Fin 3) : ℝ) / 2⌉₊ = 2 := by
  have h1 : (1 : ℝ) < (Fintype.card (Fin 3) : ℝ) / 2 := by norm_num
  have h2 : (Fintype.card (Fin 3) : ℝ) / 2 ≤ (2 : ℕ) := by norm_num
  exact le_antisymm (Nat.ceil_le.mpr h2) (Nat.lt_ceil.mpr (by simpa using h1))

theorem oddBeltCounterexample_injective :
    Function.Injective fun s : Fin 3 ↦ (oddBeltCounterexampleΩ s, oddBeltCounterexampleB s) := by
  intro i j hij
  have h0 : oddBeltCounterexampleΩ i 0 = oddBeltCounterexampleΩ j 0 :=
    congr_fun (congr_arg Prod.fst hij) 0
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [oddBeltCounterexampleΩ] at h0

theorem oddBeltCounterexample_no_triple_intersection (pt : (Fin 1 → ℝ) × ℝ) :
    ¬ ∀ s : Fin 3,
      pt.2 = affineHyperplaneEval (oddBeltCounterexampleΩ s) (oddBeltCounterexampleB s) pt.1 := by
  intro hall
  have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
  simp only [affineHyperplaneEval_finOne, affineLineEval_apply] at h0 h1 h2
  norm_num [oddBeltCounterexampleΩ, oddBeltCounterexampleB] at h0 h1 h2; linarith

theorem oddBeltCounterexample_kBeltSet_eq_empty :
    kBeltSet oddBeltCounterexampleΩ oddBeltCounterexampleB 2 = ∅ :=
  kBeltSet_eq_empty_of_card_lt_two_mul _ _ (by decide)

theorem oddBeltCounterexample_zero_mem_upper_and_lower :
    ((0 : Fin 1 → ℝ), (0 : ℝ)) ∈
        kUpperEnvelopeHyperplaneSet oddBeltCounterexampleΩ oddBeltCounterexampleB 2 ∧
      ((0 : Fin 1 → ℝ), (0 : ℝ)) ∈
        kLowerEnvelopeHyperplaneSet oddBeltCounterexampleΩ oddBeltCounterexampleB 2 := by
  have hbel : PointBelongsToHyperplanes oddBeltCounterexampleΩ oddBeltCounterexampleB
      ((0 : Fin 1 → ℝ), (0 : ℝ)) := ⟨1, by simp [oddBeltCounterexampleΩ, oddBeltCounterexampleB]⟩
  have hup : upperHyperplaneScore oddBeltCounterexampleΩ oddBeltCounterexampleB
      ((0 : Fin 1 → ℝ), (0 : ℝ)) = 1 := by
    have hset : {s : Fin 3 | (0 : ℝ) <
        affineHyperplaneEval (oddBeltCounterexampleΩ s) (oddBeltCounterexampleB s) 0} = {0} := by
      ext s; fin_cases s <;> simp [oddBeltCounterexampleΩ, oddBeltCounterexampleB]
    rw [upperHyperplaneScore_apply]; dsimp only; rw [hset, Set.ncard_singleton]
  have hlow : lowerHyperplaneScore oddBeltCounterexampleΩ oddBeltCounterexampleB
      ((0 : Fin 1 → ℝ), (0 : ℝ)) = 1 := by
    have hset : {s : Fin 3 |
        affineHyperplaneEval (oddBeltCounterexampleΩ s) (oddBeltCounterexampleB s) 0 < (0 : ℝ)} =
          {2} := by
      ext s; fin_cases s <;> simp [oddBeltCounterexampleΩ, oddBeltCounterexampleB]
    rw [lowerHyperplaneScore_apply]; dsimp only; rw [hset, Set.ncard_singleton]
  exact ⟨subset_closure ⟨hbel, by omega⟩, subset_closure ⟨hbel, by omega⟩⟩

/-- At `|Π| = 3` and `k = 2 = ⌈3 / 2⌉₊`, `frontier (kBeltSet Ω b 2)` is empty whereas the union
of the `2`-upper and `2`-lower envelopes is nonempty. -/
theorem oddBeltCounterexample_frontier_ne_union :
    frontier (kBeltSet oddBeltCounterexampleΩ oddBeltCounterexampleB 2) ≠
      kUpperEnvelopeHyperplaneSet oddBeltCounterexampleΩ oddBeltCounterexampleB 2 ∪
        kLowerEnvelopeHyperplaneSet oddBeltCounterexampleΩ oddBeltCounterexampleB 2 := by
  rw [oddBeltCounterexample_kBeltSet_eq_empty, frontier_empty]
  intro heq
  have hmem : ((0 : Fin 1 → ℝ), (0 : ℝ)) ∈
      kUpperEnvelopeHyperplaneSet oddBeltCounterexampleΩ oddBeltCounterexampleB 2 ∪
        kLowerEnvelopeHyperplaneSet oddBeltCounterexampleΩ oddBeltCounterexampleB 2 :=
    Or.inl oddBeltCounterexample_zero_mem_upper_and_lower.1
  rw [← heq] at hmem; exact Set.notMem_empty _ hmem

end Papers.arxiv_2205_03370
