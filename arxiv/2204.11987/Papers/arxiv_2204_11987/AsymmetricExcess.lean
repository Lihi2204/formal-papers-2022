module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Inherent Symmetries of
   graphs, paths, and Traveling Salesperson Problems", arXiv:2204.11987 (v1),
   https://arxiv.org/abs/2204.11987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Papers.arxiv_2204_11987.EdgeBases
public import Papers.arxiv_2204_11987.WeightedWalks

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Asymmetric Excess-Cost Spaces, Strong Transitivity, and Three-Cycle Bases

This module formalizes the strongly transitive subspace $\mathbb{ST}_A^n$ and the cyclic normal
subspace $\mathbb{C}_A^n$ of $\mathbb{G}_A^n$, together with 3-cycle bases and unique-arc
coordinate extraction, from Sections 2.0–2.3 of Donald Saari, *Inherent Symmetries of graphs,
paths, and Traveling Salesperson Problems* (`arXiv:2204.11987v1`, under standard Lean axioms).

## Main declarations

- **Strong transitivity and cpi**: `IsClosedPathIndependentA`, `IsStronglyTransitive`,
  `isStronglyTransitive_iff_isClosedPathIndependentA`, `stronglyTransitiveSubmodule`,
  `finrank_stronglyTransitiveSubmodule`, `walkLength_eq_of_isStronglyTransitive`.
- **Cyclic normal subspace and 3-cycle bases**: `cyclicSubmoduleA`, `finrank_cyclicSubmoduleA`,
  `threeCycleFunA`, `threeCycleVecA`, `threeCycleBasisA`, `threeCycleFamilyBasis`,
  `uniqueArcBasis`, `threeCycleFamilyBasis_repr_apply`, `threeCycleBasisA_repr_apply`.

## Source correspondence

Corresponding results in `main.tex` (`arXiv:2204.11987v1`):
-  (L247–250): `IsClosedPathIndependentA`, `IsStronglyTransitive`.
-  (L265–267): `isStronglyTransitive_iff_isClosedPathIndependentA`,
  `stronglyTransitiveSubmodule`, `finrank_stronglyTransitiveSubmodule`.
-  (L297): `walkLength_eq_of_isStronglyTransitive`,
  `walkLength_eq_of_mem_stronglyTransitive`.
-  (L310–312): `cyclicSubmoduleA`, `finrank_cyclicSubmoduleA`, `threeCycleBasisA`.
-  (L317–320): `threeCycleFamilyBasis`, `uniqueArcBasis`.
-  (L835–836): `eq_apply_of_eq_sum_uniqueArc`,
  `uniqueArcBasis_repr_apply`, `threeCycleFamilyBasis_repr_apply`, `threeCycleBasisA_repr_apply`.

## Formalization Notes

None in this module (see `AsymmetricDecomposition` and `AsymmetricCycles` for Section 2 errata).
-/

public section

namespace Papers.arxiv_2204_11987

open WeightedGraph
open scoped InnerProductSpace

private lemma coe_sum_apply {ι V : Type*} [Fintype ι]
    (c : ι → ℝ) (f : ι → EuclideanSpace ℝ (V × V)) (a b : V) :
    (∑ s : ι, c s • f s) (a, b) = ∑ s : ι, c s * f s (a, b) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp | @insert _ _ hx ih => simp [Finset.sum_insert hx, ih]

/-! ### Closed-Path Independence and Strong Transitivity ($\mathbb{ST}_A^n$) -/

section StrongTransitivity
variable {V : Type*}

/-- An edge weight $w$ is closed-path independent if every closed walk in `(⊤ : SimpleGraph V)` has
zero weighted length. -/
@[expose] def IsClosedPathIndependentA (w : V → V → ℝ) : Prop :=
  ∀ ⦃v : V⦄ (p : (⊤ : SimpleGraph V).Walk v v), walkLength w p = 0
lemma isClosedPathIndependentA_def (w : V → V → ℝ) : IsClosedPathIndependentA w =
    ∀ ⦃v : V⦄ (p : (⊤ : SimpleGraph V).Walk v v), walkLength w p = 0 := rfl
@[simp] lemma isClosedPathIndependentA_iff (w : V → V → ℝ) : IsClosedPathIndependentA w ↔
    ∀ ⦃v : V⦄ (p : (⊤ : SimpleGraph V).Walk v v), walkLength w p = 0 := Iff.rfl

/-- An edge weight $w$ is strongly transitive if $w(i, j) + w(j, k) = w(i, k)$ for all $i, j, k$. -/
@[expose] def IsStronglyTransitive (w : V → V → ℝ) : Prop := ∀ i j k : V, w i j + w j k = w i k
lemma isStronglyTransitive_def (w : V → V → ℝ) :
    IsStronglyTransitive w = ∀ i j k : V, w i j + w j k = w i k := rfl
@[simp] lemma isStronglyTransitive_iff (w : V → V → ℝ) :
    IsStronglyTransitive w ↔ ∀ i j k : V, w i j + w j k = w i k := Iff.rfl
lemma isStronglyTransitive_zero : IsStronglyTransitive (0 : V → V → ℝ) := fun _ _ _ ↦ by simp
lemma isStronglyTransitive_add {u w : V → V → ℝ} (hu : IsStronglyTransitive u)
    (hw : IsStronglyTransitive w) : IsStronglyTransitive (u + w) := fun i j k ↦ by
  simp only [Pi.add_apply]; linarith [hu i j k, hw i j k]
lemma isStronglyTransitive_smul (c : ℝ) {w : V → V → ℝ} (hw : IsStronglyTransitive w) :
    IsStronglyTransitive (c • w) := fun i j k ↦ by
  simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hw i j k

/-- For a skew-symmetric edge field, strong transitivity reduces to pairwise distinct triples. -/
theorem isStronglyTransitive_iff_distinct {w : V → V → ℝ} (hw : IsSkewEdgeField w) :
    IsStronglyTransitive w ↔ ∀ i j k : V, i ≠ j → j ≠ k → i ≠ k → w i j + w j k = w i k := by
  refine ⟨fun h i j k _ _ _ ↦ h i j k, fun h i j k ↦ ?_⟩
  rcases eq_or_ne i j with rfl | hij; · simp [isSkewEdgeField_diag hw]
  rcases eq_or_ne j k with rfl | hjk; · simp [isSkewEdgeField_diag hw]
  rcases eq_or_ne i k with rfl | hik
  · rw [hw j i, isSkewEdgeField_diag hw i, add_neg_cancel]
  · exact h i j k hij hjk hik

/-- Every walk in `(⊤ : SimpleGraph V)` on a strongly transitive skew-symmetric edge field has
weighted length equal to the direct arc weight between its endpoints. -/
theorem walkLength_eq_of_isStronglyTransitive {w : V → V → ℝ} (hw : IsSkewEdgeField w)
    (hst : IsStronglyTransitive w) {i j : V} (p : (⊤ : SimpleGraph V).Walk i j) :
    walkLength w p = w i j := by
  induction p with
  | nil => simp [isSkewEdgeField_diag hw]
  | @cons a b c _ _ ih => rw [walkLength_cons, ih, hst a b c]

/-- A skew-symmetric edge field is strongly transitive if and only if it is closed-path
independent. -/
theorem isStronglyTransitive_iff_isClosedPathIndependentA {w : V → V → ℝ}
    (hw : IsSkewEdgeField w) : IsStronglyTransitive w ↔ IsClosedPathIndependentA w := by
  refine ⟨fun hst v p ↦ ?_, fun hcpi ↦ (isStronglyTransitive_iff_distinct hw).mpr ?_⟩
  · rw [walkLength_eq_of_isStronglyTransitive hw hst p, isSkewEdgeField_diag hw v]
  · intro i j k hij hjk hik; have h0 := hcpi (completeThreeCycle i j k hij hjk (Ne.symm hik))
    rw [walkLength_completeThreeCycle] at h0; linarith [hw k i]

/-- Subspace $\mathbb{ST}_A^n \subseteq \mathbb{G}_A^n$ of strongly transitive skew-symmetric edge
fields. -/
@[expose] def stronglyTransitiveSubmodule (V : Type*) :
    Submodule ℝ (EuclideanSpace ℝ (V × V)) where
  carrier := {p | p ∈ skewEdgeSubmodule V ∧ IsStronglyTransitive (fun i j ↦ p (i, j))}
  zero_mem' := ⟨Submodule.zero_mem _, isStronglyTransitive_zero⟩
  add_mem' hp hq := ⟨Submodule.add_mem _ hp.1 hq.1, isStronglyTransitive_add hp.2 hq.2⟩
  smul_mem' c _ hp := ⟨Submodule.smul_mem _ c hp.1, isStronglyTransitive_smul c hp.2⟩
lemma stronglyTransitiveSubmodule_def :
    (stronglyTransitiveSubmodule V : Set (EuclideanSpace ℝ (V × V))) =
      {p | p ∈ skewEdgeSubmodule V ∧ IsStronglyTransitive (fun i j ↦ p (i, j))} := rfl
@[simp] lemma mem_stronglyTransitiveSubmodule_iff {p : EuclideanSpace ℝ (V × V)} :
    p ∈ stronglyTransitiveSubmodule V ↔
      p ∈ skewEdgeSubmodule V ∧ IsStronglyTransitive (fun i j ↦ p (i, j)) := Iff.rfl
lemma stronglyTransitiveSubmodule_le_skewEdgeSubmodule :
    stronglyTransitiveSubmodule V ≤ skewEdgeSubmodule V := fun _ hp ↦ hp.1
lemma mem_stronglyTransitiveSubmodule_iff_cpi {p : EuclideanSpace ℝ (V × V)} :
    p ∈ stronglyTransitiveSubmodule V ↔
      p ∈ skewEdgeSubmodule V ∧ IsClosedPathIndependentA (fun i j ↦ p (i, j)) :=
  and_congr_right fun hp ↦
    isStronglyTransitive_iff_isClosedPathIndependentA (isSkewEdgeField_curry_of_mem hp)

/-- Walk-length identity for members of `stronglyTransitiveSubmodule V`. -/
theorem walkLength_eq_of_mem_stronglyTransitive {p : EuclideanSpace ℝ (V × V)}
    (hp : p ∈ stronglyTransitiveSubmodule V) {i j : V} (q : (⊤ : SimpleGraph V).Walk i j) :
    walkLength (fun a b ↦ p (a, b)) q = p (i, j) :=
  walkLength_eq_of_isStronglyTransitive (isSkewEdgeField_curry_of_mem hp.1) hp.2 q

private noncomputable def stronglyTransitiveLinearEquiv (v₀ : V) :
    stronglyTransitiveSubmodule V ≃ₗ[ℝ] ({x : V // x ≠ v₀} → ℝ) where
  toFun p x := (p : EuclideanSpace ℝ (V × V)) (v₀, x.1)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun f := by
    classical
    exact ⟨edgeVec (fun i j ↦ (if hj : j = v₀ then 0 else f ⟨j, hj⟩) -
        (if hi : i = v₀ then 0 else f ⟨i, hi⟩)),
      ⟨fun _ _ ↦ by simp only [edgeVec_apply]; ring,
        fun _ _ _ ↦ by simp only [edgeVec_apply]; ring⟩⟩
  left_inv p := by
    classical
    apply Subtype.ext; ext ⟨i, j⟩
    have hev : ∀ u, (if hu : u = v₀ then 0 else (p : EuclideanSpace ℝ (V × V)) (v₀, u)) =
        (p : EuclideanSpace ℝ (V × V)) (v₀, u) := fun u ↦ by
      by_cases hu : u = v₀ <;> simp [hu, mem_skewEdgeSubmodule_diag_eq_zero p.2.1 v₀]
    simp only [edgeVec_apply, hev i, hev j]
    linarith [mem_skewEdgeSubmodule_iff.mp p.2.1 i v₀, p.2.2 i v₀ j]
  right_inv f := by classical ext x; simp [x.2]

/-- Dimension of the strongly transitive subspace $\mathbb{ST}_A^n$:
$\dim(\mathbb{ST}_A^n) = |V| - 1$. -/
theorem finrank_stronglyTransitiveSubmodule [Fintype V] :
    Module.finrank ℝ (stronglyTransitiveSubmodule V) = Fintype.card V - 1 := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    let : Unique {x : V // x = v₀} := ⟨⟨⟨v₀, rfl⟩⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
    have h1 : Fintype.card {x : V // x = v₀} = 1 := Fintype.card_unique
    rw [(stronglyTransitiveLinearEquiv v₀).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_subtype_compl, h1]
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : Subsingleton (stronglyTransitiveSubmodule V) :=
      ⟨fun _ _ ↦ Subtype.ext (by ext ⟨i, _⟩; exact isEmptyElim i)⟩
    rw [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero]

end StrongTransitivity

/-! ### Cyclic Normal Subspace ($\mathbb{C}_A^n$) and Three-Cycle Bases -/

section CyclicSubmodule
variable {V : Type*}

/-- The cyclic normal subspace $\mathbb{C}_A^n = (\mathbb{ST}_A^n)^\perp \cap \mathbb{G}_A^n$. -/
@[expose] noncomputable def cyclicSubmoduleA (V : Type*) [Fintype V] :
    Submodule ℝ (EuclideanSpace ℝ (V × V)) :=
  (stronglyTransitiveSubmodule V)ᗮ ⊓ skewEdgeSubmodule V
lemma cyclicSubmoduleA_def [Fintype V] :
    cyclicSubmoduleA V = (stronglyTransitiveSubmodule V)ᗮ ⊓ skewEdgeSubmodule V := rfl
@[simp] lemma mem_cyclicSubmoduleA_iff [Fintype V] {p : EuclideanSpace ℝ (V × V)} :
    p ∈ cyclicSubmoduleA V ↔ p ∈ (stronglyTransitiveSubmodule V)ᗮ ∧ p ∈ skewEdgeSubmodule V :=
  Iff.rfl
lemma cyclicSubmoduleA_le_skewEdgeSubmodule [Fintype V] :
    cyclicSubmoduleA V ≤ skewEdgeSubmodule V := inf_le_right
lemma cyclicSubmoduleA_le_orthogonal [Fintype V] :
    cyclicSubmoduleA V ≤ (stronglyTransitiveSubmodule V)ᗮ := inf_le_left

/-- Dimension of the skew-symmetric cyclic subspace $\mathbb{C}_A^n$:
$\dim(\mathbb{C}_A^n) = \binom{|V| - 1}{2}$. -/
theorem finrank_cyclicSubmoduleA [Fintype V] :
    Module.finrank ℝ (cyclicSubmoduleA V) = (Fintype.card V - 1).choose 2 := by
  have hsum : Module.finrank ℝ (stronglyTransitiveSubmodule V) +
      Module.finrank ℝ (cyclicSubmoduleA V) = Module.finrank ℝ (skewEdgeSubmodule V) :=
    Submodule.finrank_add_inf_finrank_orthogonal
      (stronglyTransitiveSubmodule_le_skewEdgeSubmodule (V := V))
  rw [finrank_stronglyTransitiveSubmodule, finrank_skewEdgeSubmodule] at hsum
  cases hn : Fintype.card V with
  | zero => rw [hn] at hsum; simpa [hn] using hsum
  | succ m =>
    rw [hn, Nat.succ_sub_one, Nat.choose_succ_succ, Nat.choose_one_right] at hsum
    exact Nat.succ_sub_one m ▸ Nat.add_left_cancel hsum

/-- Edge function of the unit 3-cycle $i \to j \to k \to i$. -/
@[expose] noncomputable def threeCycleFunA (i j k a b : V) : ℝ := by
  classical
  exact ((if a = i ∧ b = j then (1 : ℝ) else 0) - (if b = i ∧ a = j then (1 : ℝ) else 0)) +
    ((if a = j ∧ b = k then (1 : ℝ) else 0) - (if b = j ∧ a = k then (1 : ℝ) else 0)) +
    ((if a = k ∧ b = i then (1 : ℝ) else 0) - (if b = k ∧ a = i then (1 : ℝ) else 0))
lemma threeCycleFunA_eq_ite [DecidableEq V] (i j k a b : V) : threeCycleFunA i j k a b =
    ((if a = i ∧ b = j then (1 : ℝ) else 0) - (if b = i ∧ a = j then (1 : ℝ) else 0)) +
    ((if a = j ∧ b = k then (1 : ℝ) else 0) - (if b = j ∧ a = k then (1 : ℝ) else 0)) +
    ((if a = k ∧ b = i then (1 : ℝ) else 0) - (if b = k ∧ a = i then (1 : ℝ) else 0)) := by
  dsimp [threeCycleFunA]; convert rfl
lemma isSkewEdgeField_threeCycleFunA (i j k : V) : IsSkewEdgeField (threeCycleFunA i j k) :=
  fun _ _ ↦ by classical simp only [threeCycleFunA_eq_ite]; ring
private lemma threeCycleFunA_rot (i j k a b : V) :
    threeCycleFunA i j k a b = threeCycleFunA j k i a b := by
  classical simp only [threeCycleFunA_eq_ite]; ring
lemma threeCycleFunA_fst_snd {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    threeCycleFunA i j k i j = 1 := by
  classical simp [threeCycleFunA_eq_ite, hij, hij.symm, hjk, hki.symm]
lemma threeCycleFunA_snd_trd {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    threeCycleFunA i j k j k = 1 :=
  (threeCycleFunA_rot i j k j k).trans (threeCycleFunA_fst_snd hjk hki hij)
lemma threeCycleFunA_trd_fst {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    threeCycleFunA i j k k i = 1 :=
  (threeCycleFunA_rot i j k k i).trans
    ((threeCycleFunA_rot j k i k i).trans (threeCycleFunA_fst_snd hki hij hjk))
lemma threeCycleFunA_eq_zero_of_ne {i j k a b : V}
    (h1 : s(a, b) ≠ s(i, j)) (h2 : s(a, b) ≠ s(j, k)) (h3 : s(a, b) ≠ s(k, i)) :
    threeCycleFunA i j k a b = 0 := by
  classical
  have np : ∀ u v : V, s(a, b) ≠ s(u, v) → ¬(a = u ∧ b = v) ∧ ¬(b = u ∧ a = v) := fun u v h ↦
    ⟨fun ⟨ha, hb⟩ ↦ h (by rw [ha, hb]), fun ⟨hb, ha⟩ ↦ h (by rw [ha, hb, Sym2.eq_swap])⟩
  simp [threeCycleFunA_eq_ite, np i j h1, np j k h2, np k i h3]

private lemma sum_arc_mul [Fintype V] [DecidableEq V] (u v : V) (q : EuclideanSpace ℝ (V × V)) :
    ∑ a : V, ∑ b : V, ((if a = u ∧ b = v then (1 : ℝ) else 0) -
        (if b = u ∧ a = v then (1 : ℝ) else 0)) * q (a, b) = q (u, v) - q (v, u) := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]; congr 1
  · rw [Finset.sum_eq_single u (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ u)).elim)]
    simp
  · rw [Finset.sum_eq_single v (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ v)).elim)]
    simp [Finset.sum_ite_eq']

/-- Every 3-cycle edge field lies in `cyclicSubmoduleA V`. -/
lemma edgeVec_threeCycleFunA_mem_cyclicSubmoduleA [Fintype V] (i j k : V) :
    edgeVec (threeCycleFunA i j k) ∈ cyclicSubmoduleA V := by
  classical
  refine ⟨(mem_orthogonal_iff_edgeInnerE _ _).mpr fun q hq ↦ ?_,
    edgeVec_mem_skewEdgeSubmodule (isSkewEdgeField_threeCycleFunA i j k)⟩
  rw [edgeInnerE_eq_edgeInner, edgeInner_def]
  simp only [edgeVec_apply, threeCycleFunA_eq_ite, add_mul, Finset.sum_add_distrib, sum_arc_mul]
  linarith [mem_skewEdgeSubmodule_iff.mp hq.1 j i,
    mem_skewEdgeSubmodule_iff.mp hq.1 k j, mem_skewEdgeSubmodule_iff.mp hq.1 i k, hq.2 i j k]

/-- The unit 3-cycle vector $i \to j \to k \to i$ in `cyclicSubmoduleA V`. -/
@[expose] noncomputable def threeCycleVecA [Fintype V] (i j k : V) : cyclicSubmoduleA V :=
  ⟨edgeVec (threeCycleFunA i j k), edgeVec_threeCycleFunA_mem_cyclicSubmoduleA i j k⟩
lemma threeCycleVecA_def [Fintype V] (i j k : V) : threeCycleVecA i j k =
    ⟨edgeVec (threeCycleFunA i j k), edgeVec_threeCycleFunA_mem_cyclicSubmoduleA i j k⟩ := rfl
@[simp] lemma threeCycleVecA_apply [Fintype V] (i j k a b : V) :
    (threeCycleVecA i j k : EuclideanSpace ℝ (V × V)) (a, b) = threeCycleFunA i j k a b := rfl
lemma threeCycleVecA_ne_zero [Fintype V] {i j k : V} (hij : i ≠ j) (hjk : j ≠ k)
    (hki : k ≠ i) : threeCycleVecA i j k ≠ 0 := fun h0 ↦ by
  have hv := congrArg (fun p : cyclicSubmoduleA V ↦ (p : EuclideanSpace ℝ (V × V)) (i, j)) h0
  rw [threeCycleVecA_apply, threeCycleFunA_fst_snd hij hjk hki] at hv; simp at hv

/-- Linear independence of any family in `cyclicSubmoduleA V` with private unit-weight arcs. -/
theorem linearIndependent_of_uniqueArc {ι : Type*} [Finite ι] [Fintype V]
    {b : ι → cyclicSubmoduleA V} {u v : ι → V}
    (hdiag : ∀ r, (b r : EuclideanSpace ℝ (V × V)) (u r, v r) = 1)
    (hoff : ∀ {r s}, s ≠ r → (b s : EuclideanSpace ℝ (V × V)) (u r, v r) = 0) :
    LinearIndependent ℝ b := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]; intro c hc r
  have hc' := congrArg (fun q : cyclicSubmoduleA V ↦ (q : EuclideanSpace ℝ (V × V)) (u r, v r)) hc
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
    PiLp.zero_apply] at hc'
  rwa [coe_sum_apply, Finset.sum_eq_single r (fun s _ hs ↦ by rw [hoff hs, mul_zero])
    (fun hr ↦ (hr (Finset.mem_univ r)).elim), hdiag r, mul_one] at hc'

/-- Spanning property for $\binom{|V|-1}{2}$ vectors in `cyclicSubmoduleA V` with private arcs. -/
theorem span_eq_top_of_uniqueArc {ι : Type*} [Fintype ι] [Fintype V]
    {b : ι → cyclicSubmoduleA V} (hcard : Fintype.card ι = (Fintype.card V - 1).choose 2)
    {u v : ι → V} (hdiag : ∀ r, (b r : EuclideanSpace ℝ (V × V)) (u r, v r) = 1)
    (hoff : ∀ {r s}, s ≠ r → (b s : EuclideanSpace ℝ (V × V)) (u r, v r) = 0) :
    Submodule.span ℝ (Set.range b) = ⊤ :=
  (linearIndependent_of_uniqueArc hdiag hoff).span_eq_top_of_card_eq_finrank'
    (hcard.trans finrank_cyclicSubmoduleA.symm)

/-- Basis of `cyclicSubmoduleA V` from $\binom{|V|-1}{2}$ vectors with private unit arcs. -/
noncomputable def uniqueArcBasis {ι : Type*} [Fintype ι] [Fintype V]
    (b : ι → cyclicSubmoduleA V) (hcard : Fintype.card ι = (Fintype.card V - 1).choose 2)
    (u v : ι → V) (hdiag : ∀ r, (b r : EuclideanSpace ℝ (V × V)) (u r, v r) = 1)
    (hoff : ∀ {r s}, s ≠ r → (b s : EuclideanSpace ℝ (V × V)) (u r, v r) = 0) :
    Module.Basis ι ℝ (cyclicSubmoduleA V) :=
  basisOfLinearIndependentOfCardEqFinrank' b
    (linearIndependent_of_uniqueArc hdiag hoff) (hcard.trans finrank_cyclicSubmoduleA.symm)
@[simp] lemma uniqueArcBasis_apply {ι : Type*} [Fintype ι] [Fintype V]
    (b : ι → cyclicSubmoduleA V) (hcard : Fintype.card ι = (Fintype.card V - 1).choose 2)
    (u v : ι → V) (hdiag : ∀ r, (b r : EuclideanSpace ℝ (V × V)) (u r, v r) = 1)
    (hoff : ∀ {r s}, s ≠ r → (b s : EuclideanSpace ℝ (V × V)) (u r, v r) = 0) (r : ι) :
    uniqueArcBasis b hcard u v hdiag hoff r = b r := by
  dsimp [uniqueArcBasis]; rw [coe_basisOfLinearIndependentOfCardEqFinrank']

private lemma threeCycleFamily_diag {ι : Type*} [Fintype V] {x y z u v : ι → V}
    (hxy : ∀ r, x r ≠ y r) (hyz : ∀ r, y r ≠ z r) (hzx : ∀ r, z r ≠ x r)
    (hmem : ∀ r, (u r = x r ∧ v r = y r) ∨ (u r = y r ∧ v r = z r) ∨ (u r = z r ∧ v r = x r))
    (r : ι) : (threeCycleVecA (x r) (y r) (z r) : EuclideanSpace ℝ (V × V)) (u r, v r) = 1 := by
  rcases hmem r with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [threeCycleVecA_apply, hu, hv]
  · exact threeCycleFunA_fst_snd (hxy r) (hyz r) (hzx r)
  · exact threeCycleFunA_snd_trd (hxy r) (hyz r) (hzx r)
  · exact threeCycleFunA_trd_fst (hxy r) (hyz r) (hzx r)
private lemma threeCycleFamily_off {ι : Type*} [Fintype V] {x y z u v : ι → V}
    (hpriv : ∀ {r s}, s ≠ r → s(u r, v r) ≠ s(x s, y s) ∧
      s(u r, v r) ≠ s(y s, z s) ∧ s(u r, v r) ≠ s(z s, x s)) {r s : ι} (hsr : s ≠ r) :
    (threeCycleVecA (x s) (y s) (z s) : EuclideanSpace ℝ (V × V)) (u r, v r) = 0 := by
  obtain ⟨h1, h2, h3⟩ := hpriv hsr; exact threeCycleFunA_eq_zero_of_ne h1 h2 h3

/-- Any family of $\binom{|V|-1}{2}$ unit 3-cycles each having an arc absent from all other
3-cycles in the family forms a basis of `cyclicSubmoduleA V`. -/
noncomputable def threeCycleFamilyBasis {ι : Type*} [Fintype ι] [Fintype V] (x y z u v : ι → V)
    (hcard : Fintype.card ι = (Fintype.card V - 1).choose 2) (hxy : ∀ r, x r ≠ y r)
    (hyz : ∀ r, y r ≠ z r) (hzx : ∀ r, z r ≠ x r)
    (hmem : ∀ r, (u r = x r ∧ v r = y r) ∨ (u r = y r ∧ v r = z r) ∨ (u r = z r ∧ v r = x r))
    (hpriv : ∀ {r s}, s ≠ r → s(u r, v r) ≠ s(x s, y s) ∧
      s(u r, v r) ≠ s(y s, z s) ∧ s(u r, v r) ≠ s(z s, x s)) :
    Module.Basis ι ℝ (cyclicSubmoduleA V) :=
  uniqueArcBasis (fun r ↦ threeCycleVecA (x r) (y r) (z r)) hcard u v
    (threeCycleFamily_diag hxy hyz hzx hmem) (threeCycleFamily_off hpriv)
@[simp] lemma threeCycleFamilyBasis_apply {ι : Type*} [Fintype ι] [Fintype V] (x y z u v : ι → V)
    (hcard : Fintype.card ι = (Fintype.card V - 1).choose 2) (hxy : ∀ r, x r ≠ y r)
    (hyz : ∀ r, y r ≠ z r) (hzx : ∀ r, z r ≠ x r)
    (hmem : ∀ r, (u r = x r ∧ v r = y r) ∨ (u r = y r ∧ v r = z r) ∨ (u r = z r ∧ v r = x r))
    (hpriv : ∀ {r s}, s ≠ r → s(u r, v r) ≠ s(x s, y s) ∧
      s(u r, v r) ≠ s(y s, z s) ∧ s(u r, v r) ≠ s(z s, x s)) (r : ι) :
    threeCycleFamilyBasis x y z u v hcard hxy hyz hzx hmem hpriv r =
      threeCycleVecA (x r) (y r) (z r) := by
  dsimp [threeCycleFamilyBasis, uniqueArcBasis]; rw [coe_basisOfLinearIndependentOfCardEqFinrank']

private lemma exists_lt_mk_eq_sub {α : Type*} [LinearOrder α]
    (e : {e : Sym2 α // ¬e.IsDiag}) : ∃ a b : α, a < b ∧ s(a, b) = e.1 := by
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep e.1
  have hne : x ≠ y := fun h ↦ e.2 (by rw [← hxy, h]; exact Sym2.diag_isDiag y)
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨x, y, h, hxy⟩)
    fun h ↦ ⟨y, x, h, by rw [Sym2.eq_swap]; exact hxy⟩

/-- Canonical 3-cycle $v_0 \to a \to b \to v_0$ for `s(a, b)` in `V \ {v₀}` with `a < b`. -/
@[expose] noncomputable def threeCycleBasisVecA [Fintype V] [LinearOrder V] (v₀ : V)
    (e : {e : Sym2 {x : V // x ≠ v₀} // ¬e.IsDiag}) : cyclicSubmoduleA V :=
  Sym2.lift ⟨fun a b ↦ threeCycleVecA v₀ (min a b).1 (max a b).1,
    fun _ _ ↦ by simp only [min_comm, max_comm]⟩ e.1
lemma threeCycleBasisVecA_def [Fintype V] [LinearOrder V] (v₀ : V)
    (e : {e : Sym2 {x : V // x ≠ v₀} // ¬e.IsDiag}) : threeCycleBasisVecA v₀ e =
      Sym2.lift ⟨fun a b ↦ threeCycleVecA v₀ (min a b).1 (max a b).1,
        fun _ _ ↦ by simp only [min_comm, max_comm]⟩ e.1 := rfl
lemma threeCycleBasisVecA_mk_of_lt [Fintype V] [LinearOrder V] (v₀ : V)
    {a b : {x : V // x ≠ v₀}} (hab : a < b) (he : ¬(s(a, b) : Sym2 {x : V // x ≠ v₀}).IsDiag) :
    threeCycleBasisVecA v₀ ⟨s(a, b), he⟩ = threeCycleVecA v₀ a.1 b.1 := by
  rw [threeCycleBasisVecA_def, Sym2.lift_mk]; simp [min_eq_left hab.le, max_eq_right hab.le]
private lemma threeCycleBasisVecA_apply_lt [Fintype V] [LinearOrder V] (v₀ : V)
    (e : {e : Sym2 {x : V // x ≠ v₀} // ¬e.IsDiag}) {a b : {x : V // x ≠ v₀}} (hab : a < b) :
    (threeCycleBasisVecA v₀ e : EuclideanSpace ℝ (V × V)) (a.1, b.1) =
      if e.1 = s(a, b) then 1 else 0 := by
  classical
  obtain ⟨a', b', ha'b', he'⟩ := exists_lt_mk_eq_sub e
  have he_eq : e = ⟨s(a', b'), he' ▸ e.2⟩ := Subtype.ext he'.symm
  conv_lhs => rw [he_eq, threeCycleBasisVecA_mk_of_lt v₀ ha'b', threeCycleVecA_apply]
  split_ifs with h
  · rcases Sym2.eq_iff.mp (he'.trans h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact threeCycleFunA_snd_trd a'.2.symm (Subtype.coe_ne_coe.mpr hab.ne) b'.2
    · exact (lt_asymm hab ha'b').elim
  · refine threeCycleFunA_eq_zero_of_ne
      (fun h0 ↦ by rcases Sym2.mem_iff.mp (h0 ▸ Sym2.mem_mk_left v₀ _) with h1 | h1 <;>
        exact (by first | exact a.2 h1.symm | exact b.2 h1.symm))
      (fun h0 ↦ h (he' ▸ by rcases Sym2.eq_iff.mp h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]))
      (fun h0 ↦ by rcases Sym2.mem_iff.mp (h0 ▸ Sym2.mem_mk_right _ v₀) with h1 | h1 <;>
        exact (by first | exact a.2 h1.symm | exact b.2 h1.symm))

/-- Canonical 3-cycle basis of `cyclicSubmoduleA V` anchored at `v₀`. -/
noncomputable def threeCycleBasisA [Fintype V] [LinearOrder V] (v₀ : V) :
    Module.Basis {e : Sym2 {x : V // x ≠ v₀} // ¬e.IsDiag} ℝ (cyclicSubmoduleA V) := by
  classical
  let rep (e : {e : Sym2 {x : V // x ≠ v₀} // ¬e.IsDiag}) := (exists_lt_mk_eq_sub e).choose
  let rep₂ (e : {e : Sym2 {x : V // x ≠ v₀} // ¬e.IsDiag}) :=
    (exists_lt_mk_eq_sub e).choose_spec.choose
  have hlt : ∀ e, rep e < rep₂ e := fun e ↦ (exists_lt_mk_eq_sub e).choose_spec.choose_spec.1
  have heq : ∀ e, s(rep e, rep₂ e) = e.1 := fun e ↦
    (exists_lt_mk_eq_sub e).choose_spec.choose_spec.2
  let : Unique {x : V // x = v₀} := ⟨⟨⟨v₀, rfl⟩⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
  have h1 : Fintype.card {x : V // x = v₀} = 1 := Fintype.card_unique
  have hcard : Fintype.card {e : Sym2 {x : V // x ≠ v₀} // ¬e.IsDiag} =
      (Fintype.card V - 1).choose 2 := by
    rw [Sym2.card_subtype_not_diag, Fintype.card_subtype_compl, h1]
  exact uniqueArcBasis (threeCycleBasisVecA v₀) hcard (fun e ↦ (rep e).1) (fun e ↦ (rep₂ e).1)
    (fun e ↦ by rw [threeCycleBasisVecA_apply_lt v₀ e (hlt e), heq e]; simp)
    (fun {r s} hsr ↦ by
      rw [threeCycleBasisVecA_apply_lt v₀ s (hlt r)]
      simp [show s.1 ≠ s(rep r, rep₂ r) from fun h ↦ hsr (Subtype.ext (h.trans (heq r)))])
@[simp] lemma threeCycleBasisA_apply [Fintype V] [LinearOrder V] (v₀ : V)
    (e : {e : Sym2 {x : V // x ≠ v₀} // ¬e.IsDiag}) :
    threeCycleBasisA v₀ e = threeCycleBasisVecA v₀ e := by
  classical
  dsimp [threeCycleBasisA, uniqueArcBasis]; rw [coe_basisOfLinearIndependentOfCardEqFinrank']

/-- In any linear combination of a unique-arc family `b : ι → cyclicSubmoduleA V`, the coefficient
of `b r` equals `p (u r, v r)`. -/
theorem eq_apply_of_eq_sum_uniqueArc [Fintype V] {ι : Type*} [Fintype ι]
    {b : ι → cyclicSubmoduleA V} {u v : ι → V}
    (hdiag : ∀ r, (b r : EuclideanSpace ℝ (V × V)) (u r, v r) = 1)
    (hoff : ∀ {r s}, s ≠ r → (b s : EuclideanSpace ℝ (V × V)) (u r, v r) = 0)
    {p : cyclicSubmoduleA V} {c : ι → ℝ} (hp : p = ∑ s : ι, c s • b s) (r : ι) :
    c r = (p : EuclideanSpace ℝ (V × V)) (u r, v r) := by
  classical
  have hv := congrArg (fun q : cyclicSubmoduleA V ↦ (q : EuclideanSpace ℝ (V × V)) (u r, v r)) hp
  rw [Submodule.coe_sum] at hv; simp_rw [Submodule.coe_smul_of_tower] at hv
  rw [coe_sum_apply, Finset.sum_eq_single r (fun s _ hs ↦ by rw [hoff hs, mul_zero])
    (fun hr ↦ (hr (Finset.mem_univ r)).elim), hdiag r, mul_one] at hv; exact hv.symm

/-- Coordinate extraction in a `uniqueArcBasis`. -/
theorem uniqueArcBasis_repr_apply [Fintype V] {ι : Type*} [Fintype ι]
    (b : ι → cyclicSubmoduleA V) (hcard : Fintype.card ι = (Fintype.card V - 1).choose 2)
    (u v : ι → V) (hdiag : ∀ r, (b r : EuclideanSpace ℝ (V × V)) (u r, v r) = 1)
    (hoff : ∀ {r s}, s ≠ r → (b s : EuclideanSpace ℝ (V × V)) (u r, v r) = 0)
    (p : cyclicSubmoduleA V) (r : ι) :
    (uniqueArcBasis b hcard u v hdiag hoff).repr p r =
      (p : EuclideanSpace ℝ (V × V)) (u r, v r) := by
  let B := uniqueArcBasis b hcard u v hdiag hoff
  exact eq_apply_of_eq_sum_uniqueArc hdiag hoff (by
    conv_lhs => rw [← B.sum_repr p]
    exact Finset.sum_congr rfl fun s _ ↦ congrArg (B.repr p s • ·) (uniqueArcBasis_apply ..)) r

/-- Coordinate extraction in a `threeCycleFamilyBasis`: the coordinate of `p` at index `r` equals
the private-arc weight `p (u r, v r)`. -/
theorem threeCycleFamilyBasis_repr_apply [Fintype V] {ι : Type*} [Fintype ι] (x y z u v : ι → V)
    (hcard : Fintype.card ι = (Fintype.card V - 1).choose 2)
    (hxy : ∀ r, x r ≠ y r) (hyz : ∀ r, y r ≠ z r) (hzx : ∀ r, z r ≠ x r)
    (hmem : ∀ r, (u r = x r ∧ v r = y r) ∨ (u r = y r ∧ v r = z r) ∨ (u r = z r ∧ v r = x r))
    (hpriv : ∀ {r s}, s ≠ r → s(u r, v r) ≠ s(x s, y s) ∧
      s(u r, v r) ≠ s(y s, z s) ∧ s(u r, v r) ≠ s(z s, x s)) (p : cyclicSubmoduleA V) (r : ι) :
    (threeCycleFamilyBasis x y z u v hcard hxy hyz hzx hmem hpriv).repr p r =
      (p : EuclideanSpace ℝ (V × V)) (u r, v r) :=
  uniqueArcBasis_repr_apply _ hcard u v
    (threeCycleFamily_diag hxy hyz hzx hmem) (threeCycleFamily_off hpriv) p r

/-- Coordinate extraction in `threeCycleBasisA v₀` for `a < b` in `V \ {v₀}`. -/
theorem threeCycleBasisA_repr_apply [Fintype V] [LinearOrder V] (v₀ : V) (p : cyclicSubmoduleA V)
    {a b : {x : V // x ≠ v₀}} (hab : a < b) (he : ¬(s(a, b) : Sym2 {x : V // x ≠ v₀}).IsDiag) :
    (threeCycleBasisA v₀).repr p ⟨s(a, b), he⟩ = (p : EuclideanSpace ℝ (V × V)) (a.1, b.1) := by
  classical
  let e₀ : {e : Sym2 {x : V // x ≠ v₀} // ¬e.IsDiag} := ⟨s(a, b), he⟩
  have hsum : (∑ e, (threeCycleBasisA v₀).repr p e • (threeCycleBasisVecA v₀ e :
      EuclideanSpace ℝ (V × V))) (a.1, b.1) = (p : EuclideanSpace ℝ (V × V)) (a.1, b.1) := by
    have h := congrArg (fun q : cyclicSubmoduleA V ↦
      (q : EuclideanSpace ℝ (V × V)) (a.1, b.1)) ((threeCycleBasisA v₀).sum_repr p)
    simpa [threeCycleBasisA_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
  rw [coe_sum_apply, Finset.sum_eq_single e₀] at hsum
  · rw [threeCycleBasisVecA_apply_lt v₀ e₀ hab] at hsum; simpa [e₀] using hsum
  · intro e _ hee; have hne : e.1 ≠ s(a, b) := fun h ↦ hee (Subtype.ext h)
    rw [threeCycleBasisVecA_apply_lt v₀ e hab]; simp [hne]
  · intro h; exact (h (Finset.mem_univ e₀)).elim

end CyclicSubmodule

end Papers.arxiv_2204_11987
