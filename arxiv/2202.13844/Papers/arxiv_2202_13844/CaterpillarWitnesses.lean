module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Angelo Monti, Fabrizio
   Petroni, "All Graphs with at most 8 nodes are 2-interval-PCGs", arXiv:2202.13844 (v4),
   https://arxiv.org/abs/2202.13844, DOI: https://doi.org/10.46298/fi.12237. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13844.Defs
public import Papers.arxiv_2202_13844.UniversalAndAlmostUniversal

/-!
# Caterpillar Distance Formula, Corollaries 1–3, and Figure 3 Witness Trees

This module formalizes the computable leaf-to-leaf distance formula on parameterized
caterpillars, the 7-node PCG witnesses for $G_6 \setminus \{4\}$, $G_7 \setminus \{4\}$, and
$G_4 \setminus \{1\}$, concrete instantiations of `IsUniversalOrAlmostUniversalRemovalSeq` on
$G_4, G_6, G_7$, Corollaries 1–3 (`13664-ARX.tex:163-165, 203-205, 261-263`), the Figure 3
caterpillar 2-interval-PCG witnesses (`13664-ARX.tex:282-290`) for $G_1, \dots, G_7$, and the
counterexample theorems for the Figure 3 ($G_3$) spine-weight discrepancy.

## Main declarations

- `Papers.arxiv_2202_13844.caterpillarWeight`,
  `Papers.arxiv_2202_13844.caterpillarLeafDistNat`,
  `Papers.arxiv_2202_13844.treeDist_caterpillarGraph_inr`
- `Papers.arxiv_2202_13844.isCompleteCaterpillar_caterpillarGraph_catProfile8`,
  `Papers.arxiv_2202_13844.isUnrootedFullBinaryTree_caterpillarGraph_catProfile8`
- `Papers.arxiv_2202_13844.isPCG_G6_delete_node4`,
  `Papers.arxiv_2202_13844.isPCG_G7_delete_node4`,
  `Papers.arxiv_2202_13844.isPCG_G4_delete_node1`
- `Papers.arxiv_2202_13844.isUniversalOrAlmostUniversalRemovalSeq_G6`,
  `Papers.arxiv_2202_13844.isUniversalOrAlmostUniversalRemovalSeq_G7`,
  `Papers.arxiv_2202_13844.isUniversalOrAlmostUniversalRemovalSeq_G4`
- `Papers.arxiv_2202_13844.isMultiIntervalPCG_two_G1` ..
  `Papers.arxiv_2202_13844.isMultiIntervalPCG_two_G7`
- `Papers.arxiv_2202_13844.corollary_one`,
  `Papers.arxiv_2202_13844.corollary_two`,
  `Papers.arxiv_2202_13844.corollary_three`,
  `Papers.arxiv_2202_13844.forall_isMultiIntervalPCG_two_nonPCGGraph`
- `Papers.arxiv_2202_13844.fig3_G3_literal_spine_weights_edge_count`,
  `Papers.arxiv_2202_13844.not_exists_iso_fig3_G3_literal`
-/

public section

namespace Papers.arxiv_2202_13844

open SimpleGraph

/-! ### 1. Computable Leaf-to-Leaf Distance on Parameterized Caterpillars -/

section ParameterizedCaterpillarDistance

/-- Symmetric natural-number edge weight on `caterpillarGraph p` determined by spine edge weights
`sp : ℕ → ℕ` and pendant leaf weights `lw : (Σ i : Fin r, Fin (p i)) → ℕ`. -/
@[expose]
def caterpillarEdgeWeightNat {r : ℕ} {p : Fin r → ℕ} (sp : ℕ → ℕ)
    (lw : (Σ i : Fin r, Fin (p i)) → ℕ) :
    (Fin r ⊕ (Σ i : Fin r, Fin (p i))) → (Fin r ⊕ (Σ i : Fin r, Fin (p i))) → ℕ
  | .inl i, .inl j => sp (min i.val j.val)
  | .inl _, .inr x => lw x
  | .inr x, .inl _ => lw x
  | .inr _, .inr _ => 0

private lemma caterpillarEdgeWeightNat_comm {r : ℕ} {p : Fin r → ℕ} (sp : ℕ → ℕ)
    (lw : (Σ i : Fin r, Fin (p i)) → ℕ)
    (u v : Fin r ⊕ (Σ i : Fin r, Fin (p i))) :
    caterpillarEdgeWeightNat sp lw u v = caterpillarEdgeWeightNat sp lw v u := by
  rcases u with i | x <;> rcases v with j | y <;> simp [caterpillarEdgeWeightNat, Nat.min_comm]

/-- Non-negative real edge-weight function `Sym2 (Fin r ⊕ (Σ i : Fin r, Fin (p i))) → ℝ` on
`caterpillarGraph p` induced by integer spine weights `sp` and leaf weights `lw`. -/
def caterpillarWeight {r : ℕ} {p : Fin r → ℕ} (sp : ℕ → ℕ)
    (lw : (Σ i : Fin r, Fin (p i)) → ℕ) :
    Sym2 (Fin r ⊕ (Σ i : Fin r, Fin (p i))) → ℝ :=
  Sym2.lift ⟨fun u v ↦ (caterpillarEdgeWeightNat sp lw u v : ℝ),
    fun u v ↦ congrArg Nat.cast (caterpillarEdgeWeightNat_comm sp lw u v)⟩

@[simp]
lemma caterpillarWeight_mk {r : ℕ} {p : Fin r → ℕ} (sp : ℕ → ℕ)
    (lw : (Σ i : Fin r, Fin (p i)) → ℕ)
    (u v : Fin r ⊕ (Σ i : Fin r, Fin (p i))) :
    caterpillarWeight sp lw s(u, v) = (caterpillarEdgeWeightNat sp lw u v : ℝ) := by
  rfl

/-- Non-negativity of `caterpillarWeight sp lw` on every edge. -/
lemma caterpillarWeight_nonneg {r : ℕ} {p : Fin r → ℕ} (sp : ℕ → ℕ)
    (lw : (Σ i : Fin r, Fin (p i)) → ℕ)
    (e : Sym2 (Fin r ⊕ (Σ i : Fin r, Fin (p i)))) :
    0 ≤ caterpillarWeight sp lw e := by
  induction e using Sym2.ind
  exact Nat.cast_nonneg _

/-- Exact natural-number distance between distinct leaves `.inr x` and `.inr y` in
`caterpillarGraph p` under spine weights `sp` and leaf weights `lw`. -/
@[expose]
def caterpillarLeafDistNat {r : ℕ} {p : Fin r → ℕ} (sp : ℕ → ℕ)
    (lw : (Σ i : Fin r, Fin (p i)) → ℕ) (x y : Σ i : Fin r, Fin (p i)) : ℕ :=
  lw x + lw y + ∑ m ∈ Finset.Ico (min x.1.1 y.1.1) (max x.1.1 y.1.1), sp m

/-- Symmetry of `caterpillarLeafDistNat`. -/
lemma caterpillarLeafDistNat_comm {r : ℕ} {p : Fin r → ℕ} (sp : ℕ → ℕ)
    (lw : (Σ i : Fin r, Fin (p i)) → ℕ) (x y : Σ i : Fin r, Fin (p i)) :
    caterpillarLeafDistNat sp lw x y = caterpillarLeafDistNat sp lw y x := by
  simp only [caterpillarLeafDistNat, Nat.min_comm, Nat.max_comm]
  omega

private def spineWalkAux {r : ℕ} (p : Fin r → ℕ) :
    ∀ (k a : ℕ) (h : a + k < r),
      (caterpillarGraph p).Walk
        (.inl ⟨a, Nat.lt_of_le_of_lt (Nat.le_add_right a k) h⟩)
        (.inl ⟨a + k, h⟩)
  | 0, _, _ => .nil
  | k + 1, a, h =>
    have hadj : (caterpillarGraph p).Adj
        (.inl ⟨a, Nat.lt_of_le_of_lt (Nat.le_add_right a (k + 1)) h⟩)
        (.inl ⟨a + 1, by omega⟩) := by
      rw [caterpillarGraph_adj_inl_inl, pathGraph_adj]
      exact Or.inl rfl
    have heq : (Sum.inl ⟨a + 1 + k, by omega⟩ : Fin r ⊕ (Σ i : Fin r, Fin (p i))) =
        .inl ⟨a + (k + 1), h⟩ := by
      congr 1; ext; dsimp; omega
    .cons hadj ((spineWalkAux p k (a + 1) (by omega)).copy rfl heq)

private lemma mem_support_spineWalkAux {r : ℕ} (p : Fin r → ℕ) :
    ∀ (k a : ℕ) (h : a + k < r) {v : Fin r ⊕ (Σ i : Fin r, Fin (p i))},
      v ∈ (spineWalkAux p k a h).support →
      ∃ i : Fin r, v = .inl i ∧ a ≤ i.val ∧ i.val ≤ a + k
  | 0, a, h, v, hv => by
    simp only [spineWalkAux, Walk.support_nil, List.mem_singleton] at hv
    exact ⟨⟨a, h⟩, hv, le_rfl, le_rfl⟩
  | k + 1, a, h, v, hv => by
    simp only [spineWalkAux, Walk.support_cons, Walk.support_copy, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨⟨a, _⟩, rfl, le_rfl, Nat.le_add_right a (k + 1)⟩
    · obtain ⟨i, rfl, hlo, hhi⟩ := mem_support_spineWalkAux p k (a + 1) (by omega) hv
      exact ⟨i, rfl, by omega, by omega⟩

private lemma isPath_spineWalkAux {r : ℕ} (p : Fin r → ℕ) :
    ∀ (k a : ℕ) (h : a + k < r), (spineWalkAux p k a h).IsPath
  | 0, _, _ => Walk.IsPath.nil
  | k + 1, a, h => by
    rw [spineWalkAux, Walk.cons_isPath_iff]
    refine ⟨(Walk.isPath_copy _ _ _).mpr (isPath_spineWalkAux p k (a + 1) (by omega)), ?_⟩
    rw [Walk.support_copy]
    intro hmem
    obtain ⟨i, hi, hlo, _⟩ := mem_support_spineWalkAux p k (a + 1) (by omega) hmem
    have : a = i.val := congrArg Fin.val (Sum.inl.inj hi)
    omega

private lemma walkWeight_spineWalkAux {r : ℕ} (p : Fin r → ℕ) (sp : ℕ → ℕ)
    (lw : (Σ i : Fin r, Fin (p i)) → ℕ) :
    ∀ (k a : ℕ) (h : a + k < r),
      walkWeight (caterpillarWeight sp lw) (spineWalkAux p k a h) =
        ((∑ m ∈ Finset.Ico a (a + k), sp m : ℕ) : ℝ)
  | 0, a, _ => by simp [spineWalkAux]
  | k + 1, a, h => by
    rw [spineWalkAux, walkWeight_cons, walkWeight_copy,
      walkWeight_spineWalkAux p sp lw k (a + 1) (by omega)]
    have hhead : caterpillarWeight sp lw
        s(Sum.inl ⟨a, Nat.lt_of_le_of_lt (Nat.le_add_right a (k + 1)) h⟩,
          Sum.inl ⟨a + 1, by omega⟩) = (sp a : ℝ) := by
      simp [caterpillarEdgeWeightNat]
    have hsum : ∑ m ∈ Finset.Ico a (a + (k + 1)), sp m =
        sp a + ∑ m ∈ Finset.Ico (a + 1) (a + 1 + k), sp m := by
      have heq : a + 1 + k = a + (k + 1) := by omega
      rw [heq, ← Finset.insert_Ico_succ_left_eq_Ico (by omega),
        Finset.sum_insert (by simp)]
      rfl
    rw [hhead, hsum]
    push_cast
    ring

private lemma treeDist_caterpillarGraph_inr_of_le {r : ℕ} {p : Fin r → ℕ} (hr : 1 ≤ r)
    (sp : ℕ → ℕ) (lw : (Σ i : Fin r, Fin (p i)) → ℕ)
    {x y : Σ i : Fin r, Fin (p i)} (hxy : x ≠ y) (hle : x.1.1 ≤ y.1.1) :
    treeDist (isTree_caterpillarGraph p hr) (caterpillarWeight sp lw) (.inr x) (.inr y) =
      ((caterpillarLeafDistNat sp lw x y : ℕ) : ℝ) := by
  have hk : x.1.1 + (y.1.1 - x.1.1) < r := by have := y.1.isLt; omega
  have hend : (Sum.inl ⟨x.1.1 + (y.1.1 - x.1.1), hk⟩ :
      Fin r ⊕ (Σ i : Fin r, Fin (p i))) = .inl y.1 := by
    congr 1; ext; dsimp; omega
  let qSpine : (caterpillarGraph p).Walk (.inl x.1) (.inl y.1) :=
    (spineWalkAux p (y.1.1 - x.1.1) x.1.1 hk).copy rfl hend
  have hadjL : (caterpillarGraph p).Adj (.inr x) (.inl x.1) := rfl
  have hadjR : (caterpillarGraph p).Adj (.inl y.1) (.inr y) := rfl
  let qFull : (caterpillarGraph p).Walk (.inr x) (.inr y) :=
    .cons hadjL (qSpine.concat hadjR)
  have hqSpinePath : qSpine.IsPath :=
    (Walk.isPath_copy _ _ _).mpr (isPath_spineWalkAux p (y.1.1 - x.1.1) x.1.1 hk)
  have hyNotMem : (Sum.inr y : Fin r ⊕ (Σ i : Fin r, Fin (p i))) ∉ qSpine.support := by
    rw [Walk.support_copy]
    intro hmem
    obtain ⟨i, hi, _, _⟩ := mem_support_spineWalkAux p (y.1.1 - x.1.1) x.1.1 hk hmem
    exact Sum.inr_ne_inl hi
  have hqConcatPath : (qSpine.concat hadjR).IsPath := hqSpinePath.concat hyNotMem hadjR
  have hxNotMem : (Sum.inr x : Fin r ⊕ (Σ i : Fin r, Fin (p i))) ∉
      (qSpine.concat hadjR).support := by
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (hmem | hEq)
    · rw [Walk.support_copy] at hmem
      obtain ⟨i, hi, _, _⟩ := mem_support_spineWalkAux p (y.1.1 - x.1.1) x.1.1 hk hmem
      exact Sum.inr_ne_inl hi
    · exact hxy (Sum.inr.inj hEq)
  have hqFullPath : qFull.IsPath := Walk.IsPath.cons hqConcatPath hxNotMem
  rw [treeDist_eq_walkWeight_of_isPath (isTree_caterpillarGraph p hr) _ hqFullPath]
  simp only [qFull, qSpine, Walk.concat_eq_append, walkWeight_cons, walkWeight_append,
    walkWeight_copy, walkWeight_nil, add_zero, walkWeight_spineWalkAux, caterpillarWeight_mk,
    caterpillarEdgeWeightNat, caterpillarLeafDistNat, Nat.min_eq_left hle, Nat.max_eq_right hle,
    Nat.add_sub_of_le hle]
  push_cast
  ring

/-- **Computable Leaf-to-Leaf Distance Formula on `caterpillarGraph p`**: for any distinct pendant
leaves `.inr x` and `.inr y` (`x ≠ y`) of `caterpillarGraph p` (`1 ≤ r`), the weighted tree
distance equals `lw x + lw y + ∑ m ∈ Finset.Ico (min x.1.1 y.1.1) (max x.1.1 y.1.1), sp m`. -/
theorem treeDist_caterpillarGraph_inr {r : ℕ} {p : Fin r → ℕ} (hr : 1 ≤ r)
    (sp : ℕ → ℕ) (lw : (Σ i : Fin r, Fin (p i)) → ℕ)
    {x y : Σ i : Fin r, Fin (p i)} (hxy : x ≠ y) :
    treeDist (isTree_caterpillarGraph p hr) (caterpillarWeight sp lw) (.inr x) (.inr y) =
      ((lw x + lw y + ∑ m ∈ Finset.Ico (min x.1.1 y.1.1) (max x.1.1 y.1.1), sp m : ℕ) : ℝ) := by
  change treeDist (isTree_caterpillarGraph p hr) (caterpillarWeight sp lw) (.inr x) (.inr y) =
    ((caterpillarLeafDistNat sp lw x y : ℕ) : ℝ)
  rcases le_total x.1.1 y.1.1 with hle | hle
  · exact treeDist_caterpillarGraph_inr_of_le hr sp lw hxy hle
  · rw [treeDist_comm, caterpillarLeafDistNat_comm]
    exact treeDist_caterpillarGraph_inr_of_le hr sp lw hxy.symm hle

/-- Canonical equivalence between the index type `Σ i : Fin r, Fin (p i)` of pendant vertices and
`(caterpillarGraph p).leafSet` under the sharp endpoint-leaf guards. -/
def caterpillarLeafEquiv {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ p ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ p ⟨0, hr⟩ ∧ 1 ≤ p ⟨r - 1, by omega⟩) :
    (Σ i : Fin r, Fin (p i)) ≃ (caterpillarGraph p).leafSet where
  toFun x := ⟨.inr x, isLeaf_caterpillarGraph_inr p x.1 x.2⟩
  invFun u :=
    have hu : u.1 ∈ Set.range Sum.inr := by
      rw [← leafSet_caterpillarGraph p hr hr1 hr2]; exact u.2
    match h : u.1 with
    | .inr x => x
    | .inl _ => False.elim <| by rw [h] at hu; rcases hu with ⟨_, hx⟩; exact Sum.inr_ne_inl hx
  left_inv _ := rfl
  right_inv := fun ⟨u, hu⟩ ↦ by
    rcases u with i | x
    · exfalso
      have hu' : (Sum.inl i : Fin r ⊕ (Σ j : Fin r, Fin (p j))) ∈ Set.range Sum.inr := by
        rw [← leafSet_caterpillarGraph p hr hr1 hr2]; exact hu
      rcases hu' with ⟨_, hx⟩
      exact Sum.inr_ne_inl hx
    · rfl

@[simp]
lemma caterpillarLeafEquiv_coe_apply {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ p ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ p ⟨0, hr⟩ ∧ 1 ≤ p ⟨r - 1, by omega⟩)
    (x : Σ i : Fin r, Fin (p i)) :
    (caterpillarLeafEquiv p hr hr1 hr2 x).1 = .inr x := by
  rfl

private lemma pairwise_disjoint_two_intervals {a₁ b₁ a₂ b₂ : ℝ} (hlt : b₁ < a₂) :
    Pairwise (fun i j : Fin 2 ↦
      Disjoint (Set.Icc (![a₁, a₂] i) (![b₁, b₂] i))
        (Set.Icc (![a₁, a₂] j) (![b₁, b₂] j))) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rw [Set.disjoint_iff]; rintro x ⟨⟨_, hx1⟩, ⟨hx2, _⟩⟩; simp at hx1 hx2; linarith
  · rw [Set.disjoint_iff]; rintro x ⟨⟨hx2, _⟩, ⟨_, hx1⟩⟩; simp at hx1 hx2; linarith
  · exact (hij rfl).elim

/-- Bridge theorem reducing `IsPCG G` on `caterpillarGraph p` to the decidable natural-number leaf
distance condition `dMin ≤ caterpillarLeafDistNat sp lw (σ₀ u) (σ₀ v) ≤ dMax`. -/
theorem isPCG_of_caterpillarGraph {V : Type*} (G : SimpleGraph V)
    {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ p ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ p ⟨0, hr⟩ ∧ 1 ≤ p ⟨r - 1, by omega⟩)
    (sp : ℕ → ℕ) (lw : (Σ i : Fin r, Fin (p i)) → ℕ)
    (dMin dMax : ℕ) (hd : dMin ≤ dMax)
    (σ₀ : V ≃ (Σ i : Fin r, Fin (p i)))
    (hadj : ∀ u v : V, u ≠ v →
      (G.Adj u v ↔
        dMin ≤ caterpillarLeafDistNat sp lw (σ₀ u) (σ₀ v) ∧
        caterpillarLeafDistNat sp lw (σ₀ u) (σ₀ v) ≤ dMax)) :
    IsPCG G := by
  have hp0 : 1 ≤ p ⟨0, hr⟩ := by
    by_cases h1 : r = 1
    · exact Nat.le_of_succ_le (hr1 h1)
    · exact (hr2 (by omega)).1
  have hnt : Nontrivial (Fin r ⊕ (Σ i : Fin r, Fin (p i))) :=
    ⟨.inl ⟨0, hr⟩, .inr ⟨⟨0, hr⟩, ⟨0, hp0⟩⟩, Sum.inl_ne_inr⟩
  rw [isPCG_iff]
  refine ⟨Fin r ⊕ (Σ i : Fin r, Fin (p i)), inferInstance, caterpillarGraph p,
    isTree_caterpillarGraph p hr, caterpillarWeight sp lw, (dMin : ℝ), (dMax : ℝ),
    σ₀.trans (caterpillarLeafEquiv p hr hr1 hr2), ?_⟩
  rw [isPCGOf_iff]
  refine ⟨hnt, caterpillarWeight_nonneg sp lw,
    Nat.cast_nonneg dMin, Nat.cast_le.mpr hd, fun u v huv ↦ ?_⟩
  rw [hadj u v huv]
  simp only [Equiv.trans_apply, caterpillarLeafEquiv_coe_apply,
    treeDist_caterpillarGraph_inr hr sp lw (σ₀.injective.ne huv), Set.mem_Icc, Nat.cast_le]
  rfl

/-- Bridge theorem reducing `IsMultiIntervalPCGOf 2 G` on `caterpillarGraph p` to the decidable
natural-number two-interval leaf distance condition. -/
theorem isMultiIntervalPCGOf_two_of_caterpillarGraph {V : Type*} (G : SimpleGraph V)
    {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ p ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ p ⟨0, hr⟩ ∧ 1 ≤ p ⟨r - 1, by omega⟩)
    (sp : ℕ → ℕ) (lw : (Σ i : Fin r, Fin (p i)) → ℕ)
    (m1 M1 m2 M2 : ℕ) (h1 : m1 ≤ M1) (h12 : M1 < m2) (h2 : m2 ≤ M2)
    (σ₀ : V ≃ (Σ i : Fin r, Fin (p i)))
    (hadj : ∀ u v : V, u ≠ v →
      (G.Adj u v ↔
        (m1 ≤ caterpillarLeafDistNat sp lw (σ₀ u) (σ₀ v) ∧
          caterpillarLeafDistNat sp lw (σ₀ u) (σ₀ v) ≤ M1) ∨
        (m2 ≤ caterpillarLeafDistNat sp lw (σ₀ u) (σ₀ v) ∧
          caterpillarLeafDistNat sp lw (σ₀ u) (σ₀ v) ≤ M2))) :
    IsMultiIntervalPCGOf 2 G (isTree_caterpillarGraph p hr) (caterpillarWeight sp lw)
      ![(m1 : ℝ), (m2 : ℝ)] ![(M1 : ℝ), (M2 : ℝ)]
      (σ₀.trans (caterpillarLeafEquiv p hr hr1 hr2)) := by
  have hp0 : 1 ≤ p ⟨0, hr⟩ := by
    by_cases h : r = 1
    · exact Nat.le_of_succ_le (hr1 h)
    · exact (hr2 (by omega)).1
  have hnt : Nontrivial (Fin r ⊕ (Σ i : Fin r, Fin (p i))) :=
    ⟨.inl ⟨0, hr⟩, .inr ⟨⟨0, hr⟩, ⟨0, hp0⟩⟩, Sum.inl_ne_inr⟩
  rw [isMultiIntervalPCGOf_iff]
  refine ⟨hnt, caterpillarWeight_nonneg sp lw, fun i ↦ by fin_cases i <;> simp [h1, h2],
    pairwise_disjoint_two_intervals (Nat.cast_lt.mpr h12), fun u v huv ↦ ?_⟩
  rw [hadj u v huv, Fin.exists_fin_two]
  simp only [Equiv.trans_apply, caterpillarLeafEquiv_coe_apply,
    treeDist_caterpillarGraph_inr hr sp lw (σ₀.injective.ne huv),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc, Nat.cast_le]
  rfl

/-- Bridge theorem reducing `IsMultiIntervalPCG 2 G` on `caterpillarGraph p` to the decidable
natural-number two-interval leaf distance condition. -/
theorem isMultiIntervalPCG_two_of_caterpillarGraph {V : Type*} (G : SimpleGraph V)
    {r : ℕ} (p : Fin r → ℕ) (hr : 1 ≤ r)
    (hr1 : r = 1 → 2 ≤ p ⟨0, hr⟩)
    (hr2 : 2 ≤ r → 1 ≤ p ⟨0, hr⟩ ∧ 1 ≤ p ⟨r - 1, by omega⟩)
    (sp : ℕ → ℕ) (lw : (Σ i : Fin r, Fin (p i)) → ℕ)
    (m1 M1 m2 M2 : ℕ) (h1 : m1 ≤ M1) (h12 : M1 < m2) (h2 : m2 ≤ M2)
    (σ₀ : V ≃ (Σ i : Fin r, Fin (p i)))
    (hadj : ∀ u v : V, u ≠ v →
      (G.Adj u v ↔
        (m1 ≤ caterpillarLeafDistNat sp lw (σ₀ u) (σ₀ v) ∧
          caterpillarLeafDistNat sp lw (σ₀ u) (σ₀ v) ≤ M1) ∨
        (m2 ≤ caterpillarLeafDistNat sp lw (σ₀ u) (σ₀ v) ∧
          caterpillarLeafDistNat sp lw (σ₀ u) (σ₀ v) ≤ M2))) :
    IsMultiIntervalPCG 2 G :=
  isMultiIntervalPCG_iff.mpr
    ⟨_, inferInstance, _, _, _, _, _, _,
      isMultiIntervalPCGOf_two_of_caterpillarGraph G p hr hr1 hr2 sp lw m1 M1 m2 M2 h1 h12 h2 σ₀
        hadj⟩

end ParameterizedCaterpillarDistance

/-! ### 2. 7-Node PCG Witnesses and Figure 3 Caterpillar Witnesses -/

section CaterpillarWitnesses

/-- The 5-spine, 7-leaf caterpillar degree profile `![2, 1, 1, 1, 2]` used for the 7-node
1-interval PCG witnesses of $G_6 \setminus \{4\}$, $G_7 \setminus \{4\}$, and $G_4 \setminus \{1\}$
(`13664-ARX.tex:160-162, 199-201`). -/
abbrev catProfile7 : Fin 5 → ℕ := ![2, 1, 1, 1, 2]

/-- The 6-spine, 8-leaf caterpillar degree profile `![2, 1, 1, 1, 1, 2]` depicted in Figure 3
(`13664-ARX.tex:220-221, 282-290`). -/
abbrev catProfile8 : Fin 6 → ℕ := ![2, 1, 1, 1, 1, 2]

/-- The 8-leaf caterpillar `caterpillarGraph catProfile8` of Figure 3 is a complete caterpillar. -/
theorem isCompleteCaterpillar_caterpillarGraph_catProfile8 :
    (caterpillarGraph catProfile8).IsCompleteCaterpillar :=
  isCompleteCaterpillar_caterpillarGraph (by decide) fun i ↦ by fin_cases i <;> decide

/-- The 8-leaf caterpillar `caterpillarGraph catProfile8` of Figure 3 is an unrooted full binary
tree in which every internal vertex has degree 3 (`13664-ARX.tex:220-221`). -/
theorem isUnrootedFullBinaryTree_caterpillarGraph_catProfile8 :
    IsUnrootedFullBinaryTree (caterpillarGraph catProfile8) := by
  rw [isUnrootedFullBinaryTree_iff]
  refine ⟨isTree_caterpillarGraph catProfile8 (by decide), fun v hnl ↦ ?_⟩
  rw [isLeaf_iff_degree_eq_one] at hnl
  rw [ncard_neighborSet]
  revert v hnl; decide

/-- Enumeration of the 7 leaves of `caterpillarGraph catProfile7` in left-to-right order. -/
@[expose]
def catProfile7LeafEquiv : Fin 7 ≃ (Σ i : Fin 5, Fin (catProfile7 i)) where
  toFun
    | 0 => ⟨0, ⟨0, by decide⟩⟩ | 1 => ⟨0, ⟨1, by decide⟩⟩ | 2 => ⟨1, ⟨0, by decide⟩⟩
    | 3 => ⟨2, ⟨0, by decide⟩⟩ | 4 => ⟨3, ⟨0, by decide⟩⟩ | 5 => ⟨4, ⟨0, by decide⟩⟩
    | 6 => ⟨4, ⟨1, by decide⟩⟩
  invFun x :=
    match x.1, x.2.val with
    | 0, 0 => 0 | 0, _ => 1 | 1, _ => 2 | 2, _ => 3 | 3, _ => 4 | 4, 0 => 5 | 4, _ => 6
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

/-- Enumeration of the 8 leaves of `caterpillarGraph catProfile8` in left-to-right order
(corresponding to leaf positions `1..8` in Figure 3 of `13664-ARX.tex:282-290`). -/
@[expose]
def catProfile8LeafEquiv : Fin 8 ≃ (Σ i : Fin 6, Fin (catProfile8 i)) where
  toFun
    | 0 => ⟨0, ⟨0, by decide⟩⟩ | 1 => ⟨0, ⟨1, by decide⟩⟩ | 2 => ⟨1, ⟨0, by decide⟩⟩
    | 3 => ⟨2, ⟨0, by decide⟩⟩ | 4 => ⟨3, ⟨0, by decide⟩⟩ | 5 => ⟨4, ⟨0, by decide⟩⟩
    | 6 => ⟨5, ⟨0, by decide⟩⟩ | 7 => ⟨5, ⟨1, by decide⟩⟩
  invFun x :=
    match x.1, x.2.val with
    | 0, 0 => 0 | 0, _ => 1 | 1, _ => 2 | 2, _ => 3
    | 3, _ => 4 | 4, _ => 5 | 5, 0 => 6 | 5, _ => 7
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

private def g4DeleteNode1Equiv : {v : Fin 8 | v ≠ 0} ≃ Fin 7 where
  toFun v := (![0, 3, 1, 2, 5, 0, 6, 4] : Fin 8 → Fin 7) v.1
  invFun := ![⟨5, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩,
    ⟨7, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]
  left_inv v := by revert v; decide
  right_inv i := by revert i; decide

private def g6DeleteNode4Equiv : {v : Fin 8 | v ≠ 3} ≃ Fin 7 where
  toFun v := (![2, 4, 6, 0, 0, 1, 5, 3] : Fin 8 → Fin 7) v.1
  invFun := ![⟨4, by decide⟩, ⟨5, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩,
    ⟨1, by decide⟩, ⟨6, by decide⟩, ⟨2, by decide⟩]
  left_inv v := by revert v; decide
  right_inv i := by revert i; decide

private def g7DeleteNode4Equiv : {v : Fin 8 | v ≠ 3} ≃ Fin 7 where
  toFun v := (![2, 0, 5, 0, 3, 1, 6, 4] : Fin 8 → Fin 7) v.1
  invFun := ![⟨1, by decide⟩, ⟨5, by decide⟩, ⟨0, by decide⟩, ⟨4, by decide⟩,
    ⟨7, by decide⟩, ⟨2, by decide⟩, ⟨6, by decide⟩]
  left_inv v := by revert v; decide
  right_inv i := by revert i; decide

/-- The 7-node subgraph $G_6 \setminus \{4\}$ (`G6.induce {v : Fin 8 | v ≠ 3}`) is a 1-interval PCG
(`13664-ARX.tex:160-162`), witnessed by `caterpillarGraph ![2, 1, 1, 1, 2]` with spine weights
`[3, 3, 2, 3]`, leaf weights `[4, 2, 2, 1, 5, 6, 1]`, and interval `[9, 14]`. -/
theorem isPCG_G6_delete_node4 : IsPCG (G6.induce {v : Fin 8 | v ≠ 3}) :=
  isPCG_of_caterpillarGraph (G6.induce {v : Fin 8 | v ≠ 3}) catProfile7 (by decide)
    (by decide) (by decide) ([3, 3, 2, 3].getD · 0)
    ((![4, 2, 2, 1, 5, 6, 1] : Fin 7 → ℕ) ∘ catProfile7LeafEquiv.symm)
    9 14 (by decide) (g6DeleteNode4Equiv.trans catProfile7LeafEquiv) (by decide)

/-- The 7-node subgraph $G_7 \setminus \{4\}$ (`G7.induce {v : Fin 8 | v ≠ 3}`) is a 1-interval PCG
(`13664-ARX.tex:160-162`), witnessed by `caterpillarGraph ![2, 1, 1, 1, 2]` with spine weights
`[1, 3, 3, 1]`, leaf weights `[3, 2, 6, 2, 6, 1, 3]`, and interval `[10, 15]`. -/
theorem isPCG_G7_delete_node4 : IsPCG (G7.induce {v : Fin 8 | v ≠ 3}) :=
  isPCG_of_caterpillarGraph (G7.induce {v : Fin 8 | v ≠ 3}) catProfile7 (by decide)
    (by decide) (by decide) ([1, 3, 3, 1].getD · 0)
    ((![3, 2, 6, 2, 6, 1, 3] : Fin 7 → ℕ) ∘ catProfile7LeafEquiv.symm)
    10 15 (by decide) (g7DeleteNode4Equiv.trans catProfile7LeafEquiv) (by decide)

/-- The 7-node subgraph $G_4 \setminus \{1\}$ (`G4.induce {v : Fin 8 | v ≠ 0}`) is a 1-interval PCG
(`13664-ARX.tex:199-201`), witnessed by `caterpillarGraph ![2, 1, 1, 1, 2]` with spine weights
`[3, 2, 1, 4]`, leaf weights `[1, 6, 6, 1, 4, 2, 6]`, and interval `[11, 17]`. -/
theorem isPCG_G4_delete_node1 : IsPCG (G4.induce {v : Fin 8 | v ≠ 0}) :=
  isPCG_of_caterpillarGraph (G4.induce {v : Fin 8 | v ≠ 0}) catProfile7 (by decide)
    (by decide) (by decide) ([3, 2, 1, 4].getD · 0)
    ((![1, 6, 6, 1, 4, 2, 6] : Fin 7 → ℕ) ∘ catProfile7LeafEquiv.symm)
    11 17 (by decide) (g4DeleteNode1Equiv.trans catProfile7LeafEquiv) (by decide)

private lemma removalSeq_singleton_universal {V : Type*} {G : SimpleGraph V} {u : V}
    (hu : G.IsUniversal u) :
    IsUniversalOrAlmostUniversalRemovalSeq G Set.univ [u] :=
  .cons (Set.mem_univ u) (Or.inl fun _ hw ↦ hu (fun h ↦ hw (Subtype.ext h))) (.nil _)

private lemma removalSeq_singleton_almostUniversal {V : Type*} {G : SimpleGraph V} {u : V}
    (hu : IsAlmostUniversal G u) :
    IsUniversalOrAlmostUniversalRemovalSeq G Set.univ [u] := by
  refine .cons (Set.mem_univ u) (Or.inr ?_) (.nil _)
  rw [isAlmostUniversal_iff_exists] at hu ⊢
  rcases hu with ⟨v, hvu, hnad, hall⟩
  exact ⟨⟨v, Set.mem_univ v⟩, fun h ↦ hvu (congrArg Subtype.val h), hnad,
    fun w hwu hwv ↦ hall w.1 (fun h ↦ hwu (Subtype.ext h)) (fun h ↦ hwv (Subtype.ext h))⟩

/-- Concrete instantiation of `IsUniversalOrAlmostUniversalRemovalSeq` on $G_6$ via universal
node 4 (`3 : Fin 8`) (`13664-ARX.tex:160, 207`). -/
theorem isUniversalOrAlmostUniversalRemovalSeq_G6 :
    IsUniversalOrAlmostUniversalRemovalSeq G6 Set.univ [(3 : Fin 8)] :=
  removalSeq_singleton_universal isUniversal_G6_node4

/-- Concrete instantiation of `IsUniversalOrAlmostUniversalRemovalSeq` on $G_7$ via universal
node 4 (`3 : Fin 8`) (`13664-ARX.tex:160, 207`). -/
theorem isUniversalOrAlmostUniversalRemovalSeq_G7 :
    IsUniversalOrAlmostUniversalRemovalSeq G7 Set.univ [(3 : Fin 8)] :=
  removalSeq_singleton_universal isUniversal_G7_node4

/-- Concrete instantiation of `IsUniversalOrAlmostUniversalRemovalSeq` on $G_4$ via almost-universal
node 1 (`0 : Fin 8`) (`13664-ARX.tex:199, 207`). -/
theorem isUniversalOrAlmostUniversalRemovalSeq_G4 :
    IsUniversalOrAlmostUniversalRemovalSeq G4 Set.univ [(0 : Fin 8)] :=
  removalSeq_singleton_almostUniversal isAlmostUniversal_G4_node1

private def permSwap45 : Fin 8 ≃ Fin 8 where
  toFun := ![0, 1, 2, 3, 5, 4, 6, 7]
  invFun := ![0, 1, 2, 3, 5, 4, 6, 7]
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

private def permSwap45And67 : Fin 8 ≃ Fin 8 where
  toFun := ![0, 1, 2, 3, 5, 4, 7, 6]
  invFun := ![0, 1, 2, 3, 5, 4, 7, 6]
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

private def permSwap56 : Fin 8 ≃ Fin 8 where
  toFun := ![0, 1, 2, 3, 4, 6, 5, 7]
  invFun := ![0, 1, 2, 3, 4, 6, 5, 7]
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide

/-- Non-PCG graph $G_1$ is a $2$-interval-PCG (`13664-ARX.tex:118`, Figure 3). -/
theorem isMultiIntervalPCG_two_G1 : IsMultiIntervalPCG 2 G1 :=
  isMultiIntervalPCG_two_of_caterpillarGraph G1 catProfile8 (by decide) (by decide) (by decide)
    ([1, 1, 1, 1, 1].getD · 0)
    ((![2, 3, 1, 3, 1, 3, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
    5 7 9 11 (by decide) (by decide) (by decide) catProfile8LeafEquiv (by decide)

/-- Non-PCG graph $G_2$ is a $2$-interval-PCG (Corollary 3, `13664-ARX.tex:261-263`, Figure 3). -/
theorem isMultiIntervalPCG_two_G2 : IsMultiIntervalPCG 2 G2 :=
  isMultiIntervalPCG_two_of_caterpillarGraph G2 catProfile8 (by decide) (by decide) (by decide)
    ([1, 2, 3, 1, 2].getD · 0)
    ((![4, 2, 1, 2, 1, 1, 3, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
    3 7 15 17 (by decide) (by decide) (by decide) catProfile8LeafEquiv (by decide)

/-- Non-PCG graph $G_3$ is a $2$-interval-PCG (Corollary 3, `13664-ARX.tex:261-263`, Figure 3 with
spine weights `[2, 3, 3, 2, 2]`). -/
theorem isMultiIntervalPCG_two_G3 : IsMultiIntervalPCG 2 G3 :=
  isMultiIntervalPCG_two_of_caterpillarGraph G3 catProfile8 (by decide) (by decide) (by decide)
    ([2, 3, 3, 2, 2].getD · 0)
    ((![4, 2, 1, 3, 2, 1, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
    1 7 11 14 (by decide) (by decide) (by decide) catProfile8LeafEquiv (by decide)

/-- **Corollary 2 (`13664-ARX.tex:203-205`)**: Non-PCG graph $G_4$ is a $2$-interval-PCG. -/
theorem isMultiIntervalPCG_two_G4 : IsMultiIntervalPCG 2 G4 :=
  isMultiIntervalPCG_two_of_caterpillarGraph G4 catProfile8 (by decide) (by decide) (by decide)
    ([3, 1, 2, 1, 2].getD · 0)
    ((![5, 1, 3, 3, 3, 1, 1, 6] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
    5 7 11 15 (by decide) (by decide) (by decide)
    (permSwap45.trans catProfile8LeafEquiv) (by decide)

/-- Non-PCG graph $G_5$ is a $2$-interval-PCG (Corollary 3, `13664-ARX.tex:261-263`, Figure 3). -/
theorem isMultiIntervalPCG_two_G5 : IsMultiIntervalPCG 2 G5 :=
  isMultiIntervalPCG_two_of_caterpillarGraph G5 catProfile8 (by decide) (by decide) (by decide)
    ([3, 3, 1, 3, 3].getD · 0)
    ((![4, 3, 1, 3, 1, 3, 1, 6] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
    7 8 12 16 (by decide) (by decide) (by decide)
    (permSwap45And67.trans catProfile8LeafEquiv) (by decide)

/-- Non-PCG graph $G_6$ is a $2$-interval-PCG (Corollary 1, `13664-ARX.tex:163-165`, Figure 3). -/
theorem isMultiIntervalPCG_two_G6 : IsMultiIntervalPCG 2 G6 :=
  isMultiIntervalPCG_two_of_caterpillarGraph G6 catProfile8 (by decide) (by decide) (by decide)
    ([1, 3, 3, 1, 1].getD · 0)
    ((![4, 3, 3, 2, 2, 3, 1, 6] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
    7 10 13 13 (by decide) (by decide) (by decide) catProfile8LeafEquiv (by decide)

/-- Non-PCG graph $G_7$ is a $2$-interval-PCG (Corollary 1, `13664-ARX.tex:163-165`, Figure 3). -/
theorem isMultiIntervalPCG_two_G7 : IsMultiIntervalPCG 2 G7 :=
  isMultiIntervalPCG_two_of_caterpillarGraph G7 catProfile8 (by decide) (by decide) (by decide)
    ([3, 1, 3, 2, 3].getD · 0)
    ((![6, 1, 3, 2, 2, 1, 3, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
    6 8 11 15 (by decide) (by decide) (by decide)
    (permSwap56.trans catProfile8LeafEquiv) (by decide)

/-- **Corollary 1 (`13664-ARX.tex:163-165`)**: Non-PCG graphs $G_6$ and $G_7$ are in
$\mathrm{Int}_2$ (`IsMultiIntervalPCG 2`), deduced from Theorem 1 (`theo:universal`) since node 4
(`3 : Fin 8`) is universal in $G_6$ and $G_7$ and the 7-node graphs $G_6 \setminus \{4\}$ and
$G_7 \setminus \{4\}$ are PCGs. -/
theorem corollary_one : IsMultiIntervalPCG 2 G6 ∧ IsMultiIntervalPCG 2 G7 :=
  ⟨isMultiIntervalPCG_two_of_isUniversal_isPCG isUniversal_G6_node4 isPCG_G6_delete_node4,
   isMultiIntervalPCG_two_of_isUniversal_isPCG isUniversal_G7_node4 isPCG_G7_delete_node4⟩

/-- Verification of Corollary 1 via the iterated removal-sequence theorem
`isMultiIntervalPCG_of_removalSeq_isPCG` and concrete sequences
`isUniversalOrAlmostUniversalRemovalSeq_G6`, `isUniversalOrAlmostUniversalRemovalSeq_G7`. -/
theorem corollary_one_via_removalSeq : IsMultiIntervalPCG 2 G6 ∧ IsMultiIntervalPCG 2 G7 := by
  have hset : ({v : Fin 8 | v ∉ [(3 : Fin 8)]} : Set (Fin 8)) = {v : Fin 8 | v ≠ 3} := by
    ext v; simp
  exact ⟨isMultiIntervalPCG_of_removalSeq_isPCG isUniversalOrAlmostUniversalRemovalSeq_G6
      (hset.symm ▸ isPCG_G6_delete_node4),
    isMultiIntervalPCG_of_removalSeq_isPCG isUniversalOrAlmostUniversalRemovalSeq_G7
      (hset.symm ▸ isPCG_G7_delete_node4)⟩

/-- **Corollary 2 (`13664-ARX.tex:203-205`)**: Non-PCG graph $G_4$ is a $2$-interval-PCG, deduced
from Theorem 2 (`theo:almost`) since node 1 (`0 : Fin 8`) is almost universal in $G_4$ and the
7-node graph $G_4 \setminus \{1\}$ is a PCG. -/
theorem corollary_two : IsMultiIntervalPCG 2 G4 :=
  isMultiIntervalPCG_two_of_isAlmostUniversal_isPCG isAlmostUniversal_G4_node1
    isPCG_G4_delete_node1

/-- Verification of Corollary 2 via the iterated removal-sequence theorem
`isMultiIntervalPCG_of_removalSeq_isPCG` and `isUniversalOrAlmostUniversalRemovalSeq_G4`. -/
theorem corollary_two_via_removalSeq : IsMultiIntervalPCG 2 G4 := by
  have hset : ({v : Fin 8 | v ∉ [(0 : Fin 8)]} : Set (Fin 8)) = {v : Fin 8 | v ≠ 0} := by
    ext v; simp
  exact isMultiIntervalPCG_of_removalSeq_isPCG isUniversalOrAlmostUniversalRemovalSeq_G4
    (hset.symm ▸ isPCG_G4_delete_node1)

/-- **Corollary 3 (`13664-ARX.tex:261-263`)**: Non-PCG graphs $G_2$, $G_3$, and $G_5$ are
$2$-interval-PCGs. -/
theorem corollary_three :
    IsMultiIntervalPCG 2 G2 ∧ IsMultiIntervalPCG 2 G3 ∧ IsMultiIntervalPCG 2 G5 :=
  ⟨isMultiIntervalPCG_two_G2, isMultiIntervalPCG_two_G3, isMultiIntervalPCG_two_G5⟩

/-- Every one of the seven 8-node non-PCG graphs $G_1, \dots, G_7$ (`nonPCGGraph i` for
`i : Fin 7`) is a $2$-interval-PCG (`13664-ARX.tex:265-296`). -/
theorem forall_isMultiIntervalPCG_two_nonPCGGraph (i : Fin 7) :
    IsMultiIntervalPCG 2 (nonPCGGraph i) := by
  fin_cases i
  · exact isMultiIntervalPCG_two_G1
  · exact isMultiIntervalPCG_two_G2
  · exact isMultiIntervalPCG_two_G3
  · exact isMultiIntervalPCG_two_G4
  · exact isMultiIntervalPCG_two_G5
  · exact isMultiIntervalPCG_two_G6
  · exact isMultiIntervalPCG_two_G7

/-- Concrete `IsMultiIntervalPCGOf 2` witness on `caterpillarGraph catProfile8` for each of the
seven 8-node non-PCG graphs `nonPCGGraph i` (`13664-ARX.tex:282-290`). -/
theorem exists_catProfile8_isMultiIntervalPCGOf_two (i : Fin 7) :
    ∃ (w : Sym2 (Fin 6 ⊕ (Σ j : Fin 6, Fin (catProfile8 j))) → ℝ) (a b : Fin 2 → ℝ)
      (σ : Fin 8 ≃ (caterpillarGraph catProfile8).leafSet),
      IsMultiIntervalPCGOf 2 (nonPCGGraph i) (isTree_caterpillarGraph catProfile8 (by decide))
        w a b σ := by
  fin_cases i
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_of_caterpillarGraph G1 catProfile8 (by decide)
      (by decide) (by decide) ([1, 1, 1, 1, 1].getD · 0)
      ((![2, 3, 1, 3, 1, 3, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
      5 7 9 11 (by decide) (by decide) (by decide) catProfile8LeafEquiv (by decide)⟩
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_of_caterpillarGraph G2 catProfile8 (by decide)
      (by decide) (by decide) ([1, 2, 3, 1, 2].getD · 0)
      ((![4, 2, 1, 2, 1, 1, 3, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
      3 7 15 17 (by decide) (by decide) (by decide) catProfile8LeafEquiv (by decide)⟩
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_of_caterpillarGraph G3 catProfile8 (by decide)
      (by decide) (by decide) ([2, 3, 3, 2, 2].getD · 0)
      ((![4, 2, 1, 3, 2, 1, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
      1 7 11 14 (by decide) (by decide) (by decide) catProfile8LeafEquiv (by decide)⟩
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_of_caterpillarGraph G4 catProfile8 (by decide)
      (by decide) (by decide) ([3, 1, 2, 1, 2].getD · 0)
      ((![5, 1, 3, 3, 3, 1, 1, 6] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
      5 7 11 15 (by decide) (by decide) (by decide)
      (permSwap45.trans catProfile8LeafEquiv) (by decide)⟩
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_of_caterpillarGraph G5 catProfile8 (by decide)
      (by decide) (by decide) ([3, 3, 1, 3, 3].getD · 0)
      ((![4, 3, 1, 3, 1, 3, 1, 6] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
      7 8 12 16 (by decide) (by decide) (by decide)
      (permSwap45And67.trans catProfile8LeafEquiv) (by decide)⟩
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_of_caterpillarGraph G6 catProfile8 (by decide)
      (by decide) (by decide) ([1, 3, 3, 1, 1].getD · 0)
      ((![4, 3, 3, 2, 2, 3, 1, 6] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
      7 10 13 13 (by decide) (by decide) (by decide) catProfile8LeafEquiv (by decide)⟩
  · exact ⟨_, _, _, _, isMultiIntervalPCGOf_two_of_caterpillarGraph G7 catProfile8 (by decide)
      (by decide) (by decide) ([3, 1, 3, 2, 3].getD · 0)
      ((![6, 1, 3, 2, 2, 1, 3, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
      6 8 11 15 (by decide) (by decide) (by decide)
      (permSwap56.trans catProfile8LeafEquiv) (by decide)⟩

end CaterpillarWitnesses

/-! ### 3. Counterexample for Figure 3 (3rd Caterpillar, $G_3$) Typographical Discrepancy -/

section Fig3Errata

/-- The 28 unordered vertex pairs `(i, j)` (`i < j` in `Fin 8`). -/
@[expose]
def fin8UpperPairs : List (Fin 8 × Fin 8) :=
  ((List.finRange 8).flatMap fun i ↦ (List.finRange 8).map fun j ↦ (i, j)).filter
    fun p ↦ decide (p.1 < p.2)

/-- Number of unordered leaf pairs `i < j` (`i, j : Fin 8`) in `caterpillarGraph catProfile8` whose
distance under `(sp, lw)` falls in `[m1, M1] ∪ [m2, M2]`. -/
@[expose]
def countCat8IntervalPairs (sp : ℕ → ℕ) (lw : Fin 8 → ℕ) (m1 M1 m2 M2 : ℕ) : ℕ :=
  fin8UpperPairs.countP fun p ↦
    let d := caterpillarLeafDistNat sp (lw ∘ catProfile8LeafEquiv.symm)
      (catProfile8LeafEquiv p.1) (catProfile8LeafEquiv p.2)
    (m1 ≤ d && d ≤ M1) || (m2 ≤ d && d ≤ M2)

/-- **Figure 3 (3rd Caterpillar, $G_3$) Typographical Discrepancy (`13664-ARX.tex:282-290`)**: the
literal printed spine weights `[3, 1, 2, 1, 2]` on the 3rd caterpillar of Figure 3 (copy-pasted from
the 4th caterpillar) with leaf weights `[4, 2, 1, 3, 2, 1, 1, 4]` yield `19` leaf-pair edges in
`[1, 7] ∪ [11, 14]`, whereas $G_3$ has `16` edges; the repaired spine weights `[2, 3, 3, 2, 2]`
yield `16` edges and realize $G_3$. -/
theorem fig3_G3_literal_spine_weights_edge_count :
    countCat8IntervalPairs ([3, 1, 2, 1, 2].getD · 0) ![4, 2, 1, 3, 2, 1, 1, 4] 1 7 11 14 = 19 ∧
    countCat8IntervalPairs ([2, 3, 3, 2, 2].getD · 0) ![4, 2, 1, 3, 2, 1, 1, 4] 1 7 11 14 = 16 ∧
    g3Edges.length = 16 ∧
    countCat8IntervalPairs ([3, 1, 2, 1, 2].getD · 0) ![4, 2, 1, 3, 2, 1, 1, 4] 1 7 11 14 ≠
      g3Edges.length := by
  have h19 :
      countCat8IntervalPairs ([3, 1, 2, 1, 2].getD · 0) ![4, 2, 1, 3, 2, 1, 1, 4] 1 7 11 14 = 19 :=
    by decide
  have h16 :
      countCat8IntervalPairs ([2, 3, 3, 2, 2].getD · 0) ![4, 2, 1, 3, 2, 1, 1, 4] 1 7 11 14 = 16 :=
    by decide
  have hg3 : g3Edges.length = 16 := length_edges_nonPCGGraph.2.2.1
  exact ⟨h19, h16, hg3, by omega⟩

/-- Strong impossibility for the Figure 3 ($G_3$) literal spine weights `[3, 1, 2, 1, 2]`: **no**
leaf bijection `σ` realizes $G_3$ on the literal Figure 3 caterpillar with those weights and
intervals `[1, 7] ∪ [11, 14]`. -/
theorem not_exists_iso_fig3_G3_literal :
    ¬ ∃ σ : Fin 8 ≃ (caterpillarGraph catProfile8).leafSet,
      IsMultiIntervalPCGOf 2 G3 (isTree_caterpillarGraph catProfile8 (by decide))
        (caterpillarWeight ([3, 1, 2, 1, 2].getD · 0)
          ((![4, 2, 1, 3, 2, 1, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm))
        ![1, 11] ![7, 14] σ := by
  rintro ⟨σ, hpcg⟩
  rw [isMultiIntervalPCGOf_iff] at hpcg
  rcases hpcg with ⟨_, _, _, _, hadj⟩
  let sp : ℕ → ℕ := ([3, 1, 2, 1, 2].getD · 0)
  let lw : (Σ i : Fin 6, Fin (catProfile8 i)) → ℕ :=
    (![4, 2, 1, 3, 2, 1, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm
  let φ : Fin 8 ≃ (caterpillarGraph catProfile8).leafSet :=
    catProfile8LeafEquiv.trans
      (caterpillarLeafEquiv catProfile8 (by decide) (by decide) (by decide))
  let τ : Fin 8 ≃ Fin 8 := σ.trans φ.symm
  let S_G : Finset (Fin 8 × Fin 8) :=
    Finset.univ.filter (fun p : Fin 8 × Fin 8 ↦ p.1 ≠ p.2 ∧ G3.Adj p.1 p.2)
  let S_T : Finset (Fin 8 × Fin 8) :=
    Finset.univ.filter (fun p : Fin 8 × Fin 8 ↦
      p.1 ≠ p.2 ∧
      ((1 ≤ caterpillarLeafDistNat sp lw (catProfile8LeafEquiv p.1) (catProfile8LeafEquiv p.2) ∧
          caterpillarLeafDistNat sp lw (catProfile8LeafEquiv p.1) (catProfile8LeafEquiv p.2) ≤ 7) ∨
        (11 ≤ caterpillarLeafDistNat sp lw (catProfile8LeafEquiv p.1) (catProfile8LeafEquiv p.2) ∧
          caterpillarLeafDistNat sp lw (catProfile8LeafEquiv p.1) (catProfile8LeafEquiv p.2) ≤ 14)))
  have hσ_eq : ∀ u : Fin 8, (σ u).1 = .inr (catProfile8LeafEquiv (τ u)) := fun u ↦ by
    have h1 : φ (τ u) = σ u := φ.apply_symm_apply (σ u)
    simpa [φ] using congrArg Subtype.val h1.symm
  have hadj_nat : ∀ u v : Fin 8, u ≠ v →
      (G3.Adj u v ↔
        (1 ≤ caterpillarLeafDistNat sp lw (catProfile8LeafEquiv (τ u))
            (catProfile8LeafEquiv (τ v)) ∧
          caterpillarLeafDistNat sp lw (catProfile8LeafEquiv (τ u))
            (catProfile8LeafEquiv (τ v)) ≤ 7) ∨
        (11 ≤ caterpillarLeafDistNat sp lw (catProfile8LeafEquiv (τ u))
            (catProfile8LeafEquiv (τ v)) ∧
          caterpillarLeafDistNat sp lw (catProfile8LeafEquiv (τ u))
            (catProfile8LeafEquiv (τ v)) ≤ 14)) := by
    intro u v huv
    have h0 := hadj huv
    change G3.Adj u v ↔
      ∃ i, treeDist (isTree_caterpillarGraph catProfile8 (by decide))
        (caterpillarWeight sp lw) (σ u).1 (σ v).1 ∈
        Set.Icc (![1, 11] i) (![7, 14] i) at h0
    rw [h0, Fin.exists_fin_two, hσ_eq u, hσ_eq v,
      treeDist_caterpillarGraph_inr (by decide) sp lw
        (catProfile8LeafEquiv.injective.ne (τ.injective.ne huv))]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc]
    exact_mod_cast Iff.rfl
  have hcard : S_G.card = S_T.card := by
    refine Finset.card_bij (fun p _ ↦ (τ p.1, τ p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [S_G, S_T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨τ.injective.ne hp.1, (hadj_nat p.1 p.2 hp.1).mp hp.2⟩
    · intro _ _ _ _ h
      exact Prod.ext (τ.injective (congrArg Prod.fst h)) (τ.injective (congrArg Prod.snd h))
    · intro q hq
      simp only [S_G, S_T, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨(τ.symm q.1, τ.symm q.2), ⟨τ.symm.injective.ne hq.1, ?_⟩, by simp⟩
      have hadj_q := (hadj_nat (τ.symm q.1) (τ.symm q.2) (τ.symm.injective.ne hq.1)).mpr
      simp only [Equiv.apply_symm_apply] at hadj_q
      exact hadj_q hq.2
  have hG : S_G.card = 32 := by decide
  have hT : S_T.card = 38 := by decide
  omega

end Fig3Errata

end Papers.arxiv_2202_13844
