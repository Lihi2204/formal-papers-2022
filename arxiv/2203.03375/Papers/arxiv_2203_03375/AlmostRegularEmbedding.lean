module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Oliver Janzer, "Rational
   exponents near two", arXiv:2203.03375, https://arxiv.org/abs/2203.03375, DOI:
   https://doi.org/10.19086/aic.2022.9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2203_03375.Defs
public import Papers.arxiv_2203_03375.HeavyStars
public import Papers.arxiv_2203_03375.RichCopies

import PaperLib.Combinatorics.ExtremalGraphTheory.AlmostRegular
import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost-Regular Bipartite Embedding and Edge-Threshold Reduction for $F_{r,s}^t$

Formalizes the main embedding theorem on almost-regular bipartite graphs
and the Erdős–Simonovits / Conlon–Lee almost-regular bipartite reduction from Section 2 of David
Conlon and Oliver Janzer, *Rational Exponents Near Two* (`arXiv:2203.03375`, *Advances in
Combinatorics* 2022:9):

1. **Embedding $F_{r,s}^t$ into almost-regular bipartite graphs**:
   `exists_fPower_of_almostRegular_bipartite` and its contrapositive
   `not_exists_almostRegular_bipartite_of_fPower_free`.
2. **Almost-regular bipartite reduction**:
   `exists_fPower_of_card_edges_ge`, `exists_fPower_of_card_edges_gt`, and
   `exists_card_edgeFinset_le_of_fPower_free`.

## Main declarations

* `Papers.arxiv_2203_03375.exists_fPower_of_almostRegular_bipartite`
* `Papers.arxiv_2203_03375.not_exists_almostRegular_bipartite_of_fPower_free`
* `Papers.arxiv_2203_03375.exists_fPower_of_card_edges_ge`
* `Papers.arxiv_2203_03375.exists_fPower_of_card_edges_gt`
* `Papers.arxiv_2203_03375.exists_card_edgeFinset_le_of_fPower_free`

## Source correspondence

Corresponds to `aic_oliver.tex`:
- Section 2 ( and the preceding almost-regular bipartite reduction):
  `exists_fPower_of_almostRegular_bipartite`,
  `not_exists_almostRegular_bipartite_of_fPower_free`,
  `exists_fPower_of_card_edges_ge`,
  `exists_fPower_of_card_edges_gt`,
  `exists_card_edgeFinset_le_of_fPower_free`.

## Formalization Notes

None. All declarations in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_03375

open Finset SimpleGraph

/-! ### 1. Combinatorial Counting and Fiber Helpers -/

private lemma branchLeafSet_eq_insert {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {r s : ℕ} (φ : LabelledFCopy G r s) (i : Fin r) :
    branchLeafSet φ i =
      insert (φ .center) (Finset.univ.image fun j : Fin s ↦ φ (.leaf i j)) := rfl

private lemma skipBranch_val {r : ℕ} (k : Fin r) (j : Fin (r - 1)) :
    (skipBranch k j).1 = if j.1 < k.1 then j.1 else j.1 + 1 := rfl

private lemma skipBranch_last_eq {r : ℕ} (hr : 1 ≤ r) (j : Fin (r - 1)) :
    skipBranch ⟨r - 1, by omega⟩ j = ⟨j.1, by omega⟩ := by
  ext
  rw [skipBranch_val]
  simp [j.isLt]

private lemma card_le_mul_of_fiber_le_real {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) {B : ℝ}
    (hf : ∀ a ∈ S, f a ∈ T)
    (hfib : ∀ b ∈ T, (#(S.filter fun a ↦ f a = b) : ℝ) ≤ B) :
    (#S : ℝ) ≤ (#T : ℝ) * B := by
  have hsum : #S = ∑ b ∈ T, #(S.filter fun a ↦ f a = b) :=
    Finset.card_eq_sum_card_fiberwise hf
  rw [hsum, Nat.cast_sum]
  calc
    ∑ b ∈ T, (#(S.filter fun a ↦ f a = b) : ℝ)
      ≤ ∑ _b ∈ T, B := Finset.sum_le_sum hfib
    _ = (#T : ℝ) * B := by
      rw [Finset.sum_const, nsmul_eq_mul]

private lemma card_piFinset_le_pow_real {ι γ : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → Finset γ) (B : ℝ)
    (hF : ∀ i : ι, (#(F i) : ℝ) ≤ B) :
    (#(Fintype.piFinset F) : ℝ) ≤ B ^ Fintype.card ι := by
  classical
  rw [Fintype.card_piFinset, Nat.cast_prod]
  calc
    ∏ i : ι, (#(F i) : ℝ)
      ≤ ∏ _i : ι, B := by
        gcongr with i
        exact hF i
    _ = B ^ Fintype.card ι := by
      rw [Finset.prod_const, Finset.card_univ]

private noncomputable def allCopies {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r s : ℕ) : Finset (LabelledFCopy G r s) := by
  classical
  let _ := Fintype.ofFinite (LabelledFCopy G r s)
  exact Finset.univ

private lemma mem_allCopies {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r s : ℕ} (φ : LabelledFCopy G r s) :
    φ ∈ allCopies G r s := by
  classical
  simp [allCopies]

private lemma labelledFCopy_ext {V : Type*} {G : SimpleGraph V} {r s : ℕ}
    {φ₁ φ₂ : LabelledFCopy G r s}
    (hc : φ₁ .center = φ₂ .center)
    (hm : ∀ i : Fin r, φ₁ (.mid i) = φ₂ (.mid i))
    (hl : ∀ (i : Fin r) (j : Fin s), φ₁ (.leaf i j) = φ₂ (.leaf i j)) :
    φ₁ = φ₂ := by
  ext x
  rcases x with _ | i | ⟨i, j⟩ | m
  · exact hc
  · exact hm i
  · exact hl i j
  · exact Fin.elim0 m

private lemma card_allCopies_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hdeg : ∀ v : V, (G.degree v : ℝ) ≤ B) :
    (#(allCopies G r s) : ℝ) ≤ (Fintype.card V : ℝ) * B ^ (r * s + r) := by
  classical
  have hfib_uz :
      ∀ (u : V) (z : Fin r → V),
        (#((allCopies G r s).filter fun φ ↦
            φ .center = u ∧ (fun i ↦ φ (.mid i)) = z) : ℝ) ≤ B ^ (r * s) := by
    intro u z
    let S_uz := (allCopies G r s).filter fun φ ↦ φ .center = u ∧ (fun i ↦ φ (.mid i)) = z
    let P := Fintype.piFinset fun p : Fin r × Fin s ↦ G.neighborFinset (z p.1)
    have hmap : ∀ φ ∈ S_uz, (fun p : Fin r × Fin s ↦ φ (.leaf p.1 p.2)) ∈ P := by
      intro φ hφ
      obtain ⟨_, _, hz⟩ := Finset.mem_filter.mp hφ
      rw [Fintype.mem_piFinset]
      intro p
      have hz_i : φ (.mid p.1) = z p.1 := congrFun hz p.1
      rw [mem_neighborFinset, ← hz_i]
      exact φ.toHom.map_adj ((treeRootedGraph_adj_mid_leaf p.1 p.1 p.2).mpr rfl)
    have hinj : Set.InjOn (fun φ : LabelledFCopy G r s ↦
        fun p : Fin r × Fin s ↦ φ (.leaf p.1 p.2)) S_uz := by
      intro φ₁ hφ₁ φ₂ hφ₂ hEq
      obtain ⟨_, hc₁, hz₁⟩ := Finset.mem_filter.mp hφ₁
      obtain ⟨_, hc₂, hz₂⟩ := Finset.mem_filter.mp hφ₂
      refine labelledFCopy_ext (hc₁.trans hc₂.symm) (fun i ↦ ?_) (fun i j ↦ congrFun hEq (i, j))
      exact (congrFun hz₁ i).trans (congrFun hz₂ i).symm
    have hcard_le : #S_uz ≤ #P := Finset.card_le_card_of_injOn _ hmap hinj
    calc
      (#S_uz : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hcard_le
      _ ≤ B ^ Fintype.card (Fin r × Fin s) :=
        card_piFinset_le_pow_real _ B fun p ↦ by
          rw [card_neighborFinset_eq_degree]
          exact hdeg (z p.1)
      _ = B ^ (r * s) := by simp [Fintype.card_prod]
  have hfib_u :
      ∀ u : V,
        (#((allCopies G r s).filter fun φ ↦ φ .center = u) : ℝ) ≤ B ^ (r * s + r) := by
    intro u
    let S_u := (allCopies G r s).filter fun φ ↦ φ .center = u
    let Z := Fintype.piFinset fun _ : Fin r ↦ G.neighborFinset u
    have hmap : ∀ φ ∈ S_u, (fun i : Fin r ↦ φ (.mid i)) ∈ Z := by
      intro φ hφ
      have hc : φ .center = u := (Finset.mem_filter.mp hφ).2
      rw [Fintype.mem_piFinset]
      intro i
      rw [mem_neighborFinset, ← hc]
      exact φ.toHom.map_adj (treeRootedGraph_adj_center_mid i)
    have hZ : (#Z : ℝ) ≤ B ^ r := by
      refine (card_piFinset_le_pow_real (fun _ : Fin r ↦ G.neighborFinset u) B
        fun _ ↦ ?_).trans_eq (by simp)
      rw [card_neighborFinset_eq_degree]
      exact hdeg u
    calc
      (#S_u : ℝ) ≤ (#Z : ℝ) * B ^ (r * s) := by
        refine card_le_mul_of_fiber_le_real S_u Z _ hmap fun z _ ↦ ?_
        rw [Finset.filter_filter]
        exact hfib_uz u z
      _ ≤ B ^ r * B ^ (r * s) := mul_le_mul_of_nonneg_right hZ (by positivity)
      _ = B ^ (r * s + r) := by ring
  calc
    (#(allCopies G r s) : ℝ) ≤ (#(Finset.univ : Finset V) : ℝ) * B ^ (r * s + r) :=
      card_le_mul_of_fiber_le_real (allCopies G r s) Finset.univ (fun φ ↦ φ .center)
        (fun _ _ ↦ Finset.mem_univ _) (fun u _ ↦ hfib_u u)
    _ = (Fintype.card V : ℝ) * B ^ (r * s + r) := by rw [Finset.card_univ]

/-! ### 2. Properties of the Branch Locus and Copy Bounds with Fixed Omit-Branch Leaves -/

private lemma center_mem_commonBranchLocus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ}
    (φ : LabelledFCopy G r s) (k : Fin r) {x : Fin (r - 1) × Fin s → V}
    (hx : omitBranchLeaves φ k = x) :
    φ .center ∈ commonBranchLocus G x := by
  rw [mem_commonBranchLocus_iff]
  refine ⟨fun i ↦ φ (.mid (skipBranch k i)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ h
    exact skipBranch_injective k (TreeRootedVertex.mid.inj (φ.injective h))
  · intro i h
    exact absurd (φ.injective h) (by simp)
  · intro p h
    have hp : x p = φ (.leaf (skipBranch k p.1) p.2) := by
      rw [← hx, omitBranchLeaves_apply]
    rw [hp] at h
    exact absurd (φ.injective h) (by simp)
  · intro i p h
    have hp : x p = φ (.leaf (skipBranch k p.1) p.2) := by
      rw [← hx, omitBranchLeaves_apply]
    rw [hp] at h
    exact absurd (φ.injective h) (by simp)
  · intro i
    exact φ.toHom.map_adj (treeRootedGraph_adj_center_mid _)
  · intro i j
    have hp : x (i, j) = φ (.leaf (skipBranch k i) j) := by
      rw [← hx, omitBranchLeaves_apply]
    rw [hp]
    exact φ.toHom.map_adj ((treeRootedGraph_adj_mid_leaf _ _ j).mpr rfl)

private lemma injective_of_omitBranchLeaves_eq {V : Type*} {G : SimpleGraph V} {r s : ℕ}
    (φ : LabelledFCopy G r s) (k : Fin r) {x : Fin (r - 1) × Fin s → V}
    (hx : omitBranchLeaves φ k = x) :
    Function.Injective x := by
  intro p₁ p₂ h
  have h1 : φ (.leaf (skipBranch k p₁.1) p₁.2) = φ (.leaf (skipBranch k p₂.1) p₂.2) := by
    simpa [← hx, omitBranchLeaves_apply] using h
  have hinj := TreeRootedVertex.leaf.inj (φ.injective h1)
  exact Prod.ext (skipBranch_injective k hinj.1) hinj.2

private lemma commonBranchLocus_adj_notMem_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hbip : G.IsBipartite) {x : Fin (r - 1) × Fin s → V} {u w : V}
    (hu : u ∈ commonBranchLocus G x) (hadj : G.Adj u w) :
    w ∉ commonBranchLocus G x := by
  obtain ⟨col⟩ := hbip
  let i₀ : Fin (r - 1) := ⟨0, by omega⟩
  let j₀ : Fin s := ⟨0, by omega⟩
  have hcol_eq : ∀ z ∈ commonBranchLocus G x, col z = col (x (i₀, j₀)) := by
    intro z hz
    obtain ⟨v, _, _, _, _, hadj₁, hadj₂⟩ := (mem_commonBranchLocus_iff G).mp hz
    have hne₁ : col z ≠ col (v i₀) := col.valid (hadj₁ i₀)
    have hne₂ : col (v i₀) ≠ col (x (i₀, j₀)) := col.valid (hadj₂ i₀ j₀)
    have hlt₁ := (col z).isLt
    have hlt₂ := (col (v i₀)).isLt
    have hlt₃ := (col (x (i₀, j₀))).isLt
    have hv₁ : (col z).1 ≠ (col (v i₀)).1 := fun h ↦ hne₁ (Fin.ext h)
    have hv₂ : (col (v i₀)).1 ≠ (col (x (i₀, j₀))).1 := fun h ↦ hne₂ (Fin.ext h)
    exact Fin.ext (by omega)
  intro hw
  have hcw := hcol_eq w hw
  have hcu := hcol_eq u hu
  exact col.valid hadj (hcu.trans hcw.symm)

private lemma card_nice_fiber_center_mid_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s M : ℕ} (hr : 1 ≤ r)
    {B : ℝ} (hdeg : ∀ w : V, (G.degree w : ℝ) ≤ B)
    (𝒜 : Finset (LabelledFCopy G r s)) (x : Fin (r - 1) × Fin s → V)
    (h𝒜 : ∀ φ ∈ 𝒜, IsNiceCopy G M φ ∧ omitBranchLeaves φ ⟨r - 1, by omega⟩ = x)
    (u v : V) :
    (#(𝒜.filter fun φ ↦ φ .center = u ∧ φ (.mid ⟨r - 1, by omega⟩) = v) : ℝ) ≤
      (M : ℝ) ^ (r - 1) * B ^ s := by
  let kLast : Fin r := ⟨r - 1, by omega⟩
  let F_uv := 𝒜.filter fun φ ↦ φ .center = u ∧ φ (.mid kLast) = v
  let S_star : Fin (r - 1) → Finset V := fun i ↦
    insert u (Finset.univ.image fun j : Fin s ↦ x (i, j))
  let T_mid : Fin (r - 1) → Finset V := fun i ↦
    if #(commonNeighbors G (S_star i)) ≤ M then commonNeighbors G (S_star i) else ∅
  have hT_card : ∀ i : Fin (r - 1), (#(T_mid i) : ℝ) ≤ (M : ℝ) := by
    intro i
    dsimp only [T_mid]
    split_ifs with hle
    · exact_mod_cast hle
    · simp
  let P_mid := Fintype.piFinset T_mid
  let P_leaf := Fintype.piFinset fun _ : Fin s ↦ G.neighborFinset v
  let f : LabelledFCopy G r s → (Fin (r - 1) → V) × (Fin s → V) := fun φ ↦
    (fun i ↦ φ (.mid (skipBranch kLast i)), fun j ↦ φ (.leaf kLast j))
  have hmap : ∀ φ ∈ F_uv, f φ ∈ P_mid ×ˢ P_leaf := by
    intro φ hφ
    obtain ⟨hφ𝒜, hcu, hmv⟩ := Finset.mem_filter.mp hφ
    obtain ⟨hnice, homit⟩ := h𝒜 φ hφ𝒜
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hS_eq : branchLeafSet φ (skipBranch kLast i) = S_star i := by
        rw [branchLeafSet_eq_insert, hcu]
        congr 1
        ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩⟩
        · rw [← hj, ← homit, omitBranchLeaves_apply]
        · rw [← hj, ← homit, omitBranchLeaves_apply]
      have hlight := (isNiceCopy_iff G).mp hnice (skipBranch kLast i)
      have hltM : #(commonNeighbors G (S_star i)) < M := by
        rw [← hS_eq]
        exact ((isLightStar_iff G).mp hlight).2.2
      have hmem_cn : φ (.mid (skipBranch kLast i)) ∈ commonNeighbors G (S_star i) := by
        rw [← hS_eq, mem_commonNeighbors_iff]
        intro w hw
        exact (mem_neighborFinset G _ _).mp
          (branchLeafSet_subset_neighborFinset φ (skipBranch kLast i) hw)
      dsimp only [T_mid]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hltM.le hnot]
      exact hmem_cn
    · rw [mem_neighborFinset, ← hmv]
      exact φ.toHom.map_adj ((treeRootedGraph_adj_mid_leaf kLast kLast j).mpr rfl)
  have hinj : Set.InjOn f F_uv := by
    intro φ₁ hφ₁ φ₂ hφ₂ hEq
    obtain ⟨hφ₁𝒜, hcu₁, hmv₁⟩ := Finset.mem_filter.mp hφ₁
    obtain ⟨_, homit₁⟩ := h𝒜 φ₁ hφ₁𝒜
    obtain ⟨hφ₂𝒜, hcu₂, hmv₂⟩ := Finset.mem_filter.mp hφ₂
    obtain ⟨_, homit₂⟩ := h𝒜 φ₂ hφ₂𝒜
    have hEq₁ := Prod.mk.inj hEq
    refine labelledFCopy_ext (hcu₁.trans hcu₂.symm) (fun i ↦ ?_) (fun i j ↦ ?_)
    · by_cases hi : i.1 < r - 1
      · have hskip : skipBranch kLast ⟨i.1, hi⟩ = i := by
          rw [skipBranch_last_eq hr]
        rw [← hskip]
        exact congrFun hEq₁.1 ⟨i.1, hi⟩
      · have hik : i = kLast := Fin.ext (by dsimp only [kLast]; omega)
        rw [hik, hmv₁, hmv₂]
    · by_cases hi : i.1 < r - 1
      · have hskip : skipBranch kLast ⟨i.1, hi⟩ = i := by
          rw [skipBranch_last_eq hr]
        have h1 : φ₁ (.leaf i j) = x (⟨i.1, hi⟩, j) := by
          rw [← homit₁, omitBranchLeaves_apply, hskip]
        have h2 : φ₂ (.leaf i j) = x (⟨i.1, hi⟩, j) := by
          rw [← homit₂, omitBranchLeaves_apply, hskip]
        exact h1.trans h2.symm
      · have hik : i = kLast := Fin.ext (by dsimp only [kLast]; omega)
        rw [hik]
        exact congrFun hEq₁.2 j
  have hcard_le : #F_uv ≤ #(P_mid ×ˢ P_leaf) := Finset.card_le_card_of_injOn f hmap hinj
  have hP_mid : (#P_mid : ℝ) ≤ (M : ℝ) ^ (r - 1) :=
    (card_piFinset_le_pow_real T_mid (M : ℝ) hT_card).trans_eq (by simp)
  have hP_leaf : (#P_leaf : ℝ) ≤ B ^ s := by
    refine (card_piFinset_le_pow_real (fun _ : Fin s ↦ G.neighborFinset v) B fun _ ↦ ?_).trans_eq
      (by simp)
    rw [card_neighborFinset_eq_degree]
    exact hdeg v
  calc
    (#F_uv : ℝ) ≤ (#(P_mid ×ˢ P_leaf) : ℝ) := by exact_mod_cast hcard_le
    _ = (#P_mid : ℝ) * (#P_leaf : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
    _ ≤ (M : ℝ) ^ (r - 1) * B ^ s :=
      mul_le_mul hP_mid hP_leaf (Nat.cast_nonneg _) (by positivity)

private lemma card_nice_omitBranchLeaves_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s M : ℕ} (hr : 1 ≤ r)
    {B : ℝ} (hB : 0 ≤ B) (hdeg : ∀ w : V, (G.degree w : ℝ) ≤ B)
    (𝒜 : Finset (LabelledFCopy G r s)) (x : Fin (r - 1) × Fin s → V)
    (h𝒜 : ∀ φ ∈ 𝒜, IsNiceCopy G M φ ∧ omitBranchLeaves φ ⟨r - 1, by omega⟩ = x) :
    (#𝒜 : ℝ) ≤ (#(commonBranchLocus G x) : ℝ) * B ^ (s + 1) * (M : ℝ) ^ (r - 1) := by
  let kLast : Fin r := ⟨r - 1, by omega⟩
  let X := commonBranchLocus G x
  have hfib_u :
      ∀ u ∈ X,
        (#(𝒜.filter fun φ ↦ φ .center = u) : ℝ) ≤ B ^ (s + 1) * (M : ℝ) ^ (r - 1) := by
    intro u _
    let F_u := 𝒜.filter fun φ ↦ φ .center = u
    have hmap : ∀ φ ∈ F_u, φ (.mid kLast) ∈ G.neighborFinset u := by
      intro φ hφ
      have hcu : φ .center = u := (Finset.mem_filter.mp hφ).2
      rw [mem_neighborFinset, ← hcu]
      exact φ.toHom.map_adj (treeRootedGraph_adj_center_mid kLast)
    calc
      (#F_u : ℝ) ≤ (#(G.neighborFinset u) : ℝ) * ((M : ℝ) ^ (r - 1) * B ^ s) := by
        refine card_le_mul_of_fiber_le_real F_u (G.neighborFinset u)
          (fun φ ↦ φ (.mid kLast)) hmap fun v _ ↦ ?_
        rw [Finset.filter_filter]
        exact card_nice_fiber_center_mid_le G hr hdeg 𝒜 x h𝒜 u v
      _ ≤ B * ((M : ℝ) ^ (r - 1) * B ^ s) := by
        rw [card_neighborFinset_eq_degree]
        exact mul_le_mul_of_nonneg_right (hdeg u) (by positivity)
      _ = B ^ (s + 1) * (M : ℝ) ^ (r - 1) := by ring
  calc
    (#𝒜 : ℝ) ≤ (#X : ℝ) * (B ^ (s + 1) * (M : ℝ) ^ (r - 1)) :=
      card_le_mul_of_fiber_le_real 𝒜 X (fun φ ↦ φ .center)
        (fun φ hφ ↦ center_mem_commonBranchLocus φ kLast (h𝒜 φ hφ).2) hfib_u
    _ = (#X : ℝ) * B ^ (s + 1) * (M : ℝ) ^ (r - 1) := by ring

/-! ### 3. Greedy Lower Bound on Extensions of the Branch Locus -/

private lemma one_sub_mul_le_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * a ≤ (1 - a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1a : 0 ≤ 1 - a := by linarith
    by_cases hk : 0 ≤ 1 - (k : ℝ) * a
    · calc
        1 - ((k + 1 : ℕ) : ℝ) * a
          = (1 - (k : ℝ) * a) * (1 - a) - (k : ℝ) * a ^ 2 := by push_cast; ring
        _ ≤ (1 - (k : ℝ) * a) * (1 - a) := by
          have hka2 : 0 ≤ (k : ℝ) * a ^ 2 := by positivity
          linarith
        _ ≤ (1 - a) ^ k * (1 - a) := mul_le_mul_of_nonneg_right ih h1a
        _ = (1 - a) ^ (k + 1) := by ring
    · calc
        1 - ((k + 1 : ℕ) : ℝ) * a ≤ 1 - (k : ℝ) * a := by push_cast; linarith
        _ ≤ 0 := le_of_not_ge hk
        _ ≤ (1 - a) ^ (k + 1) := pow_nonneg h1a _

private lemma half_mul_pow_le_sub_pow {δ : ℝ} {k D : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D)
    (hδ : 2 * (k : ℝ) * (D : ℝ) ≤ δ) :
    (1 / 2 : ℝ) * δ ^ k ≤ (δ - (D : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have ha0 : 0 ≤ (D : ℝ) / δ := by positivity
  have hka : (k : ℝ) * ((D : ℝ) / δ) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hδ_pos]
    linarith
  have ha1 : (D : ℝ) / δ ≤ 1 := by
    have h1 : 1 * ((D : ℝ) / δ) ≤ (k : ℝ) * ((D : ℝ) / δ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ha0
    linarith
  have hbern := one_sub_mul_le_pow ha0 ha1 k
  have hhalf : (1 / 2 : ℝ) ≤ (1 - (D : ℝ) / δ) ^ k := by linarith
  have hmul : δ - (D : ℝ) = (1 - (D : ℝ) / δ) * δ := by field_simp
  rw [hmul, mul_pow]
  exact mul_le_mul_of_nonneg_right hhalf (by positivity)

private def injTuples {V : Type*} [DecidableEq V] (U : Finset V) (m : ℕ) :
    Finset (Fin m → V) :=
  (Fintype.piFinset fun _ : Fin m ↦ U).filter Function.Injective

private lemma card_injTuples_ge {V : Type*} [DecidableEq V] (U : Finset V) :
    ∀ (m : ℕ) {b : ℝ}, 0 ≤ b → (∀ j < m, b ≤ (#U : ℝ) - (j : ℝ)) →
      b ^ m ≤ (#(injTuples U m) : ℝ)
  | 0, b, _, _ => by
    have hmem : (Fin.elim0 : Fin 0 → V) ∈ injTuples U 0 :=
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    have hpos : 1 ≤ #(injTuples U 0) := Finset.card_pos.mpr ⟨Fin.elim0, hmem⟩
    have hposR : (1 : ℝ) ≤ (#(injTuples U 0) : ℝ) := by exact_mod_cast hpos
    simpa using hposR
  | m + 1, b, hb, hU => by
    have ih := card_injTuples_ge U m hb fun j hj ↦ hU j (Nat.lt_succ_of_lt hj)
    have hfib :
        ∀ w ∈ injTuples U m,
          b ≤ (#((injTuples U (m + 1)).filter fun w' ↦ Fin.init w' = w) : ℝ) := by
      intro w hw
      obtain ⟨hwU, hwinj⟩ := Finset.mem_filter.mp hw
      rw [Fintype.mem_piFinset] at hwU
      let R := U \ Finset.univ.image w
      have hmap : ∀ v ∈ R, Fin.snoc (α := fun _ ↦ V) w v ∈
          (injTuples U (m + 1)).filter (fun w' ↦ Fin.init w' = w) := by
        intro v hv
        obtain ⟨hvU, hvnot⟩ := Finset.mem_sdiff.mp hv
        rw [Finset.mem_image] at hvnot
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, Fin.init_snoc (α := fun _ ↦ V) v w⟩
        · rw [Fintype.mem_piFinset]
          intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa using hvU
          · intro j
            simpa using hwU j
        · intro i₁ i₂
          refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;>
            refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂ <;>
            intro hEq
          · rfl
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
            exact False.elim (hvnot ⟨j₂, Finset.mem_univ _, hEq.symm⟩)
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
            exact False.elim (hvnot ⟨j₁, Finset.mem_univ _, hEq⟩)
          · simp only [Fin.snoc_castSucc] at hEq
            exact congrArg Fin.castSucc (hwinj hEq)
      have hinj : Set.InjOn (fun v : V ↦ Fin.snoc (α := fun _ ↦ V) w v) R := by
        intro v₁ _ v₂ _ hEq
        have h := congrFun hEq (Fin.last m)
        simpa using h
      have hle_fib : #R ≤ #((injTuples U (m + 1)).filter fun w' ↦ Fin.init w' = w) :=
        Finset.card_le_card_of_injOn _ hmap hinj
      have himg_card : #(Finset.univ.image w) = m := by
        rw [Finset.card_image_of_injective _ hwinj, Finset.card_univ, Fintype.card_fin]
      have hsdiff : #U ≤ #R + #(Finset.univ.image w) := Finset.card_le_card_sdiff_add_card
      have hR_real : (#U : ℝ) - (m : ℝ) ≤ (#R : ℝ) := by
        have hsdiffR : (#U : ℝ) ≤ (#R : ℝ) + (m : ℝ) := by
          rw [← himg_card]
          exact_mod_cast hsdiff
        linarith
      exact (hU m (Nat.lt_succ_self m)).trans (hR_real.trans (by exact_mod_cast hle_fib))
    have hinit_mem : ∀ w' ∈ injTuples U (m + 1), Fin.init w' ∈ injTuples U m := by
      intro w' hw'
      obtain ⟨hw'U, hw'inj⟩ := Finset.mem_filter.mp hw'
      rw [Fintype.mem_piFinset] at hw'U
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro j
        exact hw'U j.castSucc
      · intro j₁ j₂ hEq
        exact Fin.castSucc_injective m (hw'inj hEq)
    have hsum :
        #(injTuples U (m + 1)) =
          ∑ w ∈ injTuples U m, #((injTuples U (m + 1)).filter fun w' ↦ Fin.init w' = w) :=
      Finset.card_eq_sum_card_fiberwise hinit_mem
    calc
      b ^ (m + 1) = b ^ m * b := by ring
      _ ≤ (#(injTuples U m) : ℝ) * b := mul_le_mul_of_nonneg_right ih hb
      _ = ∑ _w ∈ injTuples U m, b := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ injTuples U m,
            (#((injTuples U (m + 1)).filter fun w' ↦ Fin.init w' = w) : ℝ) :=
        Finset.sum_le_sum hfib
      _ = (#(injTuples U (m + 1)) : ℝ) := by rw [hsum, Nat.cast_sum]

private lemma card_allCopies_omitBranchLeaves_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {x : Fin (r - 1) × Fin s → V} (hx : Function.Injective x)
    {δ : ℝ} (hdeg_lo : ∀ v : V, δ ≤ (G.degree v : ℝ))
    (hδ_large : 2 * ((s + 1 : ℕ) : ℝ) * ((r * s + r : ℕ) : ℝ) ≤ δ) :
    (1 / 2 : ℝ) * (#(commonBranchLocus G x) : ℝ) * δ ^ (s + 1) ≤
      (#((allCopies G r s).filter fun φ ↦
        omitBranchLeaves φ ⟨r - 1, by omega⟩ = x) : ℝ) := by
  let kLast : Fin r := ⟨r - 1, by omega⟩
  let X := commonBranchLocus G x
  let D : ℕ := r * s + r
  have hD_pos : 1 ≤ D := by omega
  have hrs_pred : (r - 1) * s + s = r * s := by
    rcases r with _ | r'
    · omega
    · simp [Nat.succ_mul]
  have hb_nonneg : 0 ≤ δ - (D : ℝ) := by
    have h1 : 2 * ((s + 1 : ℕ) : ℝ) ≥ 1 := by
      have hsR : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s + 1)
      linarith
    have h2 : 1 * (D : ℝ) ≤ (2 * ((s + 1 : ℕ) : ℝ)) * (D : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg D)
    linarith
  let witnessMid : ∀ u ∈ X, Fin (r - 1) → V :=
    fun u hu ↦ Classical.choose ((mem_commonBranchLocus_iff G).mp hu)
  have hwitness : ∀ (u : V) (hu : u ∈ X),
      Function.Injective (witnessMid u hu) ∧
      (∀ i, u ≠ witnessMid u hu i) ∧
      (∀ p, u ≠ x p) ∧
      (∀ i p, witnessMid u hu i ≠ x p) ∧
      (∀ i, G.Adj u (witnessMid u hu i)) ∧
      (∀ i j, G.Adj (witnessMid u hu i) (x (i, j))) :=
    fun u hu ↦ Classical.choose_spec ((mem_commonBranchLocus_iff G).mp hu)
  let forb₀ : ∀ u ∈ X, Finset V := fun u hu ↦
    insert u ((Finset.univ.image (witnessMid u hu)) ∪ (Finset.univ.image x))
  have hforb₀_card : ∀ (u : V) (hu : u ∈ X), #(forb₀ u hu) ≤ r + (r - 1) * s := by
    intro u hu
    have h1 : #(Finset.univ.image (witnessMid u hu)) ≤ r - 1 :=
      Finset.card_image_le.trans (by simp)
    have h2 : #(Finset.univ.image x) ≤ (r - 1) * s :=
      Finset.card_image_le.trans (by simp [Fintype.card_prod])
    have hu_union := Finset.card_union_le (Finset.univ.image (witnessMid u hu))
      (Finset.univ.image x)
    have hins := Finset.card_insert_le u
      ((Finset.univ.image (witnessMid u hu)) ∪ (Finset.univ.image x))
    dsimp only [forb₀]
    omega
  let B_x := (allCopies G r s).filter fun φ ↦ omitBranchLeaves φ kLast = x
  have hfib_u_ge :
      ∀ u ∈ X,
        (δ - (D : ℝ)) ^ (s + 1) ≤ (#(B_x.filter fun φ ↦ φ .center = u) : ℝ) := by
    intro u hu
    obtain ⟨hvinj, huv, hux, hvx, hadj_uv, hadj_vx⟩ := hwitness u hu
    let Z_u := G.neighborFinset u \ forb₀ u hu
    let W_uz : V → Finset (Fin s → V) := fun z ↦
      injTuples (G.neighborFinset z \ insert z (forb₀ u hu)) s
    let Sig := Z_u.sigma W_uz
    let mkCopy : ∀ p ∈ Sig, LabelledFCopy G r s := fun p hp ↦ by
      let z := p.1
      let w := p.2
      have hp_mem := Finset.mem_sigma.mp hp
      have hzZ : z ∈ Z_u := hp_mem.1
      have hwW : w ∈ W_uz z := hp_mem.2
      have hz_adj : G.Adj u z := (mem_neighborFinset G u z).mp (Finset.mem_sdiff.mp hzZ).1
      have hz_not : z ∉ forb₀ u hu := (Finset.mem_sdiff.mp hzZ).2
      obtain ⟨hw_pi, hwinj⟩ := Finset.mem_filter.mp hwW
      rw [Fintype.mem_piFinset] at hw_pi
      let f_fun : TreeRootedVertex r s 0 → V
        | .center => u
        | .mid i => if hi : i.1 < r - 1 then witnessMid u hu ⟨i.1, hi⟩ else z
        | .leaf i j => if hi : i.1 < r - 1 then x (⟨i.1, hi⟩, j) else w j
        | .extra m => Fin.elim0 m
      have f_map_rel : ∀ {a b : TreeRootedVertex r s 0},
          (fGraph r s).Adj a b → G.Adj (f_fun a) (f_fun b) := by
        intro a b hab
        have hg : ∀ i : Fin r, G.Adj u (f_fun (.mid i)) := by
          intro i
          dsimp only [f_fun]
          split_ifs with hi
          · exact hadj_uv ⟨i.1, hi⟩
          · exact hz_adj
        have hl : ∀ (i : Fin r) (j : Fin s), G.Adj (f_fun (.mid i)) (f_fun (.leaf i j)) := by
          intro i j
          dsimp only [f_fun]
          split_ifs with hi
          · exact hadj_vx ⟨i.1, hi⟩ j
          · exact (mem_neighborFinset G z (w j)).mp (Finset.mem_sdiff.mp (hw_pi j)).1
        rcases a with _ | i | ⟨i, j⟩ | m <;> rcases b with _ | i' | ⟨i', j'⟩ | m'
        · exact False.elim hab
        · exact hg i'
        · exact False.elim hab
        · exact Fin.elim0 m'
        · exact (hg i).symm
        · exact False.elim hab
        · change i = i' at hab
          subst hab
          exact hl i j'
        · exact Fin.elim0 m'
        · exact False.elim hab
        · change i = i' at hab
          subst hab
          exact (hl i j).symm
        · exact False.elim hab
        · exact Fin.elim0 m'
        · exact Fin.elim0 m
        · exact Fin.elim0 m
        · exact Fin.elim0 m
        · exact Fin.elim0 m
      have hz_ne_u : z ≠ u := fun h ↦ hz_not (by simp [forb₀, h])
      have hz_ne_v : ∀ i, z ≠ witnessMid u hu i :=
        fun i h ↦ hz_not (by simp [forb₀, h])
      have hz_ne_x : ∀ q, z ≠ x q := fun q h ↦ hz_not (by simp [forb₀, h])
      have hw_not : ∀ j, w j ∉ insert z (forb₀ u hu) :=
        fun j ↦ (Finset.mem_sdiff.mp (hw_pi j)).2
      have hw_ne_z : ∀ j, w j ≠ z := fun j h ↦ hw_not j (by simp [h])
      have hw_ne_u : ∀ j, w j ≠ u := fun j h ↦ hw_not j (by simp [forb₀, h])
      have hw_ne_v : ∀ j i, w j ≠ witnessMid u hu i :=
        fun j i h ↦ hw_not j (by simp [forb₀, h])
      have hw_ne_x : ∀ j q, w j ≠ x q :=
        fun j q h ↦ hw_not j (by simp [forb₀, h])
      have f_inj : Function.Injective f_fun := by
        intro a b hab
        rcases a with _ | i₁ | ⟨i₁, j₁⟩ | m₁ <;> rcases b with _ | i₂ | ⟨i₂, j₂⟩ | m₂
        · rfl
        · dsimp only [f_fun] at hab
          split_ifs at hab with h₂
          · exact False.elim (huv ⟨i₂.1, h₂⟩ hab)
          · exact False.elim (hz_ne_u hab.symm)
        · dsimp only [f_fun] at hab
          split_ifs at hab with h₂
          · exact False.elim (hux (⟨i₂.1, h₂⟩, j₂) hab)
          · exact False.elim (hw_ne_u j₂ hab.symm)
        · exact Fin.elim0 m₂
        · dsimp only [f_fun] at hab
          split_ifs at hab with h₁
          · exact False.elim (huv ⟨i₁.1, h₁⟩ hab.symm)
          · exact False.elim (hz_ne_u hab)
        · dsimp only [f_fun] at hab
          by_cases h₁ : i₁.1 < r - 1 <;> by_cases h₂ : i₂.1 < r - 1 <;>
            simp only [h₁, h₂, ↓reduceDIte] at hab
          · have h := hvinj hab
            exact congrArg TreeRootedVertex.mid (Fin.ext (congrArg (Fin.val : Fin (r - 1) → ℕ) h))
          · exact False.elim (hz_ne_v ⟨i₁.1, h₁⟩ hab.symm)
          · exact False.elim (hz_ne_v ⟨i₂.1, h₂⟩ hab)
          · exact congrArg TreeRootedVertex.mid (Fin.ext (by omega))
        · dsimp only [f_fun] at hab
          by_cases h₁ : i₁.1 < r - 1 <;> by_cases h₂ : i₂.1 < r - 1 <;>
            simp only [h₁, h₂, ↓reduceDIte] at hab
          · exact False.elim (hvx ⟨i₁.1, h₁⟩ (⟨i₂.1, h₂⟩, j₂) hab)
          · exact False.elim (hw_ne_v j₂ ⟨i₁.1, h₁⟩ hab.symm)
          · exact False.elim (hz_ne_x (⟨i₂.1, h₂⟩, j₂) hab)
          · exact False.elim (hw_ne_z j₂ hab.symm)
        · exact Fin.elim0 m₂
        · dsimp only [f_fun] at hab
          split_ifs at hab with h₁
          · exact False.elim (hux (⟨i₁.1, h₁⟩, j₁) hab.symm)
          · exact False.elim (hw_ne_u j₁ hab)
        · dsimp only [f_fun] at hab
          by_cases h₁ : i₁.1 < r - 1 <;> by_cases h₂ : i₂.1 < r - 1 <;>
            simp only [h₁, h₂, ↓reduceDIte] at hab
          · exact False.elim (hvx ⟨i₂.1, h₂⟩ (⟨i₁.1, h₁⟩, j₁) hab.symm)
          · exact False.elim (hz_ne_x (⟨i₁.1, h₁⟩, j₁) hab.symm)
          · exact False.elim (hw_ne_v j₁ ⟨i₂.1, h₂⟩ hab)
          · exact False.elim (hw_ne_z j₁ hab)
        · dsimp only [f_fun] at hab
          by_cases h₁ : i₁.1 < r - 1 <;> by_cases h₂ : i₂.1 < r - 1 <;>
            simp only [h₁, h₂, ↓reduceDIte] at hab
          · have h := Prod.mk.inj (hx hab)
            have hi : i₁ = i₂ := Fin.ext (congrArg (Fin.val : Fin (r - 1) → ℕ) h.1)
            subst hi
            rw [h.2]
          · exact False.elim (hw_ne_x j₂ (⟨i₁.1, h₁⟩, j₁) hab.symm)
          · exact False.elim (hw_ne_x j₁ (⟨i₂.1, h₂⟩, j₂) hab)
          · have hi : i₁ = i₂ := Fin.ext (by omega)
            subst hi
            rw [hwinj hab]
        · exact Fin.elim0 m₂
        · exact Fin.elim0 m₁
        · exact Fin.elim0 m₁
        · exact Fin.elim0 m₁
        · exact Fin.elim0 m₁
      exact ⟨⟨f_fun, f_map_rel⟩, f_inj⟩
    have hmk_mem : ∀ (p : Σ _ : V, Fin s → V) (hp : p ∈ Sig),
        mkCopy p hp ∈ B_x.filter fun φ ↦ φ .center = u := by
      intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_allCopies _, ?_⟩, rfl⟩
      ext q
      rw [omitBranchLeaves_apply, skipBranch_last_eq hr]
      have hlt : q.1.1 < r - 1 := q.1.isLt
      change (if hi : q.1.1 < r - 1 then x (⟨q.1.1, hi⟩, q.2) else p.2 q.2) = x q
      simp only [hlt, ↓reduceDIte]
    have hSig_le : #Sig ≤ #(B_x.filter fun φ ↦ φ .center = u) := by
      rw [← Finset.card_attach]
      refine Finset.card_le_card_of_injOn (fun a ↦ mkCopy a.1 a.2)
        (fun a _ ↦ hmk_mem a.1 a.2) ?_
      intro a₁ _ a₂ _ hEq
      have hlt_not : ¬ kLast.1 < r - 1 := by simp [kLast]
      have hz_eq : a₁.1.1 = a₂.1.1 := by
        have h := congrArg (fun φ : LabelledFCopy G r s ↦ φ (.mid kLast)) hEq
        change (if hi : kLast.1 < r - 1 then witnessMid u hu ⟨kLast.1, hi⟩ else a₁.1.1) =
          (if hi : kLast.1 < r - 1 then witnessMid u hu ⟨kLast.1, hi⟩ else a₂.1.1) at h
        simpa [hlt_not] using h
      have hw_eq : a₁.1.2 = a₂.1.2 := by
        ext j
        have h := congrArg (fun φ : LabelledFCopy G r s ↦ φ (.leaf kLast j)) hEq
        change (if hi : kLast.1 < r - 1 then x (⟨kLast.1, hi⟩, j) else a₁.1.2 j) =
          (if hi : kLast.1 < r - 1 then x (⟨kLast.1, hi⟩, j) else a₂.1.2 j) at h
        simpa [hlt_not] using h
      ext : 1
      exact Sigma.ext hz_eq (heq_of_eq hw_eq)
    have hZ_ge : δ - (D : ℝ) ≤ (#Z_u : ℝ) := by
      have hsdiff : #(G.neighborFinset u) ≤ #Z_u + #(forb₀ u hu) :=
        Finset.card_le_card_sdiff_add_card
      have hfD : #(forb₀ u hu) ≤ D :=
        (hforb₀_card u hu).trans (by dsimp only [D]; omega)
      have hnat : #(G.neighborFinset u) ≤ #Z_u + D := hsdiff.trans (Nat.add_le_add_left hfD _)
      have hreal : (G.degree u : ℝ) ≤ (#Z_u : ℝ) + (D : ℝ) := by
        rw [← card_neighborFinset_eq_degree]
        exact_mod_cast hnat
      linarith [hdeg_lo u]
    have hW_ge : ∀ z ∈ Z_u, (δ - (D : ℝ)) ^ s ≤ (#(W_uz z) : ℝ) := by
      intro z _
      refine card_injTuples_ge _ s hb_nonneg fun j hj ↦ ?_
      let U_z := G.neighborFinset z \ insert z (forb₀ u hu)
      have hsdiff : #(G.neighborFinset z) ≤ #U_z + #(insert z (forb₀ u hu)) :=
        Finset.card_le_card_sdiff_add_card
      have hins : #(insert z (forb₀ u hu)) ≤ 1 + (r + (r - 1) * s) :=
        (Finset.card_insert_le z _).trans (by have := hforb₀_card u hu; omega)
      have hjD : #(insert z (forb₀ u hu)) + j ≤ D := by
        dsimp only [D]
        omega
      have hnat' : #(G.neighborFinset z) + j ≤ #U_z + D := by omega
      have hreal : (G.degree z : ℝ) + (j : ℝ) ≤ (#U_z : ℝ) + (D : ℝ) := by
        rw [← card_neighborFinset_eq_degree]
        exact_mod_cast hnat'
      linarith [hdeg_lo z]
    have hSig_real : (δ - (D : ℝ)) ^ (s + 1) ≤ (#Sig : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        (δ - (D : ℝ)) ^ (s + 1)
          = (δ - (D : ℝ)) * (δ - (D : ℝ)) ^ s := by ring
        _ ≤ (#Z_u : ℝ) * (δ - (D : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_right hZ_ge (by positivity)
        _ = ∑ _z ∈ Z_u, (δ - (D : ℝ)) ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ Z_u, (#(W_uz z) : ℝ) := Finset.sum_le_sum hW_ge
    exact hSig_real.trans (by exact_mod_cast hSig_le)
  have hdisj_sum :
      ∑ u ∈ X, #(B_x.filter fun φ ↦ φ .center = u) ≤ #B_x := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := B_x.filter fun φ ↦ φ .center ∈ X) (t := X)
      (f := fun φ ↦ φ .center) (fun _ hφ ↦ (Finset.mem_filter.mp hφ).2)
    have hsub : #(B_x.filter fun φ ↦ φ .center ∈ X) ≤ #B_x :=
      Finset.card_filter_le _ _
    rw [h] at hsub
    refine le_trans (Finset.sum_le_sum fun u hu ↦ ?_) hsub
    refine Finset.card_le_card fun φ hφ ↦ ?_
    obtain ⟨hφB, hcu⟩ := Finset.mem_filter.mp hφ
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hφB, hcu ▸ hu⟩, hcu⟩
  calc
    (1 / 2 : ℝ) * (#X : ℝ) * δ ^ (s + 1)
      = (#X : ℝ) * ((1 / 2 : ℝ) * δ ^ (s + 1)) := by ring
    _ ≤ (#X : ℝ) * (δ - (D : ℝ)) ^ (s + 1) :=
      mul_le_mul_of_nonneg_left
        (half_mul_pow_le_sub_pow (by omega) hD_pos hδ_large) (Nat.cast_nonneg _)
    _ = ∑ _u ∈ X, (δ - (D : ℝ)) ^ (s + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ X, (#(B_x.filter fun φ ↦ φ .center = u) : ℝ) := Finset.sum_le_sum hfib_u_ge
    _ ≤ (#B_x : ℝ) := by exact_mod_cast hdisj_sum

/-! ### 4. Core Proof of the Almost-Regular Bipartite Embedding Theorem -/

private lemma rpow_exp_ge_aux {r s : ℕ} (hs : 1 ≤ s) (hsr : s + 2 ≤ r) :
    ((s ^ 2 : ℕ) : ℝ) ≤
      ((1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))) *
        ((s ^ 2 + s + 1 : ℕ) : ℝ) := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hsrR : (s : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hsr
  have hrs_pos : (0 : ℝ) < (r : ℝ) * (s : ℝ) + (r : ℝ) := by nlinarith
  rw [sub_mul, div_mul_eq_mul_div, le_sub_iff_add_le, add_comm,
    ← le_sub_iff_add_le, div_le_iff₀ hrs_pos]
  push_cast
  nlinarith

/-- For every `s ≥ 1`, `r ≥ s + 2`, `t ≥ 1`, and `K > 0`, there exists `C > 0` such that every
nonempty bipartite graph `G` on `V` with minimum degree at least
`δ ≥ C * (Fintype.card V : ℝ) ^ (1 - (r + 1) / (r * s + r))` and maximum degree at most `K * δ`
contains a copy of $F_{r,s}^t$. -/
theorem exists_fPower_of_almostRegular_bipartite
    {r s t : ℕ} (hs : 1 ≤ s) (hsr : s + 2 ≤ r) (ht : 1 ≤ t)
    {K : ℝ} (hK : 0 < K) :
    ∃ C > (0 : ℝ),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty V →
        G.IsBipartite →
        ∀ δ : ℝ,
          (∀ v : V, δ ≤ (G.degree v : ℝ)) →
          (∀ v : V, (G.degree v : ℝ) ≤ K * δ) →
          C * (Fintype.card V : ℝ) ^
              ((1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))) ≤ δ →
          fPower r s t ⊑ G := by
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  let kLast : Fin r := ⟨r - 1, by omega⟩
  let M : ℕ := Fintype.card (RootedPowerVertex (fRootSet r s) t)
  have hM_pos : 1 ≤ M := by
    have hne : Nonempty (RootedPowerVertex (fRootSet r s) t) :=
      ⟨.inl ⟨.leaf ⟨0, hr1⟩ ⟨0, hs⟩, mem_treeRootSet_leaf _ _⟩⟩
    exact Fintype.card_pos
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  obtain ⟨c, hc, hmany_K⟩ := exists_many_nice_richCopies hr1 hs ht
  obtain ⟨C_rich, hC_rich, hmany_rich⟩ := hmany_K hK
  obtain ⟨C₀, hC₀, hDRC⟩ := isContained_fPower_of_bipartite_heavy_degree hr1 hs ht
  let α_q : ℝ := c ^ 3 / (16 * K ^ (r * s + r + s + 1) * (M : ℝ) ^ (r - 1))
  let α_pq : ℝ :=
    (c / (8 * K ^ (r * s + r + s) * (M : ℝ) ^ (r - 1))) *
      (c ^ 2 / (8 * K ^ (r * s + r))) ^ s
  have hα_q_pos : 0 < α_q := by positivity
  have hα_pq_pos : 0 < α_pq := by positivity
  let C : ℝ :=
    max (max (max 1 C_rich) (2 * ((s + 1 : ℕ) : ℝ) * ((r * s + r : ℕ) : ℝ)))
      (max (C₀ / α_q) (C₀ / α_pq))
  have hC_ge_one : 1 ≤ C :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge_one
  have hC_ge_rich : C_rich ≤ C :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC_ge_deg : 2 * ((s + 1 : ℕ) : ℝ) * ((r * s + r : ℕ) : ℝ) ≤ C :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hC_ge_q : C₀ / α_q ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_ge_pq : C₀ / α_pq ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  let _ := hC_rich
  refine ⟨C, hC_pos, fun {V} _ _ G _ hV hbip δ hdeg_lo hdeg_hi hδ ↦ ?_⟩
  by_contra hfree
  let n : ℕ := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have hnR_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let ε : ℝ := (1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))
  have hrs_pos : (0 : ℝ) < (r : ℝ) * (s : ℝ) + (r : ℝ) := by
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    positivity
  have hε_nonneg : 0 ≤ ε := by
    dsimp only [ε]
    rw [sub_nonneg, div_le_one hrs_pos]
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith
  have hn_rpow_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hnR_one hε_nonneg
  have hC_le_δ : C ≤ δ := by
    calc
      C = C * 1 := (mul_one C).symm
      _ ≤ C * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_left hn_rpow_ge_one hC_pos.le
      _ ≤ δ := hδ
  have hδ_pos : 0 < δ := lt_of_lt_of_le hC_pos hC_le_δ
  have hKδ_nonneg : 0 ≤ K * δ := by positivity
  have hδ_rich : C_rich * (n : ℝ) ^ ε ≤ δ :=
    (mul_le_mul_of_nonneg_right hC_ge_rich (by positivity)).trans hδ
  let ℛ : Finset (LabelledFCopy G r s) := richCopies G M c kLast
  have hℛ_rich : ∀ φ ∈ ℛ, IsRichCopy G M c kLast φ :=
    fun _ hφ ↦ mem_richCopies_iff.mp hφ
  have hℛ_card : c * (n : ℝ) * δ ^ (r * s + r) ≤ (#ℛ : ℝ) :=
    hmany_rich G hfree hbip δ hdeg_lo hdeg_hi hδ_rich kLast
  -- Step 1: Simultaneous pigeonhole over `x : Fin (r - 1) × Fin s → V` (the Claim)
  let A_fib : (Fin (r - 1) × Fin s → V) → Finset (LabelledFCopy G r s) :=
    fun x ↦ ℛ.filter fun φ ↦ omitBranchLeaves φ kLast = x
  let B_fib : (Fin (r - 1) × Fin s → V) → Finset (LabelledFCopy G r s) :=
    fun x ↦ (allCopies G r s).filter fun φ ↦ omitBranchLeaves φ kLast = x
  let θ : ℝ := (1 / 2 : ℝ) * c * (n : ℝ) * δ ^ (r * s + r) / (n : ℝ) ^ ((r - 1) * s)
  have hθ_pos : 0 < θ := by positivity
  let Good : Finset (Fin (r - 1) × Fin s → V) :=
    Finset.univ.filter fun x ↦ θ ≤ (#(A_fib x) : ℝ)
  let Bad : Finset (Fin (r - 1) × Fin s → V) :=
    Finset.univ.filter fun x ↦ ¬ θ ≤ (#(A_fib x) : ℝ)
  have hcard_tuples : Fintype.card (Fin (r - 1) × Fin s → V) = n ^ ((r - 1) * s) := by
    simp [Fintype.card_prod, n]
  have hsum_A : ∑ x : Fin (r - 1) × Fin s → V, (#(A_fib x) : ℝ) = (#ℛ : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)]
  have hsum_Bad :
      ∑ x ∈ Bad, (#(A_fib x) : ℝ) ≤ (1 / 2 : ℝ) * c * (n : ℝ) * δ ^ (r * s + r) := by
    have hBad_card : (#Bad : ℝ) ≤ (n : ℝ) ^ ((r - 1) * s) := by
      have hle : #Bad ≤ Fintype.card (Fin (r - 1) × Fin s → V) :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])
      rw [hcard_tuples] at hle
      exact_mod_cast hle
    calc
      ∑ x ∈ Bad, (#(A_fib x) : ℝ)
        ≤ ∑ _x ∈ Bad, θ := Finset.sum_le_sum fun x hx ↦
          le_of_not_ge (Finset.mem_filter.mp hx).2
      _ = (#Bad : ℝ) * θ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ ((r - 1) * s) * θ := mul_le_mul_of_nonneg_right hBad_card hθ_pos.le
      _ = (1 / 2 : ℝ) * c * (n : ℝ) * δ ^ (r * s + r) := by
        dsimp only [θ]
        rw [mul_div_cancel₀ _ (by positivity)]
  have hsum_Good :
      (1 / 2 : ℝ) * c * (n : ℝ) * δ ^ (r * s + r) ≤ ∑ x ∈ Good, (#(A_fib x) : ℝ) := by
    have hsplit :
        ∑ x ∈ Good, (#(A_fib x) : ℝ) + ∑ x ∈ Bad, (#(A_fib x) : ℝ) = (#ℛ : ℝ) := by
      rw [← hsum_A, Finset.sum_filter_add_sum_filter_not]
    linarith [hℛ_card]
  have hGood_ne : Good.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hsum_Good
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * c * (n : ℝ) * δ ^ (r * s + r) := by positivity
    linarith
  have hsum_B_Good :
      ∑ x ∈ Good, (c / (2 * K ^ (r * s + r))) * (#(B_fib x) : ℝ) ≤
        ∑ x ∈ Good, (#(A_fib x) : ℝ) := by
    have hsum_B_all :
        ∑ x : Fin (r - 1) × Fin s → V, (#(B_fib x) : ℝ) = (#(allCopies G r s) : ℝ) := by
      rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)]
    have hGood_le_all :
        ∑ x ∈ Good, (#(B_fib x) : ℝ) ≤ (#(allCopies G r s) : ℝ) := by
      rw [← hsum_B_all]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    have hall_le := card_allCopies_le (r := r) (s := s) G hKδ_nonneg hdeg_hi
    calc
      ∑ x ∈ Good, (c / (2 * K ^ (r * s + r))) * (#(B_fib x) : ℝ)
        = (c / (2 * K ^ (r * s + r))) * ∑ x ∈ Good, (#(B_fib x) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (c / (2 * K ^ (r * s + r))) * ((n : ℝ) * (K * δ) ^ (r * s + r)) :=
        mul_le_mul_of_nonneg_left (hGood_le_all.trans hall_le) (by positivity)
      _ = (1 / 2 : ℝ) * c * (n : ℝ) * δ ^ (r * s + r) := by
        rw [mul_pow]
        field_simp
      _ ≤ ∑ x ∈ Good, (#(A_fib x) : ℝ) := hsum_Good
  obtain ⟨x, hxGood, hx_rel⟩ := Finset.exists_le_of_sum_le hGood_ne hsum_B_Good
  have hx_many : θ ≤ (#(A_fib x) : ℝ) := (Finset.mem_filter.mp hxGood).2
  -- Step 2: Properties of `𝒜 := A_fib x` and `X := commonBranchLocus G x`
  let 𝒜 := A_fib x
  let X := commonBranchLocus G x
  let Y := Finset.univ \ X
  have h𝒜_pos : 0 < #𝒜 := by
    have hposR : (0 : ℝ) < (#𝒜 : ℝ) := lt_of_lt_of_le hθ_pos hx_many
    exact_mod_cast hposR
  obtain ⟨φ₀, hφ₀⟩ := Finset.card_pos.mp h𝒜_pos
  have hφ₀_omit : omitBranchLeaves φ₀ kLast = x := (Finset.mem_filter.mp hφ₀).2
  have hx_inj : Function.Injective x := injective_of_omitBranchLeaves_eq φ₀ kLast hφ₀_omit
  have hX_ne : X.Nonempty := ⟨φ₀ .center, center_mem_commonBranchLocus φ₀ kLast hφ₀_omit⟩
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX_ne.card_pos
  have h𝒜_nice : ∀ φ ∈ 𝒜, IsNiceCopy G M φ ∧ omitBranchLeaves φ kLast = x := by
    intro φ hφ
    obtain ⟨hφℛ, homit⟩ := Finset.mem_filter.mp hφ
    exact ⟨((isRichCopy_iff G).mp (hℛ_rich φ hφℛ)).1, homit⟩
  have h𝒜_upper : (#𝒜 : ℝ) ≤ (#X : ℝ) * (K * δ) ^ (s + 1) * (M : ℝ) ^ (r - 1) :=
    card_nice_omitBranchLeaves_le G hr1 hKδ_nonneg hdeg_hi 𝒜 x h𝒜_nice
  have hB_lower : (1 / 2 : ℝ) * (#X : ℝ) * δ ^ (s + 1) ≤ (#(B_fib x) : ℝ) :=
    card_allCopies_omitBranchLeaves_ge G hr1 hs hx_inj hdeg_lo (hC_ge_deg.trans hC_le_δ)
  have h𝒜_lower_X :
      (c / (4 * K ^ (r * s + r))) * (#X : ℝ) * δ ^ (s + 1) ≤ (#𝒜 : ℝ) := by
    calc
      (c / (4 * K ^ (r * s + r))) * (#X : ℝ) * δ ^ (s + 1)
        = (c / (2 * K ^ (r * s + r))) * ((1 / 2 : ℝ) * (#X : ℝ) * δ ^ (s + 1)) := by ring
      _ ≤ (c / (2 * K ^ (r * s + r))) * (#(B_fib x) : ℝ) :=
        mul_le_mul_of_nonneg_left hB_lower (by positivity)
      _ ≤ (#𝒜 : ℝ) := hx_rel
  -- Step 3: Pigeonhole on the last branch leaves `j ↦ φ (.leaf kLast j)`
  let lastLeaves : LabelledFCopy G r s → (Fin s → V) := fun φ j ↦ φ (.leaf kLast j)
  let q' : ℝ := (c / (8 * K ^ (r * s + r))) * (#X : ℝ) * δ ^ (s + 1) / (n : ℝ) ^ s
  have hq'_pos : 0 < q' := by positivity
  let W_fib : (Fin s → V) → Finset (LabelledFCopy G r s) :=
    fun w ↦ 𝒜.filter fun φ ↦ lastLeaves φ = w
  let GoodW : Finset (Fin s → V) := Finset.univ.filter fun w ↦ q' ≤ (#(W_fib w) : ℝ)
  let BadW : Finset (Fin s → V) := Finset.univ.filter fun w ↦ ¬ q' ≤ (#(W_fib w) : ℝ)
  let 𝒜_good := 𝒜.filter fun φ ↦ lastLeaves φ ∈ GoodW
  let 𝒜_bad := 𝒜.filter fun φ ↦ lastLeaves φ ∈ BadW
  have h𝒜_good_card :
      (c / (8 * K ^ (r * s + r))) * (#X : ℝ) * δ ^ (s + 1) ≤ (#𝒜_good : ℝ) := by
    have hpartR : (#𝒜_good : ℝ) + (#𝒜_bad : ℝ) = (#𝒜 : ℝ) := by
      have h : 𝒜_bad = 𝒜.filter fun φ ↦ ¬ lastLeaves φ ∈ GoodW := by
        ext φ
        simp [𝒜_bad, GoodW, BadW]
      have hsum := Finset.sum_filter_add_sum_filter_not 𝒜
        (fun φ ↦ lastLeaves φ ∈ GoodW) (fun _ ↦ (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
      rwa [← h] at hsum
    have hbad_eq : #𝒜_bad = ∑ w ∈ BadW, #(W_fib w) := by
      rw [Finset.card_eq_sum_card_fiberwise
        (s := 𝒜_bad) (t := BadW) (f := lastLeaves)
        (fun _ hφ ↦ (Finset.mem_filter.mp hφ).2)]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [Finset.filter_filter]
      congr 1
      ext φ
      simp only [Finset.mem_filter, W_fib]
      exact ⟨fun ⟨hφ, _, hlw⟩ ↦ ⟨hφ, hlw⟩, fun ⟨hφ, hlw⟩ ↦ ⟨hφ, hlw ▸ hw, hlw⟩⟩
    have hBadW_card : (#BadW : ℝ) ≤ (n : ℝ) ^ s := by
      have hle : #BadW ≤ Fintype.card (Fin s → V) :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])
      simp only [Fintype.card_fun, Fintype.card_fin] at hle
      exact_mod_cast hle
    have hbad_le :
        (#𝒜_bad : ℝ) ≤ (c / (8 * K ^ (r * s + r))) * (#X : ℝ) * δ ^ (s + 1) := by
      rw [hbad_eq, Nat.cast_sum]
      calc
        ∑ w ∈ BadW, (#(W_fib w) : ℝ)
          ≤ ∑ _w ∈ BadW, q' := Finset.sum_le_sum fun w hw ↦
            le_of_not_ge (Finset.mem_filter.mp hw).2
        _ = (#BadW : ℝ) * q' := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ s * q' := mul_le_mul_of_nonneg_right hBadW_card hq'_pos.le
        _ = (c / (8 * K ^ (r * s + r))) * (#X : ℝ) * δ ^ (s + 1) := by
          dsimp only [q']
          rw [mul_div_cancel₀ _ (by positivity)]
    have h2_8 :
        (c / (4 * K ^ (r * s + r))) * (#X : ℝ) * δ ^ (s + 1) =
          2 * ((c / (8 * K ^ (r * s + r))) * (#X : ℝ) * δ ^ (s + 1)) := by ring
    linarith [h𝒜_lower_X]
  -- Step 4: Pass to `G' := G.between (X : Set V) (Y : Set V)` and count heavy-degree edges
  let G' : SimpleGraph V := G.between (X : Set V) (Y : Set V)
  have hXY_disj : Disjoint (X : Set V) (Y : Set V) :=
    Finset.disjoint_coe.mpr disjoint_sdiff_self_right
  have hG'_bip : G'.IsBipartiteWith (X : Set V) (Y : Set V) :=
    G.between_isBipartiteWith hXY_disj
  let q : ℝ := c * q'
  let p : ℝ := (c / (8 * K ^ (r * s + r + s) * (M : ℝ) ^ (r - 1))) * δ
  let Y_heavy := Y.filter fun y ↦ q ≤ (G'.degree y : ℝ)
  let E_heavy := (X ×ˢ Y_heavy).filter fun e ↦ G'.Adj e.1 e.2
  have hG'_deg_Y : ∀ v ∈ Y, G'.degree v = #(X.filter fun u ↦ G.Adj v u) := by
    intro v hv
    have hv_notX : v ∉ X := (Finset.mem_sdiff.mp hv).2
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp only [mem_neighborFinset, between_adj, Finset.mem_coe, Finset.mem_filter, G']
    refine ⟨fun ⟨hadj, hmem⟩ ↦ ?_, fun ⟨huX, hadj⟩ ↦ ⟨hadj, Or.inr ⟨hv, huX⟩⟩⟩
    rcases hmem with ⟨hvX, _⟩ | ⟨_, huX⟩
    · exact False.elim (hv_notX hvX)
    · exact ⟨huX, hadj⟩
  have hmap_edge : ∀ φ ∈ 𝒜_good, (φ .center, φ (.mid kLast)) ∈ E_heavy := by
    intro φ hφ
    obtain ⟨hφ𝒜, hφGoodW⟩ := Finset.mem_filter.mp hφ
    obtain ⟨hφℛ, homit⟩ := Finset.mem_filter.mp hφ𝒜
    have hcu_X : φ .center ∈ X := center_mem_commonBranchLocus φ kLast homit
    have hadj_cm : G.Adj (φ .center) (φ (.mid kLast)) :=
      φ.toHom.map_adj (treeRootedGraph_adj_center_mid kLast)
    have hmv_notX : φ (.mid kLast) ∉ X :=
      commonBranchLocus_adj_notMem_of_isBipartite hr2 hs hbip hcu_X hadj_cm
    have hmv_Y : φ (.mid kLast) ∈ Y :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmv_notX⟩
    have hadj_G' : G'.Adj (φ .center) (φ (.mid kLast)) :=
      ⟨hadj_cm, Or.inl ⟨hcu_X, hmv_Y⟩⟩
    have hW_sub : W_fib (lastLeaves φ) ⊆ niceCopiesWithSameLeaves G M φ := by
      intro ψ hψ
      obtain ⟨hψ𝒜, hψ_last⟩ := Finset.mem_filter.mp hψ
      obtain ⟨hψ_nice, hψ_omit⟩ := h𝒜_nice ψ hψ𝒜
      rw [mem_niceCopiesWithSameLeaves_iff]
      refine ⟨hψ_nice, fun i j ↦ ?_⟩
      by_cases hi : i.1 < r - 1
      · have hskip : skipBranch kLast ⟨i.1, hi⟩ = i := skipBranch_last_eq hr1 ⟨i.1, hi⟩
        have h1 : ψ (.leaf i j) = x (⟨i.1, hi⟩, j) := by
          rw [← hψ_omit, omitBranchLeaves_apply, hskip]
        have h2 : φ (.leaf i j) = x (⟨i.1, hi⟩, j) := by
          rw [← homit, omitBranchLeaves_apply, hskip]
        exact h1.trans h2.symm
      · have hik : i = kLast := Fin.ext (by dsimp only [kLast]; omega)
        rw [hik]
        exact congrFun hψ_last j
    have hq'_le_same : q' ≤ (#(niceCopiesWithSameLeaves G M φ) : ℝ) :=
      (Finset.mem_filter.mp hφGoodW).2.trans
        (by exact_mod_cast Finset.card_le_card hW_sub)
    have hrich_φ := (isRichCopy_iff G).mp (hℛ_rich φ hφℛ)
    have hdeg_ge_q : q ≤ (G'.degree (φ (.mid kLast)) : ℝ) := by
      rw [hG'_deg_Y (φ (.mid kLast)) hmv_Y]
      calc
        q = c * q' := rfl
        _ ≤ c * (#(niceCopiesWithSameLeaves G M φ) : ℝ) :=
          mul_le_mul_of_nonneg_left hq'_le_same hc.le
        _ ≤ (#((commonBranchLocus G (omitBranchLeaves φ kLast)).filter
              fun u ↦ G.Adj (φ (.mid kLast)) u) : ℝ) := hrich_φ.2
        _ = (#(X.filter fun u ↦ G.Adj (φ (.mid kLast)) u) : ℝ) := by rw [homit]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hcu_X, Finset.mem_filter.mpr ⟨hmv_Y, hdeg_ge_q⟩⟩, hadj_G'⟩
  have hE_heavy_bound : (#X : ℝ) * p ≤ (#E_heavy : ℝ) := by
    have hgood_le :
        (#𝒜_good : ℝ) ≤ (#E_heavy : ℝ) * ((M : ℝ) ^ (r - 1) * (K * δ) ^ s) := by
      refine card_le_mul_of_fiber_le_real 𝒜_good E_heavy
        (fun φ ↦ (φ .center, φ (.mid kLast))) hmap_edge fun e _ ↦ ?_
      have hsub :
          (𝒜_good.filter fun φ ↦ (φ .center, φ (.mid kLast)) = e) ⊆
            𝒜.filter fun φ ↦ φ .center = e.1 ∧ φ (.mid kLast) = e.2 := by
        intro φ hφ
        obtain ⟨hφg, hEq⟩ := Finset.mem_filter.mp hφ
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hφg).1, Prod.mk.inj hEq⟩
      have hsubR :
          (#(𝒜_good.filter fun φ ↦ (φ .center, φ (.mid kLast)) = e) : ℝ) ≤
            (#(𝒜.filter fun φ ↦ φ .center = e.1 ∧ φ (.mid kLast) = e.2) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hsubR.trans
        (card_nice_fiber_center_mid_le G hr1 hdeg_hi 𝒜 x h𝒜_nice e.1 e.2)
    have hcombined := h𝒜_good_card.trans hgood_le
    have hdenom_pos : (0 : ℝ) < (M : ℝ) ^ (r - 1) * (K * δ) ^ s := by positivity
    rw [← div_le_iff₀ hdenom_pos] at hcombined
    have hlhs :
        ((c / (8 * K ^ (r * s + r))) * (#X : ℝ) * δ ^ (s + 1)) /
            ((M : ℝ) ^ (r - 1) * (K * δ) ^ s) =
          (#X : ℝ) * p := by
      dsimp only [p]
      rw [mul_pow, pow_add, pow_add]
      field_simp
      ring
    rwa [hlhs] at hcombined
  -- Step 5: Verify `C₀ ≤ q` and `C₀ * (#X : ℝ) ^ s ≤ p * q ^ s`
  have hn_δ_pow : C ^ (r * s + r) * (n : ℝ) ^ (r * s) ≤ (n : ℝ) * δ ^ (r * s + r) := by
    have hpow : (C * (n : ℝ) ^ ε) ^ (r * s + r) ≤ δ ^ (r * s + r) :=
      pow_le_pow_left₀ (by positivity) hδ (r * s + r)
    have hexp_eq :
        (1 : ℝ) + ε * ((r * s + r : ℕ) : ℝ) = ((r * s : ℕ) : ℝ) := by
      dsimp only [ε]
      push_cast
      field_simp
      ring
    have hrpow_id : (n : ℝ) * ((n : ℝ) ^ ε) ^ (r * s + r) = (n : ℝ) ^ (r * s) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ε) (r * s + r), ← Real.rpow_mul hnR_pos.le,
        ← Real.rpow_one_add' hnR_pos.le (by rw [hexp_eq]; positivity), hexp_eq,
        Real.rpow_natCast]
    calc
      C ^ (r * s + r) * (n : ℝ) ^ (r * s)
        = (n : ℝ) * (C ^ (r * s + r) * ((n : ℝ) ^ ε) ^ (r * s + r)) := by
          rw [← hrpow_id]
          ring
      _ = (n : ℝ) * (C * (n : ℝ) ^ ε) ^ (r * s + r) := by rw [mul_pow]
      _ ≤ (n : ℝ) * δ ^ (r * s + r) := mul_le_mul_of_nonneg_left hpow hnR_pos.le
  have hC₀_le_q : C₀ ≤ q := by
    have hX_lower :
        (1 / 2 : ℝ) * c * C ^ (r * s + r) * (n : ℝ) ^ s ≤
          (#X : ℝ) * δ ^ (s + 1) * (K ^ (s + 1) * (M : ℝ) ^ (r - 1)) := by
      have h1 := hx_many.trans h𝒜_upper
      dsimp only [θ] at h1
      rw [div_le_iff₀ (by positivity)] at h1
      have hsplit_n : (n : ℝ) ^ (r * s) = (n : ℝ) ^ ((r - 1) * s) * (n : ℝ) ^ s := by
        rw [← pow_add]
        congr 1
        have : (r - 1) * s + s = r * s := by
          rcases r with _ | r'
          · omega
          · simp [Nat.succ_mul]
        exact this.symm
      have h2 :
          ((1 / 2 : ℝ) * c * C ^ (r * s + r) * (n : ℝ) ^ s) * (n : ℝ) ^ ((r - 1) * s) ≤
            ((#X : ℝ) * δ ^ (s + 1) * (K ^ (s + 1) * (M : ℝ) ^ (r - 1))) *
              (n : ℝ) ^ ((r - 1) * s) := by
        calc
          ((1 / 2 : ℝ) * c * C ^ (r * s + r) * (n : ℝ) ^ s) * (n : ℝ) ^ ((r - 1) * s)
            = (1 / 2 : ℝ) * c * (C ^ (r * s + r) * (n : ℝ) ^ (r * s)) := by
              rw [hsplit_n]
              ring
          _ ≤ (1 / 2 : ℝ) * c * ((n : ℝ) * δ ^ (r * s + r)) :=
            mul_le_mul_of_nonneg_left hn_δ_pow (by positivity)
          _ = (1 / 2 : ℝ) * c * (n : ℝ) * δ ^ (r * s + r) := by ring
          _ ≤ (#X : ℝ) * (K * δ) ^ (s + 1) * (M : ℝ) ^ (r - 1) * (n : ℝ) ^ ((r - 1) * s) := h1
          _ = ((#X : ℝ) * δ ^ (s + 1) * (K ^ (s + 1) * (M : ℝ) ^ (r - 1))) *
                (n : ℝ) ^ ((r - 1) * s) := by
            rw [mul_pow]
            ring
      exact le_of_mul_le_mul_right h2 (by positivity)
    have hq_ge : α_q * C ^ (r * s + r) ≤ q := by
      have hdiv :
          (c / (2 * K ^ (s + 1) * (M : ℝ) ^ (r - 1))) * C ^ (r * s + r) ≤
            (#X : ℝ) * δ ^ (s + 1) / (n : ℝ) ^ s := by
        rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_le_iff₀ (by positivity)]
        calc
          c * C ^ (r * s + r) * (n : ℝ) ^ s
            = 2 * ((1 / 2 : ℝ) * c * C ^ (r * s + r) * (n : ℝ) ^ s) := by ring
          _ ≤ 2 * ((#X : ℝ) * δ ^ (s + 1) * (K ^ (s + 1) * (M : ℝ) ^ (r - 1))) :=
            mul_le_mul_of_nonneg_left hX_lower (by positivity)
          _ = (#X : ℝ) * δ ^ (s + 1) * (2 * K ^ (s + 1) * (M : ℝ) ^ (r - 1)) := by ring
      calc
        α_q * C ^ (r * s + r)
          = (c ^ 2 / (8 * K ^ (r * s + r))) *
              ((c / (2 * K ^ (s + 1) * (M : ℝ) ^ (r - 1))) * C ^ (r * s + r)) := by
            dsimp only [α_q]
            rw [pow_add]
            field_simp
            ring
        _ ≤ (c ^ 2 / (8 * K ^ (r * s + r))) * ((#X : ℝ) * δ ^ (s + 1) / (n : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = q := by
          dsimp only [q, q']
          ring
    have hC_pow : C ≤ C ^ (r * s + r) := le_self_pow₀ hC_ge_one (by omega)
    have hC₀_le_αC : C₀ ≤ α_q * C := by
      rwa [div_le_iff₀ hα_q_pos, mul_comm] at hC_ge_q
    exact hC₀_le_αC.trans ((mul_le_mul_of_nonneg_left hC_pow hα_q_pos.le).trans hq_ge)
  have hC₀_le_pq : C₀ * (#X : ℝ) ^ s ≤ p * q ^ s := by
    have hexp_ge : ((s ^ 2 : ℕ) : ℝ) ≤ ε * ((s ^ 2 + s + 1 : ℕ) : ℝ) :=
      rpow_exp_ge_aux hs hsr
    have hn_pow_le : (n : ℝ) ^ (s ^ 2) ≤ ((n : ℝ) ^ ε) ^ (s ^ 2 + s + 1) := by
      rw [← Real.rpow_natCast (n : ℝ) (s ^ 2),
        ← Real.rpow_natCast ((n : ℝ) ^ ε) (s ^ 2 + s + 1),
        ← Real.rpow_mul hnR_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hnR_one hexp_ge
    have hδ_pow_ge :
        C ^ (s ^ 2 + s + 1) ≤ δ ^ (s ^ 2 + s + 1) / (n : ℝ) ^ (s ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        C ^ (s ^ 2 + s + 1) * (n : ℝ) ^ (s ^ 2)
          ≤ C ^ (s ^ 2 + s + 1) * ((n : ℝ) ^ ε) ^ (s ^ 2 + s + 1) :=
            mul_le_mul_of_nonneg_left hn_pow_le (by positivity)
        _ = (C * (n : ℝ) ^ ε) ^ (s ^ 2 + s + 1) := (mul_pow _ _ _).symm
        _ ≤ δ ^ (s ^ 2 + s + 1) := pow_le_pow_left₀ (by positivity) hδ _
    have hpq_eq :
        p * q ^ s = α_pq * (δ ^ (s ^ 2 + s + 1) / (n : ℝ) ^ (s ^ 2)) * (#X : ℝ) ^ s := by
      have hexp_δ : (s + 1) * s + 1 = s ^ 2 + s + 1 := by ring
      have hexp_n : s * s = s ^ 2 := by ring
      have hδn : (δ ^ (s + 1) / (n : ℝ) ^ s) ^ s = δ ^ ((s + 1) * s) / (n : ℝ) ^ (s ^ 2) := by
        rw [div_pow, ← pow_mul, ← pow_mul, hexp_n]
      dsimp only [p, q, q']
      rw [show c * ((c / (8 * K ^ (r * s + r))) * (#X : ℝ) * δ ^ (s + 1) / (n : ℝ) ^ s) =
          (c ^ 2 / (8 * K ^ (r * s + r))) * (#X : ℝ) * (δ ^ (s + 1) / (n : ℝ) ^ s) by ring]
      rw [mul_pow, mul_pow, hδn]
      calc
        (c / (8 * K ^ (r * s + r + s) * (M : ℝ) ^ (r - 1)) * δ) *
            ((c ^ 2 / (8 * K ^ (r * s + r))) ^ s * (#X : ℝ) ^ s *
              (δ ^ ((s + 1) * s) / (n : ℝ) ^ (s ^ 2)))
          = α_pq * ((δ ^ ((s + 1) * s) * δ) / (n : ℝ) ^ (s ^ 2)) * (#X : ℝ) ^ s := by
            dsimp only [α_pq]
            ring
        _ = α_pq * (δ ^ (s ^ 2 + s + 1) / (n : ℝ) ^ (s ^ 2)) * (#X : ℝ) ^ s := by
            rw [← pow_succ, hexp_δ]
    have hC_pow : C ≤ C ^ (s ^ 2 + s + 1) := le_self_pow₀ hC_ge_one (by positivity)
    have hC₀_le_αC : C₀ ≤ α_pq * C := by
      rwa [div_le_iff₀ hα_pq_pos, mul_comm] at hC_ge_pq
    rw [hpq_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact hC₀_le_αC.trans (mul_le_mul_of_nonneg_left (hC_pow.trans hδ_pow_ge) hα_pq_pos.le)
  -- Step 6: Apply bipartite dependent random choice to `G'`
  obtain ⟨φ_G'⟩ := hDRC G' X Y hX_ne hG'_bip p q hC₀_le_q hC₀_le_pq hE_heavy_bound
  exact hfree ⟨(Copy.ofLE G' G G.between_le).comp φ_G'⟩

/-- Contrapositive form of `exists_fPower_of_almostRegular_bipartite`: for every `s ≥ 1`,
`r ≥ s + 2`, `t ≥ 1`, and `K > 0`, there exists `C > 0` such that no nonempty $F_{r,s}^t$-free
bipartite graph `G` on `V` can have all degrees in `[δ, K * δ]` with
`δ ≥ C * (Fintype.card V : ℝ) ^ (1 - (r + 1) / (r * s + r))`. -/
theorem not_exists_almostRegular_bipartite_of_fPower_free
    {r s t : ℕ} (hs : 1 ≤ s) (hsr : s + 2 ≤ r) (ht : 1 ≤ t)
    {K : ℝ} (hK : 0 < K) :
    ∃ C > (0 : ℝ),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty V →
        (fPower r s t).Free G →
        G.IsBipartite →
        ∀ δ : ℝ,
          (∀ v : V, δ ≤ (G.degree v : ℝ)) →
          (∀ v : V, (G.degree v : ℝ) ≤ K * δ) →
          δ < C * (Fintype.card V : ℝ) ^
              ((1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))) := by
  obtain ⟨C, hC, hemb⟩ := exists_fPower_of_almostRegular_bipartite hs hsr ht hK
  refine ⟨C, hC, fun {V} _ _ G _ hV hfree hbip δ hlo hhi ↦ ?_⟩
  by_contra hnot
  exact hfree (hemb G hV hbip δ hlo hhi (le_of_not_gt hnot))

/-! ### 5. Almost-Regular Bipartite Reduction and Edge-Threshold Theorems -/

/-- For every `s ≥ 1`, `r ≥ s + 2`, and `t ≥ 1`, there exists `C > 0` such that every nonempty
graph `G` on `V` with at least `C * (Fintype.card V : ℝ) ^ (2 - (r + 1) / (r * s + r))` edges
contains a copy of $F_{r,s}^t$. -/
theorem exists_fPower_of_card_edges_ge
    {r s t : ℕ} (hs : 1 ≤ s) (hsr : s + 2 ≤ r) (ht : 1 ≤ t) :
    ∃ C > (0 : ℝ),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty V →
        C * (Fintype.card V : ℝ) ^
            ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))) ≤
          (#G.edgeFinset : ℝ) →
        fPower r s t ⊑ G := by
  let ε : ℝ := (1 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))
  have hrs_pos : (0 : ℝ) < (r : ℝ) * (s : ℝ) + (r : ℝ) := by
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    positivity
  have hε0 : 0 < ε := by
    dsimp only [ε]
    rw [sub_pos, div_lt_one hrs_pos]
    have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hsrR : (s : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hsr
    nlinarith
  have hε1 : ε < 1 := by
    dsimp only [ε]
    have hrR : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hnum : (0 : ℝ) < (r : ℝ) + 1 := by linarith
    have hdiv : 0 < ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ)) := div_pos hnum hrs_pos
    linarith
  obtain ⟨K₀, δ_ar, hK₀, hδ_ar, hAR⟩ := exists_almostRegular_inducedSubgraph hε0 hε1
  have h2K₀_pos : (0 : ℝ) < 2 * (K₀ : ℝ) := by
    have hK₀R : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
    positivity
  obtain ⟨C_bip, hC_bip, hEmb⟩ := exists_fPower_of_almostRegular_bipartite hs hsr ht h2K₀_pos
  let c : ℝ := 2 * C_bip / δ_ar
  have hc_pos : 0 < c := by positivity
  obtain ⟨N₀, hN₀⟩ := hAR hc_pos
  let C : ℝ := max c ((N₀ : ℝ) ^ 2 + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hc_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun {V} _ _ G _ hV hE ↦ ?_⟩
  have hexp_1ε : 1 + ε = (2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ)) := by
    dsimp only [ε]
    ring
  by_cases hn : N₀ ≤ Fintype.card V
  · have hc_le_E : c * (Fintype.card V : ℝ) ^ (1 + ε) ≤ (#G.edgeFinset : ℝ) := by
      rw [hexp_1ε]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hE
    obtain ⟨S, d, hS_ne, _, _, hd_lower, hS_ar⟩ := hN₀ G hn hc_le_E
    let G₁ : SimpleGraph S := G.induce (S : Set V)
    obtain ⟨A, B, hMC⟩ := G₁.exists_isMaxCut
    have hAB : IsBipartition A B := (G₁.isMaxCut_iff.mp hMC).1
    have hAB_disj : Disjoint (A : Set S) (B : Set S) :=
      Finset.disjoint_coe.mpr (isBipartition_iff.mp hAB).1
    let G₂ : SimpleGraph S := G₁.between (A : Set S) (B : Set S)
    have hG₂_bip : G₂.IsBipartite := G₁.between_isBipartite hAB_disj
    have hG₂_deg : ∀ v : S, G₁.degree v ≤ 2 * G₂.degree v ∧ G₂.degree v ≤ G₁.degree v := by
      intro v
      have hsum := hAB.degreeIn_add_degreeIn (G := G₁) v
      rcases hAB.mem_or_mem v with hvA | hvB
      · have hv_notB : v ∉ B := Finset.disjoint_left.mp (isBipartition_iff.mp hAB).1 hvA
        have hdeg_eq : G₂.degree v = G₁.degreeIn B v := by
          rw [← card_neighborFinset_eq_degree, G₁.degreeIn_def B v]
          congr 1
          ext w
          simp only [mem_neighborFinset, between_adj, Finset.mem_coe, mem_neighborFinsetIn, G₂]
          refine ⟨fun ⟨hadj, hmem⟩ ↦ ?_, fun ⟨hwB, hadj⟩ ↦ ⟨hadj, Or.inl ⟨hvA, hwB⟩⟩⟩
          rcases hmem with ⟨_, hwB⟩ | ⟨hvB', _⟩
          · exact ⟨hwB, hadj⟩
          · exact False.elim (hv_notB hvB')
        have hle := hMC.degreeIn_le_degreeIn_other hvA
        omega
      · have hv_notA : v ∉ A := Finset.disjoint_right.mp (isBipartition_iff.mp hAB).1 hvB
        have hdeg_eq : G₂.degree v = G₁.degreeIn A v := by
          rw [← card_neighborFinset_eq_degree, G₁.degreeIn_def A v]
          congr 1
          ext w
          simp only [mem_neighborFinset, between_adj, Finset.mem_coe, mem_neighborFinsetIn, G₂]
          refine ⟨fun ⟨hadj, hmem⟩ ↦ ?_, fun ⟨hwA, hadj⟩ ↦ ⟨hadj, Or.inr ⟨hvB, hwA⟩⟩⟩
          rcases hmem with ⟨hvA', _⟩ | ⟨_, hwA⟩
          · exact False.elim (hv_notA hvA')
          · exact ⟨hwA, hadj⟩
        have hle := hMC.degreeIn_le_degreeIn_other_right hvB
        omega
    let δ₂ : ℝ := (d : ℝ) / 2
    have hG₂_lo : ∀ v : S, δ₂ ≤ (G₂.degree v : ℝ) := by
      intro v
      have h1 : d ≤ G₁.degree v := hS_ar.le_degree v
      have h2 : d ≤ 2 * G₂.degree v := h1.trans (hG₂_deg v).1
      have h2R : (d : ℝ) ≤ 2 * (G₂.degree v : ℝ) := by exact_mod_cast h2
      dsimp only [δ₂]
      linarith
    have hG₂_hi : ∀ v : S, (G₂.degree v : ℝ) ≤ (2 * (K₀ : ℝ)) * δ₂ := by
      intro v
      have h1 : G₂.degree v ≤ K₀ * d := (hG₂_deg v).2.trans (hS_ar.degree_le v)
      have h1R : (G₂.degree v : ℝ) ≤ (K₀ : ℝ) * (d : ℝ) := by exact_mod_cast h1
      dsimp only [δ₂]
      linarith
    have hδ₂_thresh : C_bip * (Fintype.card S : ℝ) ^ ε ≤ δ₂ := by
      rw [Fintype.card_coe]
      have h1 : δ_ar * c = 2 * C_bip := by
        dsimp only [c]
        field_simp
      rw [h1] at hd_lower
      dsimp only [δ₂]
      linarith
    have hS_nonempty : Nonempty S := hS_ne.to_subtype
    obtain ⟨φ₂⟩ := hEmb G₂ hS_nonempty hG₂_bip δ₂ hG₂_lo hG₂_hi hδ₂_thresh
    exact ⟨(Copy.induce G (S : Set V)).comp ((Copy.ofLE G₂ G₁ G₁.between_le).comp φ₂)⟩
  · exfalso
    have hn_lt : Fintype.card V ≤ N₀ := le_of_not_ge hn
    have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hnR_one : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_pos
    have h1ε_nonneg : 0 ≤ 1 + ε := by linarith
    have hrpow_ge_one : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 + ε) :=
      Real.one_le_rpow hnR_one h1ε_nonneg
    have hE_ge : (N₀ : ℝ) ^ 2 + 1 ≤ (#G.edgeFinset : ℝ) := by
      rw [← hexp_1ε] at hE
      calc
        (N₀ : ℝ) ^ 2 + 1 ≤ C := le_max_right _ _
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (Fintype.card V : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left hrpow_ge_one hC_pos.le
        _ ≤ (#G.edgeFinset : ℝ) := hE
    have hdeg_sum : ∑ v : V, G.degree v = 2 * #G.edgeFinset :=
      G.sum_degrees_eq_twice_card_edges
    have hsum_le : ∑ v : V, G.degree v ≤ Fintype.card V * N₀ := by
      calc
        ∑ v : V, G.degree v
          ≤ ∑ _v : V, N₀ := Finset.sum_le_sum fun v _ ↦
            (G.degree_lt_card_verts v).le.trans hn_lt
        _ = Fintype.card V * N₀ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hE_nat : #G.edgeFinset ≤ N₀ ^ 2 := by
      have hmul : Fintype.card V * N₀ ≤ N₀ * N₀ := Nat.mul_le_mul_right N₀ hn_lt
      have hsq : N₀ * N₀ = N₀ ^ 2 := (sq N₀).symm
      omega
    have hE_le : (#G.edgeFinset : ℝ) ≤ (N₀ : ℝ) ^ 2 := by exact_mod_cast hE_nat
    linarith

/-- Strict-inequality edge-threshold theorem for $F_{r,s}^t$, valid unconditionally for all finite
vertex types `V` (including empty graphs): for every `s ≥ 1`, `r ≥ s + 2`, and `t ≥ 1`, there
exists `C > 0` such that every graph `G` on `V` with strictly more than
`C * (Fintype.card V : ℝ) ^ (2 - (r + 1) / (r * s + r))` edges contains a copy of $F_{r,s}^t$. -/
theorem exists_fPower_of_card_edges_gt
    {r s t : ℕ} (hs : 1 ≤ s) (hsr : s + 2 ≤ r) (ht : 1 ≤ t) :
    ∃ C > (0 : ℝ),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        C * (Fintype.card V : ℝ) ^
            ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))) <
          (#G.edgeFinset : ℝ) →
        fPower r s t ⊑ G := by
  obtain ⟨C, hC, hge⟩ := exists_fPower_of_card_edges_ge hs hsr ht
  refine ⟨C, hC, fun {V} _ _ G _ hgt ↦ ?_⟩
  have hnonneg :
      (0 : ℝ) ≤
        C * (Fintype.card V : ℝ) ^
          ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))) := by
    positivity
  have hposR : (0 : ℝ) < (#G.edgeFinset : ℝ) := lt_of_le_of_lt hnonneg hgt
  have hpos : 0 < #G.edgeFinset := by exact_mod_cast hposR
  obtain ⟨e, _⟩ := Finset.card_pos.mp hpos
  have hV : Nonempty V := Sym2.ind (fun u _ ↦ ⟨u⟩) e
  exact hge G hV hgt.le

/-- Quantitative edge upper bound for $F_{r,s}^t$-free graphs: for every `s ≥ 1`, `r ≥ s + 2`,
and `t ≥ 1`, there exists `C > 0` such that every $F_{r,s}^t$-free graph `G` on `V` has at most
`C * (Fintype.card V : ℝ) ^ (2 - (r + 1) / (r * s + r))` edges. -/
theorem exists_card_edgeFinset_le_of_fPower_free
    {r s t : ℕ} (hs : 1 ≤ s) (hsr : s + 2 ≤ r) (ht : 1 ≤ t) :
    ∃ C > (0 : ℝ),
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (fPower r s t).Free G →
        (#G.edgeFinset : ℝ) ≤
          C * (Fintype.card V : ℝ) ^
            ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))) := by
  obtain ⟨C, hC, hgt⟩ := exists_fPower_of_card_edges_gt hs hsr ht
  refine ⟨C, hC, fun {V} _ _ G _ hfree ↦ ?_⟩
  by_contra hnot
  exact hfree (hgt G (lt_of_not_ge hnot))

end Papers.arxiv_2203_03375
