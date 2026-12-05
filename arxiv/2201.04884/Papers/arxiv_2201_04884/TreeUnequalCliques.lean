module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinan Hu, Yuejian Peng, "The Ramsey Number
   for a Forest versus Disjoint Union of Complete Graphs", arXiv:2201.04884,
   https://arxiv.org/abs/2201.04884. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04884.TreeTwoCliques

import PaperLib.Combinatorics.GirthRamseyTheory.ForestRamsey
import PaperLib.Combinatorics.Ramsey.StahlMatching

/-!
# Ramsey Goodness of Trees versus Two Unequal Complete Graphs

This module proves that every finite tree $T$ of order $n \ge 3$ is $(K_m \cup K_l)$-good for
all $m > l \ge 2$, establishing
$$R(T, K_m \cup K_l) = (n - 1)(m - 1) + 1$$
and unifying this with $m = l$ (`Papers.«arxiv-2201.04884».TreeTwoCliques`) to obtain exact formulas
and Ramsey goodness for all $m \ge l \ge 2$. It also formalizes the exact boundary evaluation
$R(P_2, K_m \cup K_l) = m + l$ showing that $n \ge 3$ is sharp, together with the Section 5 remarks
on $K_n$ ($n \ge 2$) failing $2 K_2$-goodness and $T_n$ ($2 \le n \le t$) failing $t K_2$-goodness.
Formalizes Section 3 (Theorem 3.1 `\label{Tnn}` and Corollary 3.2 `\label{coro}`) and Section 5
Remarks of Sinan Hu and Yuejian Peng,
*The Ramsey Number for a Forest versus Disjoint Union of Complete Graphs* (`arXiv:2201.04884v2`).

## Main declarations

- **Theorem 3.1 (`\label{Tnn}`)**:
  - `isRamseyGood_sum_top_of_exists_leaves_induce`,
    `edgeRamseyNumber₂_sum_top_of_exists_leaves_induce`:
    if $G$ is $2 K_{m-1}$-good on $n \ge 3$ vertices and has two distinct degree-one vertices
    $u, v$ such that $G - \{u, v\}$ is $K_m$-good, then $G$ is $(K_m \oplus_g K_l)$-good for all
    $m > l \ge 2$ with $R(G, K_m \oplus_g K_l) = (n - 1)(m - 1) + 1$.
- **Corollary 3.2 (`\label{coro}`) and Unified $m \ge l \ge 2$ Trees**:
  - `isRamseyGood_sum_top_of_lt_of_isTree`, `edgeRamseyNumber₂_sum_top_of_lt_of_isTree`:
    every finite tree $T$ on $n \ge 3$ vertices is $(K_m \oplus_g K_l)$-good for $m > l \ge 2$.
  - `isRamseyGood_sum_top_of_isTree`, `edgeRamseyNumber₂_sum_top_of_isTree`:
    unified $(K_m \oplus_g K_l)$-goodness and exact Ramsey number for every finite tree $T$ of
    order $n \ge 3$ and all $m \ge l \ge 2$.
- **Sharpness at $n = 2$ ($P_2 \simeq_g K_2$)**:
  - `edgeRamseyNumber₂_top_two_sum_top`, `edgeRamseyNumber₂_pathGraph_two_sum_top`,
    `not_isRamseyGood_pathGraph_two_sum_top`:
    exact evaluation $R(K_2, K_m \oplus_g K_l) = R(P_2, K_m \oplus_g K_l) = m + l$ and failure of
    $(K_m \oplus_g K_l)$-goodness for $m \ge l \ge 2$.
- **Section 5 Remarks and Witness**:
  - `isRamseyGood_top_two_and_not_sum_top_two`:
    for every $n \ge 2$, $K_n$ is $K_2$-good yet not $(K_2 \oplus_g K_2)$-good.
  - `not_isRamseyGood_cliqueUnion_two_of_le_of_isTree`:
    every finite tree $T$ with $2 \le n \le t$ is not $t K_2$-good.
  - `edgeRamseyNumber₂_clawGraph_three_sum_top_four_two`,
    `isRamseyGood_clawGraph_three_sum_top_four_two`:
    concrete non-path witness $R(K_{1,3}, K_4 \oplus_g K_2) = 10$.

## Source correspondence

Corresponds to `HSNPYJ.tex` (`arXiv:2201.04884v2`):
- Theorem 3.1 (`\label{Tnn}`, lines 504–520):
  `isRamseyGood_sum_top_of_exists_leaves_induce`,
  `edgeRamseyNumber₂_sum_top_of_exists_leaves_induce`.
- Corollary 3.2 (`\label{coro}`, lines 522–525):
  `isRamseyGood_sum_top_of_lt_of_isTree`, `edgeRamseyNumber₂_sum_top_of_lt_of_isTree`, and
  unified extensions `isRamseyGood_sum_top_of_isTree`, `edgeRamseyNumber₂_sum_top_of_isTree`.
- Section 5 Remarks (lines 614–615 and 620):
  `isRamseyGood_top_two_and_not_sum_top_two`,
  `not_isRamseyGood_cliqueUnion_two_of_le_of_isTree`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2201_04884

open SimpleGraph

/-! ### 1. Private Helpers for Splitting Two Leaves and Complementary Clique Sums -/

section Helpers

private lemma sum_top_isContained_compl_of_disjoint_indepSets {U : Type*} {Γ : SimpleGraph U}
    {m l : ℕ} {A B : Finset U} (hAB : Disjoint A B) (hA : m ≤ A.card) (hB : l ≤ B.card)
    (hAi : Γ.IsIndepSet (A : Set U)) (hBi : Γ.IsIndepSet (B : Set U)) :
    ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) ⊑ Γᶜ := by
  classical
  obtain ⟨A', hA'A, hA'card⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨B', hB'B, hB'card⟩ := Finset.exists_subset_card_eq hB
  let eA : Fin m ≃ A' := (Fintype.equivFinOfCardEq (by simpa using hA'card)).symm
  let eB : Fin l ≃ B' := (Fintype.equivFinOfCardEq (by simpa using hB'card)).symm
  let g : Fin m ⊕ Fin l → U
    | .inl i => (eA i).1
    | .inr j => (eB j).1
  have hA'B' : Disjoint A' B' := hAB.mono hA'A hB'B
  have hg_inj : Function.Injective g := by
    rintro (i | i) (j | j) heq <;> dsimp [g] at heq
    · exact congrArg Sum.inl (eA.injective (Subtype.ext heq))
    · exact (Finset.disjoint_left.mp hA'B' (eA i).2 (heq ▸ (eB j).2)).elim
    · exact (Finset.disjoint_left.mp hA'B' (eA j).2 (heq ▸ (eB i).2)).elim
    · exact congrArg Sum.inr (eB.injective (Subtype.ext heq))
  refine ⟨⟨⟨g, fun {u v} huv ↦ ?_⟩, hg_inj⟩⟩
  rw [compl_adj]
  refine ⟨hg_inj.ne huv.ne, ?_⟩
  rcases u with i | i <;> rcases v with j | j
  · have hij : i ≠ j := fun h ↦ huv.ne (congrArg Sum.inl h)
    exact hAi (hA'A (eA i).2) (hA'A (eA j).2) (Subtype.coe_ne_coe.mpr (eA.injective.ne hij))
  · exact absurd huv (by simp)
  · exact absurd huv (by simp)
  · have hij : i ≠ j := fun h ↦ huv.ne (congrArg Sum.inr h)
    exact hBi (hB'B (eB i).2) (hB'B (eB j).2) (Subtype.coe_ne_coe.mpr (eB.injective.ne hij))

private lemma exists_disjoint_indepSets_of_cliqueUnion_two_compl' {U : Type*} {Γ : SimpleGraph U}
    {k : ℕ} (h : cliqueUnion (fun _ : Fin 2 ↦ k) ⊑ Γᶜ) :
    ∃ A B : Finset U, Disjoint A B ∧ A.card = k ∧ B.card = k ∧
      Γ.IsIndepSet (A : Set U) ∧ Γ.IsIndepSet (B : Set U) := by
  classical
  obtain ⟨f⟩ := h
  let A : Finset U := Finset.univ.image fun i : Fin k ↦ f ⟨0, i⟩
  let B : Finset U := Finset.univ.image fun i : Fin k ↦ f ⟨1, i⟩
  have hf0 : Function.Injective (fun i : Fin k ↦ f ⟨0, i⟩) := fun i j hij ↦
    congrArg Sigma.snd (f.injective hij)
  have hf1 : Function.Injective (fun i : Fin k ↦ f ⟨1, i⟩) := fun i j hij ↦
    congrArg Sigma.snd (f.injective hij)
  refine ⟨A, B, Finset.disjoint_left.mpr ?_, ?_, ?_, ?_, ?_⟩
  · intro x hxA hxB
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j, -, hxj⟩ := Finset.mem_image.mp hxB
    exact Fin.zero_ne_one (congrArg Sigma.fst (f.injective hxj.symm))
  · rw [Finset.card_image_of_injective _ hf0, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ hf1, Finset.card_univ, Fintype.card_fin]
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h ↦ hxy (congrArg (fun t ↦ f ⟨0, t⟩) h)
    exact ((compl_adj _ _ _).mp (f.toHom.map_adj (cliqueUnion_adj_mk_self.mpr hij))).2
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h ↦ hxy (congrArg (fun t ↦ f ⟨1, t⟩) h)
    exact ((compl_adj _ _ _).mp (f.toHom.map_adj (cliqueUnion_adj_mk_self.mpr hij))).2

private lemma isIndepSet_insert_of_forall_not_adj' {U : Type*} [DecidableEq U]
    {Γ : SimpleGraph U} {X : Finset U} {x : U} (hX : Γ.IsIndepSet (X : Set U))
    (hx : ∀ w ∈ X, ¬ Γ.Adj x w) : Γ.IsIndepSet ((insert x X : Finset U) : Set U) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_insert] at ha hb
  rcases ha with rfl | haX <;> rcases hb with rfl | hbX
  · exact (hab rfl).elim
  · exact hx b hbX
  · exact fun hadj ↦ hx a haX hadj.symm
  · exact hX haX hbX hab

private lemma isContained_of_split_two_leaves {V U : Type*} {G : SimpleGraph V}
    {Γ : SimpleGraph U} {u v : V} (huv : u ≠ v) (hu_leaf : G.IsLeaf u) (hv_leaf : G.IsLeaf v)
    (hnadj_uv : ¬ G.Adj u v)
    (ψ : Copy (G.induce {x : V | x ≠ u ∧ x ≠ v}) Γ) {xu xv : U}
    (hxuv : xu ≠ xv) (hxu_disj : ∀ z : {x : V | x ≠ u ∧ x ≠ v}, ψ z ≠ xu)
    (hxv_disj : ∀ z : {x : V | x ≠ u ∧ x ≠ v}, ψ z ≠ xv)
    {u' v' : V} (hu' : G.Adj u u') (hv' : G.Adj v v')
    (hu'_mem : u' ∈ {x : V | x ≠ u ∧ x ≠ v}) (hv'_mem : v' ∈ {x : V | x ≠ u ∧ x ≠ v})
    (hadj_u : Γ.Adj (ψ ⟨u', hu'_mem⟩) xu) (hadj_v : Γ.Adj (ψ ⟨v', hv'_mem⟩) xv) :
    G ⊑ Γ := by
  classical
  let f : V → U := fun w ↦ if hwu : w = u then xu else if hwv : w = v then xv else ψ ⟨w, hwu, hwv⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    by_cases hxu : x = u <;> by_cases hyu : y = u
    · exact hxu.trans hyu.symm
    · by_cases hyv : y = v
      · subst hxu hyv
        simp only [f, ↓reduceDIte, huv.symm] at hxy
        exact (hxuv hxy).elim
      · simp only [f, hxu, hyu, hyv, ↓reduceDIte] at hxy
        exact (hxu_disj _ hxy.symm).elim
    · by_cases hxv : x = v
      · subst hxv hyu
        simp only [f, ↓reduceDIte, huv.symm] at hxy
        exact (hxuv hxy.symm).elim
      · simp only [f, hxu, hyu, hxv, ↓reduceDIte] at hxy
        exact (hxu_disj _ hxy).elim
    · by_cases hxv : x = v <;> by_cases hyv : y = v
      · exact hxv.trans hyv.symm
      · subst hxv
        simp only [f, hxu, hyu, hyv, ↓reduceDIte] at hxy
        exact (hxv_disj _ hxy.symm).elim
      · subst hyv
        simp only [f, hxu, hyu, hxv, ↓reduceDIte] at hxy
        exact (hxv_disj _ hxy).elim
      · simp only [f, hxu, hyu, hxv, hyv, ↓reduceDIte] at hxy
        exact congrArg Subtype.val (ψ.injective hxy)
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf_inj⟩⟩
  by_cases hxu : x = u <;> by_cases hyu : y = u
  · subst hxu hyu; exact (G.ne_of_adj hxy rfl).elim
  · subst hxu
    have hy_eq : y = u' := hu_leaf.eq_of_adj hxy hu'
    subst hy_eq
    simp only [f, ↓reduceDIte, hu'_mem.1, hu'_mem.2]
    exact hadj_u.symm
  · subst hyu
    have hx_eq : x = u' := hu_leaf.eq_of_adj hxy.symm hu'
    subst hx_eq
    simp only [f, ↓reduceDIte, hu'_mem.1, hu'_mem.2]
    exact hadj_u
  · by_cases hxv : x = v <;> by_cases hyv : y = v
    · subst hxv hyv; exact (G.ne_of_adj hxy rfl).elim
    · subst hxv
      have hy_eq : y = v' := hv_leaf.eq_of_adj hxy hv'
      subst hy_eq
      simp only [f, huv.symm, ↓reduceDIte, hv'_mem.1, hv'_mem.2]
      exact hadj_v.symm
    · subst hyv
      have hx_eq : x = v' := hv_leaf.eq_of_adj hxy.symm hv'
      subst hx_eq
      simp only [f, huv.symm, ↓reduceDIte, hv'_mem.1, hv'_mem.2]
      exact hadj_v
    · simp only [f, hxu, hyu, hxv, hyv, ↓reduceDIte]
      exact ψ.toHom.map_adj hxy

end Helpers

/-! ### 2. Lifting Ramsey Goodness Across Two Pendant Leaves -/

section LeafLifting

/-- **Hu–Peng leaf-lifting theorem.** If `G` is `2 K_{m-1}`-good on a finite vertex type `V`
with `3 ≤ Nat.card V` and admits two distinct leaves `u ≠ v` such that
`G.induce {x : V | x ≠ u ∧ x ≠ v}` is `K_m`-good, then `G` is `(K_m ⊕g K_l)`-good for all
`2 ≤ l < m`. -/
theorem isRamseyGood_sum_top_of_exists_leaves_induce {V : Type*} [Finite V] {G : SimpleGraph V}
    {m l : ℕ} (hV : 3 ≤ Nat.card V) (hl : 2 ≤ l) (hlm : l < m)
    (hG : G.IsRamseyGood (cliqueUnion (fun _ : Fin 2 ↦ m - 1)))
    (huv : ∃ u v : V, u ≠ v ∧ G.IsLeaf u ∧ G.IsLeaf v ∧
      (G.induce {x : V | x ≠ u ∧ x ≠ v}).IsRamseyGood (⊤ : SimpleGraph (Fin m))) :
    G.IsRamseyGood ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) := by
  classical
  have hm3 : 3 ≤ m := by omega
  obtain ⟨u, v, hne, hu_leaf, hv_leaf, hind_good⟩ := huv
  have hconn : G.Connected := hG.connected
  have hnadj : ¬ G.Adj u v := hconn.not_adj_of_isLeaf_of_isLeaf hV hu_leaf hv_leaf
  obtain ⟨u', hu'⟩ := hu_leaf.nonempty_neighborSet
  obtain ⟨v', hv'⟩ := hv_leaf.nonempty_neighborSet
  have hu'_mem : u' ∈ {x : V | x ≠ u ∧ x ≠ v} :=
    ⟨(G.ne_of_adj hu').symm, fun h ↦ hnadj (h ▸ hu')⟩
  have hv'_mem : v' ∈ {x : V | x ≠ u ∧ x ≠ v} :=
    ⟨fun h ↦ hnadj (h ▸ hv').symm, (G.ne_of_adj hv').symm⟩
  set H := (⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))
  have hk_H : H.chromaticNumber.toNat = m := chromaticNumber_toNat_sum_top hlm.le
  have hs_H : H.chromaticSurplus = 1 := chromaticSurplus_sum_top_of_lt (by omega) hlm
  refine hconn.isRamseyGood_of_edgeRamseyNumber₂_le (by rw [hs_H]; omega) ?_
  rw [hk_H, hs_H]
  set n := Nat.card V
  set N := (n - 1) * (m - 1) + 1
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro Γ
  by_contra hcontra
  rw [not_or] at hcontra
  obtain ⟨hnoG, hnoH⟩ := hcontra
  have hR_G : edgeRamseyNumber₂ G (cliqueUnion (fun _ : Fin 2 ↦ m - 1)) ≤ N := by
    rw [hG.edgeRamseyNumber₂_eq, chromaticNumber_toNat_cliqueUnion_two,
      chromaticSurplus_cliqueUnion_two (by omega)]
    have hmul : (n - 1) * (m - 1 - 1) + 2 ≤ (n - 1) * (m - 1) + 1 := by
      have hm_eq : m - 1 = (m - 2) + 1 := by omega
      have hm1_eq : m - 1 - 1 = m - 2 := by omega
      rw [hm1_eq, hm_eq, mul_add, mul_one]
      omega
    exact hmul
  have hc_compl : cliqueUnion (fun _ : Fin 2 ↦ m - 1) ⊑ Γᶜ :=
    (isContained_or_compl_of_edgeRamseyNumber₂_le (G := Γ) (by rwa [Nat.card_fin])).resolve_left
      hnoG
  obtain ⟨A, B, hAB, hAcard, hBcard, hAi, hBi⟩ :=
    exists_disjoint_indepSets_of_cliqueUnion_two_compl' hc_compl
  let F : Finset (Fin N) := (A ∪ B)ᶜ
  have hF_card : F.card = (n - 3) * (m - 1) + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hAB, hAcard, hBcard]
    have hn_eq : (n - 3) + 2 = n - 1 := by omega
    change (n - 1) * (m - 1) + 1 - (m - 1 + (m - 1)) = (n - 3) * (m - 1) + 1
    rw [← hn_eq, add_mul]
    omega
  have hind_card : Nat.card {x : V | x ≠ u ∧ x ≠ v} = n - 2 := by
    have hset : ({x : V | x ≠ u ∧ x ≠ v} : Set V) = ({u, v} : Set V)ᶜ := by
      ext x; simp [not_or]
    rw [Nat.card_coe_set_eq, hset, Set.ncard_compl, Set.ncard_pair hne]
  have hR_ind : edgeRamseyNumber₂ (G.induce {x : V | x ≠ u ∧ x ≠ v}) (⊤ : SimpleGraph (Fin m)) ≤
      Nat.card (F : Set (Fin N)) := by
    rw [hind_good.edgeRamseyNumber₂_eq, chromaticNumber_top, Fintype.card_fin, ENat.toNat_natCast,
      chromaticSurplus_top_fin (by omega), hind_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      hF_card]
    have : n - 2 - 1 = n - 3 := by omega
    rw [this]
  rcases isContained_or_exists_isNIndepSet_of_edgeRamseyNumber₂_le (G := Γ.induce (F : Set (Fin N)))
      hR_ind
    with ⟨⟨ψ₀⟩⟩ | ⟨s, hs⟩
  · let ψ : Copy (G.induce {x : V | x ≠ u ∧ x ≠ v}) Γ :=
      (Copy.induce Γ (F : Set (Fin N))).comp ψ₀
    have hψ_mem : ∀ z, ψ z ∈ F := fun z ↦ (ψ₀ z).2
    let u₀ : Fin N := ψ ⟨u', hu'_mem⟩
    let v₀ : Fin N := ψ ⟨v', hv'_mem⟩
    have hu₀_notA : u₀ ∉ A := fun h ↦
      Finset.mem_compl.mp (hψ_mem ⟨u', hu'_mem⟩) (Finset.mem_union_left B h)
    have hu₀_notB : u₀ ∉ B := fun h ↦
      Finset.mem_compl.mp (hψ_mem ⟨u', hu'_mem⟩) (Finset.mem_union_right A h)
    have hv₀_notA : v₀ ∉ A := fun h ↦
      Finset.mem_compl.mp (hψ_mem ⟨v', hv'_mem⟩) (Finset.mem_union_left B h)
    have hv₀_notB : v₀ ∉ B := fun h ↦
      Finset.mem_compl.mp (hψ_mem ⟨v', hv'_mem⟩) (Finset.mem_union_right A h)
    have hred_A : ∃ xu ∈ A, Γ.Adj u₀ xu := by
      by_contra! hall
      exact hnoH (sum_top_isContained_compl_of_disjoint_indepSets
        (Finset.disjoint_insert_left.mpr ⟨hu₀_notB, hAB⟩)
        (by rw [Finset.card_insert_of_notMem hu₀_notA, hAcard]; omega)
        (by rw [hBcard]; omega)
        (isIndepSet_insert_of_forall_not_adj' hAi hall) hBi)
    have hred_B : ∃ xv ∈ B, Γ.Adj v₀ xv := by
      by_contra! hall
      exact hnoH (sum_top_isContained_compl_of_disjoint_indepSets
        (Finset.disjoint_insert_left.mpr ⟨hv₀_notA, hAB.symm⟩)
        (by rw [Finset.card_insert_of_notMem hv₀_notB, hBcard]; omega)
        (by rw [hAcard]; omega)
        (isIndepSet_insert_of_forall_not_adj' hBi hall) hAi)
    obtain ⟨xu, hxuA, hadj_u⟩ := hred_A
    obtain ⟨xv, hxvB, hadj_v⟩ := hred_B
    exact hnoG (isContained_of_split_two_leaves hne hu_leaf hv_leaf hnadj ψ
      (xu := xu) (xv := xv)
      (fun h ↦ Finset.disjoint_left.mp hAB hxuA (h ▸ hxvB))
      (fun z h ↦ Finset.mem_compl.mp (hψ_mem z) (Finset.mem_union_left B (h.symm ▸ hxuA)))
      (fun z h ↦ Finset.mem_compl.mp (hψ_mem z) (Finset.mem_union_right A (h.symm ▸ hxvB)))
      hu' hv' hu'_mem hv'_mem hadj_u hadj_v)
  · let K : Finset (Fin N) := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hK_sub : K ⊆ F := fun x hx ↦ by
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx; exact y.2
    have hK_card : K.card = m := by rw [Finset.card_map, hs.card_eq]
    have hK_ind : Γ.IsIndepSet (K : Set (Fin N)) := fun x hx y hy hxy ↦ by
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
      exact hs.isIndepSet hx' hy' (Subtype.coe_ne_coe.mp hxy)
    have hKA : Disjoint K A := Finset.disjoint_left.mpr fun x hxK hxA ↦
      Finset.mem_compl.mp (hK_sub hxK) (Finset.mem_union_left B hxA)
    exact hnoH (sum_top_isContained_compl_of_disjoint_indepSets hKA
      hK_card.ge (by rw [hAcard]; omega) hK_ind hAi)

/-- If `G` is `2 K_{m-1}`-good on a finite vertex type `V` with `3 ≤ Nat.card V` and admits two
distinct leaves `u ≠ v` such that `G.induce {x : V | x ≠ u ∧ x ≠ v}` is `K_m`-good, then for all
`2 ≤ l < m`,
`edgeRamseyNumber₂ G ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) =
(Nat.card V - 1) * (m - 1) + 1`. -/
theorem edgeRamseyNumber₂_sum_top_of_exists_leaves_induce {V : Type*} [Finite V]
    {G : SimpleGraph V} {m l : ℕ} (hV : 3 ≤ Nat.card V) (hl : 2 ≤ l) (hlm : l < m)
    (hG : G.IsRamseyGood (cliqueUnion (fun _ : Fin 2 ↦ m - 1)))
    (huv : ∃ u v : V, u ≠ v ∧ G.IsLeaf u ∧ G.IsLeaf v ∧
      (G.induce {x : V | x ≠ u ∧ x ≠ v}).IsRamseyGood (⊤ : SimpleGraph (Fin m))) :
    edgeRamseyNumber₂ G ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) =
      (Nat.card V - 1) * (m - 1) + 1 := by
  have hgood := isRamseyGood_sum_top_of_exists_leaves_induce hV hl hlm hG huv
  have heq := hgood.edgeRamseyNumber₂_eq
  rwa [chromaticNumber_toNat_sum_top hlm.le, chromaticSurplus_sum_top_of_lt (by omega) hlm] at heq

end LeafLifting

/-! ### 3. Finite Trees versus Arbitrary `K_m ⊕g K_l` (`m ≥ l ≥ 2`) -/

section TreeUnequalAndAllCliques

private lemma exists_ne_isLeaf_of_isTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Nat.card V) :
    ∃ u v : V, u ≠ v ∧ T.IsLeaf u ∧ T.IsLeaf v := by
  cases nonempty_fintype V
  classical
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  exact ⟨u, v, huv, isLeaf_iff_degree_eq_one.mpr hu, isLeaf_iff_degree_eq_one.mpr hv⟩

/-- Every finite tree `T` on at least `3` vertices is `(K_m ⊕g K_l)`-good for all `2 ≤ l < m`. -/
theorem isRamseyGood_sum_top_of_lt_of_isTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Nat.card V) {m l : ℕ} (hl : 2 ≤ l) (hlm : l < m) :
    T.IsRamseyGood ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) := by
  have hm3 : 3 ≤ m := by omega
  obtain ⟨u, v, huv, hu, hv⟩ := exists_ne_isLeaf_of_isTree hT (by omega)
  have hL_sub : ({u, v} : Set V) ⊆ T.leafSet := fun z hz ↦
    (Set.mem_insert_iff.mp hz).elim (fun h ↦ h ▸ hu)
      fun h ↦ Set.mem_singleton_iff.mp h ▸ hv
  have hind_tree : (T.induce {x : V | x ≠ u ∧ x ≠ v}).IsTree := by
    have heq : {x : V | x ≠ u ∧ x ≠ v} = ({u, v} : Set V)ᶜ := by ext x; simp [not_or]
    rw [heq]
    exact isTree_induce_compl_of_subset_leafSet hT hn hL_sub
  exact isRamseyGood_sum_top_of_exists_leaves_induce hn hl hlm
    (isRamseyGood_cliqueUnion_two_of_isTree hT hn (by omega))
    ⟨u, v, huv, hu, hv, hind_tree.isRamseyGood_completeGraph (by omega)⟩

/-- For every finite tree `T` on at least `3` vertices and all `2 ≤ l < m`,
`edgeRamseyNumber₂ T ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) =
(Nat.card V - 1) * (m - 1) + 1`. -/
theorem edgeRamseyNumber₂_sum_top_of_lt_of_isTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Nat.card V) {m l : ℕ} (hl : 2 ≤ l) (hlm : l < m) :
    edgeRamseyNumber₂ T ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) =
      (Nat.card V - 1) * (m - 1) + 1 := by
  have heq := (isRamseyGood_sum_top_of_lt_of_isTree hT hn hl hlm).edgeRamseyNumber₂_eq
  rwa [chromaticNumber_toNat_sum_top hlm.le, chromaticSurplus_sum_top_of_lt (by omega) hlm] at heq

/-- Every finite tree `T` on at least `3` vertices is `(K_m ⊕g K_l)`-good for all `2 ≤ l ≤ m`,
unifying the equal (`m = l`) and strictly unequal (`l < m`) clique cases. -/
theorem isRamseyGood_sum_top_of_isTree {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hn : 3 ≤ Nat.card V) {m l : ℕ} (hl : 2 ≤ l) (hml : l ≤ m) :
    T.IsRamseyGood ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) := by
  rcases eq_or_lt_of_le hml with rfl | hlt
  · exact isRamseyGood_sum_top_self_of_isTree hT hn hl
  · exact isRamseyGood_sum_top_of_lt_of_isTree hT hn hl hlt

/-- Unified exact Ramsey number of every finite tree `T` of order `≥ 3` against `K_m ⊕g K_l` for
all `m ≥ l ≥ 2`: `(Nat.card V - 1) * (m - 1) + if m = l then 2 else 1`. -/
theorem edgeRamseyNumber₂_sum_top_of_isTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Nat.card V) {m l : ℕ} (hl : 2 ≤ l) (hml : l ≤ m) :
    edgeRamseyNumber₂ T ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) =
      (Nat.card V - 1) * (m - 1) + if m = l then 2 else 1 := by
  split_ifs with heq
  · subst heq; exact edgeRamseyNumber₂_sum_top_self_of_isTree hT hn hl
  · exact edgeRamseyNumber₂_sum_top_of_lt_of_isTree hT hn hl (lt_of_le_of_ne hml (Ne.symm heq))

end TreeUnequalAndAllCliques

/-! ### 4. Exact Sharpness at `n = 2` (`P_2 ≃g K_2`) -/

section SharpnessAtTwo

/-- Exact Ramsey number `R(K_2, K_m ⊕g K_l) = m + l` for all `1 ≤ m` and `1 ≤ l`. -/
theorem edgeRamseyNumber₂_top_two_sum_top {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) :
    edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin 2))
      ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) = m + l := by
  set H := (⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))
  refine le_antisymm ?_ ?_
  · rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
    intro Γ
    by_cases he : ∃ u v : Fin (m + l), Γ.Adj u v
    · obtain ⟨u, v, huv⟩ := he
      refine Or.inl ⟨⟨⟨fun i ↦ if i = 0 then u else v, fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
      · fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact huv
        · exact huv.symm
        · exact (hij rfl).elim
      · fin_cases i <;> fin_cases j <;> dsimp at hij
        exacts [rfl, (Γ.ne_of_adj huv hij).elim, (Γ.ne_of_adj huv hij.symm).elim, rfl]
    · push Not at he
      have hi_univ : Γ.IsIndepSet (Set.univ : Set (Fin (m + l))) := fun u _ v _ _ ↦ he u v
      let A : Finset (Fin (m + l)) := Finset.univ.filter fun x ↦ x.1 < m
      let B : Finset (Fin (m + l)) := Finset.univ.filter fun x ↦ m ≤ x.1
      have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
        omega
      have hA_card : A.card = m := by
        let emb : Fin m ↪ Fin (m + l) := ⟨Fin.castAdd l, Fin.castAdd_injective m l⟩
        have hA_eq : A = Finset.univ.map emb := by
          ext ⟨x, hx⟩
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
            Fin.ext_iff]
          exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨⟨y, hy⟩, h⟩ ↦ by change y = x at h; omega⟩
        rw [hA_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hB_card : B.card = l := by
        let emb : Fin l ↪ Fin (m + l) :=
          { toFun := fun y ↦ ⟨m + y.1, by omega⟩
            inj' := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h ↦
              Fin.ext (by have hv := congrArg Fin.val h; exact Nat.add_left_cancel hv) }
        have hB_eq : B = Finset.univ.map emb := by
          ext ⟨x, hx⟩
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
            Fin.ext_iff]
          exact ⟨fun h ↦ ⟨⟨x - m, by omega⟩, by change m + (x - m) = x; omega⟩,
            fun ⟨⟨y, hy⟩, h⟩ ↦ by change m + y = x at h; omega⟩
        rw [hB_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact Or.inr (sum_top_isContained_compl_of_disjoint_indepSets hAB hA_card.ge hB_card.ge
        (fun x _ y _ hxy ↦ hi_univ trivial trivial hxy)
        (fun x _ y _ hxy ↦ hi_univ trivial trivial hxy))
  · have havoidG : ¬ (⊤ : SimpleGraph (Fin 2)) ⊑ (⊥ : SimpleGraph (Fin (m + l - 1))) := by
      rintro ⟨f⟩
      exact f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    have havoidH : ¬ H ⊑ (⊥ : SimpleGraph (Fin (m + l - 1)))ᶜ := by
      rintro ⟨f⟩
      have hle : Nat.card (Fin m ⊕ Fin l) ≤ Nat.card (Fin (m + l - 1)) :=
        Nat.card_le_card_of_injective f f.injective
      rw [Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.card_fin] at hle
      omega
    have hlt := lt_edgeRamseyNumber₂_of_avoid havoidG havoidH
    rw [Nat.card_fin] at hlt
    omega

/-- Exact Ramsey number `R(P_2, K_m ⊕g K_l) = m + l` for all `1 ≤ m` and `1 ≤ l`. -/
theorem edgeRamseyNumber₂_pathGraph_two_sum_top {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) :
    edgeRamseyNumber₂ (pathGraph 2) ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) =
      m + l := by
  let e : pathGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {x y} ↦ by fin_cases x <;> fin_cases y <;> decide }
  rw [edgeRamseyNumber₂_eq_of_iso e Iso.refl]
  exact edgeRamseyNumber₂_top_two_sum_top hm hl

/-- `pathGraph 2` is never `(K_m ⊕g K_l)`-good for any `2 ≤ l ≤ m` (showing the three-vertex
lower bound for trees is sharp). -/
theorem not_isRamseyGood_pathGraph_two_sum_top {m l : ℕ} (hl : 2 ≤ l) (hml : l ≤ m) :
    ¬ (pathGraph 2).IsRamseyGood ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin l))) := by
  intro hgood
  have heq := hgood.edgeRamseyNumber₂_eq
  rw [edgeRamseyNumber₂_pathGraph_two_sum_top (by omega) (by omega), Nat.card_fin,
    chromaticNumber_toNat_sum_top hml, chromaticSurplus_sum_top (by omega) hml] at heq
  split_ifs at heq <;> omega

end SharpnessAtTwo

/-! ### 5. Disjoint-Union Counterexamples and Non-Path Witness -/

section CounterexamplesAndWitness

/-- Every complete graph `K_n` with `2 ≤ n` is `K_2`-good, yet is not `(K_2 ⊕g K_2)`-good,
witnessing that being both `H₁`-good and `H₂`-good does not imply `(H₁ ⊕g H₂)`-goodness. -/
theorem isRamseyGood_top_two_and_not_sum_top_two {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).IsRamseyGood (⊤ : SimpleGraph (Fin 2)) ∧
      ¬ (⊤ : SimpleGraph (Fin n)).IsRamseyGood
        ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨connected_top.isRamseyGood_completeGraph_two, ?_⟩
  intro hgood
  exact not_isRamseyGood_top_cliqueUnion_two_two hn
    ((Iso.isRamseyGood_iff Iso.refl (cliqueUnionTwoIsoSumTop 2)).mpr hgood)

/-- Every finite tree `T` with `2 ≤ Nat.card V ≤ t` is not `t K_2`-good
(`cliqueUnion (fun _ : Fin t ↦ 2)`). -/
theorem not_isRamseyGood_cliqueUnion_two_of_le_of_isTree {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {t : ℕ} (hV : 2 ≤ Nat.card V) (hle : Nat.card V ≤ t) :
    ¬ T.IsRamseyGood (cliqueUnion (fun _ : Fin t ↦ 2)) := by
  intro hgood
  have hts := hgood.chromaticSurplus_le
  rw [chromaticSurplus_cliqueUnion_const (by omega) (by omega)] at hts
  have hVt : Nat.card V = t := le_antisymm hle hts
  have ht2 : 2 ≤ t := hVt ▸ hV
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, y, hxy⟩ := hnt
  obtain ⟨p⟩ := hT.connected.preconnected x y
  have hedge : ∃ u v : V, T.Adj u v := by
    cases p with
    | nil => exact (hxy rfl).elim
    | cons hadj _ => exact ⟨_, _, hadj⟩
  obtain ⟨u, v, huv⟩ := hedge
  have havoidT : ¬ T ⊑ (⊥ : SimpleGraph (Fin (2 * t - 1))) := by
    rintro ⟨f⟩
    exact f.toHom.map_adj huv
  have havoidM : ¬ cliqueUnion (fun _ : Fin t ↦ 2) ⊑
      (⊥ : SimpleGraph (Fin (2 * t - 1)))ᶜ := by
    rintro ⟨f⟩
    have hcard := Nat.card_le_card_of_injective f f.injective
    cases nonempty_fintype V
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.card_fin] at hcard
    omega
  have hlt := lt_edgeRamseyNumber₂_of_avoid havoidT havoidM
  have heq := hgood.edgeRamseyNumber₂_eq
  rw [Nat.card_fin] at hlt
  rw [chromaticNumber_toNat_cliqueUnion_const (by omega),
    chromaticSurplus_cliqueUnion_const (by omega) (by omega)] at heq
  omega

/-- Concrete non-path evaluation `R(K_{1,3}, K_4 ⊕g K_2) = 10` on `clawGraph 3`. -/
theorem edgeRamseyNumber₂_clawGraph_three_sum_top_four_two :
    edgeRamseyNumber₂ (clawGraph 3)
      ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 2))) = 10 := by
  have hcard : Nat.card (Option (Fin 3)) = 4 := by rw [Nat.card_eq_fintype_card]; decide
  rw [edgeRamseyNumber₂_sum_top_of_lt_of_isTree (isTree_clawGraph 3) (by omega) (by decide)
    (by decide), hcard]

/-- The claw graph `clawGraph 3` is `(K_4 ⊕g K_2)`-good. -/
theorem isRamseyGood_clawGraph_three_sum_top_four_two :
    (clawGraph 3).IsRamseyGood ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 2))) :=
  isRamseyGood_sum_top_of_lt_of_isTree (isTree_clawGraph 3)
    (by rw [Nat.card_eq_fintype_card]; decide) (by decide) (by decide)

end CounterexamplesAndWitness

end Papers.arxiv_2201_04884
