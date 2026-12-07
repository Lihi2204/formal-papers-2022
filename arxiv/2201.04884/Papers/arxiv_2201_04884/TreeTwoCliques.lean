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

public import PaperLib.Combinatorics.Ramsey.BurrGoodness
public import Papers.arxiv_2201_04884.TreeOperations

import PaperLib.Combinatorics.GirthRamseyTheory.ForestRamsey
import PaperLib.Combinatorics.Ramsey.StahlMatching

/-!
# Ramsey Goodness of Trees versus Two Identical Complete Graphs

This module proves that every finite tree $T$ of order $n \ge 3$ is $2 K_m$-good for every
$m \ge 2$, establishing the exact off-diagonal Ramsey formula
$$R(T, 2 K_m) = (n - 1)(m - 1) + 2$$
and confirming the conjecture of Sudarsana, Adiwijaya, and Musdalifah (2010), formalizing
Section 1 (Theorem 1.1 and Theorem 1.2) and Section 2.1 of Sinan Hu and Yuejian Peng,
*The Ramsey Number for a Forest versus Disjoint Union of Complete Graphs* (`arXiv:2201.04884v1`).

## Main declarations

- **Surgery preservation of the $2 K_m$ Ramsey upper bound**:
  - `edgeRamseyNumber₂_cliqueUnion_two_le_of_isStretchedAt`: Stretching a tree $T_1$
    at a leaf preserves the upper bound $R(T, 2 K_m) \le (n - 1)(m - 1) + 2$ assuming the
    corresponding $(m - 1)$-bound holds for all $n$-vertex trees.
  - `edgeRamseyNumber₂_cliqueUnion_two_le_of_isExpandedAt`: Expanding a tree $T_1$
    at a vertex preserves the upper bound $R(T, 2 K_m) \le (n - 1)(m - 1) + 2$ assuming the
    corresponding $(m - 1)$-bound holds for all $n$-vertex trees.
- **Path base family ($R(P_n, 2 K_m)$)**:
  - `edgeRamseyNumber₂_pathGraph_cliqueUnion_two`,
    `isRamseyGood_pathGraph_cliqueUnion_two`: exact formula and $2 K_m$-goodness for
    all paths `pathGraph n` with $n \ge 3$ and $m \ge 2$.
- **All finite trees ($R(T, 2 K_m)$ and $R(T, K_m \oplus K_m)$)**:
  - `edgeRamseyNumber₂_cliqueUnion_two_of_isTree`,
    `isRamseyGood_cliqueUnion_two_of_isTree`: exact Ramsey number and $2 K_m$-goodness
    for all finite trees of order $n \ge 3$ and $m \ge 2$.
  - `edgeRamseyNumber₂_sum_top_self_of_isTree`,
    `isRamseyGood_sum_top_self_of_isTree`: transport to the binary disjoint sum
    `(⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin m))`.
- **Concrete non-path witnesses**:
  - `edgeRamseyNumber₂_clawGraph_three_cliqueUnion_two_three`,
    `isRamseyGood_clawGraph_three_cliqueUnion_two_three`: $R(K_{1,3}, 2 K_3) = 8$ and
    $2 K_3$-goodness of the claw graph `clawGraph 3`.

## Source correspondence

Corresponds to `HSNPYJ.tex` (`arXiv:2201.04884v1`):
- Theorem 1.1 (`\label{Burr}`, lines 131–136): recalled from
  `PaperLib.Combinatorics.Ramsey.BurrGoodness` as
  `burr_le_edgeRamseyNumber₂` and `IsRamseyGood`.
- Theorem 1.2 (`\label{Tn}`, lines 156–158 and proof on lines 416–424):
  `edgeRamseyNumber₂_cliqueUnion_two_of_isTree`,
  `isRamseyGood_cliqueUnion_two_of_isTree`,
  `edgeRamseyNumber₂_sum_top_self_of_isTree`,
  `isRamseyGood_sum_top_self_of_isTree`.
- Lemma 2.1 (`\label{1}`, lines 212–277):
  `edgeRamseyNumber₂_cliqueUnion_two_le_of_isStretchedAt`.
- Lemma 2.2 (`\label{2}`, lines 279–389):
  `edgeRamseyNumber₂_cliqueUnion_two_le_of_isExpandedAt`.
- Lemma 2.3 (`\label{Pn}`, lines 393–413):
  `edgeRamseyNumber₂_pathGraph_cliqueUnion_two`,
  `isRamseyGood_pathGraph_cliqueUnion_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2201_04884

open SimpleGraph

/-- Connected Ramsey goodness in the sense of Burr (`SimpleGraph.IsRamseyGood`). -/
abbrev IsRamseyGood {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  SimpleGraph.IsRamseyGood G H

/-- **Theorem 1.1 (`\label{Burr}`, Burr 1981).** For every finite connected graph `G` on `V` and
finite graph `H` on `W` with `H.chromaticSurplus ≤ Nat.card V`,
`(Nat.card V - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus ≤ edgeRamseyNumber₂ G H`. -/
theorem burr_le_edgeRamseyNumber₂ {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (hv : H.chromaticSurplus ≤ Nat.card V) :
    (Nat.card V - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus ≤
      edgeRamseyNumber₂ G H :=
  hG.burr_le_edgeRamseyNumber₂ hv

/-! ### 1. Private Helpers: Split Copies and Induced Complementary Cliques -/

section Helpers

private lemma isContained_of_split_copy {V U : Type*} {G : SimpleGraph V} {Γ : SimpleGraph U}
    (L : Set V) (ψ : Copy (G.induce Lᶜ) Γ) (g : L → U) (hg_inj : Function.Injective g)
    (hdisj : ∀ (x : L) (y : (Lᶜ : Set V)), g x ≠ ψ y)
    (hadj_LL : ∀ x y : L, G.Adj x.1 y.1 → Γ.Adj (g x) (g y))
    (hadj_LR : ∀ (x : L) (y : (Lᶜ : Set V)), G.Adj x.1 y.1 → Γ.Adj (g x) (ψ y)) :
    G ⊑ Γ := by
  classical
  let f : V → U := fun v ↦ if hv : v ∈ L then g ⟨v, hv⟩ else ψ ⟨v, hv⟩
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
    · simp only [f, hu, hv, ↓reduceDIte] at huv
      exact congrArg Subtype.val (hg_inj huv)
    · simp only [f, hu, hv, ↓reduceDIte] at huv
      exact (hdisj ⟨u, hu⟩ ⟨v, hv⟩ huv).elim
    · simp only [f, hu, hv, ↓reduceDIte] at huv
      exact (hdisj ⟨v, hv⟩ ⟨u, hu⟩ huv.symm).elim
    · simp only [f, hu, hv, ↓reduceDIte] at huv
      exact congrArg Subtype.val (ψ.injective huv)
  refine ⟨⟨⟨f, fun {u v} hadj ↦ ?_⟩, hf_inj⟩⟩
  by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
  · simp only [f, hu, hv, ↓reduceDIte]
    exact hadj_LL ⟨u, hu⟩ ⟨v, hv⟩ hadj
  · simp only [f, hu, hv, ↓reduceDIte]
    exact hadj_LR ⟨u, hu⟩ ⟨v, hv⟩ hadj
  · simp only [f, hu, hv, ↓reduceDIte]
    exact (hadj_LR ⟨v, hv⟩ ⟨u, hu⟩ hadj.symm).symm
  · simp only [f, hu, hv, ↓reduceDIte]
    exact ψ.toHom.map_adj hadj

private lemma cliqueUnion_two_isContained_compl_of_disjoint_indepSets {U : Type*}
    {Γ : SimpleGraph U} {k : ℕ} {A B : Finset U} (hAB : Disjoint A B) (hA : A.card = k)
    (hB : B.card = k) (hAi : Γ.IsIndepSet (A : Set U)) (hBi : Γ.IsIndepSet (B : Set U)) :
    cliqueUnion (fun _ : Fin 2 ↦ k) ⊑ Γᶜ := by
  classical
  let eA : Fin k ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  let eB : Fin k ≃ B := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
  let g : (Σ _ : Fin 2, Fin k) → U
    | ⟨0, i⟩ => (eA i).1
    | ⟨1, i⟩ => (eB i).1
  have hg_inj : Function.Injective g := by
    rintro ⟨r, i⟩ ⟨s, j⟩ heq
    fin_cases r <;> fin_cases s <;> dsimp [g] at heq
    · exact congrArg (Sigma.mk 0) (eA.injective (Subtype.ext heq))
    · exact (Finset.disjoint_left.mp hAB (eA i).2 (heq ▸ (eB j).2)).elim
    · exact (Finset.disjoint_left.mp hAB (eA j).2 (heq ▸ (eB i).2)).elim
    · exact congrArg (Sigma.mk 1) (eB.injective (Subtype.ext heq))
  refine ⟨⟨⟨g, fun {u v} huv ↦ ?_⟩, hg_inj⟩⟩
  rcases u with ⟨r, i⟩; rcases v with ⟨s, j⟩
  obtain ⟨hne, hrs⟩ := cliqueUnion_adj.mp huv
  dsimp at hrs
  subst hrs
  have hij : i ≠ j := fun h ↦ hne (congrArg (Sigma.mk r) h)
  rw [compl_adj]
  refine ⟨hg_inj.ne hne, ?_⟩
  fin_cases r
  · exact hAi (eA i).2 (eA j).2 (Subtype.coe_ne_coe.mpr (eA.injective.ne hij))
  · exact hBi (eB i).2 (eB j).2 (Subtype.coe_ne_coe.mpr (eB.injective.ne hij))

private lemma exists_disjoint_indepSets_of_cliqueUnion_two_compl {U : Type*}
    {Γ : SimpleGraph U} {k : ℕ} (h : cliqueUnion (fun _ : Fin 2 ↦ k) ⊑ Γᶜ) :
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

private lemma notMem_insert_of_ne {U : Type*} [DecidableEq U] {x a : U} {s : Finset U}
    (hxa : x ≠ a) (hxs : x ∉ s) : x ∉ insert a s :=
  fun hm ↦ (Finset.mem_insert.mp hm).elim hxa hxs

private lemma isIndepSet_insert_of_forall_not_adj {U : Type*} [DecidableEq U]
    {Γ : SimpleGraph U} {X : Finset U} {x : U} (hX : Γ.IsIndepSet (X : Set U))
    (hx : ∀ w ∈ X, ¬ Γ.Adj x w) : Γ.IsIndepSet ((insert x X : Finset U) : Set U) := by
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_insert] at ha hb
  rcases ha with rfl | haX <;> rcases hb with rfl | hbX
  · exact (hab rfl).elim
  · exact hx b hbX
  · exact fun hadj ↦ hx a haX hadj.symm
  · exact hX haX hbX hab

private lemma exists_adj_of_indepSet_of_blue_clique {U : Type*}
    {Γ : SimpleGraph U} {m : ℕ} (hm : 1 ≤ m)
    (hno : ¬ cliqueUnion (fun _ : Fin 2 ↦ m) ⊑ Γᶜ)
    {X Y : Finset U} (hXcard : X.card = m - 1) (hYcard : Y.card = m)
    (hXi : Γ.IsIndepSet (X : Set U)) (hYi : Γ.IsIndepSet (Y : Set U))
    (hXY : Disjoint X Y) {x : U} (hxX : x ∉ X) (hxY : x ∉ Y) :
    ∃ w ∈ X, Γ.Adj x w := by
  classical
  by_contra! hall
  have hcard : (insert x X).card = m := by rw [Finset.card_insert_of_notMem hxX, hXcard]; omega
  have hdisj : Disjoint (insert x X) Y := Finset.disjoint_insert_left.mpr ⟨hxY, hXY⟩
  exact hno (cliqueUnion_two_isContained_compl_of_disjoint_indepSets hdisj hcard hYcard
    (isIndepSet_insert_of_forall_not_adj hXi hall) hYi)

private lemma exists_copy_mem_or_indepSet_of_tree_completeGraph {U W : Type*} [Finite U]
    [Finite W] {Γ : SimpleGraph U} (S : Finset U) {T : SimpleGraph W}
    (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) (hcard : (Nat.card W - 1) * (k - 1) + 1 ≤ S.card) :
    (∃ f : Copy T Γ, ∀ w : W, f w ∈ S) ∨
      ∃ C : Finset U, C ⊆ S ∧ C.card = k ∧ Γ.IsIndepSet (C : Set U) := by
  have hR : edgeRamseyNumber₂ T (⊤ : SimpleGraph (Fin k)) ≤ Nat.card (S : Set U) := by
    rw [hT.edgeRamseyNumber₂_completeGraph hk, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact hcard
  rcases isContained_or_exists_isNIndepSet_of_edgeRamseyNumber₂_le (G := Γ.induce (S : Set U)) hR
    with ⟨⟨f⟩⟩ | ⟨s, hs⟩
  · exact Or.inl ⟨(Copy.induce Γ (S : Set U)).comp f, fun w ↦ (f w).2⟩
  · refine Or.inr ⟨s.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    · rw [Finset.card_map, hs.card_eq]
    · intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
      exact hs.isIndepSet hx' hy' (Subtype.coe_ne_coe.mp hxy)

private lemma exists_copy_mem_or_disjoint_indepSets_of_cliqueUnion_two {U W : Type*} [Finite U]
    [Finite W] {Γ : SimpleGraph U} (S : Finset U) {G : SimpleGraph W} {k : ℕ}
    (hR : edgeRamseyNumber₂ G (cliqueUnion (fun _ : Fin 2 ↦ k)) ≤ S.card) :
    (∃ f : Copy G Γ, ∀ w : W, f w ∈ S) ∨
      ∃ A B : Finset U, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A.card = k ∧ B.card = k ∧
        Γ.IsIndepSet (A : Set U) ∧ Γ.IsIndepSet (B : Set U) := by
  classical
  have hR' : edgeRamseyNumber₂ G (cliqueUnion (fun _ : Fin 2 ↦ k)) ≤ Nat.card (S : Set U) := by
    rwa [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rcases isContained_or_compl_of_edgeRamseyNumber₂_le (G := Γ.induce (S : Set U)) hR'
    with ⟨⟨f⟩⟩ | hc
  · exact Or.inl ⟨(Copy.induce Γ (S : Set U)).comp f, fun w ↦ (f w).2⟩
  · obtain ⟨A₀, B₀, hAB₀, hA₀, hB₀, hA₀i, hB₀i⟩ :=
      exists_disjoint_indepSets_of_cliqueUnion_two_compl hc
    let emb : (S : Set U) ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
    refine Or.inr ⟨A₀.map emb, B₀.map emb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx; exact y.2
    · intro x hx; obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx; exact y.2
    · refine Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxA
      obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hxB
      exact Finset.disjoint_left.mp hAB₀ ha (emb.injective hab ▸ hb)
    · rw [Finset.card_map, hA₀]
    · rw [Finset.card_map, hB₀]
    · intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
      exact hA₀i hx' hy' (Subtype.coe_ne_coe.mp hxy)
    · intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
      exact hB₀i hx' hy' (Subtype.coe_ne_coe.mp hxy)

private lemma card_image_copy {A B : Type*} [Fintype A] [DecidableEq B]
    {F : SimpleGraph A} {G : SimpleGraph B} (φ : Copy F G) :
    (Finset.univ.image fun x : A ↦ φ x).card = Fintype.card A := by
  have hinj : Function.Injective (fun x : A ↦ φ x) := fun _ _ h ↦ φ.injective h
  rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]

private lemma not_adj_relocateLeaf_copy_outside {V U : Type*}
    {T₁ : SimpleGraph V} {Γ : SimpleGraph U} {x₀ b : V} (hx₀b : x₀ ≠ b)
    (hnot : ¬ relocateLeaf T₁ x₀ b ⊑ Γ) (φ : Copy (T₁.induce {x : V | x ≠ b}) Γ)
    {w : U} (hw : ∀ z : {x : V | x ≠ b}, φ z ≠ w) :
    ¬ Γ.Adj (φ ⟨x₀, hx₀b⟩) w := by
  intro hadj
  refine hnot (isContained_of_split_copy {b}
    (ψ := { toHom := ⟨fun z ↦ φ ⟨z.1, z.2⟩,
              fun {a₁ a₂} h ↦ φ.toHom.map_adj ((relocateLeaf_adj_of_ne a₁.2 a₂.2).mp h)⟩
            injective' := fun z₁ z₂ h ↦ by
              have hval : z₁.1 = z₂.1 :=
                congrArg (Subtype.val : {x : V | x ≠ b} → V) (φ.injective h)
              exact Subtype.ext hval })
    (g := fun _ ↦ w)
    (hg_inj := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ _ ↦ Subtype.ext (hz₁.trans hz₂.symm))
    (hdisj := fun _ z h ↦ hw ⟨z.1, z.2⟩ h.symm)
    (hadj_LL := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ h ↦
      ((relocateLeaf T₁ x₀ b).ne_of_adj h (hz₁.trans hz₂.symm)).elim)
    (hadj_LR := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ h ↦ by
      change (relocateLeaf T₁ x₀ b).Adj z₁ z₂ at h
      rw [Set.mem_singleton_iff.mp hz₁] at h
      have hz₂_eq : z₂ = x₀ := (relocateLeaf_adj_left hx₀b).mp h
      subst hz₂_eq
      exact hadj.symm))

end Helpers

/-! ### 2. Stretching Preservation of the `2 K_m` Upper Bound -/

section StretchPreservation

/-- If every tree of order `n` (`3 ≤ n`, `2 ≤ m`) satisfies
`R(T, 2 K_{m-1}) ≤ (n - 1) * (m - 2) + 2` and `T₂` is obtained by Stretching `T₁` (`Nat.card V = n`)
at a leaf `a`, then `R(T₁, 2 K_m) ≤ (n - 1) * (m - 1) + 2` implies
`R(T₂, 2 K_m) ≤ (n - 1) * (m - 1) + 2`. -/
theorem edgeRamseyNumber₂_cliqueUnion_two_le_of_isStretchedAt {V V' : Type*} [Finite V]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph V'} {a : V} {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hcard : Nat.card V = n)
    (hprev : ∀ T : SimpleGraph V', T.IsTree →
      edgeRamseyNumber₂ T (cliqueUnion (fun _ : Fin 2 ↦ m - 1)) ≤ (n - 1) * (m - 2) + 2)
    (hstretch : IsStretchedAt T₁ a T₂)
    (hT₁ : edgeRamseyNumber₂ T₁ (cliqueUnion (fun _ : Fin 2 ↦ m)) ≤ (n - 1) * (m - 1) + 2) :
    edgeRamseyNumber₂ T₂ (cliqueUnion (fun _ : Fin 2 ↦ m)) ≤ (n - 1) * (m - 1) + 2 := by
  by_cases hpath : Nonempty (T₁ ≃g pathGraph n)
  · obtain ⟨e₁⟩ := hpath
    obtain ⟨e₂⟩ := IsStretched.nonempty_iso_pathGraph (isStretched_iff.mpr ⟨a, hstretch⟩) ⟨e₁⟩
    rwa [edgeRamseyNumber₂_eq_of_iso (e₂.trans e₁.symm) Iso.refl]
  · rcases eq_or_lt_of_le hn with rfl | hn4
    · exfalso
      have h3l :=
        three_le_ncard_leafSet_of_not_iso_pathGraph hstretch.isTree_left (hcard ▸ hpath)
      obtain ⟨r, hr⟩ := hstretch.isTree_left.connected.exists_isNonLeaf (by omega)
      have hsub : T₁.leafSet ⊆ ({r}ᶜ : Set V) := fun z hz hzr ↦ hr.not_isLeaf (hzr ▸ hz)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_compl, Set.ncard_singleton, hcard] at hle
      omega
    · cases nonempty_fintype V
      classical
      obtain ⟨_, hT₁_tree, ha_leaf, b, hba, hb_leaf, ⟨e₂⟩⟩ := isStretchedAt_iff.mp hstretch
      have hab : a ≠ b := hba.symm
      let T' := relocateLeaf T₁ a b
      have hT'_tree : T'.IsTree := isTree_relocateLeaf hT₁_tree hab hb_leaf
      rw [edgeRamseyNumber₂_eq_of_iso e₂ Iso.refl]
      obtain ⟨c, hca, hcb, hc_leaf, hc_rel⟩ :=
        exists_third_leaf_of_not_iso_pathGraph hT₁_tree (hcard ▸ hpath) hb_leaf hab
      obtain ⟨u, hau, hu_uniq⟩ := ha_leaf
      obtain ⟨v, hcv, hv_uniq⟩ := hc_leaf
      have hcard3 : 3 ≤ Nat.card V := by omega
      have hu_nl : T₁.IsNonLeaf u := hT₁_tree.connected.isNonLeaf_of_adj_isLeaf hcard3 hau.symm
        ⟨u, hau, hu_uniq⟩
      have hv_nl : T₁.IsNonLeaf v := hT₁_tree.connected.isNonLeaf_of_adj_isLeaf hcard3 hcv.symm
        ⟨v, hcv, hv_uniq⟩
      have hua : u ≠ a := fun h ↦ hu_nl.not_isLeaf (h ▸ ⟨u, hau, hu_uniq⟩)
      have hub : u ≠ b := fun h ↦ hu_nl.not_isLeaf (h ▸ hb_leaf)
      have huc : u ≠ c := fun h ↦ hu_nl.not_isLeaf (h ▸ ⟨v, hcv, hv_uniq⟩)
      have hva : v ≠ a := fun h ↦ hv_nl.not_isLeaf (h ▸ ⟨u, hau, hu_uniq⟩)
      have hvb : v ≠ b := fun h ↦ hv_nl.not_isLeaf (h ▸ hb_leaf)
      have hvc : v ≠ c := fun h ↦ hv_nl.not_isLeaf (h ▸ ⟨v, hcv, hv_uniq⟩)
      let N := (n - 1) * (m - 1) + 2
      rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
      intro Γ
      by_contra hcontra
      rw [not_or] at hcontra
      obtain ⟨hnoT', hno2Km⟩ := hcontra
      have hcopy₁ : T₁ ⊑ Γ :=
        (edgeRamseyNumber₂_le_iff_forall_isContained_or_compl.mp hT₁ Γ).resolve_right hno2Km
      obtain ⟨φ₀⟩ := hcopy₁
      let φ : Copy (T₁.induce {x : V | x ≠ b}) Γ := φ₀.comp (Copy.induce T₁ {x : V | x ≠ b})
      let S₀ : Finset (Fin N) := Finset.univ.image fun x ↦ φ x
      have hS₀_card : S₀.card = n - 1 := by
        have hsub_card : Fintype.card {x : V | x ≠ b} = n - 1 := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
            show {x : V | x ≠ b} = {b}ᶜ from rfl, Set.ncard_compl, Set.ncard_singleton, hcard]
        rw [card_image_copy φ, hsub_card]
      have hS₀c_card : (S₀ᶜ : Finset (Fin N)).card = (n - 1) * (m - 2) + 2 := by
        rw [Finset.card_compl, Fintype.card_fin, hS₀_card]
        have hmul : (n - 1) * (m - 1) = (n - 1) * (m - 2) + (n - 1) := by
          have : m - 1 = (m - 2) + 1 := by omega
          rw [this, mul_add, mul_one]
        omega
      have hR_prev : edgeRamseyNumber₂ T' (cliqueUnion (fun _ : Fin 2 ↦ m - 1)) ≤
          (S₀ᶜ : Finset (Fin N)).card := by
        rw [hS₀c_card, ← edgeRamseyNumber₂_eq_of_iso e₂ Iso.refl]
        exact hprev T₂ (e₂.isTree_iff.mpr hT'_tree)
      obtain ⟨A, B, hAS₀, hBS₀, hAB, hAcard, hBcard, hAi, hBi⟩ :=
        (exists_copy_mem_or_disjoint_indepSets_of_cliqueUnion_two S₀ᶜ hR_prev).resolve_left
          fun ⟨f, _⟩ ↦ hnoT' ⟨f⟩
      let φa : Fin N := φ ⟨a, hab⟩
      let φc : Fin N := φ ⟨c, hcb⟩
      have hφa_mem : φa ∈ S₀ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hφc_mem : φc ∈ S₀ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hφac : φa ≠ φc := fun h ↦ hca (congrArg Subtype.val (φ.injective h)).symm
      have hblue_A : Γ.IsIndepSet ((insert φa A : Finset (Fin N)) : Set (Fin N)) :=
        isIndepSet_insert_of_forall_not_adj hAi fun w hw ↦
          not_adj_relocateLeaf_copy_outside hab hnoT' φ fun z hzw ↦
            Finset.mem_compl.mp (hAS₀ hw) (hzw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ z))
      have hblue_B : Γ.IsIndepSet ((insert φa B : Finset (Fin N)) : Set (Fin N)) :=
        isIndepSet_insert_of_forall_not_adj hBi fun w hw ↦
          not_adj_relocateLeaf_copy_outside hab hnoT' φ fun z hzw ↦
            Finset.mem_compl.mp (hBS₀ hw) (hzw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ z))
      have hφa_notA : φa ∉ A := fun h ↦ Finset.mem_compl.mp (hAS₀ h) hφa_mem
      have hφa_notB : φa ∉ B := fun h ↦ Finset.mem_compl.mp (hBS₀ h) hφa_mem
      have hcard_insA : (insert φa A).card = m := by
        rw [Finset.card_insert_of_notMem hφa_notA, hAcard]; omega
      have hcard_insB : (insert φa B).card = m := by
        rw [Finset.card_insert_of_notMem hφa_notB, hBcard]; omega
      let Fset : Finset (Fin N) := insert φc (S₀ᶜ \ (A ∪ B))
      have hFset_card : Fset.card = (n - 3) * (m - 2) + 1 := by
        have hφc_not : φc ∉ S₀ᶜ \ (A ∪ B) := fun h ↦
          Finset.mem_compl.mp (Finset.mem_sdiff.mp h).1 hφc_mem
        have hAB_sub : A ∪ B ⊆ S₀ᶜ := Finset.union_subset hAS₀ hBS₀
        rw [Finset.card_insert_of_notMem hφc_not, Finset.card_sdiff_of_subset hAB_sub,
          Finset.card_union_of_disjoint hAB, hS₀c_card, hAcard, hBcard]
        have h1 : (n - 1) * (m - 2) + 2 - ((m - 1) + (m - 1)) = (n - 3) * (m - 2) := by
          have hn_eq : n - 1 = (n - 3) + 2 := by omega
          have hm_eq : m - 1 = (m - 2) + 1 := by omega
          rw [hn_eq, hm_eq, add_mul]; ring_nf; omega
        omega
      let Lbc : Set V := {b, c}
      have hLbc_sub : Lbc ⊆ T'.leafSet := fun z hz ↦
        (Set.mem_insert_iff.mp hz).elim (fun h ↦ h ▸ isLeaf_relocateLeaf_self T₁ hab)
          fun h ↦ Set.mem_singleton_iff.mp h ▸ hc_rel
      have hT''_tree : (T'.induce Lbcᶜ).IsTree :=
        isTree_induce_compl_of_subset_leafSet hT'_tree hcard3 hLbc_sub
      have hT''_card : Nat.card (Lbcᶜ : Set V) = n - 2 := by
        rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_pair hcb.symm, hcard]
      have hF_bound : (Nat.card (Lbcᶜ : Set V) - 1) * (m - 1 - 1) + 1 ≤ Fset.card := by
        have h1 : n - 2 - 1 = n - 3 := by omega
        have h2 : m - 1 - 1 = m - 2 := by omega
        rw [hT''_card, hFset_card, h1, h2]
      rcases exists_copy_mem_or_indepSet_of_tree_completeGraph (Γ := Γ) Fset hT''_tree
          (k := m - 1) (by omega) hF_bound
        with ⟨ψ, hψ_mem⟩ | ⟨C, hCF, hCcard, hCi⟩
      · have ha_compl : a ∈ Lbcᶜ := by simp [Lbc, hab, hca.symm]
        have hv_compl : v ∈ Lbcᶜ := by simp [Lbc, hvb, hvc]
        let a' := ψ ⟨a, ha_compl⟩
        let v' := ψ ⟨v, hv_compl⟩
        have hF_disj_A : Disjoint Fset A := by
          refine Finset.disjoint_insert_left.mpr ⟨fun h ↦ Finset.mem_compl.mp (hAS₀ h) hφc_mem, ?_⟩
          exact Finset.disjoint_left.mpr fun x hx hxA ↦
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left B hxA)
        have hF_disj_B : Disjoint Fset B := by
          refine Finset.disjoint_insert_left.mpr ⟨fun h ↦ Finset.mem_compl.mp (hBS₀ h) hφc_mem, ?_⟩
          exact Finset.disjoint_left.mpr fun x hx hxB ↦
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right A hxB)
        have hφa_notF : φa ∉ Fset := by
          simp only [Fset, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_compl, not_or]
          exact ⟨hφac, fun h ↦ h.1 hφa_mem⟩
        obtain ⟨xA', hxA'A, hadj_v'⟩ := exists_adj_of_indepSet_of_blue_clique (by omega) hno2Km
          hAcard hcard_insB hAi hblue_B
          (Finset.disjoint_insert_right.mpr ⟨hφa_notA, hAB⟩)
          (Finset.disjoint_left.mp hF_disj_A (hψ_mem ⟨v, hv_compl⟩))
          (notMem_insert_of_ne (fun h ↦ hφa_notF (h ▸ hψ_mem ⟨v, hv_compl⟩))
            (Finset.disjoint_left.mp hF_disj_B (hψ_mem ⟨v, hv_compl⟩)))
        obtain ⟨xB', hxB'B, hadj_a'⟩ := exists_adj_of_indepSet_of_blue_clique (by omega) hno2Km
          hBcard hcard_insA hBi hblue_A
          (Finset.disjoint_insert_right.mpr ⟨hφa_notB, hAB.symm⟩)
          (Finset.disjoint_left.mp hF_disj_B (hψ_mem ⟨a, ha_compl⟩))
          (notMem_insert_of_ne (fun h ↦ hφa_notF (h ▸ hψ_mem ⟨a, ha_compl⟩))
            (Finset.disjoint_left.mp hF_disj_A (hψ_mem ⟨a, ha_compl⟩)))
        let g : Lbc → Fin N := fun z ↦ if z.1 = b then xB' else xA'
        have hg_inj : Function.Injective g := by
          rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
          rcases Set.mem_insert_iff.mp hz₁ with rfl | hz₁c <;>
            rcases Set.mem_insert_iff.mp hz₂ with rfl | hz₂c
          · rfl
          · obtain rfl : z₂ = c := Set.mem_singleton_iff.mp hz₂c
            simp only [g, ↓reduceIte, hcb] at heq
            exact (Finset.disjoint_left.mp hAB hxA'A (heq.symm ▸ hxB'B)).elim
          · obtain rfl : z₁ = c := Set.mem_singleton_iff.mp hz₁c
            simp only [g, ↓reduceIte, hcb] at heq
            exact (Finset.disjoint_left.mp hAB hxA'A (heq ▸ hxB'B)).elim
          · exact Subtype.ext ((Set.mem_singleton_iff.mp hz₁c).trans
              (Set.mem_singleton_iff.mp hz₂c).symm)
        refine hnoT' (isContained_of_split_copy Lbc ψ g hg_inj ?_ ?_ ?_)
        · rintro ⟨z, hz⟩ y heq
          by_cases hzb : z = b
          · simp only [g, hzb, ↓reduceIte] at heq
            exact Finset.disjoint_left.mp hF_disj_B (heq ▸ hψ_mem y) hxB'B
          · simp only [g, hzb, ↓reduceIte] at heq
            exact Finset.disjoint_left.mp hF_disj_A (heq ▸ hψ_mem y) hxA'A
        · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hadj
          exact (isTree_not_adj_of_isLeaf hT'_tree hcard3
            (hLbc_sub hz₁) (hLbc_sub hz₂) hadj).elim
        · rintro ⟨z, hz⟩ ⟨y, hy⟩ hadj
          rcases Set.mem_insert_iff.mp hz with rfl | hzc
          · have hya : y = a := (relocateLeaf_adj_left hab).mp hadj
            subst hya
            simp only [g, ↓reduceIte]
            exact hadj_a'.symm
          · obtain rfl : z = c := Set.mem_singleton_iff.mp hzc
            have hyb : y ≠ b := fun h ↦ hy (Set.mem_insert b _ |> fun hm ↦ h ▸ hm)
            have hyv : y = v := hv_uniq y ((relocateLeaf_adj_of_ne hcb hyb).mp hadj)
            subst hyv
            simp only [g, hcb, ↓reduceIte]
            exact hadj_v'.symm
      · let φu := φ ⟨u, hub⟩
        let φv := φ ⟨v, hvb⟩
        have hφu_mem : φu ∈ S₀ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hφv_mem : φv ∈ S₀ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hφua : φu ≠ φa := fun h ↦ hua (congrArg Subtype.val (φ.injective h))
        have hφva : φv ≠ φa := fun h ↦ hva (congrArg Subtype.val (φ.injective h))
        obtain ⟨xA, hxAA, hadj_u⟩ := exists_adj_of_indepSet_of_blue_clique (by omega) hno2Km
          hAcard hcard_insB hAi hblue_B
          (Finset.disjoint_insert_right.mpr ⟨hφa_notA, hAB⟩)
          (fun h ↦ Finset.mem_compl.mp (hAS₀ h) hφu_mem)
          (notMem_insert_of_ne hφua fun h ↦ Finset.mem_compl.mp (hBS₀ h) hφu_mem)
        obtain ⟨xB, hxBB, hadj_v⟩ := exists_adj_of_indepSet_of_blue_clique (by omega) hno2Km
          hBcard hcard_insA hBi hblue_A
          (Finset.disjoint_insert_right.mpr ⟨hφa_notB, hAB.symm⟩)
          (fun h ↦ Finset.mem_compl.mp (hBS₀ h) hφv_mem)
          (notMem_insert_of_ne hφva fun h ↦ Finset.mem_compl.mp (hAS₀ h) hφv_mem)
        have hC_disj_insB : Disjoint C (insert φa B) := by
          refine Finset.disjoint_insert_right.mpr
            ⟨fun h ↦ ?_, Finset.disjoint_left.mpr fun x hxC hxB ↦ ?_⟩
          · rcases Finset.mem_insert.mp (hCF h) with heq | hmem
            · exact hφac heq
            · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hmem).1 hφa_mem
          · rcases Finset.mem_insert.mp (hCF hxC) with rfl | hmem
            · exact Finset.mem_compl.mp (hBS₀ hxB) hφc_mem
            · exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right A hxB)
        have hxA_notC : xA ∉ C := fun hxAC ↦ by
          rcases Finset.mem_insert.mp (hCF hxAC) with rfl | hmem
          · exact Finset.mem_compl.mp (hAS₀ hxAA) hφc_mem
          · exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_left B hxAA)
        obtain ⟨xC, hxCC, hadj_xAxC⟩ := exists_adj_of_indepSet_of_blue_clique (by omega) hno2Km
          hCcard hcard_insB hCi hblue_B hC_disj_insB hxA_notC
          (notMem_insert_of_ne (fun h ↦ hφa_notA (h ▸ hxAA))
            (Finset.disjoint_left.mp hAB hxAA))
        let Labc : Set V := {a, b, c}
        let ψ₂ : Copy (T'.induce Labcᶜ) Γ :=
          { toHom := ⟨fun z ↦ φ ⟨z.1, fun hzb ↦ z.2 (Or.inr (Or.inl hzb))⟩,
              fun {z₁ z₂} hadj ↦ φ.toHom.map_adj
                ((relocateLeaf_adj_of_ne
                  (fun h ↦ z₁.2 (Or.inr (Or.inl h)))
                  (fun h ↦ z₂.2 (Or.inr (Or.inl h)))).mp hadj)⟩
            injective' := fun z₁ z₂ h ↦ by
              have hval : z₁.1 = z₂.1 :=
                congrArg (Subtype.val : {x : V | x ≠ b} → V) (φ.injective h)
              exact Subtype.ext hval }
        let g₂ : Labc → Fin N := fun z ↦ if z.1 = a then xA else if z.1 = b then xC else xB
        have hxC_ne_A : xC ≠ xA := fun h ↦ hxA_notC (h ▸ hxCC)
        have hxC_ne_B : xC ≠ xB := fun h ↦
          Finset.disjoint_left.mp hC_disj_insB hxCC (Finset.mem_insert_of_mem (h ▸ hxBB))
        have hxA_ne_B : xA ≠ xB := fun heq ↦
          Finset.disjoint_left.mp hAB hxAA (heq ▸ hxBB)
        have hg₂_inj : Function.Injective g₂ := by
          rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
          have hmem : ∀ {w : V}, w ∈ Labc → w = a ∨ w = b ∨ w = c := fun h ↦ by
            simpa [Labc] using h
          rcases hmem hz₁ with rfl | rfl | rfl <;> rcases hmem hz₂ with rfl | rfl | rfl <;>
            simp only [g₂, ↓reduceIte, hba, hca, hcb] at heq
          exacts [rfl, (hxC_ne_A heq.symm).elim, (hxA_ne_B heq).elim,
            (hxC_ne_A heq).elim, rfl, (hxC_ne_B heq).elim,
            (hxA_ne_B heq.symm).elim, (hxC_ne_B heq.symm).elim, rfl]
        refine hnoT' (isContained_of_split_copy Labc ψ₂ g₂ hg₂_inj ?_ ?_ ?_)
        · rintro ⟨z, hz⟩ ⟨y, hy⟩ heq
          have hy_mem : ψ₂ ⟨y, hy⟩ ∈ S₀ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hy_nec : ψ₂ ⟨y, hy⟩ ≠ φc := fun h ↦ by
            have hy_eq : y = c := congrArg (Subtype.val : {x : V | x ≠ b} → V) (φ.injective h)
            exact hy (Or.inr (Or.inr hy_eq))
          by_cases hza : z = a
          · simp only [g₂, hza, ↓reduceIte] at heq
            exact Finset.mem_compl.mp (hAS₀ (heq ▸ hxAA)) hy_mem
          · by_cases hzb : z = b
            · simp only [g₂, hzb, hba, ↓reduceIte] at heq
              rcases Finset.mem_insert.mp (hCF (heq ▸ hxCC)) with hφc_eq | hmem
              · exact hy_nec hφc_eq
              · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hmem).1 hy_mem
            · simp only [g₂, hza, hzb, ↓reduceIte] at heq
              exact Finset.mem_compl.mp (hBS₀ (heq ▸ hxBB)) hy_mem
        · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hadj
          have hmem : ∀ {w : V}, w ∈ Labc → w = a ∨ w = b ∨ w = c := fun h ↦ by
            simpa [Labc] using h
          rcases hmem hz₁ with h1 | h1 | h1 <;> rcases hmem hz₂ with h2 | h2 | h2
          · exact (T'.ne_of_adj hadj (h1.trans h2.symm)).elim
          · subst h1 h2; simp only [g₂, ↓reduceIte, hba]; exact hadj_xAxC
          · subst h1 h2
            exact (isTree_not_adj_of_isLeaf hT₁_tree hcard3 ⟨u, hau, hu_uniq⟩ ⟨v, hcv, hv_uniq⟩
              ((relocateLeaf_adj_of_ne hab hcb).mp hadj)).elim
          · subst h1 h2; simp only [g₂, ↓reduceIte, hba]; exact hadj_xAxC.symm
          · exact (T'.ne_of_adj hadj (h1.trans h2.symm)).elim
          · subst h1 h2
            exact (hca ((relocateLeaf_adj_left hab).mp hadj)).elim
          · subst h1 h2
            exact (isTree_not_adj_of_isLeaf hT₁_tree hcard3 ⟨v, hcv, hv_uniq⟩ ⟨u, hau, hu_uniq⟩
              ((relocateLeaf_adj_of_ne hcb hab).mp hadj)).elim
          · subst h1 h2
            exact (hca ((relocateLeaf_adj_right hab).mp hadj)).elim
          · exact (T'.ne_of_adj hadj (h1.trans h2.symm)).elim
        · rintro ⟨z, hz⟩ ⟨y, hy⟩ hadj
          have hyb : y ≠ b := fun h ↦ hy (h ▸ Set.mem_insert_of_mem a (Set.mem_insert b {c}))
          have hmem : z = a ∨ z = b ∨ z = c := by simpa [Labc] using hz
          rcases hmem with h1 | h1 | h1
          · subst h1
            have hyu : y = u := hu_uniq y ((relocateLeaf_adj_of_ne hab hyb).mp hadj)
            subst hyu
            simp only [g₂, ↓reduceIte]
            exact hadj_u.symm
          · subst h1
            have hya : y = a := (relocateLeaf_adj_left hab).mp hadj
            exact (hy (hya ▸ Set.mem_insert a {z, c})).elim
          · subst h1
            have hyv : y = v := hv_uniq y ((relocateLeaf_adj_of_ne hcb hyb).mp hadj)
            subst hyv
            simp only [g₂, hca, hcb, ↓reduceIte]
            exact hadj_v.symm

end StretchPreservation

/-! ### 3. Expanding Preservation of the `2 K_m` Upper Bound -/

section ExpandPreservation

/-- If every tree of order `n` (`3 ≤ n`, `2 ≤ m`) satisfies
`R(T, 2 K_{m-1}) ≤ (n - 1) * (m - 2) + 2` and `T₂` is obtained by Expanding `T₁` (`Nat.card V = n`)
at a vertex `u`, then `R(T₁, 2 K_m) ≤ (n - 1) * (m - 1) + 2` implies
`R(T₂, 2 K_m) ≤ (n - 1) * (m - 1) + 2`. -/
theorem edgeRamseyNumber₂_cliqueUnion_two_le_of_isExpandedAt {V V' : Type*} [Finite V]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph V'} {u : V} {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hcard : Nat.card V = n)
    (hprev : ∀ T : SimpleGraph V', T.IsTree →
      edgeRamseyNumber₂ T (cliqueUnion (fun _ : Fin 2 ↦ m - 1)) ≤ (n - 1) * (m - 2) + 2)
    (hexpand : IsExpandedAt T₁ u T₂)
    (hT₁ : edgeRamseyNumber₂ T₁ (cliqueUnion (fun _ : Fin 2 ↦ m)) ≤ (n - 1) * (m - 1) + 2) :
    edgeRamseyNumber₂ T₂ (cliqueUnion (fun _ : Fin 2 ↦ m)) ≤ (n - 1) * (m - 1) + 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · exact absurd (hcard ▸ (isExpandedAt_iff.mp hexpand).1) (by decide)
  · cases nonempty_fintype V
    classical
    obtain ⟨_, hT₁_tree, hd2, hdn, ⟨z₀, huz₀, _, hall⟩, b, hbu, hnab, hb_leaf, ⟨e₂⟩⟩ :=
      isExpandedAt_iff.mp hexpand
    rw [hcard] at hdn
    have hub : u ≠ b := hbu.symm
    let d := (T₁.neighborSet u).ncard
    let T' := relocateLeaf T₁ u b
    have hT'_tree : T'.IsTree := isTree_relocateLeaf hT₁_tree hub hb_leaf
    rw [edgeRamseyNumber₂_eq_of_iso e₂ Iso.refl]
    obtain ⟨hL'_sub, hL'_card⟩ := subset_leafNeighbors_relocateLeaf_of_expand huz₀ hall hbu hnab
    let L₁ : Set V := T₁.neighborSet u \ {z₀}
    have hb_not_L₁ : b ∉ L₁ := fun h ↦ hnab h.1
    have hL₁_card : L₁.ncard = d - 1 := by
      have hc := Set.ncard_insert_of_notMem hb_not_L₁ (Set.toFinite _)
      change (insert b L₁).ncard = L₁.ncard + 1 at hc
      change (insert b L₁).ncard = d at hL'_card
      omega
    let ez : Fin (d - 1) ≃ L₁ :=
      (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hL₁_card])).symm
    have hez_ne_b : ∀ i : Fin (d - 1), (ez i).1 ≠ b := fun i h ↦ hb_not_L₁ (h ▸ (ez i).2)
    have hez_ne_u : ∀ i : Fin (d - 1), (ez i).1 ≠ u := fun i h ↦
      T₁.ne_of_adj (ez i).2.1 h.symm
    have hz₀_ne_b : z₀ ≠ b := fun h ↦ hnab (h ▸ huz₀)
    have hz₀_ne_u : z₀ ≠ u := (T₁.ne_of_adj huz₀).symm
    let N := (n - 1) * (m - 1) + 2
    rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
    intro Γ
    by_contra hcontra
    rw [not_or] at hcontra
    obtain ⟨hnoT', hno2Km⟩ := hcontra
    obtain ⟨φ₀⟩ := (edgeRamseyNumber₂_le_iff_forall_isContained_or_compl.mp hT₁ Γ).resolve_right
      hno2Km
    let φ : Copy (T₁.induce {x : V | x ≠ b}) Γ := φ₀.comp (Copy.induce T₁ {x : V | x ≠ b})
    let S₀ : Finset (Fin N) := Finset.univ.image fun x ↦ φ x
    have hS₀_card : S₀.card = n - 1 := by
      have hsub_card : Fintype.card {x : V | x ≠ b} = n - 1 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
          show {x : V | x ≠ b} = {b}ᶜ from rfl, Set.ncard_compl, Set.ncard_singleton, hcard]
      rw [card_image_copy φ, hsub_card]
    have hS₀c_card : (S₀ᶜ : Finset (Fin N)).card = (n - 1) * (m - 2) + 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hS₀_card]
      have hmul : (n - 1) * (m - 1) = (n - 1) * (m - 2) + (n - 1) := by
        have : m - 1 = (m - 2) + 1 := by omega
        rw [this, mul_add, mul_one]
      omega
    have hR_prev : edgeRamseyNumber₂ T' (cliqueUnion (fun _ : Fin 2 ↦ m - 1)) ≤
        (S₀ᶜ : Finset (Fin N)).card := by
      rw [hS₀c_card, ← edgeRamseyNumber₂_eq_of_iso e₂ Iso.refl]
      exact hprev T₂ (e₂.isTree_iff.mpr hT'_tree)
    obtain ⟨A, B, hAS₀, hBS₀, hAB, hAcard, hBcard, hAi, hBi⟩ :=
      (exists_copy_mem_or_disjoint_indepSets_of_cliqueUnion_two S₀ᶜ hR_prev).resolve_left
        fun ⟨f, _⟩ ↦ hnoT' ⟨f⟩
    let φu : Fin N := φ ⟨u, hub⟩
    let φz₀ : Fin N := φ ⟨z₀, hz₀_ne_b⟩
    let φz : Fin (d - 1) → Fin N := fun i ↦ φ ⟨(ez i).1, hez_ne_b i⟩
    have hφz_inj : Function.Injective φz := fun i j h ↦ by
      have hval : (ez i).1 = (ez j).1 :=
        congrArg (Subtype.val : {x : V | x ≠ b} → V) (φ.injective h)
      exact ez.injective (Subtype.ext hval)
    have hφu_mem : φu ∈ S₀ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hφz_mem : ∀ i, φz i ∈ S₀ := fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hblue_A : Γ.IsIndepSet ((insert φu A : Finset (Fin N)) : Set (Fin N)) :=
      isIndepSet_insert_of_forall_not_adj hAi fun w hw ↦
        not_adj_relocateLeaf_copy_outside hub hnoT' φ fun z hzw ↦
          Finset.mem_compl.mp (hAS₀ hw) (hzw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ z))
    have hblue_B : Γ.IsIndepSet ((insert φu B : Finset (Fin N)) : Set (Fin N)) :=
      isIndepSet_insert_of_forall_not_adj hBi fun w hw ↦
        not_adj_relocateLeaf_copy_outside hub hnoT' φ fun z hzw ↦
          Finset.mem_compl.mp (hBS₀ hw) (hzw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ z))
    have hφu_notA : φu ∉ A := fun h ↦ Finset.mem_compl.mp (hAS₀ h) hφu_mem
    have hφu_notB : φu ∉ B := fun h ↦ Finset.mem_compl.mp (hBS₀ h) hφu_mem
    have hcard_insA : (insert φu A).card = m := by
      rw [Finset.card_insert_of_notMem hφu_notA, hAcard]; omega
    have hcard_insB : (insert φu B).card = m := by
      rw [Finset.card_insert_of_notMem hφu_notB, hBcard]; omega
    let R₀ : Finset (Fin N) := S₀ᶜ \ (A ∪ B)
    have hR₀_card : R₀.card = (n - 3) * (m - 2) := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset hAS₀ hBS₀),
        Finset.card_union_of_disjoint hAB, hS₀c_card, hAcard, hBcard]
      have hn_eq : n - 1 = (n - 3) + 2 := by omega
      have hm_eq : m - 1 = (m - 2) + 1 := by omega
      rw [hn_eq, hm_eq, add_mul]; ring_nf; omega
    let Zset : ℕ → Finset (Fin N) := fun t ↦
      (Finset.univ.filter fun i : Fin (d - 1) ↦ i.1 < t).image φz
    have hZset_sub : ∀ t, Zset t ⊆ S₀ := fun t x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hφz_mem i
    have hZset_card : ∀ t ≤ d - 1, (Zset t).card = t := fun t ht ↦ by
      rw [Finset.card_image_of_injective _ hφz_inj]
      let embt : Fin t ↪ Fin (d - 1) :=
        ⟨fun j ↦ ⟨j.1, by omega⟩, fun j₁ j₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have heq : (Finset.univ.filter fun i : Fin (d - 1) ↦ i.1 < t) = Finset.univ.map embt := by
        ext ⟨iv, hiv⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, embt,
          Fin.ext_iff]
        exact ⟨fun h ↦ ⟨⟨iv, h⟩, rfl⟩, fun ⟨⟨jv, hjv⟩, h⟩ ↦ by change jv = iv at h; omega⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hex_cliques : ∀ t ≤ d - 1, ∃ C : Fin t → Finset (Fin N),
        (∀ i : Fin t, C i ⊆ R₀ ∪ Zset t) ∧
        (∀ i : Fin t, (C i).card = m - 1) ∧
        (∀ i : Fin t, Γ.IsIndepSet (C i : Set (Fin N))) ∧
        Pairwise (fun i j : Fin t ↦ Disjoint (C i) (C j)) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      | succ t ih =>
        intro ht
        obtain ⟨C₀, hC₀_sub, hC₀_card, hC₀_ind, hC₀_disj⟩ := ih (by omega)
        let Uprev : Finset (Fin N) := (R₀ ∪ Zset t) \ Finset.univ.biUnion C₀
        let Ht : Finset (Fin N) := insert (φz ⟨t, ht⟩) Uprev
        have hC₀_union_sub : Finset.univ.biUnion C₀ ⊆ R₀ ∪ Zset t :=
          Finset.biUnion_subset.mpr fun i _ ↦ hC₀_sub i
        have hR₀_disj_Z : Disjoint R₀ (Zset t) :=
          Finset.disjoint_left.mpr fun x hxR hxZ ↦
            Finset.mem_compl.mp (Finset.mem_sdiff.mp hxR).1 (hZset_sub t hxZ)
        have hφzt_not : φz ⟨t, ht⟩ ∉ Uprev := fun h ↦ by
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp h).1 with hxR | hxZ
          · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hxR).1 (hφz_mem _)
          · obtain ⟨i, hi_flt, hi_eq⟩ := Finset.mem_image.mp hxZ
            have hi_lt : i.1 < t := (Finset.mem_filter.mp hi_flt).2
            have heq := congrArg Fin.val (hφz_inj hi_eq)
            dsimp at heq; omega
        have hHt_card : Ht.card = (n - 3 - t) * (m - 2) + 1 := by
          rw [Finset.card_insert_of_notMem hφzt_not, Finset.card_sdiff_of_subset hC₀_union_sub,
            Finset.card_union_of_disjoint hR₀_disj_Z, hR₀_card, hZset_card t (by omega),
            Finset.card_biUnion (fun i _ j _ hij ↦ hC₀_disj hij)]
          have hsum : ∑ i : Fin t, (C₀ i).card = t * (m - 1) := by
            simp [hC₀_card]
          rw [hsum]
          have hle_t : t ≤ n - 3 := by omega
          have hmul1 : (n - 3) * (m - 2) = (n - 3 - t) * (m - 2) + t * (m - 2) := by
            have : (n - 3 - t) + t = n - 3 := by omega
            nth_rw 1 [← this, add_mul]
          have hmul2 : t * (m - 1) = t * (m - 2) + t := by
            have : m - 1 = (m - 2) + 1 := by omega
            rw [this, mul_add, mul_one]
          omega
        let Dt : Set V := insert b ((fun i : Fin (d - 1) ↦ (ez i).1) '' {i | i.1 < t + 1})
        have hDt_sub_leaves : Dt ⊆ T'.leafNeighbors u := fun x hx ↦
          (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hL'_sub (Set.mem_insert b _))
            fun ⟨i, _, hix⟩ ↦ hix ▸ hL'_sub (Set.mem_insert_of_mem b (ez i).2)
        have hDt_tree : (T'.induce Dtᶜ).IsTree :=
          isTree_induce_compl_of_subset_leafSet hT'_tree (by omega)
            (hDt_sub_leaves.trans fun _ hw ↦ hw.2)
        have hDt_ncard : Dt.ncard = t + 2 := by
          have hb_not_img : b ∉ (fun i : Fin (d - 1) ↦ (ez i).1) '' {i | i.1 < t + 1} := by
            rintro ⟨i, -, h⟩; exact hez_ne_b i h
          rw [Set.ncard_insert_of_notMem hb_not_img (Set.toFinite _),
            Set.ncard_image_of_injective _ (fun i j h ↦ ez.injective (Subtype.ext h))]
          let f_idx : Fin (t + 1) → Fin (d - 1) := fun j ↦ ⟨j.1, by omega⟩
          have hf_idx_inj : Function.Injective f_idx := fun j₁ j₂ h ↦
            Fin.ext (by simpa [f_idx] using congrArg Fin.val h)
          have himg : f_idx '' Set.univ = {i : Fin (d - 1) | i.1 < t + 1} := by
            ext ⟨iv, hiv⟩
            simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq, f_idx, Fin.ext_iff]
            exact ⟨fun ⟨⟨jv, hjv⟩, h⟩ ↦ by dsimp at h; omega, fun h ↦ ⟨⟨iv, h⟩, rfl⟩⟩
          have hlt_card : ({i : Fin (d - 1) | i.1 < t + 1} : Set (Fin (d - 1))).ncard = t + 1 := by
            rw [← himg, Set.ncard_image_of_injective _ hf_idx_inj, Set.ncard_univ, Nat.card_fin]
          rw [hlt_card]
        have hDtc_card : Nat.card (Dtᶜ : Set V) = n - (t + 2) := by
          rw [Nat.card_coe_set_eq, Set.ncard_compl, hDt_ncard, hcard]
        have hHt_sub_next : Ht ⊆ R₀ ∪ Zset (t + 1) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxU
          · exact Finset.mem_union_right R₀ (Finset.mem_image.mpr ⟨⟨t, ht⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
          · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hxU).1 with hxR | hxZ
            · exact Finset.mem_union_left _ hxR
            · obtain ⟨i, hi_flt, rfl⟩ := Finset.mem_image.mp hxZ
              have hi_lt : i.1 < t := (Finset.mem_filter.mp hi_flt).2
              exact Finset.mem_union_right R₀ (Finset.mem_image.mpr ⟨i,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
        have hRZ_disj_A : ∀ s, Disjoint (R₀ ∪ Zset s) A := fun s ↦
          Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_left.mpr fun _ hx hxA ↦
              (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left B hxA),
             Finset.disjoint_left.mpr fun _ hxZ hxA ↦
              Finset.mem_compl.mp (hAS₀ hxA) (hZset_sub s hxZ)⟩
        have hRZ_disj_B : ∀ s, Disjoint (R₀ ∪ Zset s) B := fun s ↦
          Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_left.mpr fun _ hx hxB ↦
              (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right A hxB),
             Finset.disjoint_left.mpr fun _ hxZ hxB ↦
              Finset.mem_compl.mp (hBS₀ hxB) (hZset_sub s hxZ)⟩
        have hφu_not_RZ : ∀ s, φu ∉ R₀ ∪ Zset s := fun s h ↦ by
          rcases Finset.mem_union.mp h with hxR | hxZ
          · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hxR).1 hφu_mem
          · obtain ⟨i, -, heq⟩ := Finset.mem_image.mp hxZ
            exact hez_ne_u i (congrArg Subtype.val (φ.injective heq))
        have hHt_bound : (Nat.card (Dtᶜ : Set V) - 1) * (m - 1 - 1) + 1 ≤ Ht.card := by
          have h1 : n - (t + 2) - 1 = n - 3 - t := by omega
          have h2 : m - 1 - 1 = m - 2 := by omega
          rw [hDtc_card, hHt_card, h1, h2]
        rcases exists_copy_mem_or_indepSet_of_tree_completeGraph Ht hDt_tree
            (k := m - 1) (by omega) hHt_bound
          with ⟨ψ, hψ_mem⟩ | ⟨Ct, hCt_sub, hCt_card, hCt_ind⟩
        · exfalso
          have hu_compl : u ∈ Dtᶜ := fun huD ↦
            (T'.ne_of_adj (hDt_sub_leaves huD).1) rfl
          let u' := ψ ⟨u, hu_compl⟩
          have hu'_Ht : u' ∈ Ht := hψ_mem _
          have hu'_RZ : u' ∈ R₀ ∪ Zset (t + 1) := hHt_sub_next hu'_Ht
          obtain ⟨xA', hxA'A, hadj_xA'⟩ := exists_adj_of_indepSet_of_blue_clique (by omega) hno2Km
            hAcard hcard_insB hAi hblue_B
            (Finset.disjoint_insert_right.mpr ⟨hφu_notA, hAB⟩)
            (Finset.disjoint_left.mp (hRZ_disj_A (t + 1)) hu'_RZ)
            (notMem_insert_of_ne (fun h ↦ hφu_not_RZ (t + 1) (h ▸ hu'_RZ))
              (Finset.disjoint_left.mp (hRZ_disj_B (t + 1)) hu'_RZ))
          obtain ⟨xB', hxB'B, hadj_xB'⟩ := exists_adj_of_indepSet_of_blue_clique (by omega) hno2Km
            hBcard hcard_insA hBi hblue_A
            (Finset.disjoint_insert_right.mpr ⟨hφu_notB, hAB.symm⟩)
            (Finset.disjoint_left.mp (hRZ_disj_B (t + 1)) hu'_RZ)
            (notMem_insert_of_ne (fun h ↦ hφu_not_RZ (t + 1) (h ▸ hu'_RZ))
              (Finset.disjoint_left.mp (hRZ_disj_A (t + 1)) hu'_RZ))
          have hexC' : ∀ i : Fin t, ∃ w ∈ C₀ i, Γ.Adj u' w := fun i ↦ by
            have hCi_disj_insA : Disjoint (C₀ i) (insert φu A) :=
              Finset.disjoint_insert_right.mpr
                ⟨fun h ↦ hφu_not_RZ t (hC₀_sub i h),
                 (hRZ_disj_A t).mono_left (hC₀_sub i)⟩
            have hu'_not_Ci : u' ∉ C₀ i := fun hmem ↦ by
              rcases Finset.mem_insert.mp hu'_Ht with hφzt_eq | hu'U
              · rcases Finset.mem_union.mp (hC₀_sub i (hφzt_eq ▸ hmem)) with hxR | hxZ
                · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hxR).1 (hφz_mem _)
                · obtain ⟨j, hj_flt, hj_eq⟩ := Finset.mem_image.mp hxZ
                  have hj_lt : j.1 < t := (Finset.mem_filter.mp hj_flt).2
                  have heq := congrArg Fin.val (hφz_inj hj_eq)
                  dsimp at heq; omega
              · exact (Finset.mem_sdiff.mp hu'U).2
                  (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
            exact exists_adj_of_indepSet_of_blue_clique (by omega) hno2Km
              (hC₀_card i) hcard_insA (hC₀_ind i) hblue_A hCi_disj_insA hu'_not_Ci
              (notMem_insert_of_ne (fun h ↦ hφu_not_RZ (t + 1) (h ▸ hu'_RZ))
                (Finset.disjoint_left.mp (hRZ_disj_A (t + 1)) hu'_RZ))
          let xC' : Fin t → Fin N := fun i ↦ Classical.choose (hexC' i)
          have hxC'_mem : ∀ i : Fin t, xC' i ∈ C₀ i := fun i ↦ (Classical.choose_spec (hexC' i)).1
          have hxC'_adj : ∀ i : Fin t, Γ.Adj u' (xC' i) :=
            fun i ↦ (Classical.choose_spec (hexC' i)).2
          let eDt : Dt ≃ Fin (t + 2) :=
            Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hDt_ncard])
          let target : Fin (t + 2) → Fin N := fun k ↦
            if hk0 : k.1 = 0 then xA'
            else if hk1 : k.1 = 1 then xB'
            else xC' ⟨k.1 - 2, by omega⟩
          have htarget_inj : Function.Injective target := by
            intro k₁ k₂ heq
            by_cases h10 : k₁.1 = 0 <;> by_cases h20 : k₂.1 = 0
            · exact Fin.ext (h10.trans h20.symm)
            · simp only [target, h10, h20, ↓reduceDIte] at heq
              by_cases h21 : k₂.1 = 1
              · simp only [h21, ↓reduceDIte] at heq
                exact (Finset.disjoint_left.mp hAB hxA'A (heq ▸ hxB'B)).elim
              · simp only [h21, ↓reduceDIte] at heq
                exact (Finset.disjoint_right.mp (hRZ_disj_A t) hxA'A
                  (hC₀_sub _ (heq ▸ hxC'_mem _))).elim
            · simp only [target, h10, h20, ↓reduceDIte] at heq
              by_cases h11 : k₁.1 = 1
              · simp only [h11, ↓reduceDIte] at heq
                exact (Finset.disjoint_left.mp hAB hxA'A (heq.symm ▸ hxB'B)).elim
              · simp only [h11, ↓reduceDIte] at heq
                exact (Finset.disjoint_right.mp (hRZ_disj_A t) hxA'A
                  (hC₀_sub _ (heq.symm ▸ hxC'_mem _))).elim
            · by_cases h11 : k₁.1 = 1 <;> by_cases h21 : k₂.1 = 1
              · exact Fin.ext (h11.trans h21.symm)
              · simp only [target, h20, h11, h21, ↓reduceDIte] at heq
                exact (Finset.disjoint_right.mp (hRZ_disj_B t) hxB'B
                  (hC₀_sub _ (heq ▸ hxC'_mem _))).elim
              · simp only [target, h10, h11, h21, ↓reduceDIte] at heq
                exact (Finset.disjoint_right.mp (hRZ_disj_B t) hxB'B
                  (hC₀_sub _ (heq.symm ▸ hxC'_mem _))).elim
              · simp only [target, h10, h20, h11, h21, ↓reduceDIte] at heq
                by_contra hne
                have hij : (⟨k₁.1 - 2, by omega⟩ : Fin t) ≠ ⟨k₂.1 - 2, by omega⟩ := fun h ↦ by
                  have hv := congrArg Fin.val h; dsimp at hv; exact hne (Fin.ext (by omega))
                have hdisj := Finset.disjoint_left.mp (hC₀_disj hij)
                  (hxC'_mem ⟨k₁.1 - 2, by omega⟩)
                exact hdisj (heq ▸ hxC'_mem ⟨k₂.1 - 2, by omega⟩)
          have htarget_adj : ∀ k : Fin (t + 2), Γ.Adj (target k) u' := fun k ↦ by
            by_cases hk0 : k.1 = 0
            · simp only [target, hk0, ↓reduceDIte]; exact hadj_xA'.symm
            · by_cases hk1 : k.1 = 1
              · simp only [target, hk1, ↓reduceDIte]; exact hadj_xB'.symm
              · simp only [target, hk0, hk1, ↓reduceDIte]; exact (hxC'_adj _).symm
          have htarget_not_Ht : ∀ k : Fin (t + 2), target k ∉ Ht := fun k hk_mem ↦ by
            have hk_RZ : target k ∈ R₀ ∪ Zset (t + 1) := hHt_sub_next hk_mem
            by_cases hk0 : k.1 = 0
            · simp only [target, hk0, ↓reduceDIte] at hk_RZ
              exact Finset.disjoint_left.mp (hRZ_disj_A (t + 1)) hk_RZ hxA'A
            · by_cases hk1 : k.1 = 1
              · simp only [target, hk1, ↓reduceDIte] at hk_RZ
                exact Finset.disjoint_left.mp (hRZ_disj_B (t + 1)) hk_RZ hxB'B
              · simp only [target, hk0, hk1, ↓reduceDIte] at hk_mem
                rcases Finset.mem_insert.mp hk_mem with heq | hkU
                · have hsub := hC₀_sub _ (heq ▸ hxC'_mem ⟨k.1 - 2, by omega⟩)
                  rcases Finset.mem_union.mp hsub with hxR | hxZ
                  · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hxR).1 (hφz_mem _)
                  · obtain ⟨j, hj_flt, hj_eq⟩ := Finset.mem_image.mp hxZ
                    have hj_lt : j.1 < t := (Finset.mem_filter.mp hj_flt).2
                    have hv := congrArg Fin.val (hφz_inj hj_eq); dsimp at hv; omega
                · exact (Finset.mem_sdiff.mp hkU).2
                    (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hxC'_mem _⟩)
          refine hnoT' (isContained_of_split_copy Dt ψ (target ∘ eDt)
            (htarget_inj.comp eDt.injective) ?_ ?_ ?_)
          · intro x y heq
            change target (eDt x) = ψ y at heq
            exact htarget_not_Ht (eDt x) (heq.symm ▸ hψ_mem y)
          · intro x y hadj
            exact (isTree_not_adj_of_isLeaf hT'_tree (by omega)
              (hDt_sub_leaves x.2).2 (hDt_sub_leaves y.2).2 hadj).elim
          · intro x y hadj
            obtain ⟨hu_adj, hleaf_x⟩ := hDt_sub_leaves x.2
            have hyu : y = ⟨u, hu_compl⟩ := Subtype.ext (hleaf_x.eq_of_adj hadj hu_adj.symm)
            subst hyu
            exact htarget_adj (eDt x)
        · let C : Fin (t + 1) → Finset (Fin N) := fun i ↦
            if hi : i.1 < t then C₀ ⟨i.1, hi⟩ else Ct
          refine ⟨C, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
          · by_cases hi : i.1 < t
            · simp only [C, hi, ↓reduceDIte]
              refine (hC₀_sub _).trans (Finset.union_subset_union_right fun x hx ↦ ?_)
              obtain ⟨k, hk_flt, rfl⟩ := Finset.mem_image.mp hx
              have hk_lt : k.1 < t := (Finset.mem_filter.mp hk_flt).2
              exact Finset.mem_image.mpr
                ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
            · simp only [C, hi, ↓reduceDIte]
              exact hCt_sub.trans hHt_sub_next
          · by_cases hi : i.1 < t <;> simp [C, hi, hC₀_card, hCt_card]
          · by_cases hi : i.1 < t
            · simp only [C, hi, ↓reduceDIte]; exact hC₀_ind _
            · simp only [C, hi, ↓reduceDIte]; exact hCt_ind
          · have hdisj_Ct : ∀ r : Fin t, Disjoint (C₀ r) Ct := fun r ↦ by
              refine Finset.disjoint_right.mpr fun x hxCt hxCr ↦ ?_
              rcases Finset.mem_insert.mp (hCt_sub hxCt) with rfl | hxU
              · rcases Finset.mem_union.mp (hC₀_sub r hxCr) with hxR | hxZ
                · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hxR).1 (hφz_mem _)
                · obtain ⟨k, hk_flt, hk_eq⟩ := Finset.mem_image.mp hxZ
                  have hk_lt : k.1 < t := (Finset.mem_filter.mp hk_flt).2
                  have hv := congrArg Fin.val (hφz_inj hk_eq); dsimp at hv; omega
              · exact (Finset.mem_sdiff.mp hxU).2
                  (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hxCr⟩)
            by_cases hi : i.1 < t <;> by_cases hj : j.1 < t
            · simp only [C, hi, hj, ↓reduceDIte]
              exact hC₀_disj fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
            · simp only [C, hi, hj, ↓reduceDIte]; exact hdisj_Ct _
            · simp only [C, hi, hj, ↓reduceDIte]; exact (hdisj_Ct _).symm
            · exfalso; exact hij (Fin.ext (by omega))
    obtain ⟨C, hC_sub, hC_card, hC_ind, hC_disj⟩ := hex_cliques (d - 1) le_rfl
    have hRZ_disj_A : Disjoint (R₀ ∪ Zset (d - 1)) A :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_left.mpr fun _ hx hxA ↦
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left B hxA),
         Finset.disjoint_left.mpr fun _ hxZ hxA ↦
          Finset.mem_compl.mp (hAS₀ hxA) (hZset_sub _ hxZ)⟩
    have hRZ_disj_B : Disjoint (R₀ ∪ Zset (d - 1)) B :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_left.mpr fun _ hx hxB ↦
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right A hxB),
         Finset.disjoint_left.mpr fun _ hxZ hxB ↦
          Finset.mem_compl.mp (hBS₀ hxB) (hZset_sub _ hxZ)⟩
    have hφu_not_RZ : φu ∉ R₀ ∪ Zset (d - 1) := fun h ↦ by
      rcases Finset.mem_union.mp h with hxR | hxZ
      · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hxR).1 hφu_mem
      · obtain ⟨i, -, heq⟩ := Finset.mem_image.mp hxZ
        exact hez_ne_u i (congrArg Subtype.val (φ.injective heq))
    have hφz₀_not_RZ : φz₀ ∉ R₀ ∪ Zset (d - 1) := fun h ↦ by
      rcases Finset.mem_union.mp h with hxR | hxZ
      · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hxR).1
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · obtain ⟨i, -, heq⟩ := Finset.mem_image.mp hxZ
        exact (ez i).2.2 (congrArg Subtype.val (φ.injective heq))
    let i₀ : Fin (d - 1) := ⟨0, by omega⟩
    have hC0_disj_insB : Disjoint (C i₀) (insert φu B) :=
      Finset.disjoint_insert_right.mpr
        ⟨fun h ↦ hφu_not_RZ (hC_sub i₀ h), hRZ_disj_B.mono_left (hC_sub i₀)⟩
    obtain ⟨xC₁, hxC₁_mem, hadj_z₀⟩ := exists_adj_of_indepSet_of_blue_clique (by omega) hno2Km
      (hC_card i₀) hcard_insB (hC_ind i₀) hblue_B hC0_disj_insB
      (fun h ↦ hφz₀_not_RZ (hC_sub i₀ h))
      (notMem_insert_of_ne (fun h ↦ hz₀_ne_u (congrArg Subtype.val (φ.injective h)))
        fun h ↦ Finset.mem_compl.mp (hBS₀ h) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hxC₁_RZ : xC₁ ∈ R₀ ∪ Zset (d - 1) := hC_sub i₀ hxC₁_mem
    obtain ⟨xA, hxAA, hadj_xA⟩ := exists_adj_of_indepSet_of_blue_clique (by omega) hno2Km
      hAcard hcard_insB hAi hblue_B
      (Finset.disjoint_insert_right.mpr ⟨hφu_notA, hAB⟩)
      (Finset.disjoint_left.mp hRZ_disj_A hxC₁_RZ)
      (notMem_insert_of_ne (fun h ↦ hφu_not_RZ (h ▸ hxC₁_RZ))
        (Finset.disjoint_left.mp hRZ_disj_B hxC₁_RZ))
    obtain ⟨xB, hxBB, hadj_xB⟩ := exists_adj_of_indepSet_of_blue_clique (by omega) hno2Km
      hBcard hcard_insA hBi hblue_A
      (Finset.disjoint_insert_right.mpr ⟨hφu_notB, hAB.symm⟩)
      (Finset.disjoint_left.mp hRZ_disj_B hxC₁_RZ)
      (notMem_insert_of_ne (fun h ↦ hφu_not_RZ (h ▸ hxC₁_RZ))
        (Finset.disjoint_left.mp hRZ_disj_A hxC₁_RZ))
    have hexCj : ∀ j : Fin (d - 1), j ≠ i₀ → ∃ w ∈ C j, Γ.Adj xC₁ w := fun j hj ↦
      exists_adj_of_indepSet_of_blue_clique (by omega) hno2Km
        (hC_card j) hcard_insA (hC_ind j) hblue_A
        (Finset.disjoint_insert_right.mpr
          ⟨fun h ↦ hφu_not_RZ (hC_sub j h), hRZ_disj_A.mono_left (hC_sub j)⟩)
        (Finset.disjoint_left.mp (hC_disj hj.symm) hxC₁_mem)
        (notMem_insert_of_ne (fun h ↦ hφu_not_RZ (h ▸ hxC₁_RZ))
          (Finset.disjoint_left.mp hRZ_disj_A hxC₁_RZ))
    let xC : ∀ j : Fin (d - 1), j ≠ i₀ → Fin N := fun j hj ↦ Classical.choose (hexCj j hj)
    have hxC_mem : ∀ (j : Fin (d - 1)) (hj : j ≠ i₀), xC j hj ∈ C j :=
      fun j hj ↦ (Classical.choose_spec (hexCj j hj)).1
    have hxC_adj : ∀ (j : Fin (d - 1)) (hj : j ≠ i₀), Γ.Adj xC₁ (xC j hj) :=
      fun j hj ↦ (Classical.choose_spec (hexCj j hj)).2
    let Lall : Set V := insert u (insert b L₁)
    let ψ_end : Copy (T'.induce Lallᶜ) Γ :=
      { toHom := ⟨fun z ↦ φ ⟨z.1, fun hzb ↦ z.2 (Or.inr (Or.inl hzb))⟩,
          fun {z₁ z₂} hadj ↦ φ.toHom.map_adj
            ((relocateLeaf_adj_of_ne
              (fun h ↦ z₁.2 (Or.inr (Or.inl h)))
              (fun h ↦ z₂.2 (Or.inr (Or.inl h)))).mp hadj)⟩
        injective' := fun z₁ z₂ h ↦ by
          have hval : z₁.1 = z₂.1 :=
            congrArg (Subtype.val : {x : V | x ≠ b} → V) (φ.injective h)
          exact Subtype.ext hval }
    let g_end : Lall → Fin N := fun z ↦
      if hzu : z.1 = u then xC₁
      else if hzb : z.1 = b then xA
      else
        let j := ez.symm ⟨z.1, ((z.2.resolve_left hzu).resolve_left hzb)⟩
        if hj : j = i₀ then xB else xC j hj
    have hg_end_inj : Function.Injective g_end := by
      rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
      by_cases h1u : z₁ = u <;> by_cases h2u : z₂ = u
      · exact Subtype.ext (h1u.trans h2u.symm)
      · by_cases h2b : z₂ = b
        · simp only [g_end, h1u, h2b, hbu, ↓reduceDIte] at heq
          exact (Finset.disjoint_left.mp hRZ_disj_A hxC₁_RZ (heq ▸ hxAA)).elim
        · simp only [g_end, h1u, h2u, h2b, ↓reduceDIte] at heq
          split_ifs at heq with hj
          · exact (Finset.disjoint_left.mp hRZ_disj_B hxC₁_RZ (heq ▸ hxBB)).elim
          · exact (Finset.disjoint_left.mp (hC_disj (Ne.symm hj)) hxC₁_mem
              (heq ▸ hxC_mem _ hj)).elim
      · by_cases h1b : z₁ = b
        · simp only [g_end, h2u, h1b, hbu, ↓reduceDIte] at heq
          exact (Finset.disjoint_left.mp hRZ_disj_A hxC₁_RZ (heq.symm ▸ hxAA)).elim
        · simp only [g_end, h1u, h2u, h1b, ↓reduceDIte] at heq
          split_ifs at heq with hj
          · exact (Finset.disjoint_left.mp hRZ_disj_B hxC₁_RZ (heq.symm ▸ hxBB)).elim
          · exact (Finset.disjoint_left.mp (hC_disj (Ne.symm hj)) hxC₁_mem
              (heq.symm ▸ hxC_mem _ hj)).elim
      · by_cases h1b : z₁ = b <;> by_cases h2b : z₂ = b
        · exact Subtype.ext (h1b.trans h2b.symm)
        · simp only [g_end, h2u, h1b, h2b, hbu, ↓reduceDIte] at heq
          split_ifs at heq with hj
          · exact (Finset.disjoint_left.mp hAB hxAA (heq ▸ hxBB)).elim
          · exact (Finset.disjoint_right.mp hRZ_disj_A hxAA (hC_sub _ (heq ▸ hxC_mem _ hj))).elim
        · simp only [g_end, h1u, h1b, h2b, hbu, ↓reduceDIte] at heq
          split_ifs at heq with hj
          · exact (Finset.disjoint_left.mp hAB hxAA (heq.symm ▸ hxBB)).elim
          · exact (Finset.disjoint_right.mp hRZ_disj_A hxAA
              (hC_sub _ (heq.symm ▸ hxC_mem _ hj))).elim
        · simp only [g_end, h1u, h2u, h1b, h2b, ↓reduceDIte] at heq
          set j₁ := ez.symm ⟨z₁, (hz₁.resolve_left h1u).resolve_left h1b⟩
          set j₂ := ez.symm ⟨z₂, (hz₂.resolve_left h2u).resolve_left h2b⟩
          by_cases hj₁ : j₁ = i₀ <;> by_cases hj₂ : j₂ = i₀
          · have hj_eq : j₁ = j₂ := hj₁.trans hj₂.symm
            exact Subtype.ext (congrArg Subtype.val (ez.symm.injective hj_eq) : z₁ = z₂)
          · simp only [hj₁, hj₂, ↓reduceDIte] at heq
            exact (Finset.disjoint_right.mp hRZ_disj_B hxBB (hC_sub _ (heq ▸ hxC_mem _ hj₂))).elim
          · simp only [hj₁, hj₂, ↓reduceDIte] at heq
            exact (Finset.disjoint_right.mp hRZ_disj_B hxBB
              (hC_sub _ (heq.symm ▸ hxC_mem _ hj₁))).elim
          · simp only [hj₁, hj₂, ↓reduceDIte] at heq
            by_contra hne
            have hj_ne : j₁ ≠ j₂ := fun h ↦
              hne (Subtype.ext (congrArg Subtype.val (ez.symm.injective h) : z₁ = z₂))
            exact Finset.disjoint_left.mp (hC_disj hj_ne) (hxC_mem j₁ hj₁) (heq ▸ hxC_mem j₂ hj₂)
    refine hnoT' (isContained_of_split_copy Lall ψ_end g_end hg_end_inj ?_ ?_ ?_)
    · rintro ⟨z, hz⟩ ⟨y, hy⟩ heq
      have hy_S₀ : ψ_end ⟨y, hy⟩ ∈ S₀ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hy_not_RZ : ψ_end ⟨y, hy⟩ ∉ R₀ ∪ Zset (d - 1) := fun h ↦ by
        rcases Finset.mem_union.mp h with hxR | hxZ
        · exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hxR).1 hy_S₀
        · obtain ⟨i, -, hi_eq⟩ := Finset.mem_image.mp hxZ
          have hy_eq : (ez i).1 = y := congrArg Subtype.val (φ.injective hi_eq)
          exact hy (Set.mem_insert_of_mem u (Set.mem_insert_of_mem b (hy_eq ▸ (ez i).2)))
      by_cases hzu : z = u
      · simp only [g_end, hzu, ↓reduceDIte] at heq
        exact hy_not_RZ (heq ▸ hxC₁_RZ)
      · by_cases hzb : z = b
        · simp only [g_end, hzb, hbu, ↓reduceDIte] at heq
          exact Finset.mem_compl.mp (hAS₀ (heq ▸ hxAA)) hy_S₀
        · simp only [g_end, hzu, hzb, ↓reduceDIte] at heq
          split_ifs at heq with hj
          · exact Finset.mem_compl.mp (hBS₀ (heq ▸ hxBB)) hy_S₀
          · exact hy_not_RZ (heq ▸ hC_sub _ (hxC_mem _ hj))
    · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hadj
      by_cases h1u : z₁ = u
      · have h2u : z₂ ≠ u := fun h ↦ T'.ne_of_adj hadj (h1u.trans h.symm)
        by_cases h2b : z₂ = b
        · simp only [g_end, h1u, h2b, hbu, ↓reduceDIte]; exact hadj_xA
        · simp only [g_end, h1u, h2u, h2b, ↓reduceDIte]
          split_ifs with hj
          · exact hadj_xB
          · exact hxC_adj _ hj
      · by_cases h2u : z₂ = u
        · by_cases h1b : z₁ = b
          · simp only [g_end, h2u, h1b, hbu, ↓reduceDIte]; exact hadj_xA.symm
          · simp only [g_end, h1u, h2u, h1b, ↓reduceDIte]
            split_ifs with hj
            · exact hadj_xB.symm
            · exact (hxC_adj _ hj).symm
        · exfalso
          have h1L : z₁ ∈ insert b L₁ := hz₁.resolve_left h1u
          have h2L : z₂ ∈ insert b L₁ := hz₂.resolve_left h2u
          exact isTree_not_adj_of_isLeaf hT'_tree (by omega)
            (hL'_sub h1L).2 (hL'_sub h2L).2 hadj
    · rintro ⟨z, hz⟩ ⟨y, hy⟩ hadj
      by_cases hzu : z = u
      · subst hzu
        have hyb : y ≠ b := fun h ↦ hy (h ▸ Set.mem_insert_of_mem z (Set.mem_insert b L₁))
        have huy : T₁.Adj z y := (relocateLeaf_adj_of_ne hub hyb).mp hadj
        have hy_z₀ : y = z₀ := by
          by_contra hne
          exact hy (Set.mem_insert_of_mem z (Set.mem_insert_of_mem b ⟨huy, hne⟩))
        subst hy_z₀
        simp only [g_end, ↓reduceDIte]
        exact hadj_z₀.symm
      · exfalso
        obtain ⟨hu_adj, hleaf_z⟩ := hL'_sub (hz.resolve_left hzu)
        have hyu : y = u := hleaf_z.eq_of_adj hadj hu_adj.symm
        exact hy (hyu ▸ Set.mem_insert u _)

end ExpandPreservation

/-! ### 4. Path Base Family (`R(P_n, 2 K_m)`) -/

section PathBaseCase

/-- Exact Ramsey number `R(P_n, 2 K_m) = (n - 1) * (m - 1) + 2` for every path graph `pathGraph n`
with `3 ≤ n` and `2 ≤ m`. -/
theorem edgeRamseyNumber₂_pathGraph_cliqueUnion_two {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) :
    edgeRamseyNumber₂ (pathGraph n) (cliqueUnion (fun _ : Fin 2 ↦ m)) = (n - 1) * (m - 1) + 2 := by
  have htree : (pathGraph n).IsTree := (isCaterpillar_pathGraph (by omega)).isTree
  have hub_all : edgeRamseyNumber₂ (pathGraph n) (cliqueUnion (fun _ : Fin 2 ↦ m)) ≤
      (n - 1) * (m - 1) + 2 := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [htree.edgeRamseyNumber₂_cliqueUnion_two_two (by rw [Nat.card_fin]; exact hn),
        Nat.card_fin]
      omega
    | succ m hm ih =>
      let N := (n - 1) * m + 2
      change edgeRamseyNumber₂ (pathGraph n) (cliqueUnion (fun _ : Fin 2 ↦ m + 1)) ≤ N
      rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
      intro Γ
      by_contra hcontra
      rw [not_or] at hcontra
      obtain ⟨hnoPn, hno2Km⟩ := hcontra
      have hK_bound : (Nat.card (Fin n) - 1) * (m + 1 - 1) + 1 ≤
          (Finset.univ : Finset (Fin N)).card := by
        rw [Nat.card_fin, Finset.card_univ, Fintype.card_fin]
        have h1 : m + 1 - 1 = m := by omega
        rw [h1]; omega
      obtain ⟨K, -, hKcard, hKi⟩ :=
        (exists_copy_mem_or_indepSet_of_tree_completeGraph (Finset.univ : Finset (Fin N)) htree
          (k := m + 1) (by omega) hK_bound).resolve_left
          fun ⟨f, _⟩ ↦ hnoPn ⟨f⟩
      have hKc_card : (Kᶜ : Finset (Fin N)).card = (n - 2) * m + 1 := by
        rw [Finset.card_compl, Fintype.card_fin, hKcard]
        change (n - 1) * m + 2 - (m + 1) = (n - 2) * m + 1
        have hn_eq : n - 1 = (n - 2) + 1 := by omega
        rw [hn_eq, add_mul, one_mul]; omega
      have htree_sub : (pathGraph (n - 1)).IsTree := (isCaterpillar_pathGraph (by omega)).isTree
      have hKc_bound : (Nat.card (Fin (n - 1)) - 1) * (m + 1 - 1) + 1 ≤
          (Kᶜ : Finset (Fin N)).card := by
        have h1 : n - 1 - 1 = n - 2 := by omega
        have h2 : m + 1 - 1 = m := by omega
        rw [Nat.card_fin, hKc_card, h1, h2]
      obtain ⟨φ, _⟩ :=
        (exists_copy_mem_or_indepSet_of_tree_completeGraph (Γ := Γ) (Kᶜ : Finset (Fin N))
          htree_sub (k := m + 1) (by omega) hKc_bound).resolve_right
          fun ⟨K', hK'K, hK'card, hK'i⟩ ↦ hno2Km <|
            cliqueUnion_two_isContained_compl_of_disjoint_indepSets
              (Finset.disjoint_left.mpr fun _ hxK hxK' ↦ Finset.mem_compl.mp (hK'K hxK') hxK)
              hKcard hK'card hKi hK'i
      let Pset : Finset (Fin N) := Finset.univ.image fun x ↦ φ x
      have hPset_card : Pset.card = n - 1 := by
        rw [card_image_copy φ, Fintype.card_fin]
      have hPsetc_card : (Psetᶜ : Finset (Fin N)).card = (n - 1) * (m - 1) + 2 := by
        rw [Finset.card_compl, Fintype.card_fin, hPset_card]
        change (n - 1) * m + 2 - (n - 1) = (n - 1) * (m - 1) + 2
        have hm_eq : m = (m - 1) + 1 := by omega
        nth_rw 1 [hm_eq]
        rw [mul_add, mul_one]; omega
      obtain ⟨A, B, hAP, hBP, hAB, hAcard, hBcard, hAi, hBi⟩ :=
        (exists_copy_mem_or_disjoint_indepSets_of_cliqueUnion_two (Psetᶜ : Finset (Fin N))
          (hPsetc_card.symm ▸ ih)).resolve_left fun ⟨f, _⟩ ↦ hnoPn ⟨f⟩
      let v₁ : Fin N := φ ⟨0, by omega⟩
      let v₂ : Fin N := φ ⟨n - 2, by omega⟩
      have hv₁_mem : v₁ ∈ Pset := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hv₂_mem : v₂ ∈ Pset := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hv₁₂ : v₁ ≠ v₂ := φ.injective.ne (Fin.ext_iff.not.mpr (by dsimp; omega))
      have hnot_v₂ : ∀ w ∈ A, ¬ Γ.Adj v₂ w := fun w hwA hadj ↦ by
        have hw_notP : w ∉ Pset := Finset.mem_compl.mp (hAP hwA)
        let f : Fin n → Fin N := fun i ↦ if hi : i.1 < n - 1 then φ ⟨i.1, hi⟩ else w
        have hf_inj : Function.Injective f := fun i j hij ↦ by
          by_cases hi : i.1 < n - 1 <;> by_cases hj : j.1 < n - 1
          · simp only [f, hi, hj, ↓reduceDIte] at hij
            have hv : (⟨i.1, hi⟩ : Fin (n - 1)).1 = (⟨j.1, hj⟩ : Fin (n - 1)).1 :=
              congrArg Fin.val (φ.injective hij)
            exact Fin.ext hv
          · simp only [f, hi, hj, ↓reduceDIte] at hij
            exact (hw_notP (hij ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
          · simp only [f, hi, hj, ↓reduceDIte] at hij
            exact (hw_notP (hij.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
          · exact Fin.ext (by omega)
        refine hnoPn ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, hf_inj⟩⟩
        rw [pathGraph_adj] at hij
        by_cases hi : i.1 < n - 1 <;> by_cases hj : j.1 < n - 1
        · simp only [f, hi, hj, ↓reduceDIte]
          exact φ.toHom.map_adj (pathGraph_adj.mpr (by dsimp; omega))
        · have hj_eq : j.1 = n - 1 := by omega
          have hi_eq : i.1 = n - 2 := by omega
          simp only [f, hi, hj, ↓reduceDIte]
          have hφ_eq : φ ⟨i.1, hi⟩ = v₂ := congrArg φ (Fin.ext hi_eq)
          rwa [hφ_eq]
        · have hi_eq : i.1 = n - 1 := by omega
          have hj_eq : j.1 = n - 2 := by omega
          simp only [f, hi, hj, ↓reduceDIte]
          have hφ_eq : φ ⟨j.1, hj⟩ = v₂ := congrArg φ (Fin.ext hj_eq)
          exact (hφ_eq ▸ hadj).symm
        · omega
      have hnot_v₁ : ∀ w ∈ B, ¬ Γ.Adj v₁ w := fun w hwB hadj ↦ by
        have hw_notP : w ∉ Pset := Finset.mem_compl.mp (hBP hwB)
        let f : Fin n → Fin N := fun i ↦ if hi : i.1 = 0 then w else φ ⟨i.1 - 1, by omega⟩
        have hf_inj : Function.Injective f := fun i j hij ↦ by
          by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
          · exact Fin.ext (hi.trans hj.symm)
          · simp only [f, hi, hj, ↓reduceDIte] at hij
            exact (hw_notP (hij.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
          · simp only [f, hi, hj, ↓reduceDIte] at hij
            exact (hw_notP (hij ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
          · simp only [f, hi, hj, ↓reduceDIte] at hij
            have hv := congrArg Fin.val (φ.injective hij); dsimp at hv
            exact Fin.ext (by omega)
        refine hnoPn ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, hf_inj⟩⟩
        rw [pathGraph_adj] at hij
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
        · omega
        · have hj_eq : j.1 - 1 = 0 := by omega
          simp only [f, hi, hj, ↓reduceDIte]
          have hφ_eq : φ ⟨j.1 - 1, by omega⟩ = v₁ := congrArg φ (Fin.ext hj_eq)
          exact (hφ_eq ▸ hadj).symm
        · have hi_eq : i.1 - 1 = 0 := by omega
          simp only [f, hi, hj, ↓reduceDIte]
          have hφ_eq : φ ⟨i.1 - 1, by omega⟩ = v₁ := congrArg φ (Fin.ext hi_eq)
          rwa [hφ_eq]
        · simp only [f, hi, hj, ↓reduceDIte]
          exact φ.toHom.map_adj (pathGraph_adj.mpr (by dsimp; omega))
      have hv₂_notA : v₂ ∉ A := fun h ↦ Finset.mem_compl.mp (hAP h) hv₂_mem
      have hv₁_notB : v₁ ∉ B := fun h ↦ Finset.mem_compl.mp (hBP h) hv₁_mem
      have hdisj_ins : Disjoint (insert v₂ A) (insert v₁ B) := by
        rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
        refine ⟨notMem_insert_of_ne hv₁₂.symm (fun h ↦ Finset.mem_compl.mp (hBP h) hv₂_mem),
          fun h ↦ Finset.mem_compl.mp (hAP h) hv₁_mem, hAB⟩
      exact hno2Km (cliqueUnion_two_isContained_compl_of_disjoint_indepSets hdisj_ins
        (by rw [Finset.card_insert_of_notMem hv₂_notA, hAcard])
        (by rw [Finset.card_insert_of_notMem hv₁_notB, hBcard])
        (isIndepSet_insert_of_forall_not_adj hAi hnot_v₂)
        (isIndepSet_insert_of_forall_not_adj hBi hnot_v₁))
  have hlb : (n - 1) * (m - 1) + 2 ≤
      edgeRamseyNumber₂ (pathGraph n) (cliqueUnion (fun _ : Fin 2 ↦ m)) := by
    have hb := htree.connected.burr_le_edgeRamseyNumber₂
      (H := cliqueUnion (fun _ : Fin 2 ↦ m))
      (by rw [chromaticSurplus_cliqueUnion_two (by omega), Nat.card_fin]; omega)
    rwa [Nat.card_fin, chromaticNumber_toNat_cliqueUnion_two,
      chromaticSurplus_cliqueUnion_two (by omega)] at hb
  exact le_antisymm hub_all hlb

/-- Every path graph `pathGraph n` with `3 ≤ n` is Ramsey-good for `2 K_m` (`2 ≤ m`). -/
theorem isRamseyGood_pathGraph_cliqueUnion_two {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) :
    (pathGraph n).IsRamseyGood (cliqueUnion (fun _ : Fin 2 ↦ m)) := by
  rw [isRamseyGood_iff]
  refine ⟨(isCaterpillar_pathGraph (by omega)).isTree.connected, ?_, ?_⟩
  · rw [chromaticSurplus_cliqueUnion_two (by omega), Nat.card_fin]; omega
  · rw [edgeRamseyNumber₂_pathGraph_cliqueUnion_two hn hm, Nat.card_fin,
      chromaticNumber_toNat_cliqueUnion_two, chromaticSurplus_cliqueUnion_two (by omega)]

end PathBaseCase

/-! ### 5. Main Theorem: Every Finite Tree of Order `n ≥ 3` is `2 K_m`-Good -/

section MainTheorem

private lemma edgeRamseyNumber₂_tree_cliqueUnion_two_le {V : Type*} [Finite V]
    (hn : 3 ≤ Nat.card V) {m : ℕ} (hm : 2 ≤ m) :
    ∀ {T : SimpleGraph V}, T.IsTree →
      edgeRamseyNumber₂ T (cliqueUnion (fun _ : Fin 2 ↦ m)) ≤ (Nat.card V - 1) * (m - 1) + 2 := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro T hT
    rw [hT.edgeRamseyNumber₂_cliqueUnion_two_two hn]
    omega
  | succ m hm ih =>
    intro T hT
    set n := Nat.card V with hn_def
    let P : SimpleGraph V → Prop := fun G ↦
      G.IsTree ∧ edgeRamseyNumber₂ G (cliqueUnion (fun _ : Fin 2 ↦ m + 1)) ≤ (n - 1) * m + 2
    have hstretch : IsStretchingPreserving P := by
      rw [isStretchingPreserving_iff]
      rintro G₁ G₂ hs ⟨_, hG₁⟩
      obtain ⟨a, ha⟩ := isStretched_iff.mp hs
      exact ⟨ha.isTree_right,
        edgeRamseyNumber₂_cliqueUnion_two_le_of_isStretchedAt hn (by omega) hn_def.symm
          (fun G hG ↦ ih hG) ha hG₁⟩
    have hexpand : IsExpandingPreserving P := by
      rw [isExpandingPreserving_iff]
      rintro G₁ G₂ he ⟨_, hG₁⟩
      obtain ⟨u, hu⟩ := isExpanded_iff.mp he
      exact ⟨hu.isTree_right,
        edgeRamseyNumber₂_cliqueUnion_two_le_of_isExpandedAt hn (by omega) hn_def.symm
          (fun G hG ↦ ih hG) hu hG₁⟩
    cases nonempty_fintype V
    let eV : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr (Nat.card_eq_fintype_card.symm.trans
      hn_def.symm))
    let PV : SimpleGraph V := (pathGraph n).comap eV
    have e_iso : PV ≃g pathGraph n := { toEquiv := eV, map_rel_iff' := Iff.rfl }
    have hPV_tree : PV.IsTree :=
      e_iso.isTree_iff.mpr (isCaterpillar_pathGraph (by omega)).isTree
    have hPPV : P PV := by
      refine ⟨hPV_tree, ?_⟩
      rw [edgeRamseyNumber₂_eq_of_iso e_iso Iso.refl,
        edgeRamseyNumber₂_pathGraph_cliqueUnion_two hn (by omega)]
      rfl
    exact (of_isStretchingPreserving_of_isExpandingPreserving
      hPV_tree hT hstretch hexpand hPPV).2

/-- **Hu–Peng tree versus `2 K_m` Ramsey theorem.** For every finite tree `T` on at least `3`
vertices and every `m ≥ 2`,
`edgeRamseyNumber₂ T (cliqueUnion (fun _ : Fin 2 ↦ m)) = (Nat.card V - 1) * (m - 1) + 2`. -/
theorem edgeRamseyNumber₂_cliqueUnion_two_of_isTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Nat.card V) {m : ℕ} (hm : 2 ≤ m) :
    edgeRamseyNumber₂ T (cliqueUnion (fun _ : Fin 2 ↦ m)) = (Nat.card V - 1) * (m - 1) + 2 := by
  have hlb := hT.connected.burr_le_edgeRamseyNumber₂
    (H := cliqueUnion (fun _ : Fin 2 ↦ m))
    (by rw [chromaticSurplus_cliqueUnion_two (by omega)]; omega)
  rw [chromaticNumber_toNat_cliqueUnion_two,
    chromaticSurplus_cliqueUnion_two (by omega)] at hlb
  exact le_antisymm (edgeRamseyNumber₂_tree_cliqueUnion_two_le hn hm hT) hlb

/-- Every finite tree `T` on at least `3` vertices is Ramsey-good for `2 K_m` (`m ≥ 2`). -/
theorem isRamseyGood_cliqueUnion_two_of_isTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Nat.card V) {m : ℕ} (hm : 2 ≤ m) :
    T.IsRamseyGood (cliqueUnion (fun _ : Fin 2 ↦ m)) := by
  rw [isRamseyGood_iff]
  refine ⟨hT.connected, ?_, ?_⟩
  · rw [chromaticSurplus_cliqueUnion_two (by omega)]; omega
  · rw [edgeRamseyNumber₂_cliqueUnion_two_of_isTree hT hn hm,
      chromaticNumber_toNat_cliqueUnion_two, chromaticSurplus_cliqueUnion_two (by omega)]

/-- For every finite tree `T` on at least `3` vertices and every `m ≥ 2`,
`edgeRamseyNumber₂ T ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin m))) =
(Nat.card V - 1) * (m - 1) + 2`. -/
theorem edgeRamseyNumber₂_sum_top_self_of_isTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Nat.card V) {m : ℕ} (hm : 2 ≤ m) :
    edgeRamseyNumber₂ T ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin m))) =
      (Nat.card V - 1) * (m - 1) + 2 := by
  rw [← edgeRamseyNumber₂_eq_of_iso Iso.refl (cliqueUnionTwoIsoSumTop m),
    edgeRamseyNumber₂_cliqueUnion_two_of_isTree hT hn hm]

/-- Every finite tree `T` on at least `3` vertices is Ramsey-good for the disjoint union
`(⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin m))` (`m ≥ 2`). -/
theorem isRamseyGood_sum_top_self_of_isTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Nat.card V) {m : ℕ} (hm : 2 ≤ m) :
    T.IsRamseyGood ((⊤ : SimpleGraph (Fin m)) ⊕g (⊤ : SimpleGraph (Fin m))) :=
  (Iso.isRamseyGood_iff Iso.refl (cliqueUnionTwoIsoSumTop m)).mp
    (isRamseyGood_cliqueUnion_two_of_isTree hT hn hm)

end MainTheorem

/-! ### 6. Concrete Non-Path Witness (`K_{1,3}` versus `2 K_3`) -/

section Witness

/-- Concrete evaluation `R(K_{1,3}, 2 K_3) = 8` on the non-path claw tree `clawGraph 3`. -/
theorem edgeRamseyNumber₂_clawGraph_three_cliqueUnion_two_three :
    edgeRamseyNumber₂ (clawGraph 3) (cliqueUnion (fun _ : Fin 2 ↦ 3)) = 8 := by
  have hcard : Nat.card (Option (Fin 3)) = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [edgeRamseyNumber₂_cliqueUnion_two_of_isTree (isTree_clawGraph 3) (by omega) (by decide),
    hcard]

/-- The claw graph `clawGraph 3` is Ramsey-good for `2 K_3`. -/
theorem isRamseyGood_clawGraph_three_cliqueUnion_two_three :
    (clawGraph 3).IsRamseyGood (cliqueUnion (fun _ : Fin 2 ↦ 3)) :=
  isRamseyGood_cliqueUnion_two_of_isTree (isTree_clawGraph 3)
    (by rw [Nat.card_eq_fintype_card]; decide) (by decide)

end Witness

end Papers.arxiv_2201_04884
