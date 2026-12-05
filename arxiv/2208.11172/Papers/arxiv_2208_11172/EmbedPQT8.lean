module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aymen Takie Eddine Selmi, Mohamed Faouzi
   Zerarka, Abdelhakim Cheriet, "Dilation two embedding one-by-one particular sub-quadtree into
   M-dimentional crossed cubes", arXiv:2208.11172, https://arxiv.org/abs/2208.11172. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11172.EmbedPQT5

import Mathlib.Tactic.FinCases

/-!
# Explicit `31`-Block Dilation-`2` Embedding `PQT_8 ↪ CQ_12`

This module constructs the base embedding `embedPQT8 : GraphEmbedding (pqtGraph 8)
(crossedCubeGraph 12)` (`arXiv:2208.11172`, Theorems 1 & 2 base `n = 8`, `main.tex:434-485,
683-757`), packing all `3,280` vertices of `PQT_8` into `CQ_12` with dilation exactly `2` and
root at `0^{12}`.

Each of the `27` sub-`PQT_5` subtrees of `PQT_8` — together with every routed path of its internal
edges — is wholly contained inside its own disjoint sub-`CQ_7` of `CQ_12`
(`embedPQT8_subPQT5_vertex`, `embedPQT8_subPQT5_route`, `embedPQT8SubCQ7Prefix_injective`),
directly yielding the `n = 8` step of Lemma 4 (`main.tex:630-631`).
-/

public section

namespace Papers.arxiv_2208_11172

open SimpleGraph

/-- Level-1 block prefixes `r_i ∈ {1, 2, 24}` in the `31`-block `PQT_8 ↪ CQ_12` decomposition. -/
def pqt8Level1Block (i : Fin 3) : ℕ :=
  match i.1 with
  | 0 => 1
  | 1 => 2
  | _ => 24

/-- Distinct `5`-bit sub-`CQ_7` block indices (`< 32`) for the `27` sub-`PQT_5` subtrees of
`PQT_8`. For each `(i, j)`, `k = 0` is the center `c_{i,j}` (whose unused offset `1` hosts
level-2 vertex `0ij`), and `k = 1, 2` are its two `CQ_12`-adjacent neighbor blocks `a_{i,j},
b_{i,j}`. -/
def pqt8SubBlock (i j k : Fin 3) : ℕ :=
  match i.1, j.1, k.1 with
  | 0, 0, 0 => 5
  | 0, 0, 1 => 21
  | 0, 0, _ => 13
  | 0, 1, 0 => 9
  | 0, 1, 1 => 8
  | 0, 1, _ => 11
  | 0, _, 0 => 17
  | 0, _, 1 => 19
  | 0, _, _ => 25
  | 1, 0, 0 => 3
  | 1, 0, 1 => 15
  | 1, 0, _ => 23
  | 1, 1, 0 => 6
  | 1, 1, 1 => 4
  | 1, 1, _ => 7
  | 1, _, 0 => 14
  | 1, _, 1 => 10
  | 1, _, _ => 12
  | _, 0, 0 => 16
  | _, 0, 1 => 18
  | _, 0, _ => 20
  | _, 1, 0 => 26
  | _, 1, 1 => 22
  | _, 1, _ => 27
  | _, _, 0 => 28
  | _, _, 1 => 29
  | _, _, _ => 30

private theorem pqt8Level1Block_lt : ∀ i : Fin 3, pqt8Level1Block i < 32 := by decide
private theorem pqt8SubBlock_lt : ∀ i j k : Fin 3, pqt8SubBlock i j k < 32 := by decide
private theorem pqt8Level1Block_ne_zero : ∀ i : Fin 3, pqt8Level1Block i ≠ 0 := by decide
private theorem pqt8Level1Block_inj :
    ∀ i₁ i₂ : Fin 3, pqt8Level1Block i₁ = pqt8Level1Block i₂ → i₁ = i₂ := by decide
private theorem pqt8SubBlock_ne_zero : ∀ i j k : Fin 3, pqt8SubBlock i j k ≠ 0 := by decide
private theorem pqt8SubBlock_ne_level1 :
    ∀ i j k r : Fin 3, pqt8SubBlock i j k ≠ pqt8Level1Block r := by decide
private theorem pqt8SubBlock_inj :
    ∀ i₁ j₁ k₁ i₂ j₂ k₂ : Fin 3,
      pqt8SubBlock i₁ j₁ k₁ = pqt8SubBlock i₂ j₂ k₂ → i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by decide

/-- Vertex mapping `PQT_8 → CQ_12`. -/
def embedPQT8Fun (v : PQTVertex 8) : Fin 12 → Bool :=
  match hp : v.path with
  | [] => concatBits (ofNatBits 5 0) (allZeros 7)
  | [i] => concatBits (ofNatBits 5 (pqt8Level1Block i)) (allZeros 7)
  | [i, j] => concatBits (ofNatBits 5 (pqt8SubBlock i j ⟨0, by omega⟩)) (ofNatBits 7 1)
  | i :: j :: k :: rest =>
    let s : PQTVertex 5 := ⟨rest, by
      have h := v.length_lt; rw [hp] at h; simp at h; omega⟩
    concatBits (ofNatBits 5 (pqt8SubBlock i j k)) (embedPQT5Fun s)

theorem embedPQT8Fun_root :
    embedPQT8Fun (KAryTreeVertex.root (by omega : 1 ≤ 8)) = allZeros 12 := by
  unfold embedPQT8Fun
  split
  · simp
  · rename_i h; rw [KAryTreeVertex.path_root] at h; cases h
  · rename_i h; rw [KAryTreeVertex.path_root] at h; cases h
  · rename_i h; rw [KAryTreeVertex.path_root] at h; cases h

theorem embedPQT8Fun_subPQT5 (pref : Fin 3 → Fin 3) (s : PQTVertex 5) :
    embedPQT8Fun (subPQT5Embedding (by omega : 5 ≤ 8) pref s) =
      concatBits (ofNatBits 5 (pqt8SubBlock (pref 0) (pref 1) (pref 2))) (embedPQT5.toFun s) := by
  have hpath : (subPQT5Embedding (by omega : 5 ≤ 8) pref s).path =
      pref 0 :: pref 1 :: pref 2 :: s.path := by
    rw [subPQT5Embedding_path]
    simp [List.ofFn_succ]
  rw [embedPQT5_toFun]
  unfold embedPQT8Fun
  split
  · rename_i h; rw [hpath] at h; cases h
  · rename_i h; rw [hpath] at h; cases h
  · rename_i h; rw [hpath] at h; cases h
  · rename_i i j k rest h
    rw [hpath] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using h
    rfl

/-- `embedPQT8Fun` is injective on all `3,280` vertices of `PQT_8`. -/
theorem embedPQT8Fun_injective : Function.Injective embedPQT8Fun := by
  intro u v huv
  rcases u with ⟨pu, hpu⟩
  rcases v with ⟨pv, hpv⟩
  have htop_eq : ∀ {a b : ℕ}, a < 32 → b < 32 → ofNatBits 5 a = ofNatBits 5 b → a = b :=
    fun ha hb h ↦ ofNatBits_injective (m := 5) ha hb h
  match pu, pv with
  | [], [] => rfl
  | [], [i] =>
    obtain ⟨ht, _⟩ := concatBits_inj huv
    exact absurd (htop_eq (by decide) (pqt8Level1Block_lt i) ht).symm (pqt8Level1Block_ne_zero i)
  | [], [i, j] =>
    obtain ⟨ht, _⟩ := concatBits_inj huv
    exact absurd (htop_eq (by decide) (pqt8SubBlock_lt i j 0) ht).symm (pqt8SubBlock_ne_zero i j 0)
  | [], i :: j :: k :: rest =>
    obtain ⟨ht, _⟩ := concatBits_inj huv
    exact absurd (htop_eq (by decide) (pqt8SubBlock_lt i j k) ht).symm (pqt8SubBlock_ne_zero i j k)
  | [i], [] =>
    obtain ⟨ht, _⟩ := concatBits_inj huv
    exact absurd (htop_eq (pqt8Level1Block_lt i) (by decide) ht) (pqt8Level1Block_ne_zero i)
  | [i₁], [i₂] =>
    obtain ⟨ht, _⟩ := concatBits_inj huv
    have hi := pqt8Level1Block_inj i₁ i₂
      (htop_eq (pqt8Level1Block_lt i₁) (pqt8Level1Block_lt i₂) ht)
    subst hi; rfl
  | [i₁], [i₂, j₂] =>
    obtain ⟨ht, _⟩ := concatBits_inj huv
    exact absurd (htop_eq (pqt8Level1Block_lt i₁) (pqt8SubBlock_lt i₂ j₂ 0) ht).symm
      (pqt8SubBlock_ne_level1 i₂ j₂ 0 i₁)
  | [i₁], i₂ :: j₂ :: k₂ :: rest =>
    obtain ⟨ht, _⟩ := concatBits_inj huv
    exact absurd (htop_eq (pqt8Level1Block_lt i₁) (pqt8SubBlock_lt i₂ j₂ k₂) ht).symm
      (pqt8SubBlock_ne_level1 i₂ j₂ k₂ i₁)
  | [i, j], [] =>
    obtain ⟨ht, _⟩ := concatBits_inj huv
    exact absurd (htop_eq (pqt8SubBlock_lt i j 0) (by decide) ht) (pqt8SubBlock_ne_zero i j 0)
  | [i₁, j₁], [i₂] =>
    obtain ⟨ht, _⟩ := concatBits_inj huv
    exact absurd (htop_eq (pqt8SubBlock_lt i₁ j₁ 0) (pqt8Level1Block_lt i₂) ht)
      (pqt8SubBlock_ne_level1 i₁ j₁ 0 i₂)
  | [i₁, j₁], [i₂, j₂] =>
    obtain ⟨ht, _⟩ := concatBits_inj huv
    obtain ⟨rfl, rfl, _⟩ := pqt8SubBlock_inj i₁ j₁ 0 i₂ j₂ 0
      (htop_eq (pqt8SubBlock_lt i₁ j₁ 0) (pqt8SubBlock_lt i₂ j₂ 0) ht)
    rfl
  | [i₁, j₁], i₂ :: j₂ :: k₂ :: rest =>
    obtain ⟨_, hl⟩ := concatBits_inj huv
    have hne := embedPQT5_ne_one ⟨rest, by simp at hpv; omega⟩
    rw [embedPQT5_toFun] at hne
    exact absurd hl.symm hne
  | i :: j :: k :: rest, [] =>
    obtain ⟨ht, _⟩ := concatBits_inj huv
    exact absurd (htop_eq (pqt8SubBlock_lt i j k) (by decide) ht) (pqt8SubBlock_ne_zero i j k)
  | i₁ :: j₁ :: k₁ :: rest, [i₂] =>
    obtain ⟨ht, _⟩ := concatBits_inj huv
    exact absurd (htop_eq (pqt8SubBlock_lt i₁ j₁ k₁) (pqt8Level1Block_lt i₂) ht)
      (pqt8SubBlock_ne_level1 i₁ j₁ k₁ i₂)
  | i₁ :: j₁ :: k₁ :: rest, [i₂, j₂] =>
    obtain ⟨_, hl⟩ := concatBits_inj huv
    have hne := embedPQT5_ne_one ⟨rest, by simp at hpu; omega⟩
    rw [embedPQT5_toFun] at hne
    exact absurd hl hne
  | i₁ :: j₁ :: k₁ :: r₁, i₂ :: j₂ :: k₂ :: r₂ =>
    obtain ⟨ht, hl⟩ := concatBits_inj huv
    obtain ⟨rfl, rfl, rfl⟩ := pqt8SubBlock_inj i₁ j₁ k₁ i₂ j₂ k₂
      (htop_eq (pqt8SubBlock_lt i₁ j₁ k₁) (pqt8SubBlock_lt i₂ j₂ k₂) ht)
    have hr := congrArg KAryTreeVertex.path (embedPQT5Fun_injective hl)
    dsimp only at hr
    exact KAryTreeVertex.ext (by simp [hr])

private theorem concatBits_zero7 (p : ℕ) :
    concatBits (ofNatBits 5 p) (allZeros 7) = ofNatBits 12 (p <<< 7) := by
  rw [← ofNatBits_zero 7, concatBits_ofNatBits p 0 (by decide)]
  simp

private theorem adj_block0 {p q : ℕ} (d : Fin 12)
    (h : ∀ j : Fin 12,
      (if j = d then !((p <<< 7).testBit j.1)
       else if j.1 < d.1 ∧ j.1 % 2 = 1 then
         (p <<< 7).testBit j.1 != (p <<< 7).testBit (j.1 - 1)
       else (p <<< 7).testBit j.1) = (q <<< 7).testBit j.1) :
    (crossedCubeGraph 12).Adj
      (concatBits (ofNatBits 5 p) (allZeros 7))
      (concatBits (ofNatBits 5 q) (allZeros 7)) := by
  rw [concatBits_zero7, concatBits_zero7]
  exact adj_ofNatBits_of_nbr d h

private theorem adj_block_zero_one (p : ℕ) :
    (crossedCubeGraph 12).Adj
      (concatBits (ofNatBits 5 p) (allZeros 7))
      (concatBits (ofNatBits 5 p) (ofNatBits 7 1)) := by
  change (crossedCubeGraph (7 + 5)).Adj _ _
  rw [crossedCubeGraph_adj_concatBits, ← ofNatBits_zero 7]
  exact adj_ofNatBits_of_nbr 0 (by decide)

private theorem adj_r_c (i j : Fin 3) :
    (crossedCubeGraph 12).Adj
      (concatBits (ofNatBits 5 (pqt8Level1Block i)) (allZeros 7))
      (concatBits (ofNatBits 5 (pqt8SubBlock i j ⟨0, by omega⟩)) (allZeros 7)) := by
  fin_cases i <;> fin_cases j
  · exact adj_block0 9 (by decide)
  · exact adj_block0 10 (by decide)
  · exact adj_block0 11 (by decide)
  · exact adj_block0 7 (by decide)
  · exact adj_block0 9 (by decide)
  · exact adj_block0 10 (by decide)
  · exact adj_block0 10 (by decide)
  · exact adj_block0 8 (by decide)
  · exact adj_block0 9 (by decide)

private theorem adj_c_a (i j : Fin 3) :
    (crossedCubeGraph 12).Adj
      (concatBits (ofNatBits 5 (pqt8SubBlock i j ⟨0, by omega⟩)) (allZeros 7))
      (concatBits (ofNatBits 5 (pqt8SubBlock i j ⟨1, by omega⟩)) (allZeros 7)) := by
  fin_cases i <;> fin_cases j
  · exact adj_block0 11 (by decide)
  · exact adj_block0 7 (by decide)
  · exact adj_block0 8 (by decide)
  · exact adj_block0 10 (by decide)
  · exact adj_block0 8 (by decide)
  · exact adj_block0 9 (by decide)
  · exact adj_block0 8 (by decide)
  · exact adj_block0 10 (by decide)
  · exact adj_block0 7 (by decide)

private theorem adj_c_b (i j : Fin 3) :
    (crossedCubeGraph 12).Adj
      (concatBits (ofNatBits 5 (pqt8SubBlock i j ⟨0, by omega⟩)) (allZeros 7))
      (concatBits (ofNatBits 5 (pqt8SubBlock i j ⟨2, by omega⟩)) (allZeros 7)) := by
  fin_cases i <;> fin_cases j
  · exact adj_block0 10 (by decide)
  · exact adj_block0 8 (by decide)
  · exact adj_block0 10 (by decide)
  · exact adj_block0 11 (by decide)
  · exact adj_block0 7 (by decide)
  · exact adj_block0 8 (by decide)
  · exact adj_block0 9 (by decide)
  · exact adj_block0 7 (by decide)
  · exact adj_block0 8 (by decide)

private theorem adj_block0_0_1 :
    (crossedCubeGraph 12).Adj
      (concatBits (ofNatBits 5 0) (allZeros 7))
      (concatBits (ofNatBits 5 1) (allZeros 7)) :=
  adj_block0 7 (by decide)

private theorem adj_block0_0_2 :
    (crossedCubeGraph 12).Adj
      (concatBits (ofNatBits 5 0) (allZeros 7))
      (concatBits (ofNatBits 5 2) (allZeros 7)) :=
  adj_block0 8 (by decide)

private theorem adj_block0_0_8 :
    (crossedCubeGraph 12).Adj
      (concatBits (ofNatBits 5 0) (allZeros 7))
      (concatBits (ofNatBits 5 8) (allZeros 7)) :=
  adj_block0 10 (by decide)

private theorem adj_block0_8_24 :
    (crossedCubeGraph 12).Adj
      (concatBits (ofNatBits 5 8) (allZeros 7))
      (concatBits (ofNatBits 5 24) (allZeros 7)) :=
  adj_block0 11 (by decide)

/-- Oriented parent-to-child simple paths of length `≤ 2` in `CQ_12` for all `3,279` edges of
`PQT_8`. Edges inside any sub-`PQT_5` lift directly from `embedPQT5` through
`concatBitsEmbedding`, staying wholly within the corresponding sub-`CQ_7`. -/
private noncomputable def pqt8ChildWalk (u v : PQTVertex 8) (c : Fin 3)
    (hc : v.path = u.path ++ [c]) :
    (crossedCubeGraph 12).Walk (embedPQT8Fun u) (embedPQT8Fun v) :=
  match hu : u.path with
  | [] =>
    have hfu : concatBits (ofNatBits 5 0) (allZeros 7) = embedPQT8Fun u := by
      unfold embedPQT8Fun; split <;> simp_all
    match hcv : c.1 with
    | 0 =>
      have hfv : concatBits (ofNatBits 5 1) (allZeros 7) = embedPQT8Fun v := by
        have hv : v.path = [c] := by simp [hc, hu]
        unfold embedPQT8Fun; split <;> simp_all [pqt8Level1Block]
      (Walk.cons adj_block0_0_1 Walk.nil).copy hfu hfv
    | 1 =>
      have hfv : concatBits (ofNatBits 5 2) (allZeros 7) = embedPQT8Fun v := by
        have hv : v.path = [c] := by simp [hc, hu]
        unfold embedPQT8Fun; split <;> simp_all [pqt8Level1Block]
      (Walk.cons adj_block0_0_2 Walk.nil).copy hfu hfv
    | 2 =>
      have hfv : concatBits (ofNatBits 5 24) (allZeros 7) = embedPQT8Fun v := by
        have hv : v.path = [c] := by simp [hc, hu]
        unfold embedPQT8Fun; split <;> simp_all [pqt8Level1Block]
      (Walk.cons adj_block0_0_8 (Walk.cons adj_block0_8_24 Walk.nil)).copy hfu hfv
    | _ + 3 => absurd c.2 (by omega)
  | [i] =>
    have hfu : concatBits (ofNatBits 5 (pqt8Level1Block i)) (allZeros 7) = embedPQT8Fun u := by
      unfold embedPQT8Fun; split <;> simp_all
    have hfv : concatBits (ofNatBits 5 (pqt8SubBlock i c ⟨0, by omega⟩)) (ofNatBits 7 1) =
        embedPQT8Fun v := by
      have hv : v.path = [i, c] := by simp [hc, hu]
      unfold embedPQT8Fun; split <;> simp_all
    (Walk.cons (adj_r_c i c)
      (Walk.cons (adj_block_zero_one (pqt8SubBlock i c ⟨0, by omega⟩)) Walk.nil)).copy hfu hfv
  | [i, j] =>
    have h5root : ∀ h : ([] : List (Fin 3)).length < 5,
        embedPQT5Fun ⟨[], h⟩ = allZeros 7 := fun h ↦ by
      have heq : (⟨[], h⟩ : PQTVertex 5) = KAryTreeVertex.root (by omega : 1 ≤ 5) :=
        KAryTreeVertex.ext (by simp)
      rw [heq, ← embedPQT5_toFun]
      exact embedPQT5_root
    have hfu : concatBits (ofNatBits 5 (pqt8SubBlock i j ⟨0, by omega⟩)) (ofNatBits 7 1) =
        embedPQT8Fun u := by
      unfold embedPQT8Fun; split <;> simp_all
    match hcv : c.1 with
    | 0 =>
      have hc0 : c = ⟨0, by omega⟩ := Fin.ext hcv
      have hfv : concatBits (ofNatBits 5 (pqt8SubBlock i j ⟨0, by omega⟩)) (allZeros 7) =
          embedPQT8Fun v := by
        have hv : v.path = [i, j, ⟨0, by omega⟩] := by simp [hc, hu, hc0]
        unfold embedPQT8Fun
        split <;> simp_all
      (Walk.cons (adj_block_zero_one (pqt8SubBlock i j ⟨0, by omega⟩)).symm Walk.nil).copy hfu hfv
    | 1 =>
      have hc1 : c = ⟨1, by omega⟩ := Fin.ext hcv
      have hfv : concatBits (ofNatBits 5 (pqt8SubBlock i j ⟨1, by omega⟩)) (allZeros 7) =
          embedPQT8Fun v := by
        have hv : v.path = [i, j, ⟨1, by omega⟩] := by simp [hc, hu, hc1]
        unfold embedPQT8Fun
        split <;> simp_all
      (Walk.cons (adj_block_zero_one (pqt8SubBlock i j ⟨0, by omega⟩)).symm
        (Walk.cons (adj_c_a i j) Walk.nil)).copy hfu hfv
    | 2 =>
      have hc2 : c = ⟨2, by omega⟩ := Fin.ext hcv
      have hfv : concatBits (ofNatBits 5 (pqt8SubBlock i j ⟨2, by omega⟩)) (allZeros 7) =
          embedPQT8Fun v := by
        have hv : v.path = [i, j, ⟨2, by omega⟩] := by simp [hc, hu, hc2]
        unfold embedPQT8Fun
        split <;> simp_all
      (Walk.cons (adj_block_zero_one (pqt8SubBlock i j ⟨0, by omega⟩)).symm
        (Walk.cons (adj_c_b i j) Walk.nil)).copy hfu hfv
    | _ + 3 => absurd c.2 (by omega)
  | i :: j :: k :: rest =>
    let su : PQTVertex 5 := ⟨rest, by
      have := u.length_lt; rw [hu] at this; simp only [List.length_cons] at this; omega⟩
    let sv : PQTVertex 5 := ⟨rest ++ [c], by
      have := v.length_lt; rw [hc, hu] at this
      simp only [List.cons_append, List.length_cons, List.length_append] at this ⊢
      omega⟩
    have hadj5 : (pqtGraph 5).Adj su sv := karyTreeGraph_adj_iff.2 (Or.inl ⟨c, rfl⟩)
    let emb := concatBitsEmbedding (m := 7) (k := 5) (ofNatBits 5 (pqt8SubBlock i j k))
    have hfu : emb.toHom (embedPQT5.toFun su) = embedPQT8Fun u := by
      rw [concatBitsEmbedding_apply, embedPQT5_toFun]
      unfold embedPQT8Fun
      split
      · rename_i h; rw [hu] at h; cases h
      · rename_i h; rw [hu] at h; cases h
      · rename_i h; rw [hu] at h; cases h
      · rename_i i' j' k' rest' h
        rw [hu] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using h
        rfl
    have hfv : emb.toHom (embedPQT5.toFun sv) = embedPQT8Fun v := by
      have hv : v.path = i :: j :: k :: (rest ++ [c]) := by simp [hc, hu]
      rw [concatBitsEmbedding_apply, embedPQT5_toFun]
      unfold embedPQT8Fun
      split
      · rename_i h; rw [hv] at h; cases h
      · rename_i h; rw [hv] at h; cases h
      · rename_i h; rw [hv] at h; cases h
      · rename_i i' j' k' rest' h
        rw [hv] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using h
        rfl
    ((embedPQT5.route hadj5).map emb.toHom).copy hfu hfv

private theorem pqt8ChildWalk_isPath (u v : PQTVertex 8) (c : Fin 3)
    (hc : v.path = u.path ++ [c]) : (pqt8ChildWalk u v c hc).IsPath := by
  rcases u with ⟨pu, hpu⟩
  match pu with
  | [] =>
    rcases c with ⟨cv, hcv⟩
    match cv with
    | 0 => dsimp only [pqt8ChildWalk]; exact walk_copy_isPath (walk_cons_nil_isPath _) _ _
    | 1 => dsimp only [pqt8ChildWalk]; exact walk_copy_isPath (walk_cons_nil_isPath _) _ _
    | 2 =>
      dsimp only [pqt8ChildWalk]
      refine walk_copy_isPath (walk_two_isPath _ _ ?_) _ _
      intro h
      obtain ⟨ht, _⟩ := concatBits_inj h
      have heq := ofNatBits_injective (m := 5) (by decide) (by decide) ht
      omega
    | _ + 3 => omega
  | [i] =>
    dsimp only [pqt8ChildWalk]
    refine walk_copy_isPath (walk_two_isPath _ _ ?_) _ _
    intro h
    obtain ⟨ht, _⟩ := concatBits_inj h
    have heq := ofNatBits_injective (pqt8Level1Block_lt i) (pqt8SubBlock_lt i c 0) ht
    exact pqt8SubBlock_ne_level1 i c 0 i heq.symm
  | [i, j] =>
    rcases c with ⟨cv, hcv⟩
    match cv with
    | 0 => dsimp only [pqt8ChildWalk]; exact walk_copy_isPath (walk_cons_nil_isPath _) _ _
    | 1 =>
      dsimp only [pqt8ChildWalk]
      refine walk_copy_isPath (walk_two_isPath _ _ ?_) _ _
      intro h
      obtain ⟨ht, _⟩ := concatBits_inj h
      have heq := ofNatBits_injective (pqt8SubBlock_lt i j 0) (pqt8SubBlock_lt i j 1) ht
      have h01 := (pqt8SubBlock_inj i j 0 i j 1 heq).2.2
      simp at h01
    | 2 =>
      dsimp only [pqt8ChildWalk]
      refine walk_copy_isPath (walk_two_isPath _ _ ?_) _ _
      intro h
      obtain ⟨ht, _⟩ := concatBits_inj h
      have heq := ofNatBits_injective (pqt8SubBlock_lt i j 0) (pqt8SubBlock_lt i j 2) ht
      have h02 := (pqt8SubBlock_inj i j 0 i j 2 heq).2.2
      simp at h02
    | _ + 3 => omega
  | i :: j :: k :: rest =>
    dsimp only [pqt8ChildWalk]
    exact walk_copy_isPath
      (walk_map_isPath_of_injective
        (concatBitsEmbedding (m := 7) (k := 5) (ofNatBits 5 (pqt8SubBlock i j k))).toHom
        (concatBitsEmbedding (m := 7) (k := 5) (ofNatBits 5 (pqt8SubBlock i j k))).injective
        (embedPQT5.route_isPath _))
      _ _

private theorem pqt8ChildWalk_length (u v : PQTVertex 8) (c : Fin 3)
    (hc : v.path = u.path ++ [c]) : (pqt8ChildWalk u v c hc).length ≤ 2 := by
  rcases u with ⟨pu, hpu⟩
  match pu with
  | [] =>
    rcases c with ⟨cv, hcv⟩
    match cv with
    | 0 | 1 | 2 => simp [pqt8ChildWalk]
    | _ + 3 => omega
  | [i] => simp [pqt8ChildWalk]
  | [i, j] =>
    rcases c with ⟨cv, hcv⟩
    match cv with
    | 0 | 1 | 2 => simp [pqt8ChildWalk]
    | _ + 3 => omega
  | i :: j :: k :: rest =>
    dsimp only [pqt8ChildWalk]
    rw [Walk.length_copy, Walk.length_map]
    exact (GraphEmbedding.hasRouteDilationLe_iff.1 embedPQT5_hasRouteDilationLe) _

/-- Explicit dilation-`2` embedding `PQT_8 ↪ CQ_12` (Theorem 1 & Theorem 2 base case). -/
noncomputable def embedPQT8 : GraphEmbedding (pqtGraph 8) (crossedCubeGraph 12) :=
  mkPQTGraphEmbedding embedPQT8Fun embedPQT8Fun_injective pqt8ChildWalk pqt8ChildWalk_isPath

@[simp]
theorem embedPQT8_toFun : embedPQT8.toFun = embedPQT8Fun :=
  mkPQTGraphEmbedding_toFun _ _ _ _

theorem embedPQT8_root :
    embedPQT8.toFun (KAryTreeVertex.root (by omega : 1 ≤ 8)) = allZeros 12 := by
  rw [embedPQT8_toFun]; exact embedPQT8Fun_root

theorem embedPQT8_hasRouteDilationLe : embedPQT8.HasRouteDilationLe 2 :=
  mkPQTGraphEmbedding_hasRouteDilationLe _ _ _ _ pqt8ChildWalk_length

/-- Exact dilation of `embedPQT8` is `2`, achieved on edge `0 — 03` (`0^{12}` to `24 <<< 7`). -/
theorem embedPQT8_dilation_eq_two :
    embeddingDilation (pqtGraph 8) (crossedCubeGraph 12) embedPQT8.toFun = 2 := by
  apply embeddingDilation_eq_of_le_of_exists
  · exact embedPQT8.embeddingDilation_le embedPQT8_hasRouteDilationLe
  · refine ⟨⟨[], by simp⟩, ⟨[⟨2, by omega⟩], by simp⟩,
      karyTreeGraph_adj_iff.2 (Or.inl ⟨⟨2, by omega⟩, rfl⟩), ?_⟩
    have h0 : embedPQT8.toFun ⟨[], by simp⟩ = ofNatBits 12 0 := by
      rw [embedPQT8_toFun]; simp [embedPQT8Fun]
    have h2 : embedPQT8.toFun ⟨[⟨2, by omega⟩], by simp⟩ = ofNatBits 12 (24 <<< 7) := by
      rw [embedPQT8_toFun]
      change concatBits (ofNatBits 5 24) (allZeros 7) = _
      exact concatBits_zero7 24
    rw [h0, h2]
    refine two_le_edist_of_ne_of_not_adj ?_ ?_
    · intro h
      have := ofNatBits_injective (m := 12) (by decide) (by decide) h
      omega
    · intro hadj
      obtain ⟨d, hd⟩ := crossedCubeGraph_adj_iff_exists_nbr.1 hadj
      have hdec : ∀ d'' : Fin 12, ∃ j : Fin 12,
          (if j = d'' then !((0 : ℕ).testBit j.1)
           else if j.1 < d''.1 ∧ j.1 % 2 = 1 then (0 : ℕ).testBit j.1 != (0 : ℕ).testBit (j.1 - 1)
           else (0 : ℕ).testBit j.1) ≠ (24 <<< 7).testBit j.1 := by decide
      obtain ⟨j, hj⟩ := hdec d
      have hne : crossedCubeNbr 12 (ofNatBits 12 0) d j ≠ ofNatBits 12 (24 <<< 7) j := by
        rw [crossedCubeNbr_apply]; simp only [ofNatBits_apply]; exact hj
      exact hne (congrFun hd.symm j)

/-- Top `5`-bit prefix identifying the sub-`CQ_7` of `CQ_12` assigned to each sub-`PQT_5` of
`PQT_8`. -/
def embedPQT8SubCQ7Prefix (pref : Fin 3 → Fin 3) : Fin 5 → Bool :=
  ofNatBits 5 (pqt8SubBlock (pref 0) (pref 1) (pref 2))

theorem embedPQT8SubCQ7Prefix_injective : Function.Injective embedPQT8SubCQ7Prefix := by
  intro p₁ p₂ h
  have heq := ofNatBits_injective (m := 5) (pqt8SubBlock_lt _ _ _) (pqt8SubBlock_lt _ _ _) h
  obtain ⟨h0, h1, h2⟩ := pqt8SubBlock_inj _ _ _ _ _ _ heq
  funext i; fin_cases i <;> assumption

/-- Every vertex of a sub-`PQT_5` of `PQT_8` lies in its assigned sub-`CQ_7` of `CQ_12`. -/
theorem embedPQT8_subPQT5_vertex (pref : Fin 3 → Fin 3) (s : PQTVertex 5) :
    InSubCQ (by omega : 7 ≤ 12) (embedPQT8SubCQ7Prefix pref)
      (embedPQT8.toFun (subPQT5Embedding (by omega : 5 ≤ 8) pref s)) := by
  rw [inSubCQ_iff]
  intro j
  rw [embedPQT8_toFun, embedPQT8Fun_subPQT5]
  exact concatBits_top _ _ j

/-- Every edge inside any sub-`PQT_5` of `PQT_8` is routed by `embedPQT8` wholly inside the same
sub-`CQ_7` of `CQ_12` (Lemma 4 at `n = 8`). -/
theorem embedPQT8_subPQT5_route (pref : Fin 3 → Fin 3) {u v : PQTVertex 5}
    (h : (pqtGraph 5).Adj u v)
    (h' : (pqtGraph 8).Adj
      (subPQT5Embedding (by omega : 5 ≤ 8) pref u)
      (subPQT5Embedding (by omega : 5 ≤ 8) pref v)) :
    ∀ x ∈ (embedPQT8.route h').support,
      InSubCQ (by omega : 7 ≤ 12) (embedPQT8SubCQ7Prefix pref) x := by
  have hchild : ∀ (u₀ v₀ : PQTVertex 5) (c : Fin 3) (hc : v₀.path = u₀.path ++ [c])
      (hadj' : (pqtGraph 8).Adj
        (subPQT5Embedding (by omega : 5 ≤ 8) pref u₀)
        (subPQT5Embedding (by omega : 5 ≤ 8) pref v₀))
      (x : Fin 12 → Bool),
      x ∈ (embedPQT8.route hadj').support →
      InSubCQ (by omega : 7 ≤ 12) (embedPQT8SubCQ7Prefix pref) x := by
    intro u₀ v₀ c hc hadj' x hx
    have hpu : (subPQT5Embedding (by omega : 5 ≤ 8) pref u₀).path =
        pref 0 :: pref 1 :: pref 2 :: u₀.path := by
      rw [subPQT5Embedding_path]; simp [List.ofFn_succ]
    have hpv : (subPQT5Embedding (by omega : 5 ≤ 8) pref v₀).path =
        (subPQT5Embedding (by omega : 5 ≤ 8) pref u₀).path ++ [c] := by
      rw [subPQT5Embedding_path, subPQT5Embedding_path, hc, List.append_assoc]
    rw [embedPQT8, mkPQTGraphEmbedding_route_child _ _ _ _ hpv hadj'] at hx
    unfold pqt8ChildWalk at hx
    split at hx
    · rename_i hnil; rw [hpu] at hnil; cases hnil
    · rename_i h1; rw [hpu] at h1; cases h1
    · rename_i h2; rw [hpu] at h2; cases h2
    · rename_i i j k rest h3
      rw [hpu] at h3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa using h3
      rw [Walk.support_copy] at hx
      obtain ⟨y, rfl⟩ := mem_support_map_concatBits _ _ hx
      rw [inSubCQ_iff]
      intro idx
      exact concatBits_top _ _ idx
  rcases karyTreeGraph_adj_iff.1 h with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact hchild u v c hc h'
  · intro x hx
    have hsym : embedPQT8.route h' = (embedPQT8.route h'.symm).reverse := by
      have := embedPQT8.route_symm h'.symm; simpa using this
    rw [hsym, Walk.support_reverse, List.mem_reverse] at hx
    exact hchild v u c hc h'.symm x hx

end Papers.arxiv_2208_11172
