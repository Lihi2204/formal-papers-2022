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

public import Papers.arxiv_2208_11172.Defs

import Mathlib.Tactic.FinCases

/-!
# Crossed-Cube Subcube Embeddings and the `+2` Inductive Lift

This module provides the structural crossed-cube tools needed to assemble embeddings of `PQT_n`
into `CQ_m` from `arXiv:2208.11172`:

* Bit-vector helpers (`allZeros`, `ofNatBits`, `concatBits`, `prependTwo`) compatible with the
  LSB-first `Fin m → Bool` indexing of `PaperLib.Combinatorics.SimpleGraph.CrossedCube`.
* `concatBitsEmbedding` and `prependTwoEmbedding`: fixing the top `k` (or `2`) bits in `CQ_{m+k}`
  yields an induced graph embedding `CQ_m ↪g CQ_{m+k}`, lifting paths and preserving `InSubCQ`.
* `mkPQTGraphEmbedding`: canonical construction of a symmetric `GraphEmbedding (pqtGraph n) H`
  from parent-to-child path routes.
* `liftPQTEmbeddingTwo`: the `C = ∅` inductive step (`main.tex:236-243, 368, 476-479, 628,
  716-719`) lifting a dilation-`2` root-at-zero embedding `PQT_n ↪ CQ_m` to a dilation-`2`
  root-at-zero embedding `PQT_{n+1} ↪ CQ_{m+2}`, preserving sub-`PQT_5`-in-sub-`CQ_7`
  containment for Lemma 4.
-/

public section

namespace Papers.arxiv_2208_11172

open SimpleGraph

/-! ### 1. Bit-Vector Encodings and Concatenation -/

/-- The all-zeros vertex `0^m` of `CQ_m`. -/
def allZeros (m : ℕ) : Fin m → Bool := fun _ ↦ false

@[simp]
theorem allZeros_apply (m : ℕ) (j : Fin m) : allZeros m j = false := by rfl

/-- Binary encoding of a natural number `x` as an `m`-bit vector (`j = 0` is the LSB). -/
def ofNatBits (m : ℕ) (x : ℕ) : Fin m → Bool := fun j ↦ x.testBit j.1

@[simp]
theorem ofNatBits_apply (m x : ℕ) (j : Fin m) : ofNatBits m x j = x.testBit j.1 := by rfl

@[simp]
theorem ofNatBits_zero (m : ℕ) : ofNatBits m 0 = allZeros m := by
  funext j; simp [ofNatBits, allZeros]

/-- `ofNatBits m` is injective on `{0, ..., 2^m - 1}`. -/
theorem ofNatBits_injective {m x y : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (h : ofNatBits m x = ofNatBits m y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact congrFun h ⟨i, hi⟩
  · have hx' : x < 2 ^ i := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    have hy' : y < 2 ^ i := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hx', Nat.testBit_lt_two_pow hy']

/-- Concatenate a top `k`-bit prefix `top` above a low `m`-bit suffix `low` to form a vertex of
`CQ_{m + k}`. -/
def concatBits {m k : ℕ} (top : Fin k → Bool) (low : Fin m → Bool) : Fin (m + k) → Bool :=
  fun j ↦ if hj : j.1 < m then low ⟨j.1, hj⟩ else top ⟨j.1 - m, by omega⟩

theorem concatBits_low {m k : ℕ} (top : Fin k → Bool) (low : Fin m → Bool) (j : Fin m) :
    concatBits top low ⟨j.1, by omega⟩ = low j := by
  simp [concatBits, j.2]

theorem concatBits_top {m k : ℕ} (top : Fin k → Bool) (low : Fin m → Bool) (j : Fin k) :
    concatBits top low ⟨m + j.1, by omega⟩ = top j := by
  have hnot : ¬ (m + j.1 < m) := by omega
  simp only [concatBits, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem concatBits_of_ge {m k : ℕ} (top : Fin k → Bool) (low : Fin m → Bool)
    (j : Fin (m + k)) (hj : m ≤ j.1) :
    concatBits top low j = top ⟨j.1 - m, by omega⟩ := by
  have hnot : ¬ (j.1 < m) := by omega
  simp only [concatBits, hnot, ↓reduceDIte]

/-- `concatBits` is jointly injective in both its top prefix and low suffix. -/
theorem concatBits_inj {m k : ℕ} {t₁ t₂ : Fin k → Bool} {l₁ l₂ : Fin m → Bool}
    (h : concatBits t₁ l₁ = concatBits t₂ l₂) : t₁ = t₂ ∧ l₁ = l₂ := by
  constructor
  · funext j
    have := congrFun h ⟨m + j.1, by omega⟩
    simpa [concatBits_top] using this
  · funext j
    have := congrFun h ⟨j.1, by omega⟩
    simpa [concatBits_low] using this

/-- `concatBits` of `allZeros` is `allZeros`. -/
@[simp]
theorem concatBits_allZeros (m k : ℕ) :
    concatBits (allZeros k) (allZeros m) = allZeros (m + k) := by
  funext j; simp only [concatBits, allZeros]; split_ifs <;> rfl

/-- `concatBits` agrees with bitwise shifting on `ofNatBits`. -/
theorem concatBits_ofNatBits {m k : ℕ} (p x : ℕ) (hx : x < 2 ^ m) :
    concatBits (ofNatBits k p) (ofNatBits m x) = ofNatBits (m + k) ((p <<< m) ||| x) := by
  funext j
  simp only [concatBits, ofNatBits, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hj : j.1 < m
  · have hge : ¬ (m ≤ j.1) := by omega
    simp [hj, hge]
  · have hge : m ≤ j.1 := by omega
    have hx' : x < 2 ^ j.1 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hge)
    simp [hj, hge, Nat.testBit_lt_two_pow hx']

/-- Prepend two top bits `(b₁, b₀)` (with `b₁` as MSB bit `m + 1` and `b₀` as bit `m`) to a
vertex `low` of `CQ_m`. -/
def prependTwo (b₁ b₀ : Bool) {m : ℕ} (low : Fin m → Bool) : Fin (m + 2) → Bool :=
  concatBits (fun i : Fin 2 ↦ if i.1 = 0 then b₀ else b₁) low

theorem prependTwo_low (b₁ b₀ : Bool) {m : ℕ} (low : Fin m → Bool) (j : Fin m) :
    prependTwo b₁ b₀ low ⟨j.1, by omega⟩ = low j :=
  concatBits_low _ low j

theorem prependTwo_mid (b₁ b₀ : Bool) {m : ℕ} (low : Fin m → Bool) :
    prependTwo b₁ b₀ low ⟨m, by omega⟩ = b₀ := by
  unfold prependTwo
  simpa using concatBits_top (fun i : Fin 2 ↦ if i.1 = 0 then b₀ else b₁) low ⟨0, by omega⟩

theorem prependTwo_high (b₁ b₀ : Bool) {m : ℕ} (low : Fin m → Bool) :
    prependTwo b₁ b₀ low ⟨m + 1, by omega⟩ = b₁ := by
  unfold prependTwo
  simpa using concatBits_top (fun i : Fin 2 ↦ if i.1 = 0 then b₀ else b₁) low ⟨1, by omega⟩

theorem prependTwo_inj {m : ℕ} {a₁ a₀ b₁ b₀ : Bool} {u v : Fin m → Bool}
    (h : prependTwo a₁ a₀ u = prependTwo b₁ b₀ v) : a₁ = b₁ ∧ a₀ = b₀ ∧ u = v := by
  obtain ⟨ht, hl⟩ := concatBits_inj h
  refine ⟨?_, ?_, hl⟩
  · simpa using congrFun ht ⟨1, by omega⟩
  · simpa using congrFun ht ⟨0, by omega⟩

@[simp]
theorem prependTwo_false_false_allZeros (m : ℕ) :
    prependTwo false false (allZeros m) = allZeros (m + 2) := by
  funext j
  simp only [prependTwo, concatBits, allZeros]
  split_ifs <;> rfl

/-! ### 2. Sub-Crossed-Cube Embeddings and Walk Lifting -/

/-- Fixing the top `k` bits of `CQ_{m + k}` preserves and reflects adjacency of `CQ_m`. -/
theorem crossedCubeGraph_adj_concatBits {m k : ℕ} (top : Fin k → Bool) {u v : Fin m → Bool} :
    (crossedCubeGraph (m + k)).Adj (concatBits top u) (concatBits top v) ↔
      (crossedCubeGraph m).Adj u v := by
  rw [crossedCubeGraph_adj_iff_dim_char, crossedCubeGraph_adj_iff_dim_char]
  constructor
  · rintro ⟨d, hhi, hne, hodd, hpr⟩
    have hdm : d.1 < m := by
      by_contra hge
      apply hne
      rw [concatBits_of_ge top u d (by omega), concatBits_of_ge top v d (by omega)]
    refine ⟨⟨d.1, hdm⟩, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have := hhi ⟨j.1, by omega⟩ hj
      simpa [concatBits_low] using this
    · have hne' : concatBits top u ⟨(⟨d.1, hdm⟩ : Fin m).1, by omega⟩ ≠
          concatBits top v ⟨(⟨d.1, hdm⟩ : Fin m).1, by omega⟩ := hne
      rwa [concatBits_low, concatBits_low] at hne'
    · intro ho hdpos
      have := hodd ho hdpos
      have h1 : (⟨d.1 - 1, by omega⟩ : Fin (m + k)) = ⟨(⟨d.1 - 1, by omega⟩ : Fin m).1, by omega⟩ :=
        rfl
      rw [h1, concatBits_low, concatBits_low] at this
      exact this
    · intro i hi
      have := hpr i hi
      have h1 : (⟨2 * i + 1, by omega⟩ : Fin (m + k)) =
          ⟨(⟨2 * i + 1, by omega⟩ : Fin m).1, by omega⟩ := rfl
      have h0 : (⟨2 * i, by omega⟩ : Fin (m + k)) =
          ⟨(⟨2 * i, by omega⟩ : Fin m).1, by omega⟩ := rfl
      rw [h1, h0, concatBits_low, concatBits_low, concatBits_low, concatBits_low] at this
      exact this
  · rintro ⟨d, hhi, hne, hodd, hpr⟩
    refine ⟨⟨d.1, by omega⟩, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjm : j.1 < m
      · have hj' : j = ⟨(⟨j.1, hjm⟩ : Fin m).1, by omega⟩ := rfl
        rw [hj', concatBits_low, concatBits_low]
        exact hhi ⟨j.1, hjm⟩ hj
      · rw [concatBits_of_ge top u j (by omega), concatBits_of_ge top v j (by omega)]
    · simpa [concatBits_low] using hne
    · intro ho hdpos
      have h1 : (⟨d.1 - 1, by omega⟩ : Fin (m + k)) = ⟨(⟨d.1 - 1, by omega⟩ : Fin m).1, by omega⟩ :=
        rfl
      rw [h1, concatBits_low, concatBits_low]
      exact hodd ho hdpos
    · intro i hi
      have hi' : 2 * i + 1 < d.1 := hi
      have hdm : d.1 < m := d.2
      have h1 : (⟨2 * i + 1, by omega⟩ : Fin (m + k)) =
          ⟨(⟨2 * i + 1, by omega⟩ : Fin m).1, by omega⟩ := rfl
      have h0 : (⟨2 * i, by omega⟩ : Fin (m + k)) =
          ⟨(⟨2 * i, by omega⟩ : Fin m).1, by omega⟩ := rfl
      rw [h1, h0, concatBits_low, concatBits_low, concatBits_low, concatBits_low]
      exact hpr i hi'

/-- Induced graph embedding of `CQ_m` into `CQ_{m + k}` with fixed top `k` bits `top`. -/
def concatBitsEmbedding {m k : ℕ} (top : Fin k → Bool) :
    crossedCubeGraph m ↪g crossedCubeGraph (m + k) where
  toFun := concatBits top
  inj' _ _ h := (concatBits_inj h).2
  map_rel_iff' := crossedCubeGraph_adj_concatBits top

@[simp]
theorem concatBitsEmbedding_apply {m k : ℕ} (top : Fin k → Bool) (x : Fin m → Bool) :
    (concatBitsEmbedding top).toHom x = concatBits top x := by rfl

/-- Induced graph embedding of `CQ_m` into `CQ_{m + 2}` with fixed top two bits `(b₁, b₀)`. -/
def prependTwoEmbedding (b₁ b₀ : Bool) (m : ℕ) :
    crossedCubeGraph m ↪g crossedCubeGraph (m + 2) :=
  concatBitsEmbedding (fun i : Fin 2 ↦ if i.1 = 0 then b₀ else b₁)

@[simp]
theorem prependTwoEmbedding_apply (b₁ b₀ : Bool) (m : ℕ) (x : Fin m → Bool) :
    (prependTwoEmbedding b₁ b₀ m).toHom x = prependTwo b₁ b₀ x := by rfl

/-- Mapping a simple path through an injective graph homomorphism preserves `IsPath`. -/
theorem walk_map_isPath_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    (p.map f).IsPath := by
  rw [Walk.isPath_def, Walk.support_map]
  exact hp.support_nodup.map hf

/-- Copying a simple path preserves `IsPath`. -/
theorem walk_copy_isPath {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    {p : G.Walk u v} (hp : p.IsPath) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsPath := by
  rw [Walk.isPath_def, Walk.support_copy]
  exact hp.support_nodup

/-- Every vertex on a walk lifted through `concatBitsEmbedding top` lies in the sub-`CQ_m` with
top bits `top`. -/
theorem mem_support_map_concatBits {m k : ℕ} (top : Fin k → Bool) {u v : Fin m → Bool}
    (w : (crossedCubeGraph m).Walk u v) {x : Fin (m + k) → Bool}
    (hx : x ∈ (w.map (concatBitsEmbedding top).toHom).support) :
    ∃ y : Fin m → Bool, x = concatBits top y := by
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact ⟨y, rfl⟩

/-- Reindexing `Fin m → Bool` along a dimension equality `h : m₁ = m₂` gives a graph isomorphism
`CQ_{m₁} ≃g CQ_{m₂}`. -/
def crossedCubeCastIso {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    crossedCubeGraph m₁ ≃g crossedCubeGraph m₂ := by
  subst h
  exact SimpleGraph.Iso.refl

/-- Transport a `GraphEmbedding` along an equality of crossed-cube dimensions. -/
def GraphEmbedding.castDim {V : Type*} {G : SimpleGraph V} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (e : GraphEmbedding G (crossedCubeGraph m₁)) :
    GraphEmbedding G (crossedCubeGraph m₂) := by
  subst h
  exact e

/-! ### 3. Root-to-Branch Adjacencies in `CQ_{m + 2}` -/

private theorem crossedCubeNbr_prependTwo_allZeros_low (m : ℕ) (a₁ a₂ b₁ b₂ : Bool)
    (d : Fin (m + 2)) (hd : m ≤ d.1) (j : Fin (m + 2)) (hjm : j.1 < m) :
    prependTwo b₁ b₂ (allZeros m) j =
      crossedCubeNbr (m + 2) (prependTwo a₁ a₂ (allZeros m)) d j := by
  rw [crossedCubeNbr_apply]
  have hne : j ≠ d := fun h ↦ by have := congrArg Fin.val h; omega
  have hj : j = ⟨(⟨j.1, hjm⟩ : Fin m).1, by omega⟩ := rfl
  simp only [hne, ↓reduceIte]
  split_ifs with hlt
  · have hj1 : (⟨j.1 - 1, by omega⟩ : Fin (m + 2)) =
        ⟨(⟨j.1 - 1, by omega⟩ : Fin m).1, by omega⟩ := rfl
    rw [hj, hj1, prependTwo_low, prependTwo_low, prependTwo_low]
    simp [allZeros]
  · rw [hj, prependTwo_low, prependTwo_low]

private theorem adj_prependTwo_flip_mid (m : ℕ) (b : Bool) :
    (crossedCubeGraph (m + 2)).Adj
      (prependTwo b false (allZeros m))
      (prependTwo b true (allZeros m)) := by
  rw [crossedCubeGraph_adj_iff_exists_nbr]
  refine ⟨⟨m, by omega⟩, ?_⟩
  funext j
  by_cases hjm : j.1 < m
  · exact crossedCubeNbr_prependTwo_allZeros_low m b false b true ⟨m, by omega⟩ (le_refl m) j hjm
  · rw [crossedCubeNbr_apply]
    by_cases hjeq : j.1 = m
    · have hj : j = ⟨m, by omega⟩ := Fin.ext hjeq
      rw [hj]; simp [prependTwo_mid]
    · have hj : j = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
      rw [hj]
      have hne : (⟨m + 1, by omega⟩ : Fin (m + 2)) ≠ ⟨m, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne, prependTwo_high]

/-- `00 0^m` is adjacent to `01 0^m` in `CQ_{m + 2}` (dimension `m`). -/
theorem adj_prependTwo_00_01 (m : ℕ) :
    (crossedCubeGraph (m + 2)).Adj
      (prependTwo false false (allZeros m))
      (prependTwo false true (allZeros m)) :=
  adj_prependTwo_flip_mid m false

/-- `00 0^m` is adjacent to `10 0^m` in `CQ_{m + 2}` (dimension `m + 1`). -/
theorem adj_prependTwo_00_10 (m : ℕ) :
    (crossedCubeGraph (m + 2)).Adj
      (prependTwo false false (allZeros m))
      (prependTwo true false (allZeros m)) := by
  rw [crossedCubeGraph_adj_iff_exists_nbr]
  refine ⟨⟨m + 1, by omega⟩, ?_⟩
  funext j
  by_cases hjm : j.1 < m
  · exact crossedCubeNbr_prependTwo_allZeros_low m false false true false
      ⟨m + 1, by omega⟩ (by dsimp; omega) j hjm
  · rw [crossedCubeNbr_apply]
    by_cases hjeq : j.1 = m
    · have hj : j = ⟨m, by omega⟩ := Fin.ext hjeq
      rw [hj]
      have hne : (⟨m, by omega⟩ : Fin (m + 2)) ≠ ⟨m + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne, ↓reduceIte]
      split_ifs with hlt
      · have hpos : 0 < m := by omega
        have hj1 : (⟨m - 1, by omega⟩ : Fin (m + 2)) =
            ⟨(⟨m - 1, by omega⟩ : Fin m).1, by omega⟩ := rfl
        rw [hj1, prependTwo_mid, prependTwo_low]
        simp [allZeros]
      · simp [prependTwo_mid]
    · have hj : j = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
      rw [hj]
      simp [prependTwo_high]

/-- `10 0^m` is adjacent to `11 0^m` in `CQ_{m + 2}` (dimension `m`). -/
theorem adj_prependTwo_10_11 (m : ℕ) :
    (crossedCubeGraph (m + 2)).Adj
      (prependTwo true false (allZeros m))
      (prependTwo true true (allZeros m)) :=
  adj_prependTwo_flip_mid m true

/-- `00 0^m` and `11 0^m` are not adjacent in `CQ_{m + 2}`, so their distance is exactly `2`. -/
theorem not_adj_prependTwo_00_11 (m : ℕ) :
    ¬ (crossedCubeGraph (m + 2)).Adj
      (prependTwo false false (allZeros m))
      (prependTwo true true (allZeros m)) := by
  intro hadj
  obtain ⟨d, hd⟩ := crossedCubeGraph_adj_iff_exists_nbr.1 hadj
  have h1 : d = ⟨m + 1, by omega⟩ := by
    by_contra hne
    have hval := congrFun hd ⟨m + 1, by omega⟩
    rw [crossedCubeNbr_apply] at hval
    have hne' : (⟨m + 1, by omega⟩ : Fin (m + 2)) ≠ d := Ne.symm hne
    have hlt : ¬ ((⟨m + 1, by omega⟩ : Fin (m + 2)).1 < d.1 ∧
        (⟨m + 1, by omega⟩ : Fin (m + 2)).1 % 2 = 1) := by dsimp; omega
    simp [hne', hlt, prependTwo_high] at hval
  subst h1
  have h00_10 : crossedCubeNbr (m + 2) (prependTwo false false (allZeros m)) ⟨m + 1, by omega⟩ =
      prependTwo true false (allZeros m) := by
    have hadj' := adj_prependTwo_00_10 m
    obtain ⟨d', hd'⟩ := crossedCubeGraph_adj_iff_exists_nbr.1 hadj'
    have hd'_eq : d' = ⟨m + 1, by omega⟩ := by
      by_contra hne
      have hval := congrFun hd' ⟨m + 1, by omega⟩
      rw [crossedCubeNbr_apply] at hval
      have hne' : (⟨m + 1, by omega⟩ : Fin (m + 2)) ≠ d' := Ne.symm hne
      have hlt : ¬ ((⟨m + 1, by omega⟩ : Fin (m + 2)).1 < d'.1 ∧
          (⟨m + 1, by omega⟩ : Fin (m + 2)).1 % 2 = 1) := by dsimp; omega
      simp [hne', hlt, prependTwo_high] at hval
    subst hd'_eq; exact hd'.symm
  rw [h00_10] at hd
  have hmid := congrFun hd ⟨m, by omega⟩
  simp [prependTwo_mid] at hmid

/-- Any two distinct non-adjacent vertices have `edist ≥ 2`. -/
theorem two_le_edist_of_ne_of_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : (2 : ℕ∞) ≤ G.edist u v := by
  by_contra hlt
  push Not at hlt
  have hlt' : G.edist u v ≤ 1 := Order.le_of_lt_add_one hlt
  have hpos : 0 < G.edist u v := G.edist_pos_of_ne hne
  have heq1 : G.edist u v = 1 := le_antisymm hlt' (Order.add_one_le_of_lt hpos)
  exact hnadj (G.edist_eq_one_iff_adj.1 heq1)

/-- Exact extended distance `2` between `00 0^m` and `11 0^m` in `CQ_{m + 2}`. -/
theorem edist_prependTwo_00_11 (m : ℕ) :
    (crossedCubeGraph (m + 2)).edist
      (prependTwo false false (allZeros m))
      (prependTwo true true (allZeros m)) = 2 := by
  apply le_antisymm
  · exact (crossedCubeGraph (m + 2)).edist_le
      (Walk.cons (adj_prependTwo_00_10 m) (Walk.cons (adj_prependTwo_10_11 m) Walk.nil))
  · refine two_le_edist_of_ne_of_not_adj ?_ (not_adj_prependTwo_00_11 m)
    intro h
    have := (prependTwo_inj h).1
    simp at this

/-! ### 4. Helper for Constructing Symmetric `PQT_n` Embeddings -/

/-- A `1`-edge walk is always a simple path. -/
theorem walk_cons_nil_isPath {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (Walk.cons h Walk.nil).IsPath := by
  rw [Walk.isPath_def]
  simp [h.ne]

/-- A `2`-edge walk between distinct endpoints `u ≠ v` is always a simple path. -/
theorem walk_two_isPath {V : Type*} {G : SimpleGraph V} {u w v : V}
    (h₁ : G.Adj u w) (h₂ : G.Adj w v) (huv : u ≠ v) :
    (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).IsPath := by
  rw [Walk.isPath_def]
  simp [h₁.ne, h₂.ne, huv]

/-- Build a full symmetric `GraphEmbedding (pqtGraph n) H` from an injective vertex map `f` and
oriented parent-to-child simple paths `childWalk`. -/
noncomputable def mkPQTGraphEmbedding {n : ℕ} {W : Type*} {H : SimpleGraph W}
    (f : PQTVertex n → W) (hf : Function.Injective f)
    (childWalk : ∀ (u v : PQTVertex n) (c : Fin 3), v.path = u.path ++ [c] →
      H.Walk (f u) (f v))
    (hpath : ∀ (u v : PQTVertex n) (c : Fin 3) (hc : v.path = u.path ++ [c]),
      (childWalk u v c hc).IsPath) :
    GraphEmbedding (pqtGraph n) H where
  toFun := f
  injective := hf
  route := fun {u v} h ↦
    if hlt : u.path.length < v.path.length then
      have hex : ∃ c : Fin 3, v.path = u.path ++ [c] := by
        rcases karyTreeGraph_adj_iff.1 h with h1 | ⟨c, hc⟩
        · exact h1
        · exfalso; have := congrArg List.length hc; simp at this; omega
      childWalk u v (Classical.choose hex) (Classical.choose_spec hex)
    else
      have hex : ∃ c : Fin 3, u.path = v.path ++ [c] := by
        rcases karyTreeGraph_adj_iff.1 h with ⟨c, hc⟩ | h2
        · exfalso; have := congrArg List.length hc; simp at this; omega
        · exact h2
      (childWalk v u (Classical.choose hex) (Classical.choose_spec hex)).reverse
  route_isPath := fun {u v} h ↦ by
    dsimp only
    split_ifs with hlt
    · exact hpath u v _ _
    · exact (hpath v u _ _).reverse
  route_symm := fun {u v} h ↦ by
    dsimp only
    rcases karyTreeGraph_adj_iff.1 h with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hlt : u.path.length < v.path.length := by
        have := congrArg List.length hc; simp at this; omega
      have hnlt : ¬ (v.path.length < u.path.length) := by omega
      simp only [hlt, hnlt, ↓reduceDIte]
    · have hlt : v.path.length < u.path.length := by
        have := congrArg List.length hc; simp at this; omega
      have hnlt : ¬ (u.path.length < v.path.length) := by omega
      simp only [hlt, hnlt, ↓reduceDIte, Walk.reverse_reverse]

@[simp]
theorem mkPQTGraphEmbedding_toFun {n : ℕ} {W : Type*} {H : SimpleGraph W}
    (f : PQTVertex n → W) (hf : Function.Injective f)
    (childWalk : ∀ (u v : PQTVertex n) (c : Fin 3), v.path = u.path ++ [c] →
      H.Walk (f u) (f v))
    (hpath : ∀ (u v : PQTVertex n) (c : Fin 3) (hc : v.path = u.path ++ [c]),
      (childWalk u v c hc).IsPath) :
    (mkPQTGraphEmbedding f hf childWalk hpath).toFun = f := by rfl

/-- To prove `HasRouteDilationLe d` on `mkPQTGraphEmbedding`, it suffices to bound the length of
every parent-to-child path `childWalk`. -/
theorem mkPQTGraphEmbedding_hasRouteDilationLe {n d : ℕ} {W : Type*} {H : SimpleGraph W}
    (f : PQTVertex n → W) (hf : Function.Injective f)
    (childWalk : ∀ (u v : PQTVertex n) (c : Fin 3), v.path = u.path ++ [c] →
      H.Walk (f u) (f v))
    (hpath : ∀ (u v : PQTVertex n) (c : Fin 3) (hc : v.path = u.path ++ [c]),
      (childWalk u v c hc).IsPath)
    (hlen : ∀ (u v : PQTVertex n) (c : Fin 3) (hc : v.path = u.path ++ [c]),
      (childWalk u v c hc).length ≤ d) :
    (mkPQTGraphEmbedding f hf childWalk hpath).HasRouteDilationLe d := by
  rw [GraphEmbedding.hasRouteDilationLe_iff]
  intro u v h
  dsimp only [mkPQTGraphEmbedding]
  split_ifs with hlt
  · exact hlen u v _ _
  · rw [Walk.length_reverse]
    exact hlen v u _ _

/-- Inspect the parent-to-child route of `mkPQTGraphEmbedding`. -/
theorem mkPQTGraphEmbedding_route_child {n : ℕ} {W : Type*} {H : SimpleGraph W}
    (f : PQTVertex n → W) (hf : Function.Injective f)
    (childWalk : ∀ (u v : PQTVertex n) (c : Fin 3), v.path = u.path ++ [c] →
      H.Walk (f u) (f v))
    (hpath : ∀ (u v : PQTVertex n) (c : Fin 3) (hc : v.path = u.path ++ [c]),
      (childWalk u v c hc).IsPath)
    {u v : PQTVertex n} {c : Fin 3} (hc : v.path = u.path ++ [c])
    (h : (pqtGraph n).Adj u v) :
    ((mkPQTGraphEmbedding f hf childWalk hpath).route h).support =
      (childWalk u v c hc).support := by
  have hlt : u.path.length < v.path.length := by
    have := congrArg List.length hc; simp at this; omega
  have huniq : ∀ c' (hc' : v.path = u.path ++ [c']), c' = c := fun c' hc' ↦
    List.singleton_injective (List.append_cancel_left (hc'.symm.trans hc))
  dsimp only [mkPQTGraphEmbedding]
  simp only [hlt, ↓reduceDIte]
  generalize_proofs hex
  have heq : Classical.choose hex = c := huniq _ (Classical.choose_spec hex)
  cases heq
  rfl

/-! ### 5. The `+2` Inductive Lift (`C = ∅` Case) -/

/-- Top two prefix bits assigned to each of the three child subtrees (`01`, `10`, `11`) in the
`+2` lift (`main.tex:236-243`). -/
def branchBits (c : Fin 3) : Bool × Bool :=
  match c with
  | ⟨0, _⟩ => (false, true)
  | ⟨1, _⟩ => (true, false)
  | ⟨2, _⟩ => (true, true)

/-- Vertex map of the `+2` lift: root goes to `00 0^m`, and the three subtrees `01 PQT_n`,
`02 PQT_n`, `03 PQT_n` map into `01 CQ_m`, `10 CQ_m`, `11 CQ_m`. -/
def liftVertexTwo {n m : ℕ} (f : PQTVertex n → (Fin m → Bool)) (v : PQTVertex (n + 1)) :
    Fin (m + 2) → Bool :=
  match hp : v.path with
  | [] => allZeros (m + 2)
  | c :: rest =>
    let u : PQTVertex n := ⟨rest, by
      have hlen := v.length_lt; rw [hp, List.length_cons] at hlen; omega⟩
    prependTwo (branchBits c).1 (branchBits c).2 (f u)

@[simp]
theorem liftVertexTwo_root {n m : ℕ} (f : PQTVertex n → (Fin m → Bool)) :
    liftVertexTwo f (KAryTreeVertex.root (Nat.succ_pos n)) = allZeros (m + 2) := by
  unfold liftVertexTwo
  split
  · rfl
  · rename_i h; rw [KAryTreeVertex.path_root] at h; cases h

theorem liftVertexTwo_cons {n m : ℕ} (f : PQTVertex n → (Fin m → Bool))
    (c : Fin 3) (u : PQTVertex n) :
    liftVertexTwo f (u.cons c) = prependTwo (branchBits c).1 (branchBits c).2 (f u) := by
  unfold liftVertexTwo
  split
  · rename_i h; rw [KAryTreeVertex.path_cons] at h; cases h
  · rename_i c' rest h
    rw [KAryTreeVertex.path_cons] at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl

theorem liftVertexTwo_cons_zero {n m : ℕ} (f : PQTVertex n → (Fin m → Bool)) (u : PQTVertex n) :
    liftVertexTwo f (u.cons ⟨0, by omega⟩) = prependTwo false true (f u) := by
  simpa [branchBits] using liftVertexTwo_cons f ⟨0, by omega⟩ u

theorem liftVertexTwo_cons_one {n m : ℕ} (f : PQTVertex n → (Fin m → Bool)) (u : PQTVertex n) :
    liftVertexTwo f (u.cons ⟨1, by omega⟩) = prependTwo true false (f u) := by
  simpa [branchBits] using liftVertexTwo_cons f ⟨1, by omega⟩ u

theorem liftVertexTwo_cons_two {n m : ℕ} (f : PQTVertex n → (Fin m → Bool)) (u : PQTVertex n) :
    liftVertexTwo f (u.cons ⟨2, by omega⟩) = prependTwo true true (f u) := by
  simpa [branchBits] using liftVertexTwo_cons f ⟨2, by omega⟩ u

/-- Injectivity of `liftVertexTwo` whenever `f` is injective. -/
theorem liftVertexTwo_injective {n m : ℕ} {f : PQTVertex n → (Fin m → Bool)}
    (hf : Function.Injective f) : Function.Injective (liftVertexTwo f) := by
  intro u v huv
  rcases u with ⟨pu, hpu⟩
  rcases v with ⟨pv, hpv⟩
  cases pu with
  | nil =>
    cases pv with
    | nil => rfl
    | cons cv rv =>
      have hu_eq : (⟨[], hpu⟩ : PQTVertex (n + 1)) = KAryTreeVertex.root (Nat.succ_pos n) :=
        KAryTreeVertex.ext (by simp)
      have hv_eq : (⟨cv :: rv, hpv⟩ : PQTVertex (n + 1)) =
          (⟨rv, by simp at hpv; omega⟩ : PQTVertex n).cons cv := KAryTreeVertex.ext (by simp)
      rw [hu_eq, hv_eq, liftVertexTwo_root, ← prependTwo_false_false_allZeros,
        liftVertexTwo_cons] at huv
      obtain ⟨h1, h2, _⟩ := prependTwo_inj huv
      fin_cases cv <;> simp [branchBits] at h1 h2
  | cons cu ru =>
    cases pv with
    | nil =>
      have hu_eq : (⟨cu :: ru, hpu⟩ : PQTVertex (n + 1)) =
          (⟨ru, by simp at hpu; omega⟩ : PQTVertex n).cons cu := KAryTreeVertex.ext (by simp)
      have hv_eq : (⟨[], hpv⟩ : PQTVertex (n + 1)) = KAryTreeVertex.root (Nat.succ_pos n) :=
        KAryTreeVertex.ext (by simp)
      rw [hu_eq, hv_eq, liftVertexTwo_root, ← prependTwo_false_false_allZeros,
        liftVertexTwo_cons] at huv
      obtain ⟨h1, h2, _⟩ := prependTwo_inj huv
      fin_cases cu <;> simp [branchBits] at h1 h2
    | cons cv rv =>
      let u' : PQTVertex n := ⟨ru, by simp at hpu; omega⟩
      let v' : PQTVertex n := ⟨rv, by simp at hpv; omega⟩
      have hu_eq : (⟨cu :: ru, hpu⟩ : PQTVertex (n + 1)) = u'.cons cu :=
        KAryTreeVertex.ext (by simp [u'])
      have hv_eq : (⟨cv :: rv, hpv⟩ : PQTVertex (n + 1)) = v'.cons cv :=
        KAryTreeVertex.ext (by simp [v'])
      rw [hu_eq, hv_eq, liftVertexTwo_cons, liftVertexTwo_cons] at huv
      obtain ⟨h1, h2, h3⟩ := prependTwo_inj huv
      have hcv : cu = cv := by fin_cases cu <;> fin_cases cv <;> simp [branchBits] at h1 h2 ⊢
      have huv' : u' = v' := hf h3
      have hpath : ru = rv := congrArg KAryTreeVertex.path huv'
      exact KAryTreeVertex.ext (by simp [hcv, hpath])

/-- The `+2` inductive lift of a `GraphEmbedding (pqtGraph n) (crossedCubeGraph m)` whose root
maps to `allZeros m`. -/
noncomputable def liftPQTEmbeddingTwo {n m : ℕ} (hn : 1 ≤ n)
    (e : GraphEmbedding (pqtGraph n) (crossedCubeGraph m))
    (hroot : e.toFun (KAryTreeVertex.root hn) = allZeros m) :
    GraphEmbedding (pqtGraph (n + 1)) (crossedCubeGraph (m + 2)) :=
  mkPQTGraphEmbedding (liftVertexTwo e.toFun) (liftVertexTwo_injective e.injective)
    (fun u v c hc ↦
      match hu : u.path with
      | [] =>
        have hv_eq : v = (KAryTreeVertex.root hn).cons c :=
          KAryTreeVertex.ext (by simp [hc, hu])
        have hu_eq : u = KAryTreeVertex.root (Nat.succ_pos n) :=
          KAryTreeVertex.ext (by simp [hu])
        have hfu : liftVertexTwo e.toFun u = prependTwo false false (allZeros m) := by
          rw [hu_eq, liftVertexTwo_root, prependTwo_false_false_allZeros]
        match c with
        | ⟨0, _⟩ =>
          have hfv : liftVertexTwo e.toFun v = prependTwo false true (allZeros m) := by
            rw [hv_eq, liftVertexTwo_cons_zero, hroot]
          (Walk.cons (adj_prependTwo_00_01 m) Walk.nil).copy hfu.symm hfv.symm
        | ⟨1, _⟩ =>
          have hfv : liftVertexTwo e.toFun v = prependTwo true false (allZeros m) := by
            rw [hv_eq, liftVertexTwo_cons_one, hroot]
          (Walk.cons (adj_prependTwo_00_10 m) Walk.nil).copy hfu.symm hfv.symm
        | ⟨2, _⟩ =>
          have hfv : liftVertexTwo e.toFun v = prependTwo true true (allZeros m) := by
            rw [hv_eq, liftVertexTwo_cons_two, hroot]
          (Walk.cons (adj_prependTwo_00_10 m)
            (Walk.cons (adj_prependTwo_10_11 m) Walk.nil)).copy hfu.symm hfv.symm
      | b :: rs =>
        let u' : PQTVertex n := ⟨rs, by
          have := u.length_lt; rw [hu, List.length_cons] at this; omega⟩
        let v' : PQTVertex n := ⟨rs ++ [c], by
          have := v.length_lt; rw [hc, hu, List.cons_append, List.length_cons] at this; omega⟩
        have hu_eq : u = u'.cons b := KAryTreeVertex.ext (by simp [hu, u'])
        have hv_eq : v = v'.cons b := KAryTreeVertex.ext (by simp [hc, hu, v'])
        have hadj' : (pqtGraph n).Adj u' v' := karyTreeGraph_adj_iff.2 (Or.inl ⟨c, rfl⟩)
        have hfu : (prependTwoEmbedding (branchBits b).1 (branchBits b).2 m).toHom (e.toFun u') =
            liftVertexTwo e.toFun u := by
          rw [hu_eq, liftVertexTwo_cons, prependTwoEmbedding_apply]
        have hfv : (prependTwoEmbedding (branchBits b).1 (branchBits b).2 m).toHom (e.toFun v') =
            liftVertexTwo e.toFun v := by
          rw [hv_eq, liftVertexTwo_cons, prependTwoEmbedding_apply]
        ((e.route hadj').map
          (prependTwoEmbedding (branchBits b).1 (branchBits b).2 m).toHom).copy hfu hfv)
    (fun u v c hc ↦ by
      dsimp only
      split
      · rename_i hu
        fin_cases c
        · exact walk_copy_isPath (walk_cons_nil_isPath (adj_prependTwo_00_01 m)) _ _
        · exact walk_copy_isPath (walk_cons_nil_isPath (adj_prependTwo_00_10 m)) _ _
        · refine walk_copy_isPath
            (walk_two_isPath (adj_prependTwo_00_10 m) (adj_prependTwo_10_11 m) ?_) _ _
          intro heq; have := (prependTwo_inj heq).1; simp at this
      · rename_i b rs hu
        exact walk_copy_isPath
          (walk_map_isPath_of_injective
            (prependTwoEmbedding (branchBits b).1 (branchBits b).2 m).toHom
            (prependTwoEmbedding (branchBits b).1 (branchBits b).2 m).injective
            (e.route_isPath _)) _ _)

/-- The lifted embedding's underlying vertex map is `liftVertexTwo e.toFun`. -/
@[simp]
theorem liftPQTEmbeddingTwo_toFun {n m : ℕ} (hn : 1 ≤ n)
    (e : GraphEmbedding (pqtGraph n) (crossedCubeGraph m))
    (hroot : e.toFun (KAryTreeVertex.root hn) = allZeros m) :
    (liftPQTEmbeddingTwo hn e hroot).toFun = liftVertexTwo e.toFun := by rfl

/-- The lifted embedding maps the root of `PQT_{n+1}` to `allZeros (m + 2)`. -/
@[simp]
theorem liftPQTEmbeddingTwo_root {n m : ℕ} (hn : 1 ≤ n)
    (e : GraphEmbedding (pqtGraph n) (crossedCubeGraph m))
    (hroot : e.toFun (KAryTreeVertex.root hn) = allZeros m) :
    (liftPQTEmbeddingTwo hn e hroot).toFun (KAryTreeVertex.root (Nat.succ_pos n)) =
      allZeros (m + 2) := by
  rw [liftPQTEmbeddingTwo_toFun, liftVertexTwo_root]

/-- The `+2` lift preserves route dilation `≤ 2`. -/
theorem liftPQTEmbeddingTwo_hasRouteDilationLe {n m : ℕ} (hn : 1 ≤ n)
    (e : GraphEmbedding (pqtGraph n) (crossedCubeGraph m))
    (hroot : e.toFun (KAryTreeVertex.root hn) = allZeros m)
    (hd : e.HasRouteDilationLe 2) :
    (liftPQTEmbeddingTwo hn e hroot).HasRouteDilationLe 2 := by
  apply mkPQTGraphEmbedding_hasRouteDilationLe
  intro u v c hc
  dsimp only
  split
  · fin_cases c <;> simp only [Walk.length_copy, Walk.length_cons, Walk.length_nil] <;> omega
  · rw [Walk.length_copy, Walk.length_map]
    exact (GraphEmbedding.hasRouteDilationLe_iff.1 hd) _

/-- The `+2` lift achieves exact dilation `2` on the edge `0 — 03`. -/
theorem liftPQTEmbeddingTwo_dilation_eq_two {n m : ℕ} (hn : 1 ≤ n)
    (e : GraphEmbedding (pqtGraph n) (crossedCubeGraph m))
    (hroot : e.toFun (KAryTreeVertex.root hn) = allZeros m)
    (hd : e.HasRouteDilationLe 2) :
    embeddingDilation (pqtGraph (n + 1)) (crossedCubeGraph (m + 2))
      (liftPQTEmbeddingTwo hn e hroot).toFun = 2 := by
  apply embeddingDilation_eq_of_le_of_exists
  · exact (liftPQTEmbeddingTwo hn e hroot).embeddingDilation_le
      (liftPQTEmbeddingTwo_hasRouteDilationLe hn e hroot hd)
  · refine ⟨KAryTreeVertex.root (Nat.succ_pos n), (KAryTreeVertex.root hn).cons ⟨2, by omega⟩,
      karyTreeGraph_adj_root_cons_root hn ⟨2, by omega⟩, ?_⟩
    rw [liftPQTEmbeddingTwo_toFun, liftVertexTwo_root, ← prependTwo_false_false_allZeros,
      liftVertexTwo_cons_two, hroot, edist_prependTwo_00_11]

/-- Any edge inside one of the three child subtrees `0(b+1) PQT_n` lifts its route by
`prependTwoEmbedding` (staying wholly inside the corresponding `xy CQ_m` subcube). -/
theorem liftPQTEmbeddingTwo_route_cons {n m : ℕ} (hn : 1 ≤ n)
    (e : GraphEmbedding (pqtGraph n) (crossedCubeGraph m))
    (hroot : e.toFun (KAryTreeVertex.root hn) = allZeros m)
    (b : Fin 3) {u v : PQTVertex n} (h : (pqtGraph n).Adj u v)
    (h' : (pqtGraph (n + 1)).Adj (u.cons b) (v.cons b)) :
    ∀ x ∈ ((liftPQTEmbeddingTwo hn e hroot).route h').support,
      ∃ y ∈ (e.route h).support,
        x = prependTwo (branchBits b).1 (branchBits b).2 y := by
  have hchild : ∀ (u₀ v₀ : PQTVertex n) (c : Fin 3) (hc : v₀.path = u₀.path ++ [c])
      (hadj : (pqtGraph n).Adj u₀ v₀)
      (hadj' : (pqtGraph (n + 1)).Adj (u₀.cons b) (v₀.cons b))
      (x : Fin (m + 2) → Bool),
      x ∈ ((liftPQTEmbeddingTwo hn e hroot).route hadj').support →
      ∃ y ∈ (e.route hadj).support,
        x = prependTwo (branchBits b).1 (branchBits b).2 y := by
    intro u₀ v₀ c hc hadj hadj' x hx
    rcases v₀ with ⟨pv₀, hpv₀⟩
    dsimp only at hc
    subst hc
    have hc' : (KAryTreeVertex.cons b ⟨u₀.path ++ [c], hpv₀⟩).path =
        (u₀.cons b).path ++ [c] := by simp
    rw [liftPQTEmbeddingTwo, mkPQTGraphEmbedding_route_child _ _ _ _ hc' hadj'] at hx
    dsimp only at hx
    have hcons : (u₀.cons b).path = b :: u₀.path := KAryTreeVertex.path_cons b u₀
    split at hx
    · rename_i hnil; rw [hcons] at hnil; cases hnil
    · rename_i b' rs hbrs
      rw [hcons] at hbrs
      obtain ⟨rfl, rfl⟩ := List.cons.inj hbrs
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, hy, prependTwoEmbedding_apply _ _ _ _⟩
  rcases karyTreeGraph_adj_iff.1 h with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact hchild u v c hc h h'
  · intro x hx
    have h'sym : (liftPQTEmbeddingTwo hn e hroot).route h' =
        ((liftPQTEmbeddingTwo hn e hroot).route h'.symm).reverse := by
      have := (liftPQTEmbeddingTwo hn e hroot).route_symm h'.symm
      simpa using this
    rw [h'sym, Walk.support_reverse, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hchild v u c hc h.symm h'.symm x hx
    refine ⟨y, ?_, rfl⟩
    have hsym : e.route h = (e.route h.symm).reverse := by
      have := e.route_symm h.symm
      simpa using this
    rw [hsym, Walk.support_reverse, List.mem_reverse]
    exact hy

end Papers.arxiv_2208_11172
