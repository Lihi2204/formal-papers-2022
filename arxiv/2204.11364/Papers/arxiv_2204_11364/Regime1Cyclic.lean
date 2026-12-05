module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji,
   Giuseppe Caire, "On the Information Theoretic Secure Aggregation With Uncoded Groupwise
   Keys", arXiv:2204.11364, https://arxiv.org/abs/2204.11364, DOI:
   https://doi.org/10.1109/tit.2024.3422087. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11364.MonotonicityAndRates

import Mathlib.Combinatorics.Hall.Basic
import Papers.arxiv_2204_11364.PolyUtil

/-!
# Regime 1 Cyclic Key Construction and Lemma 2 (`U ≤ K - U + 1`)

Explicit algebraic and combinatorial construction of the `(K, U, S)` linear coding vectors
`(a_V, s_k)` for Regime 1 (`1 ≤ U`, `U ≤ K - 1`, `U ≤ K - U + 1`, `S = K - U + 1`) of
`arXiv:2204.11364`, Section IV.A.

## Main declarations

- Cyclic key subsets and index maps:
  `cyclicSet`, `cyclicSet_def`, `mem_cyclicSet_iff`, `cyclicSet_injective`, `cyclicActiveV`,
  `cyclicActiveV_def`, `card_cyclicActiveV`, `missIdx`, `missIdx_def`, `missIdx_injective`,
  `notMem_cyclicSet_missIdx`, `notMem_cyclicSet_iff`, `hitIdx`, `hitIdx_def`,
  `hitIdx_injective`, `mem_cyclicSet_hitIdx`.
- Base case `U = 1`:
  `regime1_u_eq_one_coding`, `exists_regime1_coding_u_eq_one`.
- Polynomial matrices, Hall's marriage matching, and Lemma 2:
  `aPoly`, `aPoly_def`, `missPolyMat`, `sPoly`, `sPoly_totalDegree_le`, `fullMinorPolyMat`,
  `fullRankPoly`, `fullRankPoly_totalDegree_le`, `fullRankPoly_ne_zero`, `nullRankPoly`,
  `nullRankPoly_totalDegree_le`, `nullRankPoly_ne_zero`, `cyclicNeighbor`,
  `hall_condition_cyclic`, `decPolyMat`, `decPoly`, `decPoly_totalDegree_le`,
  `det_decPoly_ne_zero`.
- Main existence theorem across all Regime 1 parameters:
  `exists_regime1_coding_ge_two`, `exists_regime1_coding`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section IV.A: cyclic key collection `\eqref{eq:cyclic key set}`
    (`cyclicSet`, `cyclicActiveV`), full-rank check for `\eqref{eq:full rank constraint}`
    (`fullRankPoly_ne_zero`), null-space check for `\eqref{eq:constraint of a for null space}`
    (`nullRankPoly_ne_zero`), and Lemma 2 (`\label{lem:from distributed computing}`,
    `det_decPoly_ne_zero`) via Hall's marriage theorem and Schwartz–Zippel
    (`exists_regime1_coding`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2204_11364

universe u

/-! ### 1. Modular arithmetic and cyclic key subsets -/

section CyclicSubsets

private lemma add_mod_inj {K i a b : ℕ} (hi : i < K) (ha : a < K) (hb : b < K)
    (h : (i + a) % K = (i + b) % K) : a = b := by
  have hsub (x : ℕ) (hx : x < K) : (i + x) % K = if i + x < K then i + x else i + x - K := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsub a ha, hsub b hb] at h; split_ifs at h <;> omega

private lemma distMod_lt {K k x : ℕ} (hK : 0 < K) : (x + K - k) % K < K :=
  Nat.mod_lt _ hK

private lemma add_distMod {K k x : ℕ} (hk : k < K) (hx : x < K) :
    (k + (x + K - k) % K) % K = x := by
  rw [Nat.add_mod_mod, show k + (x + K - k) = K + x by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt hx]

private lemma distMod_add_left {K k t : ℕ} (hk : k < K) (ht : t < K) :
    ((k + t) % K + K - k) % K = t := by
  have hK : 0 < K := by omega
  exact add_mod_inj hk (distMod_lt hK) ht (by rw [add_distMod hk (Nat.mod_lt _ hK)])

private lemma distMod_eq_zero_iff {K k x : ℕ} (hk : k < K) (hx : x < K) :
    (x + K - k) % K = 0 ↔ x = k :=
  ⟨fun h ↦ by
    have heq := add_distMod hk hx; rw [h, add_zero, Nat.mod_eq_of_lt hk] at heq; exact heq.symm,
    fun h ↦ by subst h; rw [show x + K - x = K by omega, Nat.mod_self]⟩

private lemma distMod_inj {K k x₁ x₂ : ℕ} (hk : k < K) (hx₁ : x₁ < K) (hx₂ : x₂ < K)
    (h : (x₁ + K - k) % K = (x₂ + K - k) % K) : x₁ = x₂ := by
  rw [← add_distMod hk hx₁, ← add_distMod hk hx₂, h]

private lemma distMod_shift {K k x w : ℕ} (hk : k < K) (hx : x < K) (hw : w < K) :
    (w + K - x) % K =
      if (x + K - k) % K ≤ (w + K - k) % K then (w + K - k) % K - (x + K - k) % K
      else (w + K - k) % K + K - (x + K - k) % K := by
  have hK : 0 < K := by omega
  set t := (x + K - k) % K; set d := (w + K - k) % K
  have ht_lt : t < K := distMod_lt hK; have hd_lt : d < K := distMod_lt hK
  have hxw : (x + (w + K - x) % K) % K = w := add_distMod hx hw
  have hx_eq : (k + t) % K = x := add_distMod hk hx
  have hw_eq : (k + d) % K = w := add_distMod hk hw
  split_ifs with htd
  · exact add_mod_inj hx (distMod_lt hK) (by omega) <| hxw.trans <| Eq.symm <| by
      rw [← hx_eq, Nat.mod_add_mod, show k + t + (d - t) = k + d by omega, hw_eq]
  · exact add_mod_inj hx (distMod_lt hK) (by omega) <| hxw.trans <| Eq.symm <| by
      rw [← hx_eq, Nat.mod_add_mod, show k + t + (d + K - t) = (k + d) + K by omega,
        Nat.add_mod_right, hw_eq]

private lemma cyclicElt_inj {K U : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) (i : Fin K) :
    Function.Injective (fun t : Fin (K - U + 1) ↦
      (⟨(i.1 + t.1) % K, Nat.mod_lt _ (by omega)⟩ : Fin K)) := fun t₁ t₂ h ↦
  Fin.ext (add_mod_inj i.isLt (by have := t₁.isLt; omega) (by have := t₂.isLt; omega)
    (congrArg Fin.val h))

/-- Cyclic `S`-element key subset $\mathcal{C}(i) = \{i, i+1, \dots, i+K-U\} \bmod K$
with `S = K - U + 1`. -/
@[expose] def cyclicSet (K U : ℕ) (hU : 1 ≤ U) (hUK : U ≤ K - 1) (i : Fin K) :
    GroupSubset K (K - U + 1) :=
  ⟨Finset.univ.image fun t : Fin (K - U + 1) ↦ ⟨(i.1 + t.1) % K, Nat.mod_lt _ (by omega)⟩, by
    rw [Finset.card_image_of_injective _ (cyclicElt_inj hU hUK i), Finset.card_univ,
      Fintype.card_fin]⟩

/-- Unfolding formula for `(cyclicSet K U hU hUK i).1`. -/
theorem cyclicSet_def (K U : ℕ) (hU : 1 ≤ U) (hUK : U ≤ K - 1) (i : Fin K) :
    (cyclicSet K U hU hUK i).1 =
      Finset.univ.image fun t : Fin (K - U + 1) ↦ ⟨(i.1 + t.1) % K, Nat.mod_lt _ (by omega)⟩ :=
  rfl

/-- User `k` belongs to `cyclicSet K U hU hUK i` iff its cyclic offset from `i` is
`< K - U + 1`. -/
theorem mem_cyclicSet_iff {K U : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) (i k : Fin K) :
    k ∈ (cyclicSet K U hU hUK i).1 ↔ (k.1 + K - i.1) % K < K - U + 1 := by
  rw [cyclicSet_def, Finset.mem_image]
  refine ⟨fun ⟨t, _, ht⟩ ↦ ?_, fun hlt ↦ ⟨⟨(k.1 + K - i.1) % K, hlt⟩, Finset.mem_univ _,
    Fin.ext (add_distMod i.isLt k.isLt)⟩⟩
  have hlt : t.1 < K := by have := t.isLt; omega
  rw [← congrArg Fin.val ht, distMod_add_left i.isLt hlt]; exact t.isLt

/-- For `2 ≤ U ≤ K - 1`, distinct starting indices produce distinct cyclic key subsets. -/
theorem cyclicSet_injective {K U : ℕ} (hU2 : 2 ≤ U) (hUK : U ≤ K - 1) :
    Function.Injective (cyclicSet K U (by omega) hUK) := by
  intro i₁ i₂ h
  let prev : Fin K := ⟨(i₁.1 + (K - 1)) % K, Nat.mod_lt _ (by omega)⟩
  have hprev_not : prev ∉ (cyclicSet K U (by omega) hUK i₁).1 := by
    rw [mem_cyclicSet_iff, show prev.1 = (i₁.1 + (K - 1)) % K from rfl,
      distMod_add_left i₁.isLt (by omega)]; omega
  have hi₁_mem : i₁ ∈ (cyclicSet K U (by omega) hUK i₂).1 := by
    rw [← h, mem_cyclicSet_iff, show i₁.1 + K - i₁.1 = K by omega, Nat.mod_self]; omega
  rw [cyclicSet_def, Finset.mem_image] at hi₁_mem
  obtain ⟨t, _, ht⟩ := hi₁_mem
  have hval : (i₂.1 + t.1) % K = i₁.1 := congrArg Fin.val ht
  have ht_lt : t.1 < K - U + 1 := t.isLt
  by_cases ht0 : t.1 = 0
  · rw [ht0, add_zero, Nat.mod_eq_of_lt i₂.isLt] at hval; exact Fin.ext hval.symm
  · let x : Fin K := ⟨(i₂.1 + (t.1 - 1)) % K, Nat.mod_lt _ (by omega)⟩
    have hx_mem : x ∈ (cyclicSet K U (by omega) hUK i₁).1 := by
      rw [h, cyclicSet_def, Finset.mem_image]
      exact ⟨⟨t.1 - 1, by omega⟩, Finset.mem_univ _, rfl⟩
    have hx_eq : x = prev := Fin.ext <| by
      have hx1 : (1 + x.1) % K = i₁.1 := by
        dsimp [x]; rw [Nat.add_mod_mod, show 1 + (i₂.1 + (t.1 - 1)) = i₂.1 + t.1 by omega, hval]
      have hp1 : (1 + prev.1) % K = i₁.1 := by
        dsimp [prev]; rw [Nat.add_mod_mod, show 1 + (i₁.1 + (K - 1)) = i₁.1 + K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i₁.isLt]
      exact add_mod_inj (by omega) x.isLt prev.isLt (hx1.trans hp1.symm)
    exact absurd (hx_eq ▸ hx_mem) hprev_not

/-- Collection of the `K` active cyclic subsets used in Regime 1 (`2 ≤ U`). -/
@[expose] def cyclicActiveV (K U : ℕ) (hU : 1 ≤ U) (hUK : U ≤ K - 1) :
    Finset (GroupSubset K (K - U + 1)) :=
  Finset.univ.image (cyclicSet K U hU hUK)

/-- Definitional unfolding of `cyclicActiveV`. -/
theorem cyclicActiveV_def (K U : ℕ) (hU : 1 ≤ U) (hUK : U ≤ K - 1) :
    cyclicActiveV K U hU hUK = Finset.univ.image (cyclicSet K U hU hUK) :=
  rfl

/-- The active cyclic collection contains exactly `K` subsets when `2 ≤ U ≤ K - 1`. -/
theorem card_cyclicActiveV {K U : ℕ} (hU2 : 2 ≤ U) (hUK : U ≤ K - 1) :
    (cyclicActiveV K U (by omega) hUK).card = K := by
  rw [cyclicActiveV_def, Finset.card_image_of_injective _ (cyclicSet_injective hU2 hUK),
    Finset.card_univ, Fintype.card_fin]

/-- Indices of the `U - 1` cyclic sets $\mathcal{C}(\langle k+1+t \rangle_K)$ not containing
user `k` (`0 ≤ t < U - 1`). -/
@[expose] def missIdx (K U : ℕ) (hU : 1 ≤ U) (hUK : U ≤ K - 1) (k : Fin K)
    (t : Fin (U - 1)) : Fin K :=
  ⟨(k.1 + (1 + t.1)) % K, Nat.mod_lt _ (by omega)⟩

/-- Unfolding formula for `missIdx`. -/
theorem missIdx_def (K U : ℕ) (hU : 1 ≤ U) (hUK : U ≤ K - 1) (k : Fin K) (t : Fin (U - 1)) :
    missIdx K U hU hUK k t = ⟨(k.1 + (1 + t.1)) % K, Nat.mod_lt _ (by omega)⟩ :=
  rfl

/-- `missIdx K U hU hUK k` is injective. -/
theorem missIdx_injective {K U : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) (k : Fin K) :
    Function.Injective (missIdx K U hU hUK k) := fun t₁ t₂ h ↦ by
  have h1 : 1 + t₁.1 < K := by have := t₁.isLt; omega
  have h2 : 1 + t₂.1 < K := by have := t₂.isLt; omega
  exact Fin.ext (by have := add_mod_inj k.isLt h1 h2 (congrArg Fin.val h); omega)

/-- Every `missIdx` cyclic set omits user `k`. -/
theorem notMem_cyclicSet_missIdx {K U : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) (k : Fin K)
    (t : Fin (U - 1)) :
    k ∉ (cyclicSet K U hU hUK (missIdx K U hU hUK k t)).1 := by
  rw [mem_cyclicSet_iff]
  have ht_lt : t.1 < U - 1 := t.isLt
  have hdm : ((missIdx K U hU hUK k t).1 + K - k.1) % K = 1 + t.1 := by
    rw [missIdx_def]; exact distMod_add_left k.isLt (by omega)
  have hshift := distMod_shift k.isLt (missIdx K U hU hUK k t).isLt k.isLt
  rw [(distMod_eq_zero_iff k.isLt k.isLt).mpr rfl, hdm,
    ite_eq_right_iff.mpr fun h ↦ by omega] at hshift
  rw [hshift]; omega

/-- A cyclic set `cyclicSet K U hU hUK m` omits `k` iff `m` is one of `missIdx k t`. -/
theorem notMem_cyclicSet_iff {K U : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) (k m : Fin K) :
    k ∉ (cyclicSet K U hU hUK m).1 ↔ ∃ t : Fin (U - 1), missIdx K U hU hUK k t = m := by
  refine ⟨fun hnot ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ notMem_cyclicSet_missIdx hU hUK k t⟩
  rw [mem_cyclicSet_iff] at hnot
  set d := (k.1 + K - m.1) % K
  have hd_lt : d < K := distMod_lt (by omega)
  refine ⟨⟨K - 1 - d, by omega⟩, Fin.ext ?_⟩
  change (k.1 + (1 + (K - 1 - d))) % K = m.1
  rw [← add_distMod m.isLt k.isLt, Nat.mod_add_mod,
    show m.1 + d + (1 + (K - 1 - d)) = m.1 + K by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt m.isLt]

/-- Indices of `U` cyclic sets $\mathcal{C}(\langle k - r \rangle_K)$ containing `k`
(`0 ≤ r < U`) when `U ≤ K - U + 1`. -/
@[expose] def hitIdx (K U : ℕ) (hU : 1 ≤ U) (hUK : U ≤ K - 1) (k : Fin K) (r : Fin U) : Fin K :=
  ⟨(k.1 + (K - r.1)) % K, Nat.mod_lt _ (by omega)⟩

/-- Unfolding formula for `hitIdx`. -/
theorem hitIdx_def (K U : ℕ) (hU : 1 ≤ U) (hUK : U ≤ K - 1) (k : Fin K) (r : Fin U) :
    hitIdx K U hU hUK k r = ⟨(k.1 + (K - r.1)) % K, Nat.mod_lt _ (by omega)⟩ :=
  rfl

/-- `hitIdx K U hU hUK k` is injective. -/
theorem hitIdx_injective {K U : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) (k : Fin K) :
    Function.Injective (hitIdx K U hU hUK k) := fun r₁ r₂ h ↦ by
  have hr₁ : r₁.1 < K := by have := r₁.isLt; omega
  have hr₂ : r₂.1 < K := by have := r₂.isLt; omega
  have hsum (r : Fin U) (hr : r.1 < K) : ((hitIdx K U hU hUK k r).1 + r.1) % K = k.1 := by
    rw [hitIdx_def, Nat.mod_add_mod, show k.1 + (K - r.1) + r.1 = k.1 + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  have h2 := hsum r₂ hr₂; rw [← congrArg Fin.val h] at h2
  exact Fin.ext (add_mod_inj (hitIdx K U hU hUK k r₁).isLt hr₁ hr₂ ((hsum r₁ hr₁).trans h2.symm))

/-- When `U ≤ K - U + 1`, every `hitIdx` cyclic set contains user `k`. -/
theorem mem_cyclicSet_hitIdx {K U : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) (hreg : U ≤ K - U + 1)
    (k : Fin K) (r : Fin U) :
    k ∈ (cyclicSet K U hU hUK (hitIdx K U hU hUK k r)).1 := by
  rw [cyclicSet_def, Finset.mem_image]
  refine ⟨⟨r.1, lt_of_lt_of_le r.isLt hreg⟩, Finset.mem_univ _, Fin.ext ?_⟩
  have hr_lt : r.1 < K := by have := r.isLt; omega
  change ((hitIdx K U hU hUK k r).1 + r.1) % K = k.1
  rw [hitIdx_def, Nat.mod_add_mod, show k.1 + (K - r.1) + r.1 = k.1 + K by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

end CyclicSubsets

/-! ### 2. Base case `U = 1` (`S = K`) -/

section BaseCaseU1

/-- Explicit Regime 1 coding coefficients for the base case `U = 1` (`S = K`) over any field `E`. -/
theorem regime1_u_eq_one_coding (E : Type*) [Field E] {K U : ℕ} (hU : U = 1) (hUK : U ≤ K - 1) :
    let activeV : Finset (GroupSubset K (K - U + 1)) := Finset.univ
    let a : GroupSubset K (K - U + 1) → Fin U → E := fun _ _ ↦ 1
    let s : Fin K → Fin U → E := fun _ _ ↦ 1
    activeV.card = neededKeyCount K U ∧
      (∀ V ∉ activeV, a V = 0) ∧
      (∀ k : Fin K,
        (Matrix.of fun (j : Fin U) (V : UserKeySubset K (K - U + 1) k) ↦ a V.1 j).rank = U) ∧
      (∀ (k : Fin K) (V : GroupSubset K (K - U + 1)), k ∉ V.1 → s k ⬝ᵥ a V = 0) ∧
      (∀ k : Fin K,
        (Matrix.of fun (j : Fin U) (V : { V : GroupSubset K (K - U + 1) // k ∉ V.1 }) ↦
          a V.1 j).rank = U - 1) ∧
      (∀ A : Finset (Fin K), A.card = U →
        (Matrix.of fun (k : ↥A) (j : Fin U) ↦ s k.1 j).rank = U) := by
  subst hU
  have hSK : K - 1 + 1 = K := by omega
  have hV_univ : ∀ V : GroupSubset K (K - 1 + 1), V.1 = Finset.univ := fun V ↦
    Finset.eq_univ_of_card V.1 (by rw [V.2, hSK, Fintype.card_fin])
  refine ⟨?_, fun V hV ↦ absurd (Finset.mem_univ V) hV, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_univ, card_groupSubset, hSK, Nat.choose_self, neededKeyCount_def]; simp
  · intro k
    let V₀ : GroupSubset K (K - 1 + 1) :=
      ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin, hSK]⟩
    refine rank_eq_of_det_submatrix_ne_zero _
      ⟨fun _ ↦ ⟨V₀, Finset.mem_univ k⟩, fun i j _ ↦ Fin.ext (by omega)⟩ ?_
    rw [Matrix.det_fin_one]; simp
  · exact fun k V hkV ↦ absurd (hV_univ V ▸ Finset.mem_univ k) hkV
  · intro k
    have _ : IsEmpty { V : GroupSubset K (K - 1 + 1) // k ∉ V.1 } :=
      ⟨fun V ↦ V.2 (hV_univ V.1 ▸ Finset.mem_univ k)⟩
    exact Nat.eq_zero_of_le_zero ((Matrix.rank_le_card_width _).trans_eq Fintype.card_eq_zero)
  · intro A hA
    let eA : Fin 1 ≃ ↥A := (Finset.equivFinOfCardEq hA).symm
    let M : Matrix (↥A) (Fin 1) E := Matrix.of fun _ _ ↦ (1 : E)
    have hdet : (M.submatrix eA id).det ≠ 0 := by rw [Matrix.det_fin_one]; simp [M]
    have hrk : (M.submatrix eA id).rank = 1 := by simpa using Matrix.rank_of_det_ne_zero hdet
    exact le_antisymm (by simpa using M.rank_le_card_width)
      (hrk.symm.trans_le (Matrix.rank_submatrix_le M eA id))

/-- Existence of a finite extension `E / F` (`E : Type`) with `e : E ≃ₗ[F] (Fin d → F)` and
Regime 1 coding coefficients in the base case `U = 1` (`S = K`). -/
theorem exists_regime1_coding_u_eq_one (F : Type u) [Field F] [Finite F] {K U : ℕ}
    (hU : U = 1) (hUK : U ≤ K - 1) :
    ∃ (d : ℕ) (_ : 0 < d) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E)
      (_ : E ≃ₗ[F] (Fin d → F)) (activeV : Finset (GroupSubset K (K - U + 1)))
      (a : GroupSubset K (K - U + 1) → Fin U → E) (s : Fin K → Fin U → E),
      activeV.card = neededKeyCount K U ∧
      (∀ V ∉ activeV, a V = 0) ∧
      (∀ k : Fin K,
        (Matrix.of fun (j : Fin U) (V : UserKeySubset K (K - U + 1) k) ↦ a V.1 j).rank = U) ∧
      (∀ (k : Fin K) (V : GroupSubset K (K - U + 1)), k ∉ V.1 → s k ⬝ᵥ a V = 0) ∧
      (∀ k : Fin K,
        (Matrix.of fun (j : Fin U) (V : { V : GroupSubset K (K - U + 1) // k ∉ V.1 }) ↦
          a V.1 j).rank = U - 1) ∧
      (∀ A : Finset (Fin K), A.card = U →
        (Matrix.of fun (k : ↥A) (j : Fin U) ↦ s k.1 j).rank = U) := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨d₀, hd₀, hex⟩ := exists_fieldExt_linearEquiv F 0
  obtain ⟨E, instField, instFin, instAlg, _, _, ⟨e⟩⟩ := hex d₀ le_rfl
  exact ⟨d₀, hd₀, E, instField, instFin, instAlg, e, Finset.univ, fun _ _ ↦ 1, fun _ _ ↦ 1,
    regime1_u_eq_one_coding E hU hUK⟩

end BaseCaseU1

/-! ### 3. Polynomial matrices, Hall's marriage theorem, and Lemma 2 (`2 ≤ U`) -/

section PolynomialMatricesAndHall

/-- Variable polynomial `X (i, j)` representing the `j`-th coordinate of `a_{C(i)}`. -/
@[expose] def aPoly (E : Type*) [CommRing E] (K m : ℕ) (i : Fin K) (j : Fin (m + 1)) :
    MvPolynomial (Fin K × Fin (m + 1)) E :=
  MvPolynomial.X (i, j)

/-- Unfolding formula for `aPoly`. -/
theorem aPoly_def (E : Type*) [CommRing E] (K m : ℕ) (i : Fin K) (j : Fin (m + 1)) :
    aPoly E K m i j = MvPolynomial.X (i, j) :=
  rfl

/-- `(m + 1) × m` polynomial matrix of the `m` cyclic keys omitted by user `k`. -/
def missPolyMat (E : Type*) [CommRing E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (k : Fin K) :
    Matrix (Fin (m + 1)) (Fin m) (MvPolynomial (Fin K × Fin (m + 1)) E) :=
  Matrix.of fun j t ↦ aPoly E K m (missIdx K (m + 1) (by omega) (by omega) k t) j

/-- Polynomial left null vector `sPoly E hm hreg k` defined via cofactors of `missPolyMat`. -/
def sPoly (E : Type*) [CommRing E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (k : Fin K) :
    Fin (m + 1) → MvPolynomial (Fin K × Fin (m + 1)) E :=
  cofactorNullVec (missPolyMat E hm hreg k)

/-- Every coordinate of `sPoly` has total degree at most `m = U - 1`. -/
theorem sPoly_totalDegree_le (E : Type*) [CommRing E] [Nontrivial E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (k : Fin K) (j : Fin (m + 1)) :
    (sPoly E hm hreg k j).totalDegree ≤ m := by
  unfold sPoly
  exact (cofactorNullVec_totalDegree_le _ (fun a b ↦ by
    dsimp [missPolyMat]; rw [aPoly_def, MvPolynomial.totalDegree_X]) j).trans_eq (mul_one m)

/-- `(m + 1) × (m + 1)` polynomial minor for user `k`'s full-rank security condition. -/
def fullMinorPolyMat (E : Type*) [CommRing E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (k : Fin K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin K × Fin (m + 1)) E) :=
  Matrix.of fun j r ↦ aPoly E K m (hitIdx K (m + 1) (by omega) (by omega) k r) j

/-- Determinant polynomial whose non-vanishing implies full rank for user `k` in Round 1. -/
def fullRankPoly (E : Type*) [CommRing E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (k : Fin K) :
    MvPolynomial (Fin K × Fin (m + 1)) E :=
  (fullMinorPolyMat E hm hreg k).det

/-- Total degree of `fullRankPoly` is at most `m + 1 = U`. -/
theorem fullRankPoly_totalDegree_le (E : Type*) [CommRing E] [Nontrivial E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (k : Fin K) :
    (fullRankPoly E hm hreg k).totalDegree ≤ m + 1 := by
  unfold fullRankPoly
  exact (det_totalDegree_le _ fun a b ↦ by
    dsimp [fullMinorPolyMat]; rw [aPoly_def, MvPolynomial.totalDegree_X]).trans_eq (mul_one _)

/-- `fullRankPoly` is nonzero over any nontrivial commutative ring `E`. -/
theorem fullRankPoly_ne_zero (E : Type*) [CommRing E] [Nontrivial E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (k : Fin K) :
    fullRankPoly E hm hreg k ≠ 0 := by
  classical
  have hUK : m + 1 ≤ K - 1 := by omega
  let v : Fin K × Fin (m + 1) → E := fun p ↦
    if ∃ r : Fin (m + 1), p = (hitIdx K (m + 1) (by omega) hUK k r, r) then 1 else 0
  have heval_mat : (fullMinorPolyMat E hm hreg k).map (MvPolynomial.eval v) = 1 := by
    ext j r
    simp only [fullMinorPolyMat, Matrix.map_apply, Matrix.of_apply, aPoly_def, MvPolynomial.eval_X,
      Matrix.one_apply, v]
    split_ifs with hcond hjr hjr
    · rfl
    · obtain ⟨r', hr'⟩ := hcond
      exact False.elim (hjr ((congrArg Prod.snd hr').trans
        (hitIdx_injective (by omega) hUK k (congrArg Prod.fst hr')).symm))
    · subst hjr; exact False.elim (hcond ⟨j, rfl⟩)
    · rfl
  intro h0
  have hev : MvPolynomial.eval v (fullRankPoly E hm hreg k) = 0 := by rw [h0, map_zero]
  rw [fullRankPoly, ← mvPoly_matrix_eval_det, heval_mat, Matrix.det_one] at hev
  exact one_ne_zero hev

/-- Principal `m × m` minor of `missPolyMat` certifying `rank = m = U - 1` for the null space. -/
def nullRankPoly (E : Type*) [CommRing E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (k : Fin K) :
    MvPolynomial (Fin K × Fin (m + 1)) E :=
  ((missPolyMat E hm hreg k).submatrix (0 : Fin (m + 1)).succAbove id).det

/-- Total degree of `nullRankPoly` is at most `m = U - 1`. -/
theorem nullRankPoly_totalDegree_le (E : Type*) [CommRing E] [Nontrivial E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (k : Fin K) :
    (nullRankPoly E hm hreg k).totalDegree ≤ m := by
  unfold nullRankPoly
  exact (det_totalDegree_le _ fun a b ↦ by
    dsimp [missPolyMat]; rw [aPoly_def, MvPolynomial.totalDegree_X]).trans_eq (mul_one m)

/-- `nullRankPoly` is nonzero over any nontrivial commutative ring `E`. -/
theorem nullRankPoly_ne_zero (E : Type*) [CommRing E] [Nontrivial E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (k : Fin K) :
    nullRankPoly E hm hreg k ≠ 0 := by
  classical
  have hUK : m + 1 ≤ K - 1 := by omega
  let v : Fin K × Fin (m + 1) → E := fun p ↦
    if ∃ t : Fin m, p = (missIdx K (m + 1) (by omega) hUK k t, (0 : Fin (m + 1)).succAbove t)
    then 1 else 0
  have heval_mat :
      ((missPolyMat E hm hreg k).submatrix (0 : Fin (m + 1)).succAbove id).map
        (MvPolynomial.eval v) = 1 := by
    ext a t
    simp only [Matrix.map_apply, Matrix.submatrix_apply, missPolyMat, Matrix.of_apply, id_eq,
      aPoly_def, MvPolynomial.eval_X, Matrix.one_apply, v]
    split_ifs with hcond hat hat
    · rfl
    · obtain ⟨t', ht'⟩ := hcond
      have hsnd : (0 : Fin (m + 1)).succAbove a = (0 : Fin (m + 1)).succAbove t' :=
        congrArg Prod.snd ht'
      exact False.elim (hat ((Fin.succAbove_right_injective hsnd).trans
        (missIdx_injective (by omega) hUK k (congrArg Prod.fst ht')).symm))
    · subst hat; exact False.elim (hcond ⟨a, rfl⟩)
    · rfl
  intro h0
  exact one_ne_zero <| by
    have hev : MvPolynomial.eval v (nullRankPoly E hm hreg k) = 0 := by rw [h0, map_zero]
    rwa [nullRankPoly, ← mvPoly_matrix_eval_det, heval_mat, Matrix.det_one] at hev

/-- Bipartite neighbor set in Hall's graph between `A \ {k}` and the `m` cyclic keys omitted
by `k`: `x ∈ missIdx k` such that user `w ∈ A \ {k}` belongs to `cyclicSet x`. -/
def cyclicNeighbor (K m : ℕ) (hm : 1 ≤ m) (hreg : m + 1 ≤ K - (m + 1) + 1)
    (A : Finset (Fin K)) (k : Fin K) (w : ↥(A.erase k)) : Finset (Fin K) :=
  (Finset.univ.image (missIdx K (m + 1) (by omega) (by omega) k)).filter fun x ↦
    w.1 ∈ (cyclicSet K (m + 1) (by omega) (by omega) x).1

/-- Hall's marriage condition between `A \ {k}` and the `m` cyclic keys omitted by `k`. -/
theorem hall_condition_cyclic {K m : ℕ} (hm : 1 ≤ m) (hreg : m + 1 ≤ K - (m + 1) + 1)
    (A : Finset (Fin K)) (hA : A.card = m + 1) (k : Fin K) (hk : k ∈ A)
    (S : Finset ↥(A.erase k)) :
    S.card ≤ (S.biUnion (cyclicNeighbor K m hm hreg A k)).card := by
  classical
  have hK_bound : 2 * m + 1 ≤ K := by omega
  have hUK : m + 1 ≤ K - 1 := by omega
  let T : Finset (Fin K) := Finset.univ.image (missIdx K (m + 1) (by omega) hUK k)
  have hT_card : T.card = m := by
    rw [Finset.card_image_of_injective _ (missIdx_injective (by omega) hUK k), Finset.card_univ,
      Fintype.card_fin]; omega
  have hsub_T : S.biUnion (cyclicNeighbor K m hm hreg A k) ⊆ T := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨w, _, hw⟩; exact (Finset.mem_filter.mp hw).1
  let M_bad : Finset (Fin K) := T \ S.biUnion (cyclicNeighbor K m hm hreg A k)
  have hM_card : M_bad.card + (S.biUnion (cyclicNeighbor K m hm hreg A k)).card = m := by
    have hs : M_bad.card = T.card - (S.biUnion (cyclicNeighbor K m hm hreg A k)).card :=
      Finset.card_sdiff_of_subset hsub_T
    have hle : (S.biUnion (cyclicNeighbor K m hm hreg A k)).card ≤ T.card :=
      Finset.card_le_card hsub_T
    omega
  by_cases hM_empty : M_bad = ∅
  · have hM0 : M_bad.card = 0 := by rw [hM_empty, Finset.card_empty]
    have h1 := (Finset.card_le_univ S).trans_eq (by rw [Fintype.card_coe,
      Finset.card_erase_of_mem hk, hA])
    omega
  · have hM_ne : M_bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM_empty
    let T' : Finset ℕ := M_bad.image fun x ↦ (x.1 + K - k.1) % K
    have hT'_ne : T'.Nonempty := hM_ne.image _
    have hT'_card : T'.card = M_bad.card := Finset.card_image_of_injOn fun x₁ _ x₂ _ heq ↦
      Fin.ext (distMod_inj k.isLt x₁.isLt x₂.isLt heq)
    have hT'_Icc : ∀ d ∈ T', 1 ≤ d ∧ d ≤ m := fun d hd ↦ by
      rcases Finset.mem_image.mp hd with ⟨x, hxM, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hxM).1 with ⟨t, _, rfl⟩
      rw [missIdx_def, distMod_add_left k.isLt (by omega)]; exact ⟨by omega, by omega⟩
    let tMin : ℕ := T'.min' hT'_ne; let tMax : ℕ := T'.max' hT'_ne
    have htMin_ge1 : 1 ≤ tMin := (hT'_Icc tMin (Finset.min'_mem T' hT'_ne)).1
    have htMax_lem : tMax ≤ m := (hT'_Icc tMax (Finset.max'_mem T' hT'_ne)).2
    have htMin_le : tMin ≤ tMax := Finset.min'_le T' tMax (Finset.max'_mem T' hT'_ne)
    have hM_le_diff : M_bad.card ≤ tMax - tMin + 1 := by
      have hcard := (Finset.card_le_card fun d hd ↦ Finset.mem_Icc.mpr
        ⟨Finset.min'_le T' d hd, Finset.le_max' T' d hd⟩).trans_eq (Nat.card_Icc tMin tMax)
      omega
    have hW_sub : (S.image fun w : ↥(A.erase k) ↦ (w.1.1 + K - k.1) % K) ⊆
        Finset.Ico 1 tMin ∪ Finset.Ico (K - m + tMax) K := by
      intro d hd; rcases Finset.mem_image.mp hd with ⟨w, hwS, rfl⟩
      have hw_ne_k : w.1 ≠ k := (Finset.mem_erase.mp w.2).1
      have hd_lt : (w.1.1 + K - k.1) % K < K := distMod_lt (by omega)
      have hd_pos : 1 ≤ (w.1.1 + K - k.1) % K := Nat.pos_of_ne_zero fun h ↦
        hw_ne_k (Fin.ext ((distMod_eq_zero_iff k.isLt w.1.isLt).mp h))
      have hbad : ∀ t ∈ T', (w.1.1 + K - k.1) % K < t ∨ K - m + t ≤ (w.1.1 + K - k.1) % K := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨x, hxM, rfl⟩
        have hs := Finset.mem_sdiff.mp hxM
        have hnot : w.1 ∉ (cyclicSet K (m + 1) (by omega) hUK x).1 := fun hmem ↦
          hs.2 (Finset.mem_biUnion.mpr ⟨w, hwS, Finset.mem_filter.mpr ⟨hs.1, hmem⟩⟩)
        rw [mem_cyclicSet_iff] at hnot
        have hshift := distMod_shift k.isLt x.isLt w.1.isLt
        by_cases hle : (x.1 + K - k.1) % K ≤ (w.1.1 + K - k.1) % K
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h] at hshift; right; omega
        · left; omega
      rcases hbad tMin (Finset.min'_mem T' hT'_ne) with hlt | hge
      · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hd_pos, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr
          ⟨(hbad tMax (Finset.max'_mem T' hT'_ne)).resolve_left (by omega), hd_lt⟩)
    have hS_le_compl : S.card ≤ (tMin - 1) + (m - tMax) := by
      have hcard := (Finset.card_le_card hW_sub).trans (Finset.card_union_le _ _)
      rw [Finset.card_image_of_injOn (fun w₁ _ w₂ _ heq ↦ Subtype.ext (Fin.ext
        (distMod_inj k.isLt w₁.1.isLt w₂.1.isLt heq))), Nat.card_Ico, Nat.card_Ico] at hcard
      omega
    omega

private lemma exists_cyclic_matching {K m : ℕ} (hm : 1 ≤ m) (hreg : m + 1 ≤ K - (m + 1) + 1)
    (A : Finset (Fin K)) (hA : A.card = m + 1) (k : Fin K) (hk : k ∈ A) :
    ∃ φ : ↥(A.erase k) → Fin K, Function.Injective φ ∧
      ∀ w, φ w ∈ cyclicNeighbor K m hm hreg A k w :=
  (Finset.all_card_le_biUnion_card_iff_exists_injective
    (cyclicNeighbor K m hm hreg A k)).mp (hall_condition_cyclic hm hreg A hA k hk)

/-- `(m + 1) × (m + 1)` polynomial matrix of second-round decoding vectors for user subset `A`. -/
def decPolyMat (E : Type*) [CommRing E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (A : Finset (Fin K)) (eA : Fin (m + 1) ≃ ↥A) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin K × Fin (m + 1)) E) :=
  Matrix.of fun i j ↦ sPoly E hm hreg (eA i).1 j

/-- Second-round decodability determinant polynomial for user subset `A`. -/
def decPoly (E : Type*) [CommRing E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (A : Finset (Fin K)) (eA : Fin (m + 1) ≃ ↥A) :
    MvPolynomial (Fin K × Fin (m + 1)) E :=
  (decPolyMat E hm hreg A eA).det

/-- Total degree of `decPoly` is at most `(m + 1) * m = U * (U - 1)`. -/
theorem decPoly_totalDegree_le (E : Type*) [CommRing E] [Nontrivial E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (A : Finset (Fin K)) (eA : Fin (m + 1) ≃ ↥A) :
    (decPoly E hm hreg A eA).totalDegree ≤ (m + 1) * m := by
  unfold decPoly
  exact det_totalDegree_le (decPolyMat E hm hreg A eA) fun i j ↦
    sPoly_totalDegree_le E hm hreg (eA i).1 j

/-- **Lemma 2 (`lem:from distributed computing`).** Over any field `E`, the polynomial determinant
`decPoly E hm hreg A eA` is identically nonzero for every `U`-subset `A ⊆ Fin K`. -/
theorem det_decPoly_ne_zero (E : Type*) [Field E] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) (A : Finset (Fin K)) (hA : A.card = m + 1)
    (eA : Fin (m + 1) ≃ ↥A) :
    decPoly E hm hreg A eA ≠ 0 := by
  classical
  have hUK : m + 1 ≤ K - 1 := by omega
  let mask : Fin K × Fin (m + 1) → MvPolynomial (Fin K × Fin (m + 1)) E := fun p ↦
    if (eA p.2).1 ∈ (cyclicSet K (m + 1) (by omega) hUK p.1).1 then MvPolynomial.X p else 0
  let evalMask :
      MvPolynomial (Fin K × Fin (m + 1)) E →+* MvPolynomial (Fin K × Fin (m + 1)) E :=
    (MvPolynomial.aeval mask).toRingHom
  have heval_X (p) : evalMask (MvPolynomial.X p) = mask p := MvPolynomial.aeval_X mask p
  have hoff (j j' : Fin (m + 1)) (hjne : j' ≠ j) :
      evalMask (sPoly E hm hreg (eA j).1 j') = 0 := by
    rw [sPoly, ← map_cofactorNullVec, cofactorNullVec_apply]
    obtain ⟨a₀, ha₀⟩ := Fin.exists_succAbove_eq hjne.symm
    have hdet0 : (((missPolyMat E hm hreg (eA j).1).map evalMask).submatrix
        j'.succAbove id).det = 0 := Matrix.det_eq_zero_of_row_eq_zero a₀ fun t ↦ by
      simp only [Matrix.submatrix_apply, Matrix.map_apply, missPolyMat, Matrix.of_apply, id_eq,
        aPoly_def, ha₀, heval_X, mask]
      exact ite_eq_right_iff.mpr fun h ↦
        absurd h (notMem_cyclicSet_missIdx (by omega) hUK (eA j).1 t)
    rw [hdet0, mul_zero]
  have hdiag (j : Fin (m + 1)) : evalMask (sPoly E hm hreg (eA j).1 j) ≠ 0 := by
    obtain ⟨φ, hφ_inj, hφ_nb⟩ := exists_cyclic_matching hm hreg A hA (eA j).1 (eA j).2
    let wOf (r : Fin m) : ↥(A.erase (eA j).1) := ⟨(eA (j.succAbove r)).1,
      Finset.mem_erase.mpr ⟨fun h ↦ Fin.succAbove_ne j r (eA.injective (Subtype.ext h)),
        (eA (j.succAbove r)).2⟩⟩
    have hwOf_inj : Function.Injective wOf := fun r₁ r₂ hr ↦ Fin.succAbove_right_injective <|
      eA.injective (Subtype.ext (congrArg (fun x : ↥(A.erase (eA j).1) ↦ x.1) hr))
    let hφ_mem (r : Fin m) := Finset.mem_image.mp (Finset.mem_filter.mp (hφ_nb (wOf r))).1
    let matchT (r : Fin m) : Fin m := (hφ_mem r).choose
    have hmatchT_spec (r : Fin m) :
        missIdx K (m + 1) (by omega) hUK (eA j).1 (matchT r) = φ (wOf r) :=
      (hφ_mem r).choose_spec.2
    have hmatchT_inj : Function.Injective matchT := fun r₁ r₂ hr ↦ hwOf_inj <| hφ_inj <|
      (hmatchT_spec r₁).symm.trans <|
        (congrArg (missIdx K (m + 1) (by omega) hUK (eA j).1) hr).trans (hmatchT_spec r₂)
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective matchT
      ((Fintype.bijective_iff_injective_and_card matchT).mpr ⟨hmatchT_inj, rfl⟩)
    let v (p : Fin K × Fin (m + 1)) : E :=
      if ∃ r : Fin m, p = (φ (wOf r), j.succAbove r) then 1 else 0
    have hminor_eval : ((((missPolyMat E hm hreg (eA j).1).map evalMask).submatrix
        j.succAbove id).map (MvPolynomial.eval v)) =
          (1 : Matrix (Fin m) (Fin m) E).submatrix σ id := by
      ext r t
      simp only [Matrix.map_apply, Matrix.submatrix_apply, missPolyMat, Matrix.of_apply, id_eq,
        aPoly_def, heval_X, Matrix.one_apply]
      dsimp only [mask]
      by_cases hrt : σ r = t
      · have hmiss : missIdx K (m + 1) (by omega) hUK (eA j).1 t = φ (wOf r) :=
          hrt ▸ hmatchT_spec r
        have hmem : (eA (j.succAbove r)).1 ∈
            (cyclicSet K (m + 1) (by omega) hUK (φ (wOf r))).1 :=
          (Finset.mem_filter.mp (hφ_nb (wOf r))).2
        rw [hmiss, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, MvPolynomial.eval_X,
          ite_eq_left_iff.mpr fun h ↦ absurd hrt h]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨r, rfl⟩ h
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrt]
        split_ifs with hmem
        · rw [MvPolynomial.eval_X]
          refine ite_eq_right_iff.mpr fun ⟨r', hr'⟩ ↦ False.elim ?_
          obtain rfl := Fin.succAbove_right_injective (congrArg Prod.snd hr')
          exact hrt (missIdx_injective (by omega) hUK (eA j).1
            ((hmatchT_spec r).trans (congrArg Prod.fst hr').symm))
        · exact map_zero _
    intro h0
    have hev : MvPolynomial.eval v (evalMask (sPoly E hm hreg (eA j).1 j)) = 0 := by
      rw [h0, map_zero]
    rw [sPoly, ← map_cofactorNullVec, cofactorNullVec_apply, map_mul, ← mvPoly_matrix_eval_det,
      hminor_eval, Matrix.det_permute, Matrix.det_one, mul_one] at hev
    exact mul_ne_zero
      (by rw [map_pow, map_neg, map_one]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom E) |>.ne_zero) hev
  have heval_mat : (decPolyMat E hm hreg A eA).map evalMask =
      Matrix.diagonal fun j ↦ evalMask (sPoly E hm hreg (eA j).1 j) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, decPolyMat, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]; exact hoff i j (Ne.symm hij)
  intro h0
  have heval0 : ((decPolyMat E hm hreg A eA).map evalMask).det = 0 := by
    change (evalMask.mapMatrix (decPolyMat E hm hreg A eA)).det = 0
    rw [← RingHom.map_det, ← decPoly, h0, map_zero]
  rw [heval_mat, Matrix.det_diagonal] at heval0
  exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hdiag j) heval0

end PolynomialMatricesAndHall

/-! ### 4. Main Regime 1 existence theorem (`exists_regime1_coding`) -/

section Regime1Existence

/-- Existence of a finite extension `E / F` (`E : Type`) and Regime 1 cyclic coding coefficients
`(a, s)` for `U = m + 1 ≥ 2` and `U ≤ K - U + 1`. -/
theorem exists_regime1_coding_ge_two (F : Type u) [Field F] [Finite F] {K m : ℕ} (hm : 1 ≤ m)
    (hreg : m + 1 ≤ K - (m + 1) + 1) :
    ∃ (d : ℕ) (_ : 0 < d) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E)
      (_ : E ≃ₗ[F] (Fin d → F))
      (activeV : Finset (GroupSubset K (K - (m + 1) + 1)))
      (a : GroupSubset K (K - (m + 1) + 1) → Fin (m + 1) → E)
      (s : Fin K → Fin (m + 1) → E),
      activeV.card = neededKeyCount K (m + 1) ∧
      (∀ V ∉ activeV, a V = 0) ∧
      (∀ k : Fin K,
        (Matrix.of fun (j : Fin (m + 1)) (V : UserKeySubset K (K - (m + 1) + 1) k) ↦
          a V.1 j).rank = m + 1) ∧
      (∀ (k : Fin K) (V : GroupSubset K (K - (m + 1) + 1)), k ∉ V.1 → s k ⬝ᵥ a V = 0) ∧
      (∀ k : Fin K,
        (Matrix.of fun (j : Fin (m + 1))
          (V : { V : GroupSubset K (K - (m + 1) + 1) // k ∉ V.1 }) ↦ a V.1 j).rank = m) ∧
      (∀ A : Finset (Fin K), A.card = m + 1 →
        (Matrix.of fun (k : ↥A) (j : Fin (m + 1)) ↦ s k.1 j).rank = m + 1) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hUK : m + 1 ≤ K - 1 := by omega
  let PFin : Finset (Finset (Fin K)) := (Finset.univ : Finset (Fin K)).powersetCard (m + 1)
  let N : ℕ := K * (m + 1) + (K * m + Nat.choose K (m + 1) * ((m + 1) * m))
  obtain ⟨d₀, hd₀, hex⟩ := exists_fieldExt_linearEquiv F N
  obtain ⟨E, instField, instFin, instAlg, hN_lt, _, ⟨e⟩⟩ := hex d₀ le_rfl
  let eA (A : ↥PFin) : Fin (m + 1) ≃ ↥A.1 :=
    (Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp A.2).2).symm
  let ι := Fin K ⊕ Fin K ⊕ ↥PFin
  let polys : ι → MvPolynomial (Fin K × Fin (m + 1)) E :=
    Sum.elim (fullRankPoly E hm hreg)
      (Sum.elim (nullRankPoly E hm hreg) fun A ↦ decPoly E hm hreg A.1 (eA A))
  have hne : ∀ x : ι, polys x ≠ 0 := Sum.rec (fullRankPoly_ne_zero E hm hreg)
    (Sum.rec (nullRankPoly_ne_zero E hm hreg) fun A ↦
      det_decPoly_ne_zero E hm hreg A.1 (Finset.mem_powersetCard.mp A.2).2 (eA A))
  have hdeg_le : (∑ x : ι, (polys x).totalDegree) ≤ N := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine add_le_add
      ((Finset.sum_le_sum fun k _ ↦ fullRankPoly_totalDegree_le E hm hreg k).trans_eq (by simp))
      (add_le_add
        ((Finset.sum_le_sum fun k _ ↦ nullRankPoly_totalDegree_le E hm hreg k).trans_eq (by simp))
        ((Finset.sum_le_sum fun A _ ↦ decPoly_totalDegree_le E hm hreg A.1 (eA A)).trans_eq
          (by simp [PFin, Finset.card_powersetCard])))
  obtain ⟨v, hv⟩ :=
    exists_eval_ne_zero_of_sum_totalDegree_lt' polys hne (lt_of_le_of_lt hdeg_le hN_lt)
  let activeV := cyclicActiveV K (m + 1) (by omega) hUK
  let a : GroupSubset K (K - (m + 1) + 1) → Fin (m + 1) → E := fun V j ↦
    if h : ∃ i : Fin K, cyclicSet K (m + 1) (by omega) hUK i = V then v (h.choose, j) else 0
  let s : Fin K → Fin (m + 1) → E := fun k j ↦ MvPolynomial.eval v (sPoly E hm hreg k j)
  have ha_cyc (i : Fin K) (j : Fin (m + 1)) :
      a (cyclicSet K (m + 1) (by omega) hUK i) j = v (i, j) := by
    dsimp [a]; split_ifs with h
    · rw [cyclicSet_injective (by omega) hUK h.choose_spec]
    · exact False.elim (h ⟨i, rfl⟩)
  have hnull (k : Fin K) (V : GroupSubset K (K - (m + 1) + 1)) (hkV : k ∉ V.1) :
      s k ⬝ᵥ a V = 0 := by
    dsimp [a]; split_ifs with h
    · obtain ⟨t, ht⟩ := (notMem_cyclicSet_iff (by omega) hUK k h.choose).mp
        (h.choose_spec.symm ▸ hkV)
      have hs_cof :
          s k = cofactorNullVec ((missPolyMat E hm hreg k).map (MvPolynomial.eval v)) := by
        funext j; dsimp [s]; rw [sPoly, ← map_cofactorNullVec, cofactorNullVec_apply]
      have ha_col : (fun j ↦ v (h.choose, j)) =
          ((missPolyMat E hm hreg k).map (MvPolynomial.eval v)).col t := by
        ext j; rw [← ht]; simp [missPolyMat, aPoly_def]
      rw [hs_cof, ha_col]; exact cofactorNullVec_dotProduct_col _ t
    · simp
  refine ⟨d₀, hd₀, E, instField, instFin, instAlg, e, activeV, a, s, ?_, ?_, ?_, hnull, ?_, ?_⟩
  · rw [card_cyclicActiveV (by omega) hUK, neededKeyCount_def]; split_ifs <;> omega
  · intro V hV; ext j; dsimp [a]; split_ifs with h
    · exact False.elim (hV (h.choose_spec ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · rfl
  · intro k
    let c : Fin (m + 1) ↪ UserKeySubset K (K - (m + 1) + 1) k :=
      ⟨fun r ↦ ⟨cyclicSet K (m + 1) (by omega) hUK (hitIdx K (m + 1) (by omega) hUK k r),
          mem_cyclicSet_hitIdx (by omega) hUK hreg k r⟩,
        fun r₁ r₂ hr ↦ hitIdx_injective (by omega) hUK k
          (cyclicSet_injective (by omega) hUK (Subtype.ext_iff.mp hr))⟩
    refine rank_eq_of_det_submatrix_ne_zero _ c ?_
    have hsub :
        (Matrix.of fun j (V : UserKeySubset K (K - (m + 1) + 1) k) ↦ a V.1 j).submatrix id c =
          (fullMinorPolyMat E hm hreg k).map (MvPolynomial.eval v) := by
      ext j r
      simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, Matrix.map_apply,
        fullMinorPolyMat, aPoly_def, MvPolynomial.eval_X]
      exact ha_cyc (hitIdx K (m + 1) (by omega) hUK k r) j
    rw [hsub, mvPoly_matrix_eval_det]; exact hv (Sum.inl k)
  · intro k
    let M : Matrix (Fin (m + 1)) { V : GroupSubset K (K - (m + 1) + 1) // k ∉ V.1 } E :=
      Matrix.of fun j V ↦ a V.1 j
    have hs_vecMul : Matrix.vecMul (s k) M = 0 := funext fun V ↦ hnull k V.1 V.2
    have hs_ne0 : s k ≠ 0 := fun h0 ↦ hv (Sum.inr (Sum.inl k)) <| by
      have h00 : MvPolynomial.eval v (sPoly E hm hreg k 0) = 0 := congr_fun h0 0
      rwa [sPoly, cofactorNullVec_apply, Fin.val_zero, pow_zero, one_mul] at h00
    let r : Fin m ↪ Fin (m + 1) :=
      ⟨(0 : Fin (m + 1)).succAbove, Fin.succAbove_right_injective⟩
    let c : Fin m ↪ { V : GroupSubset K (K - (m + 1) + 1) // k ∉ V.1 } :=
      ⟨fun t ↦ ⟨cyclicSet K (m + 1) (by omega) hUK (missIdx K (m + 1) (by omega) hUK k t),
          notMem_cyclicSet_missIdx (by omega) hUK k t⟩,
        fun t₁ t₂ ht ↦ missIdx_injective (by omega) hUK k
          (cyclicSet_injective (by omega) hUK (Subtype.ext_iff.mp ht))⟩
    have hsub : M.submatrix r c =
        ((missPolyMat E hm hreg k).submatrix (0 : Fin (m + 1)).succAbove id).map
          (MvPolynomial.eval v) := by
      ext a' t
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.map_apply, id_eq,
        missPolyMat, aPoly_def, MvPolynomial.eval_X]
      exact ha_cyc (missIdx K (m + 1) (by omega) hUK k t) (r a')
    exact rank_eq_pred_of_vecMul_eq_zero M hs_ne0 hs_vecMul r c <| by
      rw [hsub, mvPoly_matrix_eval_det]; exact hv (Sum.inr (Sum.inl k))
  · intro A hA
    let A' : ↥PFin := ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩⟩
    let M : Matrix ↥A (Fin (m + 1)) E := Matrix.of fun k j ↦ s k.1 j
    have hsub : M.submatrix (eA A') id =
        (decPolyMat E hm hreg A'.1 (eA A')).map (MvPolynomial.eval v) := by
      ext i j; simp [M, decPolyMat, s]
    have hdet : (M.submatrix (eA A') id).det ≠ 0 := by
      rw [hsub, mvPoly_matrix_eval_det]; exact hv (Sum.inr (Sum.inr A'))
    have hrk : (M.submatrix (eA A') id).rank = m + 1 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    exact le_antisymm (by simpa using M.rank_le_card_width)
      (hrk.symm.trans_le (Matrix.rank_submatrix_le M (eA A') id))

/-- Existence of a finite extension `E / F` (`E : Type`), `e : E ≃ₗ[F] (Fin d → F)`, and
Regime 1 coding coefficients `(activeV, a, s)` for all `1 ≤ U ≤ K - 1` with `U ≤ K - U + 1`. -/
theorem exists_regime1_coding (F : Type u) [Field F] [Finite F] {K U : ℕ}
    (hU1 : 1 ≤ U) (hUK : U ≤ K - 1) (hU_reg : U ≤ K - U + 1) :
    ∃ (d : ℕ) (_ : 0 < d) (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E)
      (_ : E ≃ₗ[F] (Fin d → F)) (activeV : Finset (GroupSubset K (K - U + 1)))
      (a : GroupSubset K (K - U + 1) → Fin U → E) (s : Fin K → Fin U → E),
      activeV.card = neededKeyCount K U ∧
      (∀ V ∉ activeV, a V = 0) ∧
      (∀ k : Fin K,
        (Matrix.of fun (j : Fin U) (V : UserKeySubset K (K - U + 1) k) ↦ a V.1 j).rank = U) ∧
      (∀ (k : Fin K) (V : GroupSubset K (K - U + 1)), k ∉ V.1 → s k ⬝ᵥ a V = 0) ∧
      (∀ k : Fin K,
        (Matrix.of fun (j : Fin U) (V : { V : GroupSubset K (K - U + 1) // k ∉ V.1 }) ↦
          a V.1 j).rank = U - 1) ∧
      (∀ A : Finset (Fin K), A.card = U →
        (Matrix.of fun (k : ↥A) (j : Fin U) ↦ s k.1 j).rank = U) := by
  rcases eq_or_lt_of_le hU1 with rfl | hU2
  · exact exists_regime1_coding_u_eq_one F rfl hUK
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : U ≠ 0) with ⟨m, rfl⟩
    exact exists_regime1_coding_ge_two F (by omega) hU_reg

end Regime1Existence

end Papers.arxiv_2204_11364
