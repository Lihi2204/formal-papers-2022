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

import Papers.arxiv_2204_11364.PolyUtil
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Regime 2 Pairwise Difference Linear Construction (`K - U + 1 < U` and `U = K - 1`)

Explicit deterministic linear-coding vectors `(a_V, s_k)` over any base field `F` (`d = 1`, zero
field extension and zero characteristic restriction) for the pairwise-key case `U = K - 1`
(`S = K - U + 1 = 2`) of `arXiv:2204.11364`, Section IV.B.

## Main declarations

- Pairwise key subsets and active-key count: `pairGroupSubset`, `pairGroupSubset_def`,
  `pairGroupSubset_val`, `pairGroupSubset_comm`, `groupSubset_card_eq_two`,
  `groupSubset_nonempty_of_eq_pred`, `groupSubset_min'_lt_max'`, `groupSubset_eq_pair_min'_max'`,
  `neededKeyCount_regime2`, `card_groupSubset_regime2`.
- Pairwise difference coefficient vectors, alignment identities, and left null vectors:
  `regime2A`, `regime2A_def`, `regime2A_apply`, `regime2A_zero_pair`, `regime2A_pos_pair`,
  `regime2A_pos_eq_sub_zero_pair`, `regime2A_pos_eq_sub_one_pair`, `regime2S`, `regime2S_def`,
  `regime2S_apply`, `regime2S_of_val_eq_zero`, `regime2S_of_val_pos`, `regime2S_ne_zero`,
  `finOneLinearEquiv`, `finOneLinearEquiv_def`, `finOneLinearEquiv_apply`,
  `finOneLinearEquiv_symm_apply`.
- Rank, alignment, decodability, and Regime 2 coding theorem: `regime2A_fullRank`,
  `regime2S_dotProduct_regime2A`, `regime2A_ker_vecMulLinear`, `regime2A_nullRank`,
  `regime2S_decodableRank`, `exists_regime2_coding`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section IV.B: pairwise key subsets $\mathcal{V} \in \binom{[K]}{2}$
    and active-key count $K(K - 1) / 2$ (`pairGroupSubset`, `neededKeyCount_regime2`,
    `card_groupSubset_regime2`); coefficient vectors $\mathbf{a}_{\{1, j\}} = \mathbf{e}_{U, j-1}$
    (`\eqref{eq:a1j}`) and $\mathbf{a}_{\{i, j\}} = \mathbf{e}_{U, i-1} - \mathbf{e}_{U, j-1}$
    (`\eqref{eq:aij}`, `regime2A`, `regime2A_zero_pair`, `regime2A_pos_pair`,
    `regime2A_pos_eq_sub_zero_pair`, `regime2A_pos_eq_sub_one_pair`); full-rank security
    (`\eqref{eq:full rank constraint}`, `\eqref{eq:coef matrix for k case 2}`,
    `regime2A_fullRank`); null-space alignment (`\eqref{eq:constraint of a for null space}`,
    `\eqref{eq:case 2 user 1 U-1 vec}`, `\eqref{eq:case 2 user k U-1 vec}`,
    `regime2S_dotProduct_regime2A`, `regime2A_ker_vecMulLinear`, `regime2A_nullRank`); and left
    null vectors `\eqref{eq:case 2 s1}`–`\eqref{eq:case 2 sk}` with decodability
    `\eqref{eq:decodability constraint}` (`regime2S`, `regime2S_decodableRank`,
    `exists_regime2_coding`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2204_11364

universe u

/-! ### 1. Pairwise key subsets (`U = K - 1`, `S = 2`) -/

section PairSubsets

private lemma min'_pair_of_lt {K : ℕ} {i j : Fin K} (hij : i < j) :
    ({i, j} : Finset (Fin K)).min' (by simp) = i :=
  le_antisymm (Finset.min'_le _ i (by simp)) (Finset.le_min' _ _ _ fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz; · exact le_rfl
    rw [Finset.mem_singleton.mp hz]; exact hij.le)

private lemma max'_pair_of_lt {K : ℕ} {i j : Fin K} (hij : i < j) :
    ({i, j} : Finset (Fin K)).max' (by simp) = j :=
  le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz; · exact hij.le
    rw [Finset.mem_singleton.mp hz]) (Finset.le_max' _ j (by simp))

private lemma min'_eq_of_eq_pair {K : ℕ} {s : Finset (Fin K)} (hs : s.Nonempty)
    {i j : Fin K} (h : s = {i, j}) (hij : i < j) : s.min' hs = i := by
  subst h; exact min'_pair_of_lt hij

private lemma max'_eq_of_eq_pair {K : ℕ} {s : Finset (Fin K)} (hs : s.Nonempty)
    {i j : Fin K} (h : s = {i, j}) (hij : i < j) : s.max' hs = j := by
  subst h; exact max'_pair_of_lt hij

/-- Two-user key-sharing subset `{i, j}` in `GroupSubset K (K - U + 1)` when `U = K - 1` and
`2 ≤ K`. -/
@[expose] def pairGroupSubset {K U : ℕ} (hUK : U = K - 1) (hK : 2 ≤ K) {i j : Fin K}
    (hij : i ≠ j) : GroupSubset K (K - U + 1) :=
  ⟨{i, j}, by rw [Finset.card_pair hij]; omega⟩

/-- Definitional unfolding of `pairGroupSubset`. -/
theorem pairGroupSubset_def {K U : ℕ} (hUK : U = K - 1) (hK : 2 ≤ K) {i j : Fin K}
    (hij : i ≠ j) :
    pairGroupSubset hUK hK hij = ⟨{i, j}, by rw [Finset.card_pair hij]; omega⟩ := rfl

/-- Underlying `Finset` of `pairGroupSubset hUK hK hij` is `{i, j}`. -/
@[simp] theorem pairGroupSubset_val {K U : ℕ} (hUK : U = K - 1) (hK : 2 ≤ K) {i j : Fin K}
    (hij : i ≠ j) : (pairGroupSubset hUK hK hij).1 = {i, j} := rfl

/-- Symmetry of `pairGroupSubset` in its two user indices. -/
theorem pairGroupSubset_comm {K U : ℕ} (hUK : U = K - 1) (hK : 2 ≤ K) {i j : Fin K}
    (hij : i ≠ j) : pairGroupSubset hUK hK hij = pairGroupSubset hUK hK hij.symm :=
  Subtype.ext (Finset.pair_comm i j)

/-- When `1 ≤ U` and `U = K - 1`, every subset in `GroupSubset K (K - U + 1)` has size `2`. -/
theorem groupSubset_card_eq_two {K U : ℕ} (hU1 : 1 ≤ U) (hUK : U = K - 1)
    (V : GroupSubset K (K - U + 1)) : V.1.card = 2 := by have := V.2; omega

/-- When `1 ≤ U` and `U = K - 1`, every subset in `GroupSubset K (K - U + 1)` is nonempty. -/
theorem groupSubset_nonempty_of_eq_pred {K U : ℕ} (hU1 : 1 ≤ U) (hUK : U = K - 1)
    (V : GroupSubset K (K - U + 1)) : V.1.Nonempty :=
  Finset.card_pos.mp (by rw [groupSubset_card_eq_two hU1 hUK V]; omega)

/-- When `1 ≤ U` and `U = K - 1`, the minimum element of any `V : GroupSubset K (K - U + 1)` is
strictly less than its maximum element. -/
theorem groupSubset_min'_lt_max' {K U : ℕ} (hU1 : 1 ≤ U) (hUK : U = K - 1)
    (V : GroupSubset K (K - U + 1)) :
    V.1.min' (groupSubset_nonempty_of_eq_pred hU1 hUK V) <
      V.1.max' (groupSubset_nonempty_of_eq_pred hU1 hUK V) := by
  obtain ⟨x, y, hxy, hV⟩ := Finset.card_eq_two.mp (groupSubset_card_eq_two hU1 hUK V)
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · rw [min'_eq_of_eq_pair _ hV hlt, max'_eq_of_eq_pair _ hV hlt]; exact hlt
  · have hV' : V.1 = {y, x} := hV.trans (Finset.pair_comm x y)
    rw [min'_eq_of_eq_pair _ hV' hgt, max'_eq_of_eq_pair _ hV' hgt]; exact hgt

/-- When `1 ≤ U` and `U = K - 1`, every `V : GroupSubset K (K - U + 1)` equals the pair of its
minimum and maximum elements. -/
theorem groupSubset_eq_pair_min'_max' {K U : ℕ} (hU1 : 1 ≤ U) (hUK : U = K - 1)
    (V : GroupSubset K (K - U + 1)) :
    V.1 = {V.1.min' (groupSubset_nonempty_of_eq_pred hU1 hUK V),
      V.1.max' (groupSubset_nonempty_of_eq_pred hU1 hUK V)} := by
  obtain ⟨x, y, hxy, hV⟩ := Finset.card_eq_two.mp (groupSubset_card_eq_two hU1 hUK V)
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · rw [min'_eq_of_eq_pair _ hV hlt, max'_eq_of_eq_pair _ hV hlt, hV]
  · have hV' : V.1 = {y, x} := hV.trans (Finset.pair_comm x y)
    rw [min'_eq_of_eq_pair _ hV' hgt, max'_eq_of_eq_pair _ hV' hgt, hV']

/-- In Regime 2 (`K - U + 1 < U` and `U = K - 1`), `neededKeyCount K U = K * (K - 1) / 2`. -/
theorem neededKeyCount_regime2 {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK : U = K - 1) :
    neededKeyCount K U = K * (K - 1) / 2 := by rw [neededKeyCount_def]; split_ifs <;> omega

/-- In Regime 2 (`K - U + 1 < U` and `U = K - 1`), the total number of `2`-user key subsets
equals `neededKeyCount K U = K * (K - 1) / 2`. -/
theorem card_groupSubset_regime2 {K U : ℕ} (hU_gt : K - U + 1 < U) (hUK : U = K - 1) :
    (Finset.univ : Finset (GroupSubset K (K - U + 1))).card = neededKeyCount K U := by
  rw [Finset.card_univ, card_groupSubset, show K - U + 1 = 2 by omega, Nat.choose_two_right,
    neededKeyCount_regime2 hU_gt hUK]

end PairSubsets

/-! ### 2. Coefficient vectors `regime2A`, left null vectors `regime2S`, and degree-1 bridge -/

section Vectors

/-- Pairwise difference linear-coding vector `a_V ∈ F^U` for `U = K - 1` (`1 ≤ U`): writing
`V = {i, j}` with `i < j`, user-0 pairs `{0, j}` map to `e_{j - 1}` and non-user-0 pairs `{i, j}`
map to `e_{i - 1} - e_{j - 1}`. -/
def regime2A (F : Type u) [Ring F] {K U : ℕ} (hU1 : 1 ≤ U) (hUK : U = K - 1)
    (V : GroupSubset K (K - U + 1)) : Fin U → F :=
  let hne := groupSubset_nonempty_of_eq_pred hU1 hUK V
  let i := V.1.min' hne; let j := V.1.max' hne
  if i.1 = 0 then Pi.single ⟨j.1 - 1, by have := j.isLt; omega⟩ 1
  else Pi.single ⟨i.1 - 1, by have := i.isLt; omega⟩ 1 -
    Pi.single ⟨j.1 - 1, by have := j.isLt; omega⟩ 1

/-- Unfolding formula for `regime2A`. -/
theorem regime2A_def (F : Type u) [Ring F] {K U : ℕ} (hU1 : 1 ≤ U) (hUK : U = K - 1)
    (V : GroupSubset K (K - U + 1)) :
    regime2A F hU1 hUK V =
      let hne := groupSubset_nonempty_of_eq_pred hU1 hUK V
      let i := V.1.min' hne; let j := V.1.max' hne
      if i.1 = 0 then Pi.single ⟨j.1 - 1, by have := j.isLt; omega⟩ 1
      else Pi.single ⟨i.1 - 1, by have := i.isLt; omega⟩ 1 -
        Pi.single ⟨j.1 - 1, by have := j.isLt; omega⟩ 1 := by rfl

/-- Coordinatewise evaluation of `regime2A`. -/
@[simp] theorem regime2A_apply (F : Type u) [Ring F] {K U : ℕ} (hU1 : 1 ≤ U)
    (hUK : U = K - 1) (V : GroupSubset K (K - U + 1)) (r : Fin U) :
    regime2A F hU1 hUK V r =
      if (V.1.min' (groupSubset_nonempty_of_eq_pred hU1 hUK V)).1 = 0 then
        if r.1 = (V.1.max' (groupSubset_nonempty_of_eq_pred hU1 hUK V)).1 - 1 then 1 else 0
      else
        (if r.1 = (V.1.min' (groupSubset_nonempty_of_eq_pred hU1 hUK V)).1 - 1 then 1 else 0) -
          if r.1 = (V.1.max' (groupSubset_nonempty_of_eq_pred hU1 hUK V)).1 - 1 then 1
          else 0 := by
  rw [regime2A_def]; dsimp only
  by_cases hi : (V.1.min' (groupSubset_nonempty_of_eq_pred hU1 hUK V)).1 = 0 <;>
    simp [hi, Pi.single_apply, Fin.ext_iff]

/-- Evaluation of `regime2A` on `{z, j}` with `z.1 = 0` and `0 < j.1`. -/
theorem regime2A_zero_pair (F : Type u) [Ring F] {K U : ℕ} (hU1 : 1 ≤ U) (hUK : U = K - 1)
    (hK : 2 ≤ K) {z j : Fin K} (hz : z.1 = 0) (hj : 0 < j.1) (hzj : z ≠ j) :
    regime2A F hU1 hUK (pairGroupSubset hUK hK hzj) =
      Pi.single ⟨j.1 - 1, by have := j.isLt; omega⟩ 1 := by
  have hlt : z < j := Fin.lt_def.mpr (by omega)
  ext r; rw [regime2A_apply, min'_eq_of_eq_pair _ (pairGroupSubset_val hUK hK hzj) hlt,
    max'_eq_of_eq_pair _ (pairGroupSubset_val hUK hK hzj) hlt]
  simp [hz, Pi.single_apply, Fin.ext_iff]

/-- Evaluation of `regime2A` on `{i, j}` with `0 < i.1` and `i < j`. -/
theorem regime2A_pos_pair (F : Type u) [Ring F] {K U : ℕ} (hU1 : 1 ≤ U) (hUK : U = K - 1)
    (hK : 2 ≤ K) {i j : Fin K} (hi : 0 < i.1) (hij_lt : i < j) (hij : i ≠ j) :
    regime2A F hU1 hUK (pairGroupSubset hUK hK hij) =
      Pi.single ⟨i.1 - 1, by have := i.isLt; omega⟩ 1 -
        Pi.single ⟨j.1 - 1, by have := j.isLt; omega⟩ 1 := by
  have hi0 : i.1 ≠ 0 := by omega
  ext r; rw [regime2A_apply, min'_eq_of_eq_pair _ (pairGroupSubset_val hUK hK hij) hij_lt,
    max'_eq_of_eq_pair _ (pairGroupSubset_val hUK hK hij) hij_lt]
  simp [hi0, Pi.single_apply, Fin.ext_iff]

/-- Pairwise alignment identity `a_{i, j} = a_{0, i} - a_{0, j}` for `0 < i.1` and `i < j`. -/
theorem regime2A_pos_eq_sub_zero_pair (F : Type u) [Ring F] {K U : ℕ} (hU1 : 1 ≤ U)
    (hUK : U = K - 1) (hK : 2 ≤ K) {z i j : Fin K} (hz : z.1 = 0) (hi : 0 < i.1)
    (hij_lt : i < j) (hij : i ≠ j) (hzi : z ≠ i) (hzj : z ≠ j) :
    regime2A F hU1 hUK (pairGroupSubset hUK hK hij) =
      regime2A F hU1 hUK (pairGroupSubset hUK hK hzi) -
        regime2A F hU1 hUK (pairGroupSubset hUK hK hzj) := by
  rw [regime2A_pos_pair F hU1 hUK hK hi hij_lt hij, regime2A_zero_pair F hU1 hUK hK hz hi hzi,
    regime2A_zero_pair F hU1 hUK hK hz (lt_trans hi hij_lt) hzj]

/-- Non-user-0 alignment identity `a_{i, j} = a_{1, j} - a_{1, i}` for `1 < i.1` and `i < j`. -/
theorem regime2A_pos_eq_sub_one_pair (F : Type u) [Ring F] {K U : ℕ} (hU1 : 1 ≤ U)
    (hUK : U = K - 1) (hK : 2 ≤ K) {u₁ i j : Fin K} (hu₁ : u₁.1 = 1) (hi : 1 < i.1)
    (hij_lt : i < j) (hij : i ≠ j) (hu₁i : u₁ ≠ i) (hu₁j : u₁ ≠ j) :
    regime2A F hU1 hUK (pairGroupSubset hUK hK hij) =
      regime2A F hU1 hUK (pairGroupSubset hUK hK hu₁j) -
        regime2A F hU1 hUK (pairGroupSubset hUK hK hu₁i) := by
  have hu₁i_lt : u₁ < i := Fin.lt_def.mpr (by omega)
  rw [regime2A_pos_pair F hU1 hUK hK (by omega) hij_lt hij,
    regime2A_pos_pair F hU1 hUK hK (by omega) (lt_trans hu₁i_lt hij_lt) hu₁j,
    regime2A_pos_pair F hU1 hUK hK (by omega) hu₁i_lt hu₁i, sub_sub_sub_cancel_left]

/-- Left null vector `s_k ∈ F^U` for user `k` when `U = K - 1`: the all-ones vector `1_U` for
`k.1 = 0`, and the standard basis vector `e_{k - 1}` for `0 < k.1`. -/
def regime2S (F : Type u) [Ring F] {K U : ℕ} (hUK : U = K - 1) (k : Fin K) : Fin U → F :=
  if hk : k.1 = 0 then fun _ ↦ 1 else Pi.single ⟨k.1 - 1, by have := k.isLt; omega⟩ 1

/-- Unfolding formula for `regime2S`. -/
theorem regime2S_def (F : Type u) [Ring F] {K U : ℕ} (hUK : U = K - 1) (k : Fin K) :
    regime2S F hUK k =
      if hk : k.1 = 0 then fun _ ↦ 1 else Pi.single ⟨k.1 - 1, by have := k.isLt; omega⟩ 1 := by
  rfl

/-- Coordinatewise evaluation of `regime2S`. -/
@[simp] theorem regime2S_apply (F : Type u) [Ring F] {K U : ℕ} (hUK : U = K - 1)
    (k : Fin K) (r : Fin U) :
    regime2S F hUK k r = if k.1 = 0 then 1 else if r.1 = k.1 - 1 then 1 else 0 := by
  rw [regime2S_def]; by_cases hk : k.1 = 0 <;> simp [hk, Pi.single_apply, Fin.ext_iff]

/-- Vector formula for `regime2S` at user `0`. -/
theorem regime2S_of_val_eq_zero (F : Type u) [Ring F] {K U : ℕ} (hUK : U = K - 1)
    {k : Fin K} (hk : k.1 = 0) : regime2S F hUK k = fun _ ↦ 1 := by simp [regime2S_def, hk]

/-- Vector formula for `regime2S` at any user `k` with `0 < k.1`. -/
theorem regime2S_of_val_pos (F : Type u) [Ring F] {K U : ℕ} (hUK : U = K - 1)
    {k : Fin K} (hk : 0 < k.1) :
    regime2S F hUK k = Pi.single ⟨k.1 - 1, by have := k.isLt; omega⟩ 1 := by
  have hk0 : k.1 ≠ 0 := by omega
  simp [regime2S_def, hk0]

/-- Every vector `regime2S F hUK k` is nonzero over a nontrivial ring when `1 ≤ U`. -/
theorem regime2S_ne_zero (F : Type u) [Ring F] [Nontrivial F] {K U : ℕ} (hU1 : 1 ≤ U)
    (hUK : U = K - 1) (k : Fin K) : regime2S F hUK k ≠ 0 := by
  intro h0; by_cases hk : k.1 = 0
  · have h := congr_fun h0 ⟨0, hU1⟩; simp [hk] at h
  · have h := congr_fun h0 ⟨k.1 - 1, by have := k.isLt; omega⟩; simp [hk] at h

/-- Canonical `F`-linear equivalence `F ≃ₗ[F] (Fin 1 → F)` witnessing extension degree `d = 1`
when no field extension is required. -/
@[expose] def finOneLinearEquiv (F : Type u) [Semiring F] : F ≃ₗ[F] (Fin 1 → F) where
  toFun x _ := x
  invFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := by ext; simp
  left_inv _ := rfl
  right_inv f := funext fun i ↦ congrArg f (Subsingleton.elim 0 i)

/-- Unfolding formula for `finOneLinearEquiv` as a function. -/
theorem finOneLinearEquiv_def (F : Type u) [Semiring F] (x : F) :
    finOneLinearEquiv F x = fun _ ↦ x := rfl

/-- Coordinate evaluation of `finOneLinearEquiv`. -/
@[simp] theorem finOneLinearEquiv_apply (F : Type u) [Semiring F] (x : F) (i : Fin 1) :
    finOneLinearEquiv F x i = x := rfl

/-- Evaluation of `(finOneLinearEquiv F).symm`. -/
@[simp] theorem finOneLinearEquiv_symm_apply (F : Type u) [Semiring F] (f : Fin 1 → F) :
    (finOneLinearEquiv F).symm f = f 0 := rfl

end Vectors

/-! ### 3. Full rank, null-space alignment, decodability, and Regime 2 coding theorem -/

section RankProofs

/-- Full-rank security property for `U = K - 1` (`1 ≤ U`): for each user `k`, the `U × U` matrix
of coefficient vectors `a_V` over pairs containing `k` has rank `U` over any field `F`. -/
theorem regime2A_fullRank (F : Type u) [Field F] {K U : ℕ} (hU1 : 1 ≤ U) (hUK : U = K - 1)
    (k : Fin K) :
    (Matrix.of fun (j : Fin U) (V : UserKeySubset K (K - U + 1) k) ↦
      regime2A F hU1 hUK V.1 j).rank = U := by
  have hK : 2 ≤ K := by omega
  let M : Matrix (Fin U) (UserKeySubset K (K - U + 1) k) F :=
    Matrix.of fun j V ↦ regime2A F hU1 hUK V.1 j
  refine ((Matrix.rank_eq_card_iff_vecMul_injective M).mpr ?_).trans (Fintype.card_fin U)
  change Function.Injective M.vecMulLinear; rw [injective_iff_map_eq_zero]; intro v hv
  have hdot (V : GroupSubset K (K - U + 1)) (hkV : k ∈ V.1) :
      v ⬝ᵥ regime2A F hU1 hUK V = 0 := by
    simpa [M, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using congr_fun hv ⟨V, hkV⟩
  by_cases hk0 : k.1 = 0
  · ext r; let j : Fin K := ⟨r.1 + 1, by omega⟩
    have hkj : k ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega
    have h0 := hdot (pairGroupSubset hUK hK hkj) (by simp)
    rw [regime2A_zero_pair F hU1 hUK hK hk0 (by dsimp [j]; omega) hkj,
      dotProduct_single, mul_one] at h0
    simpa [j] using h0
  · have hk_pos : 0 < k.1 := by omega
    let z : Fin K := ⟨0, by omega⟩
    have hzk : z ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [z] at this; omega
    let rk : Fin U := ⟨k.1 - 1, by have := k.isLt; omega⟩
    have hvrk : v rk = 0 := by
      have h0 := hdot (pairGroupSubset hUK hK hzk) (by simp)
      rwa [regime2A_zero_pair F hU1 hUK hK rfl hk_pos hzk, dotProduct_single, mul_one] at h0
    ext r; simp only [Pi.zero_apply]
    rcases lt_trichotomy r.1 rk.1 with hlt | heq | hgt
    · let i : Fin K := ⟨r.1 + 1, by omega⟩
      have hik_lt : i < k := Fin.lt_def.mpr (by dsimp [i, rk] at hlt ⊢; omega)
      have hik : i ≠ k := ne_of_lt hik_lt
      have h0 := hdot (pairGroupSubset hUK hK hik) (by simp)
      rw [regime2A_pos_pair F hU1 hUK hK (by dsimp [i]; omega) hik_lt hik, dotProduct_sub,
        dotProduct_single, dotProduct_single, mul_one, mul_one] at h0
      have hr_eq : (⟨i.1 - 1, by have := i.isLt; omega⟩ : Fin U) = r := Fin.ext rfl
      have hrk_eq : (⟨k.1 - 1, by have := k.isLt; omega⟩ : Fin U) = rk := rfl
      rw [hr_eq, hrk_eq, hvrk, sub_zero] at h0; exact h0
    · exact Fin.ext heq ▸ hvrk
    · let j : Fin K := ⟨r.1 + 1, by omega⟩
      have hkj_lt : k < j := Fin.lt_def.mpr (by dsimp [j, rk] at hgt ⊢; omega)
      have hkj : k ≠ j := ne_of_lt hkj_lt
      have h0 := hdot (pairGroupSubset hUK hK hkj) (by simp)
      rw [regime2A_pos_pair F hU1 hUK hK hk_pos hkj_lt hkj, dotProduct_sub,
        dotProduct_single, dotProduct_single, mul_one, mul_one] at h0
      have hr_eq : (⟨j.1 - 1, by have := j.isLt; omega⟩ : Fin U) = r := Fin.ext rfl
      have hrk_eq : (⟨k.1 - 1, by have := k.isLt; omega⟩ : Fin U) = rk := rfl
      rw [hrk_eq, hr_eq, hvrk, zero_sub, neg_eq_zero] at h0; exact h0

/-- Orthogonality (`s_k ⬝ᵥ a_V = 0`) between user `k`'s left null vector and every pairwise
coefficient vector `a_V` with `k ∉ V`. -/
theorem regime2S_dotProduct_regime2A (F : Type u) [Ring F] {K U : ℕ} (hU1 : 1 ≤ U)
    (hUK : U = K - 1) (k : Fin K) (V : GroupSubset K (K - U + 1)) (hk : k ∉ V.1) :
    regime2S F hUK k ⬝ᵥ regime2A F hU1 hUK V = 0 := by
  let hne := groupSubset_nonempty_of_eq_pred hU1 hUK V
  let i := V.1.min' hne; let j := V.1.max' hne
  have hij_val : i.1 < j.1 := Fin.lt_def.mp (groupSubset_min'_lt_max' hU1 hUK V)
  have hV : V.1 = {i, j} := groupSubset_eq_pair_min'_max' hU1 hUK V
  have hki : k ≠ i := fun h ↦ hk (hV ▸ by simp [h])
  have hkj : k ≠ j := fun h ↦ hk (hV ▸ by simp [h])
  by_cases hk0 : k.1 = 0
  · have hi_ne0 : i.1 ≠ 0 := fun h ↦ hki (Fin.ext (hk0.trans h.symm))
    rw [regime2S_of_val_eq_zero F hUK hk0, regime2A_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_ne0, dotProduct_sub, dotProduct_single,
      dotProduct_single, one_mul, sub_self]
  · have hk_pos : 0 < k.1 := by omega
    have hj_ne : k.1 - 1 ≠ j.1 - 1 := fun h ↦ hkj (Fin.ext (by omega))
    rw [regime2S_of_val_pos F hUK hk_pos, single_dotProduct, one_mul, regime2A_apply]
    change (if i.1 = 0 then if k.1 - 1 = j.1 - 1 then (1 : F) else 0
      else (if k.1 - 1 = i.1 - 1 then 1 else 0) - if k.1 - 1 = j.1 - 1 then 1 else 0) = 0
    by_cases hi0 : i.1 = 0
    · simp [hi0, hj_ne]
    · have hi_ne : k.1 - 1 ≠ i.1 - 1 := fun h ↦ hki (Fin.ext (by omega))
      simp [hi0, hi_ne, hj_ne]

/-- Exact characterization of the left null space of non-user-`k` pairwise columns:
`ker M.vecMulLinear = span F {regime2S F hUK k}`. -/
theorem regime2A_ker_vecMulLinear (F : Type u) [Field F] {K U : ℕ} (hU1 : 1 ≤ U)
    (hUK : U = K - 1) (k : Fin K) :
    LinearMap.ker (Matrix.of fun (j : Fin U)
      (V : { V : GroupSubset K (K - U + 1) // k ∉ V.1 }) ↦
        regime2A F hU1 hUK V.1 j).vecMulLinear =
      Submodule.span F {regime2S F hUK k} := by
  have hK : 2 ≤ K := by omega
  let M : Matrix (Fin U) { V : GroupSubset K (K - U + 1) // k ∉ V.1 } F :=
    Matrix.of fun j V ↦ regime2A F hU1 hUK V.1 j
  apply le_antisymm
  · intro v hv
    have hdot (V : GroupSubset K (K - U + 1)) (hkV : k ∉ V.1) :
        v ⬝ᵥ regime2A F hU1 hUK V = 0 := by
      simpa [M, LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using
        congr_fun hv ⟨V, hkV⟩
    rw [Submodule.mem_span_singleton]
    by_cases hk0 : k.1 = 0
    · refine ⟨v ⟨0, hU1⟩, funext fun r ↦ ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, regime2S_apply, hk0, ↓reduceIte, mul_one]
      by_cases hr0 : r.1 = 0
      · exact congrArg v (Fin.ext hr0.symm)
      · let u₁ : Fin K := ⟨1, by omega⟩; let j : Fin K := ⟨r.1 + 1, by omega⟩
        have hu₁j_lt : u₁ < j := Fin.lt_def.mpr (by dsimp [u₁, j]; omega)
        have hu₁j : u₁ ≠ j := ne_of_lt hu₁j_lt
        have hk_not : k ∉ (pairGroupSubset hUK hK hu₁j).1 := by
          simp only [pairGroupSubset_val, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [u₁] at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega⟩
        have h0 := hdot (pairGroupSubset hUK hK hu₁j) hk_not
        rw [regime2A_pos_pair F hU1 hUK hK (by dsimp [u₁]; omega) hu₁j_lt hu₁j, dotProduct_sub,
          dotProduct_single, dotProduct_single, mul_one, mul_one, sub_eq_zero] at h0
        simpa [u₁, j] using h0
    · let rk : Fin U := ⟨k.1 - 1, by have := k.isLt; omega⟩
      refine ⟨v rk, funext fun r ↦ ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, regime2S_apply, hk0, ↓reduceIte]
      split_ifs with hrk
      · rw [show r = rk from Fin.ext hrk, mul_one]
      · rw [mul_zero]; let z : Fin K := ⟨0, by omega⟩; let j : Fin K := ⟨r.1 + 1, by omega⟩
        have hzj : z ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [z, j] at this; omega
        have hk_not : k ∉ (pairGroupSubset hUK hK hzj).1 := by
          simp only [pairGroupSubset_val, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hk0 (congrArg Fin.val h),
            fun h ↦ hrk (by have := congrArg Fin.val h; dsimp [j] at this; omega)⟩
        have h0 := hdot (pairGroupSubset hUK hK hzj) hk_not
        rw [regime2A_zero_pair F hU1 hUK hK rfl (by dsimp [j]; omega) hzj,
          dotProduct_single, mul_one] at h0
        exact (by simpa [j] using h0 : v r = 0).symm
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext V; exact regime2S_dotProduct_regime2A F hU1 hUK k V.1 V.2

/-- Null-space alignment rank property for `U = K - 1` (`1 ≤ U`): for each user `k`, the matrix
of pairwise coefficient vectors `a_V` over pairs not containing `k` has rank `U - 1`. -/
theorem regime2A_nullRank (F : Type u) [Field F] {K U : ℕ} (hU1 : 1 ≤ U) (hUK : U = K - 1)
    (k : Fin K) :
    (Matrix.of fun (j : Fin U) (V : { V : GroupSubset K (K - U + 1) // k ∉ V.1 }) ↦
      regime2A F hU1 hUK V.1 j).rank = U - 1 := by
  let M : Matrix (Fin U) { V : GroupSubset K (K - U + 1) // k ∉ V.1 } F :=
    Matrix.of fun j V ↦ regime2A F hU1 hUK V.1 j
  have hnull := LinearMap.finrank_range_add_finrank_ker M.vecMulLinear
  have hrange : Module.finrank F (LinearMap.range M.vecMulLinear) = M.rank := by
    rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row]
  have hker : Module.finrank F (LinearMap.ker M.vecMulLinear) = 1 := by
    rw [regime2A_ker_vecMulLinear F hU1 hUK k,
      finrank_span_singleton (regime2S_ne_zero F hU1 hUK k)]
  rw [hrange, hker, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
  change M.rank = U - 1; omega

/-- Decodability rank property for `U = K - 1` (`1 ≤ U`): for every `U`-user subset `A ⊆ Fin K`,
the `U × U` matrix of rows `s_k` (`k ∈ A`) has full rank `U` over any field `F`. -/
theorem regime2S_decodableRank (F : Type u) [Field F] {K U : ℕ} (hU1 : 1 ≤ U) (hUK : U = K - 1)
    (A : Finset (Fin K)) (hA : A.card = U) :
    (Matrix.of fun (k : ↥A) (j : Fin U) ↦ regime2S F hUK k.1 j).rank = U := by
  let M : Matrix ↥A (Fin U) F := Matrix.of fun k j ↦ regime2S F hUK k.1 j
  change M.rank = U; rw [← Matrix.rank_transpose]
  refine ((Matrix.rank_eq_card_iff_vecMul_injective Mᵀ).mpr ?_).trans (Fintype.card_fin U)
  change Function.Injective Mᵀ.vecMulLinear; rw [injective_iff_map_eq_zero]; intro v hv
  have hdot (k : Fin K) (hkA : k ∈ A) : v ⬝ᵥ regime2S F hUK k = 0 := congr_fun hv ⟨k, hkA⟩
  have hsdiff : (Finset.univ \ A).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
      hA]
    omega
  obtain ⟨kd, hkd_eq⟩ := Finset.card_eq_one.mp hsdiff
  have hmem_of_ne {k : Fin K} (hne : k ≠ kd) : k ∈ A := by
    by_contra hkA
    have : k ∈ ({kd} : Finset (Fin K)) := hkd_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkA⟩
    exact hne (Finset.mem_singleton.mp this)
  by_cases hkd0 : kd.1 = 0
  · ext r; let k : Fin K := ⟨r.1 + 1, by omega⟩
    have hk_ne : k ≠ kd := fun h ↦ by have := congrArg Fin.val h; dsimp [k] at this; omega
    have h0 := hdot k (hmem_of_ne hk_ne)
    rw [regime2S_of_val_pos F hUK (by dsimp [k]; omega), dotProduct_single, mul_one] at h0
    simpa [k] using h0
  · let rd : Fin U := ⟨kd.1 - 1, by have := kd.isLt; omega⟩
    have hv_ne (r : Fin U) (hr : r ≠ rd) : v r = 0 := by
      let k : Fin K := ⟨r.1 + 1, by omega⟩
      have hk_ne : k ≠ kd := fun h ↦ hr <| Fin.ext <| by
        have := congrArg Fin.val h; dsimp [k, rd] at this ⊢; omega
      have h0 := hdot k (hmem_of_ne hk_ne)
      rw [regime2S_of_val_pos F hUK (by dsimp [k]; omega), dotProduct_single, mul_one] at h0
      simpa [k] using h0
    have hv_rd : v rd = 0 := by
      let z : Fin K := ⟨0, by omega⟩
      have hz_ne : z ≠ kd := fun h ↦ hkd0 (congrArg Fin.val h).symm
      have h0 := hdot z (hmem_of_ne hz_ne)
      rw [regime2S_of_val_eq_zero F hUK rfl] at h0; simp only [dotProduct, mul_one] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rd),
        Finset.sum_eq_zero fun r hr ↦ hv_ne r (Finset.ne_of_mem_erase hr), add_zero] at h0
      exact h0
    ext r; by_cases hr : r = rd
    · exact hr ▸ hv_rd
    · exact hv_ne r hr

/-- Deterministic linear-coding construction over any field `F` (`d = 1`, `E = F`) for Regime 2
(`K - U + 1 < U` and `U = K - 1`), achieving `activeV.card = neededKeyCount K U = K * (K - 1) / 2`
and satisfying the full-rank, null-space alignment, and decodability constraints. -/
theorem exists_regime2_coding (F : Type u) [Field F] {K U : ℕ}
    (hU_gt : K - U + 1 < U) (hUK : U = K - 1) :
    ∃ (activeV : Finset (GroupSubset K (K - U + 1)))
      (a : GroupSubset K (K - U + 1) → Fin U → F) (s : Fin K → Fin U → F),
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
  have hU1 : 1 ≤ U := by omega
  exact ⟨Finset.univ, regime2A F hU1 hUK, regime2S F hUK, card_groupSubset_regime2 hU_gt hUK,
    fun _ hV ↦ absurd (Finset.mem_univ _) hV, regime2A_fullRank F hU1 hUK,
    regime2S_dotProduct_regime2A F hU1 hUK, regime2A_nullRank F hU1 hUK,
    regime2S_decodableRank F hU1 hUK⟩

end RankProofs

end Papers.arxiv_2204_11364
