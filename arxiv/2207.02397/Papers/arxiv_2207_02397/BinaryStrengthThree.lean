module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahim Rahim, Nicholas J. Cavenagh,
   "Row-column factorial designs with strength at least 2", arXiv:2207.02397,
   https://arxiv.org/abs/2207.02397, DOI: https://doi.org/10.1016/j.laa.2023.02.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02397.Closure
public import Papers.arxiv_2207_02397.Abelian
public import PaperLib.Combinatorics.OrthogonalArray.Hadamard
public import PaperLib.Combinatorics.OrthogonalArray.RaoBound

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Classification of Binary Strength-Three Row-Column Factorial Designs

Complete formalization of Section 6 of Fahim Rahim and Nicholas J. Cavenagh, *Row-column factorial
designs with strength at least $2$* (`arXiv:2207.02397`), classifying all binary strength-$3$
row-column factorial designs $I_k(2^M, 2^N, 2, 3)$, under standard Lean axioms.

## Main declarations

- `isAdmissibleRCFD_two_pow_three_iff`: Lemma 18, admissibility criteria for $(k, 2^M, 2^N, 2,
  3)$ when `M ≤ N`.
- `rowWeight_mod_two_eq_two_pow_three`: Lemma 19, row-weight parity constancy in
  $\mathrm{OA}(2^M, 2^{M-1}, 2, 3)$.
- `Papers.arxiv_2207_02397.not_existsRCFD_two_pow_pred_two_pow_three`,
  `Papers.arxiv_2207_02397.not_existsRCFD_four_eight_eight_two_three`,
  `Papers.arxiv_2207_02397.not_existsRCFD_eight_sixteen_sixteen_two_three`: Corollary 10.
- `Papers.arxiv_2207_02397.circShift4`: `M` cyclic shifts of `(1, 1, 1, 1, 0, ..., 0)`.
- `isTIndependent_three_circulantWeightFour`: Lemma 20, `3`-independence of `circShift4 M` for
  `5 ≤ M`, `M ≠ 6`.
- `Papers.arxiv_2207_02397.isTIndependent_three_std_and_circulantWeightFour`: Corollary 11,
  `3`-independence of `I_M ∪ C_M` over `ZMod 2` for `5 ≤ M` and `M ≠ 6`.
- `Papers.arxiv_2207_02397.existsRCFD_two_pow_three_of_five_le`: Lemma 21,
  completeness for `5 ≤ M ≤ N`.
- `Papers.arxiv_2207_02397.existsRCFD_binary_three_small_cases`: Lemma 22, explicit witnesses
  $I_3(8, 8, 2, 3)$, $I_4(8, 16, 2, 3)$, $I_7(16, 16, 2, 3)$, and $I_8(16, 32, 2, 3)$.
- `Papers.arxiv_2207_02397.existsRCFD_two_pow_three_iff`: Theorem 10,
  complete classification of $I_k(2^M, 2^N, 2, 3)$ for `M ≤ N`.

## Source correspondence

`main.tex` (`lines 1464–1641`):
- Theorem 10 (, `lines 1469–1475, 1626–1640`): `existsRCFD_two_pow_three_iff`.
- Lemma 18 (, `lines 1477–1487`): `isAdmissibleRCFD_two_pow_three_iff`.
- Lemma 19 (, `lines 1492–1510`):
  `rowWeight_mod_two_eq_two_pow_three`.
- Corollary 10 (, `lines 1512–1522`):
  `not_existsRCFD_two_pow_pred_two_pow_three`, `not_existsRCFD_four_eight_eight_two_three`,
  `not_existsRCFD_eight_sixteen_sixteen_two_three`.
- Lemma 20 (, `lines 1532–1553`):
  `isTIndependent_three_circulantWeightFour`.
- Corollary 11 (`lines 1555–1557`): `isTIndependent_three_std_and_circulantWeightFour`.
- Lemma 21 (, `lines 1561–1598`): `existsRCFD_two_pow_three_of_five_le`.
- Lemma 22 (`lines 1600–1624`): `existsRCFD_binary_three_small_cases`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_02397

open OrthogonalArray Matrix RowColFactorialDesign

/-! ### Admissibility and Hadamard-code parity obstructions (Lemmas 18–19, Corollary 10) -/

/-- **Lemma 18**: for `M ≤ N`, `(k, 2^M, 2^N, 2, 3)` is admissible iff
`3 ≤ k`, `k ≤ M + N`, `3 ≤ M`, and `k ≤ 2 ^ (M - 1)`. -/
theorem isAdmissibleRCFD_two_pow_three_iff {k M N : ℕ} (hMN : M ≤ N) :
    IsAdmissibleRCFD k (2 ^ M) (2 ^ N) 2 3 ↔
      3 ≤ k ∧ k ≤ M + N ∧ 3 ≤ M ∧ k ≤ 2 ^ (M - 1) := by
  refine ⟨fun h ↦ ?_, fun ⟨hk3, hksum, hM3, hkpow⟩ ↦ ?_⟩
  · have htriv := h.triviality
    have hM3 : 3 ≤ M := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp htriv.1
    have hksum : k ≤ M + N :=
      (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (by simpa [pow_add] using htriv.2.2.1)
    have hrao := (isAdmissibleRCFD_iff.mp h).2.1.rao_bound_three_binary
    obtain ⟨d, rfl⟩ : ∃ d, M = d + 1 := ⟨M - 1, by omega⟩
    rw [pow_succ'] at hrao
    exact ⟨htriv.2.2.2, hksum, hM3, by simpa using Nat.le_of_mul_le_mul_left hrao (by decide)⟩
  · have hoaM := (existsOA_two_pow_three hM3).mono_degree hk3 hkpow
    have hoaN := (existsOA_two_pow_three (by omega : 3 ≤ N)).mono_degree hk3
      (le_trans hkpow (Nat.pow_le_pow_right (by decide) (by omega)))
    exact isAdmissibleRCFD_iff.mpr
      ⟨by rw [← pow_add]; exact Nat.pow_dvd_pow 2 hksum, hoaM, hoaN⟩

/-- **Lemma 19**: for `3 ≤ M`, in any binary strength-`3`
orthogonal array $\mathrm{OA}(2^M, 2^{M-1}, 2, 3)$, any two rows have the same Hamming weight
modulo `2`. -/
theorem rowWeight_mod_two_eq_two_pow_three {M : ℕ} (hM : 3 ≤ M)
    {K : Fin (2 ^ M) → Fin (2 ^ (M - 1)) → Fin 2} (hK : IsStrengthOA 3 K)
    (i₁ i₂ : Fin (2 ^ M)) :
    Nat.card {c : Fin (2 ^ (M - 1)) // K i₁ c = 1} % 2 =
      Nat.card {c : Fin (2 ^ (M - 1)) // K i₂ c = 1} % 2 :=
  hK.rowWeight_mod_two_eq_two_pow hM i₁ i₂

/-- General extremal parity obstruction for Corollary 10: for `3 ≤ M`, no binary strength-`3`
design of type $I_{2^{M-1}}(2^M, 2^M, 2, 3)$ exists. -/
theorem not_existsRCFD_two_pow_pred_two_pow_three {M : ℕ} (hM : 3 ≤ M) :
    ¬ ExistsRCFD (2 ^ (M - 1)) (2 ^ M) (2 ^ M) 2 3 := by
  intro h; obtain ⟨D, hD⟩ := existsRCFD_iff.mp h
  have hw : ∀ i j : Fin (2 ^ M),
      Nat.card {c : Fin (2 ^ (M - 1)) // D i j c = 1} % 2 =
        Nat.card {c : Fin (2 ^ (M - 1)) // D 0 0 c = 1} % 2 := fun i j ↦
    ((hD.row_oa i).rowWeight_mod_two_eq_two_pow hM j 0).trans
      ((hD.col_oa 0).rowWeight_mod_two_eq_two_pow hM i 0)
  let c₀ := Nat.card {c : Fin (2 ^ (M - 1)) // D 0 0 c = 1} % 2
  have hpowpos : 0 < 2 ^ (M - 1) := pow_pos (by decide) _
  let v : Fin (2 ^ (M - 1)) → Fin 2 :=
    fun c ↦ if c.val = 0 then (if c₀ = 0 then 1 else 0) else 0
  have hv_card : Nat.card {c : Fin (2 ^ (M - 1)) // v c = 1} = if c₀ = 0 then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    split_ifs with h0
    · rw [show Finset.univ.filter (fun c : Fin (2 ^ (M - 1)) ↦ v c = 1) = {⟨0, hpowpos⟩} from by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, v,
          h0, ↓reduceIte, Fin.ext_iff]; split_ifs with hc <;> simp [hc], Finset.card_singleton]
    · rw [show Finset.univ.filter (fun c : Fin (2 ^ (M - 1)) ↦ v c = 1) = ∅ from by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, v, h0, ↓reduceIte]; split_ifs <;> decide, Finset.card_empty]
  have hcell := hD.isRowColFactorialDesign.cellFiberCount_mul_pow v
  rw [cellFiberCount_eq_card_filter] at hcell; simp only [Fintype.card_fin] at hcell
  have hpos : 0 < (Finset.univ.filter (fun p : Fin (2 ^ M) × Fin (2 ^ M) ↦
      D p.1 p.2 = v)).card :=
    Nat.pos_of_ne_zero fun h0 ↦ by
      have hmul : 0 < 2 ^ M * 2 ^ M := mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
      rw [h0, zero_mul] at hcell; exact hmul.ne' hcell.symm
  obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp hpos
  have hc₀ : c₀ = 0 ∨ c₀ = 1 :=
    Nat.mod_two_eq_zero_or_one (Nat.card {c : Fin (2 ^ (M - 1)) // D 0 0 c = 1})
  have hv_mod : Nat.card {c : Fin (2 ^ (M - 1)) // v c = 1} % 2 ≠ c₀ := by
    rw [hv_card]; rcases hc₀ with hc | hc <;> rw [hc] <;> decide
  have hwij := hw i j; rw [(Finset.mem_filter.mp hij).2] at hwij; exact hv_mod hwij

/-- **Corollary 10**: no design of type $I_4(8, 8, 2, 3)$ exists.
-/
theorem not_existsRCFD_four_eight_eight_two_three : ¬ ExistsRCFD 4 8 8 2 3 := by
  simpa using not_existsRCFD_two_pow_pred_two_pow_three (M := 3) (by decide)

/-- **Corollary 10**: no design of type $I_8(16, 16, 2, 3)$
exists. -/
theorem not_existsRCFD_eight_sixteen_sixteen_two_three : ¬ ExistsRCFD 8 16 16 2 3 := by
  simpa using not_existsRCFD_two_pow_pred_two_pow_three (M := 4) (by decide)

/-! ### Circulant weight-`4` family and `5 ≤ M` construction (Lemmas 20–21, Corollary 11) -/

/-- Row `i` of the `M × M` circulant binary matrix whose ones occupy `4` cyclically consecutive
positions starting at `i`. -/
def circShift4 (M : ℕ) (i j : Fin M) : ZMod 2 :=
  if (j.val + M - i.val) % M < 4 then 1 else 0

private lemma mod_sub_add_cancel {M a b : ℕ} (ha : a < M) (hb : b < M) :
    ((a + b) % M + M - a) % M = b := by
  by_cases h : a + b < M
  · rw [Nat.mod_eq_of_lt h, show a + b + M - a = b + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hb]
  · rw [show a + b = (a + b - M) + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : a + b - M < M),
      show a + b - M + M - a = b by omega, Nat.mod_eq_of_lt hb]

private lemma add_mod_sub_cancel {M a b : ℕ} (ha : a < M) (hb : b < M) :
    (a + (b + M - a) % M) % M = b := by
  by_cases h : a ≤ b
  · rw [show b + M - a = (b - a) + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : b - a < M), show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (by omega : b + M - a < M), show a + (b + M - a) = b + M by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma circShift4_apply_add {M : ℕ} (hM : 4 ≤ M) (i : Fin M) (r : Fin 4) :
    circShift4 M i ⟨(i.val + r.val) % M, Nat.mod_lt _ (by omega)⟩ = 1 := by
  dsimp only [circShift4]
  rw [mod_sub_add_cancel i.isLt (by have := r.isLt; omega), ite_eq_left (by omega)]

private lemma card_support_circShift4 {M : ℕ} (hM : 4 ≤ M) (i : Fin M) :
    (Finset.univ.filter (fun j : Fin M ↦ circShift4 M i j ≠ 0)).card = 4 := by
  have hsup : Finset.univ.filter (fun j : Fin M ↦ circShift4 M i j ≠ 0) =
      Finset.univ.image (fun r : Fin 4 ↦ ⟨(i.val + r.val) % M, Nat.mod_lt _ (by omega)⟩) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hne
      have hlt : (j.val + M - i.val) % M < 4 := by
        dsimp only [circShift4] at hne; by_contra hge; rw [ite_eq_right hge] at hne; exact hne rfl
      exact ⟨⟨(j.val + M - i.val) % M, hlt⟩, Fin.ext (add_mod_sub_cancel i.isLt j.isLt)⟩
    · rintro ⟨r, rfl⟩; rw [circShift4_apply_add hM i r]; exact one_ne_zero
  rw [hsup, Finset.card_image_of_injective _ fun r₁ r₂ heq ↦ ?_, Finset.card_fin]
  have h1 := mod_sub_add_cancel i.isLt (by have := r₁.isLt; omega : r₁.val < M)
  have h2 := mod_sub_add_cancel i.isLt (by have := r₂.isLt; omega : r₂.val < M)
  rw [show (i.val + r₁.val) % M = (i.val + r₂.val) % M from congrArg Fin.val heq] at h1
  exact Fin.ext (h1.symm.trans h2)

private lemma circShift4_injective {M : ℕ} (hM : 5 ≤ M) : Function.Injective (circShift4 M) := by
  intro i₁ i₂ heq
  let x' : Fin M := ⟨(i₁.val + (M - 1)) % M, Nat.mod_lt _ (by omega)⟩
  have hx1 : circShift4 M i₁ x' = 0 := by
    dsimp only [circShift4, x']
    rw [mod_sub_add_cancel i₁.isLt (by omega : M - 1 < M), ite_eq_right (by omega)]
  have hx2 : circShift4 M i₂ x' = 0 := (congrFun heq x').symm.trans hx1
  have hi1 : circShift4 M i₂ i₁ = 1 := by
    have h0 := circShift4_apply_add (by omega) i₁ 0
    have hpt : (⟨(i₁.val + (0 : Fin 4).val) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = i₁ :=
      Fin.ext (by simp [Nat.mod_eq_of_lt i₁.isLt])
    rw [hpt] at h0; exact (congrFun heq i₁).symm.trans h0
  let d := (i₁.val + M - i₂.val) % M
  have hd4 : d < 4 := by
    dsimp only [circShift4] at hi1
    by_contra hge; rw [ite_eq_right hge] at hi1; exact zero_ne_one hi1
  by_cases hd0 : d = 0
  · have h := add_mod_sub_cancel i₂.isLt i₁.isLt
    change (i₂.val + d) % M = i₁.val at h
    rw [hd0, add_zero, Nat.mod_eq_of_lt i₂.isLt] at h; exact Fin.ext h.symm
  · exfalso
    have harg : x'.val = (i₂.val + (d - 1)) % M := by
      have h21 : (i₂.val + d) % M = i₁.val := add_mod_sub_cancel i₂.isLt i₁.isLt
      calc x'.val = (i₁.val + (M - 1)) % M := rfl
        _ = ((i₂.val + d) % M + (M - 1)) % M := by rw [h21]
        _ = (i₂.val + (d + (M - 1))) % M := by rw [Nat.mod_add_mod, add_assoc]
        _ = (i₂.val + ((d - 1) + M)) % M := by rw [show d + (M - 1) = (d - 1) + M by omega]
        _ = (i₂.val + (d - 1)) % M := by rw [← add_assoc, Nat.add_mod_right]
    have hsub : (x'.val + M - i₂.val) % M = d - 1 := by
      have hm := mod_sub_add_cancel i₂.isLt (by omega : d - 1 < M)
      rwa [← harg] at hm
    have hx1' : circShift4 M i₂ x' = 1 := by
      dsimp only [circShift4]; rw [hsub, ite_eq_left (by omega)]
    exact one_ne_zero (hx1'.symm.trans hx2)

private lemma card_support_add_zmod_two {M : ℕ} (u v : Fin M → ZMod 2) :
    (Finset.univ.filter (fun j : Fin M ↦ u j + v j ≠ 0)).card +
      2 * (Finset.univ.filter (fun j : Fin M ↦ u j ≠ 0 ∧ v j ≠ 0)).card =
      (Finset.univ.filter (fun j : Fin M ↦ u j ≠ 0)).card +
        (Finset.univ.filter (fun j : Fin M ↦ v j ≠ 0)).card := by
  let S := Finset.univ.filter (fun j : Fin M ↦ u j ≠ 0)
  let T := Finset.univ.filter (fun j : Fin M ↦ v j ≠ 0)
  have hsum : Finset.univ.filter (fun j : Fin M ↦ u j + v j ≠ 0) = (S \ T) ∪ (T \ S) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff, S, T]
    have hbin : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hbin (u j) with hu | hu <;> rcases hbin (v j) with hv | hv <;>
      simp [hu, hv, show (1 + 1 : ZMod 2) = 0 by decide]
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ (Finset.mem_sdiff.mp hj2).2 (Finset.mem_sdiff.mp hj1).1
  rw [hsum, Finset.card_union_of_disjoint hdisj,
    show Finset.univ.filter (fun j : Fin M ↦ u j ≠ 0 ∧ v j ≠ 0) = S ∩ T from by
      ext j; simp [S, T]]
  change (S \ T).card + (T \ S).card + 2 * (S ∩ T).card = S.card + T.card
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at h2
  have := Finset.card_le_card (Finset.inter_subset_left : S ∩ T ⊆ S)
  have := Finset.card_le_card (Finset.inter_subset_right : S ∩ T ⊆ T)
  omega

private lemma card_support_le_of_add_eq {M : ℕ} {u v w : Fin M → ZMod 2} (h : u + v = w) :
    (Finset.univ.filter (fun j : Fin M ↦ w j ≠ 0)).card ≤
      (Finset.univ.filter (fun j : Fin M ↦ u j ≠ 0)).card +
        (Finset.univ.filter (fun j : Fin M ↦ v j ≠ 0)).card := by
  subst h; simp only [Pi.add_apply]; have := card_support_add_zmod_two u v; omega

private lemma card_support_mod_two_of_add_eq {M : ℕ} {u v w : Fin M → ZMod 2} (h : u + v = w) :
    (Finset.univ.filter (fun j : Fin M ↦ w j ≠ 0)).card % 2 =
      ((Finset.univ.filter (fun j : Fin M ↦ u j ≠ 0)).card +
        (Finset.univ.filter (fun j : Fin M ↦ v j ≠ 0)).card) % 2 := by
  subst h; simp only [Pi.add_apply]; have := card_support_add_zmod_two u v; omega

private lemma circShift4_add_ne_of_shift_two {M : ℕ} (hM : 7 ≤ M) (i₁ i₂ i₃ : Fin M)
    (hd : (i₂.val + M - i₁.val) % M = 2) :
    circShift4 M i₁ + circShift4 M i₂ ≠ circShift4 M i₃ := by
  intro heq
  let pt : ℕ → Fin M := fun k ↦ ⟨(i₁.val + k) % M, Nat.mod_lt _ (by omega)⟩
  have hi₂_eq : i₂.val = (i₁.val + 2) % M := by
    have h := add_mod_sub_cancel i₁.isLt i₂.isLt; rw [hd] at h; exact h.symm
  have hpt1 : ∀ k < M, circShift4 M i₁ (pt k) = if k < 4 then 1 else 0 := fun k hk ↦ by
    dsimp only [circShift4, pt]; rw [mod_sub_add_cancel i₁.isLt hk]
  have hpt2 : ∀ k : ℕ, 2 ≤ k → k < M →
      circShift4 M i₂ (pt k) = if k - 2 < 4 then 1 else 0 := fun k hk2 hkM ↦ by
    dsimp only [circShift4, pt]
    have harg : (i₁.val + k) % M = (i₂.val + (k - 2)) % M := by
      rw [hi₂_eq, Nat.mod_add_mod, add_assoc, show 2 + (k - 2) = k by omega]
    have hsub := mod_sub_add_cancel i₂.isLt (by omega : k - 2 < M)
    rw [← harg] at hsub; rw [hsub]
  have hpt2_0 : circShift4 M i₂ (pt 0) = 0 := by
    dsimp only [circShift4, pt]
    have harg : (i₁.val + 0) % M = (i₂.val + (M - 2)) % M := by
      rw [add_zero, Nat.mod_eq_of_lt i₁.isLt, hi₂_eq, Nat.mod_add_mod, add_assoc,
        show 2 + (M - 2) = M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i₁.isLt]
    have hsub := mod_sub_add_cancel i₂.isLt (by omega : M - 2 < M)
    rw [← harg] at hsub; rw [hsub, ite_eq_right (by omega)]
  have hpt2_1 : circShift4 M i₂ (pt 1) = 0 := by
    dsimp only [circShift4, pt]
    have harg : (i₁.val + 1) % M = (i₂.val + (M - 1)) % M := by
      rw [hi₂_eq, Nat.mod_add_mod, add_assoc, show 2 + (M - 1) = M + 1 by omega,
        show i₁.val + (M + 1) = (i₁.val + 1) + M by omega, Nat.add_mod_right]
    have hsub := mod_sub_add_cancel i₂.isLt (by omega : M - 1 < M)
    rw [← harg] at hsub; rw [hsub, ite_eq_right (by omega)]
  have hu0 : circShift4 M i₃ (pt 0) = 1 := by
    rw [← heq, Pi.add_apply, hpt1 0 (by omega), hpt2_0]; decide
  have hu1 : circShift4 M i₃ (pt 1) = 1 := by
    rw [← heq, Pi.add_apply, hpt1 1 (by omega), hpt2_1]; decide
  have hu2 : circShift4 M i₃ (pt 2) = 0 := by
    rw [← heq, Pi.add_apply, hpt1 2 (by omega), hpt2 2 (by decide) (by omega)]; decide
  have hu4 : circShift4 M i₃ (pt 4) = 1 := by
    rw [← heq, Pi.add_apply, hpt1 4 (by omega), hpt2 4 (by decide) (by omega)]; decide
  let s := (i₁.val + M - i₃.val) % M
  have hs4 : s < 4 := by
    by_contra hge
    have h0 : circShift4 M i₃ (pt 0) = 0 := by
      dsimp only [circShift4, pt]; simp only [add_zero, Nat.mod_eq_of_lt i₁.isLt]
      exact ite_eq_right hge
    rw [h0] at hu0; exact zero_ne_one hu0
  have hval_k : ∀ k : ℕ, circShift4 M i₃ (pt k) = if (s + k) % M < 4 then 1 else 0 := fun k ↦ by
    dsimp only [circShift4, pt]
    have h13 : (i₃.val + s) % M = i₁.val := add_mod_sub_cancel i₃.isLt i₁.isLt
    have harg : (i₁.val + k) % M = (i₃.val + (s + k) % M) % M := calc
      (i₁.val + k) % M = ((i₃.val + s) % M + k) % M := by rw [h13]
      _ = (i₃.val + s + k) % M := Nat.mod_add_mod _ _ _
      _ = (i₃.val + (s + k)) % M := by rw [add_assoc]
      _ = (i₃.val + (s + k) % M) % M := (Nat.add_mod_mod _ _ _).symm
    have hsub := mod_sub_add_cancel i₃.isLt (Nat.mod_lt (s + k) (by omega))
    rw [← harg] at hsub; rw [hsub]
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with hs | hs | hs | hs
  · rw [hval_k 2, hs, zero_add, Nat.mod_eq_of_lt (by omega), ite_eq_left (by decide)] at hu2
    exact one_ne_zero hu2
  · rw [hval_k 2, hs, show 1 + 2 = 3 by rfl, Nat.mod_eq_of_lt (by omega),
      ite_eq_left (by decide)] at hu2; exact one_ne_zero hu2
  · rw [hval_k 4, hs, show 2 + 4 = 6 by rfl, Nat.mod_eq_of_lt (by omega),
      ite_eq_right (by decide)] at hu4; exact zero_ne_one hu4
  · rw [hval_k 1, hs, show 3 + 1 = 4 by rfl, Nat.mod_eq_of_lt (by omega),
      ite_eq_right (by decide)] at hu1; exact zero_ne_one hu1

private lemma circShift4_add_ne_circShift4 {M : ℕ} (hM : 5 ≤ M) (hM6 : M ≠ 6)
    (i₁ i₂ i₃ : Fin M) (h₁₂ : i₁ ≠ i₂) :
    circShift4 M i₁ + circShift4 M i₂ ≠ circShift4 M i₃ := by
  intro heq
  have hw := card_support_add_zmod_two (circShift4 M i₁) (circShift4 M i₂)
  change (Finset.univ.filter (fun j : Fin M ↦ (circShift4 M i₁ + circShift4 M i₂) j ≠ 0)).card +
    2 * (Finset.univ.filter (fun j : Fin M ↦
      circShift4 M i₁ j ≠ 0 ∧ circShift4 M i₂ j ≠ 0)).card = _ at hw
  rw [heq, card_support_circShift4 (by omega), card_support_circShift4 (by omega),
    card_support_circShift4 (by omega)] at hw
  have hinter : (Finset.univ.filter (fun j : Fin M ↦
      circShift4 M i₁ j ≠ 0 ∧ circShift4 M i₂ j ≠ 0)).card = 2 := by omega
  have hM7 : 7 ≤ M := by
    by_contra hlt; obtain rfl : M = 5 := by omega
    let S₁ := Finset.univ.filter (fun j : Fin 5 ↦ circShift4 5 i₁ j ≠ 0)
    let S₂ := Finset.univ.filter (fun j : Fin 5 ↦ circShift4 5 i₂ j ≠ 0)
    have hcard := Finset.card_union_add_card_inter S₁ S₂
    rw [card_support_circShift4 (by decide), card_support_circShift4 (by decide)] at hcard
    have hunion : (S₁ ∪ S₂).card ≤ 5 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
    have heqI : S₁ ∩ S₂ = Finset.univ.filter (fun j : Fin 5 ↦
        circShift4 5 i₁ j ≠ 0 ∧ circShift4 5 i₂ j ≠ 0) := by ext j; simp [S₁, S₂]
    rw [heqI, hinter] at hcard; omega
  let d := (i₂.val + M - i₁.val) % M
  have hd_lt : d < M := Nat.mod_lt _ (by omega)
  have hd0 : d ≠ 0 := fun hd0 ↦ by
    apply h₁₂; apply Fin.ext
    have hmod := add_mod_sub_cancel i₁.isLt i₂.isLt; change (i₁.val + d) % M = i₂.val at hmod
    rwa [hd0, add_zero, Nat.mod_eq_of_lt i₁.isLt] at hmod
  let g : Fin 4 → Fin M := fun r ↦ ⟨(i₂.val + r.val) % M, Nat.mod_lt _ (by omega)⟩
  have hg_inj : Function.Injective g := fun r₁ r₂ hrg ↦ by
    have e1 := mod_sub_add_cancel i₂.isLt (by omega : r₁.val < M)
    have e2 := mod_sub_add_cancel i₂.isLt (by omega : r₂.val < M)
    rw [show (i₂.val + r₁.val) % M = (i₂.val + r₂.val) % M from congrArg Fin.val hrg] at e1
    exact Fin.ext (e1.symm.trans e2)
  have hcard_r : (Finset.univ.filter (fun r : Fin 4 ↦ (d + r.val) % M < 4)).card = 2 := by
    have hcond : ∀ r : Fin 4, circShift4 M i₁ (g r) ≠ 0 ↔ (d + r.val) % M < 4 := fun r ↦ by
      dsimp only [circShift4, g]
      have h12 : (i₁.val + d) % M = i₂.val := add_mod_sub_cancel i₁.isLt i₂.isLt
      have harg : (i₂.val + r.val) % M = (i₁.val + (d + r.val) % M) % M := calc
        (i₂.val + r.val) % M = ((i₁.val + d) % M + r.val) % M := by rw [h12]
        _ = (i₁.val + d + r.val) % M := Nat.mod_add_mod _ _ _
        _ = (i₁.val + (d + r.val)) % M := by rw [add_assoc]
        _ = (i₁.val + (d + r.val) % M) % M := (Nat.add_mod_mod _ _ _).symm
      have hsub := mod_sub_add_cancel i₁.isLt (Nat.mod_lt (d + r.val) (by omega))
      rw [← harg] at hsub; rw [hsub]; split_ifs with h <;> simp [h]
    have hfilt_eq : Finset.univ.filter (fun j : Fin M ↦
          circShift4 M i₁ j ≠ 0 ∧ circShift4 M i₂ j ≠ 0) =
        Finset.image g (Finset.univ.filter (fun r : Fin 4 ↦ (d + r.val) % M < 4)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hj1, hj2⟩
        have hlt : (j.val + M - i₂.val) % M < 4 := by
          dsimp only [circShift4] at hj2; by_contra hge; rw [ite_eq_right hge] at hj2; exact hj2 rfl
        let r₀ : Fin 4 := ⟨(j.val + M - i₂.val) % M, hlt⟩
        have hgr : g r₀ = j := Fin.ext (add_mod_sub_cancel i₂.isLt j.isLt)
        exact ⟨r₀, (hcond r₀).mp (hgr ▸ hj1), hgr⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨(hcond r).mpr hr, by rw [circShift4_apply_add (by omega) i₂ r]; exact one_ne_zero⟩
    rwa [hfilt_eq, Finset.card_image_of_injective _ hg_inj] at hinter
  have hd_cases : d = 2 ∨ d = M - 2 := by
    by_contra hnot
    rcases (by omega : d = 1 ∨ d = 3 ∨ (4 ≤ d ∧ d ≤ M - 4) ∨ d = M - 3 ∨ d = M - 1) with
      hd1 | hd3 | ⟨hd4, hdM4⟩ | hdM3 | hdM1
    · have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆
          Finset.univ.filter (fun r : Fin 4 ↦ (1 + r.val) % M < 4) := fun r hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega
      rw [hd1] at hcard_r; exact absurd (hcard_r ▸ Finset.card_le_card hsub) (by decide)
    · have hsub : Finset.univ.filter (fun r : Fin 4 ↦ (3 + r.val) % M < 4) ⊆ {0} := fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hr ⊢
        rw [Nat.mod_eq_of_lt (by have := r.isLt; omega)] at hr; exact Fin.ext (by omega)
      rw [hd3] at hcard_r; exact absurd (hcard_r ▸ Finset.card_le_card hsub) (by decide)
    · have h0 : Finset.univ.filter (fun r : Fin 4 ↦ (d + r.val) % M < 4) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro r _
        rw [Nat.mod_eq_of_lt (by have := r.isLt; omega)]; omega
      rw [h0, Finset.card_empty] at hcard_r; exact absurd hcard_r (by decide)
    · have hsub : Finset.univ.filter (fun r : Fin 4 ↦ (M - 3 + r.val) % M < 4) ⊆ {3} :=
        fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hr ⊢
          by_contra hne3; rw [Nat.mod_eq_of_lt (by have := r.isLt; omega)] at hr; omega
      rw [hdM3] at hcard_r; exact absurd (hcard_r ▸ Finset.card_le_card hsub) (by decide)
    · have hsub : ({1, 2, 3} : Finset (Fin 4)) ⊆
          Finset.univ.filter (fun r : Fin 4 ↦ (M - 1 + r.val) % M < 4) := fun r hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and] at hr ⊢
        rcases hr with rfl | rfl | rfl
        · rw [show M - 1 + (1 : Fin 4).val = 0 + M by dsimp; omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; decide
        · rw [show M - 1 + (2 : Fin 4).val = 1 + M by dsimp; omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; decide
        · rw [show M - 1 + (3 : Fin 4).val = 2 + M by dsimp; omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; decide
      rw [hdM1] at hcard_r; exact absurd (hcard_r ▸ Finset.card_le_card hsub) (by decide)
  rcases hd_cases with hd2 | hdM2
  · exact circShift4_add_ne_of_shift_two hM7 i₁ i₂ i₃ hd2 heq
  · have hd2 : (i₁.val + M - i₂.val) % M = 2 := by
      have hi₂ : i₂.val = (i₁.val + (M - 2)) % M := by
        have h12 := add_mod_sub_cancel i₁.isLt i₂.isLt
        change (i₁.val + d) % M = i₂.val at h12; exact (hdM2 ▸ h12).symm
      have hi₁ : i₁.val = (i₂.val + 2) % M := by
        rw [hi₂, Nat.mod_add_mod, add_assoc, show M - 2 + 2 = M by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i₁.isLt]
      rw [hi₁, mod_sub_add_cancel i₂.isLt (by omega)]
    rw [add_comm] at heq; exact circShift4_add_ne_of_shift_two hM7 i₂ i₁ i₃ hd2 heq

/-- **Lemma 20**: for `5 ≤ M` and `M ≠ 6`, the `M` cyclic
shifts of `(1, 1, 1, 1, 0, ..., 0)` in `Fin M → ZMod 2` are `3`-independent over `ZMod 2`. -/
theorem isTIndependent_three_circulantWeightFour {M : ℕ} (hM : 5 ≤ M) (hM6 : M ≠ 6) :
    IsTIndependent (ZMod 2) 3 (fun i : Fin M ↦ circShift4 M i) := by
  refine isTIndependent_three_zmod_two_iff.mpr ⟨by rw [Fintype.card_fin]; omega,
    fun i h0 ↦ ?_, circShift4_injective hM, fun i₁ i₂ i₃ h₁₂ _ _ hsum ↦ ?_⟩
  · have := congrFun h0 ⟨(i.val + (0 : Fin 4).val) % M, Nat.mod_lt _ (by omega)⟩
    rw [circShift4_apply_add (by omega) i 0] at this; exact one_ne_zero this
  · exact circShift4_add_ne_circShift4 hM hM6 i₁ i₂ i₃ h₁₂
      ((add_eq_zero_iff_eq_neg.mp (by simpa [add_assoc] using hsum)).trans
        (funext fun j ↦ CharTwo.neg_eq _))

private lemma isTIndependent_three_std_union_evenWeightFour {M : ℕ} (hM : 5 ≤ M)
    (C : Matrix (Fin M) (Fin M) (ZMod 2))
    (hwC : ∀ i : Fin M, (Finset.univ.filter (fun j : Fin M ↦ C i j ≠ 0)).card = 4)
    (hCinj : Function.Injective C.row)
    (hC3 : ∀ i₁ i₂ i₃ : Fin M, i₁ ≠ i₂ → C.row i₁ + C.row i₂ ≠ C.row i₃) :
    IsTIndependent (ZMod 2) 3
      (Sum.elim (1 : Matrix (Fin M) (Fin M) (ZMod 2)).row C.row) := by
  let v := Sum.elim (1 : Matrix (Fin M) (Fin M) (ZMod 2)).row C.row
  have hwI : ∀ i : Fin M,
      (Finset.univ.filter (fun j : Fin M ↦ (1 : Matrix (Fin M) (Fin M) (ZMod 2)).row i j ≠ 0)).card
        = 1 := fun i ↦ by
    rw [show Finset.univ.filter (fun j : Fin M ↦
        (1 : Matrix (Fin M) (Fin M) (ZMod 2)).row i j ≠ 0) = {i} from by
      ext j; simp [Matrix.one_apply, eq_comm], Finset.card_singleton]
  have hv_wt : ∀ c : Fin M ⊕ Fin M,
      (Finset.univ.filter (fun j : Fin M ↦ v c j ≠ 0)).card =
        Sum.elim (fun _ ↦ 1) (fun _ ↦ 4) c := by rintro (i | i) <;> [exact hwI i; exact hwC i]
  refine isTIndependent_three_zmod_two_iff.mpr ⟨by simp; omega, ?_, ?_, ?_⟩
  · intro c hc
    have hcard := congrArg (fun f : Fin M → ZMod 2 ↦
      (Finset.univ.filter (fun j : Fin M ↦ f j ≠ 0)).card) hc
    simp only [Pi.zero_apply, ne_eq, not_true_eq_false, Finset.filter_false,
      Finset.card_empty] at hcard
    rw [hv_wt] at hcard; rcases c with i | i <;> simp at hcard
  · rintro (i₁ | i₁) (i₂ | i₂) heq
    · have h := congrFun heq i₁; simp [Matrix.one_apply] at h; exact congrArg Sum.inl h.symm
    · have h := congrArg (fun f : Fin M → ZMod 2 ↦
        (Finset.univ.filter (fun j : Fin M ↦ f j ≠ 0)).card) heq
      rw [hv_wt (Sum.inl i₁), hv_wt (Sum.inr i₂)] at h; cases h
    · have h := congrArg (fun f : Fin M → ZMod 2 ↦
        (Finset.univ.filter (fun j : Fin M ↦ f j ≠ 0)).card) heq
      rw [hv_wt (Sum.inr i₁), hv_wt (Sum.inl i₂)] at h; cases h
    · exact congrArg Sum.inr (hCinj heq)
  · intro c₁ c₂ c₃ h₁₂ _ _ hsum
    have heq : v c₁ + v c₂ = v c₃ :=
      (add_eq_zero_iff_eq_neg.mp (by simpa [add_assoc] using hsum)).trans
        (funext fun j ↦ CharTwo.neg_eq _)
    have hswap : ∀ x y z : Fin M ⊕ Fin M, v x + v y = v z → v x + v z = v y := fun x y z h ↦ by
      rw [← h, ← add_assoc, add_comm (v x + v x) (v y)]
      simpa using (show v y + (v x + v x) = v y by
        rw [show v x + v x = 0 from funext fun _ ↦ CharTwo.add_self_eq_zero _, add_zero])
    have hle := card_support_le_of_add_eq heq
    have hmod := card_support_mod_two_of_add_eq heq
    rcases c₁ with i₁ | i₁ <;> rcases c₂ with i₂ | i₂ <;> rcases c₃ with i₃ | i₃
    · rw [hv_wt, hv_wt, hv_wt] at hmod; simp at hmod
    · rw [hv_wt, hv_wt, hv_wt] at hle; simp at hle
    · have hle2 := card_support_le_of_add_eq (hswap _ _ _ heq)
      rw [hv_wt, hv_wt, hv_wt] at hle2; simp at hle2
    · rw [hv_wt, hv_wt, hv_wt] at hmod; simp at hmod
    · rw [add_comm] at heq; have hle2 := card_support_le_of_add_eq (hswap _ _ _ heq)
      rw [hv_wt, hv_wt, hv_wt] at hle2; simp at hle2
    · rw [hv_wt, hv_wt, hv_wt] at hmod; simp at hmod
    · rw [hv_wt, hv_wt, hv_wt] at hmod; simp at hmod
    · exact hC3 i₁ i₂ i₃ (fun h ↦ h₁₂ (congrArg Sum.inr h)) heq

/-- **Corollary 11**: for `5 ≤ M` and `M ≠ 6`, the union of the standard basis of
`Fin M → ZMod 2` and the `M` cyclic weight-`4` vectors is `3`-independent over `ZMod 2`. -/
theorem isTIndependent_three_std_and_circulantWeightFour {M : ℕ} (hM : 5 ≤ M) (hM6 : M ≠ 6) :
    IsTIndependent (ZMod 2) 3
      (Sum.elim (1 : Matrix (Fin M) (Fin M) (ZMod 2)).row (fun i : Fin M ↦ circShift4 M i)) := by
  have heq : (fun i : Fin M ↦ circShift4 M i) = (Matrix.of (circShift4 M)).row := rfl
  rw [heq]
  exact isTIndependent_three_std_union_evenWeightFour hM (Matrix.of (circShift4 M))
    (card_support_circShift4 (by omega)) (circShift4_injective hM)
    (fun i₁ i₂ i₃ h₁₂ ↦ circShift4_add_ne_circShift4 hM hM6 i₁ i₂ i₃ h₁₂)

private lemma isTIndependent_three_pad_zero_add_std {M r N : ℕ} (hMN : M + r ≤ N)
    {C_idx : Type*} [Fintype C_idx] (hC_card : 3 ≤ Fintype.card C_idx)
    (u : C_idx → Fin M → ZMod 2) (hu : IsTIndependent (ZMod 2) 3 u) :
    IsTIndependent (ZMod 2) 3 (Sum.elim
      (fun c j ↦ if hj : j.val < M then u c ⟨j.val, hj⟩ else 0)
      (fun (a : Fin r) (j : Fin N) ↦ if j.val = M + a.val then (1 : ZMod 2) else 0)) := by
  let v : C_idx ⊕ Fin r → Fin N → ZMod 2 := Sum.elim
    (fun c j ↦ if hj : j.val < M then u c ⟨j.val, hj⟩ else 0)
    (fun (a : Fin r) (j : Fin N) ↦ if j.val = M + a.val then 1 else 0)
  have hu_prop := isTIndependent_three_zmod_two_iff.mp hu
  have hv0 : ∀ x : C_idx ⊕ Fin r, v x ≠ 0 := by
    rintro (c | a) h0
    · apply hu_prop.2.1 c; ext j; simpa [v, j.isLt] using congrFun h0 ⟨j.val, by omega⟩
    · have := congrFun h0 ⟨M + a.val, by omega⟩; simp [v] at this
  have hvinj : Function.Injective v := by
    rintro (c₁ | a₁) (c₂ | a₂) heq
    · congr 1; apply hu_prop.2.2.1; ext j; simpa [v, j.isLt] using congrFun heq ⟨j.val, by omega⟩
    · have := congrFun heq ⟨M + a₂.val, by omega⟩; simp [v, show ¬ M + a₂.val < M by omega] at this
    · have := congrFun heq ⟨M + a₁.val, by omega⟩; simp [v, show ¬ M + a₁.val < M by omega] at this
    · have := congrFun heq ⟨M + a₁.val, by omega⟩
      simp only [v, Sum.elim_inr, ↓reduceIte] at this
      by_cases h : a₁ = a₂; · exact congrArg Sum.inr h
      · rw [ite_eq_right (fun hv ↦ h (Fin.ext (by omega)))] at this; exact absurd this one_ne_zero
  refine isTIndependent_three_zmod_two_iff.mpr ⟨by simp; omega, hv0, hvinj, ?_⟩
  intro x₁ x₂ x₃ h₁₂ h₁₃ h₂₃ hsum
  have hchk : ∀ (a : Fin r) (y z : C_idx ⊕ Fin r),
      y ≠ Sum.inr a → z ≠ Sum.inr a → v (Sum.inr a) + v y + v z ≠ 0 := fun a y z hy hz h0 ↦ by
    have hpt := congrFun h0 ⟨M + a.val, by omega⟩
    have hz0 : ∀ w : C_idx ⊕ Fin r, w ≠ Sum.inr a → v w ⟨M + a.val, by omega⟩ = 0 := by
      rintro (c | b) hw; · simp [v, show ¬ M + a.val < M by omega]
      · simp only [v, Sum.elim_inr]
        exact ite_eq_right (fun h ↦ hw (congrArg Sum.inr (Fin.ext (by omega)).symm))
    simp [v, hz0 y hy, hz0 z hz] at hpt
  rcases x₁ with c₁ | a₁ <;> rcases x₂ with c₂ | a₂ <;> rcases x₃ with c₃ | a₃
  · apply hu_prop.2.2.2 c₁ c₂ c₃ (fun h ↦ h₁₂ (congrArg Sum.inl h))
      (fun h ↦ h₁₃ (congrArg Sum.inl h)) (fun h ↦ h₂₃ (congrArg Sum.inl h))
    ext j; simpa [v, j.isLt] using congrFun hsum ⟨j.val, by omega⟩
  · exact hchk a₃ (Sum.inl c₁) (Sum.inl c₂) (by simp) (by simp)
      (by simpa [v, add_comm, add_left_comm, add_assoc] using hsum)
  · exact hchk a₂ (Sum.inl c₁) (Sum.inl c₃) (by simp) (by simp)
      (by simpa [v, add_comm, add_left_comm, add_assoc] using hsum)
  · exact hchk a₂ (Sum.inl c₁) (Sum.inr a₃) (by simp) h₂₃.symm
      (by simpa [v, add_comm, add_left_comm, add_assoc] using hsum)
  · exact hchk a₁ (Sum.inl c₂) (Sum.inl c₃) (by simp) (by simp) hsum
  · exact hchk a₁ (Sum.inl c₂) (Sum.inr a₃) (by simp) h₁₃.symm hsum
  · exact hchk a₁ (Sum.inr a₂) (Sum.inl c₃) h₁₂.symm (by simp) hsum
  · exact hchk a₁ (Sum.inr a₂) (Sum.inr a₃) h₁₂.symm h₁₃.symm hsum

private lemma existsRCFD_two_pow_three_of_five_le_aux {k M N : ℕ} (hM : 5 ≤ M)
    (hk2M : 2 * M ≤ k) (hkpow : k ≤ 2 ^ (M - 1)) (hksum : k ≤ M + N)
    (C : Matrix (Fin M) (Fin M) (ZMod 2))
    (hC_ind : IsTIndependent (ZMod 2) 3 (Sum.elim (1 : Matrix (Fin M) (Fin M) (ZMod 2)).row C.row))
    (hD_inj : Function.Injective (Sum.elim (1 : Matrix (Fin M) (Fin M) (ZMod 2)).row (C - 1).row))
    (hD_odd : ∀ i : Fin M, ∑ j : Fin M, (C - 1) i j = 1) :
    ExistsRCFD k (2 ^ M) (2 ^ N) 2 3 := by
  let r := k - 2 * M; have hMrN : M + r ≤ N := by omega
  let W := {x : Fin M → ZMod 2 // ∑ j : Fin M, x j = 1}
  let D_emb : Fin M ⊕ Fin M ↪ W := ⟨Sum.elim
    (fun i ↦ ⟨(1 : Matrix (Fin M) (Fin M) (ZMod 2)).row i, by simp [Matrix.one_apply]⟩)
    (fun i ↦ ⟨(C - 1).row i, hD_odd i⟩), fun x₁ x₂ h ↦ by
      apply hD_inj; have h' := congrArg Subtype.val h
      rcases x₁ with i₁ | i₁ <;> rcases x₂ with i₂ | i₂ <;> exact h'⟩
  let S_finset : Finset W := Finset.univ \ Finset.univ.image D_emb
  have hS_card : S_finset.card = 2 ^ (M - 1) - 2 * M := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      card_oddWeight_eq (by omega), Finset.card_image_of_injective _ D_emb.injective,
      Finset.card_univ, Fintype.card_sum, Fintype.card_fin, two_mul]
  obtain ⟨S_sub, hS_sub_ss, hS_sub_card⟩ :=
    Finset.exists_subset_card_eq (by omega : r ≤ S_finset.card)
  let eS : Fin r ≃ S_sub := (Fintype.equivFinOfCardEq (by simp [hS_sub_card])).symm
  let S_mat : Matrix (Fin r) (Fin M) (ZMod 2) := Matrix.of fun a j ↦ (eS a).1.1 j
  let A_idx : Matrix ((Fin M ⊕ Fin M) ⊕ Fin r) (Fin M) (ZMod 2) :=
    Matrix.of (Sum.elim (Sum.elim (1 : Matrix (Fin M) (Fin M) (ZMod 2)).row (C - 1).row) S_mat.row)
  let B_idx : Matrix ((Fin M ⊕ Fin M) ⊕ Fin r) (Fin N) (ZMod 2) := Matrix.of (Sum.elim (Sum.elim
    (fun i (j : Fin N) ↦
      if hj : j.val < M then (1 : Matrix (Fin M) (Fin M) (ZMod 2)) i ⟨j.val, hj⟩ else 0)
    (fun i (j : Fin N) ↦ if hj : j.val < M then C i ⟨j.val, hj⟩ else 0))
    (fun (a : Fin r) (j : Fin N) ↦ if j.val = M + a.val then 1 else 0))
  have hA_inj : Function.Injective A_idx.row := by
    have hnot_mem : ∀ (x : Fin M ⊕ Fin M) (a : Fin r), (eS a).1 ≠ D_emb x := fun x a h ↦ by
      have hmem := hS_sub_ss (eS a).2; rw [h, Finset.mem_sdiff] at hmem
      exact hmem.2 (Finset.mem_image_of_mem D_emb (Finset.mem_univ x))
    rintro (x₁ | a₁) (x₂ | a₂) heq
    · exact congrArg Sum.inl (hD_inj heq)
    · exact absurd (Subtype.ext (show (eS a₂).1.1 = (D_emb x₁).1 from by
        rcases x₁ with i | i <;> exact heq.symm)) (hnot_mem x₁ a₂)
    · exact absurd (Subtype.ext (show (eS a₁).1.1 = (D_emb x₂).1 from by
        rcases x₂ with i | i <;> exact heq)) (hnot_mem x₂ a₁)
    · exact congrArg Sum.inr (eS.injective (Subtype.ext (Subtype.ext heq)))
  have hA_ind : IsTIndependent (ZMod 2) 3 A_idx.row := by
    refine isTIndependent_three_of_sum_eq_one (by simp; omega) hA_inj ?_
    rintro ((i | i) | a)
    · simp [A_idx, Matrix.one_apply]
    · exact hD_odd i
    · exact (eS a).1.2
  have hB_ind : IsTIndependent (ZMod 2) 3 B_idx.row := by
    have hpad := isTIndependent_three_pad_zero_add_std hMrN (by simp; omega)
      (Sum.elim (1 : Matrix (Fin M) (Fin M) (ZMod 2)).row C.row) hC_ind
    convert hpad using 1; ext ((i | i) | a) j <;> rfl
  have hAB_li : LinearIndependent (ZMod 2) (Matrix.fromCols A_idx B_idx).row := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hr : ∀ a : Fin r, g (Sum.inr a) = 0 := fun a ↦ by
      let colIdx : Fin N := ⟨M + a.val, by omega⟩
      have hc := congrFun hg (Sum.inr colIdx)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply,
        Fintype.sum_sum_type, Matrix.fromCols_apply_inr, B_idx, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr] at hc
      have h1 : (∑ a₁ : Fin M, g (Sum.inl (Sum.inl a₁)) *
            (if hj : colIdx.val < M then (1 : Matrix (Fin M) (Fin M) (ZMod 2)) a₁ ⟨colIdx.val, hj⟩
             else 0)) +
          (∑ a₂ : Fin M, g (Sum.inl (Sum.inr a₂)) *
            (if hj : colIdx.val < M then C a₂ ⟨colIdx.val, hj⟩ else 0)) = 0 := by
        rw [Finset.sum_eq_zero fun i _ ↦ by simp [colIdx, show ¬ M + a.val < M by omega],
          Finset.sum_eq_zero fun i _ ↦ by simp [colIdx, show ¬ M + a.val < M by omega], add_zero]
      have h2 : ∑ b : Fin r, g (Sum.inr b) * (if colIdx.val = M + b.val then (1 : ZMod 2) else 0) =
          g (Sum.inr a) := by
        rw [Finset.sum_eq_single a]
        · simp [colIdx]
        · intro b _ hba
          rw [ite_eq_right (fun h ↦ hba (Fin.ext (by dsimp [colIdx] at h; omega)).symm), mul_zero]
        · exact fun ha ↦ absurd (Finset.mem_univ _) ha
      rwa [h1, h2, zero_add] at hc
    have hc1 : ∀ j : Fin M,
        g (Sum.inl (Sum.inl j)) + ∑ i : Fin M, g (Sum.inl (Sum.inr i)) * (C - 1) i j = 0 :=
      fun j ↦ by
        have hc := congrFun hg (Sum.inl j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply,
          Fintype.sum_sum_type, Matrix.fromCols_apply_inl, A_idx, Matrix.of_apply, hr, zero_mul,
          Finset.sum_const_zero, add_zero] at hc
        simpa [Matrix.one_apply, eq_comm] using hc
    have hc2 : ∀ j : Fin M,
        g (Sum.inl (Sum.inl j)) + ∑ i : Fin M, g (Sum.inl (Sum.inr i)) * C i j = 0 := fun j ↦ by
      have hc := congrFun hg (Sum.inr ⟨j.val, by omega⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply,
        Fintype.sum_sum_type, Matrix.fromCols_apply_inr, B_idx, Matrix.of_apply, hr, zero_mul,
        Finset.sum_const_zero, add_zero] at hc
      simpa [j.isLt, Matrix.one_apply, eq_comm] using hc
    have h1 : ∀ j : Fin M, g (Sum.inl (Sum.inr j)) = 0 := fun j ↦ by
      have hdiff := congrArg₂ (· + ·) (hc1 j) (hc2 j); simp only [add_zero] at hdiff
      have hsum_diff : (∑ i : Fin M, g (Sum.inl (Sum.inr i)) * (C - 1) i j) +
          (∑ i : Fin M, g (Sum.inl (Sum.inr i)) * C i j) = g (Sum.inl (Sum.inr j)) := by
        rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
        · simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte]
          rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (C j j) with ha | ha <;>
            rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1)
              (g (Sum.inl (Sum.inr j))) with hb | hb <;> simp [ha, hb]
        · intro i _ hij
          simp only [Matrix.sub_apply, Matrix.one_apply, ite_eq_right hij, sub_zero]
          exact CharTwo.add_self_eq_zero _
        · exact fun hj ↦ absurd (Finset.mem_univ _) hj
      have h00 : g (Sum.inl (Sum.inl j)) + g (Sum.inl (Sum.inl j)) = 0 := CharTwo.add_self_eq_zero _
      linear_combination hdiff - h00 - hsum_diff
    have h0 : ∀ j : Fin M, g (Sum.inl (Sum.inl j)) = 0 := fun j ↦ by
      have h := hc2 j; simp only [h1, zero_mul, Finset.sum_const_zero, add_zero] at h; exact h
    rintro ((j | j) | a)
    · exact h0 j
    · exact h1 j
    · exact hr a
  let σ : Fin k ≃ ((Fin M ⊕ Fin M) ⊕ Fin r) :=
    (Fintype.equivFinOfCardEq (by simp [r]; omega)).symm
  let A : Matrix (Fin k) (Fin M) (ZMod 2) := Matrix.of (A_idx ∘ σ)
  let B : Matrix (Fin k) (Fin N) (ZMod 2) := Matrix.of (B_idx ∘ σ)
  have hAB_k : LinearIndependent (ZMod 2) (Matrix.fromCols A B).row := by
    have : (Matrix.fromCols A B).row = (Matrix.fromCols A_idx B_idx).row ∘ σ := by
      ext x (j | j) <;> rfl
    rw [this]; exact hAB_li.comp σ σ.injective
  have hrank : (Matrix.fromCols A B).rank = k :=
    ((Matrix.linearIndependent_row_iff_rank_eq_card _).mp hAB_k).trans (Fintype.card_fin k)
  have hA_row : A.row = A_idx.row ∘ σ := rfl
  have hB_row : B.row = B_idx.row ∘ σ := rfl
  simpa only [ZMod.card] using existsRCFD_of_tIndependent_matrices hrank
    (hA_row ▸ hA_ind.comp_equiv σ) (hB_row ▸ hB_ind.comp_equiv σ)

private lemma two_mul_le_two_pow_pred {M : ℕ} (hM : 5 ≤ M) : 2 * M ≤ 2 ^ (M - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, M = d + 5 := ⟨M - 5, by omega⟩
  induction d with
  | zero => decide
  | succ d ih =>
    have := ih (by omega)
    rw [show d + 1 + 5 - 1 = (d + 5 - 1) + 1 by omega, pow_succ]; omega

private def circC6 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  ![![1, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 1, 0], ![0, 0, 1, 1, 1, 1],
    ![1, 0, 0, 1, 1, 1], ![1, 0, 1, 0, 1, 1], ![1, 0, 1, 1, 0, 1]]

/-- **Lemma 21**: for `5 ≤ M ≤ N`, every admissible parameter tuple
`(k, 2^M, 2^N, 2, 3)` admits a binary strength-`3` row-column factorial design. -/
theorem existsRCFD_two_pow_three_of_five_le {k M N : ℕ} (hM : 5 ≤ M) (hMN : M ≤ N)
    (hadm : IsAdmissibleRCFD k (2 ^ M) (2 ^ N) 2 3) : ExistsRCFD k (2 ^ M) (2 ^ N) 2 3 := by
  obtain ⟨hk3, hksum, _, hkpow⟩ := (isAdmissibleRCFD_two_pow_three_iff hMN).mp hadm
  let k₀ := min (2 ^ (M - 1)) (M + N)
  have hk2M : 2 * M ≤ k₀ := le_min (two_mul_le_two_pow_pred hM) (by omega)
  suffices hmax : ExistsRCFD k₀ (2 ^ M) (2 ^ N) 2 3 from
    ExistsRCFD.mono_degree hk3 (le_min hkpow hksum) hmax
  by_cases hM6 : M = 6
  · subst hM6
    have hC_ind : IsTIndependent (ZMod 2) 3
        (Sum.elim (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)).row circC6.row) := by
      refine isTIndependent_three_std_union_evenWeightFour (by decide) circC6
        (by decide) (by decide) ?_
      intro i₁; fin_cases i₁ <;> decide
    have hD_inj : Function.Injective
        (Sum.elim (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)).row (circC6 - 1).row) := by
      rintro (i₁ | i₁) (i₂ | i₂) h <;> fin_cases i₁ <;> fin_cases i₂ <;> revert h <;> decide
    exact existsRCFD_two_pow_three_of_five_le_aux (by decide) hk2M (min_le_left _ _)
      (min_le_right _ _) circC6 hC_ind hD_inj (by decide)
  · let C := Matrix.of (circShift4 M)
    have hC_ind : IsTIndependent (ZMod 2) 3
        (Sum.elim (1 : Matrix (Fin M) (Fin M) (ZMod 2)).row C.row) :=
      isTIndependent_three_std_and_circulantWeightFour hM hM6
    have hdiag : ∀ i : Fin M, C i i = 1 := fun i ↦ by
      simpa [C, Nat.mod_eq_of_lt i.isLt] using circShift4_apply_add (by omega) i 0
    have hD_odd : ∀ i : Fin M, ∑ j : Fin M, (C - 1) i j = 1 := fun i ↦ by
      have hsum_eq : ∑ j : Fin M, C i j =
          ∑ _ ∈ Finset.univ.filter (fun j : Fin M ↦ C i j ≠ 0), (1 : ZMod 2) := by
        rw [← Finset.sum_filter_ne_zero]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (C i j) with hc0 | hc1
        · exact absurd hc0 (Finset.mem_filter.mp hj).2
        · exact hc1
      have hsumC : ∑ j : Fin M, C i j = 0 := by
        rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, mul_one]; change ((_ : ℕ) : ZMod 2) = 0
        rw [show (Finset.univ.filter (fun j : Fin M ↦ C i j ≠ 0)).card = 4 from
          card_support_circShift4 (by omega : 4 ≤ M) i]; decide
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hsumC, zero_sub, Matrix.one_apply,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; decide
    have hD_wt : ∀ i : Fin M,
        (Finset.univ.filter (fun j : Fin M ↦ (C - 1) i j ≠ 0)).card = 3 := fun i ↦ by
      have hfilt : Finset.univ.filter (fun j : Fin M ↦ (C - 1) i j ≠ 0) =
          (Finset.univ.filter (fun j : Fin M ↦ C i j ≠ 0)).erase i := by
        ext j; rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, ne_eq, Matrix.sub_apply, Matrix.one_apply]
        by_cases hij : j = i
        · subst hij; simp [hdiag j]
        · simp [hij, show i ≠ j from fun h ↦ hij h.symm]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hdiag i]; exact one_ne_zero⟩),
        show (Finset.univ.filter (fun j : Fin M ↦ C i j ≠ 0)).card = 4 from
          card_support_circShift4 (by omega : 4 ≤ M) i]
    have hD_inj : Function.Injective
        (Sum.elim (1 : Matrix (Fin M) (Fin M) (ZMod 2)).row (C - 1).row) := by
      have hwt1 : ∀ i : Fin M,
          (Finset.univ.filter (fun j : Fin M ↦ (1 : Matrix (Fin M) (Fin M) (ZMod 2)) i j ≠ 0)).card
            = 1 := fun i ↦ by
        rw [show Finset.univ.filter (fun j : Fin M ↦
            (1 : Matrix (Fin M) (Fin M) (ZMod 2)) i j ≠ 0) = {i} from by
          ext j; simp [Matrix.one_apply, eq_comm], Finset.card_singleton]
      rintro (i₁ | i₁) (i₂ | i₂) heq
      · have h := congrFun heq i₁; simp [Matrix.one_apply] at h; exact congrArg Sum.inl h.symm
      · have h := congrArg (fun f : Fin M → ZMod 2 ↦
          (Finset.univ.filter (fun j : Fin M ↦ f j ≠ 0)).card) heq
        change (Finset.univ.filter (fun j : Fin M ↦
          (1 : Matrix (Fin M) (Fin M) (ZMod 2)) i₁ j ≠ 0)).card =
          (Finset.univ.filter (fun j : Fin M ↦ (C - 1) i₂ j ≠ 0)).card at h
        rw [hwt1 i₁, hD_wt i₂] at h; cases h
      · have h := congrArg (fun f : Fin M → ZMod 2 ↦
          (Finset.univ.filter (fun j : Fin M ↦ f j ≠ 0)).card) heq
        change (Finset.univ.filter (fun j : Fin M ↦ (C - 1) i₁ j ≠ 0)).card =
          (Finset.univ.filter (fun j : Fin M ↦
            (1 : Matrix (Fin M) (Fin M) (ZMod 2)) i₂ j ≠ 0)).card at h
        rw [hD_wt i₁, hwt1 i₂] at h; cases h
      · apply congrArg Sum.inr; by_contra hne
        have hj_eq : ∀ j : Fin M, C i₁ j - (if i₁ = j then (1 : ZMod 2) else 0) =
            C i₂ j - (if i₂ = j then (1 : ZMod 2) else 0) := fun j ↦ by
          simpa [Matrix.sub_apply, Matrix.one_apply] using congrFun heq j
        have hc21 : C i₂ i₁ = 0 := by
          have h := hj_eq i₁; have hne' : i₂ ≠ i₁ := fun h ↦ hne h.symm
          simp only [hdiag i₁, ↓reduceIte, sub_self, ite_eq_right hne', sub_zero] at h; exact h.symm
        have hc12 : C i₁ i₂ = 0 := by
          have h := hj_eq i₂
          simp only [hdiag i₂, ↓reduceIte, sub_self, ite_eq_right hne, sub_zero] at h; exact h
        let d := (i₂.val + M - i₁.val) % M
        let d' := (i₁.val + M - i₂.val) % M
        have hd4 : 4 ≤ d := by
          by_contra hlt
          have h1 : C i₁ i₂ = 1 := by
            dsimp only [C, Matrix.of_apply, circShift4]; exact ite_eq_left (by omega)
          rw [hc12] at h1; exact zero_ne_one h1
        have hd'4 : 4 ≤ d' := by
          by_contra hlt
          have h1 : C i₂ i₁ = 1 := by
            dsimp only [C, Matrix.of_apply, circShift4]; exact ite_eq_left (by omega)
          rw [hc21] at h1; exact zero_ne_one h1
        have hdsum : d + d' = M := by
          rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
          · have h1 : d = i₂.val - i₁.val := by
              dsimp only [d]; rw [show i₂.val + M - i₁.val = (i₂.val - i₁.val) + M by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i₂.val - i₁.val < M)]
            have h2 : d' = i₁.val + M - i₂.val :=
              Nat.mod_eq_of_lt (by omega : i₁.val + M - i₂.val < M)
            omega
          · have h1 : d = i₂.val + M - i₁.val :=
              Nat.mod_eq_of_lt (by omega : i₂.val + M - i₁.val < M)
            have h2 : d' = i₁.val - i₂.val := by
              dsimp only [d']; rw [show i₁.val + M - i₂.val = (i₁.val - i₂.val) + M by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i₁.val - i₂.val < M)]
            omega
        let j₁ : Fin M := ⟨(i₁.val + 1) % M, Nat.mod_lt _ (by omega)⟩
        have hj1_ne1 : j₁ ≠ i₁ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [j₁] at hv
          by_cases hlt : i₁.val + 1 < M
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have h1 : i₁.val = M - 1 := by have := i₁.isLt; omega
            rw [h1, show M - 1 + 1 = M by omega, Nat.mod_self] at hv; omega
        have hj1_c1 : C i₁ j₁ - (if i₁ = j₁ then (1 : ZMod 2) else 0) = 1 := by
          rw [ite_eq_right hj1_ne1.symm, sub_zero]
          simpa [C, j₁] using circShift4_apply_add (by omega) i₁ ⟨1, by decide⟩
        have hj1_c2 := (hj_eq j₁).symm.trans hj1_c1
        have hj1_ne2 : j₁ ≠ i₂ := fun h ↦ by
          rw [← h] at hj1_c2; simp only [hdiag j₁, ↓reduceIte, sub_self] at hj1_c2
          exact zero_ne_one hj1_c2
        have hcj2 : C i₂ j₁ = 1 := by simpa [ite_eq_right hj1_ne2.symm] using hj1_c2
        have hlt_j1 : (j₁.val + M - i₂.val) % M < 4 := by
          dsimp only [C, Matrix.of_apply, circShift4] at hcj2
          by_contra hge; rw [ite_eq_right hge] at hcj2; exact zero_ne_one hcj2
        have harg : j₁.val = (i₂.val + (d' + 1)) % M := by
          have h21 : (i₂.val + d') % M = i₁.val := add_mod_sub_cancel i₂.isLt i₁.isLt
          calc j₁.val = (i₁.val + 1) % M := rfl
            _ = ((i₂.val + d') % M + 1) % M := by rw [h21]
            _ = (i₂.val + (d' + 1)) % M := by rw [Nat.mod_add_mod, add_assoc]
        have hsub : (j₁.val + M - i₂.val) % M = d' + 1 := by
          have hmod := mod_sub_add_cancel i₂.isLt (by omega : d' + 1 < M)
          rwa [show (i₂.val + (d' + 1)) % M = j₁.val from harg.symm] at hmod
        omega
    exact existsRCFD_two_pow_three_of_five_le_aux hM hk2M (min_le_left _ _)
      (min_le_right _ _) C hC_ind hD_inj hD_odd

/-! ### Small binary strength-`3` designs and Theorem 10 (Lemma 22, Theorem 10) -/

private def mat8x9 : Matrix (Fin 8) (Fin 9) (ZMod 2) :=
  ![![1, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 1, 0],
    ![1, 1, 1, 0, 1, 1, 0, 1, 0], ![1, 1, 0, 1, 1, 0, 1, 1, 0],
    ![1, 0, 1, 1, 0, 1, 1, 1, 0], ![0, 1, 1, 1, 1, 1, 1, 0, 1]]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

private lemma linearIndependent_mat8x9_row : LinearIndependent (ZMod 2) mat8x9.row := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hc : ∀ j : Fin 9, ∑ i : Fin 8, g i * mat8x9 i j = 0 := fun j ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using congrFun hg j
  have hg7 : g 7 = 0 := by simpa [mat8x9, Fin.sum_univ_eight] using hc 8
  have c0 := hc 0; have c1 := hc 1; have c2 := hc 2; have c3 := hc 3
  have c4 := hc 4; have c5 := hc 5; have c6 := hc 6
  simp only [mat8x9, Fin.sum_univ_eight, hg7, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, add_zero, zero_add] at c0 c1 c2 c3 c4 c5 c6
  have hg6 : g 6 = 0 := by
    have h := congrArg₂ (· + ·) c0 c4; simp only [add_zero] at h
    have a0 := zmod2_add_self (g 0)
    have a4 := zmod2_add_self (g 4); have a5 := zmod2_add_self (g 5)
    calc g 6 = (g 0 + g 4 + g 5 + g 6 + (g 0 + g 4 + g 5)) - (g 0 + g 0) - (g 4 + g 4) -
          (g 5 + g 5) := by ring
      _ = 0 := by rw [h, a0, a4, a5]; ring
  have hg5 : g 5 = 0 := by
    have h := congrArg₂ (· + ·) c1 c5; simp only [add_zero, hg6] at h
    have a1 := zmod2_add_self (g 1); have a4 := zmod2_add_self (g 4)
    calc g 5 = (g 1 + g 4 + g 5 + (g 1 + g 4)) - (g 1 + g 1) - (g 4 + g 4) := by ring
      _ = 0 := by rw [h, a1, a4]; ring
  have hg4 : g 4 = 0 := by
    have h := congrArg₂ (· + ·) c2 c6; simp only [add_zero, hg5, hg6] at h
    have a2 := zmod2_add_self (g 2)
    calc g 4 = (g 2 + g 4 + g 2) - (g 2 + g 2) := by ring
      _ = 0 := by rw [h, a2]; ring
  simp only [hg4, hg5, hg6, add_zero] at c0 c1 c2 c3
  intro i; fin_cases i <;> assumption

/-- **Lemma 22**: explicit constructions for $I_3(8, 8, 2, 3)$, $I_4(8, 16, 2, 3)$,
$I_7(16, 16, 2, 3)$, and $I_8(16, 32, 2, 3)$. -/
theorem existsRCFD_binary_three_small_cases :
    ExistsRCFD 3 8 8 2 3 ∧ ExistsRCFD 4 8 16 2 3 ∧
      ExistsRCFD 7 16 16 2 3 ∧ ExistsRCFD 8 16 32 2 3 := by
  have h8_4 : ExistsOA 8 4 2 3 := by simpa using existsOA_two_pow_three (M := 3) le_rfl
  have h4816 : ExistsRCFD 4 8 16 2 3 := by simpa using existsRCFD_pow_of_existsOA h8_4
  have h388 : ExistsRCFD 3 8 8 2 3 := by
    simpa using existsRCFD_pow_of_existsOA (h8_4.mono_degree (k' := 3) (by decide) (by decide))
  let A8 : Matrix (Fin 8) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦ mat8x9 i ⟨j.val, by omega⟩
  let B8 : Matrix (Fin 8) (Fin 5) (ZMod 2) := Matrix.of fun i j ↦ mat8x9 i ⟨4 + j.val, by omega⟩
  have hA8 : IsTIndependent (ZMod 2) 3 A8.row :=
    isTIndependent_three_of_sum_eq_one (by decide) (by decide) (by decide)
  have hB8 : IsTIndependent (ZMod 2) 3 B8.row := by
    refine isTIndependent_three_zmod_two_iff.mpr ⟨by decide, by decide, by decide, ?_⟩
    intro i₁; fin_cases i₁ <;> decide
  have hli8 : LinearIndependent (ZMod 2) (Matrix.fromCols A8 B8).row := by
    let e : (Fin 4 ⊕ Fin 5) ≃ Fin 9 :=
      { toFun := Sum.elim (fun j ↦ ⟨j.val, by omega⟩) (fun j ↦ ⟨4 + j.val, by omega⟩)
        invFun := fun j ↦
          if h : j.val < 4 then Sum.inl ⟨j.val, h⟩ else Sum.inr ⟨j.val - 4, by omega⟩
        left_inv := by
          rintro (j | j)
          · simp [j.isLt]
          · simp [show ¬ 4 + j.val < 4 by omega]
        right_inv := fun j ↦ by
          by_cases h : j.val < 4
          · simp [h]
          · simp [h, Fin.ext_iff]; omega }
    have hmap := linearIndependent_mat8x9_row.map'
      ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e).toLinearMap) (LinearEquiv.ker _)
    convert hmap using 1; ext i (j | j) <;> simp [A8, B8, e]
  have hrank8 : (Matrix.fromCols A8 B8).rank = 8 :=
    ((Matrix.linearIndependent_row_iff_rank_eq_card _).mp hli8).trans (Fintype.card_fin 8)
  have h8_16_32 : ExistsRCFD 8 16 32 2 3 := by
    simpa [ZMod.card] using existsRCFD_of_tIndependent_matrices hrank8 hA8 hB8
  let A7 : Matrix (Fin 7) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦ A8 (Fin.castSucc i) j
  let B7 : Matrix (Fin 7) (Fin 4) (ZMod 2) :=
    Matrix.of fun i j ↦ B8 (Fin.castSucc i) (Fin.castSucc j)
  have hA7 : IsTIndependent (ZMod 2) 3 A7.row := by
    have : A7.row = A8.row ∘ Fin.castSucc := rfl
    rw [this]; exact hA8.comp_embedding Fin.castSuccEmb (by decide)
  have hB7 : IsTIndependent (ZMod 2) 3 B7.row := by
    refine isTIndependent_three_zmod_two_iff.mpr ⟨by decide, by decide, by decide, ?_⟩
    intro i₁; fin_cases i₁ <;> decide
  have hli7 : LinearIndependent (ZMod 2) (Matrix.fromCols A7 B7).row := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let g8 : Fin 8 → ZMod 2 := fun i ↦ if h : i.val < 7 then g ⟨i.val, h⟩ else 0
    have hg8 : ∑ i : Fin 8, g8 i • (Matrix.fromCols A8 B8).row i = 0 := by
      ext (j | j)
      · simpa [g8, Fin.sum_univ_eight, Fin.sum_univ_seven, A7, A8] using congrFun hg (Sum.inl j)
      · by_cases hj4 : j.val < 4
        · simpa [g8, Fin.sum_univ_eight, Fin.sum_univ_seven, B7, B8] using
            congrFun hg (Sum.inr ⟨j.val, hj4⟩)
        · obtain rfl : j = 4 := Fin.ext (by have := j.isLt; omega)
          simp [g8, Fin.sum_univ_eight, B8, mat8x9]
    have hg8_0 := (Fintype.linearIndependent_iff.mp hli8) g8 hg8
    intro i; simpa [g8, i.isLt] using hg8_0 (Fin.castSucc i)
  have hrank7 : (Matrix.fromCols A7 B7).rank = 7 :=
    ((Matrix.linearIndependent_row_iff_rank_eq_card _).mp hli7).trans (Fintype.card_fin 7)
  have h7_16_16 : ExistsRCFD 7 16 16 2 3 := by
    simpa [ZMod.card] using existsRCFD_of_tIndependent_matrices hrank7 hA7 hB7
  exact ⟨h388, h4816, h7_16_16, h8_16_32⟩

/-- **Theorem 10**: complete classification of binary strength-`3`
row-column factorial designs $I_k(2^M, 2^N, 2, 3)$ for `M ≤ N`. -/
theorem existsRCFD_two_pow_three_iff {k M N : ℕ} (hMN : M ≤ N) :
    ExistsRCFD k (2 ^ M) (2 ^ N) 2 3 ↔
      3 ≤ k ∧ k ≤ M + N ∧ 3 ≤ M ∧ k ≤ 2 ^ (M - 1) ∧
        (k, M, N) ≠ (4, 3, 3) ∧ (k, M, N) ≠ (8, 4, 4) := by
  refine ⟨fun h ↦ ?_, fun ⟨hk3, hksum, hM3, hkpow, h433, h844⟩ ↦ ?_⟩
  · have hadm := (isAdmissibleRCFD_two_pow_three_iff hMN).mp (ExistsRCFD.isAdmissible h)
    refine ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2, ?_, ?_⟩
    · intro heq; rcases Prod.ext_iff.mp heq with ⟨rfl, rfl, rfl⟩
      exact not_existsRCFD_four_eight_eight_two_three (by simpa using h)
    · intro heq; rcases Prod.ext_iff.mp heq with ⟨rfl, rfl, rfl⟩
      exact not_existsRCFD_eight_sixteen_sixteen_two_three (by simpa using h)
  · have hadm : IsAdmissibleRCFD k (2 ^ M) (2 ^ N) 2 3 :=
      (isAdmissibleRCFD_two_pow_three_iff hMN).mpr ⟨hk3, hksum, hM3, hkpow⟩
    rcases (by omega : M = 3 ∨ M = 4 ∨ 5 ≤ M) with rfl | rfl | hM5
    · have hk4 : k ≤ 4 := by simpa using hkpow
      rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl
      · have hblow := ExistsRCFD.blowup
          (pow_pos (by decide : 0 < 2) (3 - 3)) (pow_pos (by decide : 0 < 2) (N - 3))
          existsRCFD_binary_three_small_cases.1
        rwa [show 8 * 2 ^ (3 - 3) = 2 ^ 3 by simp, show 8 * 2 ^ (N - 3) = 2 ^ N by
          rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, Nat.add_sub_cancel' hMN]] at hblow
      · have hN4 : 4 ≤ N := by
          by_contra hlt; have hN3 : N = 3 := by omega
          subst hN3; exact absurd rfl h433
        have hblow := ExistsRCFD.blowup
          (pow_pos (by decide : 0 < 2) (3 - 3)) (pow_pos (by decide : 0 < 2) (N - 4))
          existsRCFD_binary_three_small_cases.2.1
        rwa [show 8 * 2 ^ (3 - 3) = 2 ^ 3 by simp, show 16 * 2 ^ (N - 4) = 2 ^ N by
          rw [show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_add, Nat.add_sub_cancel' hN4]] at hblow
    · have hk8 : k ≤ 8 := by simpa using hkpow
      rcases (by omega : k ≤ 7 ∨ k = 8) with hk7 | rfl
      · have hblow := ExistsRCFD.blowup
          (pow_pos (by decide : 0 < 2) (4 - 4)) (pow_pos (by decide : 0 < 2) (N - 4))
          (ExistsRCFD.mono_degree hk3 hk7 existsRCFD_binary_three_small_cases.2.2.1)
        rwa [show 16 * 2 ^ (4 - 4) = 2 ^ 4 by simp, show 16 * 2 ^ (N - 4) = 2 ^ N by
          rw [show (16 : ℕ) = 2 ^ 4 by rfl, ← pow_add, Nat.add_sub_cancel' hMN]] at hblow
      · have hN5 : 5 ≤ N := by
          by_contra hlt; have hN4 : N = 4 := by omega
          subst hN4; exact absurd rfl h844
        have hblow := ExistsRCFD.blowup
          (pow_pos (by decide : 0 < 2) (4 - 4)) (pow_pos (by decide : 0 < 2) (N - 5))
          existsRCFD_binary_three_small_cases.2.2.2
        rwa [show 16 * 2 ^ (4 - 4) = 2 ^ 4 by simp, show 32 * 2 ^ (N - 5) = 2 ^ N by
          rw [show (32 : ℕ) = 2 ^ 5 by rfl, ← pow_add, Nat.add_sub_cancel' hN5]] at hblow
    · exact existsRCFD_two_pow_three_of_five_le hM5 hMN hadm

end Papers.arxiv_2207_02397
