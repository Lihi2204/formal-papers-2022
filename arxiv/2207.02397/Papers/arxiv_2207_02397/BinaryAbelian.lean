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

public import PaperLib.Combinatorics.OrthogonalArray.HadamardSubarray
public import Papers.arxiv_2207_02397.Abelian
public import Papers.arxiv_2207_02397.Closure

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Binary Abelian Strength-2 Constructions and Parity Counting Obstructions

Formalization of the binary abelian orthogonal-sum construction (Section 5 Part 1) and the
column-sum parity counting obstructions (Section 7) of Fahim Rahim and Nicholas J. Cavenagh,
*Row-column factorial designs with strength at least $2$* (`arXiv:2207.02397`), under standard Lean
axioms.

## Main declarations

Under `namespace Papers.arxiv_2207_02397`:
- `col_injective_of_isStrengthOA_two_zmod_two`: columns of any `OA(4m, k, 2, 2)` (`m ≥ 1`)
  are pairwise distinct.
- `existsAbelianRCFD_of_hasOrthogonalColSumPair`, `existsRCFD_of_hasOrthogonalColSumPair`:
  Theorem 6.
- `hasOrthogonalColSumPair_example2G`: orthogonal column-sum pair remark for `example2G`.
- `existsAbelianRCFD_twelve_two_pow_sub_two`: Corollary 4 (`8 ≤ k ≤ 11`).
- `RowColFactorialDesign.corollary5G`, `isStrengthOA_corollary5G`,
  `hasOrthogonalColSumPair_corollary5G`, `existsAbelianRCFD_twenty_two_pow_sub_two`:
  Corollary 5 (`8 ≤ k ≤ 19`) and explicit $8 \times 20$ witness.
- `existsAbelianRCFD_four_mul_two_pow_sub_two_of_odd`: Corollary 6,
  abelian $I_k(4m, 2^{k-2}, 2, 2)$ for odd `m ≥ 3` and `8 ≤ k ≤ 11`.
- `existsAbelianRCFD_four_mul_of_hadamardOrthogonalSubarrayConjecture`,
  `existsRCFD_four_mul_of_hadamardOrthogonalSubarrayConjecture`: conditional abelian designs
  for odd `m ≥ 3` and `8 ≤ k ≤ 4 * m - 1` assuming `HadamardOrthogonalSubarrayConjecture`.
- `card_filter_colSum_mod_four`: Lemma 23.
- `not_hasOrthogonalColSumPair_of_odd_of_le_six`: impossibility of Theorem 6 for odd `m` and
  `k ≤ 6`.
- `not_existsAbelianRCFD_five_four_mul_eight`, `not_existsAbelianRCFD_five_twelve_eight`:
  non-existence of abelian $I_5(4m, 8, 2, 2)$ for odd `m` (in particular $I_5(12, 8, 2, 2)$).

## Source correspondence

`main.tex` (`lines 786–907, 1644–1680`):
- Theorem 6 (, `lines 793–843`):
  `existsAbelianRCFD_of_hasOrthogonalColSumPair`, `existsRCFD_of_hasOrthogonalColSumPair`.
- `example2G` remark (`lines 845–848`): `hasOrthogonalColSumPair_example2G`.
- Corollary 4 (`lines 851–853`): `existsAbelianRCFD_twelve_two_pow_sub_two`.
- Corollary 5 (`lines 856–882`): `RowColFactorialDesign.corollary5G`,
  `isStrengthOA_corollary5G`, `hasOrthogonalColSumPair_corollary5G`,
  `existsAbelianRCFD_twenty_two_pow_sub_two`.
- Corollary 6 (, `lines 884–891`):
  `existsAbelianRCFD_four_mul_two_pow_sub_two_of_odd`.
- Conjecture 1 consequence (`lines 898–906`):
  `existsAbelianRCFD_four_mul_of_hadamardOrthogonalSubarrayConjecture`,
  `existsRCFD_four_mul_of_hadamardOrthogonalSubarrayConjecture`.
- Lemma 23 (, `lines 1651–1677`): `card_filter_colSum_mod_four`.
- Section 5 / 7 remarks (`lines 893–894, 1645–1650, 1679`):
  `not_hasOrthogonalColSumPair_of_odd_of_le_six`,
  `not_existsAbelianRCFD_five_four_mul_eight`, `not_existsAbelianRCFD_five_twelve_eight`.

## Formalization Notes

None. Note that `main.tex` `lines 889–891` omits aligning the column-generating rowspace
`R = <[I_{k-2} | K]>` when invoking `Lemma 6` for Corollary 6; here
`existsAbelianRCFD_four_mul_two_pow_sub_two_of_odd` preserves the abelian structure rigorously by
vertically gluing strength-`2` arrays over `Fin 12`, `Fin 20`, and `Fin 16` that share the same
pair of column subsets `(V, W)`.
-/

public section

namespace Papers.arxiv_2207_02397

open OrthogonalArray Matrix RowColFactorialDesign

/-! ### Column injectivity and Theorem 6 -/

/-- Any two distinct columns of a nonempty binary strength-`2` orthogonal array are distinct
column vectors. -/
theorem col_injective_of_isStrengthOA_two_zmod_two {N k : ℕ} (hN : 0 < N)
    {G : Fin N → Fin k → ZMod 2} (hG : IsStrengthOA 2 G) :
    Function.Injective (fun c i ↦ G i c) := by
  intro c₁ c₂ hcol
  by_contra hne
  have hcard := hG.card_filter_pair_mul_eq hne 0 1
  simp only [ZMod.card 2, Fintype.card_fin] at hcard
  have hempty : (Finset.univ.filter (fun i : Fin N ↦ G i c₁ = 0 ∧ G i c₂ = 1)).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ⟨h0, h1⟩ ↦ ?_)
    have heq : G i c₁ = G i c₂ := congrFun hcol i
    rw [h0, h1] at heq
    exact absurd heq (by decide)
  omega

/-- **Theorem 6**: for `5 ≤ k` and any `m`, any binary orthogonal array
`G : Fin (4 * m) → Fin k → ZMod 2` of strength `2` admitting `HasOrthogonalColSumPair G V W` yields
an **abelian** row-column factorial design of type $I_k(4m, 2^{k-2}, 2, 2)$. Note `main.tex`
`line 795` assumes `m ≥ 3` odd while `line 789` remarks that the argument applies to even `m` as
well (note `IsStrengthOA 2 G` automatically forces `1 ≤ m`). -/
theorem existsAbelianRCFD_of_hasOrthogonalColSumPair {k m : ℕ} (hk : 5 ≤ k)
    {G : Fin (4 * m) → Fin k → ZMod 2} (hG : IsStrengthOA 2 G)
    {V W : Finset (Fin k)} (hVW : HasOrthogonalColSumPair G V W) :
    ExistsAbelianRCFD k (4 * m) (2 ^ (k - 2)) 2 2 := by
  classical
  obtain ⟨hV3, hW3, ⟨v, hvVW, w, hwWV, hdiff⟩, horth⟩ := hasOrthogonalColSumPair_iff.mp hVW
  rw [Finset.mem_sdiff] at hvVW hwWV
  have hvw : v ≠ w := fun h ↦ hwWV.2 (h ▸ hvVW.1)
  let p₁ : Fin k := ⟨k - 2, by omega⟩
  let p₂ : Fin k := ⟨k - 1, by omega⟩
  have hp12 : p₁ ≠ p₂ := by simp only [ne_eq, Fin.ext_iff, p₁, p₂]; omega
  let τ₁ : Equiv.Perm (Fin k) := Equiv.swap p₁ v
  have hp1_ne_w : p₁ ≠ τ₁.symm w := fun h ↦
    hvw (by have := congrArg τ₁ h; simpa [τ₁] using this)
  let τ : Equiv.Perm (Fin k) := (Equiv.swap p₂ (τ₁.symm w)).trans τ₁
  have hτ1 : τ p₁ = v := by
    dsimp only [τ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hp12 hp1_ne_w]
    simp [τ₁]
  have hτ2 : τ p₂ = w := by simp [τ]
  let G' : Matrix (Fin (4 * m)) (Fin k) (ZMod 2) := Matrix.of fun i c ↦ G i (τ c)
  have hG' : IsStrengthOA 2 (fun i c ↦ G' i c) :=
    (isStrengthOA_comp_col_equiv_iff τ).mpr hG
  let V' : Finset (Fin k) := V.map τ.symm.toEmbedding
  let W' : Finset (Fin k) := W.map τ.symm.toEmbedding
  have hp1V' : p₁ ∈ V' :=
    Finset.mem_map.mpr ⟨v, hvVW.1, by simp [← hτ1]⟩
  have hp1W' : p₁ ∉ W' := fun h ↦ by
    obtain ⟨x, hx, hx'⟩ := Finset.mem_map.mp h
    have hxv : x = v := by simpa [← hτ1] using congrArg τ hx'
    exact hvVW.2 (hxv ▸ hx)
  have hp2W' : p₂ ∈ W' :=
    Finset.mem_map.mpr ⟨w, hwWV.1, by simp [← hτ2]⟩
  have hp2V' : p₂ ∉ V' := fun h ↦ by
    obtain ⟨x, hx, hx'⟩ := Finset.mem_map.mp h
    have hxw : x = w := by simpa [← hτ2] using congrArg τ hx'
    exact hwWV.2 (hxw ▸ hx)
  have hV'_lt : ∀ c ∈ V'.erase p₁, c.val < k - 2 := fun c hc ↦ by
    rcases Finset.mem_erase.mp hc with ⟨hc1, hcV⟩
    have hc2 : c ≠ p₂ := fun h ↦ hp2V' (h ▸ hcV)
    have h1 : c.val ≠ k - 2 := fun hv ↦ hc1 (Fin.ext hv)
    have h2 : c.val ≠ k - 1 := fun hv ↦ hc2 (Fin.ext hv)
    omega
  have hW'_lt : ∀ c ∈ W'.erase p₂, c.val < k - 2 := fun c hc ↦ by
    rcases Finset.mem_erase.mp hc with ⟨hc2, hcW⟩
    have hc1 : c ≠ p₁ := fun h ↦ hp1W' (h ▸ hcW)
    have h1 : c.val ≠ k - 2 := fun hv ↦ hc1 (Fin.ext hv)
    have h2 : c.val ≠ k - 1 := fun hv ↦ hc2 (Fin.ext hv)
    omega
  have hNk : k - 2 ≤ k := by omega
  let K : Matrix (Fin (k - 2)) (Fin (k - (k - 2))) (ZMod 2) :=
    Matrix.of fun r j ↦
      if j.val = 0 then (if Fin.castLE hNk r ∈ V' then 1 else 0)
      else (if Fin.castLE hNk r ∈ W' then 1 else 0)
  have hK_inj : Function.Injective K.col := by
    intro j₁ j₂ hcol
    by_contra hne
    have h01 : ∀ r : Fin (k - 2), K r ⟨0, by omega⟩ = K r ⟨1, by omega⟩ := fun r ↦ by
      have hval := congrFun hcol r
      rcases (by omega : j₁.val = 0 ∨ j₁.val = 1) with h1 | h1 <;>
        rcases (by omega : j₂.val = 0 ∨ j₂.val = 1) with h2 | h2
      · exact absurd (Fin.ext (h1.trans h2.symm)) hne
      · have hj1 : j₁ = ⟨0, by omega⟩ := Fin.ext h1
        have hj2 : j₂ = ⟨1, by omega⟩ := Fin.ext h2
        simpa [hj1, hj2] using hval
      · have hj1 : j₁ = ⟨1, by omega⟩ := Fin.ext h1
        have hj2 : j₂ = ⟨0, by omega⟩ := Fin.ext h2
        simpa [hj1, hj2] using hval.symm
      · exact absurd (Fin.ext (h1.trans h2.symm)) hne
    have hVW_eq : V'.erase p₁ = W'.erase p₂ := by
      ext c
      constructor <;> intro hc
      · have hlt := hV'_lt c hc
        let r : Fin (k - 2) := ⟨c.val, hlt⟩
        have hcr : Fin.castLE hNk r = c := Fin.ext rfl
        have hr0 := h01 r
        have hcV : Fin.castLE hNk r ∈ V' := hcr ▸ (Finset.mem_erase.mp hc).2
        have h0 : K r ⟨0, by omega⟩ = 1 := by simp [K, hcV]
        have h1 : K r ⟨1, by omega⟩ = if c ∈ W' then 1 else 0 := by simp [K, hcr]
        rw [h0, h1] at hr0
        have hcW : c ∈ W' := by by_contra hnc; simp [hnc] at hr0
        exact Finset.mem_erase.mpr ⟨fun h ↦ hp2V' (h ▸ (Finset.mem_erase.mp hc).2), hcW⟩
      · have hlt := hW'_lt c hc
        let r : Fin (k - 2) := ⟨c.val, hlt⟩
        have hcr : Fin.castLE hNk r = c := Fin.ext rfl
        have hr0 := h01 r
        have hcW : Fin.castLE hNk r ∈ W' := hcr ▸ (Finset.mem_erase.mp hc).2
        have h1 : K r ⟨1, by omega⟩ = 1 := by simp [K, hcW]
        have h0 : K r ⟨0, by omega⟩ = if c ∈ V' then 1 else 0 := by simp [K, hcr]
        rw [h0, h1] at hr0
        have hcV : c ∈ V' := by by_contra hnv; simp [hnv] at hr0
        exact Finset.mem_erase.mpr ⟨fun h ↦ hp1W' (h ▸ (Finset.mem_erase.mp hc).2), hcV⟩
    apply hdiff
    ext x
    have hmemV : x ∈ V.erase v ↔ τ.symm x ∈ V'.erase p₁ := by
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_map]
      simp only [Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq, exists_eq_right, ← hτ1]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (τ.symm_apply_eq.mp h), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (τ.symm_apply_eq.mpr h), h2⟩⟩
    have hmemW : x ∈ W.erase w ↔ τ.symm x ∈ W'.erase p₂ := by
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_map]
      simp only [Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq, exists_eq_right, ← hτ2]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (τ.symm_apply_eq.mp h), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (τ.symm_apply_eq.mpr h), h2⟩⟩
    rw [hmemV, hmemW, hVW_eq]
  have hK_wt : ∀ j : Fin (k - (k - 2)), 2 ≤ Nat.card {r : Fin (k - 2) // K r j ≠ 0} := fun j ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rcases (by omega : j.val = 0 ∨ j.val = 1) with hj | hj
    · have hbij : (Finset.univ.filter (fun r : Fin (k - 2) ↦ K r j ≠ 0)).card =
          (V'.erase p₁).card := by
        refine Finset.card_bij (fun r _ ↦ Fin.castLE hNk r) (fun r hr ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun c hc ↦ ?_)
        · have hne : K r j ≠ 0 := (Finset.mem_filter.mp hr).2
          have hmem : Fin.castLE hNk r ∈ V' := by
            by_contra hnv
            simp [K, hj, hnv] at hne
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ by have := congrArg Fin.val h; exact absurd this (by simp [p₁]; omega), hmem⟩
        · refine ⟨⟨c.val, hV'_lt c hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simp [K, hj, (Finset.mem_erase.mp hc).2]
      have hcardV : (V'.erase p₁).card = V.card - 1 := by
        rw [Finset.card_erase_of_mem hp1V', Finset.card_map]
      omega
    · have hbij : (Finset.univ.filter (fun r : Fin (k - 2) ↦ K r j ≠ 0)).card =
          (W'.erase p₂).card := by
        refine Finset.card_bij (fun r _ ↦ Fin.castLE hNk r) (fun r hr ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun c hc ↦ ?_)
        · have hne : K r j ≠ 0 := (Finset.mem_filter.mp hr).2
          have hj0 : j.val ≠ 0 := by omega
          have hmem : Fin.castLE hNk r ∈ W' := by
            by_contra hnw
            simp [K, hj0, hnw] at hne
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ by have := congrArg Fin.val h; exact absurd this (by simp [p₂]; omega), hmem⟩
        · refine ⟨⟨c.val, hW'_lt c hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have hj0 : j.val ≠ 0 := by omega
          simp [K, hj0, (Finset.mem_erase.mp hc).2]
      have hcardW : (W'.erase p₂).card = W.card - 1 := by
        rw [Finset.card_erase_of_mem hp2W', Finset.card_map]
      omega
  have hA : IsStrengthOA 2 (sysMatrix hNk K).rowspaceEval := by
    simpa only [sysBinaryMatrix_def] using
      (isStrengthOA_two_sysBinaryMatrix_iff hNk (by omega) K).mpr ⟨hK_inj, hK_wt⟩
  have hGA_eq : (fun i (j : Fin (k - (k - 2))) ↦ (G' * sysNullMatrix hNk K) i j) =
      fun i j ↦ if j.val = 0 then ∑ x ∈ V, G i x else ∑ y ∈ W, G i y := by
    ext i j
    rw [mul_sysNullMatrix_zmod_two_apply]
    rcases (by omega : j.val = 0 ∨ j.val = 1) with hj | hj
    · have hp : (⟨(k - 2) + j.val, by omega⟩ : Fin k) = p₁ := Fin.ext (by dsimp [p₁]; omega)
      have hsum : (∑ r : Fin (k - 2), G' i (Fin.castLE hNk r) * K r j) =
          ∑ c ∈ V'.erase p₁, G' i c := by
        have h1 : (∑ r : Fin (k - 2), G' i (Fin.castLE hNk r) * K r j) =
            ∑ r : Fin (k - 2), if Fin.castLE hNk r ∈ V'.erase p₁ then G' i (Fin.castLE hNk r)
              else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hne_p1 : Fin.castLE hNk r ≠ p₁ := fun h ↦
            by have := congrArg Fin.val h; exact absurd this (by simp [p₁]; omega)
          by_cases hmem : Fin.castLE hNk r ∈ V'
          · simp [K, hj, hmem, Finset.mem_erase, hne_p1]
          · simp [K, hj, hmem, Finset.mem_erase]
        rw [h1, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun r ↦ Fin.castLE hNk r) (fun r hr ↦ (Finset.mem_filter.mp hr).2)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun c hc ↦ ⟨⟨c.val, hV'_lt c hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum, hp, add_comm, Finset.add_sum_erase V' (fun c ↦ G' i c) hp1V']
      simp [V', G', hj]
    · have hj0 : j.val ≠ 0 := by omega
      have hp : (⟨(k - 2) + j.val, by omega⟩ : Fin k) = p₂ := Fin.ext (by dsimp [p₂]; omega)
      have hsum : (∑ r : Fin (k - 2), G' i (Fin.castLE hNk r) * K r j) =
          ∑ c ∈ W'.erase p₂, G' i c := by
        have h1 : (∑ r : Fin (k - 2), G' i (Fin.castLE hNk r) * K r j) =
            ∑ r : Fin (k - 2), if Fin.castLE hNk r ∈ W'.erase p₂ then G' i (Fin.castLE hNk r)
              else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hne_p2 : Fin.castLE hNk r ≠ p₂ := fun h ↦
            by have := congrArg Fin.val h; exact absurd this (by simp [p₂]; omega)
          by_cases hmem : Fin.castLE hNk r ∈ W'
          · simp [K, hj0, hmem, Finset.mem_erase, hne_p2]
          · simp [K, hj0, hmem, Finset.mem_erase]
        rw [h1, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun r ↦ Fin.castLE hNk r) (fun r hr ↦ (Finset.mem_filter.mp hr).2)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun c hc ↦ ⟨⟨c.val, hW'_lt c hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum, hp, add_comm, Finset.add_sum_erase W' (fun c ↦ G' i c) hp2W']
      simp [W', G', hj0]
  have hGA : IsStrengthOA (k - (k - 2)) (fun i j ↦ (G' * sysNullMatrix hNk K) i j) := by
    have h2 := areOrthogonalBinaryCols_iff.mp horth
    have hk2 : k - (k - 2) = 2 := by omega
    rw [hGA_eq, hk2]
    have hcol_eq : (fun i (j : Fin 2) ↦ if j.val = 0 then ∑ x ∈ V, G i x else ∑ y ∈ W, G i y) =
        fun i (b : Fin 2) ↦ if b = 0 then ∑ x ∈ V, G i x else ∑ y ∈ W, G i y := by
      ext i b; fin_cases b <;> rfl
    rwa [hcol_eq]
  simpa only [ZMod.card 2] using existsAbelianRCFD_of_sysMatrix hG' hNk hA hGA

/-- Non-abelian parameter existence consequence of Theorem 6. -/
theorem existsRCFD_of_hasOrthogonalColSumPair {k m : ℕ} (hk : 5 ≤ k)
    {G : Fin (4 * m) → Fin k → ZMod 2} (hG : IsStrengthOA 2 G)
    {V W : Finset (Fin k)} (hVW : HasOrthogonalColSumPair G V W) :
    ExistsRCFD k (4 * m) (2 ^ (k - 2)) 2 2 :=
  (existsAbelianRCFD_of_hasOrthogonalColSumPair hk hG hVW).existsRCFD

/-! ### Examples, Corollaries 4–6, and Conjecture 1 conditional designs -/

/-- `example2G` satisfies `HasOrthogonalColSumPair` on column sets `{0, 2, 3, 5, 6}` and
`{1, 2, 4, 5, 7}` (`main.tex` `lines 845–848`). -/
theorem hasOrthogonalColSumPair_example2G :
    HasOrthogonalColSumPair example2G ({0, 2, 3, 5, 6} : Finset (Fin 8))
      ({1, 2, 4, 5, 7} : Finset (Fin 8)) := by
  change HasOrthogonalColSumPair (fun i j ↦ example2G i j) _ _
  rw [hasOrthogonalColSumPair_iff]
  refine ⟨by decide, by decide, ⟨0, by decide, 1, by decide, by decide⟩, ?_⟩
  rw [areOrthogonalBinaryCols_iff_card_filter (m := 3) (by decide) (by decide), example2G_def]
  decide

/-- **Corollary 4 (`lines 851–853`)**: abelian $I_k(12, 2^{k-2}, 2, 2)$ exists for
`8 ≤ k ≤ 11`. -/
theorem existsAbelianRCFD_twelve_two_pow_sub_two {k : ℕ} (hk8 : 8 ≤ k) (hk11 : k ≤ 11) :
    ExistsAbelianRCFD k 12 (2 ^ (k - 2)) 2 2 := by
  obtain ⟨A, V, W, hA, hVW⟩ := exists_oa_twelve_hasOrthogonalColSumPair hk8 hk11
  exact existsAbelianRCFD_of_hasOrthogonalColSumPair (m := 3) (by omega) hA hVW

namespace RowColFactorialDesign

/-- Explicit `20 × 8` binary array from `main.tex` `lines 867–879` (transpose of the printed
`8 × 20` matrix). -/
def corollary5G : Matrix (Fin 20) (Fin 8) (ZMod 2) :=
  let rows : Fin 8 → Fin 20 → ZMod 2 :=
    ![![1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0],
      ![1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0],
      ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
      ![1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1],
      ![1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1],
      ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
      ![1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1]]
  Matrix.of fun i c ↦ rows c i

lemma corollary5G_def : corollary5G =
    let rows : Fin 8 → Fin 20 → ZMod 2 :=
      ![![1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0],
        ![1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0],
        ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
        ![1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1],
        ![1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1],
        ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
        ![1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1]]
    Matrix.of fun i c ↦ rows c i := by rfl

end RowColFactorialDesign

/-- `corollary5G` is a binary orthogonal array `OA(20, 8, 2, 2)`. -/
theorem isStrengthOA_corollary5G : IsStrengthOA 2 corollary5G := by
  change IsStrengthOA 2 (fun i c ↦ corollary5G i c)
  refine isStrengthOA_iff.mpr ⟨by simp, by simp, by simp, fun e w ↦ ?_⟩
  rw [subtupleFiberCount_eq_card_filter, ZMod.card 2, Fintype.card_fin]
  have hfin : (Finset.univ.filter (fun i : Fin 20 ↦ ∀ j : Fin 2, corollary5G i (e j) = w j)).card =
      (Finset.univ.filter (fun i : Fin 20 ↦
        corollary5G i (e 0) = w 0 ∧ corollary5G i (e 1) = w 1)).card := by
    congr 1; ext i; simp [Fin.forall_fin_two]
  rw [hfin]
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  revert hne; generalize e 0 = c₁, e 1 = c₂, w 0 = s₁, w 1 = s₂
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases s₁ <;> fin_cases s₂ <;> decide

/-- `corollary5G` admits `HasOrthogonalColSumPair` on `{0, 2, 3, 5, 6}` and `{1, 2, 4, 5, 7}`. -/
theorem hasOrthogonalColSumPair_corollary5G :
    HasOrthogonalColSumPair corollary5G ({0, 2, 3, 5, 6} : Finset (Fin 8))
      ({1, 2, 4, 5, 7} : Finset (Fin 8)) := by
  change HasOrthogonalColSumPair (fun i j ↦ corollary5G i j) _ _
  rw [hasOrthogonalColSumPair_iff]
  refine ⟨by decide, by decide, ⟨0, by decide, 1, by decide, by decide⟩, ?_⟩
  rw [areOrthogonalBinaryCols_iff_card_filter (m := 5) (by decide) (by decide)]
  decide

/-- **Corollary 5 (`lines 856–882`)**: abelian $I_k(20, 2^{k-2}, 2, 2)$ exists for
`8 ≤ k ≤ 19`. -/
theorem existsAbelianRCFD_twenty_two_pow_sub_two {k : ℕ} (hk8 : 8 ≤ k) (hk19 : k ≤ 19) :
    ExistsAbelianRCFD k 20 (2 ^ (k - 2)) 2 2 := by
  obtain ⟨A, V, W, hA, hVW⟩ := exists_oa_twenty_hasOrthogonalColSumPair hk8 hk19
  exact existsAbelianRCFD_of_hasOrthogonalColSumPair (m := 5) (by omega) hA hVW

private lemma hasOrthogonalColSumPair_sumElim {R₁ R₂ C : Type*} [Fintype R₁] [Fintype R₂]
    [DecidableEq C] {A₁ : R₁ → C → ZMod 2} {A₂ : R₂ → C → ZMod 2} {V W : Finset C}
    (h₁ : HasOrthogonalColSumPair A₁ V W) (h₂ : HasOrthogonalColSumPair A₂ V W) :
    HasOrthogonalColSumPair (Sum.elim A₁ A₂) V W := by
  rw [hasOrthogonalColSumPair_iff] at h₁ h₂ ⊢
  refine ⟨h₁.1, h₁.2.1, h₁.2.2.1, ?_⟩
  rw [areOrthogonalBinaryCols_iff]
  have h1 := areOrthogonalBinaryCols_iff.mp h₁.2.2.2
  have h2 := areOrthogonalBinaryCols_iff.mp h₂.2.2.2
  have heq : (fun r (b : Fin 2) ↦
      if b = 0 then ∑ x ∈ V, Sum.elim A₁ A₂ r x else ∑ y ∈ W, Sum.elim A₁ A₂ r y) =
      Sum.elim (fun r₁ b ↦ if b = 0 then ∑ x ∈ V, A₁ r₁ x else ∑ y ∈ W, A₁ r₁ y)
        (fun r₂ b ↦ if b = 0 then ∑ x ∈ V, A₂ r₂ x else ∑ y ∈ W, A₂ r₂ y) := by
    ext (r₁ | r₂) b <;> rfl
  rw [heq]
  exact h1.sumElim h2

private lemma hasOrthogonalColSumPair_restrict_fin {R : Type*} [Fintype R] {d k m : ℕ}
    (hdk : d ≤ k) (hkm : k ≤ m) {A : R → Fin m → ZMod 2} {V₀ W₀ : Finset (Fin d)}
    (hVW : HasOrthogonalColSumPair (fun i (j : Fin d) ↦ A i (Fin.castLE (le_trans hdk hkm) j))
      V₀ W₀) :
    HasOrthogonalColSumPair (fun i (j : Fin k) ↦ A i (Fin.castLE hkm j))
      (V₀.map (Fin.castLEEmb hdk)) (W₀.map (Fin.castLEEmb hdk)) :=
  HasOrthogonalColSumPair.map_emb (A := fun i j ↦ A i (Fin.castLE hkm j))
    (Fin.castLEEmb hdk) hVW

private def oa16Coeff (c : Fin 11) (r : Fin 4) : ZMod 2 :=
  if ((c.val + 1) / 2 ^ r.val) % 2 = 1 then 1 else 0

private def oa16Linear : Fin 16 → Fin 11 → ZMod 2 :=
  fun i c ↦ ∑ r : Fin 4, (if ((i.val / 2 ^ r.val) % 2 = 1) then (1 : ZMod 2) else 0) *
    oa16Coeff c r

private lemma bitVec_right_inv : ∀ x : Fin 4 → ZMod 2,
    (fun r : Fin 4 ↦
      if ((∑ s : Fin 4, (x s).val * 2 ^ s.val) / 2 ^ r.val) % 2 = 1 then (1 : ZMod 2) else 0) =
    x := by decide

private lemma isStrengthOA_oa16Linear : IsStrengthOA 2 oa16Linear := by
  let bitVec : Fin 16 ≃ (Fin 4 → ZMod 2) :=
    { toFun := fun i r ↦ if (i.val / 2 ^ r.val) % 2 = 1 then 1 else 0
      invFun := fun x ↦ ⟨∑ r : Fin 4, (x r).val * 2 ^ r.val, by
        have hlt : ∀ r : Fin 4, (x r).val ≤ 1 := fun r ↦ by
          have := (x r).val_lt; omega
        simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, pow_zero, mul_one, Fin.val_one,
          pow_one, Fin.val_two]
        have h0 := hlt 0; have h1 := hlt 1; have h2 := hlt 2; have h3 := hlt 3
        change (x 0).val + (x 1).val * 2 + (x 2).val * 4 + (x 3).val * 2 ^ 3 < 16
        omega⟩
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := bitVec_right_inv }
  let M : Matrix (Fin 4) (Fin 11) (ZMod 2) := Matrix.of fun r c ↦ oa16Coeff c r
  have hM_ne : ∀ c : Fin 11, M.col c ≠ 0 := by decide
  have hM_inj : Function.Injective M.col := by decide
  have hM_ind : IsTIndependent (ZMod 2) 2 M.col :=
    isTIndependent_two_zmod_two_iff.mpr ⟨by decide, hM_ne, hM_inj⟩
  have hrow_oa : IsStrengthOA 2 M.rowspaceEval :=
    M.isStrengthOA_rowspaceEval_iff_isTIndependent_col.mpr hM_ind
  have heq : oa16Linear = fun i c ↦ M.rowspaceEval (bitVec i) c := by
    ext i c; simp [oa16Linear, M, bitVec, Matrix.rowspaceEval_apply, Matrix.vecMul, dotProduct]
  rw [heq]
  exact (isStrengthOA_comp_row_equiv_iff bitVec).mpr hrow_oa

private def paleyWitnessV8 : Finset (Fin 8) := {0, 2, 3, 5, 6}
private def paleyWitnessW8 : Finset (Fin 8) := {1, 2, 4, 5, 7}

private lemma hasOrthogonalColSumPair_oa16Linear :
    HasOrthogonalColSumPair (fun i (j : Fin 8) ↦ oa16Linear i (Fin.castLE (by decide : 8 ≤ 11) j))
      paleyWitnessV8 paleyWitnessW8 := by
  rw [hasOrthogonalColSumPair_iff]
  refine ⟨by decide, by decide, ⟨0, by decide, 1, by decide, by decide⟩, ?_⟩
  rw [areOrthogonalBinaryCols_iff_card_filter (m := 4) (by decide) (by decide)]
  decide

private def e11Wit : Fin 11 ↪ ZMod 11 :=
  ⟨fun c ↦ (c.val : ZMod 11), fun a b h ↦ Fin.ext <| by
    dsimp only at h
    have ha : (a.val : ZMod 11).val = a.val := ZMod.val_natCast_of_lt a.isLt
    have hb : (b.val : ZMod 11).val = b.val := ZMod.val_natCast_of_lt b.isLt
    rw [← ha, ← hb, h]⟩

private def e12Wit : Fin 12 ≃ Option (ZMod 11) :=
  (finSuccEquiv 11).trans (Equiv.optionCongr ⟨fun a ↦ (a.val : ZMod 11),
    fun x ↦ ⟨x.val, x.val_lt⟩, fun a ↦ Fin.ext (ZMod.val_natCast_of_lt a.isLt),
    fun x ↦ ZMod.natCast_zmod_val x⟩)

private def oa12Wit : Fin 12 → Fin 11 → ZMod 2 := fun i c ↦
  match e12Wit i with
  | none => 1
  | some a => if (a - e11Wit c) ^ 5 = 1 then 1 else 0

private lemma hasOrthogonalColSumPair_oa12Wit :
    IsStrengthOA 2 oa12Wit ∧
      HasOrthogonalColSumPair (fun i (j : Fin 8) ↦ oa12Wit i (Fin.castLE (by decide : 8 ≤ 11) j))
        paleyWitnessV8 paleyWitnessW8 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have heq : oa12Wit = fun i c ↦ Matrix.paleyBinaryOA (ZMod 11) (e12Wit i) (e11Wit c) := by
    ext i c
    cases hx : e12Wit i with
    | none => simp [oa12Wit, hx]
    | some a =>
      simp only [oa12Wit, hx]
      by_cases hab : a = e11Wit c
      · subst hab; simp
      · have hchar : ringChar (ZMod 11) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
        rw [Matrix.paleyBinaryOA_apply, Matrix.paleyMatrix_some_of_ne hab,
          quadraticChar_eq_pow_of_char_ne_two hchar (sub_ne_zero.mpr hab)]
        rw [show Fintype.card (ZMod 11) / 2 = 5 by decide]
        by_cases hp : (a - e11Wit c) ^ 5 = 1 <;> simp [hp]
  have hoa : IsStrengthOA 2 oa12Wit :=
    heq ▸ ((isStrengthOA_comp_row_equiv_iff e12Wit).mpr
      (Matrix.isStrengthOA_paleyBinaryOA (ZMod 11) (by decide))).comp_col e11Wit (by decide)
  refine ⟨hoa, ?_⟩
  rw [hasOrthogonalColSumPair_iff]
  refine ⟨by decide, by decide, ⟨0, by decide, 1, by decide, by decide⟩, ?_⟩
  rw [areOrthogonalBinaryCols_iff_card_filter (m := 3) (by decide) (by decide)]
  decide

private def cols19Wit : Fin 11 ↪ ZMod 19 :=
  ⟨![14, 9, 4, 12, 1, 15, 6, 5, 0, 2, 3], fun a b h ↦ by revert a b h; decide⟩

private def e20Wit : Fin 20 ≃ Option (ZMod 19) :=
  (finSuccEquiv 19).trans (Equiv.optionCongr ⟨fun a ↦ (a.val : ZMod 19),
    fun x ↦ ⟨x.val, x.val_lt⟩, fun a ↦ Fin.ext (ZMod.val_natCast_of_lt a.isLt),
    fun x ↦ ZMod.natCast_zmod_val x⟩)

private def oa20Wit : Fin 20 → Fin 11 → ZMod 2 := fun i c ↦
  match e20Wit i with
  | none => 1
  | some a => if (a - cols19Wit c) ^ 9 = 1 then 1 else 0

private lemma hasOrthogonalColSumPair_oa20Wit :
    IsStrengthOA 2 oa20Wit ∧
      HasOrthogonalColSumPair (fun i (j : Fin 8) ↦ oa20Wit i (Fin.castLE (by decide : 8 ≤ 11) j))
        paleyWitnessV8 paleyWitnessW8 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have heq : oa20Wit = fun i c ↦ Matrix.paleyBinaryOA (ZMod 19) (e20Wit i) (cols19Wit c) := by
    ext i c
    cases hx : e20Wit i with
    | none => simp [oa20Wit, hx]
    | some a =>
      simp only [oa20Wit, hx]
      by_cases hab : a = cols19Wit c
      · subst hab; simp
      · have hchar : ringChar (ZMod 19) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
        rw [Matrix.paleyBinaryOA_apply, Matrix.paleyMatrix_some_of_ne hab,
          quadraticChar_eq_pow_of_char_ne_two hchar (sub_ne_zero.mpr hab)]
        rw [show Fintype.card (ZMod 19) / 2 = 9 by decide]
        by_cases hp : (a - cols19Wit c) ^ 9 = 1 <;> simp [hp]
  have hoa : IsStrengthOA 2 oa20Wit :=
    heq ▸ ((isStrengthOA_comp_row_equiv_iff e20Wit).mpr
      (Matrix.isStrengthOA_paleyBinaryOA (ZMod 19) (by decide))).comp_col cols19Wit
      (by decide)
  refine ⟨hoa, ?_⟩
  rw [hasOrthogonalColSumPair_iff]
  refine ⟨by decide, by decide, ⟨0, by decide, 1, by decide, by decide⟩, ?_⟩
  rw [areOrthogonalBinaryCols_iff_card_filter (m := 5) (by decide) (by decide)]
  decide

private lemma exists_oa_four_mul_hasOrthogonalColSumPair_base {k : ℕ} (hk8 : 8 ≤ k) (hk11 : k ≤ 11)
    {m₀ : ℕ}
    (hbase : ∃ A : Fin (4 * m₀) → Fin k → ZMod 2,
      IsStrengthOA 2 A ∧
        HasOrthogonalColSumPair A (paleyWitnessV8.map (Fin.castLEEmb hk8))
          (paleyWitnessW8.map (Fin.castLEEmb hk8))) :
    ∀ r : ℕ, ExistsAbelianRCFD k (4 * (m₀ + 4 * r)) (2 ^ (k - 2)) 2 2 := by
  let V : Finset (Fin k) := paleyWitnessV8.map (Fin.castLEEmb hk8)
  let W : Finset (Fin k) := paleyWitnessW8.map (Fin.castLEEmb hk8)
  let G16 : Fin (4 * 4) → Fin k → ZMod 2 := fun i c ↦ oa16Linear i (Fin.castLE hk11 c)
  have h16_oa : IsStrengthOA 2 G16 :=
    isStrengthOA_oa16Linear.comp_col (Fin.castLEEmb hk11) (by simp; omega)
  have h16_vw : HasOrthogonalColSumPair G16 V W :=
    hasOrthogonalColSumPair_restrict_fin hk8 hk11 hasOrthogonalColSumPair_oa16Linear
  suffices hrec : ∀ r : ℕ, ∃ A : Fin (4 * (m₀ + 4 * r)) → Fin k → ZMod 2,
      IsStrengthOA 2 A ∧ HasOrthogonalColSumPair A V W by
    intro r
    obtain ⟨A, hA, hVW⟩ := hrec r
    exact existsAbelianRCFD_of_hasOrthogonalColSumPair (by omega) hA hVW
  intro r
  induction r with
  | zero =>
    obtain ⟨A, hA, hVW⟩ := hbase
    exact ⟨A, hA, hVW⟩
  | succ r ih =>
    obtain ⟨A, hA, hVW⟩ := ih
    let eR : Fin (4 * (m₀ + 4 * (r + 1))) ≃ Fin (4 * (m₀ + 4 * r)) ⊕ Fin (4 * 4) :=
      (finCongr (by ring)).trans finSumFinEquiv.symm
    let B : Fin (4 * (m₀ + 4 * (r + 1))) → Fin k → ZMod 2 := fun i ↦ Sum.elim A G16 (eR i)
    exact ⟨B, (isStrengthOA_comp_row_equiv_iff eR).mpr (hA.sumElim h16_oa),
      (hasOrthogonalColSumPair_sumElim hVW h16_vw).comp_row_equiv eR⟩

/-- **Corollary 6**: for every odd `m ≥ 3` and every `8 ≤ k ≤ 11`, there
exists an **abelian** row-column factorial design of type $I_k(4m, 2^{k-2}, 2, 2)$. -/
theorem existsAbelianRCFD_four_mul_two_pow_sub_two_of_odd {m k : ℕ}
    (hm_odd : Odd m) (hm3 : 3 ≤ m) (hk8 : 8 ≤ k) (hk11 : k ≤ 11) :
    ExistsAbelianRCFD k (4 * m) (2 ^ (k - 2)) 2 2 := by
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by obtain ⟨t, rfl⟩ := hm_odd; omega
  rcases hm4 with hmod | hmod
  · have hm_ge5 : 5 ≤ m := by omega
    obtain ⟨r, rfl⟩ : ∃ r, m = 5 + 4 * r := ⟨(m - 5) / 4, by omega⟩
    refine exists_oa_four_mul_hasOrthogonalColSumPair_base hk8 hk11 (m₀ := 5) ?_ r
    refine ⟨fun i c ↦ oa20Wit i (Fin.castLE hk11 c),
      hasOrthogonalColSumPair_oa20Wit.1.comp_col (Fin.castLEEmb hk11) (by simp; omega), ?_⟩
    exact hasOrthogonalColSumPair_restrict_fin hk8 hk11 hasOrthogonalColSumPair_oa20Wit.2
  · obtain ⟨r, rfl⟩ : ∃ r, m = 3 + 4 * r := ⟨(m - 3) / 4, by omega⟩
    refine exists_oa_four_mul_hasOrthogonalColSumPair_base hk8 hk11 (m₀ := 3) ?_ r
    refine ⟨fun i c ↦ oa12Wit i (Fin.castLE hk11 c),
      hasOrthogonalColSumPair_oa12Wit.1.comp_col (Fin.castLEEmb hk11) (by simp; omega), ?_⟩
    exact hasOrthogonalColSumPair_restrict_fin hk8 hk11 hasOrthogonalColSumPair_oa12Wit.2

/-- Conditional consequence of Conjecture 1 (`HadamardOrthogonalSubarrayConjecture`,
`main.tex` `lines 904–906`): for odd `m ≥ 3` and `8 ≤ k ≤ 4 * m - 1`, there exists an **abelian**
design $I_k(4m, 2^{k-2}, 2, 2)$. -/
theorem existsAbelianRCFD_four_mul_of_hadamardOrthogonalSubarrayConjecture
    (hConj : HadamardOrthogonalSubarrayConjecture) {m k : ℕ}
    (hm_odd : Odd m) (hm3 : 3 ≤ m) (hk8 : 8 ≤ k) (hk : k ≤ 4 * m - 1) :
    ExistsAbelianRCFD k (4 * m) (2 ^ (k - 2)) 2 2 := by
  obtain ⟨A, V, W, hA, hVW⟩ := hConj.exists_oa_hasOrthogonalColSumPair hm_odd hm3 hk8 hk
  exact existsAbelianRCFD_of_hasOrthogonalColSumPair (by omega) hA hVW

/-- Non-abelian parameter existence corollary of Conjecture 1 (`main.tex` `lines 904–906`). -/
theorem existsRCFD_four_mul_of_hadamardOrthogonalSubarrayConjecture
    (hConj : HadamardOrthogonalSubarrayConjecture) {m k : ℕ}
    (hm_odd : Odd m) (hm3 : 3 ≤ m) (hk8 : 8 ≤ k) (hk : k ≤ 4 * m - 1) :
    ExistsRCFD k (4 * m) (2 ^ (k - 2)) 2 2 :=
  (existsAbelianRCFD_four_mul_of_hadamardOrthogonalSubarrayConjecture hConj hm_odd hm3 hk8
    hk).existsRCFD

/-! ### Section 7 counting argument (Lemma 23) and non-abelian obstructions -/

private lemma card_filter_sum_eq_one_mod_four {m ℓ : ℕ}
    {H : Fin (4 * m) → Fin ℓ → ZMod 2} (hH : IsStrengthOA 2 H) :
    (Finset.univ.filter (fun i : Fin (4 * m) ↦ (∑ c : Fin ℓ, H i c) = 1)).card % 4 =
      (m * ℓ * (ℓ + 1)) % 4 := by
  classical
  let x : Fin (4 * m) → ℕ := fun i ↦ (Finset.univ.filter (fun c : Fin ℓ ↦ H i c = 1)).card
  have hsum_mod : ∀ i : Fin (4 * m), (∑ c : Fin ℓ, H i c) = 1 ↔ x i % 2 = 1 := fun i ↦ by
    have hcast : (∑ c : Fin ℓ, H i c) = (x i : ZMod 2) := by
      have h1 : ∀ c : Fin ℓ, H i c = if H i c = 1 then (1 : ZMod 2) else 0 := fun c ↦ by
        generalize H i c = a; fin_cases a <;> rfl
      calc (∑ c : Fin ℓ, H i c)
          = ∑ c : Fin ℓ, (if H i c = 1 then (1 : ZMod 2) else 0) :=
              Finset.sum_congr rfl fun c _ ↦ h1 c
        _ = (x i : ZMod 2) := by simp [x, Finset.sum_boole]
    have hmod : (x i : ZMod 2) = ((x i % 2 : ℕ) : ZMod 2) := by
      conv_lhs => rw [← Nat.div_add_mod (x i) 2]
      push_cast
      rw [(by decide : (2 : ZMod 2) = 0), zero_mul, zero_add]
    rw [hcast, hmod]
    rcases Nat.mod_two_eq_zero_or_one (x i) with hm2 | hm2 <;> simp [hm2]
  have hwt_sum : (Finset.univ.filter (fun i : Fin (4 * m) ↦ (∑ c : Fin ℓ, H i c) = 1)).card =
      ∑ i : Fin (4 * m), x i % 2 := by
    have hfil : Finset.univ.filter (fun i : Fin (4 * m) ↦ (∑ c : Fin ℓ, H i c) = 1) =
        Finset.univ.filter (fun i : Fin (4 * m) ↦ x i % 2 = 1) := by
      ext i; simp [hsum_mod i]
    rw [hfil, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Nat.mod_two_eq_zero_or_one (x i) with hm2 | hm2 <;> simp [hm2]
  have hsum_x : ∑ i : Fin (4 * m), x i = 2 * m * ℓ := by
    have hswap : (∑ i : Fin (4 * m), x i) =
        ∑ c : Fin ℓ, (Finset.univ.filter (fun i : Fin (4 * m) ↦ H i c = 1)).card := by
      simp only [x, Finset.card_filter]
      exact Finset.sum_comm
    have hcol (c : Fin ℓ) :
        (Finset.univ.filter (fun i : Fin (4 * m) ↦ H i c = 1)).card = 2 * m := by
      have hc := (hH.mono (by decide : 1 ≤ 2)).card_filter_col_mul_eq c 1
      simp only [ZMod.card 2, Fintype.card_fin] at hc
      omega
    rw [hswap, Finset.sum_congr rfl fun c _ ↦ hcol c, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  have hsum_pairs : ∑ i : Fin (4 * m), x i * (x i - 1) = m * (ℓ * (ℓ - 1)) := by
    let off (i : Fin (4 * m)) :=
      (Finset.univ.filter (fun c : Fin ℓ ↦ H i c = 1)).offDiag
    have hleft : (∑ i : Fin (4 * m), (off i).card) = ∑ i : Fin (4 * m), x i * (x i - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.offDiag_card]
      exact (by rw [Nat.mul_sub_left_distrib, mul_one] : x i * (x i - 1) = x i * x i - x i).symm
    let offCols : Finset (Fin ℓ × Fin ℓ) := Finset.univ.offDiag
    have hright : (∑ i : Fin (4 * m), (off i).card) =
        ∑ p ∈ offCols,
          (Finset.univ.filter (fun i : Fin (4 * m) ↦ H i p.1 = 1 ∧ H i p.2 = 1)).card := by
      have h1 : ∀ i : Fin (4 * m), (off i).card =
          ∑ p ∈ offCols, if H i p.1 = 1 ∧ H i p.2 = 1 then 1 else 0 := fun i ↦ by
        rw [← Finset.card_filter]
        congr 1; ext ⟨c₁, c₂⟩
        simp [off, offCols, Finset.mem_offDiag]
        tauto
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_filter]
    have hpair : ∀ p ∈ offCols,
        (Finset.univ.filter (fun i : Fin (4 * m) ↦ H i p.1 = 1 ∧ H i p.2 = 1)).card = m := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hc := hH.card_filter_pair_mul_eq hne 1 1
      simp only [ZMod.card 2, Fintype.card_fin] at hc
      omega
    have hoff_card : offCols.card = ℓ * (ℓ - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      exact (by rw [Nat.mul_sub_left_distrib, mul_one] : ℓ * (ℓ - 1) = ℓ * ℓ - ℓ).symm
    rw [← hleft, hright, Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, hoff_card,
      mul_comm]
  have hsum_sq : ∑ i : Fin (4 * m), x i ^ 2 = m * ℓ * (ℓ + 1) := by
    have hmul : ∀ n : ℕ, n ^ 2 = n * (n - 1) + n := fun n ↦ by
      cases n with
      | zero => simp
      | succ t => simp only [Nat.add_sub_cancel]; ring
    calc (∑ i : Fin (4 * m), x i ^ 2)
        = ∑ i : Fin (4 * m), (x i * (x i - 1) + x i) := Finset.sum_congr rfl fun i _ ↦ hmul (x i)
      _ = (∑ i : Fin (4 * m), x i * (x i - 1)) + ∑ i : Fin (4 * m), x i := Finset.sum_add_distrib
      _ = m * (ℓ * (ℓ - 1)) + 2 * m * ℓ := by rw [hsum_pairs, hsum_x]
      _ = m * ℓ * (ℓ + 1) := by
        have hℓ2 : 2 ≤ ℓ := by simpa using hH.le_card_cols
        cases ℓ with
        | zero => omega
        | succ t => simp only [Nat.add_sub_cancel]; ring
  have hmod4 : ∀ n : ℕ, n % 2 = n ^ 2 % 4 := fun n ↦ by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have : (k + k) ^ 2 = 4 * (k ^ 2) := by ring
      omega
    · have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      omega
  rw [hwt_sum, Finset.sum_congr rfl fun i _ ↦ hmod4 (x i), ← Finset.sum_nat_mod, hsum_sq]

/-- **Lemma 23 (, `lines 1651–1677`)**: let `H` be an
$\mathrm{OA}(4m, \ell, 2, 2)$ with `m` odd, and let `v i = ∑ c, H i c` be the sum of columns of `H`
over `ZMod 2`. Then:
- if `ℓ % 4 = 0` or `ℓ % 4 = 3`, the weight of `v` is `0 (mod 4)`;
- if `ℓ % 4 = 1` or `ℓ % 4 = 2`, the weight of `v` is `2 (mod 4)`. -/
theorem card_filter_colSum_mod_four {m ℓ : ℕ} (hm_odd : Odd m)
    {H : Fin (4 * m) → Fin ℓ → ZMod 2} (hH : IsStrengthOA 2 H) :
    ((ℓ % 4 = 0 ∨ ℓ % 4 = 3) →
      (Finset.univ.filter (fun i : Fin (4 * m) ↦ (∑ c : Fin ℓ, H i c) = 1)).card % 4 = 0) ∧
    ((ℓ % 4 = 1 ∨ ℓ % 4 = 2) →
      (Finset.univ.filter (fun i : Fin (4 * m) ↦ (∑ c : Fin ℓ, H i c) = 1)).card % 4 = 2) := by
  have hmod := card_filter_sum_eq_one_mod_four hH
  obtain ⟨t, rfl⟩ := hm_odd
  constructor <;> intro hℓ <;> rw [hmod]
  · rcases hℓ with h0 | h3
    · have h4 : 4 ∣ ℓ := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨r, rfl⟩ := h4
      have : (2 * t + 1) * (4 * r) * (4 * r + 1) = 4 * ((2 * t + 1) * r * (4 * r + 1)) := by ring
      omega
    · have h4 : 4 ∣ ℓ + 1 := by omega
      obtain ⟨r, hr⟩ := h4
      have hmul : (2 * t + 1) * ℓ * (ℓ + 1) = 4 * ((2 * t + 1) * ℓ * r) := by rw [hr]; ring
      omega
  · have hstep : ∀ a b : ℕ, a % 4 = 2 → b % 2 = 1 → (b * a) % 4 = 2 := fun a b ha hb ↦ by
      have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by omega
      rw [Nat.mul_mod, ha]
      rcases hb4 with h | h <;> simp [h]
    have hm2 : (2 * t + 1) % 2 = 1 := by omega
    rw [mul_assoc]
    refine hstep (ℓ * (ℓ + 1)) (2 * t + 1) ?_ hm2
    rcases hℓ with h1 | h2
    · obtain ⟨r, hr⟩ : ∃ r, ℓ = 4 * r + 1 := ⟨ℓ / 4, by omega⟩
      rw [hr, show (4 * r + 1) * (4 * r + 1 + 1) = 4 * (4 * r ^ 2 + 3 * r) + 2 by ring]; omega
    · obtain ⟨r, hr⟩ : ∃ r, ℓ = 4 * r + 2 := ⟨ℓ / 4, by omega⟩
      rw [hr, show (4 * r + 2) * (4 * r + 2 + 1) = 4 * (4 * r ^ 2 + 5 * r + 1) + 2 by ring]; omega

/-- Section 5 / 7 remark (`lines 893–894, 1645–1650`): for odd `m` and `k ≤ 6`, no binary
orthogonal array $\mathrm{OA}(4m, k, 2, 2)$ can satisfy `HasOrthogonalColSumPair`. -/
theorem not_hasOrthogonalColSumPair_of_odd_of_le_six {m k : ℕ} (hm_odd : Odd m) (hk : k ≤ 6)
    (G : Fin (4 * m) → Fin k → ZMod 2) (hG : IsStrengthOA 2 G) (V W : Finset (Fin k)) :
    ¬ HasOrthogonalColSumPair G V W := by
  intro hVW
  obtain ⟨hV3, hW3, ⟨v, hvVW, w, hwWV, hdiff⟩, horth⟩ := hasOrthogonalColSumPair_iff.mp hVW
  rw [Finset.mem_sdiff] at hvVW hwWV
  have hm_pos : 1 ≤ m := hm_odd.pos
  have hwt := (areOrthogonalBinaryCols_iff_card_filter hm_pos (Fintype.card_fin (4 * m))).mp horth
  obtain ⟨t, rfl⟩ := hm_odd
  have hwV : (Finset.univ.filter (fun i : Fin (4 * (2 * t + 1)) ↦ (∑ x ∈ V, G i x) = 1)).card % 4 =
      2 := by rw [hwt.1]; omega
  have hwW : (Finset.univ.filter (fun i : Fin (4 * (2 * t + 1)) ↦ (∑ y ∈ W, G i y) = 1)).card % 4 =
      2 := by rw [hwt.2.1]; omega
  have hmod_subset : ∀ S : Finset (Fin k), 3 ≤ S.card →
      (Finset.univ.filter (fun i : Fin (4 * (2 * t + 1)) ↦ (∑ x ∈ S, G i x) = 1)).card % 4 = 2 →
      5 ≤ S.card := fun S hS3 hSwt ↦ by
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let emb : Fin S.card ↪ Fin k := ⟨fun r ↦ (eS r).1,
      fun r₁ r₂ h ↦ eS.injective (Subtype.ext h)⟩
    let H : Fin (4 * (2 * t + 1)) → Fin S.card → ZMod 2 := fun i r ↦ G i (emb r)
    have hH : IsStrengthOA 2 H := hG.comp_col emb (by simp; omega)
    have hsum_eq : ∀ i, (∑ r : Fin S.card, H i r) = ∑ x ∈ S, G i x := fun i ↦ by
      rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]; rfl
    have hmod := (card_filter_colSum_mod_four ⟨t, rfl⟩ hH).1
    have hS4 : S.card % 4 = 1 ∨ S.card % 4 = 2 := by
      by_contra hnot
      have h03 : S.card % 4 = 0 ∨ S.card % 4 = 3 := by omega
      have hz := hmod h03
      simp only [hsum_eq] at hz
      omega
    have hSk : S.card ≤ k := by simpa using Finset.card_le_univ S
    omega
  have hV5 : 5 ≤ V.card := hmod_subset V hV3 hwV
  have hW5 : 5 ≤ W.card := hmod_subset W hW3 hwW
  have hV_sub : V ⊆ Finset.univ.erase w := Finset.subset_iff.mpr fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxw ↦ hwWV.2 (hxw ▸ hx), Finset.mem_univ x⟩
  have hW_sub : W ⊆ Finset.univ.erase v := Finset.subset_iff.mpr fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxv ↦ hvVW.2 (hxv ▸ hx), Finset.mem_univ x⟩
  have hcard_ew : (Finset.univ.erase w).card ≤ 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]; omega
  have hcard_ev : (Finset.univ.erase v).card ≤ 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
  have hV_eq : V = Finset.univ.erase w :=
    Finset.eq_of_subset_of_card_le hV_sub (le_trans hcard_ew hV5)
  have hW_eq : W = Finset.univ.erase v :=
    Finset.eq_of_subset_of_card_le hW_sub (le_trans hcard_ev hW5)
  apply hdiff
  rw [hV_eq, hW_eq]
  ext x; simp [Finset.mem_erase, and_comm]

private def walshChar {k : ℕ} (a x : Fin k → ZMod 2) : ℤ :=
  if (∑ c : Fin k, a c * x c) = 0 then 1 else -1

private lemma walshChar_add {k : ℕ} (a x y : Fin k → ZMod 2) :
    walshChar a (x + y) = walshChar a x * walshChar a y := by
  have hdot : (∑ c : Fin k, a c * (x + y) c) =
      (∑ c : Fin k, a c * x c) + ∑ c : Fin k, a c * y c := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [Pi.add_apply, mul_add]
  dsimp only [walshChar]
  rw [hdot]
  generalize (∑ c : Fin k, a c * x c) = u, (∑ c : Fin k, a c * y c) = v
  fin_cases u <;> fin_cases v <;> decide

private lemma sum_walshChar_eq_zero {k : ℕ} {a : Fin k → ZMod 2} (ha : a ≠ 0) :
    (∑ x : Fin k → ZMod 2, walshChar a x) = 0 := by
  have hex : ∃ c₀ : Fin k, a c₀ ≠ 0 := by
    by_contra hnot; push Not at hnot; exact ha (funext hnot)
  obtain ⟨c₀, hc₀⟩ := hex
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have ha0 : a c₀ = 1 := (hz2 (a c₀)).resolve_left hc₀
  let flip : (Fin k → ZMod 2) → (Fin k → ZMod 2) := fun x c ↦ if c = c₀ then x c + 1 else x c
  have hflip_inv : Function.Involutive flip := fun x ↦ by
    ext c; by_cases hc : c = c₀
    · subst hc; simp only [flip, ↓reduceIte]
      rcases hz2 (x c) with hz | hz <;> simp [hz, (by decide : (1 : ZMod 2) + 1 = 0)]
    · simp [flip, hc]
  have hflip_neg : ∀ x : Fin k → ZMod 2, walshChar a (flip x) = -walshChar a x := fun x ↦ by
    have hsum : (∑ c : Fin k, a c * flip x c) = (∑ c : Fin k, a c * x c) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun c ↦ a c * flip x c) (Finset.mem_univ c₀),
        ← Finset.add_sum_erase Finset.univ (fun c ↦ a c * x c) (Finset.mem_univ c₀)]
      have hrest : (∑ c ∈ Finset.univ.erase c₀, a c * flip x c) =
          ∑ c ∈ Finset.univ.erase c₀, a c * x c :=
        Finset.sum_congr rfl fun c hc ↦ by simp [flip, (Finset.mem_erase.mp hc).1]
      rw [hrest]; simp only [flip, ↓reduceIte, ha0, one_mul]; ring
    dsimp only [walshChar]
    rw [hsum]
    generalize (∑ c : Fin k, a c * x c) = u
    fin_cases u <;> decide
  have hsum_neg : (∑ x : Fin k → ZMod 2, walshChar a x) =
      -(∑ x : Fin k → ZMod 2, walshChar a x) := by
    have hbij : Function.Bijective flip := hflip_inv.bijective
    conv_lhs => rw [← hbij.sum_comp (fun x ↦ walshChar a x)]
    simp_rw [hflip_neg, Finset.sum_neg_distrib]
  omega

private lemma sum_walshChar_dual {k : ℕ} (d : Fin k → ZMod 2) :
    (∑ a : Fin k → ZMod 2, walshChar a d) = if d = 0 then (2 ^ k : ℤ) else 0 := by
  have hcomm : ∀ a : Fin k → ZMod 2, walshChar a d = walshChar d a := fun a ↦ by
    simp only [walshChar, mul_comm (a _) (d _)]
  simp_rw [hcomm]
  by_cases hd : d = 0
  · subst hd
    simp only [↓reduceIte, walshChar, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card 2,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp [hd, sum_walshChar_eq_zero hd]

private lemma sum_walshChar_oa_weight_one {N k : ℕ} {A : Fin N → Fin k → ZMod 2}
    (hA : IsStrengthOA 2 A) {a : Fin k → ZMod 2}
    (hw : (Finset.univ.filter (fun c : Fin k ↦ a c = 1)).card = 1) :
    (∑ i : Fin N, walshChar a (A i)) = 0 := by
  obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hw
  have hzero : ∀ c : Fin k, c ≠ c₀ → a c = 0 := fun c hne ↦ by
    have hnot : c ∉ Finset.univ.filter (fun c' : Fin k ↦ a c' = 1) := by
      rw [hc₀, Finset.mem_singleton]; exact hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    generalize a c = z at hnot ⊢; fin_cases z <;> [rfl; contradiction]
  have ha0 : a c₀ = 1 := by
    have hmem : c₀ ∈ Finset.univ.filter (fun c' : Fin k ↦ a c' = 1) := by rw [hc₀]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hdot (i : Fin N) : (∑ c : Fin k, a c * A i c) = A i c₀ := by
    rw [← Finset.add_sum_erase Finset.univ (fun c ↦ a c * A i c) (Finset.mem_univ c₀)]
    have hrest : (∑ c ∈ Finset.univ.erase c₀, a c * A i c) = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by simp [hzero c (Finset.mem_erase.mp hc).1]
    rw [hrest, add_zero, ha0, one_mul]
  have hcol0 := (hA.mono (by decide : 1 ≤ 2)).card_filter_col_mul_eq c₀ 0
  have hcol1 := (hA.mono (by decide : 1 ≤ 2)).card_filter_col_mul_eq c₀ 1
  simp only [ZMod.card 2, Fintype.card_fin] at hcol0 hcol1
  have hcard_eq : (Finset.univ.filter (fun i : Fin N ↦ A i c₀ = 0)).card =
      (Finset.univ.filter (fun i : Fin N ↦ A i c₀ = 1)).card := by omega
  have hsplit : (∑ i : Fin N, walshChar a (A i)) =
      (∑ i : Fin N, if A i c₀ = 0 then (1 : ℤ) else 0) -
        (∑ i : Fin N, if A i c₀ = 1 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [walshChar]; rw [hdot i]
    generalize A i c₀ = z; fin_cases z <;> decide
  rw [hsplit, Finset.sum_boole, Finset.sum_boole, hcard_eq, sub_self]

private lemma sum_walshChar_oa_weight_two {N k : ℕ} {A : Fin N → Fin k → ZMod 2}
    (hA : IsStrengthOA 2 A) {a : Fin k → ZMod 2}
    (hw : (Finset.univ.filter (fun c : Fin k ↦ a c = 1)).card = 2) :
    (∑ i : Fin N, walshChar a (A i)) = 0 := by
  let S := Finset.univ.filter (fun c : Fin k ↦ a c = 1)
  obtain ⟨c₁, c₂, hne, hS⟩ := Finset.card_eq_two.mp hw
  have hc1 : a c₁ = 1 := (Finset.mem_filter.mp (show c₁ ∈ S by dsimp only [S]; rw [hS]; simp)).2
  have hc2 : a c₂ = 1 := (Finset.mem_filter.mp (show c₂ ∈ S by dsimp only [S]; rw [hS]; simp)).2
  have hdot (i : Fin N) : (∑ c : Fin k, a c * A i c) = A i c₁ + A i c₂ := by
    have hS_sum : (∑ c ∈ S, a c * A i c) = A i c₁ + A i c₂ := by
      dsimp only [S]
      rw [hS, Finset.sum_pair hne, hc1, hc2, one_mul, one_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ a c = 1) (fun c ↦ a c * A i c)]
    have hzero_sum : (∑ c ∈ Finset.univ.filter (fun c ↦ ¬ a c = 1), a c * A i c) = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by
        have hnc := (Finset.mem_filter.mp hc).2
        have haz : a c = 0 := by generalize a c = z at hnc ⊢; fin_cases z <;> [rfl; contradiction]
        simp [haz]
    rw [hzero_sum, add_zero]
    exact hS_sum
  have hp00 := hA.card_filter_pair_mul_eq hne 0 0
  have hp01 := hA.card_filter_pair_mul_eq hne 0 1
  have hp10 := hA.card_filter_pair_mul_eq hne 1 0
  have hp11 := hA.card_filter_pair_mul_eq hne 1 1
  simp only [ZMod.card 2, Fintype.card_fin] at hp00 hp01 hp10 hp11
  have hterm (i : Fin N) : walshChar a (A i) =
      (if A i c₁ = 0 ∧ A i c₂ = 0 then (1 : ℤ) else 0) +
      (if A i c₁ = 1 ∧ A i c₂ = 1 then (1 : ℤ) else 0) -
      ((if A i c₁ = 0 ∧ A i c₂ = 1 then (1 : ℤ) else 0) +
       (if A i c₁ = 1 ∧ A i c₂ = 0 then (1 : ℤ) else 0)) := by
    dsimp only [walshChar]; rw [hdot i]
    generalize A i c₁ = u, A i c₂ = v
    fin_cases u <;> fin_cases v <;> decide
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole]
  omega

private lemma exists_addEquiv_zmod_two (α : Type*) [Fintype α] [Field α]
    (hcard : Fintype.card α = 2) :
    ∃ e : α ≃ ZMod 2, e 0 = 0 ∧ ∀ x y : α, e (x + y) = e x + e y := by
  classical
  have huniv : (Finset.univ : Finset α) = {0, 1} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_pair zero_ne_one, Finset.card_univ, hcard]
  have hx : ∀ x : α, x = 0 ∨ x = 1 := fun x ↦ by
    have hmem : x ∈ ({0, 1} : Finset α) := huniv ▸ Finset.mem_univ x
    simpa using hmem
  have h11 : (1 : α) + 1 = 0 := by
    rcases hx (1 + 1) with h | h
    · exact h
    · exact absurd (add_eq_left.mp h) one_ne_zero
  let φ : α ≃ ZMod 2 :=
    ⟨fun x ↦ if x = 0 then 0 else 1, fun y ↦ if y = 0 then 0 else 1,
     fun x ↦ by rcases hx x with rfl | rfl <;> simp [one_ne_zero],
     fun y ↦ by
       rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) y with rfl | rfl
       · simp
       · simp [(by decide : (1 : ZMod 2) ≠ 0), one_ne_zero]⟩
  refine ⟨φ, by simp [φ], fun x y ↦ ?_⟩
  rcases hx x with rfl | rfl <;> rcases hx y with rfl | rfl <;>
    simp [φ, one_ne_zero, h11, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- Section 7 remark (`line 1679`): for every odd `m`, no **abelian** row-column factorial design
of type $I_5(4m, 8, 2, 2)$ exists (even though non-abelian $I_5(12, 8, 2, 2)$ exists by
`existsRCFD_five_twelve_eight_two_two`). -/
theorem not_existsAbelianRCFD_five_four_mul_eight {m : ℕ} (hm_odd : Odd m) :
    ¬ ExistsAbelianRCFD 5 (4 * m) 8 2 2 := by
  intro hab
  rw [existsAbelianRCFD_iff] at hab
  obtain ⟨_, _, _, inst, C0, R0, _, hC0, hR0, _, _, hRCFD0⟩ := hab
  obtain ⟨φ, _, hφ_add⟩ := @exists_addEquiv_zmod_two (Fin 2) inferInstance inst (Fintype.card_fin 2)
  let C : Fin (4 * m) → Fin 5 → ZMod 2 := fun i c ↦ φ (C0 i c)
  let R : Fin 8 → Fin 5 → ZMod 2 := fun j c ↦ φ (R0 j c)
  have hC : IsStrengthOA 2 C :=
    (isStrengthOA_comp_sym_equiv_iff φ).mpr hC0
  have hR : IsStrengthOA 2 R :=
    (isStrengthOA_comp_sym_equiv_iff φ).mpr hR0
  have hBoxEq : (fun i j c ↦ φ (@boxplus _ _ _ _ inst.toAdd C0 R0 i j c)) = boxplus C R := by
    ext i j c
    rw [@boxplus_apply _ _ _ _ inst.toAdd, boxplus_apply]
    exact hφ_add (C0 i c) (R0 j c)
  have hBox : IsRowColFactorialDesign (boxplus C R) := by
    have := (isRCFD_comp_sym_equiv_iff φ).mpr hRCFD0
    rw [hBoxEq] at this
    exact this.isRowColFactorialDesign
  have hfib : ∀ v : Fin 5 → ZMod 2, cellFiberCount (boxplus C R) v = m := fun v ↦ by
    have hmul := hBox.cellFiberCount_mul_pow v
    simp only [ZMod.card 2, Fintype.card_fin] at hmul
    omega
  let SC (a : Fin 5 → ZMod 2) : ℤ := ∑ i : Fin (4 * m), walshChar a (C i)
  let SR (a : Fin 5 → ZMod 2) : ℤ := ∑ j : Fin 8, walshChar a (R j)
  have hprod_zero : ∀ a : Fin 5 → ZMod 2, a ≠ 0 → SC a * SR a = 0 := fun a ha ↦ by
    have hsplit : SC a * SR a =
        ∑ p : Fin (4 * m) × Fin 8, walshChar a (boxplus C R p.1 p.2) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← walshChar_add a (C i) (R j)]
      exact congrArg (walshChar a) (funext fun c ↦ by simp [boxplus_apply])
    have hfiber : (∑ p : Fin (4 * m) × Fin 8, walshChar a (boxplus C R p.1 p.2)) =
        ∑ v : Fin 5 → ZMod 2, (cellFiberCount (boxplus C R) v : ℤ) * walshChar a v := by
      rw [← Finset.sum_fiberwise Finset.univ (fun p : Fin (4 * m) × Fin 8 ↦ boxplus C R p.1 p.2)
        (fun p ↦ walshChar a (boxplus C R p.1 p.2))]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hcon : (∑ x ∈ Finset.univ.filter (fun p : Fin (4 * m) × Fin 8 ↦ boxplus C R p.1 p.2 = v),
          walshChar a (boxplus C R x.1 x.2)) =
          (Finset.univ.filter (fun p : Fin (4 * m) × Fin 8 ↦ boxplus C R p.1 p.2 = v)).card •
            walshChar a v := by
        rw [← Finset.sum_const]
        exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [hcon, nsmul_eq_mul, cellFiberCount_eq_card_filter]
    rw [hsplit, hfiber]
    simp_rw [hfib, ← Finset.mul_sum, sum_walshChar_eq_zero ha, mul_zero]
  have hSC_ne : ∀ a : Fin 5 → ZMod 2,
      ((Finset.univ.filter (fun c : Fin 5 ↦ a c = 1)).card = 3 ∨
        (Finset.univ.filter (fun c : Fin 5 ↦ a c = 1)).card = 4) → SC a ≠ 0 := by
    intro a hwt
    let S := Finset.univ.filter (fun c : Fin 5 ↦ a c = 1)
    let wt := S.card
    have hwt' : wt = 3 ∨ wt = 4 := hwt
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let emb : Fin S.card ↪ Fin 5 := ⟨fun r ↦ (eS r).1, fun r₁ r₂ h ↦ eS.injective (Subtype.ext h)⟩
    let H : Fin (4 * m) → Fin S.card → ZMod 2 := fun i r ↦ C i (emb r)
    have hH : IsStrengthOA 2 H :=
      hC.comp_col emb (by rw [Fintype.card_fin]; change 2 ≤ wt; omega)
    have hmod0 : (Finset.univ.filter (fun i : Fin (4 * m) ↦ (∑ r : Fin S.card, H i r) = 1)).card %
        4 = 0 := by
      refine (card_filter_colSum_mod_four hm_odd hH).1 ?_
      change wt % 4 = 0 ∨ wt % 4 = 3; omega
    have hdot : ∀ i : Fin (4 * m),
        (∑ c : Fin 5, a c * C i c) = ∑ r : Fin S.card, H i r := fun i ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun c ↦ a c = 1) (fun c ↦ a c * C i c)]
      have hz : (∑ c ∈ Finset.univ.filter (fun c : Fin 5 ↦ ¬ a c = 1), a c * C i c) = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          have hnc := (Finset.mem_filter.mp hc).2
          have haz : a c = 0 := by generalize a c = z at hnc ⊢; fin_cases z <;> [rfl; contradiction]
          simp [haz]
      rw [hz, add_zero, ← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 : a (eS r).1 = 1 := (Finset.mem_filter.mp (eS r).2).2
      simp only [H, h1, one_mul]; rfl
    let k1 := (Finset.univ.filter (fun i : Fin (4 * m) ↦ (∑ r : Fin S.card, H i r) = 1)).card
    let k0 := (Finset.univ.filter (fun i : Fin (4 * m) ↦ (∑ r : Fin S.card, H i r) = 0)).card
    have hk01 : k0 + k1 = 4 * m := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (4 * m))))
        (p := fun i ↦ (∑ r : Fin S.card, H i r) = 0)
      have hdec : ∀ u : ZMod 2, ¬ u = 0 ↔ u = 1 := by decide
      have hnot0 : Finset.univ.filter (fun i : Fin (4 * m) ↦ ¬ (∑ r : Fin S.card, H i r) = 0) =
          Finset.univ.filter (fun i : Fin (4 * m) ↦ (∑ r : Fin S.card, H i r) = 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hdec _
      simpa [k0, k1, hnot0] using hpart
    have hSC_val : SC a = (k0 : ℤ) - (k1 : ℤ) := by
      have hterm : ∀ i : Fin (4 * m), walshChar a (C i) =
          (if (∑ r : Fin S.card, H i r) = 0 then (1 : ℤ) else 0) -
          (if (∑ r : Fin S.card, H i r) = 1 then (1 : ℤ) else 0) := fun i ↦ by
        dsimp only [walshChar]; rw [hdot i]
        generalize (∑ r : Fin S.card, H i r) = u; fin_cases u <;> decide
      simp_rw [SC, hterm, Finset.sum_sub_distrib, Finset.sum_boole]; rfl
    obtain ⟨t, rfl⟩ := hm_odd
    intro hSC0
    omega
  have hSR_zero : ∀ a : Fin 5 → ZMod 2, a ≠ 0 → a ≠ 1 → SR a = 0 := fun a ha0 ha1 ↦ by
    let wt := (Finset.univ.filter (fun c : Fin 5 ↦ a c = 1)).card
    have hwt_le : wt ≤ 5 := by
      simpa [wt] using Finset.card_filter_le Finset.univ (fun c : Fin 5 ↦ a c = 1)
    have hwt_pos : 1 ≤ wt := by
      by_contra hlt
      have hw0 : wt = 0 := by omega
      apply ha0; ext c
      have hnot : c ∉ Finset.univ.filter (fun c' : Fin 5 ↦ a c' = 1) := by
        rw [Finset.card_eq_zero.mp hw0]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      generalize a c = z at hnot ⊢; fin_cases z <;> [rfl; contradiction]
    have hwt_lt5 : wt < 5 := by
      by_contra hlt
      have hw5 : wt = 5 := by omega
      apply ha1; ext c
      have hfil : Finset.univ.filter (fun c' : Fin 5 ↦ a c' = 1) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [wt] using hw5)
      have hmem : c ∈ Finset.univ.filter (fun c' : Fin 5 ↦ a c' = 1) := by rw [hfil]; simp
      exact (Finset.mem_filter.mp hmem).2
    rcases (by omega : wt = 1 ∨ wt = 2 ∨ wt = 3 ∨ wt = 4) with h1 | h2 | h3 | h4
    · exact sum_walshChar_oa_weight_one hR h1
    · exact sum_walshChar_oa_weight_two hR h2
    · exact mul_eq_zero.mp (hprod_zero a ha0) |>.resolve_left (hSC_ne a (Or.inl h3))
    · exact mul_eq_zero.mp (hprod_zero a ha0) |>.resolve_left (hSC_ne a (Or.inr h4))
  have hSR_bd : ∀ a : Fin 5 → ZMod 2, SR a ^ 2 ≤ 64 := fun a ↦ by
    have habs : -8 ≤ SR a ∧ SR a ≤ 8 := by
      have h1 : ∀ j : Fin 8, (-1 : ℤ) ≤ walshChar a (R j) ∧ walshChar a (R j) ≤ 1 := fun j ↦ by
        dsimp only [walshChar]; split_ifs <;> decide
      have hl : (-8 : ℤ) ≤ SR a := by
        calc (-8 : ℤ) = ∑ _ : Fin 8, (-1 : ℤ) := by simp
          _ ≤ ∑ j : Fin 8, walshChar a (R j) := Finset.sum_le_sum fun j _ ↦ (h1 j).1
      have hr : SR a ≤ 8 := by
        calc SR a = ∑ j : Fin 8, walshChar a (R j) := rfl
          _ ≤ ∑ _ : Fin 8, (1 : ℤ) := Finset.sum_le_sum fun j _ ↦ (h1 j).2
          _ = 8 := by simp
      exact ⟨hl, hr⟩
    nlinarith
  have hsum_ub : (∑ a : Fin 5 → ZMod 2, SR a ^ 2) ≤ 128 := by
    have hsplit : (∑ a : Fin 5 → ZMod 2, SR a ^ 2) = SR 0 ^ 2 + SR 1 ^ 2 := by
      have hrest : ∀ a : Fin 5 → ZMod 2, a ∉ ({0, 1} : Finset (Fin 5 → ZMod 2)) → SR a ^ 2 = 0 :=
        fun a ha ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
          rw [hSR_zero a ha.1 ha.2, sq, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ ({0, 1} : Finset (Fin 5 → ZMod 2)))
        fun a _ ha ↦ hrest a ha]
      rw [Finset.sum_pair (by decide : (0 : Fin 5 → ZMod 2) ≠ 1)]
    have h0 := hSR_bd 0; have h1 := hSR_bd 1
    linarith
  have hsum_lb : 256 ≤ ∑ a : Fin 5 → ZMod 2, SR a ^ 2 := by
    have hparseval : (∑ a : Fin 5 → ZMod 2, SR a ^ 2) =
        ∑ p : Fin 8 × Fin 8, if R p.1 = R p.2 then (32 : ℤ) else 0 := by
      have hsq (a : Fin 5 → ZMod 2) :
          SR a ^ 2 = ∑ p : Fin 8 × Fin 8, walshChar a (R p.1 + R p.2) := by
        rw [sq, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ ↦ (walshChar_add a (R j₁) (R j₂)).symm
      rw [Finset.sum_congr rfl fun a _ ↦ hsq a, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [sum_walshChar_dual]
      have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
      have heq : R p.1 + R p.2 = 0 ↔ R p.1 = R p.2 := by
        rw [funext_iff, funext_iff]
        refine forall_congr' fun c ↦ ?_
        rcases hz2 (R p.1 c) with h1 | h1 <;> rcases hz2 (R p.2 c) with h2 | h2 <;>
          simp [h1, h2, (by decide : (1 : ZMod 2) + 1 = 0)]
      simp [heq]
    have hdiag : (256 : ℤ) ≤ ∑ p : Fin 8 × Fin 8, if R p.1 = R p.2 then (32 : ℤ) else 0 := by
      let diag : Finset (Fin 8 × Fin 8) := Finset.univ.image fun j : Fin 8 ↦ (j, j)
      calc (256 : ℤ)
          = ∑ p ∈ diag, (if R p.1 = R p.2 then (32 : ℤ) else 0) := by
              rw [Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).1)]
              simp
        _ ≤ ∑ p : Fin 8 × Fin 8, if R p.1 = R p.2 then (32 : ℤ) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ diag)
                fun p _ _ ↦ by split_ifs <;> decide
    exact hparseval ▸ hdiag
  omega

/-- Concrete specialization of `not_existsAbelianRCFD_five_four_mul_eight` at `m = 3`: no abelian
$I_5(12, 8, 2, 2)$ exists (`main.tex` `line 1679`). -/
theorem not_existsAbelianRCFD_five_twelve_eight : ¬ ExistsAbelianRCFD 5 12 8 2 2 :=
  not_existsAbelianRCFD_five_four_mul_eight (by decide : Odd 3)

end Papers.arxiv_2207_02397
