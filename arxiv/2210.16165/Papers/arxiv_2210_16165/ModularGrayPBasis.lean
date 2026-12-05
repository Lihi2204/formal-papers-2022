module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manish K Gupta, "On Modular Gray Map", arXiv:2210.16165 (v1), https://arxiv.org/abs/2210.16165.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Papers.arxiv_2210_16165.IteratedModularGray
public import Papers.arxiv_2210_16165.PBasis

/-!
# Modular Gray Images of `2`-Bases and First-Order Reed-Muller Tower

This module formalizes the `2`-basis properties of the modular Gray map under standard Lean axioms:
1. **Reed-Muller `2`-basis tower (proof of Theorem 1)**: at each intermediate level `m < s`, the
   `s`-tuple `zmodFirstOrderRMTwoBasis s m` forms a `2`-basis of the image
   `Set.range (iteratedModularGrayCoord s m)` over `ZMod (2 ^ (s - m))`; applying `modularGray`
   maps `zmodFirstOrderRMTwoBasis s m` onto a permutation of `zmodFirstOrderRMTwoBasis s (m + 1)`;
   and at `m = s - 1`, the resulting binary image coincides with the canonical binary first-order
   Reed-Muller code `TauCeti.reedMullerCode (ZMod 2) 1 (s - 1)`.
2. **`2`-linear independence of modular Gray images of `pBasisMatrix` (Lemma 1)**: for `2 ≤ s`,
   applying the modular Gray map `η^s_g` to the rows of the `2`-basis matrix `B` associated with
   any standard-form generator matrix over `ZMod (2 ^ s)` yields `2`-linearly independent vectors
   over `ZMod (2 ^ (s - 1))`.

## Main declarations

* `Papers.arxiv_2210_16165.modularGrayCoord_two_pow_of_lt`,
  `Papers.arxiv_2210_16165.modularGrayCoord_two_pow_sub_two`,
  `Papers.arxiv_2210_16165.modularGrayCoord_two_pow_sub_one`,
  `Papers.arxiv_2210_16165.pLinearIndependent_modularGrayCoord_two_pow`: explicit `η^s_g` values
  on powers of `2` and their `2`-linear independence over `ZMod (2 ^ (s - 1))`.
* `Papers.arxiv_2210_16165.pLinearIndependent_modularGray_pBasisMatrix`,
  `Papers.arxiv_2210_16165.pLinearIndependent_modularGrayMatrix_pBasisMatrix`: `2`-linear
  independence over `ZMod (2 ^ (s - 1))` of the modular Gray images of the rows of `pBasisMatrix`.
* `Papers.arxiv_2210_16165.zmodFirstOrderRMTwoBasis`,
  `Papers.arxiv_2210_16165.pLinearSpan_zmodFirstOrderRMTwoBasis`,
  `Papers.arxiv_2210_16165.isPBasis_zmodFirstOrderRMTwoBasis`,
  `Papers.arxiv_2210_16165.exists_perm_modularGray_zmodFirstOrderRMTwoBasis`: first-order
  Reed-Muller `2`-basis at every intermediate ring `ZMod (2 ^ (s - m))` and its inductive
  preservation under `modularGray`.
* `Papers.arxiv_2210_16165.range_carletGrayCoord_eq_reedMullerCode`,
  `Papers.arxiv_2210_16165.range_modularGrayProductCoord_eq_reedMullerCode`: equality of the
  image of `carletGrayCoord 2 s` and `modularGrayProductCoord s` with
  `TauCeti.reedMullerCode (ZMod 2) 1 (s - 1)`.

## Source correspondence

All references are to `mgray.tex` (`arXiv:2210.16165v1`):
* Section 3, proof of Theorem 1 (lines 417–423) and Remark 1 (, lines 333–343):
  successive applications of `η^s_g` send the `2`-basis of the first-order Reed-Muller code over
  `ZMod (2 ^ (s - m))` to the `2`-basis over `ZMod (2 ^ (s - m - 1))`, terminating at the binary
  first-order Reed-Muller image of Carlet's generalized Gray map.
* Section 3, Lemma 1 (, lines 438–447): `2`-linear independence over
  `ZMod (2 ^ (s - 1))` of the `η^s_g`-images of the rows of the `2`-basis matrix `B` `(2)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_16165

open Function Matrix

/-! ### `η^s_g` on powers of `2` and `2`-linear independence -/

section TwoPowers

private lemma two_pow_zmod_eq_zero (m : ℕ) : (2 : ZMod (2 ^ m)) ^ m = 0 := by
  simpa using pow_char_zmod_pow_eq_zero 2 m

private lemma val_two_pow_zmod_of_lt {m q : ℕ} (hq : q < m) :
    ((2 : ZMod (2 ^ m)) ^ q).val = 2 ^ q := by
  have hlt : 2 ^ q < 2 ^ m := Nat.pow_lt_pow_right (by decide) hq
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.val_natCast_of_lt hlt : ((2 ^ q : ℕ) : ZMod (2 ^ m)).val = 2 ^ q)

/-- For `2 ≤ s` and `q < s - 2`, `(2 : ZMod (2 ^ s)) ^ q` lies in `modularGrayPart s 0` and maps
under `modularGrayCoord s` to `![2 ^ q, 2 ^ q]`. -/
theorem modularGrayCoord_two_pow_of_lt {s q : ℕ} (hs : 2 ≤ s) (hq : q < s - 2) :
    modularGrayCoord s ((2 : ZMod (2 ^ s)) ^ q) =
      ![(2 : ZMod (2 ^ (s - 1))) ^ q, (2 : ZMod (2 ^ (s - 1))) ^ q] := by
  have hlt_s2 : 2 ^ q < 2 ^ (s - 2) := Nat.pow_lt_pow_right (by decide) hq
  have hval : ((2 : ZMod (2 ^ s)) ^ q).val = 2 ^ q := val_two_pow_zmod_of_lt (by omega)
  have hmem : ((2 : ZMod (2 ^ s)) ^ q) ∈ modularGrayPart s 0 := by
    rw [mem_modularGrayPart_zero, hval]; exact hlt_s2
  rw [modularGrayCoord_of_mem_zero hmem, hval, Nat.cast_pow, Nat.cast_ofNat]

/-- For `2 ≤ s`, `(2 : ZMod (2 ^ s)) ^ (s - 2)` lies in `modularGrayPart s 1` and maps under
`modularGrayCoord s` to `![0, 2 ^ (s - 2)]`. -/
theorem modularGrayCoord_two_pow_sub_two {s : ℕ} (hs : 2 ≤ s) :
    modularGrayCoord s ((2 : ZMod (2 ^ s)) ^ (s - 2)) =
      ![0, (2 : ZMod (2 ^ (s - 1))) ^ (s - 2)] := by
  have hlt_s1 : 2 ^ (s - 2) < 2 ^ (s - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hval : ((2 : ZMod (2 ^ s)) ^ (s - 2)).val = 2 ^ (s - 2) := val_two_pow_zmod_of_lt (by omega)
  have hmem : ((2 : ZMod (2 ^ s)) ^ (s - 2)) ∈ modularGrayPart s 1 := by
    rw [mem_modularGrayPart_one, hval]; exact ⟨le_rfl, hlt_s1⟩
  rw [modularGrayCoord_of_mem_one hmem, hval, Nat.cast_pow, Nat.cast_ofNat, sub_self]

/-- For `2 ≤ s`, `(2 : ZMod (2 ^ s)) ^ (s - 1)` lies in `modularGrayPart s 2` and maps under
`modularGrayCoord s` to `![2 ^ (s - 2), 2 ^ (s - 2)]`. -/
theorem modularGrayCoord_two_pow_sub_one {s : ℕ} (hs : 2 ≤ s) :
    modularGrayCoord s ((2 : ZMod (2 ^ s)) ^ (s - 1)) =
      ![(2 : ZMod (2 ^ (s - 1))) ^ (s - 2), (2 : ZMod (2 ^ (s - 1))) ^ (s - 2)] := by
  have hpos_s2 : 0 < 2 ^ (s - 2) := pow_pos (by decide) _
  have hval : ((2 : ZMod (2 ^ s)) ^ (s - 1)).val = 2 ^ (s - 1) := val_two_pow_zmod_of_lt (by omega)
  have hmem : ((2 : ZMod (2 ^ s)) ^ (s - 1)) ∈ modularGrayPart s 2 := by
    rw [mem_modularGrayPart_two, hval]; exact ⟨le_rfl, by omega⟩
  have hpow : (2 : ZMod (2 ^ (s - 1))) ^ (s - 1) = 0 := two_pow_zmod_eq_zero (s - 1)
  have h2q : (2 : ZMod (2 ^ (s - 1))) * (2 : ZMod (2 ^ (s - 1))) ^ (s - 2) = 0 := by
    rw [← pow_succ', show s - 2 + 1 = s - 1 by omega, hpow]
  have hneg : -((2 : ZMod (2 ^ (s - 1))) ^ (s - 2)) = (2 : ZMod (2 ^ (s - 1))) ^ (s - 2) := by
    linear_combination -h2q
  rw [modularGrayCoord_of_mem_two hmem, hval, Nat.cast_pow, Nat.cast_ofNat, hpow, zero_sub, hneg]

private lemma zmod2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

private lemma nsmul_two_pow_sub_two_eq_zero {s : ℕ} (hs : 2 ≤ s) {c : ZMod 2}
    (hc : c.val • ((2 : ZMod (2 ^ (s - 1))) ^ (s - 2)) = 0) : c = 0 := by
  rcases zmod2_cases c with rfl | rfl
  · rfl
  · simp only [ZMod.val_one, one_smul] at hc
    have hpos : 0 < 2 ^ (s - 2) := pow_pos (by decide) _
    have hval := congrArg ZMod.val hc
    rw [val_two_pow_zmod_of_lt (by omega), ZMod.val_zero] at hval
    omega

/-- For `2 ≤ s` and `i : Fin s`, the `s - i.val` pairs
`modularGrayCoord s ((2 : ZMod (2 ^ s)) ^ (i.val + m.val))` (`m : Fin (s - i.val)`) are `2`-linearly
independent in `Fin 2 → ZMod (2 ^ (s - 1))`. -/
theorem pLinearIndependent_modularGrayCoord_two_pow {s : ℕ} (hs : 2 ≤ s) (i : Fin s) :
    PLinearIndependent 2
      (fun m : Fin (s - i.val) ↦
        modularGrayCoord s ((2 : ZMod (2 ^ s)) ^ (i.val + m.val))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [pLinearIndependent_iff]
  intro l hl
  have h0 := congrFun hl 0
  have h1 := congrFun hl 1
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h0 h1
  by_cases hi : i.val = s - 1
  · ext m
    have hm0 : m.val = 0 := by have := m.isLt; omega
    have hsum : (∑ x : Fin (s - i.val),
        (l x).val • modularGrayCoord s ((2 : ZMod (2 ^ s)) ^ (i.val + x.val)) 0) =
        (l m).val • (2 : ZMod (2 ^ (s - 1))) ^ (s - 2) := by
      rw [Finset.sum_eq_single m]
      · have hq : i.val + m.val = s - 1 := by omega
        rw [hq, modularGrayCoord_two_pow_sub_one hs]; rfl
      · intro x _ hx; exact absurd (Fin.ext (by have := x.isLt; omega)) hx
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [hsum] at h0
    exact nsmul_two_pow_sub_two_eq_zero hs h0
  · have hi_lt : i.val < s - 1 := by have := i.isLt; omega
    let m₀ : Fin (s - i.val) := ⟨s - 2 - i.val, by omega⟩
    let m₁ : Fin (s - i.val) := ⟨s - 1 - i.val, by omega⟩
    let d : Fin (s - 1) → ZMod 2 := fun j ↦
      if hj1 : j.val < i.val then 0
      else if hj2 : j.val < s - 2 then l ⟨j.val - i.val, by omega⟩
      else l m₁
    have hd_sum : ((∑ j : Fin (s - 1), (d j).val * 2 ^ j.val : ℕ) : ZMod (2 ^ (s - 1))) = 0 := by
      rw [← h0, Nat.cast_sum]
      have hsplit_d :
          (∑ j : Fin (s - 1), (((d j).val * 2 ^ j.val : ℕ) : ZMod (2 ^ (s - 1)))) =
            ∑ m : Fin (s - i.val),
              (l m).val • modularGrayCoord s ((2 : ZMod (2 ^ s)) ^ (i.val + m.val)) 0 := by
        let φ : Fin (s - i.val) → Option (Fin (s - 1)) := fun m ↦
          if hm_lt : i.val + m.val < s - 2 then some ⟨i.val + m.val, by omega⟩
          else if i.val + m.val = s - 2 then none
          else some ⟨s - 2, by omega⟩
        trans ∑ m : Fin (s - i.val),
          match φ m with
          | none => 0
          | some j => (((d j).val * 2 ^ j.val : ℕ) : ZMod (2 ^ (s - 1)))
        · symm
          have hleft :
              (∑ m ∈ Finset.univ.filter (fun m : Fin (s - i.val) ↦ m ≠ m₀),
                match φ m with
                | none => (0 : ZMod (2 ^ (s - 1)))
                | some j => (((d j).val * 2 ^ j.val : ℕ) : ZMod (2 ^ (s - 1)))) =
              ∑ m : Fin (s - i.val),
                match φ m with
                | none => 0
                | some j => (((d j).val * 2 ^ j.val : ℕ) : ZMod (2 ^ (s - 1))) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hm
            subst hm; dsimp only [φ, m₀]
            have heq : i.val + (s - 2 - i.val) = s - 2 := by omega
            simp only [heq, lt_irrefl, ↓reduceDIte, ↓reduceIte]
          have hright :
              (∑ j ∈ Finset.univ.filter (fun j : Fin (s - 1) ↦ i.val ≤ j.val),
                (((d j).val * 2 ^ j.val : ℕ) : ZMod (2 ^ (s - 1)))) =
              ∑ j : Fin (s - 1), (((d j).val * 2 ^ j.val : ℕ) : ZMod (2 ^ (s - 1))) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
            simp [d, hj]
          rw [← hleft, ← hright]
          refine Finset.sum_bij
            (fun m _ ↦ if hm_lt : i.val + m.val < s - 2 then ⟨i.val + m.val, by omega⟩
              else ⟨s - 2, by omega⟩)
            (fun m _ ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hm_lt : i.val + m.val < s - 2 <;>
                simp only [hm_lt, ↓reduceDIte] <;> omega)
            (fun m₁' hm₁' m₂' hm₂' heq ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁' hm₂'
              have hne1 : i.val + m₁'.val ≠ s - 2 := fun h ↦ hm₁' (Fin.ext (by dsimp [m₀]; omega))
              have hne2 : i.val + m₂'.val ≠ s - 2 := fun h ↦ hm₂' (Fin.ext (by dsimp [m₀]; omega))
              by_cases h1 : i.val + m₁'.val < s - 2 <;> by_cases h2 : i.val + m₂'.val < s - 2 <;>
                simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq <;>
                (ext; have := m₁'.isLt; have := m₂'.isLt; omega))
            (fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              by_cases hj_lt : j.val < s - 2
              · refine ⟨⟨j.val - i.val, by omega⟩, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  intro h; have := congrArg Fin.val h; dsimp [m₀] at this; omega
                · have hlt' : i.val + (j.val - i.val) < s - 2 := by omega
                  simp only [hlt', ↓reduceDIte]; ext; dsimp; omega
              · refine ⟨m₁, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  intro h; have := congrArg Fin.val h; dsimp [m₀, m₁] at this; omega
                · have hnot' : ¬ (i.val + m₁.val < s - 2) := by dsimp [m₁]; omega
                  simp only [hnot', ↓reduceDIte]; ext; dsimp; have := j.isLt; omega)
            (fun m hm ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              have hm_ne : i.val + m.val ≠ s - 2 := fun h ↦ hm (Fin.ext (by dsimp [m₀]; omega))
              by_cases h1 : i.val + m.val < s - 2
              · simp only [φ, h1, ↓reduceDIte]
              · simp only [φ, h1, hm_ne, ↓reduceDIte, ↓reduceIte])
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hm_lt : i.val + m.val < s - 2
          · simp only [φ, hm_lt, ↓reduceDIte]
            rw [modularGrayCoord_two_pow_of_lt hs hm_lt]
            simp only [d, show ¬ (i.val + m.val < i.val) by omega, hm_lt, ↓reduceDIte,
              Nat.add_sub_cancel_left, Matrix.cons_val_zero, Nat.cast_mul, Nat.cast_pow,
              Nat.cast_ofNat, nsmul_eq_mul]
          · by_cases hm_eq : i.val + m.val = s - 2
            · simp only [φ, hm_eq, lt_irrefl, ↓reduceDIte, ↓reduceIte]
              rw [modularGrayCoord_two_pow_sub_two hs]; simp
            · have hm_top : i.val + m.val = s - 1 := by have := m.isLt; omega
              have hm_m1 : m = m₁ := Fin.ext (by dsimp [m₁]; omega)
              simp only [φ, hm_lt, hm_eq, ↓reduceDIte, ↓reduceIte]
              rw [hm_top, modularGrayCoord_two_pow_sub_one hs, hm_m1]
              simp only [d, show ¬ (s - 2 < i.val) by omega, lt_irrefl, ↓reduceDIte,
                Matrix.cons_val_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, nsmul_eq_mul]
      rw [hsplit_d]
    have hd0 : ∀ j : Fin (s - 1), d j = 0 := fun j ↦ by
      have h := padicDigit_eq_of_natCast_sum_eq (p := 2) (s := s - 1) (u := 0) hd_sum j
      simpa using h.symm
    have hl_ne_m0 : ∀ m : Fin (s - i.val), m ≠ m₀ → l m = 0 := fun m hm ↦ by
      have hm_ne : i.val + m.val ≠ s - 2 := fun h ↦ hm (Fin.ext (by dsimp [m₀]; omega))
      by_cases hm_lt : i.val + m.val < s - 2
      · have hj := hd0 ⟨i.val + m.val, by omega⟩
        simpa [d, show ¬ (i.val + m.val < i.val) by omega, hm_lt] using hj
      · have hm_m1 : m = m₁ := Fin.ext (by dsimp [m₁]; have := m.isLt; omega)
        have hj := hd0 ⟨s - 2, by omega⟩
        rw [hm_m1]
        simpa [d, show ¬ (s - 2 < i.val) by omega] using hj
    have hl_m0 : l m₀ = 0 := by
      rw [Finset.sum_eq_single m₀
        (fun m _ hm ↦ by rw [hl_ne_m0 m hm, ZMod.val_zero, zero_smul])
        (fun hm ↦ absurd (Finset.mem_univ m₀) hm)] at h1
      have hq : i.val + m₀.val = s - 2 := by dsimp [m₀]; omega
      rw [hq, modularGrayCoord_two_pow_sub_two hs] at h1
      exact nsmul_two_pow_sub_two_eq_zero hs h1
    ext m
    by_cases hm : m = m₀
    · rw [hm, hl_m0]; rfl
    · rw [hl_ne_m0 m hm]; rfl

end TwoPowers

/-! ### `2`-linear independence of `η^s_g`-images of the rows of `pBasisMatrix` -/

section PBasisImageIndependence

/-- For `2 ≤ s`, the modular Gray images under `modularGray s` of the rows of `pBasisMatrix 2 s k A`
(ordered by `pBasisRowEquivFin s k`) are `2`-linearly independent over `ZMod (2 ^ (s - 1))`. -/
theorem pLinearIndependent_modularGray_pBasisMatrix {s : ℕ} (hs : 2 ≤ s) (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (2 ^ s))) :
    PLinearIndependent 2
      ((modularGray s ∘ (pBasisMatrix 2 s k A).row) ∘ (pBasisRowEquivFin s k).symm) := by
  let e := pBasisRowEquivFin s k
  let B := pBasisMatrix 2 s k A
  rw [pLinearIndependent_iff]
  intro l hl
  have hl' : ∑ u : PBasisRow s k, (l (e u)).val • modularGray s (B.row u) = 0 := by
    have hcomp := e.sum_comp
      (fun idx ↦ (l idx).val • ((modularGray s ∘ B.row) (e.symm idx)))
    simpa [Function.comp_apply] using hcomp.trans hl
  have hblock : ∀ n : ℕ, ∀ (i : Fin s), i.val = n →
      ∀ (m : Fin (s - i.val)) (r : Fin (k i.castSucc)), l (e ⟨i, m, r⟩) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi m₀ r
      have hdiag :
          (∑ m : Fin (s - i.val),
              (l (e ⟨i, m, r⟩)).val •
                modularGrayCoord s ((2 : ZMod (2 ^ s)) ^ (i.val + m.val))) = 0 := by
        ext b
        have heval := congrFun hl' (⟨i.castSucc, r⟩, b)
        rw [Pi.zero_apply, Finset.sum_apply, Fintype.sum_sigma] at heval
        simp only [Pi.smul_apply, modularGray_apply] at heval
        have houter :
            (∑ i' : Fin s, ∑ mr : Fin (s - i'.val) × Fin (k i'.castSucc),
                (l (e ⟨i', mr⟩)).val •
                  modularGrayCoord s (B.row ⟨i', mr⟩ ⟨i.castSucc, r⟩) b) =
              ∑ m : Fin (s - i.val),
                (l (e ⟨i, m, r⟩)).val •
                  modularGrayCoord s ((2 : ZMod (2 ^ s)) ^ (i.val + m.val)) b := by
          rw [Finset.sum_eq_single i]
          · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single r]
            · refine Finset.sum_congr rfl fun m _ ↦ ?_
              congr 2
              rw [pBasisMatrix_row, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
                standardFormMatrix_apply_castSucc]
              simp only [↓reduceIte, Nat.cast_ofNat, ← pow_add, add_comm]
            · intro r' _ hr'
              refine Finset.sum_eq_zero fun m _ ↦ ?_
              have hB0 : B.row ⟨i, m, r'⟩ ⟨i.castSucc, r⟩ = 0 := by
                rw [pBasisMatrix_row, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
                  standardFormMatrix_apply_castSucc]
                simp only [hr', ↓reduceIte, mul_zero]
              rw [hB0, modularGrayCoord_zero, Pi.zero_apply, smul_zero]
            · intro hr; exact absurd (Finset.mem_univ r) hr
          · intro i' _ hi'
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi') with hlt | hgt
            · refine Finset.sum_eq_zero fun ⟨m', r'⟩ _ ↦ ?_
              rw [ih i'.val (hi ▸ hlt) i' rfl m' r', ZMod.val_zero, zero_smul]
            · refine Finset.sum_eq_zero fun ⟨m', r'⟩ _ ↦ ?_
              have hB0 : B.row ⟨i', m', r'⟩ ⟨i.castSucc, r⟩ = 0 := by
                rw [pBasisMatrix_row, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
                  standardFormMatrix_apply_of_gt 2 s k A (by simpa using hgt), mul_zero]
              rw [hB0, modularGrayCoord_zero, Pi.zero_apply, smul_zero]
          · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, Pi.zero_apply]
        exact houter.symm.trans heval
      exact congrFun
        ((pLinearIndependent_iff 2 _).mp (pLinearIndependent_modularGrayCoord_two_pow hs i) _ hdiag)
        m₀
  ext idx
  rcases he : e.symm idx with ⟨i, m, r⟩
  have hidx : idx = e ⟨i, m, r⟩ := (Equiv.symm_apply_eq e).mp he
  rw [hidx]
  exact hblock i.val i rfl m r

/-- Reindexing the rows of `pBasisMatrix 2 s k A` by `pBasisRowEquivFin s k` and the columns by
`finSigmaFinEquiv`, the rows of `modularGrayMatrix s` (`2 ≤ s`) are `2`-linearly independent over
`ZMod (2 ^ (s - 1))`. -/
theorem pLinearIndependent_modularGrayMatrix_pBasisMatrix {s : ℕ} (hs : 2 ≤ s)
    (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (2 ^ s))) :
    PLinearIndependent 2
      (modularGrayMatrix s
        ((pBasisMatrix 2 s k A).submatrix
          (pBasisRowEquivFin s k).symm finSigmaFinEquiv.symm)).row := by
  rw [pLinearIndependent_iff]
  intro l hl
  refine (pLinearIndependent_iff 2 _).mp (pLinearIndependent_modularGray_pBasisMatrix hs k A) l ?_
  ext ⟨col, b⟩
  let j : Fin (∑ j, k j) := finSigmaFinEquiv col
  let idx2 : Fin (2 * ∑ j, k j) := (splitDoubleFinEquiv (∑ j, k j)).symm (j, b)
  have heval := congrFun hl idx2
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, row_modularGrayMatrix,
    modularGrayFin_def, Function.comp_apply, idx2, Equiv.apply_symm_apply, modularGray_apply,
    Matrix.row_apply, Matrix.submatrix_apply, j, Equiv.symm_apply_apply] at heval
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Function.comp_apply,
    modularGray_apply, Matrix.row_apply]
  exact heval

end PBasisImageIndependence

/-! ### First-order Reed-Muller `2`-basis tower -/

section ReedMullerTower

/-- The `s`-element `2`-basis tuple for the first-order Reed-Muller code of length `2 ^ m` over
`ZMod (2 ^ (s - m))` (`m < s`), consisting of the `s - m` constant powers `2 ^ j` (`0 ≤ j < s - m`)
followed by the `m` coordinate vectors `2 ^ (s - m - 1) * b_r` (`0 ≤ r < m`). -/
def zmodFirstOrderRMTwoBasis (s m : ℕ) (idx : Fin s) :
    (Fin m → Fin 2) → ZMod (2 ^ (s - m)) :=
  if h : idx.val < s - m then
    fun _ ↦ (2 : ZMod (2 ^ (s - m))) ^ idx.val
  else
    fun b ↦
      (2 : ZMod (2 ^ (s - m))) ^ (s - m - 1) *
        ((b ⟨idx.val - (s - m), by omega⟩).val : ZMod (2 ^ (s - m)))

/-- Unfolds `zmodFirstOrderRMTwoBasis s m idx`. -/
theorem zmodFirstOrderRMTwoBasis_def (s m : ℕ) (idx : Fin s) :
    zmodFirstOrderRMTwoBasis s m idx =
      if h : idx.val < s - m then
        fun _ ↦ (2 : ZMod (2 ^ (s - m))) ^ idx.val
      else
        fun b ↦
          (2 : ZMod (2 ^ (s - m))) ^ (s - m - 1) *
            ((b ⟨idx.val - (s - m), by omega⟩).val : ZMod (2 ^ (s - m))) := (rfl)

/-- Constant-power branch of `zmodFirstOrderRMTwoBasis` when `idx.val < s - m`. -/
theorem zmodFirstOrderRMTwoBasis_of_lt {s m : ℕ} {idx : Fin s} (h : idx.val < s - m) :
    zmodFirstOrderRMTwoBasis s m idx = fun _ ↦ (2 : ZMod (2 ^ (s - m))) ^ idx.val := by
  simp only [zmodFirstOrderRMTwoBasis_def, h, ↓reduceDIte]

/-- Coordinate-monomial branch of `zmodFirstOrderRMTwoBasis` when `s - m ≤ idx.val`. -/
theorem zmodFirstOrderRMTwoBasis_of_le {s m : ℕ} {idx : Fin s} (h : s - m ≤ idx.val) :
    zmodFirstOrderRMTwoBasis s m idx =
      fun b ↦
        (2 : ZMod (2 ^ (s - m))) ^ (s - m - 1) *
          ((b ⟨idx.val - (s - m), by omega⟩).val : ZMod (2 ^ (s - m))) := by
  have hnot : ¬ idx.val < s - m := Nat.not_lt.mpr h
  simp only [zmodFirstOrderRMTwoBasis_def, hnot, ↓reduceDIte]

private def rmDigitPerm {s m : ℕ} (hm : m < s) : Fin s ≃ Fin s where
  toFun j :=
    if j.val < s - m - 1 then ⟨j.val, j.isLt⟩
    else if h2 : j.val < s - 1 then ⟨j.val + 1, by omega⟩
    else ⟨s - m - 1, by omega⟩
  invFun idx :=
    if idx.val < s - m - 1 then ⟨idx.val, idx.isLt⟩
    else if idx.val = s - m - 1 then ⟨s - 1, by omega⟩
    else ⟨idx.val - 1, by omega⟩
  left_inv j := by
    ext; dsimp only
    by_cases h1 : j.val < s - m - 1
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j.val < s - 1
      · have h3 : ¬ (j.val + 1 < s - m - 1) := by omega
        have h4 : j.val + 1 ≠ s - m - 1 := by omega
        simp only [h2, h3, h4, ↓reduceDIte, ↓reduceIte]; omega
      · simp only [h2, lt_irrefl, ↓reduceDIte, ↓reduceIte]
        have := j.isLt; omega
  right_inv idx := by
    ext; dsimp only
    by_cases h1 : idx.val < s - m - 1
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : idx.val = s - m - 1
      · have h3 : ¬ (s - 1 < s - m - 1) := by omega
        simp only [h2, h3, lt_irrefl, ↓reduceIte, ↓reduceDIte]
      · have h3 : ¬ (idx.val - 1 < s - m - 1) := by omega
        have h4 : idx.val - 1 < s - 1 := by have := idx.isLt; omega
        simp only [h2, h3, h4, ↓reduceIte, ↓reduceDIte]; omega

private lemma eval_zmodFirstOrderRMTwoBasis_eq_iteratedModularGrayCoord {s m : ℕ} (hm : m < s)
    (l : Fin s → ZMod 2) :
    (∑ idx : Fin s, (l idx).val • zmodFirstOrderRMTwoBasis s m idx) =
      iteratedModularGrayCoord s m
        ((∑ j : Fin s, (l (rmDigitPerm hm j)).val * 2 ^ j.val : ℕ) : ZMod (2 ^ s)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set d : Fin s → ZMod 2 := fun j ↦ l (rmDigitPerm hm j)
  set u : ZMod (2 ^ s) := ((∑ j : Fin s, (d j).val * 2 ^ j.val : ℕ) : ZMod (2 ^ s))
  have hdig : ∀ j : Fin s, padicDigit 2 s u j.val = d j := padicDigit_eq_of_natCast_sum_eq rfl
  ext b
  have hw_val := sum_fin_padicDigit_val_mul_pow
    (p := 2) (s := s - m) (iteratedModularGrayCoord s m u b)
  have hcast_rhs :
      iteratedModularGrayCoord s m u b =
        ((∑ j : Fin (s - m),
            (padicDigit 2 (s - m) (iteratedModularGrayCoord s m u b) j.val).val *
              2 ^ j.val : ℕ) : ZMod (2 ^ (s - m))) := by
    rw [hw_val, ZMod.natCast_zmod_val]
  rw [hcast_rhs]
  obtain ⟨k, hk⟩ : ∃ k, s - m = k + 1 := ⟨s - m - 1, by omega⟩
  have htop := padicDigit_iteratedModularGrayCoord_top (s := s) (k := m) (by omega) u b
  have htop_mod :
      ((padicDigit 2 (s - m) (iteratedModularGrayCoord s m u b) (s - m - 1)).val :
          ZMod (2 ^ (s - m))) * (2 : ZMod (2 ^ (s - m))) ^ (s - m - 1) =
        ((padicDigit 2 s u (s - 1)).val : ZMod (2 ^ (s - m))) *
          (2 : ZMod (2 ^ (s - m))) ^ (s - m - 1) +
        ∑ r : Fin m,
          ((padicDigit 2 s u (s - m - 1 + r.val)).val : ZMod (2 ^ (s - m))) *
            ((2 : ZMod (2 ^ (s - m))) ^ (s - m - 1) *
              ((b r).val : ZMod (2 ^ (s - m)))) := by
    set topZ2 : ZMod 2 := padicDigit 2 s u (s - 1) +
      ∑ r : Fin m, padicDigit 2 s u (s - m - 1 + r.val) * ((b r).val : ZMod 2)
    set topNat : ℕ := (padicDigit 2 s u (s - 1)).val +
      ∑ r : Fin m, (padicDigit 2 s u (s - m - 1 + r.val)).val * (b r).val
    have hmod2 : topZ2.val = topNat % 2 := by
      have hcast2 : (topNat : ZMod 2) = topZ2 := by
        dsimp [topNat, topZ2]; push_cast; simp only [ZMod.natCast_zmod_val]
      rw [← hcast2, ZMod.val_natCast]
    have h2kill : (2 : ZMod (2 ^ (s - m))) * (2 : ZMod (2 ^ (s - m))) ^ (s - m - 1) = 0 := by
      rw [← pow_succ', show s - m - 1 + 1 = s - m by omega, two_pow_zmod_eq_zero]
    have hdiv : topNat = topNat % 2 + 2 * (topNat / 2) := (Nat.mod_add_div topNat 2).symm
    change ((padicDigit 2 (s - m) (iteratedModularGrayCoord s m u b) (s - m - 1)).val :
        ZMod (2 ^ (s - m))) * _ = _
    have htop' : padicDigit 2 (s - m) (iteratedModularGrayCoord s m u b) (s - m - 1) = topZ2 := htop
    rw [htop', hmod2]
    have h1 : ((topNat : ℕ) : ZMod (2 ^ (s - m))) * (2 : ZMod (2 ^ (s - m))) ^ (s - m - 1) =
        ((topNat % 2 : ℕ) : ZMod (2 ^ (s - m))) * (2 : ZMod (2 ^ (s - m))) ^ (s - m - 1) := by
      conv_lhs => rw [hdiv]
      push_cast; linear_combination ((topNat / 2 : ℕ) : ZMod (2 ^ (s - m))) * h2kill
    rw [← h1]; dsimp [topNat]; push_cast; rw [add_mul, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  let eSM : Fin (k + 1) ≃ Fin (s - m) := finCongr hk.symm
  rw [Nat.cast_sum, ← eSM.sum_comp (fun j : Fin (s - m) ↦
    (((padicDigit 2 (s - m) (iteratedModularGrayCoord s m u b) j.val).val *
      2 ^ j.val : ℕ) : ZMod (2 ^ (s - m)))), Fin.sum_univ_castSucc]
  have hlast_val : (eSM (Fin.last k)).val = s - m - 1 := by change k = s - m - 1; omega
  have hlower :
      (∑ j : Fin k,
          (((padicDigit 2 (s - m) (iteratedModularGrayCoord s m u b)
              (eSM j.castSucc).val).val *
            2 ^ (eSM j.castSucc).val : ℕ) : ZMod (2 ^ (s - m)))) =
        ∑ j : Fin k,
          ((l ⟨j.val, by omega⟩).val : ZMod (2 ^ (s - m))) *
            (2 : ZMod (2 ^ (s - m))) ^ j.val := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_val : (eSM j.castSucc).val = j.val := rfl
    rw [hj_val,
      padicDigit_iteratedModularGrayCoord_of_lt (by omega) u b (by omega : j.val < s - m - 1),
      hdig ⟨j.val, by omega⟩]
    have hj_lt : j.val < s - m - 1 := by omega
    simp only [d, rmDigitPerm, Equiv.coe_fn_mk, hj_lt, ↓reduceIte]; push_cast; rfl
  rw [hlower, hlast_val]; push_cast; rw [htop_mod]
  have hu_top : padicDigit 2 s u (s - 1) = l ⟨s - m - 1, by omega⟩ := by
    simpa [d, rmDigitPerm, show ¬ (s - 1 < s - m - 1) by omega] using hdig ⟨s - 1, by omega⟩
  have hu_mid (r : Fin m) :
      padicDigit 2 s u (s - m - 1 + r.val) = l ⟨s - m + r.val, by omega⟩ := by
    have h := hdig ⟨s - m - 1 + r.val, by omega⟩
    have hnot1 : ¬ (s - m - 1 + r.val < s - m - 1) := by omega
    have hlt2 : s - m - 1 + r.val < s - 1 := by omega
    simp only [d, rmDigitPerm, Equiv.coe_fn_mk, hnot1, hlt2, ↓reduceIte, ↓reduceDIte] at h
    simpa [show s - m - 1 + r.val + 1 = s - m + r.val by omega] using h
  rw [hu_top]
  let eSplit : Fin (k + 1) ⊕ Fin m ≃ Fin s :=
    finSumFinEquiv.trans (finCongr (by omega : (k + 1) + m = s))
  rw [Finset.sum_apply, ← eSplit.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_castSucc, add_assoc]
  simp only [Pi.smul_apply, nsmul_eq_mul, eSplit, Equiv.trans_apply, finCongr_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_eq : Fin.cast (by omega : (k + 1) + m = s) (Fin.castAdd m j.castSucc) =
        ⟨j.val, by omega⟩ := by ext; simp
    rw [hj_eq, zmodFirstOrderRMTwoBasis_of_lt (by dsimp; omega)]
  · congr 1
    · have hk_eq : Fin.cast (by omega : (k + 1) + m = s) (Fin.castAdd m (Fin.last k)) =
          ⟨s - m - 1, by omega⟩ := by ext; simp; omega
      rw [hk_eq, zmodFirstOrderRMTwoBasis_of_lt (by dsimp; omega)]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr_eq : Fin.cast (by omega : (k + 1) + m = s) (Fin.natAdd (k + 1) r) =
          ⟨s - m + r.val, by omega⟩ := by ext; simp; omega
      rw [hr_eq, hu_mid r, zmodFirstOrderRMTwoBasis_of_le (by dsimp; omega)]
      simp only [Nat.add_sub_cancel_left]

/-- For `m < s`, the `2`-linear span of `zmodFirstOrderRMTwoBasis s m` equals
`Set.range (iteratedModularGrayCoord s m)`. -/
theorem pLinearSpan_zmodFirstOrderRMTwoBasis {s m : ℕ} (hm : m < s) :
    pLinearSpan 2 (zmodFirstOrderRMTwoBasis s m) = Set.range (iteratedModularGrayCoord s m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ext w
  rw [mem_pLinearSpan_iff, Set.mem_range]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨_, (eval_zmodFirstOrderRMTwoBasis_eq_iteratedModularGrayCoord hm l).symm⟩
  · rintro ⟨u, rfl⟩
    let l : Fin s → ZMod 2 := fun idx ↦ padicDigit 2 s u ((rmDigitPerm hm).symm idx).val
    refine ⟨l, ?_⟩
    rw [eval_zmodFirstOrderRMTwoBasis_eq_iteratedModularGrayCoord hm l]
    congr 1
    have hperm : ∀ j : Fin s, l (rmDigitPerm hm j) = padicDigit 2 s u j.val := fun j ↦ by
      simp [l]
    simp only [hperm, sum_fin_padicDigit_val_mul_pow, ZMod.natCast_zmod_val]

/-- At every intermediate ring `ZMod (2 ^ (s - m))` (`m < s`), `zmodFirstOrderRMTwoBasis s m` is a
`2`-basis of `Set.range (iteratedModularGrayCoord s m)`. -/
theorem isPBasis_zmodFirstOrderRMTwoBasis {s m : ℕ} (hm : m < s) :
    IsPBasis 2 (Set.range (iteratedModularGrayCoord s m)) (zmodFirstOrderRMTwoBasis s m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isPBasis_def]
  refine ⟨?_, pLinearSpan_zmodFirstOrderRMTwoBasis hm, ?_⟩
  · intro idx
    by_cases hlt : idx.val + 1 < s - m
    · rw [mem_pLinearSpan_iff]
      refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_⟩
      rw [Fintype.sum_eq_single ⟨0, by omega⟩
        (fun j hj ↦ by simp [Pi.single_eq_of_ne hj, ZMod.val_zero]),
        Pi.single_eq_same, ZMod.val_one, one_smul]
      ext b
      rw [Pi.smul_apply, zmodFirstOrderRMTwoBasis_of_lt (by omega : idx.val < s - m),
        zmodFirstOrderRMTwoBasis_of_lt (by dsimp; omega)]
      simp only [nsmul_eq_mul, Nat.cast_ofNat, add_zero, pow_succ']
    · have hkill : (2 : ℕ) • zmodFirstOrderRMTwoBasis s m idx = 0 := by
        ext b
        by_cases h1 : idx.val < s - m
        · rw [Pi.smul_apply, Pi.zero_apply, zmodFirstOrderRMTwoBasis_of_lt h1]
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          rw [← pow_succ', show idx.val + 1 = s - m by omega, two_pow_zmod_eq_zero]
        · rw [Pi.smul_apply, Pi.zero_apply,
            zmodFirstOrderRMTwoBasis_of_le (Nat.not_lt.mp h1)]
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          have h2pow0 : (2 : ZMod (2 ^ (s - m))) * (2 : ZMod (2 ^ (s - m))) ^ (s - m - 1) = 0 := by
            rw [← pow_succ', show s - m - 1 + 1 = s - m by omega, two_pow_zmod_eq_zero]
          rw [← mul_assoc, h2pow0, zero_mul]
      rw [hkill]
      exact zero_mem_pLinearSpan 2 _
  · rw [pLinearIndependent_iff]
    intro l hl
    rw [eval_zmodFirstOrderRMTwoBasis_eq_iteratedModularGrayCoord hm l,
      ← iteratedModularGrayCoord_zero_right s m] at hl
    have hu0 : ((∑ j : Fin s, (l (rmDigitPerm hm j)).val * 2 ^ j.val : ℕ) : ZMod (2 ^ s)) = 0 :=
      iteratedModularGrayCoord_injective (by omega) hl
    have hd0 : ∀ j : Fin s, l (rmDigitPerm hm j) = 0 := fun j ↦ by
      have h := padicDigit_eq_of_natCast_sum_eq (p := 2) (s := s) (u := 0) hu0 j
      simpa using h.symm
    ext idx
    simpa using hd0 ((rmDigitPerm hm).symm idx)

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- For `m + 2 ≤ s`, applying `modularGray (s - m)` to each vector of
`zmodFirstOrderRMTwoBasis s m` yields a permutation of `zmodFirstOrderRMTwoBasis s (m + 1)`. -/
theorem exists_perm_modularGray_zmodFirstOrderRMTwoBasis {s m : ℕ} (hm : m + 2 ≤ s) :
    ∃ σ : Equiv.Perm (Fin s), ∀ (idx : Fin s) (b : Fin (m + 1) → Fin 2),
      modularGray (s - m) (zmodFirstOrderRMTwoBasis s m idx) (fun i ↦ b i.succ, b 0) =
        zmodFirstOrderRMTwoBasis s (m + 1) (σ idx) b := by
  classical
  let i₀ : Fin s := ⟨s - m - 2, by omega⟩
  let i₁ : Fin s := ⟨s - m - 1, by omega⟩
  refine ⟨Equiv.swap i₀ i₁, fun idx b ↦ ?_⟩
  have hs2 : 2 ≤ s - m := by omega
  rw [modularGray_apply]
  by_cases h1 : idx.val < s - m - 2
  · have hσ : Equiv.swap i₀ i₁ idx = idx := Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have := congrArg Fin.val h; dsimp [i₀] at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp [i₁] at this; omega)
    rw [hσ, zmodFirstOrderRMTwoBasis_of_lt (by omega : idx.val < s - m),
      modularGrayCoord_two_pow_of_lt hs2 h1,
      zmodFirstOrderRMTwoBasis_of_lt (by omega : idx.val < s - (m + 1))]
    rcases fin2_cases (b 0) with hb0 | hb0 <;> (rw [hb0]; rfl)
  · by_cases h2 : idx.val = s - m - 2
    · have hidx : idx = i₀ := Fin.ext h2
      rw [hidx, Equiv.swap_apply_left, zmodFirstOrderRMTwoBasis_of_lt (by dsimp [i₀]; omega),
        show i₀.val = s - m - 2 from rfl, modularGrayCoord_two_pow_sub_two hs2,
        zmodFirstOrderRMTwoBasis_of_le (by dsimp [i₁]; omega)]
      dsimp only
      have hexp : s - (m + 1) - 1 = (s - m) - 2 := by omega
      have hidx0 : (⟨i₁.val - (s - (m + 1)), by dsimp [i₁]; omega⟩ : Fin (m + 1)) = 0 := by
        ext; dsimp [i₁]; omega
      rw [hidx0, hexp]
      rcases fin2_cases (b 0) with hb0 | hb0 <;> simp [hb0]
    · by_cases h3 : idx.val = s - m - 1
      · have hidx : idx = i₁ := Fin.ext h3
        rw [hidx, Equiv.swap_apply_right, zmodFirstOrderRMTwoBasis_of_lt (by dsimp [i₁]; omega),
          show i₁.val = s - m - 1 from rfl, modularGrayCoord_two_pow_sub_one hs2,
          zmodFirstOrderRMTwoBasis_of_lt (by dsimp [i₀]; omega)]
        dsimp only [i₀]
        rcases fin2_cases (b 0) with hb0 | hb0 <;> (rw [hb0]; rfl)
      · have hge : s - m ≤ idx.val := by omega
        have hσ : Equiv.swap i₀ i₁ idx = idx := Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ by have := congrArg Fin.val h; dsimp [i₀] at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp [i₁] at this; omega)
        rw [hσ, zmodFirstOrderRMTwoBasis_of_le hge,
          zmodFirstOrderRMTwoBasis_of_le (by omega : s - (m + 1) ≤ idx.val)]
        dsimp only
        let r : Fin m := ⟨idx.val - (s - m), by omega⟩
        have hr_succ : (⟨idx.val - (s - (m + 1)), by omega⟩ : Fin (m + 1)) = r.succ := by
          ext; dsimp [r]; omega
        rw [hr_succ]
        change modularGrayCoord (s - m)
            ((2 : ZMod (2 ^ (s - m))) ^ (s - m - 1) * ((b r.succ).val : ZMod (2 ^ (s - m))))
            (b 0) =
          (2 : ZMod (2 ^ ((s - m) - 1))) ^ (s - (m + 1) - 1) *
            ((b r.succ).val : ZMod (2 ^ ((s - m) - 1)))
        rcases fin2_cases (b r.succ) with hbr | hbr
        · rw [hbr]; simp
        · rw [hbr]
          simp only [Fin.val_one, Nat.cast_one, mul_one]
          rw [modularGrayCoord_two_pow_sub_one hs2, show (s - m) - 2 = s - (m + 1) - 1 by omega]
          rcases fin2_cases (b 0) with hb0 | hb0 <;> (rw [hb0]; rfl)

/-- The image of `carletGrayCoord 2 s` (`1 ≤ s`) coincides with the canonical binary first-order
Reed-Muller code `TauCeti.reedMullerCode (ZMod 2) 1 (s - 1)`. -/
theorem range_carletGrayCoord_eq_reedMullerCode {s : ℕ} (hs : 1 ≤ s) :
    Set.range (carletGrayCoord 2 s) =
      (TauCeti.reedMullerCode (ZMod 2) 1 (s - 1) : Set ((Fin (s - 1) → ZMod 2) → ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set n := s - 1
  have hsub : Set.range (carletGrayCoord 2 s) ⊆
      (TauCeti.reedMullerCode (ZMod 2) 1 n : Set ((Fin n → ZMod 2) → ZMod 2)) := by
    rintro _ ⟨u, rfl⟩
    have h0_mem : TauCeti.monomialFun (ZMod 2) (0 : Fin n → ℕ) ∈
        TauCeti.reedMullerCode (ZMod 2) (1 : ℕ) n :=
      TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (by simp)
    have hi_mem (i : Fin n) : TauCeti.monomialFun (ZMod 2) (Pi.single i 1) ∈
        TauCeti.reedMullerCode (ZMod 2) (1 : ℕ) n :=
      TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (by simp)
    have hcomb :
        padicDigit 2 s u n • TauCeti.monomialFun (ZMod 2) (0 : Fin n → ℕ) +
          ∑ i : Fin n, padicDigit 2 s u i.val • TauCeti.monomialFun (ZMod 2) (Pi.single i 1) ∈
          TauCeti.reedMullerCode (ZMod 2) 1 n :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ h0_mem)
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hi_mem i))
    have heq :
        padicDigit 2 s u n • TauCeti.monomialFun (ZMod 2) (0 : Fin n → ℕ) +
          ∑ i : Fin n, padicDigit 2 s u i.val • TauCeti.monomialFun (ZMod 2) (Pi.single i 1) =
          carletGrayCoord 2 s u := by
      ext y
      rw [carletGrayCoord_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        TauCeti.monomialFun_zero, Pi.one_apply, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.monomialFun_apply]
      have hprod : (∏ j : Fin n, y j ^ (Pi.single i 1 : Fin n → ℕ) j) = y i := by
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hprod]
    rwa [heq] at hcomb
  apply Set.eq_of_subset_of_ncard_le hsub
  have hrange_card : (Set.range (carletGrayCoord 2 s)).ncard = 2 ^ s := by
    rw [Set.ncard_range_of_injective (carletGrayCoord_injective hs), Nat.card_zmod]
  have hrm_card :
      (TauCeti.reedMullerCode (ZMod 2) 1 n : Set ((Fin n → ZMod 2) → ZMod 2)).ncard ≤ 2 ^ s := by
    classical
    rw [← Nat.card_coe_set_eq]
    change Nat.card (TauCeti.reedMullerCode (ZMod 2) 1 n) ≤ 2 ^ s
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      TauCeti.finrank_reedMullerCode (ZMod 2) 1 n, ZMod.card]
    refine Nat.pow_le_pow_right (by decide) ?_
    let emb : Option (Fin n) → Fin n → ℕ
      | none => 0
      | some j => Pi.single j 1
    have hcov : ((TauCeti.reducedExponents 2 n).filter fun i ↦ (∑ j, i j : ℤ) ≤ 1) ⊆
        Finset.univ.image emb := by
      intro i hi
      simp only [Finset.mem_filter, TauCeti.mem_reducedExponents_iff] at hi
      rcases hi with ⟨hbound, hsum_z⟩
      have hsum : ∑ j : Fin n, i j ≤ 1 := by exact_mod_cast hsum_z
      rw [Finset.mem_image]
      by_cases hall0 : ∀ j : Fin n, i j = 0
      · exact ⟨none, Finset.mem_univ _, funext fun j ↦ (hall0 j).symm⟩
      · push Not at hall0
        obtain ⟨j₀, hj₀⟩ := hall0
        have hij₀ : i j₀ = 1 := by have := hbound j₀; omega
        refine ⟨some j₀, Finset.mem_univ _, funext fun j ↦ ?_⟩
        by_cases hj : j = j₀
        · subst hj; simp [emb, hij₀]
        · simp only [emb, Pi.single_eq_of_ne hj]
          by_contra hne
          have hge1 : 1 ≤ i j := Nat.pos_of_ne_zero (Ne.symm hne)
          have hpair : i j₀ + i j ≤ ∑ k : Fin n, i k := by
            have hsub2 : ({j₀, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.sum_le_sum_of_subset hsub2 (f := i)
            rwa [Finset.sum_pair (Ne.symm hj)] at this
          omega
    calc ((TauCeti.reducedExponents 2 n).filter fun i ↦ (∑ j, i j : ℤ) ≤ 1).card
        ≤ (Finset.univ.image emb).card := Finset.card_le_card hcov
      _ ≤ (Finset.univ : Finset (Option (Fin n))).card := Finset.card_image_le
      _ = n + 1 := by simp
      _ = s := by omega
  rw [hrange_card]
  exact hrm_card

/-- The image of the `(s - 1)`-fold modular Gray product `modularGrayProductCoord s` (`1 ≤ s`)
coincides with `TauCeti.reedMullerCode (ZMod 2) 1 (s - 1)`. -/
theorem range_modularGrayProductCoord_eq_reedMullerCode {s : ℕ} (hs : 1 ≤ s) :
    Set.range (modularGrayProductCoord s) =
      (TauCeti.reedMullerCode (ZMod 2) 1 (s - 1) : Set ((Fin (s - 1) → ZMod 2) → ZMod 2)) := by
  rw [modularGrayProductCoord_eq_carletGrayCoord hs, range_carletGrayCoord_eq_reedMullerCode hs]

end ReedMullerTower

end Papers.arxiv_2210_16165
