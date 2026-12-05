module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Zhang, H. D. Yan, "On the c-differential
   spectrum of power functions over finite fields", arXiv:2201.06172 (v1),
   https://arxiv.org/abs/2201.06172. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2201_06172.Defs

import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples for Small-Parameter Omissions in `arXiv:2201.06172v1`

This module formalizes concrete counterexamples on genuine finite fields demonstrating the necessity
of the standing parity and dimension bounds ($n$ even in Theorem 4; $n \ge 2$ in Theorems 5, 8,
and 9) in Zhang–Yan (`arXiv:2201.06172v1`).

## Main declarations

* `Papers.arxiv_2201_06172.errata_lem5_iii_c_eq_four_counterexample`: over $\mathbb{F}_{17}$
  (`ZMod 17`, $p = 17$, $n = 1$), $F(x) = x^{15}$ with $c = 4$ satisfies $\chi(-15) = 1$ and
  ${}_4\Delta_F = 3 \ne 2$, showing that $\chi(-15) \ne 1$ is required in Lemma 5(iii).
* `Papers.arxiv_2201_06172.errata_thm4_odd_n_counterexample`: over $\mathbb{F}_{3^3}$
  (`GaloisField 3 3`, $n = 3 \ge 2$ odd), $G(x) = x^{(3^3 + 3)/2} = x^{15}$ satisfies
  ${}_{-1}\omega_1 \ne 1$, showing that the parity condition `Even n` (mentioned in the preceding
  prose and LaTeX label `p=3-niseven`) is required in Theorem 4.
* `Papers.arxiv_2201_06172.errata_thm5_n_eq_one_counterexample`: over $\mathbb{F}_3$ (`ZMod 3`,
  $n = 1 \equiv 1 \pmod 4$), $H(x) = x^{3^1 - 3} = x^0$ has ${}_{-1}\Delta_H = 3 \ne 4$ and
  ${}_{-1}\omega_4 = 0$, showing that $n \ge 2$ is required in Theorem 5 (`p=3d=-2`).
* `Papers.arxiv_2201_06172.errata_thm8_thm9_n_eq_one_counterexample`: over $\mathbb{F}_5$
  (`ZMod 5`, $n = 1$), $F(x) = x^{(5^1 - 3)/2} = x^1$ has ${}_{-1}\Delta_F = 1 \ne 2$
  ($\mathrm{P}c\mathrm{N}$ rather than $\mathrm{AP}c\mathrm{N}$) and ${}_{-1}\omega_1 = 5$,
  showing that $n \ge 2$ is required in Theorems 8 and 9 (`p=5theorem`, `p=5spectrum`).

## Source correspondence

* `arXiv:2201.06172v1`:
  * Section 4.1, Lemma 5(iii) (`line 353`): `errata_lem5_iii_c_eq_four_counterexample`.
  * Section 4.2, Theorem 4 (`p=3-niseven`, lines 487–490): `errata_thm4_odd_n_counterexample`.
  * Section 4.2, Theorem 5 (`p=3d=-2`, lines 505–512): `errata_thm5_n_eq_one_counterexample`.
  * Section 5, Theorems 8–9 (`p=5theorem`, lines 693–696; `p=5spectrum`, lines 901–913):
    `errata_thm8_thm9_n_eq_one_counterexample`.
-/

public section

namespace Papers.arxiv_2201_06172

section Counterexamples

/-- **Lemma 5(iii) (`[2020CEP]`) $c = 4$ counterexample**: over $\mathbb{F}_{17}$ (`ZMod 17`),
$-15 \equiv 2 \equiv 6^2$ is a square, and $F(x) = x^{17^1 - 2} = x^{15}$ has
${}_4\delta_F(1, 4) = 3$ (solutions $x \in \{10, 11, 16\}$), so ${}_4\Delta_F = 3 \ne 2$ and $F$ is
not $\mathrm{AP}c\mathrm{N}$ for $c = 4$. -/
theorem errata_lem5_iii_c_eq_four_counterexample :
    let F : ZMod 17 → ZMod 17 := fun x ↦ x ^ (17 ^ 1 - 2)
    Nat.card (ZMod 17) = 17 ^ 1 ∧
      cDiffEntry F 4 1 4 = 3 ∧
      ¬ IsAPcN F 4 := by
  dsimp only
  have h4 : cDiffEntry (fun x : ZMod 17 ↦ x ^ (17 ^ 1 - 2)) 4 1 4 = 3 := by
    rw [cDiffEntry_eq_card_filter]
    decide
  refine ⟨Nat.card_zmod 17, h4, ?_⟩
  intro hapcn
  have hle := le_cDiffUniformity (fun x : ZMod 17 ↦ x ^ (17 ^ 1 - 2)) 4 1 4 (fun _ ↦ by decide)
  rw [isAPcN_iff] at hapcn
  omega

private noncomputable local instance instFintypeGF33 : Fintype (GaloisField 3 3) :=
  Fintype.ofFinite _

private noncomputable local instance instDecidableEqGF33 : DecidableEq (GaloisField 3 3) :=
  Classical.decEq _

private lemma three_eq_zero_gf33 : (3 : GaloisField 3 3) = 0 := by
  have h := (map_natCast (algebraMap (ZMod 3) (GaloisField 3 3)) 3).symm
  simp only [Nat.cast_ofNat] at h
  rw [h, show (3 : ZMod 3) = 0 from rfl, map_zero]

private lemma ringChar_gf33 : ringChar (GaloisField 3 3) = 3 := by
  rw [ringChar.eq_iff]
  constructor
  intro n
  rw [← map_natCast (algebraMap (ZMod 3) (GaloisField 3 3)),
    map_eq_zero_iff _ (RingHom.injective _), ZMod.natCast_eq_zero_iff]

private lemma pow_fifteen_gf33 (x : GaloisField 3 3) :
    x ^ 15 = quadraticChar (GaloisField 3 3) x * x ^ 2 := by
  have hcard : Fintype.card (GaloisField 3 3) = 27 :=
    (Nat.card_eq_fintype_card (α := GaloisField 3 3)).symm.trans
      (GaloisField.card 3 3 (by decide))
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hrc : ringChar (GaloisField 3 3) ≠ 2 := by rw [ringChar_gf33]; decide
    rw [quadraticChar_eq_pow_of_char_ne_two hrc hx0, hcard]
    norm_num
    split_ifs with h13
    · linear_combination x ^ 2 * h13
    · have hpow := FiniteField.pow_card_sub_one_eq_one x hx0
      rw [hcard] at hpow
      have hsq : (x ^ 13 - 1) * (x ^ 13 + 1) = 0 := by
        calc
          (x ^ 13 - 1) * (x ^ 13 + 1) = x ^ 26 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hpow
      rcases mul_eq_zero.mp hsq with h | h
      · exact absurd (sub_eq_zero.mp h) h13
      · have hm1 : x ^ 13 = -1 := eq_neg_of_add_eq_zero_left h
        linear_combination x ^ 2 * hm1

/-- **Theorem 4 (`p=3-niseven`) odd-$n$ counterexample**: over $\mathbb{F}_{3^3}$
(`GaloisField 3 3`, where $n = 3 \ge 2$ is odd), $G(x) = x^{(3^3 + 3)/2} = x^{15}$ satisfies
${}_{-1}\omega_1 \ne 1$ (indeed ${}_{-1}\delta_G(1, 1) = {}_{-1}\delta_G(1, -1) = 1$, so
${}_{-1}\omega_1 \ge 2$). -/
theorem errata_thm4_odd_n_counterexample :
    let F := GaloisField 3 3
    let G : F → F := fun x ↦ x ^ ((3 ^ 3 + 3) / 2)
    Nat.card F = 3 ^ 3 ∧ 2 ≤ 3 ∧ cDiffSpectrumCount G (-1) 1 ≠ 1 := by
  dsimp only
  refine ⟨GaloisField.card 3 3 (by decide), by decide, ?_⟩
  have h3 := three_eq_zero_gf33
  have hdelta_one : cDiffEntry (fun x : GaloisField 3 3 ↦ x ^ 15) (-1) 1 1 = 1 := by
    rw [cDiffEntry_def]
    have e : {x : GaloisField 3 3 // (x + 1) ^ 15 - (-1) * x ^ 15 = 1} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨0, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          apply Subtype.ext
          rcases eq_or_ne x 0 with rfl | hx0
          · rfl
          exfalso
          rcases eq_or_ne x (-1) with rfl | hx1
          · rw [neg_add_cancel, zero_pow (by decide : 15 ≠ 0), zero_sub, neg_one_mul, neg_neg,
              (by decide : Odd 15).neg_one_pow] at hx
            have h2 : (2 : GaloisField 3 3) = 0 := by linear_combination -hx
            exact one_ne_zero (by linear_combination h3 - h2)
          have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (eq_neg_of_add_eq_zero_left h)
          rw [neg_one_mul, sub_neg_eq_add, pow_fifteen_gf33 (x + 1), pow_fifteen_gf33 x] at hx
          rcases quadraticChar_dichotomy (F := GaloisField 3 3) hx0 with hcx | hcx <;>
            rcases quadraticChar_dichotomy (F := GaloisField 3 3) hx1' with hcx1 | hcx1
          · rw [hcx, hcx1] at hx
            simp only [Int.cast_one, one_mul] at hx
            have hsq : x * (x + 1) = 0 := by linear_combination -hx + (x ^ 2 + x) * h3
            rcases mul_eq_zero.mp hsq with h | h
            · exact hx0 h
            · exact hx1' h
          · rw [hcx, hcx1] at hx
            simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at hx
            have hx_eq : x = -1 := by linear_combination hx + (x + 1) * h3
            exact hx1 hx_eq
          · rw [hcx, hcx1] at hx
            simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at hx
            have hx_eq : x = 0 := by linear_combination 2 * hx - x * h3
            exact hx0 hx_eq
          · rw [hcx, hcx1] at hx
            simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hx
            have hsq : (x - 1) ^ 2 = 0 := by linear_combination hx + (x ^ 2 + 1) * h3
            have hx_eq : x = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
            subst hx_eq
            rw [MulChar.map_one] at hcx
            norm_num at hcx
        right_inv := fun () ↦ rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  have hdelta_neg_one : cDiffEntry (fun x : GaloisField 3 3 ↦ x ^ 15) (-1) 1 (-1) = 1 := by
    have e :
        {x : GaloisField 3 3 // (x + 1) ^ 15 - (-1) * x ^ 15 = -1} ≃
          {x : GaloisField 3 3 // (x + 1) ^ 15 - (-1) * x ^ 15 = 1} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨-x - 1, ?_⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨-y - 1, ?_⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by ring)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by ring) }
    · rw [cDiffEntry_eq_card_equiv (fun x : GaloisField 3 3 ↦ x ^ 15) (-1) 1 (-1) e]
      rw [cDiffEntry_def] at hdelta_one
      exact hdelta_one
    · rw [show (-x - 1 : GaloisField 3 3) + 1 = -x by ring,
        show (-x - 1 : GaloisField 3 3) = -(x + 1) by ring,
        (by decide : Odd 15).neg_pow, (by decide : Odd 15).neg_pow]
      linear_combination -hx
    · rw [show (-y - 1 : GaloisField 3 3) + 1 = -y by ring,
        show (-y - 1 : GaloisField 3 3) = -(y + 1) by ring,
        (by decide : Odd 15).neg_pow, (by decide : Odd 15).neg_pow]
      linear_combination -hy
  rw [cDiffSpectrumCount_eq_card_filter]
  dsimp only
  have hsub : ({1, -1} : Finset (GaloisField 3 3)) ⊆
      let _ := Classical.propDecidable
      Finset.univ.filter fun b : GaloisField 3 3 ↦
        cDiffEntry (fun x : GaloisField 3 3 ↦ x ^ ((3 ^ 3 + 3) / 2)) (-1) 1 b = 1 := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hb with rfl | rfl
    · exact hdelta_one
    · exact hdelta_neg_one
  have h1m1 : (1 : GaloisField 3 3) ≠ -1 := by
    intro h
    have h2 : (2 : GaloisField 3 3) = 0 := by linear_combination h
    exact one_ne_zero (by linear_combination h3 - h2)
  have hge2 : 2 ≤ (let _ := Classical.propDecidable
      Finset.univ.filter fun b : GaloisField 3 3 ↦
        cDiffEntry (fun x : GaloisField 3 3 ↦ x ^ ((3 ^ 3 + 3) / 2)) (-1) 1 b = 1).card := by
    calc
      2 = ({1, -1} : Finset (GaloisField 3 3)).card := (Finset.card_pair h1m1).symm
      _ ≤ _ := Finset.card_le_card hsub
  exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 2) hge2)

/-- **Theorem 5 (`p=3d=-2`) $n = 1$ counterexample**: over $\mathbb{F}_3$ (`ZMod 3`, where
$n = 1 \equiv 1 \pmod 4$), $H(x) = x^{3^1 - 3} = x^0 = 1$ has ${}_{-1}\Delta_H = 3 \ne 4$ and
${}_{-1}\omega_4 = 0$. -/
theorem errata_thm5_n_eq_one_counterexample :
    let H : ZMod 3 → ZMod 3 := fun x ↦ x ^ (3 ^ 1 - 3)
    Nat.card (ZMod 3) = 3 ^ 1 ∧
      cDiffUniformity H (-1) = 3 ∧
      cDiffSpectrumCount H (-1) 4 = 0 := by
  dsimp only
  refine ⟨Nat.card_zmod 3, ?_, ?_⟩
  · rw [cDiffUniformity_eq_iff]
    refine ⟨fun a b _ ↦ ?_, ⟨1, 2, fun _ ↦ by decide, ?_⟩⟩
    · rw [cDiffEntry_eq_card_filter]
      fin_cases a <;> fin_cases b <;> decide
    · rw [cDiffEntry_eq_card_filter]
      decide
  · rw [cDiffSpectrumCount_eq_card_filter]
    simp_rw [cDiffEntry_eq_card_filter]
    decide

/-- **Theorems 8 & 9 (`p=5theorem`, `p=5spectrum`) $n = 1$ counterexample**: over $\mathbb{F}_5$
(`ZMod 5`, where $n = 1$), $F(x) = x^{(5^1 - 3)/2} = x^1 = x$ has ${}_{-1}\Delta_F = 1 \ne 2$
($\mathrm{P}c\mathrm{N}$ rather than $\mathrm{AP}c\mathrm{N}$), ${}_{-1}\omega_1 = 5$, and
${}_{-1}\omega_0 = {}_{-1}\omega_2 = 0$. -/
theorem errata_thm8_thm9_n_eq_one_counterexample :
    let F : ZMod 5 → ZMod 5 := fun x ↦ x ^ ((5 ^ 1 - 3) / 2)
    Nat.card (ZMod 5) = 5 ^ 1 ∧
      cDiffUniformity F (-1) = 1 ∧
      ¬ IsAPcN F (-1) ∧
      cDiffSpectrumCount F (-1) 1 = 5 := by
  dsimp only
  have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  have hunif : cDiffUniformity (fun x : ZMod 5 ↦ x ^ ((5 ^ 1 - 3) / 2)) (-1) = 1 := by
    rw [cDiffUniformity_eq_iff]
    refine ⟨fun a b _ ↦ ?_, ⟨1, 2, fun _ ↦ by decide, ?_⟩⟩
    · rw [cDiffEntry_eq_card_filter]
      fin_cases a <;> fin_cases b <;> decide
    · rw [cDiffEntry_eq_card_filter]
      decide
  refine ⟨Nat.card_zmod 5, hunif, ?_, ?_⟩
  · rw [isAPcN_iff, hunif]
    decide
  · rw [cDiffSpectrumCount_eq_card_filter]
    simp_rw [cDiffEntry_eq_card_filter]
    decide

end Counterexamples

end Papers.arxiv_2201_06172

end
