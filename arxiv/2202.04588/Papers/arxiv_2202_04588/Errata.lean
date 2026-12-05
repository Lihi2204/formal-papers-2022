module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakić,
   "Super-regular Steiner 2-designs", arXiv:2202.04588, https://arxiv.org/abs/2202.04588.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.AffineLines
public import PaperLib.Combinatorics.BlockDesign.GroupRegularDesign
public import PaperLib.Combinatorics.BlockDesign.StrongDifferenceFamily
public import PaperLib.NumberTheory.ExponentialSum.CyclotomicCoset
public import Papers.arxiv_2202_04588.AnomalousDesigns
public import Papers.arxiv_2202_04588.Defs
public import Papers.arxiv_2202_04588.DifferenceFamilies
public import Papers.arxiv_2202_04588.StrongDifferenceLifting

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2202_04588.AnomalousWitnesses

/-!
# Verified Source Discrepancies and Sharpness Counterexamples (`arXiv:2202.04588v1`)

Formalizes all 10 verified mathematical discrepancies and sharpness counterexamples in Marco
Buratti and Anamari Nakić, *"Super-regular Steiner 2-designs"* (`arXiv:2202.04588v1`), under
standard Lean axioms only:

1. **Section 1 (`main.tex` L150–151)**: `AG(n, 2)` is a Steiner `2-(2^n, 2, 1)` design yet NOT
   strictly additive (`erratum_ag_two_not_strictlyAdditive`,
   `erratum_ag_two_two_not_strictlyAdditive`).
2. **Section 4 (`main.tex` L590, L598–599)**: Theorem 4.2 writes `k ≡ ±3 (mod 6)` and deduces
   `9 ∤ k`, `9 ∤ v`, and a unique order-`3` subgroup in `G`; refuted at
   `G = ZMod 3 × ZMod 3 × (Fin 22 → ZMod 11)`, `v = 99 * 11 ^ 21`, `k = 99`
   (`erratum_thm42_mod6_counterexample`).
3. **Section 4 Table (`main.tex` L606–624)**: Rows 3 and 4 fail both `v ≡ k [MOD k * (k - 1)]`
   and `(v / k) % 3 = 2` (`erratum_sec4_table_rows3_4`).
4. **Section 4 (`main.tex` L666–670, L680)**: Corollary 4.4 writes `< n^2 - n` whereas `i = 1`
   allows `o = n^2 - n` (`erratum_cor44_equality_i_one`); Remark at L680 writes "`k` has a
   prime factor `> (n^2 - n)^2`" instead of `k - 1` (`erratum_rem45_prime_factor_k_false`).
5. **Section 6 (`main.tex` L812–815)**: Proposition 6.1's single-subspace replacement breaks
   translation-regularity (`erratum_prop61_singleSubspace_not_regular`,
   `erratum_prop61_witness_5_3_4`).
6. **Section 7 (`main.tex` L938)**: Lemma 7.1's `|X| > 2 * λ^(t - 1)` fails at `t = 1, λ ∈ {1, 2}`
   (`erratum_lem71_bp_t1_sharpness`).
7. **Section 7 (`main.tex` L1053)**: Theorem 7.3(ii)'s intermediate bound
   `2 * λ^(k - 4) > k * (k - 1)` fails for `Multiset.zmodFiveSDF`
   (`erratum_thm73ii_intermediate_bound`).
8. **Section 8 (`main.tex` L1204, L1285)**: Theorem 8.2's `gcd(k, λ) = 1` fails at `k = 15`
   (`erratum_thm82_gcd_not_one`).
9. **Section 9 (`main.tex` L1347, L1354)**: `Δ₀` omits a factor of `2`
   (`erratum_sec9_delta0_factor_two`, `erratum_sec9_delta0_zmod43_counterexample`) and `q = 5^30`
   fails both the Lemma 7.1 threshold and the Weil lower bound (`erratum_sec9_q30_insufficient_bp`,
   `erratum_sec9_q30_weil_rhs_neg`).
10. **Section 10 (`main.tex` L1388–1413)**: Theorem 10.3 assumes only `¬ IsSinglyEven k` on an
    additive `(G, k, λ)`-SDF before applying Lemma 10.2 to
    `G × F`, whereas `G = ZMod 4` has `¬ IsSinglyEven 4` and admits an additive
    `(ZMod 4, 4, 48)`-SDF while `¬ IsZeroSumGroup (ZMod 4)` and `G × {0}` fails zero-sum
    (`erratum_thm103_zmod4_sdf_not_zeroSum`, `erratum_thm103_gf8_not_superRegular`).

## Source correspondence

- `main.tex` (`arXiv:2202.04588v1`): L150–151, L590, L598–599,
  L606–624, L666–670, L680, L812–815, L938, L1053, L1204, L1285, L1347, L1354, L1388–1413.
-/

public section

namespace Papers.arxiv_2202_04588

local instance instFactPrimeTwoErrata : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance instFactPrimeFiveErrata : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeFortyThreeErrata : Fact (Nat.Prime 43) := ⟨by decide⟩

section Erratum1AffineTwo

/-- **Erratum 1 (`main.tex` L150–151, general `q = 2`)**: For any finite field `F` of cardinality
`2` and `n ≥ 1`, `Finset.affineLines F (Fin n → F)` is a Steiner `2-(2^n, 2, 1)` design
(`2 ≤ Fintype.card (Fin n → F)`) yet is NOT strictly additive. -/
theorem erratum_ag_two_not_strictlyAdditive {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 2) {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ Fintype.card (Fin n → F) ∧
      IsSteinerTwoDesign (Finset.affineLines F (Fin n → F)) (2 ^ n) 2 ∧
      ¬ (Finset.affineLines F (Fin n → F)).IsStrictlyAdditiveDesign := by
  have hdim : 1 ≤ Module.finrank F (Fin n → F) := by
    rw [Module.finrank_fin_fun]
    exact hn
  have hcard : Fintype.card (Fin n → F) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, hF]
  have h2le : 2 ≤ 2 ^ n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  have hbibd := Finset.isBIBD_affineLines (F := F) (V := Fin n → F) hdim
  rw [hcard, hF] at hbibd
  exact ⟨hcard ▸ h2le, isSteinerTwoDesign_iff.mpr ⟨le_rfl, h2le, hbibd⟩,
    Finset.not_isStrictlyAdditiveDesign_affineLines_of_card_eq_two hF hdim⟩

/-- **Erratum 1 (`main.tex` L150–151, `AG(2, 2)` witness)**: The affine plane
`Finset.affineLines (ZMod 2) (Fin 2 → ZMod 2)` is a Steiner `2-(4, 2, 1)` design yet is NOT
strictly additive. -/
theorem erratum_ag_two_two_not_strictlyAdditive :
    IsSteinerTwoDesign (Finset.affineLines (ZMod 2) (Fin 2 → ZMod 2)) 4 2 ∧
      ¬ (Finset.affineLines (ZMod 2) (Fin 2 → ZMod 2)).IsStrictlyAdditiveDesign := by
  have h := erratum_ag_two_not_strictlyAdditive (F := ZMod 2) (ZMod.card 2) (by decide : 1 ≤ 2)
  simpa using h.2

end Erratum1AffineTwo

section Erratum2And3Section4

/-- **Erratum 2 (`main.tex` L590 & L598–599)**: On
`G = ZMod 3 × ZMod 3 × (Fin 22 → ZMod 11)`, `v = 99 * 11 ^ 21`, `k = 99`, every standing condition
(`Fintype.card G = v`, `k % 6 = 3`, `(v / k) % 3 = 2`, `v ≡ k [MOD k * (k - 1)]`,
`radical v = radical k`, `∀ g : G, k • g = 0`) holds, YET `9 ∣ k`, `9 ∣ v`, and `G` has two
distinct subgroups `H₁ ≠ H₂` of order `3`. -/
theorem erratum_thm42_mod6_counterexample :
    let G := ZMod 3 × ZMod 3 × (Fin 22 → ZMod 11)
    let v : ℕ := 99 * 11 ^ 21
    let k : ℕ := 99
    Fintype.card G = v ∧ k % 6 = 3 ∧ (v / k) % 3 = 2 ∧
      v ≡ k [MOD k * (k - 1)] ∧ radical v = radical k ∧ (∀ g : G, k • g = 0) ∧
      9 ∣ k ∧ 9 ∣ v ∧
      ∃ H₁ H₂ : AddSubgroup G, H₁ ≠ H₂ ∧ Nat.card H₁ = 3 ∧ Nat.card H₂ = 3 := by
  intro G v k
  have hcard : Fintype.card G = v := by
    dsimp only [G, v]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    ring
  have hvk : (v / k) % 3 = 2 := by
    have hdiv : v / k = 11 ^ 21 := Nat.mul_div_cancel_left _ (by decide : 0 < 99)
    have h11_3 : 11 ≡ 2 [MOD 3] := by decide
    have hpow : 11 ^ 21 ≡ 2 ^ 21 [MOD 3] := h11_3.pow 21
    have h2_21 : 2 ^ 21 ≡ 2 [MOD 3] := by
      have h4 : 2 ^ 2 ≡ 1 [MOD 3] := by decide
      have h4p : (2 ^ 2) ^ 10 ≡ 1 ^ 10 [MOD 3] := h4.pow 10
      rw [one_pow] at h4p
      have hm := h4p.mul_right 2
      simpa only [← pow_mul, ← pow_succ, one_mul] using hm
    have hm := hpow.trans h2_21
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by decide : 2 < 3)] at hm
    rw [hdiv, hm]
  have hmod : v ≡ k [MOD k * (k - 1)] := by
    have h2 : 11 ^ 21 ≡ 1 [MOD 2] := by
      have h1 : 11 ≡ 1 [MOD 2] := by decide
      simpa using h1.pow 21
    have h49 : 11 ^ 21 ≡ 1 [MOD 49] := by
      have h11_3 : 11 ^ 3 ≡ 8 [MOD 49] := by decide
      have h11_6 : 11 ^ 6 ≡ 15 [MOD 49] := by
        have hs : (11 ^ 3) ^ 2 ≡ 8 ^ 2 [MOD 49] := h11_3.pow 2
        have h64 : 8 ^ 2 ≡ 15 [MOD 49] := by decide
        have he : 11 ^ 6 = (11 ^ 3) ^ 2 := by ring
        exact he ▸ hs.trans h64
      have h11_7 : 11 ^ 7 ≡ 18 [MOD 49] := by
        have hm := h11_6.mul_right 11
        have h165 : 15 * 11 ≡ 18 [MOD 49] := by decide
        have he : 11 ^ 7 = 11 ^ 6 * 11 := by ring
        exact he ▸ hm.trans h165
      have h18_3 : 18 ^ 3 ≡ 1 [MOD 49] := by decide
      have hp : (11 ^ 7) ^ 3 ≡ 18 ^ 3 [MOD 49] := h11_7.pow 3
      have he : 11 ^ 21 = (11 ^ 7) ^ 3 := by ring
      exact he ▸ hp.trans h18_3
    have h98 : 11 ^ 21 ≡ 1 [MOD 98] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 49)).mp ⟨h2, h49⟩
    simpa only [v, k, mul_one] using h98.mul_left' 99
  have hrad : radical v = radical k := by
    refine radical_eq_of_forall_prime_dvd (by positivity) (by decide) fun p hp ↦ ?_
    dsimp only [v, k]
    rw [hp.dvd_mul]
    have h11 : p ∣ 11 ^ 21 ↔ p ∣ 11 :=
      ⟨hp.dvd_of_dvd_pow, fun h ↦ h.trans (dvd_pow_self 11 (by decide))⟩
    constructor
    · rintro (h99 | hpow)
      · exact h99
      · exact (h11.mp hpow).trans ⟨9, rfl⟩
    · intro h99
      exact Or.inl h99
  have htors : ∀ g : G, k • g = 0 := by
    rintro ⟨a, b, c⟩
    have ha3 : (3 : ℕ) • a = 0 := by
      rw [nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_mul]
    have hb3 : (3 : ℕ) • b = 0 := by
      rw [nsmul_eq_mul, show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_mul]
    have ha : (99 : ℕ) • a = 0 := by
      rw [show (99 : ℕ) = 33 * 3 by decide, mul_smul, ha3, smul_zero]
    have hb : (99 : ℕ) • b = 0 := by
      rw [show (99 : ℕ) = 33 * 3 by decide, mul_smul, hb3, smul_zero]
    have hc : (99 : ℕ) • c = 0 := by
      ext i
      have hi11 : (11 : ℕ) • c i = 0 := by
        rw [nsmul_eq_mul, show ((11 : ℕ) : ZMod 11) = 0 from rfl, zero_mul]
      change (99 : ℕ) • c i = 0
      rw [show (99 : ℕ) = 9 * 11 by decide, mul_smul, hi11, smul_zero]
    exact Prod.ext ha (Prod.ext hb hc)
  let H₁ : AddSubgroup G :=
    { carrier := {g : G | g.2.1 = 0 ∧ g.2.2 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {x y} hx hy ↦ ⟨by change x.2.1 + y.2.1 = 0; rw [hx.1, hy.1, add_zero],
        by change x.2.2 + y.2.2 = 0; rw [hx.2, hy.2, add_zero]⟩
      neg_mem' := fun {x} hx ↦ ⟨by change -x.2.1 = 0; rw [hx.1, neg_zero],
        by change -x.2.2 = 0; rw [hx.2, neg_zero]⟩ }
  let H₂ : AddSubgroup G :=
    { carrier := {g : G | g.1 = 0 ∧ g.2.2 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {x y} hx hy ↦ ⟨by change x.1 + y.1 = 0; rw [hx.1, hy.1, add_zero],
        by change x.2.2 + y.2.2 = 0; rw [hx.2, hy.2, add_zero]⟩
      neg_mem' := fun {x} hx ↦ ⟨by change -x.1 = 0; rw [hx.1, neg_zero],
        by change -x.2.2 = 0; rw [hx.2, neg_zero]⟩ }
  have hH_ne : H₁ ≠ H₂ := by
    intro h
    have hm : ((1, 0, 0) : G) ∈ H₁ := ⟨rfl, rfl⟩
    rw [h] at hm
    exact (by decide : (1 : ZMod 3) ≠ 0) hm.1
  have hH₁_card : Nat.card H₁ = 3 := by
    let e : H₁ ≃ ZMod 3 :=
      ⟨fun x ↦ x.1.1, fun a ↦ ⟨(a, 0, 0), rfl, rfl⟩,
       fun ⟨⟨_, _, _⟩, h1, h2⟩ ↦ Subtype.ext (Prod.ext rfl (Prod.ext h1.symm h2.symm)),
       fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_zmod]
  have hH₂_card : Nat.card H₂ = 3 := by
    let e : H₂ ≃ ZMod 3 :=
      ⟨fun x ↦ x.1.2.1, fun b ↦ ⟨(0, b, 0), rfl, rfl⟩,
       fun ⟨⟨_, _, _⟩, h1, h2⟩ ↦ Subtype.ext (Prod.ext h1.symm (Prod.ext rfl h2.symm)),
       fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_zmod]
  exact ⟨hcard, by decide, hvk, hmod, hrad, htors, ⟨11, rfl⟩, ⟨11 * 11 ^ 21, by ring⟩,
    H₁, H₂, hH_ne, hH₁_card, hH₂_card⟩

private lemma modEq_cancel_left_of_pos {k a b m : ℕ} (hk : 0 < k)
    (h : k * a ≡ k * b [MOD k * m]) : a ≡ b [MOD m] := by
  rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
  exact Nat.mul_left_cancel hk h

/-- **Erratum 3 (`main.tex` L606–624, rows 3 and 4)**:
- Row 3 `(3 * 5 * 11 ^ 7, 3 * 5 * 11)` fails `v ≡ k [MOD k * (k - 1)]` and `(v / k) % 3 = 2`
  (in fact `(v / k) % 3 = 1`).
- Row 4 `(3 * 2 ^ 21 * 7 ^ 3, 3 * 2 ^ 3 * 7)` fails `v ≡ k [MOD k * (k - 1)]` and `(v / k) % 3 = 2`
  (in fact `(v / k) % 3 = 1`). -/
theorem erratum_sec4_table_rows3_4 :
    let v₃ := 3 * 5 * 11 ^ 7
    let k₃ := 3 * 5 * 11
    let v₄ := 3 * 2 ^ 21 * 7 ^ 3
    let k₄ := 3 * 2 ^ 3 * 7
    (¬ v₃ ≡ k₃ [MOD k₃ * (k₃ - 1)] ∧ (v₃ / k₃) % 3 = 1 ∧ (v₃ / k₃) % 3 ≠ 2) ∧
    (¬ v₄ ≡ k₄ [MOD k₄ * (k₄ - 1)] ∧ (v₄ / k₄) % 3 = 1 ∧ (v₄ / k₄) % 3 ≠ 2) := by
  intro v₃ k₃ v₄ k₄
  have hv₃_eq : v₃ = k₃ * 11 ^ 6 := by change 3 * 5 * 11 ^ 7 = (3 * 5 * 11) * 11 ^ 6; ring
  have hv₃_div : v₃ / k₃ = 11 ^ 6 := by rw [hv₃_eq]; exact Nat.mul_div_cancel_left _ (by decide)
  have h11_6_mod3 : 11 ^ 6 % 3 = 1 := by
    have h11_2 : 11 ^ 2 ≡ 1 [MOD 3] := by decide
    have h := h11_2.pow 3
    rw [one_pow, show (11 ^ 2) ^ 3 = 11 ^ 6 by ring, Nat.ModEq,
      Nat.mod_eq_of_lt (by decide : 1 < 3)] at h
    exact h
  have hnot_row3 : ¬ v₃ ≡ k₃ [MOD k₃ * (k₃ - 1)] := by
    intro h
    have hk_eq : k₃ = 165 := by decide
    have hk1_eq : k₃ - 1 = 164 := by decide
    rw [hv₃_eq, hk1_eq, hk_eq] at h
    have h1 : 11 ^ 6 ≡ 1 [MOD 164] :=
      modEq_cancel_left_of_pos (by decide : 0 < 165) (by rwa [mul_one])
    have h11_3 : 11 ^ 3 ≡ 19 [MOD 164] := by decide
    have h11_6 : 11 ^ 6 ≡ 33 [MOD 164] := by
      have hs := h11_3.pow 2
      have h361 : 19 ^ 2 ≡ 33 [MOD 164] := by decide
      rw [show (11 ^ 3) ^ 2 = 11 ^ 6 by ring] at hs
      exact hs.trans h361
    have hbad : 33 ≡ 1 [MOD 164] := h11_6.symm.trans h1
    exact absurd hbad (by decide)
  have hv₄_eq : v₄ = k₄ * (2 ^ 18 * 7 ^ 2) := by
    change 3 * 2 ^ 21 * 7 ^ 3 = (3 * 2 ^ 3 * 7) * (2 ^ 18 * 7 ^ 2); ring
  have hv₄_div : v₄ / k₄ = 2 ^ 18 * 7 ^ 2 := by
    rw [hv₄_eq]; exact Nat.mul_div_cancel_left _ (by decide)
  have hrow4_mod3 : (2 ^ 18 * 7 ^ 2) % 3 = 1 := by
    have h2_2 : 2 ^ 2 ≡ 1 [MOD 3] := by decide
    have h2_18 : 2 ^ 18 ≡ 1 [MOD 3] := by
      have hp := h2_2.pow 9
      rw [one_pow, show (2 ^ 2) ^ 9 = 2 ^ 18 by ring] at hp
      exact hp
    have h7_2 : 7 ^ 2 ≡ 1 [MOD 3] := by decide
    have hm := h2_18.mul h7_2
    rw [one_mul, Nat.ModEq, Nat.mod_eq_of_lt (by decide : 1 < 3)] at hm
    exact hm
  have hnot_row4 : ¬ v₄ ≡ k₄ [MOD k₄ * (k₄ - 1)] := by
    intro h
    have hk_eq : k₄ = 168 := by decide
    have hk1_eq : k₄ - 1 = 167 := by decide
    rw [hv₄_eq, hk1_eq, hk_eq] at h
    have h1 : 2 ^ 18 * 7 ^ 2 ≡ 1 [MOD 167] :=
      modEq_cancel_left_of_pos (by decide : 0 < 168) (by rwa [mul_one])
    have h2_9 : 2 ^ 9 ≡ 11 [MOD 167] := by decide
    have h2_18 : 2 ^ 18 ≡ 121 [MOD 167] := by
      have hs := h2_9.pow 2
      have h121 : 11 ^ 2 ≡ 121 [MOD 167] := by decide
      rw [show (2 ^ 9) ^ 2 = 2 ^ 18 by ring] at hs
      exact hs.trans h121
    have hprod : 2 ^ 18 * 7 ^ 2 ≡ 84 [MOD 167] := by
      have hm := h2_18.mul_right (7 ^ 2)
      have h84 : 121 * 7 ^ 2 ≡ 84 [MOD 167] := by decide
      exact hm.trans h84
    have hbad : 84 ≡ 1 [MOD 167] := hprod.symm.trans h1
    exact absurd hbad (by decide)
  exact ⟨⟨hnot_row3, hv₃_div ▸ h11_6_mod3, by rw [hv₃_div, h11_6_mod3]; decide⟩,
    ⟨hnot_row4, hv₄_div ▸ hrow4_mod3, by rw [hv₄_div, hrow4_mod3]; decide⟩⟩

end Erratum2And3Section4

section Erratum4HardCase

/-- **Erratum 4 (`main.tex` L666–670, Corollary 4.4)**: For every `n ≥ 2`, `o = n ^ 2 - n` and
`i = 1` satisfy `1 ≤ i ≤ (n ^ 2 - n) / o` and nontriviality `2 ^ n * 3 < 2 ^ (o * i + n) * 3`
consistent with Theorem 4.3, yet `¬ (o < n ^ 2 - n)`. -/
theorem erratum_cor44_equality_i_one {n : ℕ} (hn : 2 ≤ n) :
    let o := n ^ 2 - n
    let i := 1
    1 ≤ i ∧ i ≤ (n ^ 2 - n) / o ∧ 2 ^ n * 3 < 2 ^ (o * i + n) * 3 ∧ ¬ (o < n ^ 2 - n) := by
  intro o i
  have ho_pos : 0 < o := by
    have h4 : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
    change 0 < n ^ 2 - n
    rw [sq]
    omega
  have hdiv : (n ^ 2 - n) / o = 1 := Nat.div_self ho_pos
  have hexp : n < o * i + n := by
    change n < o * 1 + n
    omega
  have hpow : 2 ^ n < 2 ^ (o * i + n) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hexp
  exact ⟨le_rfl, by rw [hdiv], Nat.mul_lt_mul_of_pos_right hpow (by decide), lt_irrefl _⟩

/-- **Erratum 4 (`main.tex` L680, Remark)**: For every `n ≥ 2`, `k = 2 ^ n * 3` has NO prime
factor `p > (n ^ 2 - n) ^ 2` (every prime divisor of `2 ^ n * 3` is `2` or `3`, while
`4 ≤ (n ^ 2 - n) ^ 2`); the remark intended `k - 1 = 2 ^ n * 3 - 1`, which at `n = 2` has the
prime factor `11 > (2 ^ 2 - 2) ^ 2 = 4`. -/
theorem erratum_rem45_prime_factor_k_false :
    (∀ n ≥ 2, ¬ ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n * 3 ∧ (n ^ 2 - n) ^ 2 < p) ∧
      (Nat.Prime 11 ∧ 11 ∣ 2 ^ 2 * 3 - 1 ∧ (2 ^ 2 - 2) ^ 2 < 11) := by
  refine ⟨?_, ⟨by decide, by decide, by decide⟩⟩
  rintro n hn ⟨p, hp, hpk, hgt⟩
  have hpor : p = 2 ∨ p = 3 := by
    rcases hp.dvd_mul.mp hpk with hp2n | hp3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2n))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3)
  have hsub : 2 ≤ n ^ 2 - n := by
    have hmul : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
    rw [sq]
    omega
  have hsq : 4 ≤ (n ^ 2 - n) ^ 2 := by
    have hmul := Nat.mul_le_mul hsub hsub
    simpa [sq] using hmul
  omega

end Erratum4HardCase

section Erratum5SingleSubspace

private def embedHead {F : Type*} [Zero F] {n m : ℕ} (_ : n ≤ m) (x : Fin n → F) :
    Fin m → F :=
  fun i ↦ if h : i.1 < n then x ⟨i.1, h⟩ else 0

private lemma embedHead_inj {F : Type*} [Zero F] {n m : ℕ} (hn : n ≤ m) :
    Function.Injective (embedHead (F := F) hn) := by
  intro x y h
  ext j
  have h1 := congrFun h ⟨j.1, j.isLt.trans_le hn⟩
  simpa [embedHead, j.isLt] using h1

private def embedHeadEmb {F : Type*} [Zero F] {n m : ℕ} (hn : n ≤ m) :
    (Fin n → F) ↪ (Fin m → F) :=
  ⟨embedHead hn, embedHead_inj hn⟩

private lemma embedHead_apply_ge {F : Type*} [Zero F] {n m : ℕ} (hn : n ≤ m)
    (x : Fin n → F) {i : Fin m} (hi : n ≤ i.1) : embedHead hn x i = 0 := by
  dsimp [embedHead]
  rw [dite_eq_right]
  intro hlt
  omega

private lemma embedHead_add {F : Type*} [AddZeroClass F] {n m : ℕ} (hn : n ≤ m)
    (x y : Fin n → F) : embedHead hn (x + y) = embedHead hn x + embedHead hn y := by
  ext i
  simp only [embedHead, Pi.add_apply]
  split_ifs <;> simp

private lemma embedHead_smul {F : Type*} [Field F] {n m : ℕ} (hn : n ≤ m)
    (t : F) (x : Fin n → F) : embedHead hn (t • x) = t • embedHead hn x := by
  ext i
  simp only [embedHead, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma exists_embedHead_of_tail_zero {F : Type*} [Zero F] {n m : ℕ} (hn : n ≤ m)
    {v : Fin m → F} (hv : ∀ i : Fin m, n ≤ i.1 → v i = 0) :
    ∃ x : Fin n → F, embedHead hn x = v := by
  refine ⟨fun j ↦ v ⟨j.1, j.isLt.trans_le hn⟩, ?_⟩
  ext i
  dsimp [embedHead]
  split_ifs with h
  · rfl
  · exact (hv i (by omega)).symm

private lemma affineLineFinset_map_embedHead {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n m : ℕ} (hn : n ≤ m) (a v : Fin n → F) :
    (Finset.affineLineFinset F a v).map (embedHeadEmb hn) =
      Finset.affineLineFinset F (embedHead hn a) (embedHead hn v) := by
  ext y
  simp only [Finset.mem_map, Finset.mem_affineLineFinset_iff, embedHeadEmb,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by rw [embedHead_add, embedHead_smul]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨a + t • v, ⟨t, rfl⟩, by rw [embedHead_add, embedHead_smul]⟩

/-- The single-subspace block replacement family on `Fin m → F` (`main.tex` L812–815): replaces
only the lines of `AG(m, q)` contained in the `n`-dimensional subspace
`V₀ = {v | v_i = 0 for i ≥ n}` with the lifted blocks of `ℬ₀`. -/
def singleSubspaceReplace (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n m : ℕ} (hn : n ≤ m) (ℬ₀ : Finset (Finset (Fin n → F))) :
    Finset (Finset (Fin m → F)) :=
  let V₀ : Finset (Fin m → F) := (Finset.univ : Finset (Fin n → F)).map (embedHeadEmb hn)
  ℬ₀.map (Finset.mapEmbedding (embedHeadEmb hn)).toEmbedding ∪
    (Finset.affineLines F (Fin m → F)).filter (fun L ↦ ¬ L ⊆ V₀)

/-- Definitional unfolding of `singleSubspaceReplace`. -/
lemma singleSubspaceReplace_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n m : ℕ} (hn : n ≤ m) (ℬ₀ : Finset (Finset (Fin n → F))) :
    let emb : (Fin n → F) ↪ (Fin m → F) :=
      ⟨fun x i ↦ if h : i.1 < n then x ⟨i.1, h⟩ else 0,
        fun _ _ h ↦ funext fun j ↦ by
          simpa [j.isLt] using congrFun h ⟨j.1, j.isLt.trans_le hn⟩⟩
    singleSubspaceReplace F hn ℬ₀ =
      ℬ₀.map (Finset.mapEmbedding emb).toEmbedding ∪
        (Finset.affineLines F (Fin m → F)).filter
          (fun L ↦ ¬ L ⊆ (Finset.univ : Finset (Fin n → F)).map emb) := by
  rfl

/-- **Erratum 5 (`main.tex` L812–815, general)**: Replacing ONLY the lines of `AG(m, q)` inside
the single subspace `V₀ = {x | x_i = 0 for i ≥ n}` (`n < m`, with `1 ≤ n` forced by
`hℬ₀`) with a `2-(|F|^n, |F|, 1)` design `ℬ₀ ≠ Finset.affineLines F (Fin n → F)` breaks
`(Fin m → F)`-regularity. -/
theorem erratum_prop61_singleSubspace_not_regular {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n m : ℕ} (hnm : n < m) {ℬ₀ : Finset (Finset (Fin n → F))}
    (hℬ₀ : IsSteinerTwoDesign ℬ₀ (Fintype.card F ^ n) (Fintype.card F))
    (hne : ℬ₀ ≠ Finset.affineLines F (Fin n → F)) :
    ¬ (singleSubspaceReplace F hnm.le ℬ₀).IsGroupRegular (Fin m → F) := by
  intro hreg
  rw [Finset.isGroupRegular_iff] at hreg
  change ∀ B ∈ ℬ₀.map (Finset.mapEmbedding (embedHeadEmb hnm.le)).toEmbedding ∪
      (Finset.affineLines F (Fin m → F)).filter
        (fun L ↦ ¬ L ⊆ (Finset.univ : Finset (Fin n → F)).map (embedHeadEmb hnm.le)),
      ∀ g : Fin m → F, B.image (· + g) ∈
        ℬ₀.map (Finset.mapEmbedding (embedHeadEmb hnm.le)).toEmbedding ∪
          (Finset.affineLines F (Fin m → F)).filter
            (fun L ↦ ¬ L ⊆ (Finset.univ : Finset (Fin n → F)).map (embedHeadEmb hnm.le)) at hreg
  let V₀ : Finset (Fin m → F) := (Finset.univ : Finset (Fin n → F)).map (embedHeadEmb hnm.le)
  let i₀ : Fin m := ⟨n, hnm⟩
  let e_n : Fin m → F := fun i ↦ if i.1 = n then 1 else 0
  have he_n_i₀ : e_n i₀ = 1 := by simp [e_n, i₀]
  have hV₀_zero : ∀ v ∈ V₀, v i₀ = 0 := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩
    exact embedHead_apply_ge hnm.le x (le_refl n)
  have hV₀_tail : ∀ {B : Finset (Fin m → F)}, B ⊆ V₀ →
      ∀ v ∈ B, ∀ i : Fin m, n ≤ i.1 → v i = 0 := by
    intro B hsub v hv i hi
    rcases Finset.mem_map.mp (hsub hv) with ⟨x, _, rfl⟩
    exact embedHead_apply_ge hnm.le x hi
  by_cases hsub : ℬ₀ ⊆ Finset.affineLines F (Fin n → F)
  · have hex : ∃ L₀ ∈ Finset.affineLines F (Fin n → F), L₀ ∉ ℬ₀ := by
      by_contra hno
      push Not at hno
      exact hne (Finset.Subset.antisymm hsub hno)
    rcases hex with ⟨L₀, hL₀_ag, hL₀_not⟩
    rcases Finset.mem_affineLines_iff.mp hL₀_ag with ⟨a₀, w₀, hw₀, rfl⟩
    let L : Finset (Fin m → F) :=
      (Finset.affineLineFinset F a₀ w₀).map (embedHeadEmb hnm.le)
    have hL_ag : L ∈ Finset.affineLines F (Fin m → F) := by
      dsimp only [L]
      rw [affineLineFinset_map_embedHead]
      exact Finset.mem_affineLines_iff.mpr
        ⟨embedHead hnm.le a₀, embedHead hnm.le w₀,
          fun h0 ↦ hw₀ (embedHead_inj hnm.le (h0.trans (by ext i; simp [embedHead]))), rfl⟩
    have hL_sub_V₀ : L ⊆ V₀ := fun y hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩
      exact Finset.mem_map_of_mem _ (Finset.mem_univ z)
    let L' := L.image (· + e_n)
    have hL'_ag : L' ∈ Finset.affineLines F (Fin m → F) :=
      Finset.isGroupRegular_iff.mp (isGroupRegular_affineLines F (Fin m → F)) L hL_ag e_n
    have hL'_not_sub : ¬ L' ⊆ V₀ := by
      intro hL'V
      have ha_mem : embedHead hnm.le a₀ + e_n ∈ L' :=
        Finset.mem_image_of_mem _
          (Finset.mem_map_of_mem _ (Finset.mem_affineLineFinset_self F a₀ w₀))
      have h0 : (embedHead hnm.le a₀ + e_n) i₀ = 0 := hV₀_zero _ (hL'V ha_mem)
      rw [Pi.add_apply, embedHead_apply_ge hnm.le a₀ le_rfl, zero_add, he_n_i₀] at h0
      exact one_ne_zero h0
    have hL'_mem : L' ∈ ℬ₀.map (Finset.mapEmbedding (embedHeadEmb hnm.le)).toEmbedding ∪
        (Finset.affineLines F (Fin m → F)).filter (fun M ↦ ¬ M ⊆ V₀) :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hL'_ag, hL'_not_sub⟩))
    have hback := hreg L' hL'_mem (-e_n)
    have hback_eq : L'.image (· + (-e_n)) = L := by
      ext y
      simp only [L', Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hy
        exact ⟨y + e_n, ⟨y, hy, rfl⟩, by simp⟩
    rw [hback_eq, Finset.mem_union, Finset.mem_map, Finset.mem_filter] at hback
    rcases hback with ⟨B₀, hB₀, hB₀_eq⟩ | ⟨_, hnot⟩
    · have hinj : B₀ = Finset.affineLineFinset F a₀ w₀ :=
        Finset.map_injective (embedHeadEmb hnm.le) hB₀_eq
      exact hL₀_not (hinj ▸ hB₀)
    · exact hnot hL_sub_V₀
  · have hex : ∃ B₀ ∈ ℬ₀, B₀ ∉ Finset.affineLines F (Fin n → F) := by
      rw [Finset.not_subset] at hsub
      exact hsub
    rcases hex with ⟨B₀, hB₀_mem, hB₀_not⟩
    let B : Finset (Fin m → F) := B₀.map (embedHeadEmb hnm.le)
    have hB_mem : B ∈ ℬ₀.map (Finset.mapEmbedding (embedHeadEmb hnm.le)).toEmbedding ∪
        (Finset.affineLines F (Fin m → F)).filter (fun M ↦ ¬ M ⊆ V₀) :=
      Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨B₀, hB₀_mem, rfl⟩))
    have hB'_mem := hreg B hB_mem e_n
    rw [Finset.mem_union, Finset.mem_map, Finset.mem_filter] at hB'_mem
    have hB₀_ne : B₀.Nonempty := Finset.card_pos.mp (by
      rw [hℬ₀.isBIBD.card_block hB₀_mem]
      exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hℬ₀.two_le_k)
    rcases hB'_mem with ⟨B₁, _, hB₁_eq⟩ | ⟨hB'_ag, _⟩
    · obtain ⟨x₀, hx₀⟩ := hB₀_ne
      have hB₁_eq' : B₁.map (embedHeadEmb hnm.le) = B.image (· + e_n) := hB₁_eq
      have hx₀' : embedHead hnm.le x₀ + e_n ∈ B₁.map (embedHeadEmb hnm.le) := by
        rw [hB₁_eq']
        exact Finset.mem_image_of_mem _ (Finset.mem_map_of_mem _ hx₀)
      have hB₁_sub : B₁.map (embedHeadEmb hnm.le) ⊆ V₀ := fun y hy ↦ by
        rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩
        exact Finset.mem_map_of_mem _ (Finset.mem_univ z)
      have h0 : (embedHead hnm.le x₀ + e_n) i₀ = 0 := hV₀_zero _ (hB₁_sub hx₀')
      rw [Pi.add_apply, embedHead_apply_ge hnm.le x₀ le_rfl, zero_add, he_n_i₀] at h0
      exact one_ne_zero h0
    · have hB_ag : B ∈ Finset.affineLines F (Fin m → F) := by
        have hback :=
          Finset.isGroupRegular_iff.mp (isGroupRegular_affineLines F (Fin m → F)) _ hB'_ag (-e_n)
        have hback_eq : (B.image (· + e_n)).image (· + (-e_n)) = B := by
          ext y
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            simpa using hz
          · intro hy
            exact ⟨y + e_n, ⟨y, hy, rfl⟩, by simp⟩
        rwa [hback_eq] at hback
      rcases Finset.mem_affineLines_iff.mp hB_ag with ⟨a, w, hw, haw⟩
      have hB_sub_V₀ : B ⊆ V₀ := fun y hy ↦ by
        rcases Finset.mem_map.mp hy with ⟨z, _, rfl⟩
        exact Finset.mem_map_of_mem _ (Finset.mem_univ z)
      have ha_tail : ∀ i : Fin m, n ≤ i.1 → a i = 0 :=
        hV₀_tail hB_sub_V₀ a (haw ▸ Finset.mem_affineLineFinset_self F a w)
      have haw_tail : ∀ i : Fin m, n ≤ i.1 → (a + w) i = 0 :=
        hV₀_tail hB_sub_V₀ (a + w) (haw ▸ Finset.add_mem_affineLineFinset F a w)
      have hw_tail : ∀ i : Fin m, n ≤ i.1 → w i = 0 := fun i hi ↦ by
        have h1 := haw_tail i hi
        rw [Pi.add_apply, ha_tail i hi, zero_add] at h1
        exact h1
      obtain ⟨a₀, ha₀⟩ := exists_embedHead_of_tail_zero hnm.le ha_tail
      obtain ⟨w₀, hw₀_eq⟩ := exists_embedHead_of_tail_zero hnm.le hw_tail
      have hw₀_ne : w₀ ≠ 0 := by
        rintro rfl
        apply hw
        rw [← hw₀_eq]
        ext i
        simp [embedHead]
      have hline_eq : (Finset.affineLineFinset F a₀ w₀).map (embedHeadEmb hnm.le) = B := by
        rw [affineLineFinset_map_embedHead, ha₀, hw₀_eq, haw]
      have hB₀_eq : B₀ = Finset.affineLineFinset F a₀ w₀ :=
        Finset.map_injective (embedHeadEmb hnm.le) hline_eq.symm
      exact hB₀_not (hB₀_eq ▸ Finset.mem_affineLines_iff.mpr ⟨a₀, w₀, hw₀_ne, rfl⟩)

private lemma ringEquiv_zmod_five_of_card {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 5) : Nonempty (ZMod 5 ≃+* F) := by
  obtain ⟨e, hp_prime, hcard_pow⟩ := FiniteField.card F (ringChar F)
  have hrc : ringChar F = 5 := by
    have hdvd : ringChar F ∣ 5 := hcard ▸ hcard_pow ▸ dvd_pow_self (ringChar F) e.pos.ne'
    exact (Nat.prime_dvd_prime_iff_eq hp_prime (by decide : Nat.Prime 5)).mp hdvd
  have h5zero : (5 : F) = 0 :=
    (CharP.cast_eq_zero_iff F (ringChar F) 5).mpr (by rw [hrc])
  let f : ZMod 5 →+* F :=
    { toFun := fun x ↦ (x.val : F)
      map_one' := by rw [ZMod.val_one, Nat.cast_one]
      map_mul' := fun x y ↦ by
        have hm : x.val * y.val = 5 * (x.val * y.val / 5) + (x * y).val := by
          rw [ZMod.val_mul, Nat.div_add_mod]
        have hc := congrArg (Nat.cast (R := F)) hm
        push_cast at hc
        rw [h5zero, zero_mul, zero_add] at hc
        exact hc.symm
      map_zero' := by simp
      map_add' := fun x y ↦ by
        have ha : x.val + y.val = 5 * ((x.val + y.val) / 5) + (x + y).val := by
          rw [ZMod.val_add, Nat.div_add_mod]
        have hc := congrArg (Nat.cast (R := F)) ha
        push_cast at hc
        rw [h5zero, zero_mul, zero_add] at hc
        exact hc.symm }
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, by rw [ZMod.card, hcard]⟩
  exact ⟨RingEquiv.ofBijective f hbij⟩

/-- **Erratum 5 (`main.tex` L812–815, concrete `(ZMod 5, 3, 4)` witness)**: There exists an
anomalous `2-(5^3, 5, 1)` design `ℬ₀` on `Fin 3 → ZMod 5` whose single-subspace replacement
`singleSubspaceReplace (ZMod 5) (Nat.le_succ 3) ℬ₀` on `Fin 4 → ZMod 5` fails
`Finset.IsGroupRegular (Fin 4 → ZMod 5)`. -/
theorem erratum_prop61_witness_5_3_4 :
    ∃ ℬ₀ : Finset (Finset (Fin 3 → ZMod 5)),
      IsAnomalousDesign (ZMod 5) 3 ℬ₀ ∧
      ¬ (singleSubspaceReplace (ZMod 5) (Nat.le_succ 3) ℬ₀).IsGroupRegular
        (Fin 4 → ZMod 5) := by
  classical
  obtain ⟨F, _, _, ℬ₁, hF5, hAnom₁⟩ := existsAnomalousDesign_iff.mp thm_anomalous_125_5_1
  let _ := Classical.decEq F
  obtain ⟨e⟩ := ringEquiv_zmod_five_of_card hF5
  let π : (Fin 3 → ZMod 5) ≃+ (Fin 3 → F) :=
    { toFun := fun v i ↦ e (v i)
      invFun := fun w i ↦ e.symm (w i)
      left_inv := fun v ↦ by ext i; exact e.symm_apply_apply (v i)
      right_inv := fun w ↦ by ext i; exact e.apply_symm_apply (w i)
      map_add' := fun u v ↦ by ext i; exact map_add e (u i) (v i) }
  let ℬ₀ : Finset (Finset (Fin 3 → ZMod 5)) :=
    ℬ₁.map (Finset.mapEmbedding π.symm.toEmbedding).toEmbedding
  have hst₀ : IsSteinerTwoDesign ℬ₀ (Fintype.card (ZMod 5) ^ 3) (Fintype.card (ZMod 5)) := by
    have hcard_eq : Fintype.card (ZMod 5) = Fintype.card F := (ZMod.card 5).trans hF5.symm
    rw [hcard_eq]
    exact (equiv_isSteinerTwoDesign_map_iff π.symm.toEquiv).mpr hAnom₁.isSteinerTwoDesign
  have hsup₀ : ℬ₀.IsSuperRegular (Fin 3 → ZMod 5) :=
    (AddEquiv.isSuperRegular_map_iff π.symm).mpr hAnom₁.isSuperRegular
  have hπ_line : ∀ a v : Fin 3 → ZMod 5,
      (Finset.affineLineFinset (ZMod 5) a v).map π.toEmbedding =
        Finset.affineLineFinset F (π a) (π v) := by
    intro a v
    ext y
    simp only [Finset.mem_map, Finset.mem_affineLineFinset_iff, AddEquiv.toEquiv_eq_coe,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨e t, ?_⟩
      ext i
      simp [π, map_add, map_mul]
    · rintro ⟨s, rfl⟩
      refine ⟨a + e.symm s • v, ⟨e.symm s, rfl⟩, ?_⟩
      ext i
      simp [π, map_add, map_mul]
  have hlines_map :
      (Finset.affineLines (ZMod 5) (Fin 3 → ZMod 5)).map
          (Finset.mapEmbedding π.toEmbedding).toEmbedding =
        Finset.affineLines F (Fin 3 → F) := by
    ext B
    simp only [Finset.mem_map, Finset.mem_affineLines_iff,
      Finset.mapEmbedding_apply, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨a, v, hv, rfl⟩, rfl⟩
      exact ⟨π a, π v, fun h0 ↦ hv (π.injective (h0.trans (map_zero π).symm)),
        (hπ_line a v).symm⟩
    · rintro ⟨a, v, hv, rfl⟩
      refine ⟨Finset.affineLineFinset (ZMod 5) (π.symm a) (π.symm v),
        ⟨π.symm a, π.symm v, fun h0 ↦ hv (π.symm.injective (h0.trans (map_zero π.symm).symm)),
          rfl⟩, ?_⟩
      rw [hπ_line, π.apply_symm_apply, π.apply_symm_apply]
  have hnot_iso : ¬ ∃ φ : (Fin 3 → ZMod 5) ≃ (Fin 3 → ZMod 5),
      ℬ₀.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding =
        Finset.affineLines (ZMod 5) (Fin 3 → ZMod 5) := by
    rintro ⟨φ, hφ⟩
    let ψ : (Fin 3 → F) ≃ (Fin 3 → F) := (π.symm.toEquiv.trans φ).trans π.toEquiv
    have hmap : ℬ₁.map (Finset.mapEmbedding ψ.toEmbedding).toEmbedding =
        Finset.affineLines F (Fin 3 → F) := by
      calc ℬ₁.map (Finset.mapEmbedding ψ.toEmbedding).toEmbedding
          = (ℬ₀.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding).map
              (Finset.mapEmbedding π.toEmbedding).toEmbedding := by
            ext B
            simp only [ℬ₀, Finset.mem_map, RelEmbedding.coe_toEmbedding]
            constructor
            · rintro ⟨B₁, hB₁, rfl⟩
              refine ⟨(Finset.mapEmbedding φ.toEmbedding)
                  ((Finset.mapEmbedding π.symm.toEmbedding) B₁),
                ⟨Finset.mapEmbedding π.symm.toEmbedding B₁, ⟨B₁, hB₁, rfl⟩, rfl⟩, ?_⟩
              ext x
              simp only [Finset.mapEmbedding_apply, Finset.mem_map, Equiv.coe_toEmbedding, ψ,
                Equiv.trans_apply, AddEquiv.toEquiv_eq_coe]
              constructor
              · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
                exact ⟨a, ha, rfl⟩
              · rintro ⟨a, ha, rfl⟩
                exact ⟨φ (π.symm a), ⟨π.symm a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨_, ⟨B₁, hB₁, rfl⟩, rfl⟩, rfl⟩
              refine ⟨B₁, hB₁, ?_⟩
              ext x
              simp only [Finset.mapEmbedding_apply, Finset.mem_map, Equiv.coe_toEmbedding, ψ,
                Equiv.trans_apply, AddEquiv.toEquiv_eq_coe]
              constructor
              · rintro ⟨a, ha, rfl⟩
                exact ⟨φ (π.symm a), ⟨π.symm a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
              · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
                exact ⟨a, ha, rfl⟩
        _ = (Finset.affineLines (ZMod 5) (Fin 3 → ZMod 5)).map
              (Finset.mapEmbedding π.toEmbedding).toEmbedding := by rw [hφ]
        _ = Finset.affineLines F (Fin 3 → F) := hlines_map
    exact hAnom₁.not_iso_affineLines ⟨ψ, hmap⟩
  have hAnom₀ : IsAnomalousDesign (ZMod 5) 3 ℬ₀ :=
    isAnomalousDesign_iff.mpr ⟨hst₀, hsup₀, hnot_iso⟩
  have hne : ℬ₀ ≠ Finset.affineLines (ZMod 5) (Fin 3 → ZMod 5) := by
    intro heq
    apply hAnom₀.not_iso_affineLines
    refine ⟨Equiv.refl _, ?_⟩
    rw [← heq]
    ext B
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨B', hB', rfl⟩
      convert hB'
      ext x
      simp
    · intro hB
      refine ⟨B, hB, ?_⟩
      ext x
      simp
  exact ⟨ℬ₀, hAnom₀,
    erratum_prop61_singleSubspace_not_regular (by decide : 3 < 4)
      hAnom₀.isSteinerTwoDesign hne⟩

end Erratum5SingleSubspace

section Erratum6And7And8

/-- **Erratum 6 (`main.tex` L938, Lemma 7.1 sharpness)**: Over `ZMod 2` (`t = 1, lam = 1`) and
`ZMod 5` (`t = 1, lam = 2`), every hypothesis of Lemma 7.1 except `2 ≤ t ∨ 3 ≤ lam` holds (in
particular `t ^ 2 * lam ^ (2 * t) < |F|`), yet `¬ (2 * lam ^ (t - 1) < X.card)`. -/
theorem erratum_lem71_bp_t1_sharpness
    (c₂ : Fin 1 → ZMod 2) (γ₂ : Fin 1 → ZMod 1)
    (c₅ : Fin 1 → ZMod 5) (γ₅ : Fin 1 → ZMod 2) :
    let X₂ := (Finset.univ : Finset (ZMod 2)).filter fun x ↦
      ∀ i : Fin 1, x - c₂ i ∈ ExponentialSum.cyclotomicClass (ZMod 2) 1 1 (γ₂ i)
    let X₅ := (Finset.univ : Finset (ZMod 5)).filter fun x ↦
      ∀ i : Fin 1, x - c₅ i ∈ ExponentialSum.cyclotomicClass (ZMod 5) 2 2 (γ₅ i)
    (Fintype.card (ZMod 2) ≡ 1 [MOD 1] ∧ IsPrimitiveRoot (1 : ZMod 2) (Fintype.card (ZMod 2) - 1) ∧
      1 ^ 2 * 1 ^ (2 * 1) < Fintype.card (ZMod 2) ∧ ¬ (2 * 1 ^ (1 - 1) < X₂.card)) ∧
    (Fintype.card (ZMod 5) ≡ 1 [MOD 2] ∧ IsPrimitiveRoot (2 : ZMod 5) (Fintype.card (ZMod 5) - 1) ∧
      1 ^ 2 * 2 ^ (2 * 1) < Fintype.card (ZMod 5) ∧ ¬ (2 * 2 ^ (1 - 1) < X₅.card)) := by
  intro X₂ X₅
  have h2 := ExponentialSum.sharpness_filter_sub_mem_cyclotomicClass_zmod_two c₂ γ₂
  have h5 := ExponentialSum.sharpness_filter_sub_mem_cyclotomicClass_zmod_five c₅ γ₅
  have hr2 : IsPrimitiveRoot (1 : ZMod 2) (Fintype.card (ZMod 2) - 1) := by
    rw [ZMod.card]
    exact IsPrimitiveRoot.one
  have hr5 : IsPrimitiveRoot (2 : ZMod 5) (Fintype.card (ZMod 5) - 1) := by
    rw [ZMod.card, IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    rw [← Nat.div_add_mod l 4, pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 from by decide,
      one_pow, one_mul] at hl
    have hm : l % 4 < 4 := Nat.mod_lt l (by decide)
    have hl0 : l % 4 = 0 := by
      have hmod := l % 4
      interval_cases hm_val : l % 4
      · rfl
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
    exact Nat.dvd_of_mod_eq_zero hl0
  exact ⟨⟨by rw [ZMod.card]; decide, hr2, h2.1, not_lt.mpr h2.2.2⟩,
    ⟨by rw [ZMod.card]; decide, hr5, h5.1, not_lt.mpr h5.2.2⟩⟩

/-- **Erratum 7 (`main.tex` L1053, Theorem 7.3(ii) intermediate bound)**: For `G = ZMod 5`,
`S = Multiset.zmodFiveSDF`, `k = 5`, `lam = 4`, `s = 1`, the hypothesis
`|G| < 2 * lam ^ (2 * k - 5) * s` holds and `lam * |G| / s = k * (k - 1)`, YET
`2 * lam ^ (k - 4) = 8 < 20 = k * (k - 1)`, while `k * (k - 1) < 2 * lam ^ (2 * k - 4) = 8192`.
-/
theorem erratum_thm73ii_intermediate_bound :
    Multiset.zmodFiveSDF.IsAdditiveSDF 5 4 ∧
      Fintype.card (ZMod 5) < 2 * 4 ^ (2 * 5 - 5) * Multiset.zmodFiveSDF.card ∧
      4 * Fintype.card (ZMod 5) / Multiset.zmodFiveSDF.card = 5 * (5 - 1) ∧
      2 * 4 ^ (5 - 4) < 5 * (5 - 1) ∧
      5 * (5 - 1) < 2 * 4 ^ (2 * 5 - 4) := by
  refine ⟨Multiset.isAdditiveSDF_zmodFiveSDF, ?_, ?_, by decide, by decide⟩
  · rw [ZMod.card, Multiset.zmodFiveSDF_def, Multiset.card_singleton]
    decide
  · rw [ZMod.card, Multiset.zmodFiveSDF_def, Multiset.card_singleton]

/-- **Erratum 8 (`main.tex` L1204 & L1285, Theorem 8.2)**: At `k = 15`, `q = 5`, `r = 3`, the
formula `lam = (k - 1) * r ^ k = 14 * 3 ^ 15` satisfies `Nat.gcd 15 (14 * 3 ^ 15) = 3 ≠ 1`,
while the prime `5` satisfies `5 ∣ 15` and `¬ 5 ∣ 14 * 3 ^ 15`. -/
theorem erratum_thm82_gcd_not_one :
    let k : ℕ := 15
    let lam : ℕ := (k - 1) * 3 ^ k
    Nat.gcd k lam = 3 ∧ Nat.gcd k lam ≠ 1 ∧ Nat.Prime 5 ∧ 5 ∣ k ∧ ¬ 5 ∣ lam := by
  intro k lam
  have h3_dvd : 3 ∣ Nat.gcd k lam := Nat.dvd_gcd (by decide)
    (dvd_mul_of_dvd_right (dvd_pow_self 3 (by decide : k ≠ 0)) 14)
  have hnot5_lam : ¬ 5 ∣ lam := by
    intro h5
    rcases (by decide : Nat.Prime 5).dvd_mul.mp h5 with h14 | hpow
    · exact absurd h14 (by decide)
    · exact absurd ((by decide : Nat.Prime 5).dvd_of_dvd_pow hpow) (by decide)
  have hgcd_eq : Nat.gcd k lam = 3 := by
    have hle15 : Nat.gcd k lam ∣ 15 := Nat.gcd_dvd_left k lam
    have hnot5 : ¬ 5 ∣ Nat.gcd k lam := fun h5 ↦ hnot5_lam (h5.trans (Nat.gcd_dvd_right k lam))
    obtain ⟨m, hm⟩ := h3_dvd
    have hm_dvd : m ∣ 5 := by
      rcases hle15 with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have h1 : 3 * 5 = 3 * (m * t) := by
        calc 3 * 5 = k := rfl
          _ = Nat.gcd k lam * t := ht
          _ = 3 * (m * t) := by rw [hm, mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h1
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hm_dvd with rfl | rfl
    · simpa using hm
    · exact False.elim (hnot5 (hm ▸ ⟨3, mul_comm 3 5⟩))
  exact ⟨hgcd_eq, by rw [hgcd_eq]; decide, by decide, by decide, hnot5_lam⟩

end Erratum6And7And8

section Erratum9Section9

private lemma multiset_bind_pair_eq {α β : Type*} (f g : α → β) (s : Multiset α) :
    (s.bind fun x ↦ ({f x, g x} : Multiset β)) = s.map f + s.map g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind, ih, Multiset.map_cons, Multiset.map_cons]
    change (f a ::ₘ g a ::ₘ 0) + (s.map f + s.map g) = (f a ::ₘ s.map f) + (g a ::ₘ s.map g)
    rw [← Multiset.singleton_add (f a) (g a ::ₘ 0), ← Multiset.singleton_add (g a) 0, add_zero,
      ← Multiset.singleton_add (f a) (s.map f), ← Multiset.singleton_add (g a) (s.map g)]
    ac_rfl

/-- **Erratum 9 (`main.tex` L1347, missing factor of `2` in `Δ₀`)**: For symmetric lifted blocks
`L h = {(0, 0)} ∪ ⋃ p ∈ A h, {(p.1, p.2), (p.1, -p.2)}` with `p.1 ≠ 0`, `p.2 ≠ 0`, and
injective first coordinate on each `A h` (`2 ≠ 0` in `F`), the `g = 0` second-coordinate
difference multiset `sdfLiftSecondDiff L 0` consists of `{±(2 * p.2)}` rather than `{±p.2}`. -/
theorem erratum_sec9_delta0_factor_two {G F : Type*} [AddCommGroup G] [Field F] [DecidableEq G]
    [DecidableEq F] (h2 : (2 : F) ≠ 0) {s : ℕ} (A : Fin s → Finset (G × F))
    (hA : ∀ h : Fin s, (∀ p ∈ A h, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ Set.InjOn Prod.fst (A h : Set (G × F))) :
    let L : Fin s → Finset (G × F) := fun h ↦
      insert (0, (0 : F)) ((A h).biUnion fun p ↦ {(p.1, p.2), (p.1, -p.2)})
    sdfLiftSecondDiff L 0 =
      ((Finset.univ : Finset (Fin s)).val.bind fun h ↦ (A h).val).bind
        (fun p ↦ ({2 * p.2, -(2 * p.2)} : Multiset F)) ∧
    ∀ y ∈ sdfLiftSecondDiff L 0,
      ∃ (h : Fin s) (p : G × F), p ∈ A h ∧ (y = 2 * p.2 ∨ y = -(2 * p.2)) := by
  intro L
  have hper : ∀ h : Fin s,
      ((((L h).offDiag.val).filter fun q ↦ q.1.1 - q.2.1 = 0).map fun q ↦ q.1.2 - q.2.2) =
        (A h).val.bind fun p ↦ ({2 * p.2, -(2 * p.2)} : Multiset F) := fun h ↦ by
    obtain ⟨hA_nz, hA_inj⟩ := hA h
    let fPos : G × F → (G × F) × (G × F) := fun p ↦ ((p.1, p.2), (p.1, -p.2))
    let fNeg : G × F → (G × F) × (G × F) := fun p ↦ ((p.1, -p.2), (p.1, p.2))
    have hinj_pos : Function.Injective fPos := fun p₁ p₂ hp ↦ by
      have hp1 := Prod.mk.inj (Prod.mk.inj hp).1
      exact Prod.ext hp1.1 hp1.2
    have hinj_neg : Function.Injective fNeg := fun p₁ p₂ hp ↦ by
      have hp1 := Prod.mk.inj (Prod.mk.inj hp).1
      exact Prod.ext hp1.1 (neg_inj.mp hp1.2)
    have hdisj : Disjoint ((A h).image fPos) ((A h).image fNeg) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_image.mp hq1 with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨p₂, hp₂A, hp₂⟩
      have hfst : p₂.1 = p₁.1 := congrArg (fun z ↦ z.1.1) hp₂
      have hp_eq : p₂ = p₁ := hA_inj hp₂A hp₁ hfst
      subst hp_eq
      have hsnd : -p₂.2 = p₂.2 := congrArg (fun z ↦ z.1.2) hp₂
      have h2p : (2 : F) * p₂.2 = 0 := by
        calc (2 : F) * p₂.2 = p₂.2 + p₂.2 := two_mul p₂.2
          _ = (-p₂.2) + p₂.2 := by rw [hsnd]
          _ = 0 := neg_add_cancel p₂.2
      exact (mul_ne_zero h2 (hA_nz p₂ hp₂A).2) h2p
    have hfilt_eq :
        (L h).offDiag.filter (fun q ↦ q.1.1 - q.2.1 = 0) =
          (A h).image fPos ∪ (A h).image fNeg := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hq1, hq2, hqne⟩, hsub0⟩
        have hfst_eq : q.1.1 = q.2.1 := sub_eq_zero.mp hsub0
        have hq1_bi : q.1 ∈ (A h).biUnion fun p ↦ ({(p.1, p.2), (p.1, -p.2)} : Finset _) := by
          rcases Finset.mem_insert.mp hq1 with h0 | hmem
          · exfalso
            have hq2_fst : q.2.1 = 0 := by rw [← hfst_eq, h0]
            rcases Finset.mem_insert.mp hq2 with h20 | h2mem
            · exact hqne (h0.trans h20.symm)
            · rcases Finset.mem_biUnion.mp h2mem with ⟨p, hp, hpq2⟩
              rcases Finset.mem_insert.mp hpq2 with heq | heq
              · exact (hA_nz p hp).1 (by rw [← congrArg Prod.fst heq, hq2_fst])
              · rw [Finset.mem_singleton] at heq
                exact (hA_nz p hp).1 (by rw [← congrArg Prod.fst heq, hq2_fst])
          · exact hmem
        have hq2_bi : q.2 ∈ (A h).biUnion fun p ↦ ({(p.1, p.2), (p.1, -p.2)} : Finset _) := by
          rcases Finset.mem_insert.mp hq2 with h0 | hmem
          · exfalso
            have hq1_fst : q.1.1 = 0 := by rw [hfst_eq, h0]
            rcases Finset.mem_biUnion.mp hq1_bi with ⟨p, hp, hpq1⟩
            rcases Finset.mem_insert.mp hpq1 with heq | heq
            · exact (hA_nz p hp).1 (by rw [← congrArg Prod.fst heq, hq1_fst])
            · rw [Finset.mem_singleton] at heq
              exact (hA_nz p hp).1 (by rw [← congrArg Prod.fst heq, hq1_fst])
          · exact hmem
        rcases Finset.mem_biUnion.mp hq1_bi with ⟨p₁, hp₁, hp₁_mem⟩
        rcases Finset.mem_biUnion.mp hq2_bi with ⟨p₂, hp₂, hp₂_mem⟩
        have hp₁_fst : q.1.1 = p₁.1 := by
          rcases Finset.mem_insert.mp hp₁_mem with heq | heq
          · rw [heq]
          · rw [Finset.mem_singleton] at heq; rw [heq]
        have hp₂_fst : q.2.1 = p₂.1 := by
          rcases Finset.mem_insert.mp hp₂_mem with heq | heq
          · rw [heq]
          · rw [Finset.mem_singleton] at heq; rw [heq]
        have hp_eq : p₁ = p₂ := hA_inj hp₁ hp₂ (hp₁_fst.symm.trans (hfst_eq.trans hp₂_fst))
        subst hp_eq
        rcases Finset.mem_insert.mp hp₁_mem with h1p | h1n
        · rcases Finset.mem_insert.mp hp₂_mem with h2p | h2n
          · exact False.elim (hqne (h1p.trans h2p.symm))
          · rw [Finset.mem_singleton] at h2n
            exact Or.inl ⟨p₁, hp₁, Prod.ext h1p.symm h2n.symm⟩
        · rw [Finset.mem_singleton] at h1n
          rcases Finset.mem_insert.mp hp₂_mem with h2p | h2n
          · exact Or.inr ⟨p₁, hp₁, Prod.ext h1n.symm h2p.symm⟩
          · rw [Finset.mem_singleton] at h2n
            exact False.elim (hqne (h1n.trans h2n.symm))
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · have hne : (p.1, p.2) ≠ (p.1, -p.2) := fun heq ↦ by
            have hsnd : p.2 = -p.2 := congrArg Prod.snd heq
            have h2p : (2 : F) * p.2 = 0 := by
              calc (2 : F) * p.2 = p.2 + p.2 := two_mul p.2
                _ = p.2 + (-p.2) := by rw [← hsnd]
                _ = 0 := add_neg_cancel p.2
            exact (mul_ne_zero h2 (hA_nz p hp).2) h2p
          refine ⟨⟨Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_insert_self _ _⟩),
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p, hp,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩), hne⟩, sub_self _⟩
        · have hne : (p.1, -p.2) ≠ (p.1, p.2) := fun heq ↦ by
            have hsnd : -p.2 = p.2 := congrArg Prod.snd heq
            have h2p : (2 : F) * p.2 = 0 := by
              calc (2 : F) * p.2 = p.2 + p.2 := two_mul p.2
                _ = (-p.2) + p.2 := by rw [hsnd]
                _ = 0 := neg_add_cancel p.2
            exact (mul_ne_zero h2 (hA_nz p hp).2) h2p
          refine ⟨⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p, hp,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩),
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_insert_self _ _⟩),
            hne⟩, sub_self _⟩
    have hval_eq :
        (((L h).offDiag.val).filter fun q ↦ q.1.1 - q.2.1 = 0) =
          (A h).val.map fPos + (A h).val.map fNeg := by
      rw [← Finset.filter_val, hfilt_eq, ← Finset.disjUnion_eq_union _ _ hdisj,
        Finset.disjUnion_val, Finset.image_val_of_injOn hinj_pos.injOn,
        Finset.image_val_of_injOn hinj_neg.injOn]
    rw [hval_eq, Multiset.map_add, Multiset.map_map, Multiset.map_map,
      multiset_bind_pair_eq (fun p ↦ 2 * p.2) (fun p ↦ -(2 * p.2)) (A h).val]
    congr 1
    · refine Multiset.map_congr rfl fun p _ ↦ ?_
      change p.2 - (-p.2) = 2 * p.2
      ring
    · refine Multiset.map_congr rfl fun p _ ↦ ?_
      change -p.2 - p.2 = -(2 * p.2)
      ring
  have hmain : sdfLiftSecondDiff L 0 =
      ((Finset.univ : Finset (Fin s)).val.bind fun h ↦ (A h).val).bind
        (fun p ↦ ({2 * p.2, -(2 * p.2)} : Multiset F)) := by
    rw [sdfLiftSecondDiff_eq, Multiset.bind_assoc]
    exact Multiset.bind_congr fun h _ ↦ hper h
  refine ⟨hmain, fun y hy ↦ ?_⟩
  rw [hmain, Multiset.mem_bind] at hy
  rcases hy with ⟨p, hp, hy_mem⟩
  rw [Multiset.mem_bind] at hp
  rcases hp with ⟨h, _, hpA⟩
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy_mem
  exact ⟨h, p, hpA, hy_mem⟩

/-- **Erratum 9 (`main.tex` L1347, `ZMod 43` order-`21` cyclotomic class counterexample)**:
In `ZMod 43` (`43 ≡ 1 [MOD 42]`), `3` is a primitive root of order `42`, the principal order-`21`
cyclotomic class `C_0^(21)` equals `{1, -1}`, so `1 ∈ C_0^(21)` yet `2 ∉ C_0^(21)` (and for
every `ℓ ∈ C_0^(21)`, `2 * ℓ ∉ C_0^(21)`). Moreover, lifting `Σ'` with `ℓ = 1` produces symmetric
zero-sum blocks `L_sig` where `2 ∈ sdfLiftSecondDiff L_sig 0`, `1 ∉ sdfLiftSecondDiff L_sig 0`,
and `2 ∉ C_0^(21)` while `1 ∈ C_0^(21)`. -/
theorem erratum_sec9_delta0_zmod43_counterexample :
    Fintype.card (ZMod 43) ≡ 1 [MOD 42] ∧
    IsPrimitiveRoot (3 : ZMod 43) (Fintype.card (ZMod 43) - 1) ∧
    ExponentialSum.cyclotomicClass (ZMod 43) 3 21 0 = {1, -1} ∧
    (1 : ZMod 43) ∈ ExponentialSum.cyclotomicClass (ZMod 43) 3 21 0 ∧
    (2 : ZMod 43) ∉ ExponentialSum.cyclotomicClass (ZMod 43) 3 21 0 ∧
    (∀ ℓ ∈ ExponentialSum.cyclotomicClass (ZMod 43) 3 21 0,
      2 * ℓ ∉ ExponentialSum.cyclotomicClass (ZMod 43) 3 21 0) ∧
    let supp : Fin 3 → Finset (ZMod 15) :=
      ![{1, 2, 3, 7, 9, 11, 12}, {1, 3, 4, 5, 7, 12, 13}, {1, 5, 8, 10, 11, 12, 13}]
    let A : Fin 3 → Finset (ZMod 15 × ZMod 43) := fun h ↦ (supp h).image fun x ↦ (x, 1)
    let L : Fin 3 → Finset (ZMod 15 × ZMod 43) := fun h ↦
      insert (0, (0 : ZMod 43)) ((A h).biUnion fun p ↦ {(p.1, p.2), (p.1, -p.2)})
    (∀ h : Fin 3, (L h).card = 15 ∧ ∑ x ∈ L h, x = 0) ∧
      (2 : ZMod 43) ∈ sdfLiftSecondDiff L 0 ∧
      (1 : ZMod 43) ∉ sdfLiftSecondDiff L 0 := by
  have hmod : Fintype.card (ZMod 43) ≡ 1 [MOD 42] := by rw [ZMod.card]; decide
  have hr : IsPrimitiveRoot (3 : ZMod 43) (Fintype.card (ZMod 43) - 1) := by
    rw [ZMod.card, IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    rw [← Nat.div_add_mod l 42, pow_add, pow_mul, show (3 : ZMod 43) ^ 42 = 1 from by decide,
      one_pow, one_mul] at hl
    by_contra hnot
    have hpos : 0 < l % 42 := Nat.pos_of_ne_zero fun h0 ↦ hnot (Nat.dvd_of_mod_eq_zero h0)
    have hlt : l % 42 < 42 := Nat.mod_lt l (by decide)
    have hbad : (3 : ZMod 43) ^ (l % 42) = 1 → False := by
      have hne : ∀ m : Fin 42, m.1 ≠ 0 → (3 : ZMod 43) ^ m.1 ≠ 1 := by decide
      intro heq
      exact hne ⟨l % 42, hlt⟩ hpos.ne' heq
    exact hbad hl
  have hC0 : ExponentialSum.cyclotomicClass (ZMod 43) 3 21 0 = {1, -1} := by
    ext y
    rw [ExponentialSum.mem_cyclotomicClass_iff, Finset.mem_insert, Finset.mem_singleton]
    simp only [ZMod.val_zero, pow_zero, one_mul]
    constructor
    · rintro ⟨u, rfl⟩
      have hu42 : u ^ 42 = 1 := by
        rw [show (42 : ℕ) = Fintype.card (ZMod 43)ˣ from by rw [Fintype.card_units, ZMod.card]]
        exact pow_card_eq_one
      have hsq : ((u : ZMod 43) ^ 21) ^ 2 = 1 := by
        rw [← pow_mul, show 21 * 2 = 42 from rfl, ← Units.val_pow_eq_pow_val, hu42,
          Units.val_one]
      exact sq_eq_one_iff.mp hsq
    · rintro (rfl | rfl)
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by decide⟩
  have h1_in : (1 : ZMod 43) ∈ ExponentialSum.cyclotomicClass (ZMod 43) 3 21 0 := by
    rw [hC0]; exact Finset.mem_insert_self _ _
  have h2_not : (2 : ZMod 43) ∉ ExponentialSum.cyclotomicClass (ZMod 43) 3 21 0 := by
    rw [hC0]; decide
  have h2mul : ∀ ℓ ∈ ExponentialSum.cyclotomicClass (ZMod 43) 3 21 0,
      2 * ℓ ∉ ExponentialSum.cyclotomicClass (ZMod 43) 3 21 0 := by
    intro ℓ hℓ
    rw [hC0] at hℓ ⊢
    rcases Finset.mem_insert.mp hℓ with rfl | hneg
    · decide
    · rw [Finset.mem_singleton.mp hneg]; decide
  refine ⟨hmod, hr, hC0, h1_in, h2_not, h2mul, ?_⟩
  intro supp A L
  have hA_prop :
      ∀ h : Fin 3,
        (∀ p ∈ A h, p.1 ≠ 0 ∧ p.2 ≠ 0) ∧ Set.InjOn Prod.fst (A h : Set (ZMod 15 × ZMod 43)) := by
    intro h
    refine ⟨?_, fun p₁ hp₁ p₂ hp₂ heq ↦ ?_⟩
    · intro p hp
      simp only [A, Finset.mem_image] at hp
      rcases hp with ⟨x, hx, rfl⟩
      refine ⟨?_, (by decide : (1 : ZMod 43) ≠ 0)⟩
      fin_cases h
      · exact (by decide : ∀ z ∈ ({1, 2, 3, 7, 9, 11, 12} : Finset (ZMod 15)), z ≠ 0) x hx
      · exact (by decide : ∀ z ∈ ({1, 3, 4, 5, 7, 12, 13} : Finset (ZMod 15)), z ≠ 0) x hx
      · exact (by decide : ∀ z ∈ ({1, 5, 8, 10, 11, 12, 13} : Finset (ZMod 15)), z ≠ 0) x hx
    · simp only [A, Finset.mem_coe, Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨x₁, _, rfl⟩
      rcases hp₂ with ⟨x₂, _, rfl⟩
      exact Prod.ext heq rfl
  have hfac := erratum_sec9_delta0_factor_two (by decide : (2 : ZMod 43) ≠ 0) A hA_prop
  dsimp only at hfac
  have h2_mem : (2 : ZMod 43) ∈ sdfLiftSecondDiff L 0 := by
    rw [hfac.1, Multiset.mem_bind]
    refine ⟨(1, 1), ?_, by simp⟩
    rw [Multiset.mem_bind]
    refine ⟨0, Finset.mem_val.mpr (Finset.mem_univ 0), Finset.mem_val.mpr ?_⟩
    exact Finset.mem_image_of_mem _ (by decide : (1 : ZMod 15) ∈ supp 0)
  have h1_not_mem : (1 : ZMod 43) ∉ sdfLiftSecondDiff L 0 := by
    intro h1
    obtain ⟨h, p, hpA, hp_eq⟩ := hfac.2 1 h1
    simp only [A, Finset.mem_image] at hpA
    rcases hpA with ⟨x, _, rfl⟩
    rcases hp_eq with hpos | hneg
    · dsimp only at hpos; exact absurd hpos (by decide)
    · dsimp only at hneg; exact absurd hneg (by decide)
  have hL_prop : ∀ h : Fin 3, (L h).card = 15 ∧ ∑ x ∈ L h, x = 0 := by
    intro h
    fin_cases h <;> decide
  exact ⟨hL_prop, h2_mem, h1_not_mem⟩

/-- **Erratum 9 (`main.tex` L1354, insufficient Lemma 7.1 threshold at `q = 5 ^ 30`)**:
While `6 ^ 2 * 21 ^ 12 < 5 ^ 30` holds, the `13`-constraint threshold `13 ^ 2 * 21 ^ 26` required
when choosing the symmetric coordinate pairs `±ℓ_j` satisfies `5 ^ 30 < 13 ^ 2 * 21 ^ 26`. -/
theorem erratum_sec9_q30_insufficient_bp :
    6 ^ 2 * 21 ^ 12 < 5 ^ 30 ∧ 5 ^ 30 < 13 ^ 2 * 21 ^ 26 := by
  have hlow : 6 ^ 2 * 21 ^ 12 < 5 ^ 30 := by
    have h21_2 : 21 ^ 2 < 5 ^ 4 := by decide
    have h21_12 : 21 ^ 12 < 5 ^ 24 := by
      have hpow := Nat.pow_lt_pow_left h21_2 (by decide : 6 ≠ 0)
      simpa only [← pow_mul] using hpow
    have h6_2 : 6 ^ 2 < 5 ^ 6 := by decide
    calc 6 ^ 2 * 21 ^ 12 < 6 ^ 2 * 5 ^ 24 :=
        Nat.mul_lt_mul_of_pos_left h21_12 (by decide)
      _ ≤ 5 ^ 6 * 5 ^ 24 := Nat.mul_le_mul_right _ h6_2.le
      _ = 5 ^ 30 := by rw [← pow_add]
  have hhigh : 5 ^ 30 < 13 ^ 2 * 21 ^ 26 := by
    have h5_9 : 5 ^ 9 < 21 ^ 5 := by decide
    have h5_27 : 5 ^ 27 < 21 ^ 15 := by
      have hpow := Nat.pow_lt_pow_left h5_9 (by decide : 3 ≠ 0)
      simpa only [← pow_mul] using hpow
    have h5_3 : 5 ^ 3 < 13 ^ 2 := by decide
    have h21_le : 21 ^ 15 ≤ 21 ^ 26 := Nat.pow_le_pow_right (by decide : 1 ≤ 21) (by decide)
    calc 5 ^ 30 = 5 ^ 3 * 5 ^ 27 := by rw [← pow_add]
      _ < 13 ^ 2 * 5 ^ 27 := Nat.mul_lt_mul_of_pos_right h5_3 (by positivity)
      _ ≤ 13 ^ 2 * 21 ^ 15 := Nat.mul_le_mul_left (13 ^ 2) h5_27.le
      _ ≤ 13 ^ 2 * 21 ^ 26 := Nat.mul_le_mul_left (13 ^ 2) h21_le
  exact ⟨hlow, hhigh⟩

/-- **Erratum 9 (`main.tex` L1354, negative Weil lower bound RHS at `|F| = 5 ^ 30`)**: For any
finite type `F` (e.g. the finite field `GaloisField 5 30`) of cardinality `5 ^ 30`, the
Buratti–Pasotti Weil lower bound RHS for `t = 13, lam = 21` is strictly negative. -/
theorem erratum_sec9_q30_weil_rhs_neg {F : Type*} [Fintype F]
    (hF : Fintype.card F = 5 ^ 30) :
    (Fintype.card F : ℝ) -
        (((13 * 21 - 13 - 21 : ℤ) : ℝ) * 21 ^ 12 + 1) * Real.sqrt (Fintype.card F) -
        13 * 21 ^ 12 < 0 := by
  have hsqrt : Real.sqrt (Fintype.card F : ℝ) = ((5 ^ 15 : ℕ) : ℝ) := by
    have hcard_r : (Fintype.card F : ℝ) = (((5 ^ 15 : ℕ) : ℝ)) ^ 2 := by
      rw [hF, show (30 : ℕ) = 15 * 2 by rfl, pow_mul, Nat.cast_pow]
    rw [hcard_r, Real.sqrt_sq (Nat.cast_nonneg _)]
  have h5_6 : 5 ^ 6 < 239 * 21 ^ 2 := by decide
  have h5_9 : 5 ^ 9 < 21 ^ 5 := by decide
  have h5_15_nat : 5 ^ 15 < 239 * 21 ^ 12 := by
    have h21_le : 21 ^ 7 ≤ 21 ^ 12 := Nat.pow_le_pow_right (by decide : 1 ≤ 21) (by decide)
    calc 5 ^ 15 = 5 ^ 6 * 5 ^ 9 := by rw [← pow_add]
      _ < (239 * 21 ^ 2) * 5 ^ 9 := Nat.mul_lt_mul_of_pos_right h5_6 (by positivity)
      _ < (239 * 21 ^ 2) * 21 ^ 5 := Nat.mul_lt_mul_of_pos_left h5_9 (by positivity)
      _ = 239 * 21 ^ 7 := by ring
      _ ≤ 239 * 21 ^ 12 := Nat.mul_le_mul_left 239 h21_le
  have h5_15_r : ((5 ^ 15 : ℕ) : ℝ) < (239 : ℝ) * (21 : ℝ) ^ 12 := by exact_mod_cast h5_15_nat
  have hcoeff : ((13 * 21 - 13 - 21 : ℤ) : ℝ) = 239 := by norm_num
  have hcard_sq : (Fintype.card F : ℝ) = ((5 ^ 15 : ℕ) : ℝ) * ((5 ^ 15 : ℕ) : ℝ) := by
    rw [hF, show (30 : ℕ) = 15 + 15 by rfl, pow_add, Nat.cast_mul]
  have hpos5 : (0 : ℝ) < ((5 ^ 15 : ℕ) : ℝ) := by positivity
  have hpos21 : (0 : ℝ) < 13 * (21 : ℝ) ^ 12 := by positivity
  have hdiff : ((5 ^ 15 : ℕ) : ℝ) - ((239 : ℝ) * (21 : ℝ) ^ 12 + 1) < 0 := by linarith
  have hprod : ((5 ^ 15 : ℕ) : ℝ) * (((5 ^ 15 : ℕ) : ℝ) - ((239 : ℝ) * (21 : ℝ) ^ 12 + 1)) < 0 :=
    mul_neg_of_pos_of_neg hpos5 hdiff
  rw [hsqrt, hcoeff]
  calc (Fintype.card F : ℝ) - ((239 : ℝ) * 21 ^ 12 + 1) * ((5 ^ 15 : ℕ) : ℝ) - 13 * 21 ^ 12
      = ((5 ^ 15 : ℕ) : ℝ) * (((5 ^ 15 : ℕ) : ℝ) - (239 * (21 : ℝ) ^ 12 + 1)) -
          13 * (21 : ℝ) ^ 12 := by rw [hcard_sq]; ring
    _ < 0 := by linarith

/-- Non-vacuity witness for `erratum_sec9_q30_weil_rhs_neg`: `GaloisField 5 30` has cardinality
`5 ^ 30` and strictly negative Weil lower bound RHS. -/
theorem erratum_sec9_q30_weil_rhs_neg_galoisField :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 5 ^ 30 ∧
      (Fintype.card F : ℝ) -
        (((13 * 21 - 13 - 21 : ℤ) : ℝ) * 21 ^ 12 + 1) * Real.sqrt (Fintype.card F) -
        13 * 21 ^ 12 < 0 := by
  let F := GaloisField 5 30
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 5 ^ 30 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 5 30 (by decide)]
  exact ⟨F, inferInstance, inferInstance, hcard, erratum_sec9_q30_weil_rhs_neg hcard⟩

end Erratum9Section9

section Erratum10Theorem103

/-- Explicit additive `(ZMod 4, 4, 48)`-strong difference family on `ZMod 4`:
`12 • {0, 1, 1, 2} + 3 • {0, 0, 2, 2} + 1 • {0, 0, 0, 0}`. -/
def erratumThm103SDF : Multiset (Multiset (ZMod 4)) :=
  12 • ({({0, 1, 1, 2} : Multiset (ZMod 4))} : Multiset (Multiset (ZMod 4))) +
    3 • ({({0, 0, 2, 2} : Multiset (ZMod 4))} : Multiset (Multiset (ZMod 4))) +
    1 • ({({0, 0, 0, 0} : Multiset (ZMod 4))} : Multiset (Multiset (ZMod 4)))

/-- Definitional unfolding of `erratumThm103SDF`. -/
lemma erratumThm103SDF_def :
    erratumThm103SDF =
      12 • ({({0, 1, 1, 2} : Multiset (ZMod 4))} : Multiset (Multiset (ZMod 4))) +
        3 • ({({0, 0, 2, 2} : Multiset (ZMod 4))} : Multiset (Multiset (ZMod 4))) +
        1 • ({({0, 0, 0, 0} : Multiset (ZMod 4))} : Multiset (Multiset (ZMod 4))) := by
  rfl

/-- `erratumThm103SDF` is an additive `(ZMod 4, 4, 48)`-strong difference family. -/
theorem erratumThm103SDF_isAdditiveSDF : erratumThm103SDF.IsAdditiveSDF 4 48 := by
  rw [Multiset.isAdditiveSDF_iff, Multiset.isStrongDiffFamily_iff]
  have h1 : (({0, 1, 1, 2} : Multiset (ZMod 4)).diffMultiset) =
      ({0, 0, 1, 1, 1, 1, 2, 2, 3, 3, 3, 3} : Multiset (ZMod 4)) := by
    rw [Multiset.diffMultiset_eq_sub]
    decide
  have h2 : (({0, 0, 2, 2} : Multiset (ZMod 4)).diffMultiset) =
      ({0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2} : Multiset (ZMod 4)) := by
    rw [Multiset.diffMultiset_eq_sub]
    decide
  have h3 : (({0, 0, 0, 0} : Multiset (ZMod 4)).diffMultiset) =
      Multiset.replicate 12 (0 : ZMod 4) := by
    rw [Multiset.diffMultiset_eq_sub]
    decide
  have hnsmul : ∀ (n : ℕ) (B : Multiset (ZMod 4)),
      (n • ({B} : Multiset (Multiset (ZMod 4)))).bind Multiset.diffMultiset =
        n • B.diffMultiset := fun n B ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, Multiset.add_bind, Multiset.singleton_bind, ih, succ_nsmul]
  refine ⟨⟨by decide, fun B hB ↦ ?_, ?_⟩, fun B hB ↦ ?_⟩
  · simp only [erratumThm103SDF_def, Multiset.mem_add, Multiset.mem_nsmul,
      Multiset.mem_singleton] at hB
    rcases hB with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide
  · rw [erratumThm103SDF_def, Multiset.add_bind, Multiset.add_bind, hnsmul, hnsmul, hnsmul,
      h1, h2, h3]
    decide
  · simp only [erratumThm103SDF_def, Multiset.mem_add, Multiset.mem_nsmul,
      Multiset.mem_singleton] at hB
    rcases hB with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide

/-- **Erratum 10 (`main.tex` L1388–1413, Theorem 10.3)**: `G = ZMod 4` has order `k = 4` (not
singly even) and admits the additive `(ZMod 4, 4, 48)`-SDF `erratumThm103SDF`, yet `G` is NOT
zero-sum (`∑ x : ZMod 4, x = 2 ≠ 0`) and for every finite additive group `H`, the subgroup
`leftZeroSubgroup (ZMod 4) H` (`ZMod 4 × {0}`) has nonzero sum and cannot appear in any
`IsAdditivePartialSpreadDF`. -/
theorem erratum_thm103_zmod4_sdf_not_zeroSum :
    Fintype.card (ZMod 4) = 4 ∧ ¬ IsSinglyEven 4 ∧
      erratumThm103SDF.IsAdditiveSDF 4 48 ∧ ¬ IsZeroSumGroup (ZMod 4) ∧
      ∀ (H : Type*) [AddCommGroup H] [Fintype H],
        ((by classical exact ∑ x : leftZeroSubgroup (ZMod 4) H, (x : ZMod 4 × H)) :
          ZMod 4 × H) ≠ 0 ∧
        ∀ (ℱ : Multiset (Finset (ZMod 4 × H))) (k lam : ℕ),
          ¬ AddSubgroup.IsAdditivePartialSpreadDF ℱ {leftZeroSubgroup (ZMod 4) H} k lam := by
  refine ⟨ZMod.card 4, by rw [isSinglyEven_iff]; decide, erratumThm103SDF_isAdditiveSDF, ?_, ?_⟩
  · rw [isZeroSumGroup_iff]
    decide
  · intro H _ _
    have hsum_ne :
        ((by classical exact ∑ x : leftZeroSubgroup (ZMod 4) H, (x : ZMod 4 × H)) :
          ZMod 4 × H) ≠ 0 := by
      intro hzero
      classical
      let e : leftZeroSubgroup (ZMod 4) H ≃ ZMod 4 :=
        ⟨fun x ↦ x.1.1, fun g ↦ ⟨(g, 0), mem_leftZeroSubgroup_iff.mpr rfl⟩,
         fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext rfl (mem_leftZeroSubgroup_iff.mp hx).symm),
         fun _ ↦ rfl⟩
      have hfst : ((∑ x : leftZeroSubgroup (ZMod 4) H, (x : ZMod 4 × H)).1) =
          ∑ g : ZMod 4, g := by
        rw [Prod.fst_sum]
        exact Fintype.sum_equiv e (fun x : leftZeroSubgroup (ZMod 4) H ↦ x.1.1)
          (fun g : ZMod 4 ↦ g) fun _ ↦ rfl
      have h0 := congrArg Prod.fst hzero
      rw [Prod.fst_zero, hfst] at h0
      exact (by decide : (∑ g : ZMod 4, g) ≠ 0) h0
    refine ⟨hsum_ne, fun ℱ k lam hℱ ↦ ?_⟩
    exact hsum_ne (hℱ.sum_subgroup_eq_zero (Finset.mem_singleton_self _))

/-- **Erratum 10 concrete failure at `q = 8 > 4` (`main.tex` L1388–1413)**: With `G = ZMod 4` and
`F = GaloisField 2 3` (`|F| = 8 > 4`, `ringChar F = 2 ∣ 4`), for any choice of base blocks
`B : ι → Finset (ZMod 4 × F)`, the relative-DF development
`AddSubgroup.partialSpreadDevelopment B {leftZeroSubgroup (ZMod 4) F} 48` (used in Proposition 10.1
and Theorem 10.3's proof via Lemma 10.2) is NOT `(ZMod 4 × F)`-super-regular because the
coset block `ZMod 4 × {0}` does not sum to `0`. -/
theorem erratum_thm103_gf8_not_superRegular :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = 8 ∧ 4 < Fintype.card F ∧ ringChar F ∣ 4 ∧
      ∀ {ι : Type*} (B : ι → Finset (ZMod 4 × F)),
        ¬ BlockIncidence.IsSuperRegular (ZMod 4 × F)
            (AddSubgroup.partialSpreadDevelopment B {leftZeroSubgroup (ZMod 4) F} 48) := by
  classical
  let F := GaloisField 2 3
  let _ : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    decide
  have hrc : ringChar F = 2 := by
    have hch : CharP F 2 := Algebra.charP_iff (ZMod 2) F 2 |>.mp inferInstance
    exact ringChar.eq F 2
  refine ⟨F, inferInstance, inferInstance, inferInstance,
    hFcard, by omega, by rw [hrc]; decide, fun {ι} B hsup ↦ ?_⟩
  let H := leftZeroSubgroup (ZMod 4) F
  let C₀ : ↥(({H} : Finset (AddSubgroup (ZMod 4 × F))).biUnion AddSubgroup.cosets) :=
    ⟨Finset.univ.filter (· ∈ H), Finset.mem_biUnion.mpr
      ⟨H, Finset.mem_singleton_self H, AddSubgroup.filter_mem_cosets H⟩⟩
  let b₀ : AddSubgroup.PartialSpreadDevIndex ι (ZMod 4 × F) {H} 48 :=
    Sum.inr (⟨0, by decide⟩, C₀)
  have hsum0 : ∑ x ∈ AddSubgroup.partialSpreadDevelopment B {H} 48 b₀, x = 0 :=
    BlockIncidence.isZeroSumBlocks_iff.mp hsup.isZeroSumBlocks b₀
  rw [AddSubgroup.partialSpreadDevelopment_inr] at hsum0
  have hsum_eq :
      ((by classical exact ∑ x : H, (x : ZMod 4 × F)) : ZMod 4 × F) =
        ∑ x ∈ Finset.univ.filter (· ∈ H), x := by
    classical
    simpa using (Finset.sum_subtype (Finset.univ.filter (· ∈ H))
      (fun x ↦ by simp) (fun x : ZMod 4 × F ↦ x)).symm
  exact (erratum_thm103_zmod4_sdf_not_zeroSum.2.2.2.2 F).1 (hsum_eq.trans hsum0)

end Erratum10Theorem103

end Papers.arxiv_2202_04588
