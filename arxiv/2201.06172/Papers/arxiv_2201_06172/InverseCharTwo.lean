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

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Multiset.Defs
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2201_06172.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2201_06172.Lemmas
import Papers.arxiv_2201_06172.SpectrumProperties

/-!
# The $c$-Differential Spectrum of the Inverse Function in Characteristic $2$

This module formalizes general $c$-differential helpers for the inverse power function
$F(x) = x^{q-2}$ together with Subsection 4.1, `Lemma 4` and `Theorem 2` (`Inversep=2APcN`), of
Zhang–Yan (`arXiv:2201.06172v1`) over finite fields $\mathbb{F}_{2^n}$ of characteristic $2$.

## Main declarations

* `Papers.arxiv_2201_06172.pow_card_sub_two_eq_inv`: $x^{|F|-2} = x^{-1}$ when $2 < |F|$.
* `Papers.arxiv_2201_06172.bijective_pow_card_sub_two`: bijectivity of $x \mapsto x^{|F|-2}$.
* `Papers.arxiv_2201_06172.isPcN_pow_card_sub_two_zero`:
  $x \mapsto x^{|F|-2}$ is $\mathrm{P}0\mathrm{N}$.
* `Papers.arxiv_2201_06172.isPcN_inv_charTwo_zero`,
  `Papers.arxiv_2201_06172.isAPcN_inv_charTwo`,
  `Papers.arxiv_2201_06172.cDiffUniformity_inv_charTwo_eq_three`:
  Lemma 4 (`[2020CEP]`) on the $c$-differential uniformity of $x^{2^n-2}$ over $\mathbb{F}_{2^n}$.
* `Papers.arxiv_2201_06172.cDiffSpectrum_inv_charTwo_case1`,
  `Papers.arxiv_2201_06172.cDiffSpectrum_inv_charTwo_case2`,
  `Papers.arxiv_2201_06172.cDiffSpectrum_inv_charTwo_case3`:
  **Theorem 2** (`Inversep=2APcN`) giving the $c$-differential spectrum of $x^{2^n-2}$ over
  $\mathbb{F}_{2^n}$ for $c \ne 0, 1$.

## Source correspondence

* `arXiv:2201.06172v1`:
  * Subsection 4.1, Lemma 4 (`lines 335–344`): `isPcN_inv_charTwo_zero`, `isAPcN_inv_charTwo`,
    `cDiffUniformity_inv_charTwo_eq_three`.
  * Subsection 4.1, Theorem 2 (`Inversep=2APcN`, `lines 361–375`):
    `cDiffSpectrumCount_inv_charTwo_case1`–`cDiffSpectrumCount_inv_charTwo_case3` and
    `cDiffSpectrum_inv_charTwo_case1`–`cDiffSpectrum_inv_charTwo_case3`.

## Formalization Notes

None in this module (in characteristic $2$, $c \ne 0, 1$ with $\mathrm{tr}_n(c) =
\mathrm{tr}_n(c^{-1}) = 1$ requires $n \ge 3$ for $\mathbb{F}_{2^n}$ to have AP$c$N uniformity $2$
rather than $n = 2$; the count identities hold for all $n \ge 1$).
-/

public section

namespace Papers.arxiv_2201_06172

section InversePowerHelpers

variable {F : Type*} [Field F] [Finite F]

private lemma natCard_option (α : Type*) [Finite α] :
    Nat.card (Option α) = Nat.card α + 1 := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

/-- When `2 < Nat.card F`, the power function `x ↦ x ^ (Nat.card F - 2)` agrees pointwise with
multiplicative inversion `x ↦ x⁻¹`. -/
theorem pow_card_sub_two_eq_inv (hq : 2 < Nat.card F) (x : F) :
    x ^ (Nat.card F - 2) = x⁻¹ := by
  classical
  let _ := Fintype.ofFinite F
  rcases eq_or_ne x 0 with rfl | hx
  · have hpos : Nat.card F - 2 ≠ 0 := by omega
    rw [zero_pow hpos, inv_zero]
  · have hfermat : x ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx
    rw [← Nat.card_eq_fintype_card] at hfermat
    have hsplit : Nat.card F - 1 = (Nat.card F - 2) + 1 := by omega
    rw [hsplit, pow_succ] at hfermat
    exact mul_right_cancel₀ hx (hfermat.trans (inv_mul_cancel₀ hx).symm)

/-- When `2 < Nat.card F`, `x ↦ x ^ (Nat.card F - 2)` is bijective on `F`. -/
theorem bijective_pow_card_sub_two (hq : 2 < Nat.card F) :
    Function.Bijective (fun x : F ↦ x ^ (Nat.card F - 2)) := by
  have heq : (fun x : F ↦ x ^ (Nat.card F - 2)) = Inv.inv :=
    funext (pow_card_sub_two_eq_inv hq)
  rw [heq]
  exact inv_involutive.bijective

/-- For `2 < Nat.card F` and `c ≠ 1`, every `a = 0` entry of `x ↦ x ^ (Nat.card F - 2)` is `1`. -/
theorem cDiffEntry_pow_card_sub_two_zero (hq : 2 < Nat.card F) {c : F} (hc : c ≠ 1) (b : F) :
    cDiffEntry (fun x : F ↦ x ^ (Nat.card F - 2)) c 0 b = 1 :=
  cDiffEntry_pow_zero_eq_one_of_bijective (bijective_pow_card_sub_two hq) hc b

/-- For `2 < Nat.card F`, the `a = 1` entry of `x ↦ x ^ (Nat.card F - 2)` counts solutions to
`(x + 1)⁻¹ - c * x⁻¹ = b`. -/
theorem cDiffEntry_pow_card_sub_two_one_eq_card_inv (hq : 2 < Nat.card F) (c b : F) :
    cDiffEntry (fun x : F ↦ x ^ (Nat.card F - 2)) c 1 b =
      Nat.card {x : F // (x + 1)⁻¹ - c * x⁻¹ = b} := by
  rw [cDiffEntry_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  rw [pow_card_sub_two_eq_inv hq (x + 1), pow_card_sub_two_eq_inv hq x]

/-- When `2 < Nat.card F`, the inverse function `x ↦ x ^ (Nat.card F - 2)` is `P0N` (`c = 0`). -/
theorem isPcN_pow_card_sub_two_zero (hq : 2 < Nat.card F) :
    IsPcN (fun x : F ↦ x ^ (Nat.card F - 2)) 0 := by
  rw [isPcN_iff]
  refine cDiffUniformity_pow_eq_of_zero_le (Nat.card F - 2) 0 1
    (fun b ↦ le_of_eq (cDiffEntry_pow_card_sub_two_zero hq zero_ne_one b))
    (fun b ↦ ?_) ⟨0, ?_⟩
  · rw [cDiffEntry_pow_card_sub_two_one_eq_card_inv hq]
    have e : {x : F // (x + 1)⁻¹ - 0 * x⁻¹ = b} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨b⁻¹ - 1, by simp [inv_inv]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          simp only [zero_mul, sub_zero] at hx
          have hinv := congrArg Inv.inv hx
          simp only [inv_inv] at hinv
          exact Subtype.ext (eq_sub_of_add_eq hinv).symm
        right_inv := fun () ↦ rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  · rw [cDiffEntry_pow_card_sub_two_one_eq_card_inv hq]
    have e : {x : F // (x + 1)⁻¹ - 0 * x⁻¹ = (0 : F)} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨-1, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          simp only [zero_mul, sub_zero, inv_eq_zero] at hx
          exact Subtype.ext (eq_neg_of_add_eq_zero_left hx).symm
        right_inv := fun () ↦ rfl }
    rw [Nat.card_congr e, Nat.card_unique]

/-- If `c ≠ 1`, every `a = 1` entry of `x ↦ x ^ (Nat.card F - 2)` is at most `k` (`1 ≤ k`), and
some `b` achieves multiplicity `k`, then the `c`-differential uniformity is `k`. -/
theorem cDiffUniformity_pow_card_sub_two_eq_of_le (hq : 2 < Nat.card F)
    {c : F} (hc1 : c ≠ 1) {k : ℕ} (hk1 : 1 ≤ k)
    (hle : ∀ b : F, cDiffEntry (fun x : F ↦ x ^ (Nat.card F - 2)) c 1 b ≤ k)
    (hpos : 0 < cDiffSpectrumCount (fun x : F ↦ x ^ (Nat.card F - 2)) c k) :
    cDiffUniformity (fun x : F ↦ x ^ (Nat.card F - 2)) c = k := by
  rw [cDiffSpectrumCount_def, Nat.card_pos_iff] at hpos
  obtain ⟨⟨b₀, hb₀⟩⟩ := hpos
  exact cDiffUniformity_pow_eq_of_zero_le (Nat.card F - 2) c k
    (fun b ↦ by rw [cDiffEntry_pow_card_sub_two_zero hq hc1 b]; omega) hle ⟨b₀, hb₀⟩

/-- A `c`-differential uniformity of `2` with positive counts `w0, w1, w2` at `0, 1, 2` and zero
counts for `i ≥ 3` yields the three-element multiset spectrum `{w0, w1, w2}`. -/
theorem cDiffSpectrum_eq_three_of_counts (F_fn : F → F) (c : F) {w0 w1 w2 : ℕ}
    (hunif : cDiffUniformity F_fn c = 2)
    (h0 : cDiffSpectrumCount F_fn c 0 = w0) (h1 : cDiffSpectrumCount F_fn c 1 = w1)
    (h2 : cDiffSpectrumCount F_fn c 2 = w2) (h3 : cDiffSpectrumCount F_fn c 3 = 0)
    (h4 : ∀ i, 4 ≤ i → cDiffSpectrumCount F_fn c i = 0)
    (hp0 : 0 < w0) (hp1 : 0 < w1) (hp2 : 0 < w2) :
    cDiffSpectrum F_fn c = {w0, w1, w2} := by
  rw [cDiffSpectrum_eq_of_counts F_fn c {0, 1, 2}]
  · simp [h0, h1, h2, Multiset.insert_eq_cons]
  · intro i hi
    rw [hunif]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> omega
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rcases eq_or_ne i 3 with rfl | hi3
    · exact h3
    · exact h4 i (by omega)

/-- A `c`-differential uniformity of `3` with positive counts `w0, w1, w2, w3` at `0, 1, 2, 3` and
zero counts for `i ≥ 4` yields the four-element multiset spectrum `{w0, w1, w2, w3}`. -/
theorem cDiffSpectrum_eq_four_of_counts (F_fn : F → F) (c : F) {w0 w1 w2 w3 : ℕ}
    (hunif : cDiffUniformity F_fn c = 3)
    (h0 : cDiffSpectrumCount F_fn c 0 = w0) (h1 : cDiffSpectrumCount F_fn c 1 = w1)
    (h2 : cDiffSpectrumCount F_fn c 2 = w2) (h3 : cDiffSpectrumCount F_fn c 3 = w3)
    (h4 : ∀ i, 4 ≤ i → cDiffSpectrumCount F_fn c i = 0)
    (hp0 : 0 < w0) (hp1 : 0 < w1) (hp2 : 0 < w2) (hp3 : 0 < w3) :
    cDiffSpectrum F_fn c = {w0, w1, w2, w3} := by
  rw [cDiffSpectrum_eq_of_counts F_fn c {0, 1, 2, 3}]
  · simp [h0, h1, h2, h3, Multiset.insert_eq_cons]
  · intro i hi
    rw [hunif]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> omega
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact h4 i (by omega)

end InversePowerHelpers

section CharacteristicTwo

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

omit [Finite F] in
private lemma two_eq_zero_charTwo : (2 : F) = 0 := by
  have h := (map_natCast (algebraMap (ZMod 2) F) 2).symm
  simp only [Nat.cast_ofNat] at h
  rw [h, show (2 : ZMod 2) = 0 from rfl, map_zero]

omit [Finite F] in
private lemma add_self_charTwo (x : F) : x + x = 0 := by
  calc
    x + x = (2 : F) * x := (two_mul x).symm
    _ = 0 := by rw [two_eq_zero_charTwo, zero_mul]

omit [Finite F] in
private lemma neg_eq_self_charTwo (x : F) : -x = x :=
  neg_eq_of_add_eq_zero_right (add_self_charTwo x)

omit [Finite F] in
private lemma sub_eq_add_charTwo (x y : F) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_charTwo]

omit [Algebra (ZMod 2) F] in
private lemma two_lt_card_of_ne_zero_one {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    2 < Nat.card F := by
  classical
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  have hsub : ({0, 1, c} : Finset F) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ({0, 1, c} : Finset F).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Ne.symm hc1]
    · simp [hc0.symm]
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_univ] at hle
  omega

private lemma trace_sq_charTwo (x : F) :
    Algebra.trace (ZMod 2) F (x ^ 2) = Algebra.trace (ZMod 2) F x := by
  have h1 : Algebra.trace (ZMod 2) F (x ^ Nat.card (ZMod 2)) = Algebra.trace (ZMod 2) F x := by
    simpa [FiniteField.coe_frobeniusAlgEquivOfAlgebraic] using
      Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F) x
  simpa [Nat.card_zmod] using h1

omit [Finite F] in
private lemma inv_eq_cross_iff_charTwo {x c b : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (x + 1)⁻¹ + c * x⁻¹ = b ↔ b * x ^ 2 + (1 + b + c) * x + c = 0 := by
  have hx1' : x + 1 ≠ 0 := by
    intro h
    apply hx1
    have h1 : x = -1 := eq_neg_of_add_eq_zero_left h
    rwa [neg_eq_self_charTwo] at h1
  have htwo : (2 : F) * (x + c * x) = 0 := by rw [two_eq_zero_charTwo, zero_mul]
  constructor
  · intro h
    have hmul : x * (x + 1) * ((x + 1)⁻¹ + c * x⁻¹) = x * (x + 1) * b :=
      congrArg (x * (x + 1) * ·) h
    have hlhs : x * (x + 1) * ((x + 1)⁻¹ + c * x⁻¹) = x + c * (x + 1) := by
      calc
        x * (x + 1) * ((x + 1)⁻¹ + c * x⁻¹) =
            x * ((x + 1) * (x + 1)⁻¹) + c * ((x * x⁻¹) * (x + 1)) := by ring
        _ = x + c * (x + 1) := by rw [mul_inv_cancel₀ hx1', mul_inv_cancel₀ hx0]; ring
    rw [hlhs] at hmul
    have hzero : x * (x + 1) * b + (x + c * (x + 1)) = 0 := by
      rw [← hmul, add_self_charTwo]
    calc
      b * x ^ 2 + (1 + b + c) * x + c = x * (x + 1) * b + (x + c * (x + 1)) := by ring
      _ = 0 := hzero
  · intro h
    have hzero : x * (x + 1) * b + (x + c * (x + 1)) = 0 := by
      calc
        x * (x + 1) * b + (x + c * (x + 1)) = b * x ^ 2 + (1 + b + c) * x + c := by ring
        _ = 0 := h
    have hmul : x * (x + 1) * ((x + 1)⁻¹ + c * x⁻¹) = x * (x + 1) * b := by
      calc
        x * (x + 1) * ((x + 1)⁻¹ + c * x⁻¹) =
            x * ((x + 1) * (x + 1)⁻¹) + c * ((x * x⁻¹) * (x + 1)) := by ring
        _ = x + c * (x + 1) := by rw [mul_inv_cancel₀ hx1', mul_inv_cancel₀ hx0]; ring
        _ = (x * (x + 1) * b + (x + c * (x + 1))) + x * (x + 1) * b := by
          have : (2 : F) * (x * (x + 1) * b) = 0 := by rw [two_eq_zero_charTwo, zero_mul]
          linear_combination -this
        _ = x * (x + 1) * b := by rw [hzero, zero_add]
    exact mul_left_cancel₀ (mul_ne_zero hx0 hx1') hmul

/-- **Theorem 2, Case 1**: over $\mathbb{F}_{2^n}$ with $c \ne 0, 1$,
${}_c\delta_{F_{\mathrm{inv}}}(1, 0) = 1$. -/
theorem cDiffEntry_inv_charTwo_zero {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    cDiffEntry (fun x : F ↦ x ^ (2 ^ n - 2)) c 1 0 = 1 := by
  have hgt : 2 < Nat.card F := two_lt_card_of_ne_zero_one hc0 hc1
  rw [← hq, cDiffEntry_pow_card_sub_two_one_eq_card_inv hgt]
  have hc1' : 1 + c ≠ 0 := by
    intro h
    apply hc1
    have : c = -1 := eq_neg_of_add_eq_zero_right h
    rwa [neg_eq_self_charTwo] at this
  have hx0_ne0 : c / (1 + c) ≠ 0 := div_ne_zero hc0 hc1'
  have hx0_ne1 : c / (1 + c) ≠ 1 := by
    intro h
    rw [div_eq_iff hc1', one_mul] at h
    exact one_ne_zero (by linear_combination -h : (1 : F) = 0)
  have hsol : (c / (1 + c) + 1)⁻¹ + c * (c / (1 + c))⁻¹ = 0 := by
    rw [inv_eq_cross_iff_charTwo hx0_ne0 hx0_ne1]
    calc
      0 * (c / (1 + c)) ^ 2 + (1 + 0 + c) * (c / (1 + c)) + c =
          (1 + c) * (c / (1 + c)) + c := by ring
      _ = c + c := by rw [mul_div_cancel₀ c hc1']
      _ = 0 := add_self_charTwo c
  have e : {x : F // (x + 1)⁻¹ - c * x⁻¹ = (0 : F)} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨c / (1 + c), by rwa [sub_eq_add_charTwo]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rw [sub_eq_add_charTwo] at hx
        have hx_ne0 : x ≠ 0 := by rintro rfl; simp at hx
        have hx_ne1 : x ≠ 1 := by
          rintro rfl
          rw [add_self_charTwo, inv_zero, zero_add, inv_one, mul_one] at hx
          exact hc0 hx
        rw [inv_eq_cross_iff_charTwo hx_ne0 hx_ne1] at hx
        have htwo : (2 : F) * c = 0 := by rw [two_eq_zero_charTwo, zero_mul]
        have hlin : c = x * (1 + c) := by linear_combination -hx + htwo
        exact Subtype.ext ((eq_div_iff hc1').mpr hlin.symm).symm
      right_inv := fun () ↦ rfl }
  rw [Nat.card_congr e, Nat.card_unique]

/-- **Theorem 2, Case 2**: over $\mathbb{F}_{2^n}$ with $c \ne 0, 1$,
${}_c\delta_{F_{\mathrm{inv}}}(1, 1) = 3$ if $\mathrm{tr}_n(c^{-1}) = 0$ and `1` otherwise. -/
theorem cDiffEntry_inv_charTwo_one {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    cDiffEntry (fun x : F ↦ x ^ (2 ^ n - 2)) c 1 1 =
      if Algebra.trace (ZMod 2) F c⁻¹ = 0 then 3 else 1 := by
  classical
  have hgt : 2 < Nat.card F := two_lt_card_of_ne_zero_one hc0 hc1
  rw [← hq, cDiffEntry_pow_card_sub_two_one_eq_card_inv hgt]
  have e : {x : F // (x + 1)⁻¹ - c * x⁻¹ = (1 : F)} ≃
      Option {x : F // x ^ 2 + c * x + c = 0} :=
    { toFun := fun ⟨x, hx⟩ ↦
        if hx0 : x = 0 then none
        else some ⟨x, by
          rw [sub_eq_add_charTwo] at hx
          have hx1 : x ≠ 1 := by
            rintro rfl
            rw [add_self_charTwo, inv_zero, zero_add, inv_one, mul_one] at hx
            exact hc1 hx
          rw [inv_eq_cross_iff_charTwo hx0 hx1] at hx
          have htwo' : (2 : F) * x = 0 := by rw [two_eq_zero_charTwo, zero_mul]
          linear_combination hx - htwo'⟩
      invFun := fun
        | none => ⟨0, by simp⟩
        | some ⟨x, hx⟩ => ⟨x, by
            rw [sub_eq_add_charTwo]
            have hx0 : x ≠ 0 := by rintro rfl; simp [hc0] at hx
            have hx1 : x ≠ 1 := by
              rintro rfl
              have htwo' : (2 : F) * c = 0 := by rw [two_eq_zero_charTwo, zero_mul]
              exact one_ne_zero (by linear_combination hx - htwo' : (1 : F) = 0)
            rw [inv_eq_cross_iff_charTwo hx0 hx1]
            have htwo' : (2 : F) * x = 0 := by rw [two_eq_zero_charTwo, zero_mul]
            linear_combination hx + htwo'⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        dsimp only
        split_ifs with hx0
        · subst hx0; rfl
        · rfl
      right_inv := fun
        | none => (by simp)
        | some ⟨x, hx⟩ => by
            have hx0 : x ≠ 0 := by rintro rfl; simp [hc0] at hx
            simp [hx0] }
  rw [Nat.card_congr e, natCard_option, card_quadratic_eq_zero_charTwo hc0 c]
  have hdiv : c / c ^ 2 = c⁻¹ := by
    rw [sq, div_mul_eq_div_div, div_self hc0, one_div]
  rw [hdiv]
  split_ifs <;> rfl

/-- **Theorem 2, Case 3**: over $\mathbb{F}_{2^n}$ with $c \ne 0, 1$,
${}_c\delta_{F_{\mathrm{inv}}}(1, c) = 3$ if $\mathrm{tr}_n(c) = 0$ and `1` otherwise. -/
theorem cDiffEntry_inv_charTwo_self {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    cDiffEntry (fun x : F ↦ x ^ (2 ^ n - 2)) c 1 c =
      if Algebra.trace (ZMod 2) F c = 0 then 3 else 1 := by
  classical
  have hgt : 2 < Nat.card F := two_lt_card_of_ne_zero_one hc0 hc1
  rw [← hq, cDiffEntry_pow_card_sub_two_one_eq_card_inv hgt]
  have e : {x : F // (x + 1)⁻¹ - c * x⁻¹ = c} ≃
      Option {x : F // x ^ 2 + c⁻¹ * x + 1 = 0} :=
    { toFun := fun ⟨x, hx⟩ ↦
        if hx1 : x = 1 then none
        else some ⟨x, by
          rw [sub_eq_add_charTwo] at hx
          have hx0 : x ≠ 0 := by
            rintro rfl
            simp only [zero_add, inv_one, inv_zero, mul_zero, add_zero] at hx
            exact hc1 hx.symm
          rw [inv_eq_cross_iff_charTwo hx0 hx1] at hx
          have htwo : (2 : F) * (c * x) = 0 := by rw [two_eq_zero_charTwo, zero_mul]
          have hquad : c * x ^ 2 + x + c = 0 := by linear_combination hx - htwo
          calc
            x ^ 2 + c⁻¹ * x + 1 = (c⁻¹ * c) * x ^ 2 + c⁻¹ * x + c⁻¹ * c := by
              rw [inv_mul_cancel₀ hc0, one_mul]
            _ = c⁻¹ * (c * x ^ 2 + x + c) := by ring
            _ = 0 := by rw [hquad, mul_zero]⟩
      invFun := fun
        | none => ⟨1, by
            rw [sub_eq_add_charTwo, add_self_charTwo, inv_zero, zero_add, inv_one, mul_one]⟩
        | some ⟨x, hx⟩ => ⟨x, by
            rw [sub_eq_add_charTwo]
            have hx0 : x ≠ 0 := by rintro rfl; simp at hx
            have hx1 : x ≠ 1 := by
              rintro rfl
              have htwo : (2 : F) = 0 := two_eq_zero_charTwo
              exact inv_ne_zero hc0 (by linear_combination hx - htwo : c⁻¹ = 0)
            rw [inv_eq_cross_iff_charTwo hx0 hx1]
            have htwo : (2 : F) * (c * x) = 0 := by rw [two_eq_zero_charTwo, zero_mul]
            have hquad : c * x ^ 2 + x + c = 0 := by
              calc
                c * x ^ 2 + x + c = c * x ^ 2 + (c * c⁻¹) * x + c := by
                  rw [mul_inv_cancel₀ hc0, one_mul]
                _ = c * (x ^ 2 + c⁻¹ * x + 1) := by ring
                _ = 0 := by rw [hx, mul_zero]
            linear_combination hquad + htwo⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        dsimp only
        split_ifs with hx1
        · subst hx1; rfl
        · rfl
      right_inv := fun
        | none => (by simp)
        | some ⟨x, hx⟩ => by
            have hx1 : x ≠ 1 := by
              rintro rfl
              have htwo : (2 : F) = 0 := two_eq_zero_charTwo
              exact inv_ne_zero hc0 (by linear_combination hx - htwo : c⁻¹ = 0)
            simp [hx1] }
  rw [Nat.card_congr e, natCard_option, card_quadratic_eq_zero_charTwo (inv_ne_zero hc0) 1]
  have hdiv : (1 : F) / (c⁻¹) ^ 2 = c ^ 2 := by
    rw [one_div, inv_pow, inv_inv]
  rw [hdiv, trace_sq_charTwo]
  split_ifs <;> rfl

/-- **Theorem 2, Case 4 (`b = 1 + c`)**: over $\mathbb{F}_{2^n}$ with $c \ne 0, 1$,
${}_c\delta_{F_{\mathrm{inv}}}(1, 1 + c) = 1$. -/
theorem cDiffEntry_inv_charTwo_one_add_self {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    cDiffEntry (fun x : F ↦ x ^ (2 ^ n - 2)) c 1 (1 + c) = 1 := by
  have hgt : 2 < Nat.card F := two_lt_card_of_ne_zero_one hc0 hc1
  rw [← hq, cDiffEntry_pow_card_sub_two_one_eq_card_inv hgt]
  have h1c0 : 1 + c ≠ 0 := by
    intro h
    apply hc1
    have : c = -1 := eq_neg_of_add_eq_zero_right h
    rwa [neg_eq_self_charTwo] at this
  have h1c1 : 1 + c ≠ 1 := fun h ↦ hc0 (by linear_combination h)
  have h1cc : 1 + c ≠ c := fun h ↦ one_ne_zero (by linear_combination h)
  have e : {x : F // (x + 1)⁻¹ - c * x⁻¹ = 1 + c} ≃ {x : F // x ^ 2 = c / (1 + c)} :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [sub_eq_add_charTwo]
      have hx01 : x ≠ 0 → x ≠ 1 →
          ((x + 1)⁻¹ + c * x⁻¹ = 1 + c ↔ x ^ 2 = c / (1 + c)) := by
        intro hx0 hx1
        rw [inv_eq_cross_iff_charTwo hx0 hx1]
        have hmid : (2 : F) * (1 + c) * x = 0 := by rw [two_eq_zero_charTwo, zero_mul, zero_mul]
        have htwo : (2 : F) * c = 0 := by rw [two_eq_zero_charTwo, zero_mul]
        constructor
        · intro h
          have h1 : x ^ 2 * (1 + c) = c := by linear_combination h - hmid - htwo
          exact (eq_div_iff h1c0).mpr h1
        · intro h
          have h1 : x ^ 2 * (1 + c) = c := (eq_div_iff h1c0).mp h
          linear_combination h1 + hmid + htwo
      constructor
      · intro hx
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp only [zero_add, inv_one, inv_zero, mul_zero, add_zero] at hx
          exact h1c1 hx.symm
        have hx1 : x ≠ 1 := by
          rintro rfl
          rw [add_self_charTwo, inv_zero, zero_add, inv_one, mul_one] at hx
          exact h1cc hx.symm
        exact (hx01 hx0 hx1).mp hx
      · intro hx
        have hx0 : x ≠ 0 := by
          rintro rfl
          rw [zero_pow two_ne_zero] at hx
          exact div_ne_zero hc0 h1c0 hx.symm
        have hx1 : x ≠ 1 := by
          rintro rfl
          rw [one_pow, eq_div_iff h1c0, one_mul] at hx
          exact h1cc hx
        exact (hx01 hx0 hx1).mpr hx
  rw [Nat.card_congr e, card_sq_eq_charTwo]

/-- **Theorem 2, Case 5 (`b ∉ {0, 1, c, 1 + c}`)**: over $\mathbb{F}_{2^n}$ with $c \ne 0, 1$,
${}_c\delta_{F_{\mathrm{inv}}}(1, b) \in \{0, 2\}$. -/
theorem cDiffEntry_inv_charTwo_other {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) {b : F}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hbc : b ≠ c) (hb1c : b ≠ 1 + c) :
    cDiffEntry (fun x : F ↦ x ^ (2 ^ n - 2)) c 1 b =
      if Algebra.trace (ZMod 2) F (c * b / (1 + b + c) ^ 2) = 0 then 2 else 0 := by
  have hgt : 2 < Nat.card F := two_lt_card_of_ne_zero_one hc0 hc1
  rw [← hq, cDiffEntry_pow_card_sub_two_one_eq_card_inv hgt]
  have ha : (1 + b + c) / b ≠ 0 := by
    refine div_ne_zero ?_ hb0
    intro h
    apply hb1c
    calc
      b = (1 + b + c) - (1 + c) := by ring
      _ = 1 + c := by rw [h, zero_sub, neg_eq_self_charTwo]
  have e : {x : F // (x + 1)⁻¹ - c * x⁻¹ = b} ≃
      {x : F // x ^ 2 + ((1 + b + c) / b) * x + (c / b) = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [sub_eq_add_charTwo]
      constructor
      · intro hx
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp only [zero_add, inv_one, inv_zero, mul_zero, add_zero] at hx
          exact hb1 hx.symm
        have hx1 : x ≠ 1 := by
          rintro rfl
          rw [add_self_charTwo, inv_zero, zero_add, inv_one, mul_one] at hx
          exact hbc hx.symm
        rw [inv_eq_cross_iff_charTwo hx0 hx1] at hx
        have hdiv : x ^ 2 + ((1 + b + c) / b) * x + (c / b) =
            (b * x ^ 2 + (1 + b + c) * x + c) / b := by
          field_simp [hb0]
        rw [hdiv, hx, zero_div]
      · intro hx
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            add_zero, zero_add] at hx
          exact div_ne_zero hc0 hb0 hx
        have hx1 : x ≠ 1 := by
          rintro rfl
          have htwo : (2 : F) * (b + c) = 0 := by rw [two_eq_zero_charTwo, zero_mul]
          have hnum : b + (1 + b + c) + c = 1 := by linear_combination htwo
          have h1 : (1 : F) ^ 2 + ((1 + b + c) / b) * 1 + (c / b) = 1 / b := by
            calc
              (1 : F) ^ 2 + ((1 + b + c) / b) * 1 + (c / b) =
                  (b + (1 + b + c) + c) / b := by field_simp [hb0]
              _ = 1 / b := by rw [hnum]
          rw [h1] at hx
          exact div_ne_zero one_ne_zero hb0 hx
        rw [inv_eq_cross_iff_charTwo hx0 hx1]
        have hmul : b * x ^ 2 + (1 + b + c) * x + c =
            b * (x ^ 2 + ((1 + b + c) / b) * x + (c / b)) := by
          field_simp [hb0]
        rw [hmul, hx, mul_zero]
  rw [Nat.card_congr e, card_quadratic_eq_zero_charTwo ha (c / b)]
  have harg : (c / b) / ((1 + b + c) / b) ^ 2 = c * b / (1 + b + c) ^ 2 := by
    field_simp [hb0]
  rw [harg]

private lemma cDiffEntry_inv_charTwo_le_three {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (b : F) :
    cDiffEntry (fun x : F ↦ x ^ (2 ^ n - 2)) c 1 b ≤ 3 := by
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [cDiffEntry_inv_charTwo_zero hq hc0 hc1]; decide
  rcases eq_or_ne b 1 with rfl | hb1
  · rw [cDiffEntry_inv_charTwo_one hq hc0 hc1]; split_ifs <;> decide
  rcases eq_or_ne b c with rfl | hbc
  · rw [cDiffEntry_inv_charTwo_self hq hc0 hc1]; split_ifs <;> decide
  rcases eq_or_ne b (1 + c) with rfl | hb1c
  · rw [cDiffEntry_inv_charTwo_one_add_self hq hc0 hc1]; decide
  rw [cDiffEntry_inv_charTwo_other hq hc0 hc1 hb0 hb1 hbc hb1c]
  split_ifs <;> decide

private lemma cDiffSpectrumCount_inv_charTwo_one_and_three {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    cDiffSpectrumCount (fun x : F ↦ x ^ (2 ^ n - 2)) c 1 =
      (if Algebra.trace (ZMod 2) F c = 0 then 0 else 1) +
        (if Algebra.trace (ZMod 2) F c⁻¹ = 0 then 0 else 1) + 2 ∧
    cDiffSpectrumCount (fun x : F ↦ x ^ (2 ^ n - 2)) c 3 =
      (if Algebra.trace (ZMod 2) F c = 0 then 1 else 0) +
        (if Algebra.trace (ZMod 2) F c⁻¹ = 0 then 1 else 0) := by
  classical
  let _ := Fintype.ofFinite F
  have h1c0 : 1 + c ≠ 0 := by
    intro h
    apply hc1
    have : c = -1 := eq_neg_of_add_eq_zero_right h
    rwa [neg_eq_self_charTwo] at this
  have h1c1 : 1 + c ≠ 1 := fun h ↦ hc0 (by linear_combination h)
  have h1cc : 1 + c ≠ c := fun h ↦ one_ne_zero (by linear_combination h)
  have hcount : ∀ i : ℕ, cDiffSpectrumCount (fun x : F ↦ x ^ (2 ^ n - 2)) c i =
      (Finset.univ.filter fun b : F ↦
        cDiffEntry (fun x : F ↦ x ^ (2 ^ n - 2)) c 1 b = i).card := by
    intro i
    rw [cDiffSpectrumCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set S : Finset F := {0, 1, c, 1 + c}
  have hS_sub : ∀ {i : ℕ}, i = 1 ∨ i = 3 →
      (Finset.univ.filter fun b : F ↦
        cDiffEntry (fun x : F ↦ x ^ (2 ^ n - 2)) c 1 b = i).card =
      (S.filter fun b : F ↦
        cDiffEntry (fun x : F ↦ x ^ (2 ^ n - 2)) c 1 b = i).card := by
    intro i hi
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hb ↦ ⟨?_, hb⟩, fun ⟨_, hb⟩ ↦ hb⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hb0, hb1, hbc, hb1c⟩
    rw [cDiffEntry_inv_charTwo_other hq hc0 hc1 hb0 hb1 hbc hb1c] at hb
    split_ifs at hb <;> omega
  have hfilter_S : ∀ (P : F → Prop) [DecidablePred P],
      (S.filter P).card =
        (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
          (if P c then 1 else 0) + (if P (1 + c) then 1 else 0) := by
    intro P _
    dsimp only [S]
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    split_ifs with h0 h1 hc h1c <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        zero_ne_one, hc0.symm, h1c0.symm, hc1.symm, h1c1.symm, h1cc.symm, or_self,
        not_false_eq_true, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.card_empty,
        Nat.add_zero, Nat.zero_add]
  have h0_eq := cDiffEntry_inv_charTwo_zero hq hc0 hc1
  have h1_eq := cDiffEntry_inv_charTwo_one hq hc0 hc1
  have hc_eq := cDiffEntry_inv_charTwo_self hq hc0 hc1
  have h1c_eq := cDiffEntry_inv_charTwo_one_add_self hq hc0 hc1
  constructor
  · rw [hcount 1, hS_sub (Or.inl rfl), hfilter_S]
    simp only [h0_eq, h1_eq, hc_eq, h1c_eq]
    split_ifs <;> omega
  · rw [hcount 3, hS_sub (Or.inr rfl), hfilter_S]
    simp only [h0_eq, h1_eq, hc_eq, h1c_eq]
    split_ifs <;> omega

/-- For `4 ≤ i`, `cDiffSpectrumCount (fun x : F ↦ x ^ (2 ^ n - 2)) c i = 0` over $\mathbb{F}_{2^n}$
with $c \ne 0, 1$. -/
theorem cDiffSpectrumCount_inv_charTwo_of_four_le {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) {i : ℕ} (hi : 4 ≤ i) :
    cDiffSpectrumCount (fun x : F ↦ x ^ (2 ^ n - 2)) c i = 0 := by
  refine cDiffSpectrumCount_eq_zero_of_forall_ne _ c i fun b hb ↦ ?_
  have hle := cDiffEntry_inv_charTwo_le_three hq hc0 hc1 b
  omega

private lemma cDiffSpectrumCount_inv_charTwo_zero_two_system {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    let F_inv := fun x : F ↦ x ^ (2 ^ n - 2)
    cDiffSpectrumCount F_inv c 0 + cDiffSpectrumCount F_inv c 1 +
      cDiffSpectrumCount F_inv c 2 + cDiffSpectrumCount F_inv c 3 = 2 ^ n ∧
    cDiffSpectrumCount F_inv c 1 + 2 * cDiffSpectrumCount F_inv c 2 +
      3 * cDiffSpectrumCount F_inv c 3 = 2 ^ n := by
  intro F_inv
  have h0 := sum_cDiffSpectrumCount_eq_card_of_le F_inv c 3
    (cDiffEntry_inv_charTwo_le_three hq hc0 hc1)
  have h1 := sum_mul_cDiffSpectrumCount_eq_card_of_le F_inv c 3
    (cDiffEntry_inv_charTwo_le_three hq hc0 hc1)
  rw [hq] at h0 h1
  have hIcc : Finset.Icc 0 3 = {0, 1, 2, 3} := by decide
  rw [hIcc] at h0 h1
  simp only [Finset.mem_insert, zero_ne_one, OfNat.zero_ne_ofNat, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff] at h0 h1
  omega

private lemma two_mul_pow_pred {n : ℕ} (hn : 1 ≤ n) : 2 * 2 ^ (n - 1) = 2 ^ n := by
  conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']

omit [Algebra (ZMod 2) F] in
private lemma one_le_exp_of_card_eq_two_pow {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) : 1 ≤ n := by
  have hgt := two_lt_card_of_ne_zero_one hc0 hc1
  by_contra h0
  have hn0 : n = 0 := by omega
  rw [hn0, pow_zero] at hq
  omega

/-- **Theorem 2, Case (i) counts**: over $\mathbb{F}_{2^n}$ with $c \ne 0, 1$ and
$\mathrm{tr}_n(c) = \mathrm{tr}_n(c^{-1}) = 1$, exact values of ${}_c\omega_0, {}_c\omega_1,
{}_c\omega_2, {}_c\omega_3$. -/
theorem cDiffSpectrumCount_inv_charTwo_case1 {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (htr_c : Algebra.trace (ZMod 2) F c = 1) (htr_cinv : Algebra.trace (ZMod 2) F c⁻¹ = 1) :
    let F_inv := fun x : F ↦ x ^ (2 ^ n - 2)
    cDiffSpectrumCount F_inv c 0 = 2 ^ (n - 1) - 2 ∧
    cDiffSpectrumCount F_inv c 1 = 4 ∧
    cDiffSpectrumCount F_inv c 2 = 2 ^ (n - 1) - 2 ∧
    cDiffSpectrumCount F_inv c 3 = 0 := by
  intro F_inv
  obtain ⟨h1, h3⟩ := cDiffSpectrumCount_inv_charTwo_one_and_three hq hc0 hc1
  rw [htr_c, htr_cinv] at h1 h3
  simp only [one_ne_zero, ↓reduceIte] at h1 h3
  obtain ⟨hs0, hs1⟩ := cDiffSpectrumCount_inv_charTwo_zero_two_system hq hc0 hc1
  dsimp only [F_inv] at hs0 hs1 ⊢
  have hpow := two_mul_pow_pred (one_le_exp_of_card_eq_two_pow hq hc0 hc1)
  omega

/-- **Theorem 2, Case (ii) counts**: over $\mathbb{F}_{2^n}$ with $c \ne 0, 1$ and
$\{\mathrm{tr}_n(c), \mathrm{tr}_n(c^{-1})\} = \{0, 1\}$, exact values of
${}_c\omega_0, {}_c\omega_1, {}_c\omega_2, {}_c\omega_3$. -/
theorem cDiffSpectrumCount_inv_charTwo_case2 {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (htr : (Algebra.trace (ZMod 2) F c = 1 ∧ Algebra.trace (ZMod 2) F c⁻¹ = 0) ∨
      (Algebra.trace (ZMod 2) F c = 0 ∧ Algebra.trace (ZMod 2) F c⁻¹ = 1)) :
    let F_inv := fun x : F ↦ x ^ (2 ^ n - 2)
    cDiffSpectrumCount F_inv c 0 = 2 ^ (n - 1) - 1 ∧
    cDiffSpectrumCount F_inv c 1 = 3 ∧
    cDiffSpectrumCount F_inv c 2 = 2 ^ (n - 1) - 3 ∧
    cDiffSpectrumCount F_inv c 3 = 1 := by
  intro F_inv
  obtain ⟨h1, h3⟩ := cDiffSpectrumCount_inv_charTwo_one_and_three hq hc0 hc1
  rcases htr with ⟨hc_eq, hcinv_eq⟩ | ⟨hc_eq, hcinv_eq⟩ <;>
    rw [hc_eq, hcinv_eq] at h1 h3 <;>
    simp only [one_ne_zero, ↓reduceIte] at h1 h3
  all_goals
    obtain ⟨hs0, hs1⟩ := cDiffSpectrumCount_inv_charTwo_zero_two_system hq hc0 hc1
    dsimp only [F_inv] at hs0 hs1 ⊢
    have hpow := two_mul_pow_pred (one_le_exp_of_card_eq_two_pow hq hc0 hc1)
    omega

/-- **Theorem 2, Case (iii) counts**: over $\mathbb{F}_{2^n}$ with $c \ne 0, 1$ and
$\mathrm{tr}_n(c) = \mathrm{tr}_n(c^{-1}) = 0$, exact values of
${}_c\omega_0, {}_c\omega_1, {}_c\omega_2, {}_c\omega_3$. -/
theorem cDiffSpectrumCount_inv_charTwo_case3 {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (htr_c : Algebra.trace (ZMod 2) F c = 0) (htr_cinv : Algebra.trace (ZMod 2) F c⁻¹ = 0) :
    let F_inv := fun x : F ↦ x ^ (2 ^ n - 2)
    cDiffSpectrumCount F_inv c 0 = 2 ^ (n - 1) ∧
    cDiffSpectrumCount F_inv c 1 = 2 ∧
    cDiffSpectrumCount F_inv c 2 = 2 ^ (n - 1) - 4 ∧
    cDiffSpectrumCount F_inv c 3 = 2 := by
  intro F_inv
  obtain ⟨h1, h3⟩ := cDiffSpectrumCount_inv_charTwo_one_and_three hq hc0 hc1
  rw [htr_c, htr_cinv] at h1 h3
  simp only [↓reduceIte] at h1 h3
  obtain ⟨hs0, hs1⟩ := cDiffSpectrumCount_inv_charTwo_zero_two_system hq hc0 hc1
  dsimp only [F_inv] at hs0 hs1 ⊢
  have hpow := two_mul_pow_pred (one_le_exp_of_card_eq_two_pow hq hc0 hc1)
  omega

omit [Algebra (ZMod 2) F] in
/-- **Lemma 4(i)** (`[2020CEP]`): over $\mathbb{F}_{2^n}$ with $n \ge 2$, the inverse function
$F(x) = x^{2^n-2}$ is $\mathrm{P}c\mathrm{N}$ for $c = 0$. -/
theorem isPcN_inv_charTwo_zero {n : ℕ} (hn : 2 ≤ n) (hq : Nat.card F = 2 ^ n) :
    IsPcN (fun x : F ↦ x ^ (2 ^ n - 2)) 0 := by
  have hgt : 2 < Nat.card F := by
    rw [hq]
    calc
      2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  rw [← hq]
  exact isPcN_pow_card_sub_two_zero hgt

/-- **Lemma 4(ii) & Theorem 2(i) uniformity**: over $\mathbb{F}_{2^n}$ ($n \ge 3$) with
$c \ne 0, 1$ and $\mathrm{tr}_n(c) = \mathrm{tr}_n(c^{-1}) = 1$, $F(x) = x^{2^n-2}$ is
$\mathrm{AP}c\mathrm{N}$. -/
theorem isAPcN_inv_charTwo {n : ℕ} (hn : 3 ≤ n) (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (htr_c : Algebra.trace (ZMod 2) F c = 1) (htr_cinv : Algebra.trace (ZMod 2) F c⁻¹ = 1) :
    IsAPcN (fun x : F ↦ x ^ (2 ^ n - 2)) c := by
  have hgt : 2 < Nat.card F := two_lt_card_of_ne_zero_one hc0 hc1
  obtain ⟨_, _, h2, h3⟩ := cDiffSpectrumCount_inv_charTwo_case1 hq hc0 hc1 htr_c htr_cinv
  have hpos2 : 0 < cDiffSpectrumCount (fun x : F ↦ x ^ (2 ^ n - 2)) c 2 := by
    have : 4 ≤ 2 ^ (n - 1) := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [isAPcN_iff, ← hq]
  refine cDiffUniformity_pow_card_sub_two_eq_of_le hgt hc1 (by decide) (fun b ↦ ?_)
    (by rw [hq]; exact hpos2)
  rw [hq]
  by_contra hnot
  have hle3 := cDiffEntry_inv_charTwo_le_three hq hc0 hc1 b
  have heq3 : cDiffEntry (fun x : F ↦ x ^ (2 ^ n - 2)) c 1 b = 3 := by omega
  have hpos3 : 0 < cDiffSpectrumCount (fun x : F ↦ x ^ (2 ^ n - 2)) c 3 := by
    rw [cDiffSpectrumCount_def, Nat.card_pos_iff]
    exact ⟨⟨⟨b, heq3⟩⟩, inferInstance⟩
  omega

/-- **Theorem 2, Case (i)** (`Inversep=2APcN`): over $\mathbb{F}_{2^n}$ ($n \ge 3$) with
$c \ne 0, 1$ and $\mathrm{tr}_n(c) = \mathrm{tr}_n(c^{-1}) = 1$,
$\mathbb{S} = \{2^{n-1} - 2, 4, 2^{n-1} - 2\}$. -/
theorem cDiffSpectrum_inv_charTwo_case1 {n : ℕ} (hn : 3 ≤ n) (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (htr_c : Algebra.trace (ZMod 2) F c = 1) (htr_cinv : Algebra.trace (ZMod 2) F c⁻¹ = 1) :
    cDiffSpectrum (fun x : F ↦ x ^ (2 ^ n - 2)) c =
      {2 ^ (n - 1) - 2, 4, 2 ^ (n - 1) - 2} := by
  have hunif : cDiffUniformity (fun x : F ↦ x ^ (2 ^ n - 2)) c = 2 :=
    (isAPcN_iff _ _).mp (isAPcN_inv_charTwo hn hq hc0 hc1 htr_c htr_cinv)
  obtain ⟨h0, h1, h2, h3⟩ := cDiffSpectrumCount_inv_charTwo_case1 hq hc0 hc1 htr_c htr_cinv
  have h4le : 4 ≤ 2 ^ (n - 1) := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact cDiffSpectrum_eq_three_of_counts _ c hunif h0 h1 h2 h3
    (fun _ hi ↦ cDiffSpectrumCount_inv_charTwo_of_four_le hq hc0 hc1 hi)
    (by omega) (by omega) (by omega)

/-- **Lemma 4(iii) & Theorem 2(ii)–(iii) uniformity**: over $\mathbb{F}_{2^n}$ with
$c \ne 0, 1$, if $\mathrm{tr}_n(c) = 0$ or $\mathrm{tr}_n(c^{-1}) = 0$, then
${}_c\Delta_{F_{\mathrm{inv}}} = 3$. -/
theorem cDiffUniformity_inv_charTwo_eq_three {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (htr : Algebra.trace (ZMod 2) F c = 0 ∨ Algebra.trace (ZMod 2) F c⁻¹ = 0) :
    cDiffUniformity (fun x : F ↦ x ^ (2 ^ n - 2)) c = 3 := by
  have hgt : 2 < Nat.card F := two_lt_card_of_ne_zero_one hc0 hc1
  obtain ⟨_, h3⟩ := cDiffSpectrumCount_inv_charTwo_one_and_three hq hc0 hc1
  have hpos3 : 0 < cDiffSpectrumCount (fun x : F ↦ x ^ (2 ^ n - 2)) c 3 := by
    rw [h3]
    rcases htr with hc_eq | hcinv_eq
    · rw [hc_eq]; simp
    · rw [hcinv_eq]
      by_cases htc : Algebra.trace (ZMod 2) F c = 0 <;> simp [htc]
  rw [← hq]
  exact cDiffUniformity_pow_card_sub_two_eq_of_le hgt hc1 (by decide)
    (fun b ↦ by rw [hq]; exact cDiffEntry_inv_charTwo_le_three hq hc0 hc1 b)
    (by rw [hq]; exact hpos3)

/-- **Theorem 2, Case (ii)** (`Inversep=2APcN`): over $\mathbb{F}_{2^n}$ with $c \ne 0, 1$ and
$\{\mathrm{tr}_n(c), \mathrm{tr}_n(c^{-1})\} = \{0, 1\}$,
$\mathbb{S} = \{2^{n-1} - 1, 3, 2^{n-1} - 3, 1\}$. -/
theorem cDiffSpectrum_inv_charTwo_case2 {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (htr : (Algebra.trace (ZMod 2) F c = 1 ∧ Algebra.trace (ZMod 2) F c⁻¹ = 0) ∨
      (Algebra.trace (ZMod 2) F c = 0 ∧ Algebra.trace (ZMod 2) F c⁻¹ = 1)) :
    cDiffSpectrum (fun x : F ↦ x ^ (2 ^ n - 2)) c =
      {2 ^ (n - 1) - 1, 3, 2 ^ (n - 1) - 3, 1} := by
  have hunif : cDiffUniformity (fun x : F ↦ x ^ (2 ^ n - 2)) c = 3 := by
    refine cDiffUniformity_inv_charTwo_eq_three hq hc0 hc1 ?_
    rcases htr with ⟨_, h⟩ | ⟨h, _⟩
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨h0, h1, h2, h3⟩ := cDiffSpectrumCount_inv_charTwo_case2 hq hc0 hc1 htr
  obtain ⟨hs0, _⟩ := cDiffSpectrumCount_inv_charTwo_zero_two_system hq hc0 hc1
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hn_le : n ≤ 2 := by omega
    have hpow_le : 2 ^ n ≤ 4 := by
      calc
        2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hn_le
        _ = 4 := by norm_num
    omega
  have h4le : 4 ≤ 2 ^ (n - 1) := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact cDiffSpectrum_eq_four_of_counts _ c hunif h0 h1 h2 h3
    (fun _ hi ↦ cDiffSpectrumCount_inv_charTwo_of_four_le hq hc0 hc1 hi)
    (by omega) (by omega) (by omega) (by omega)

private lemma not_card_eight_of_trace_zero_both {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0)
    (htr_c : Algebra.trace (ZMod 2) F c = 0) (htr_cinv : Algebra.trace (ZMod 2) F c⁻¹ = 0) :
    n ≠ 3 := by
  classical
  let _ := Fintype.ofFinite F
  intro hn3
  subst hn3
  have hfinrank : Module.finrank (ZMod 2) F = 3 := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hq, Nat.card_zmod] at hcard
    exact Nat.pow_right_injective (by decide) hcard.symm
  have htr_form : ∀ x : F,
      algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F x) = x + x ^ 2 + x ^ 4 := by
    intro x
    rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F x, hfinrank, Nat.card_zmod]
    simp [Finset.sum_range_succ, add_assoc]
  have hc_poly : c + c ^ 2 + c ^ 4 = 0 := by
    have h := htr_form c
    rw [htr_c, map_zero] at h
    exact h.symm
  have hcinv_eq : c⁻¹ = c ^ 2 + 1 := by
    have hmul : c * (c ^ 2 + 1) = 1 := by
      have hfactor : c * (c ^ 2 + 1) + 1 = c ^ 3 + c + 1 := by ring
      have hc3 : c ^ 3 + c + 1 = 0 := by
        apply mul_left_cancel₀ hc0
        rw [mul_zero]
        linear_combination hc_poly
      calc
        c * (c ^ 2 + 1) = (c * (c ^ 2 + 1) + 1) + 1 := by
          rw [add_assoc, add_self_charTwo, add_zero]
        _ = 1 := by rw [hfactor, hc3, zero_add]
    exact inv_eq_of_mul_eq_one_right hmul
  have htr1 : algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F 1) = 1 := by
    rw [htr_form 1]
    simp only [one_pow]
    rw [add_self_charTwo, zero_add]
  have htr_cinv_one : algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F c⁻¹) = 1 := by
    rw [hcinv_eq, map_add, map_add, htr1]
    have htr_sq : algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (c ^ 2)) = 0 := by
      rw [trace_sq_charTwo, htr_c, map_zero]
    rw [htr_sq, zero_add]
  rw [htr_cinv, map_zero] at htr_cinv_one
  exact zero_ne_one htr_cinv_one

/-- **Theorem 2, Case (iii)** (`Inversep=2APcN`): over $\mathbb{F}_{2^n}$ with $c \ne 0, 1$ and
$\mathrm{tr}_n(c) = \mathrm{tr}_n(c^{-1}) = 0$,
$\mathbb{S} = \{2^{n-1}, 2, 2^{n-1} - 4, 2\}$. -/
theorem cDiffSpectrum_inv_charTwo_case3 {n : ℕ} (hq : Nat.card F = 2 ^ n)
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (htr_c : Algebra.trace (ZMod 2) F c = 0) (htr_cinv : Algebra.trace (ZMod 2) F c⁻¹ = 0) :
    cDiffSpectrum (fun x : F ↦ x ^ (2 ^ n - 2)) c =
      {2 ^ (n - 1), 2, 2 ^ (n - 1) - 4, 2} := by
  have hunif : cDiffUniformity (fun x : F ↦ x ^ (2 ^ n - 2)) c = 3 :=
    cDiffUniformity_inv_charTwo_eq_three hq hc0 hc1 (Or.inl htr_c)
  obtain ⟨h0, h1, h2, h3⟩ := cDiffSpectrumCount_inv_charTwo_case3 hq hc0 hc1 htr_c htr_cinv
  obtain ⟨hs0, _⟩ := cDiffSpectrumCount_inv_charTwo_zero_two_system hq hc0 hc1
  have hn3 : n ≠ 3 := not_card_eight_of_trace_zero_both hq hc0 htr_c htr_cinv
  have hn4 : 4 ≤ n := by
    by_contra hlt
    have hn_le : n ≤ 2 := by omega
    have hpow_le : 2 ^ n ≤ 4 := by
      calc
        2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hn_le
        _ = 4 := by norm_num
    omega
  have h8le : 8 ≤ 2 ^ (n - 1) := by
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact cDiffSpectrum_eq_four_of_counts _ c hunif h0 h1 h2 h3
    (fun _ hi ↦ cDiffSpectrumCount_inv_charTwo_of_four_le hq hc0 hc1 hi)
    (by omega) (by omega) (by omega) (by omega)

end CharacteristicTwo

end Papers.arxiv_2201_06172

end
