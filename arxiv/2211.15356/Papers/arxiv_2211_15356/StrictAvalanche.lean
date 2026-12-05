module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Jothishwaran, Abhishek Chakraborty,
   Vishvendra Singh Poonia, Pantelimon Stanica, Sugata Gangopadhyay, "A quantum algorithm to
   estimate the closeness to the Strict Avalanche criterion in Boolean functions",
   arXiv:2211.15356, https://arxiv.org/abs/2211.15356. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15356.Defs
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict Avalanche Criterion, Fourier Spectrum, Bias, and Theorem 1 Analysis

Formalization of Sections 1–3 of `arXiv:2211.15356` (`main.tex:206-322`):

* Parseval's identity and Fourier inversion (Section 1).
* The Wiener–Khinchin autocorrelation–Fourier identity Eq. (5) and all
  equivalent characterizations of the Strict Avalanche Criterion in Eqs. (1), (2), and (4).
* Bias identities and bounds Eq. (6).
* Complete disproofs of the literal statement of Theorem 1 (`\label{class-test}`,
  Eq. `\label{closeness}`, `main.tex:299-319`), both unconditionally (via parity, yielding
  `ε < 0`, and at `n = 1` where no SAC function exists) and under `n ≥ 2` and `ε ≥ 0` (via
  `halfParity k`, yielding `ε = 0` at Hamming distance `≥ 2^{2k-2}` from every SAC function).
* Unconditional closeness bounds (`|f̆(a)| ≤ 4 · dist(F, G)` for any SAC function `G`),
  explicit SAC constructions for all `n ≥ 2`, the universal upper bound `dist(F, SAC) ≤ 2^{n-1}`,
  and the exact single-direction flip distance `|f̆(e_i)| / 4`.
-/

public section

namespace Papers.arxiv_2211_15356

open Cslib Cslib.BitString Finset

/-! ### Fourier spectrum and Parseval's identity (Section 1) -/

/-- Parseval's identity `∑_{u ∈ 𝔽₂ⁿ} f̂(u)² = 1` (Section 1, `main.tex:223`), directly via
`Cslib.BitString.sum_fourierCoeff_sq_signVal`. -/
theorem parseval_identity {n : ℕ} (F : BooleanFunction n) :
    ∑ u : BitString n, fourierF F u ^ 2 = 1 := by
  have h := sum_fourierCoeff_sq_signVal F
  have hcf : charForm F = fun x ↦ signVal (F x) := funext fun x ↦ charForm_eq F x
  rw [← h]
  exact Fintype.sum_equiv supportEquiv _ _ fun u ↦ by
    rw [fourierF_eq_fourierCoeff, hcf]

/-- Fourier inversion `f(x) = ∑_{u ∈ 𝔽₂ⁿ} f̂(u) (-1)^{u · x}` (Section 2, `main.tex:255`). -/
theorem fourier_inversion {n : ℕ} (F : BooleanFunction n) (x : BitString n) :
    ∑ u : BitString n, fourierF F u * (-1 : ℝ) ^ (u ⬝ᵥ x).toNat = charForm F x := by
  have h := sum_fourierCoeff_mul_chi (charForm F) x
  rw [← h]
  exact Fintype.sum_equiv supportEquiv _ _ fun u ↦ by
    rw [fourierF_eq_fourierCoeff, chi_supportEquiv_eq_neg_one_pow_dotProduct]

/-! ### Autocorrelation–Fourier identity and SAC characterizations (Section 2) -/

/-- Autocorrelation–Fourier (Wiener–Khinchin) identity (Eq. (5),
`main.tex:257-259`): `f̆(a) = 2ⁿ ∑_{u ∈ 𝔽₂ⁿ} f̂(u)² (-1)^{u · a}`. -/
theorem autocorr_eq_fourier_sum {n : ℕ} (F : BooleanFunction n) (a : BitString n) :
    autocorr F a =
      (2 : ℝ) ^ n * ∑ u : BitString n, fourierF F u ^ 2 * (-1 : ℝ) ^ (u ⬝ᵥ a).toNat := by
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  have hplanch := expect_mul_eq_sum_fourierCoeff_mul (charForm F) (fun x ↦ charForm F (x + a))
  have hexp : autocorr F a =
      (2 : ℝ) ^ n * Finset.univ.expect (fun x : BitString n ↦ charForm F x * charForm F (x + a)) :=
    by
    rw [autocorr_eq_sum, expect_eq_sum_div_card, Finset.card_univ, hcard]
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hpow]
  rw [hexp, hplanch]
  congr 1
  symm
  refine Fintype.sum_equiv supportEquiv _ _ fun u ↦ ?_
  rw [fourierCoeff_comp_add, fourierF_eq_fourierCoeff, chi_supportEquiv_eq_neg_one_pow_dotProduct]
  ring

/-- Autocorrelation at `unitVec i` in terms of `(-1)^{w_i} f̂(w)²`. -/
theorem autocorr_unitVec_eq_fourier_sum {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    autocorr F (unitVec i) =
      (2 : ℝ) ^ n * ∑ w : BitString n, (-1 : ℝ) ^ (w i).toNat * fourierF F w ^ 2 := by
  rw [autocorr_eq_fourier_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [dotProduct_unitVec, mul_comm]

/-- Splitting Parseval's sum by the `i`-th coordinate of `w`. -/
theorem sum_fourierF_sq_split {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    (∑ w ∈ Finset.univ.filter (fun w : BitString n ↦ w i = false), fourierF F w ^ 2) +
      (∑ w ∈ Finset.univ.filter (fun w : BitString n ↦ w i = true), fourierF F w ^ 2) = 1 := by
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BitString n))
    (fun w ↦ w i = false) (fun w ↦ fourierF F w ^ 2)
  have hneg : Finset.univ.filter (fun w : BitString n ↦ ¬w i = false) =
      Finset.univ.filter (fun w : BitString n ↦ w i = true) := by
    ext w
    simp
  rw [hneg, parseval_identity] at hpart
  exact hpart

/-- Signed Fourier-squared sum along coordinate `i` as the difference of the `w_i = 0` and
`w_i = 1` half-sums. -/
theorem sum_sign_fourierF_sq_eq_sub {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    ∑ w : BitString n, (-1 : ℝ) ^ (w i).toNat * fourierF F w ^ 2 =
      (∑ w ∈ Finset.univ.filter (fun w : BitString n ↦ w i = false), fourierF F w ^ 2) -
        (∑ w ∈ Finset.univ.filter (fun w : BitString n ↦ w i = true), fourierF F w ^ 2) := by
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BitString n))
    (fun w ↦ w i = false) (fun w ↦ (-1 : ℝ) ^ (w i).toNat * fourierF F w ^ 2)
  rw [← hpart]
  have h0 : ∑ w ∈ Finset.univ.filter (fun w : BitString n ↦ w i = false),
      (-1 : ℝ) ^ (w i).toNat * fourierF F w ^ 2 =
      ∑ w ∈ Finset.univ.filter (fun w : BitString n ↦ w i = false), fourierF F w ^ 2 := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp [hw]
  have h1 : ∑ w ∈ Finset.univ.filter (fun w : BitString n ↦ ¬w i = false),
      (-1 : ℝ) ^ (w i).toNat * fourierF F w ^ 2 =
      -(∑ w ∈ Finset.univ.filter (fun w : BitString n ↦ w i = true), fourierF F w ^ 2) := by
    have hneg : Finset.univ.filter (fun w : BitString n ↦ ¬w i = false) =
        Finset.univ.filter (fun w : BitString n ↦ w i = true) := by
      ext w
      simp
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp [hw]
  rw [h0, h1]
  ring

/-- SAC characterization via autocorrelation coefficients (Eq. (4),
`main.tex:251-253`): `F` satisfies SAC iff `f̆(a) = 0` for all `a` with `wt(a) = 1`. -/
theorem satisfiesSAC_iff_autocorr_eq_zero {n : ℕ} (F : BooleanFunction n) :
    SatisfiesSAC F ↔ ∀ a : BitString n, weight a = 1 → autocorr F a = 0 := by
  rw [satisfiesSAC_iff]
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
  rw [isBalanced_iff, autocorr_eq_sum]
  have hsum : ∑ x : BitString n, charForm (derivBool F a) x =
      ∑ x : BitString n, charForm F x * charForm F (x + a) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [charForm_derivBool, derivChar_eq]
  rw [hsum]

/-- SAC characterization via unit basis vectors: `F` satisfies SAC iff `f̆(e_i) = 0` for all
`i : Fin n`. -/
theorem satisfiesSAC_iff_autocorr_unitVec_eq_zero {n : ℕ} (F : BooleanFunction n) :
    SatisfiesSAC F ↔ ∀ i : Fin n, autocorr F (unitVec i) = 0 := by
  rw [satisfiesSAC_iff_autocorr_eq_zero]
  constructor
  · intro h i
    exact h (unitVec i) (weight_unitVec i)
  · intro h a ha
    obtain ⟨i, rfl⟩ := (weight_eq_one_iff a).mp ha
    exact h i

/-- SAC characterization via Fourier coefficients (Eq. (1),
`main.tex:232-235`): `F` satisfies SAC iff `∑_{w ∈ 𝔽₂ⁿ} (-1)^{w · c} f̂(w)² = 0` for all
`wt(c) = 1`. -/
theorem satisfiesSAC_iff_fourier_eq_zero {n : ℕ} (F : BooleanFunction n) :
    SatisfiesSAC F ↔
      ∀ c : BitString n, weight c = 1 →
        ∑ w : BitString n, (-1 : ℝ) ^ (w ⬝ᵥ c).toNat * fourierF F w ^ 2 = 0 := by
  rw [satisfiesSAC_iff_autocorr_eq_zero]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  refine forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
  rw [autocorr_eq_fourier_sum, mul_eq_zero, or_iff_right hpow]
  have hcomm : ∑ u : BitString n, fourierF F u ^ 2 * (-1 : ℝ) ^ (u ⬝ᵥ c).toNat =
      ∑ w : BitString n, (-1 : ℝ) ^ (w ⬝ᵥ c).toNat * fourierF F w ^ 2 := by
    refine Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
  rw [hcomm]

/-- Coordinate form of the Fourier SAC criterion (Eq. (2), first line,
`main.tex:240`). -/
theorem satisfiesSAC_iff_coord_fourier_eq_zero {n : ℕ} (F : BooleanFunction n) :
    SatisfiesSAC F ↔
      ∀ i : Fin n, ∑ w : BitString n, (-1 : ℝ) ^ (w i).toNat * fourierF F w ^ 2 = 0 := by
  rw [satisfiesSAC_iff_autocorr_unitVec_eq_zero]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  refine forall_congr' fun i ↦ ?_
  rw [autocorr_unitVec_eq_fourier_sum, mul_eq_zero, or_iff_right hpow]

/-- Half-split form of the Fourier SAC criterion (Eq. (2), second line,
`main.tex:241`): for every `i`, both `{w : w_i = 0}` and `{w : w_i = 1}` carry Fourier weight `1/2`.
-/
theorem satisfiesSAC_iff_half_split {n : ℕ} (F : BooleanFunction n) :
    SatisfiesSAC F ↔
      ∀ i : Fin n,
        (∑ w ∈ Finset.univ.filter (fun w : BitString n ↦ w i = false), fourierF F w ^ 2 = 1 / 2) ∧
        (∑ w ∈ Finset.univ.filter (fun w : BitString n ↦ w i = true), fourierF F w ^ 2 = 1 / 2) :=
  by
  rw [satisfiesSAC_iff_coord_fourier_eq_zero]
  refine forall_congr' fun i ↦ ?_
  rw [sum_sign_fourierF_sq_eq_sub]
  have hsplit := sum_fourierF_sq_split F i
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    linarith

/-- Complementing a Boolean function preserves SAC. -/
theorem satisfiesSAC_not_iff {n : ℕ} (F : BooleanFunction n) :
    SatisfiesSAC (fun x ↦ !F x) ↔ SatisfiesSAC F := by
  simp only [satisfiesSAC_iff_autocorr_eq_zero, autocorr_not]

/-! ### Bias identities and bounds (Section 3, Eq. (6)) -/

/-- Bias equals `2ⁿ` times the uniform expectation of the character form (Eq. (6),
`main.tex:269`). -/
theorem bias_eq_two_pow_mul_expect {n : ℕ} (G : BooleanFunction n) :
    bias G = (2 : ℝ) ^ n * Finset.univ.expect (fun x : BitString n ↦ charForm G x) := by
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [bias_eq_sum, expect_eq_sum_div_card, Finset.card_univ, hcard]
  field_simp [hpow]

/-- Bias equals `2ⁿ - 2 · wt(G)` (Eq. (6), `main.tex:270`). -/
theorem bias_eq_two_pow_sub_two_mul_weight {n : ℕ} (G : BooleanFunction n) :
    bias G = (2 : ℝ) ^ n - 2 * (funcWeight G : ℝ) := by
  rw [bias_eq_sum, funcWeight_eq]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BitString n))
    (fun x ↦ G x = true) (fun x ↦ charForm G x)
  rw [← hpart]
  have hT : ∑ x ∈ Finset.univ.filter (fun x : BitString n ↦ G x = true), charForm G x =
      -(#{x : BitString n | G x = true} : ℝ) := by
    have hcongr : ∑ x ∈ Finset.univ.filter (fun x : BitString n ↦ G x = true), charForm G x =
        ∑ _x ∈ Finset.univ.filter (fun x : BitString n ↦ G x = true), (-1 : ℝ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [charForm_eq, hx, signVal_true]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  have hF : ∑ x ∈ Finset.univ.filter (fun x : BitString n ↦ ¬G x = true), charForm G x =
      (#{x : BitString n | ¬G x = true} : ℝ) := by
    have hcongr : ∑ x ∈ Finset.univ.filter (fun x : BitString n ↦ ¬G x = true), charForm G x =
        ∑ _x ∈ Finset.univ.filter (fun x : BitString n ↦ ¬G x = true), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hx
      rw [charForm_eq, hx, signVal_false]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : #{x : BitString n | G x = true} + #{x : BitString n | ¬G x = true} = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString n)))
      (fun x ↦ G x = true)
    simpa [Fintype.card_bool] using h
  have hcardR : (#{x : BitString n | G x = true} : ℝ) +
      (#{x : BitString n | ¬G x = true} : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast hcard
  rw [hT, hF]
  linarith

/-- Bias in terms of the difference of uniform probabilities `Pr[g = 1] - Pr[g = -1]`
(Eq. (6), `main.tex:269`). -/
theorem bias_eq_two_pow_mul_prob_sub {n : ℕ} (G : BooleanFunction n) :
    bias G = (2 : ℝ) ^ n *
      ((#{x : BitString n | charForm G x = 1} : ℝ) / (2 : ℝ) ^ n -
        (#{x : BitString n | charForm G x = -1} : ℝ) / (2 : ℝ) ^ n) := by
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpos : #{x : BitString n | charForm G x = 1} = #{x : BitString n | ¬G x = true} := by
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    cases h : G x <;> simp [charForm_eq, h]
    norm_num
  have hneg : #{x : BitString n | charForm G x = -1} = #{x : BitString n | G x = true} := by
    refine congrArg Finset.card (Finset.filter_congr fun x _ ↦ ?_)
    cases h : G x <;> simp [charForm_eq, h]
    norm_num
  have hcard : #{x : BitString n | G x = true} + #{x : BitString n | ¬G x = true} = 2 ^ n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString n)))
      (fun x ↦ G x = true)
    simpa [Fintype.card_bool] using h
  have hcardR : (#{x : BitString n | G x = true} : ℝ) +
      (#{x : BitString n | ¬G x = true} : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast hcard
  rw [bias_eq_two_pow_sub_two_mul_weight, funcWeight_eq, hpos, hneg]
  field_simp [hpow]
  linarith

/-- The bias satisfies `-2ⁿ ≤ B[g] ≤ 2ⁿ` (Section 3, `main.tex:274`). -/
theorem bias_bounds {n : ℕ} (G : BooleanFunction n) :
    -(2 : ℝ) ^ n ≤ bias G ∧ bias G ≤ (2 : ℝ) ^ n := by
  rw [bias_eq_two_pow_sub_two_mul_weight, funcWeight_eq]
  have hle : (#{x : BitString n | G x = true} : ℕ) ≤ 2 ^ n := by
    calc #{x : BitString n | G x = true}
      _ ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_filter_le _ _
      _ = 2 ^ n := by simp [Fintype.card_bool]
  have hleR : (#{x : BitString n | G x = true} : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hle
  have h0 : (0 : ℝ) ≤ (#{x : BitString n | G x = true} : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

/-- A Boolean function is balanced iff its bias vanishes (`main.tex:274`). -/
theorem isBalanced_iff_bias_eq_zero {n : ℕ} (G : BooleanFunction n) :
    IsBalanced G ↔ bias G = 0 := by
  rw [isBalanced_iff, bias_eq_sum]

/-- A Boolean function is balanced iff `2 · wt(G) = 2ⁿ`. -/
theorem isBalanced_iff_two_mul_funcWeight {n : ℕ} (G : BooleanFunction n) :
    IsBalanced G ↔ 2 * funcWeight G = 2 ^ n := by
  rw [isBalanced_iff_bias_eq_zero, bias_eq_two_pow_sub_two_mul_weight]
  constructor
  · intro h
    have hR : (2 * funcWeight G : ℝ) = (2 ^ n : ℝ) := by linarith
    exact_mod_cast hR
  · intro h
    have hR : (2 * funcWeight G : ℝ) = (2 ^ n : ℝ) := by exact_mod_cast h
    linarith

/-- The bias of the derivative `Δ_a F` equals the autocorrelation `f̆(a)` (`main.tex:309`). -/
theorem bias_derivBool_eq_autocorr {n : ℕ} (F : BooleanFunction n) (a : BitString n) :
    bias (derivBool F a) = autocorr F a := by
  rw [bias_eq_sum, autocorr_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [charForm_derivBool, derivChar_eq]

/-! ### Refutation of Theorem 1 (`\label{class-test}`, Eq. `\label{closeness}`) -/

/-- No `1`-variable Boolean function satisfies the Strict Avalanche Criterion. -/
theorem not_exists_satisfiesSAC_one : ¬ ∃ F : BooleanFunction 1, SatisfiesSAC F := by
  rintro ⟨F, hF⟩
  have h0 := (satisfiesSAC_iff_autocorr_unitVec_eq_zero F).mp hF 0
  rw [autocorr_eq_sum] at h0
  have hsum : ∑ x : BitString 1, charForm F x * charForm F (x + unitVec 0) =
      charForm F (fun _ ↦ false) * charForm F (fun _ ↦ true) +
      charForm F (fun _ ↦ true) * charForm F (fun _ ↦ false) := by
    have huniv : (Finset.univ : Finset (BitString 1)) =
        {fun _ ↦ false, fun _ ↦ true} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx : x 0
      · left; funext j; fin_cases j; exact hx
      · right; funext j; fin_cases j; exact hx
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
      intro h; have := congrFun h 0; simp at this
    rw [huniv, Finset.sum_pair hne]
    have hadd0 : (fun _ : Fin 1 ↦ false) + unitVec 0 = fun _ ↦ true := by
      funext j
      fin_cases j
      rw [add_unitVec_apply]
      rfl
    have hadd1 : (fun _ : Fin 1 ↦ true) + unitVec 0 = fun _ ↦ false := by
      funext j
      fin_cases j
      rw [add_unitVec_apply]
      rfl
    rw [hadd0, hadd1]
  rw [hsum] at h0
  cases h00 : F (fun _ ↦ false) <;> cases h11 : F (fun _ ↦ true) <;>
    simp [charForm_eq, h00, h11] at h0 <;> norm_num at h0

/-- The parity function `F(x) = ⊕_i x_i` has autocorrelation `-2ⁿ` in every unit direction. -/
theorem autocorr_parity_unitVec (n : ℕ) (i : Fin n) :
    autocorr (parity n) (unitVec i) = -(2 : ℝ) ^ n := by
  rw [autocorr_eq_sum]
  have hterm : ∀ x : BitString n,
      charForm (parity n) x * charForm (parity n) (x + unitVec i) = -1 := by
    intro x
    rw [add_unitVec_eq_update, charForm_eq, charForm_eq, parity_update_not, signVal_not]
    have hsq := signVal_mul_self (parity n x)
    linarith
  simp [hterm, Fintype.card_bool]

/-- For the parity function on `n` variables, the literal Theorem 1 expression `literalEpsilon` is
`-n · 2ⁿ / 2`, which is strictly negative for all `n ≥ 1`. -/
theorem literalEpsilon_parity (n : ℕ) :
    literalEpsilon (parity n) = -((n : ℝ) * (2 : ℝ) ^ n / 2) := by
  rw [literalEpsilon_eq_sum_fin]
  simp only [autocorr_parity_unitVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Counterexample family to literal Theorem 1 (`\label{class-test}`, `main.tex:299-306`): for every
`n ≥ 1`, `parity n` has `literalEpsilon (parity n) < 0 ≤ hammingDist (parity n) G` for every
Boolean function `G`. -/
theorem theorem1_refuted_parity {n : ℕ} (hn : 1 ≤ n) :
    literalEpsilon (parity n) < 0 ∧
      ∀ G : BooleanFunction n, SatisfiesSAC G →
        literalEpsilon (parity n) < (hammingDist (parity n) G : ℝ) := by
  have hneg : literalEpsilon (parity n) < 0 := by
    rw [literalEpsilon_parity]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    linarith [div_pos (mul_pos hnR hpow) (show (0 : ℝ) < 2 by norm_num)]
  refine ⟨hneg, fun G _ ↦ lt_of_lt_of_le hneg (Nat.cast_nonneg _)⟩

/-- Half-parity Boolean function on `2k` variables: `F(x) = x_0 ⊕ ⋯ ⊕ x_{k-1}`. Its positive and
negative unit-weight derivative biases cancel to `literalEpsilon = 0`, yet it is far from every
SAC function. -/
def halfParity (k : ℕ) : BooleanFunction (2 * k) :=
  parityOn (Finset.univ.filter fun i : Fin (2 * k) ↦ i.val < k)

/-- Autocorrelation of `halfParity k` along each unit direction `e_i`. -/
theorem autocorr_halfParity_unitVec (k : ℕ) (i : Fin (2 * k)) :
    autocorr (halfParity k) (unitVec i) =
      if i.val < k then -(2 : ℝ) ^ (2 * k) else (2 : ℝ) ^ (2 * k) := by
  rw [autocorr_eq_sum]
  set S : Finset (Fin (2 * k)) := Finset.univ.filter fun j : Fin (2 * k) ↦ j.val < k
  by_cases hi : i.val < k
  · have hmem : i ∈ S := by simp [S, hi]
    have hterm : ∀ x : BitString (2 * k),
        charForm (halfParity k) x * charForm (halfParity k) (x + unitVec i) = -1 := by
      intro x
      rw [add_unitVec_eq_update, charForm_eq, charForm_eq, halfParity,
        parityOn_update_not hmem, signVal_not]
      have hsq := signVal_mul_self (parityOn S x)
      linarith
    simp [hi, hterm, Fintype.card_bool]
  · have hnot : i ∉ S := by simp [S, hi]
    have hterm : ∀ x : BitString (2 * k),
        charForm (halfParity k) x * charForm (halfParity k) (x + unitVec i) = 1 := by
      intro x
      rw [add_unitVec_eq_update, charForm_eq, charForm_eq, halfParity,
        parityOn_update_of_notMem hnot, signVal_mul_self]
    simp [hi, hterm, Fintype.card_bool]

/-- The literal Theorem 1 expression `literalEpsilon (halfParity k)` vanishes identically. -/
theorem literalEpsilon_halfParity (k : ℕ) : literalEpsilon (halfParity k) = 0 := by
  rw [literalEpsilon_eq_sum_fin]
  simp only [autocorr_halfParity_unitVec]
  rw [Finset.sum_ite]
  have hlt : #(Finset.univ.filter fun i : Fin (2 * k) ↦ i.val < k) = k := by
    have hbij : Finset.univ.filter (fun i : Fin (2 * k) ↦ i.val < k) =
        Finset.univ.image (fun j : Fin k ↦ (⟨j.val, by omega⟩ : Fin (2 * k))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
  have hge : #(Finset.univ.filter fun i : Fin (2 * k) ↦ ¬i.val < k) = k := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * k)))) (fun i ↦ i.val < k)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    omega
  simp only [Finset.sum_const, nsmul_eq_mul, hlt, hge]
  ring

/-! ### True structural closeness bounds and SAC existence -/

/-- Exact Lipschitz bound on autocorrelation under Hamming distance: changing `F` to `G` alters
every autocorrelation coefficient by at most `4 · hammingDist F G`. -/
theorem abs_autocorr_sub_le_four_mul_hammingDist {n : ℕ} (F G : BooleanFunction n)
    (a : BitString n) :
    |autocorr F a - autocorr G a| ≤ 4 * (hammingDist F G : ℝ) := by
  rw [autocorr_eq_sum, autocorr_eq_sum, ← Finset.sum_sub_distrib]
  have hpt : ∀ x : BitString n,
      |charForm F x * charForm F (x + a) - charForm G x * charForm G (x + a)| ≤
        (if F x ≠ G x then (2 : ℝ) else 0) + (if F (x + a) ≠ G (x + a) then (2 : ℝ) else 0) := by
    intro x
    by_cases h1 : F x = G x <;> by_cases h2 : F (x + a) = G (x + a)
    · simp [charForm_eq, h1, h2]
    · have hle : |charForm F x * charForm F (x + a) - charForm G x * charForm G (x + a)| ≤ 2 := by
        calc |charForm F x * charForm F (x + a) - charForm G x * charForm G (x + a)|
          _ ≤ |charForm F x * charForm F (x + a)| + |charForm G x * charForm G (x + a)| :=
              abs_sub _ _
          _ = 2 := by simp [abs_mul]; norm_num
      simp only [h1, h2, ne_eq, not_true_eq_false, ↓reduceIte, not_false_eq_true, zero_add]
      exact hle
    · have hle : |charForm F x * charForm F (x + a) - charForm G x * charForm G (x + a)| ≤ 2 := by
        calc |charForm F x * charForm F (x + a) - charForm G x * charForm G (x + a)|
          _ ≤ |charForm F x * charForm F (x + a)| + |charForm G x * charForm G (x + a)| :=
              abs_sub _ _
          _ = 2 := by simp [abs_mul]; norm_num
      simp only [h1, h2, ne_eq, not_false_eq_true, ↓reduceIte, not_true_eq_false, add_zero]
      exact hle
    · have hle : |charForm F x * charForm F (x + a) - charForm G x * charForm G (x + a)| ≤ 2 := by
        calc |charForm F x * charForm F (x + a) - charForm G x * charForm G (x + a)|
          _ ≤ |charForm F x * charForm F (x + a)| + |charForm G x * charForm G (x + a)| :=
              abs_sub _ _
          _ = 2 := by simp [abs_mul]; norm_num
      simp only [h1, h2, ne_eq, not_false_eq_true, ↓reduceIte]
      linarith
  have h1sum : ∑ x : BitString n, (if F x ≠ G x then (2 : ℝ) else 0) =
      2 * (hammingDist F G : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hammingDist, mul_comm]
  have h2sum : ∑ x : BitString n, (if F (x + a) ≠ G (x + a) then (2 : ℝ) else 0) =
      2 * (hammingDist F G : ℝ) := by
    have hequiv : ∑ x : BitString n, (if F (x + a) ≠ G (x + a) then (2 : ℝ) else 0) =
        ∑ y : BitString n, (if F y ≠ G y then (2 : ℝ) else 0) :=
      Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ ↦ rfl
    rw [hequiv, h1sum]
  calc |∑ x : BitString n, (charForm F x * charForm F (x + a) -
          charForm G x * charForm G (x + a))|
    _ ≤ ∑ x : BitString n,
          |charForm F x * charForm F (x + a) - charForm G x * charForm G (x + a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : BitString n,
          ((if F x ≠ G x then (2 : ℝ) else 0) + (if F (x + a) ≠ G (x + a) then (2 : ℝ) else 0)) :=
        Finset.sum_le_sum fun x _ ↦ hpt x
    _ = 2 * (hammingDist F G : ℝ) + 2 * (hammingDist F G : ℝ) := by
        rw [Finset.sum_add_distrib, h1sum, h2sum]
    _ = 4 * (hammingDist F G : ℝ) := by ring

/-- Lower bound on Hamming distance to any SAC function from any single unit-weight autocorrelation:
`|f̆(a)| ≤ 4 · hammingDist F G`. -/
theorem abs_autocorr_le_four_mul_hammingDist_of_sac {n : ℕ} {F G : BooleanFunction n}
    (hG : SatisfiesSAC G) {a : BitString n} (ha : weight a = 1) :
    |autocorr F a| ≤ 4 * (hammingDist F G : ℝ) := by
  have hGa : autocorr G a = 0 := (satisfiesSAC_iff_autocorr_eq_zero G).mp hG a ha
  simpa [hGa] using abs_autocorr_sub_le_four_mul_hammingDist F G a

/-- Averaged lower bound on Hamming distance to any SAC function across all `n` unit directions. -/
theorem sum_abs_autocorr_le_four_mul_n_mul_hammingDist_of_sac {n : ℕ} {F G : BooleanFunction n}
    (hG : SatisfiesSAC G) :
    ∑ a ∈ weightLayer n 1, |autocorr F a| ≤ 4 * (n : ℝ) * (hammingDist F G : ℝ) := by
  calc ∑ a ∈ weightLayer n 1, |autocorr F a|
    _ = ∑ i : Fin n, |autocorr F (unitVec i)| := sum_weightLayer_one _
    _ ≤ ∑ _i : Fin n, 4 * (hammingDist F G : ℝ) :=
        Finset.sum_le_sum fun i _ ↦
          abs_autocorr_le_four_mul_hammingDist_of_sac hG (weight_unitVec i)
    _ = 4 * (n : ℝ) * (hammingDist F G : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Counterexample family to literal Theorem 1 (`\label{class-test}`, `main.tex:299-306`) even
under `n ≥ 2` and `literalEpsilon F ≥ 0`: for every `k ≥ 1`, `halfParity k` on `2k` variables has
`literalEpsilon (halfParity k) = 0`, yet every SAC function `G` is at Hamming distance at least
`2^{2k - 2} > 0`. -/
theorem theorem1_refuted_nonneg_eps {k : ℕ} (hk : 1 ≤ k) :
    literalEpsilon (halfParity k) = 0 ∧
      ∀ G : BooleanFunction (2 * k), SatisfiesSAC G →
        (2 : ℝ) ^ (2 * k - 2) ≤ (hammingDist (halfParity k) G : ℝ) := by
  refine ⟨literalEpsilon_halfParity k, fun G hG ↦ ?_⟩
  have h0 : (0 : ℕ) < 2 * k := by omega
  let i0 : Fin (2 * k) := ⟨0, h0⟩
  have hlb := abs_autocorr_le_four_mul_hammingDist_of_sac (F := halfParity k) hG
    (weight_unitVec i0)
  rw [autocorr_halfParity_unitVec] at hlb
  have hi0 : i0.val < k := by dsimp [i0]; omega
  rw [ite_eq_left hi0, abs_neg, abs_of_nonneg (by positivity)] at hlb
  have hpow : (2 : ℝ) ^ (2 * k) = 4 * (2 : ℝ) ^ (2 * k - 2) := by
    have h2 : 2 * k = (2 * k - 2) + 2 := by omega
    conv_lhs => rw [h2, pow_add]
    ring
  rw [hpow] at hlb
  linarith

/-- Public disproof of the literal universal statement of Theorem 1 (`\label{class-test}`,
Eq. `\label{closeness}`, `main.tex:299-306`). -/
theorem theorem1_refuted :
    ¬ (∀ (n : ℕ) (F : BooleanFunction n),
        ∃ G : BooleanFunction n, SatisfiesSAC G ∧ (hammingDist F G : ℝ) ≤ literalEpsilon F) := by
  intro h
  obtain ⟨G, hG, hle⟩ := h 2 (parity 2)
  have hlt := (theorem1_refuted_parity (n := 2) (by omega)).2 G hG
  linarith

/-- Public disproof of Theorem 1 even when restricted to `n ≥ 2` and `0 ≤ literalEpsilon F`. -/
theorem theorem1_refuted_two_le_nonneg :
    ¬ (∀ (n : ℕ), 2 ≤ n → ∀ F : BooleanFunction n, 0 ≤ literalEpsilon F →
        ∃ G : BooleanFunction n, SatisfiesSAC G ∧ (hammingDist F G : ℝ) ≤ literalEpsilon F) := by
  intro h
  have hhalf := theorem1_refuted_nonneg_eps (k := 1) le_rfl
  obtain ⟨G, hG, hle⟩ := h 2 le_rfl (halfParity 1) (by rw [hhalf.1])
  have hlb := hhalf.2 G hG
  rw [hhalf.1] at hle
  have hlb' : (1 : ℝ) ≤ (hammingDist (halfParity 1) G : ℝ) := by simpa using hlb
  linarith

/-- Explicit SAC Boolean function `G_0(x) = x_0 ∧ (x_1 ⊕ ⋯ ⊕ x_{n-1})` for all `n ≥ 2`. -/
def sacExample {n : ℕ} (hn : 2 ≤ n) : BooleanFunction n :=
  fun x ↦ x ⟨0, by omega⟩ && parityOn (Finset.univ.erase ⟨0, by omega⟩) x

/-- `sacExample hn` satisfies the Strict Avalanche Criterion for every `n ≥ 2`. -/
theorem satisfiesSAC_sacExample {n : ℕ} (hn : 2 ≤ n) : SatisfiesSAC (sacExample hn) := by
  rw [satisfiesSAC_iff]
  intro c hc
  obtain ⟨i, rfl⟩ := (weight_eq_one_iff c).mp hc
  have hbal_parityOn : ∀ S : Finset (Fin n), S.Nonempty → IsBalanced (parityOn S) := by
    intro S hS
    rw [isBalanced_iff_two_mul_funcWeight, funcWeight_eq]
    have hcard := card_filter_parityOn_eq hS true
    rw [Fintype.card_fin] at hcard
    rw [hcard]
    have hn1 : 1 ≤ n := by omega
    conv_rhs => rw [← Nat.sub_add_cancel hn1, pow_succ, mul_comm]
  by_cases hi : i = ⟨0, by omega⟩
  · rw [hi]
    have hder : derivBool (sacExample hn) (unitVec ⟨0, by omega⟩) =
        parityOn (Finset.univ.erase ⟨0, by omega⟩) := by
      funext x
      rw [derivBool_eq, add_unitVec_eq_update]
      dsimp only [sacExample]
      have hnot : (⟨0, by omega⟩ : Fin n) ∉ (Finset.univ.erase ⟨0, by omega⟩ : Finset (Fin n)) :=
        Finset.notMem_erase _ _
      rw [Function.update_self, parityOn_update_of_notMem hnot]
      cases x ⟨0, by omega⟩ <;> cases parityOn (Finset.univ.erase ⟨0, by omega⟩) x <;> rfl
    rw [hder]
    refine hbal_parityOn (Finset.univ.erase ⟨0, by omega⟩) ⟨⟨1, by omega⟩, ?_⟩
    simp
  · have hder : derivBool (sacExample hn) (unitVec i) = parityOn {⟨0, by omega⟩} := by
      funext x
      rw [derivBool_eq, add_unitVec_eq_update]
      dsimp only [sacExample]
      have hmem : i ∈ (Finset.univ.erase ⟨0, by omega⟩ : Finset (Fin n)) :=
        Finset.mem_erase.mpr ⟨hi, by simp⟩
      have hne : (⟨0, by omega⟩ : Fin n) ≠ i := Ne.symm hi
      rw [Function.update_of_ne hne, parityOn_update_not hmem, parityOn_singleton]
      cases x ⟨0, by omega⟩ <;> cases parityOn (Finset.univ.erase ⟨0, by omega⟩) x <;> rfl
    rw [hder]
    exact hbal_parityOn {⟨0, by omega⟩} (Finset.singleton_nonempty _)

/-- For every `n ≥ 2`, there exists a Boolean function satisfying SAC (non-vacuity of SAC). -/
theorem exists_satisfiesSAC {n : ℕ} (hn : 2 ≤ n) : ∃ G : BooleanFunction n, SatisfiesSAC G :=
  ⟨sacExample hn, satisfiesSAC_sacExample hn⟩

/-- Universal upper bound: for every `n ≥ 2` and every `F ∈ 𝔅_n`, there exists a SAC function
within Hamming distance `2^{n-1}` of `F`. -/
theorem exists_satisfiesSAC_hammingDist_le_half {n : ℕ} (hn : 2 ≤ n) (F : BooleanFunction n) :
    ∃ G : BooleanFunction n, SatisfiesSAC G ∧ hammingDist F G ≤ 2 ^ (n - 1) := by
  let G := sacExample hn
  have hG : SatisfiesSAC G := satisfiesSAC_sacExample hn
  have hG' : SatisfiesSAC (fun x ↦ !G x) := (satisfiesSAC_not_iff G).mpr hG
  have hsum : hammingDist F G + hammingDist F (fun x ↦ !G x) = 2 ^ n := by
    have hcomp : Finset.univ.filter (fun x : BitString n ↦ F x ≠ !G x) =
        Finset.univ.filter (fun x : BitString n ↦ ¬F x ≠ G x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases F x <;> cases G x <;> decide
    rw [hammingDist, hammingDist, hcomp]
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString n)))
      (fun x ↦ F x ≠ G x)
    simpa [Fintype.card_bool] using h
  have h2 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have hn1 : 1 ≤ n := by omega
    conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
    ring
  by_cases hle : hammingDist F G ≤ 2 ^ (n - 1)
  · exact ⟨G, hG, hle⟩
  · exact ⟨fun x ↦ !G x, hG', by omega⟩

/-- Half-cube characterization of unit-weight autocorrelation: every pair `{x, x + e_i}`
contributes identically, so `f̆(e_i) = 2 ∑_{x_i = 0} f(x) f(x + e_i)`. -/
private theorem autocorr_unitVec_eq_two_mul_half {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    autocorr F (unitVec i) =
      2 * ∑ x ∈ Finset.univ.filter (fun x : BitString n ↦ x i = false),
        charForm F x * charForm F (x + unitVec i) := by
  rw [autocorr_eq_sum]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BitString n))
    (fun x ↦ x i = false) (fun x ↦ charForm F x * charForm F (x + unitVec i))
  rw [← hpart]
  have hadd_self : unitVec i + unitVec i = 0 := by
    funext j
    simp [Pi.add_apply, Bool.add_eq_xor, Bool.zero_eq_false]
  have hbij : ∑ x ∈ Finset.univ.filter (fun x : BitString n ↦ ¬x i = false),
      charForm F x * charForm F (x + unitVec i) =
      ∑ x ∈ Finset.univ.filter (fun x : BitString n ↦ x i = false),
        charForm F x * charForm F (x + unitVec i) := by
    refine Finset.sum_nbij (fun x ↦ x + unitVec i) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at hx ⊢
      rw [add_unitVec_apply, ite_eq_left rfl, hx]
      rfl
    · intro x _ y _ hxy
      have := congrArg (· + unitVec i) hxy
      simpa [add_assoc, hadd_self] using this
    · intro y hy
      refine ⟨y + unitVec i, ?_, by simp [add_assoc, hadd_self]⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.not_eq_false] at hy ⊢
      rw [add_unitVec_apply, ite_eq_left rfl, hy]
      rfl
    · intro x _
      rw [add_assoc, hadd_self, add_zero, mul_comm]
  rw [hbij, two_mul]

/-- Cardinality of the half-cube `{x ∈ 𝔽₂ⁿ : x_i = 0}` is `2^{n - 1}` for `n ≥ 1`. -/
private theorem card_half_cube {n : ℕ} (i : Fin n) :
    #(Finset.univ.filter (fun x : BitString n ↦ x i = false)) = 2 ^ (n - 1) := by
  have hset : Finset.univ.filter (fun x : BitString n ↦ x i = false) =
      Finset.univ.filter (fun x : BitString n ↦ parityOn {i} x = false) := by
    ext x
    simp [parityOn_singleton]
  rw [hset]
  simpa [Fintype.card_fin] using card_filter_parityOn_eq (Finset.singleton_nonempty i) false

/-- For `n ≥ 2`, every unit-weight autocorrelation `f̆(e_i)` is an integer multiple of `4`, and
the exact minimum Hamming distance from `F` to a Boolean function `G` with `ğ(e_i) = 0` is
`|f̆(e_i)| / 4` (clarifying the factor-of-2 discrepancy in the proof of Theorem 1,
`main.tex:311`). -/
theorem single_direction_exact_distance {n : ℕ} (hn : 2 ≤ n) (F : BooleanFunction n) (i : Fin n) :
    (∃ k : ℤ, autocorr F (unitVec i) = 4 * (k : ℝ)) ∧
      ∃ G : BooleanFunction n,
        autocorr G (unitVec i) = 0 ∧ 4 * (hammingDist F G : ℝ) = |autocorr F (unitVec i)| := by
  set H0 : Finset (BitString n) := Finset.univ.filter (fun x : BitString n ↦ x i = false)
  set Ppos : Finset (BitString n) := H0.filter (fun x ↦ F x = F (x + unitVec i))
  set Pneg : Finset (BitString n) := H0.filter (fun x ↦ ¬F x = F (x + unitVec i))
  have hH0_card : #H0 = 2 * 2 ^ (n - 2) := by
    rw [card_half_cube]
    have h1 : n - 1 = (n - 2) + 1 := by omega
    rw [h1, pow_succ, mul_comm]
  have hP_sum : #Ppos + #Pneg = 2 * 2 ^ (n - 2) := by
    rw [← hH0_card]
    exact Finset.card_filter_add_card_filter_not (s := H0) (fun x ↦ F x = F (x + unitVec i))
  have hauto : autocorr F (unitVec i) = 4 * ((#Ppos : ℝ) - (2 ^ (n - 2) : ℝ)) := by
    rw [autocorr_unitVec_eq_two_mul_half]
    have hsplit := Finset.sum_filter_add_sum_filter_not H0 (fun x ↦ F x = F (x + unitVec i))
      (fun x ↦ charForm F x * charForm F (x + unitVec i))
    rw [← hsplit]
    have hpos : ∑ x ∈ Ppos, charForm F x * charForm F (x + unitVec i) = (#Ppos : ℝ) := by
      have hc : ∑ x ∈ Ppos, charForm F x * charForm F (x + unitVec i) =
          ∑ _x ∈ Ppos, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hfx := (Finset.mem_filter.mp hx).2
        rw [charForm_eq, charForm_eq, signVal_mul_signVal, ite_eq_left hfx]
      rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hneg : ∑ x ∈ Pneg, charForm F x * charForm F (x + unitVec i) = -(#Pneg : ℝ) := by
      have hc : ∑ x ∈ Pneg, charForm F x * charForm F (x + unitVec i) =
          ∑ _x ∈ Pneg, (-1 : ℝ) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hfx := (Finset.mem_filter.mp hx).2
        rw [charForm_eq, charForm_eq, signVal_mul_signVal, ite_eq_right hfx]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
      ring
    have hP_sumR : (#Ppos : ℝ) + (#Pneg : ℝ) = 2 * (2 ^ (n - 2) : ℝ) := by exact_mod_cast hP_sum
    rw [hpos, hneg]
    linarith
  refine ⟨⟨(#Ppos : ℤ) - (2 ^ (n - 2) : ℤ), by push_cast; exact hauto⟩, ?_⟩
  have hflip : ∀ S : Finset (BitString n), S ⊆ H0 →
      let G : BooleanFunction n := fun x ↦ if x ∈ S then !F x else F x
      hammingDist F G = #S ∧
      autocorr G (unitVec i) = autocorr F (unitVec i) -
        4 * ∑ x ∈ S, charForm F x * charForm F (x + unitVec i) := by
    intro S hSH0
    dsimp only
    constructor
    · rw [hammingDist]
      have hf : Finset.univ.filter (fun x : BitString n ↦
          F x ≠ if x ∈ S then !F x else F x) = S := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x ∈ S
        · simp [hx]
        · simp [hx]
      rw [hf]
    · rw [autocorr_unitVec_eq_two_mul_half, autocorr_unitVec_eq_two_mul_half]
      have hnotmem : ∀ x ∈ H0, x + unitVec i ∉ S := by
        intro x hx hmem
        have h1 := (Finset.mem_filter.mp hx).2
        have h2 := (Finset.mem_filter.mp (hSH0 hmem)).2
        rw [add_unitVec_apply, ite_eq_left rfl, h1] at h2
        simp at h2
      have hterm : ∀ x ∈ H0,
          charForm (fun y ↦ if y ∈ S then !F y else F y) x *
            charForm (fun y ↦ if y ∈ S then !F y else F y) (x + unitVec i) =
          charForm F x * charForm F (x + unitVec i) -
            if x ∈ S then 2 * (charForm F x * charForm F (x + unitVec i)) else 0 := by
        intro x hx
        have hxa : x + unitVec i ∉ S := hnotmem x hx
        by_cases hxs : x ∈ S
        · simp only [hxs, hxa, ↓reduceIte, charForm_eq, signVal_not]
          ring
        · simp only [hxs, hxa, ↓reduceIte, charForm_eq, sub_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr hSH0, ← Finset.mul_sum]
      ring
  by_cases hcmp : 2 ^ (n - 2) ≤ #Ppos
  · obtain ⟨S, hSP, hScard⟩ :=
      Finset.exists_subset_card_eq (show #Ppos - 2 ^ (n - 2) ≤ #Ppos by omega)
    have hSH0 : S ⊆ H0 := hSP.trans (Finset.filter_subset _ _)
    obtain ⟨hdist, hautoG⟩ := hflip S hSH0
    refine ⟨fun x ↦ if x ∈ S then !F x else F x, ?_, ?_⟩
    · have hsumS : ∑ x ∈ S, charForm F x * charForm F (x + unitVec i) = (#S : ℝ) := by
        have hc : ∑ x ∈ S, charForm F x * charForm F (x + unitVec i) = ∑ _x ∈ S, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hfx := (Finset.mem_filter.mp (hSP hx)).2
          rw [charForm_eq, charForm_eq, signVal_mul_signVal, ite_eq_left hfx]
        rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hSR : (#S : ℝ) = (#Ppos : ℝ) - (2 ^ (n - 2) : ℝ) := by
        rw [hScard, Nat.cast_sub hcmp]
        push_cast
        rfl
      rw [hautoG, hsumS, hSR, hauto]
      ring
    · have hSR : (#S : ℝ) = (#Ppos : ℝ) - (2 ^ (n - 2) : ℝ) := by
        rw [hScard, Nat.cast_sub hcmp]
        push_cast
        rfl
      have hnn : 0 ≤ (#Ppos : ℝ) - (2 ^ (n - 2) : ℝ) := by
        have hcmpR : (2 ^ (n - 2) : ℝ) ≤ (#Ppos : ℝ) := by exact_mod_cast hcmp
        linarith
      rw [hdist, hSR, hauto, abs_of_nonneg (by linarith)]
  · have hlt : #Ppos < 2 ^ (n - 2) := Nat.lt_of_not_ge hcmp
    have hleNeg : 2 ^ (n - 2) - #Ppos ≤ #Pneg := by omega
    obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq hleNeg
    have hSH0 : S ⊆ H0 := hSP.trans (Finset.filter_subset _ _)
    obtain ⟨hdist, hautoG⟩ := hflip S hSH0
    refine ⟨fun x ↦ if x ∈ S then !F x else F x, ?_, ?_⟩
    · have hsumS : ∑ x ∈ S, charForm F x * charForm F (x + unitVec i) = -(#S : ℝ) := by
        have hc : ∑ x ∈ S, charForm F x * charForm F (x + unitVec i) = ∑ _x ∈ S, (-1 : ℝ) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hfx := (Finset.mem_filter.mp (hSP hx)).2
          rw [charForm_eq, charForm_eq, signVal_mul_signVal, ite_eq_right hfx]
        rw [hc, Finset.sum_const, nsmul_eq_mul]
        ring
      have hSR : (#S : ℝ) = (2 ^ (n - 2) : ℝ) - (#Ppos : ℝ) := by
        rw [hScard, Nat.cast_sub (Nat.le_of_lt hlt)]
        push_cast
        rfl
      rw [hautoG, hsumS, hSR, hauto]
      ring
    · have hSR : (#S : ℝ) = (2 ^ (n - 2) : ℝ) - (#Ppos : ℝ) := by
        rw [hScard, Nat.cast_sub (Nat.le_of_lt hlt)]
        push_cast
        rfl
      have hnp : (#Ppos : ℝ) - (2 ^ (n - 2) : ℝ) ≤ 0 := by
        have hltR : (#Ppos : ℝ) ≤ (2 ^ (n - 2) : ℝ) := by exact_mod_cast (Nat.le_of_lt hlt)
        linarith
      rw [hdist, hSR, hauto, abs_of_nonpos (by linarith)]
      ring

end Papers.arxiv_2211_15356
