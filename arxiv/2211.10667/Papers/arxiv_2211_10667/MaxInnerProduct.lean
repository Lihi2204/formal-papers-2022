module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Shihao Zhang, Lvzhou Li,
   "Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems",
   arXiv:2211.10667, https://arxiv.org/abs/2211.10667, DOI:
   https://doi.org/10.1016/j.tcs.2023.114255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10667.Defs
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Algorithms with the Max Inner Product Oracle (Section 2)

This module formalizes Section 2 of Xiaowei Huang, Shihao Zhang, and Lvzhou Li,
*Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems*
(`arXiv:2211.10667`):

* **Algorithm 1 (`al:rank`) & Lemma 1 (`le:rank`)**: Using `1` query to the quantum max inner
  product oracle `|x⟩|y⟩ ↦ |x⟩|y + r(x) mod 2^m⟩` (`m = ⌈log₂ n⌉`) in the canonical value-query
  model `Cslib.Quantum.runValue` with `Cslib.Quantum.addStep`, measuring the query register
  produces each of the four strings `s, s', s ∧ s', s ∨ s'` with exact probability `1 / 4`.
* **Algorithm 2 (`al:hidden-with-rank`) & Theorem 1 (`th:rank`)**: Running Algorithm 1 `ω` times
  in a coherent `ω`-query `Cslib.Quantum.runValue` algorithm and applying the classical decoding
  rule **(C1)** / **(C2)** identifies `{s, s'}` with exact probability `(1 - 2^(1 - ω))^2`.
  For `ω = 7`, the exact success probability is `3969 / 4096 > 0.96899 > 0.95`; for any target
  probability `p < 1`, a constant `ω = O(1)` (independent of `n`) suffices.

## Main definitions

* `Papers.arxiv_2211_10667.answerBits`: `m = ⌈log₂ n⌉`.
* `Papers.arxiv_2211_10667.maxOracleInput`: the modular oracle input `x ↦ (r(x) : ZMod (2^m))`.
* `Papers.arxiv_2211_10667.alg1Init`, `alg1U`: initial state and Hadamard unitaries of
  Algorithm 1.
* `Papers.arxiv_2211_10667.decodeHSP`: classical post-processing (Cases **(C1)** and **(C2)**)
  of Algorithm 2.
* `Papers.arxiv_2211_10667.alg2Init`, `alg2U`: coherent `ω`-query quantum algorithm for
  Algorithm 2.

## Main results

* `Papers.arxiv_2211_10667.run_alg1_apply`: Eq. (5), exact output amplitudes of Algorithm 1.
* `Papers.arxiv_2211_10667.lemma1_maxInnerProd_extraction`: **Lemma 1** (`le:rank`).
* `Papers.arxiv_2211_10667.alg2_success_prob_eq`: exact success probability
  `(1 - 1 / 2^(ω - 1))^2` for `ω ≥ 1` queries (Eqs. (7)–(9)).
* `Papers.arxiv_2211_10667.theorem1_maxInnerProd_seven_queries`: Algorithm 2 with `ω = 7`
  achieves exact probability `3969 / 4096 > 0.96899 > 0.95`.
* `Papers.arxiv_2211_10667.theorem1_maxInnerProd`: **Theorem 1** (`th:rank`), `O(1)` queries
  for any constant success probability `p < 1`.
-/

public section

namespace Papers.arxiv_2211_10667

open Finset Cslib Cslib.BitString Cslib.Quantum

/-! ### Answer register `ZMod (2 ^ m)` with `m = ⌈log₂ n⌉` -/

/-- Number of qubits `m = ⌈log₂ n⌉` in the answer register of Algorithm 1 (line 240). -/
@[expose] def answerBits (n : ℕ) : ℕ :=
  Nat.clog 2 n

theorem one_le_answerBits {n : ℕ} (hn : 2 ≤ n) : 1 ≤ answerBits n :=
  Nat.clog_pos (by omega) (by omega)

theorem le_two_pow_answerBits (n : ℕ) : n ≤ 2 ^ answerBits n :=
  Nat.le_pow_clog (by omega) n

/-- Equivalence between `m`-bit strings and the answer register `ZMod (2 ^ m)`. -/
@[expose] def answerEquiv (m : ℕ) : BitString m ≃ ZMod (2 ^ m) :=
  (BitString.equivFin m).trans (ZMod.finEquiv (2 ^ m)).toEquiv

private theorem answerEquiv_val (m : ℕ) (b : BitString m) :
    (answerEquiv m b).val = (BitString.equivFin m b : ℕ) :=
  ZMod.val_finEquiv (BitString.equivFin m b)

private theorem answerEquiv_singleBit_zero {m : ℕ} (hm : 1 ≤ m) :
    answerEquiv m (singleBit ⟨0, hm⟩) = (1 : ZMod (2 ^ m)) := by
  have hlt : (1 : ℕ) < 2 ^ m := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1)
    (Nat.pow_le_pow_right (by norm_num) hm)
  apply ZMod.val_injective
  have hval1 : (1 : ZMod (2 ^ m)).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt hlt]
  rw [answerEquiv_val, hval1, BitString.val_equivFin_eq_sum]
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private theorem answerEquiv_symm_one {m : ℕ} (hm : 1 ≤ m) :
    (answerEquiv m).symm (1 : ZMod (2 ^ m)) = singleBit ⟨0, hm⟩ := by
  rw [Equiv.symm_apply_eq]
  exact (answerEquiv_singleBit_zero hm).symm

private theorem answerEquiv_val_mod_two {m : ℕ} (hm : 1 ≤ m) (b : BitString m) :
    (answerEquiv m b).val % 2 = (b ⟨0, hm⟩).toNat := by
  rw [answerEquiv_val, BitString.val_equivFin_eq_sum,
    ← Finset.add_sum_erase univ _ (Finset.mem_univ ⟨0, hm⟩)]
  simp only [pow_zero, mul_one]
  have hdvd : 2 ∣ ∑ i ∈ univ.erase ⟨0, hm⟩, (b i).toNat * 2 ^ (i : ℕ) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hi0 : 1 ≤ (i : ℕ) := by
      have hne : i ≠ ⟨0, hm⟩ := (Finset.mem_erase.mp hi).1
      have : (i : ℕ) ≠ 0 := fun h0 => hne (Fin.ext h0)
      omega
    exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Nat.add_mul_mod_self_left]
  cases b ⟨0, hm⟩ <;> simp

private theorem signVal_dotProduct_singleBit_zero {m : ℕ} (hm : 1 ≤ m) (y : ZMod (2 ^ m)) :
    signVal (singleBit ⟨0, hm⟩ ⬝ᵥ (answerEquiv m).symm y) = (-1 : ℝ) ^ y.val := by
  have hdot : singleBit ⟨0, hm⟩ ⬝ᵥ (answerEquiv m).symm y = (answerEquiv m).symm y ⟨0, hm⟩ := by
    rw [dotProduct, Finset.sum_eq_single ⟨0, hm⟩]
    · change (true && (answerEquiv m).symm y ⟨0, hm⟩) = _
      simp
    · intro i _ hi
      change (decide (i = ⟨0, hm⟩) && (answerEquiv m).symm y i) = false
      simp [hi]
    · simp
  rw [hdot, signVal_eq_neg_one_pow]
  have hmod := answerEquiv_val_mod_two hm ((answerEquiv m).symm y)
  rw [Equiv.apply_symm_apply] at hmod
  rw [← hmod]
  rcases Nat.mod_two_eq_zero_or_one y.val with h | h <;> rw [h]
  · simp [(Nat.even_iff.mpr h).neg_one_pow]
  · simp [(Nat.odd_iff.mpr h).neg_one_pow]

private theorem neg_one_pow_zmod_sub {m : ℕ} (hm : 1 ≤ m) (y a : ZMod (2 ^ m)) :
    (-1 : ℝ) ^ (y - a).val = (-1 : ℝ) ^ y.val * (-1 : ℝ) ^ a.val := by
  have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  have hsum : ((y - a).val + a.val) % 2 ^ m = y.val := by
    rw [← ZMod.val_add, sub_add_cancel]
  have hmod2 : ((y - a).val + a.val) % 2 = y.val % 2 := by
    rw [← hsum, Nat.mod_mod_of_dvd _ hdvd]
  have heq : (-1 : ℝ) ^ ((y - a).val + a.val) = (-1 : ℝ) ^ y.val := by
    have hpar : Even ((y - a).val + a.val) ↔ Even y.val := by
      rw [Nat.even_iff, Nat.even_iff, hmod2]
    by_cases hy : Even y.val
    · rw [hy.neg_one_pow, (hpar.mpr hy).neg_one_pow]
    · have hy' : Odd y.val := Nat.not_even_iff_odd.mp hy
      have h1' : Odd ((y - a).val + a.val) :=
        Nat.not_even_iff_odd.mp (fun h => hy (hpar.mp h))
      rw [hy'.neg_one_pow, h1'.neg_one_pow]
  rw [pow_add] at heq
  have hsq : (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ a.val = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ (y - a).val
      = ((-1 : ℝ) ^ (y - a).val * (-1 : ℝ) ^ a.val) * (-1 : ℝ) ^ a.val := by
        rw [mul_assoc, hsq, mul_one]
    _ = (-1 : ℝ) ^ y.val * (-1 : ℝ) ^ a.val := by rw [heq]

private theorem neg_one_pow_zmod_natCast {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (-1 : ℝ) ^ ((r : ZMod (2 ^ m)).val) = (-1 : ℝ) ^ r := by
  have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  have hmod : (r : ZMod (2 ^ m)).val % 2 = r % 2 := by
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd]
  by_cases hr : Even r
  · have h1 : Even (r : ZMod (2 ^ m)).val := by
      rw [Nat.even_iff, hmod, ← Nat.even_iff]; exact hr
    rw [hr.neg_one_pow, h1.neg_one_pow]
  · have hr' : Odd r := Nat.not_even_iff_odd.mp hr
    have h1' : Odd (r : ZMod (2 ^ m)).val := by
      rw [Nat.odd_iff, hmod, ← Nat.odd_iff]; exact hr'
    rw [hr'.neg_one_pow, h1'.neg_one_pow]

/-! ### Hadamard transform on `BitString n × ZMod (2 ^ m) × W` -/

/-- Splitting the computational basis of `ValueState (BitString n) (ZMod (2 ^ m)) W` into
`(n + m)`-qubit bit strings `(Fin n ⊕ Fin m → Bool)` and workspace `W`. -/
@[expose] def hadamardNMequiv (n m : ℕ) (W : Type*) :
    (BitString n × ZMod (2 ^ m) × W) ≃ ((Fin n ⊕ Fin m → Bool) × W) where
  toFun | (x, y, w) => (Sum.elim x ((answerEquiv m).symm y), w)
  invFun | (f, w) => (f ∘ Sum.inl, answerEquiv m (f ∘ Sum.inr), w)
  left_inv p := by
    obtain ⟨x, y, w⟩ := p
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact (answerEquiv m).apply_symm_apply y
  right_inv p := by
    obtain ⟨f, w⟩ := p
    refine Prod.ext ?_ rfl
    funext s
    cases s with
    | inl i => rfl
    | inr j =>
      change (answerEquiv m).symm (answerEquiv m (f ∘ Sum.inr)) j = f (Sum.inr j)
      rw [Equiv.symm_apply_apply]
      rfl

/-- The unitary `H^{⊗(n + m)}` acting on the query and answer registers while leaving `W` fixed. -/
noncomputable def hadamardNM (n m : ℕ) (W : Type*) [Fintype W] :
    ValueState (BitString n) (ZMod (2 ^ m)) W →ₗᵢ[ℂ]
      ValueState (BitString n) (ZMod (2 ^ m)) W :=
  hadamardTransform (hadamardNMequiv n m W)

private theorem signVal_sumElim_dotProduct {n m : ℕ}
    (x₁ x₂ : BitString n) (y₁ y₂ : BitString m) :
    signVal (Sum.elim x₁ y₁ ⬝ᵥ Sum.elim x₂ y₂) =
      signVal (x₁ ⬝ᵥ x₂) * signVal (y₁ ⬝ᵥ y₂) := by
  rw [dotProduct, Fintype.sum_sum_type]
  change signVal ((x₁ ⬝ᵥ x₂) ^^ (y₁ ⬝ᵥ y₂)) = _
  exact signVal_xor _ _

private theorem inv_sqrt_two_pow_sq (k : ℕ) :
    (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) =
      (((2 : ℝ) ^ k)⁻¹ : ℝ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]

/-- One-query action of `H^{⊗(n+m)} · O_r · H^{⊗(n+m)}` on any state `|0^n, 1, w⟩`
(Eq. (5), `main.tex:261-277`). -/
theorem hadamardNM_oracle_hadamardNM_ket {n m : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (hm : 1 ≤ m) (r : BitString n → ℕ) (w₀ : W) (τ : BitString n) (y : ZMod (2 ^ m)) (w : W) :
    (hadamardNM n m W
      (valueOracle (addStep (V := ZMod (2 ^ m))) (fun x => (r x : ZMod (2 ^ m)))
        (hadamardNM n m W (ket ((0 : BitString n), (1 : ZMod (2 ^ m)), w₀))))).ofLp (τ, y, w) =
      if y = 1 ∧ w = w₀ then
        ((((2 : ℝ) ^ n)⁻¹ *
          ∑ x : BitString n, (-1 : ℝ) ^ r x * signVal (x ⬝ᵥ τ) : ℝ) : ℂ)
      else 0 := by
  have hcard : Fintype.card (Fin n ⊕ Fin m) = n + m := by simp
  set c := (((Real.sqrt (2 ^ Fintype.card (Fin n ⊕ Fin m)))⁻¹ : ℝ) : ℂ)
  have hc2 : c * c = (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m)⁻¹ : ℝ) := by
    dsimp only [c]
    rw [inv_sqrt_two_pow_sq, hcard, pow_add, mul_inv]
  -- Expand the outer `hadamardNM`.
  rw [hadamardNM, hadamardTransform_apply]
  change c * ∑ f : Fin n ⊕ Fin m → Bool,
    ((signVal (f ⬝ᵥ Sum.elim τ ((answerEquiv m).symm y)) : ℝ) : ℂ) *
      (valueOracle (addStep (V := ZMod (2 ^ m))) (fun x => (r x : ZMod (2 ^ m)))
        (hadamardNM n m W (ket (0, 1, w₀)))).ofLp
          (f ∘ Sum.inl, answerEquiv m (f ∘ Sum.inr), w) = _
  -- Reindex `f : Fin n ⊕ Fin m → Bool` as `(x, b) : BitString n × BitString m`.
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) Bool) _
    (fun p : BitString n × BitString m =>
      ((signVal (Sum.elim p.1 p.2 ⬝ᵥ Sum.elim τ ((answerEquiv m).symm y)) : ℝ) : ℂ) *
        (valueOracle (addStep (V := ZMod (2 ^ m))) (fun x => (r x : ZMod (2 ^ m)))
          (hadamardNM n m W (ket (0, 1, w₀)))).ofLp (p.1, answerEquiv m p.2, w))
    (fun f => by
      have hf : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by
        funext s; cases s <;> rfl
      simp [Equiv.sumArrowEquivProdArrow, hf])]
  rw [Fintype.sum_prod_type]
  -- Evaluate the oracle and inner `hadamardNM` at each `(x, b)`.
  have hinner : ∀ (x : BitString n) (b : BitString m),
      (valueOracle (addStep (V := ZMod (2 ^ m))) (fun x => (r x : ZMod (2 ^ m)))
        (hadamardNM n m W (ket (0, 1, w₀)))).ofLp (x, answerEquiv m b, w) =
        if w = w₀ then
          c * (((-1 : ℝ) ^ r x * signVal (singleBit ⟨0, hm⟩ ⬝ᵥ b) : ℝ) : ℂ)
        else 0 := by
    intro x b
    rw [valueOracle_apply, addStep_apply]
    change (hadamardNM n m W (ket (0, 1, w₀))).ofLp
        (x, answerEquiv m b - (r x : ZMod (2 ^ m)), w) = _
    rw [hadamardNM, hadamardTransform_ket]
    simp only [hadamardNMequiv, Equiv.coe_fn_mk]
    by_cases hw : w = w₀
    · subst hw
      simp only [↓reduceIte, signVal_sumElim_dotProduct, zero_dotProduct, Bool.zero_eq_false,
        signVal_false, one_mul, answerEquiv_symm_one hm]
      rw [signVal_dotProduct_singleBit_zero hm, neg_one_pow_zmod_sub hm,
        neg_one_pow_zmod_natCast hm, ← signVal_dotProduct_singleBit_zero hm,
        Equiv.symm_apply_apply]
      dsimp only [c]; push_cast; ring
    · have hne : w₀ ≠ w := Ne.symm hw
      simp [hw, hne]
  by_cases hw : w = w₀
  · subst hw
    have hfactor :
        c * ∑ x : BitString n, ∑ b : BitString m,
          ((signVal (Sum.elim x b ⬝ᵥ Sum.elim τ ((answerEquiv m).symm y)) : ℝ) : ℂ) *
            (valueOracle (addStep (V := ZMod (2 ^ m))) (fun x => (r x : ZMod (2 ^ m)))
              (hadamardNM n m W (ket (0, 1, w)))).ofLp (x, answerEquiv m b, w) =
        (c * c) *
          (∑ x : BitString n, (((-1 : ℝ) ^ r x * signVal (x ⬝ᵥ τ) : ℝ) : ℂ)) *
          (∑ b : BitString m,
            ((signVal (b ⬝ᵥ (answerEquiv m).symm y) *
              signVal (singleBit ⟨0, hm⟩ ⬝ᵥ b) : ℝ) : ℂ)) := by
      simp only [hinner, ↓reduceIte, signVal_sumElim_dotProduct]
      calc c * ∑ x : BitString n, ∑ b : BitString m,
            ((signVal (x ⬝ᵥ τ) * signVal (b ⬝ᵥ (answerEquiv m).symm y) : ℝ) : ℂ) *
              (c * (((-1 : ℝ) ^ r x * signVal (singleBit ⟨0, hm⟩ ⬝ᵥ b) : ℝ) : ℂ))
          = ∑ x : BitString n, ∑ b : BitString m,
              (c * c * (((-1 : ℝ) ^ r x * signVal (x ⬝ᵥ τ) : ℝ) : ℂ)) *
                ((signVal (b ⬝ᵥ (answerEquiv m).symm y) *
                  signVal (singleBit ⟨0, hm⟩ ⬝ᵥ b) : ℝ) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by push_cast; ring
        _ = (∑ x : BitString n, c * c * (((-1 : ℝ) ^ r x * signVal (x ⬝ᵥ τ) : ℝ) : ℂ)) *
              ∑ b : BitString m,
                ((signVal (b ⬝ᵥ (answerEquiv m).symm y) *
                  signVal (singleBit ⟨0, hm⟩ ⬝ᵥ b) : ℝ) : ℂ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [← Finset.mul_sum]
    change c * ∑ x : BitString n, ∑ b : BitString m,
        ((signVal (Sum.elim x b ⬝ᵥ Sum.elim τ ((answerEquiv m).symm y)) : ℝ) : ℂ) *
          (valueOracle (addStep (V := ZMod (2 ^ m))) (fun x => (r x : ZMod (2 ^ m)))
            (hadamardNM n m W (ket (0, 1, w)))).ofLp (x, answerEquiv m b, w) = _
    rw [hfactor, hc2]
    have hysum :
        (∑ b : BitString m,
          ((signVal (b ⬝ᵥ (answerEquiv m).symm y) *
            signVal (singleBit ⟨0, hm⟩ ⬝ᵥ b) : ℝ) : ℂ)) =
          if y = 1 then ((2 : ℝ) ^ m : ℂ) else 0 := by
      rw [← Complex.ofReal_sum]
      have hreal :
          (∑ b : BitString m,
            signVal (b ⬝ᵥ (answerEquiv m).symm y) * signVal (singleBit ⟨0, hm⟩ ⬝ᵥ b)) =
          if y = 1 then (2 : ℝ) ^ m else 0 := by
        have hcomm :
            (∑ b : BitString m,
              signVal (b ⬝ᵥ (answerEquiv m).symm y) * signVal (singleBit ⟨0, hm⟩ ⬝ᵥ b)) =
            ∑ b : BitString m,
              signVal ((answerEquiv m).symm y ⬝ᵥ b) * signVal (singleBit ⟨0, hm⟩ ⬝ᵥ b) :=
          Finset.sum_congr rfl fun b _ => by rw [dotProduct_comm b]
        rw [hcomm, sum_signVal_dotProduct_mul_signVal_dotProduct, Fintype.card_fin]
        have heq_iff : (answerEquiv m).symm y = singleBit ⟨0, hm⟩ ↔ y = 1 := by
          rw [Equiv.symm_apply_eq, answerEquiv_singleBit_zero hm]
        simp [heq_iff]
      rw [hreal]
      split_ifs <;> simp
    rw [hysum]
    by_cases hy : y = 1
    · subst hy
      simp only [and_self, ↓reduceIte, ← Complex.ofReal_sum]
      push_cast
      have h2m : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp [h2m]
    · simp [hy]
  · change c * ∑ x : BitString n, ∑ b : BitString m,
        ((signVal (Sum.elim x b ⬝ᵥ Sum.elim τ ((answerEquiv m).symm y)) : ℝ) : ℂ) *
          (valueOracle (addStep (V := ZMod (2 ^ m))) (fun x => (r x : ZMod (2 ^ m)))
            (hadamardNM n m W (ket (0, 1, w₀)))).ofLp (x, answerEquiv m b, w) = _
    simp [hinner, hw]

/-! ### Algorithm 1 and Lemma 1 (`le:rank`) -/

/-- The modular max inner product oracle input `x ↦ (r(x) : ZMod (2 ^ ⌈log₂ n⌉))` (Eq. (4)). -/
@[expose] def maxOracleInput {n : ℕ} (S : Finset (BitString n)) (x : BitString n) :
    ZMod (2 ^ answerBits n) :=
  (maxInnerProdOracle S x : ZMod (2 ^ answerBits n))

theorem maxOracleInput_apply {n : ℕ} (S : Finset (BitString n)) (x : BitString n) :
    maxOracleInput S x = (maxInnerProdOracle S x : ZMod (2 ^ answerBits n)) := rfl

/-- Initial state `|0^n⟩|0^{m-1}1⟩` of Algorithm 1 (line 240). -/
noncomputable def alg1Init (n : ℕ) :
    ValueState (BitString n) (ZMod (2 ^ answerBits n)) Unit :=
  ket ((0 : BitString n), (1 : ZMod (2 ^ answerBits n)), ())

theorem norm_alg1Init (n : ℕ) : ‖alg1Init n‖ = 1 :=
  norm_ket _

/-- The unitary steps `H^{⊗(n+m)}` of Algorithm 1 (lines 241 and 243). -/
noncomputable def alg1U (n : ℕ) :
    ℕ → ValueState (BitString n) (ZMod (2 ^ answerBits n)) Unit →ₗᵢ[ℂ]
      ValueState (BitString n) (ZMod (2 ^ answerBits n)) Unit :=
  fun _ => hadamardNM n (answerBits n) Unit

/-- Exact amplitude formula of Algorithm 1 after 1 query (Eq. (5), `main.tex:277`). -/
theorem run_alg1_apply {n : ℕ} (hn : 2 ≤ n) (S : Finset (BitString n))
    (τ : BitString n) (y : ZMod (2 ^ answerBits n)) :
    (runValue (addStep (V := ZMod (2 ^ answerBits n))) (alg1U n) (alg1Init n)
      (maxOracleInput S) 1).ofLp (τ, y, ()) =
      if y = 1 then
        ((((2 : ℝ) ^ n)⁻¹ *
          ∑ x : BitString n,
            (-1 : ℝ) ^ maxInnerProdOracle S x * signVal (x ⬝ᵥ τ) : ℝ) : ℂ)
      else 0 := by
  have hfun : maxOracleInput S = fun x => (maxInnerProdOracle S x : ZMod (2 ^ answerBits n)) := rfl
  rw [runValue, runValue, alg1U, alg1U, alg1Init, hfun]
  simpa using hadamardNM_oracle_hadamardNM_ket (W := Unit) (one_le_answerBits hn)
    (maxInnerProdOracle S) () τ y ()

/-- The Walsh–Hadamard coefficient `α(τ) = 2^{-n} ∑_x (-1)^{r(x) + τ · x}` for an HSP pair. -/
noncomputable def hspAmplitude {n : ℕ} (s s' τ : BitString n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitString n, (-1 : ℝ) ^ hspRankOracle s s' x * signVal (x ⬝ᵥ τ)

/-- Exact evaluation of `hspAmplitude s s' τ`: `±1/2` on `{s, s', s ∧ s', s ∨ s'}` and `0`
elsewhere (Section 2.1, `main.tex:296-316`). -/
theorem hspAmplitude_eq {n : ℕ} {s s' : BitString n} (h : IsHSPPair s s') (τ : BitString n) :
    hspAmplitude s s' τ =
      if τ = s ∨ τ = s' ∨ τ = bitOr s s' then 1 / 2
      else if τ = bitAnd s s' then -1 / 2
      else 0 := by
  obtain ⟨i, j, hij, hsi, hsj, hs'i, hs'j, hagree⟩ := h.exists_diff_indices
  set s₀ := bitAnd s s'
  have hs₀i : s₀ i = false := by simp [s₀, hs'i]
  have hs₀j : s₀ j = false := by simp [s₀, hsj]
  -- Split `Fin n` into `Bool` (representing `{i, j}`) and the remaining `n - 2` coordinates.
  let R := {l : Fin n // l ≠ i ∧ l ≠ j}
  have hcardR : Fintype.card R + 2 = n := by
    have hfilter : (univ.filter fun l : Fin n => l ≠ i ∧ l ≠ j) = (univ.erase i).erase j := by
      ext l; simp [and_comm]
    rw [Fintype.card_subtype, hfilter]
    have hji : j ∈ univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hji, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    have hn : 2 ≤ n := h.two_le_len
    omega
  let splitBit : BitString n ≃ (Bool × Bool) × (R → Bool) :=
    { toFun := fun x => ((x i, x j), fun r => x r.1)
      invFun := fun p l =>
        if hli : l = i then p.1.1
        else if hlj : l = j then p.1.2
        else p.2 ⟨l, hli, hlj⟩
      left_inv := fun x => by
        funext l
        by_cases hli : l = i
        · subst hli; simp
        · by_cases hlj : l = j
          · subst hlj; simp [hli]
          · simp [hli, hlj]
      right_inv := fun ⟨⟨a, b⟩, g⟩ => by
        ext
        · simp
        · simp [Ne.symm hij]
        · rename_i r
          simp [r.2.1, r.2.2] }
  let d : BitString n := s₀ + τ
  have hterm : ∀ x : BitString n,
      (-1 : ℝ) ^ hspRankOracle s s' x * signVal (x ⬝ᵥ τ) =
        (if x i = false ∧ x j = false then (1 : ℝ) else -1) *
          signVal (x i && d i) * signVal (x j && d j) *
          signVal ((fun r : R => x r.1) ⬝ᵥ (fun r : R => d r.1)) := by
    intro x
    rw [IsHSPPair.hspRankOracle_eq_partition hij hsi hsj hs'i hs'j hagree x, pow_add,
      neg_one_pow_natDot_eq_signVal]
    have hpar : (-1 : ℝ) ^ (if x i = false ∧ x j = false then 0 else 1) =
        if x i = false ∧ x j = false then 1 else -1 := by
      split_ifs <;> norm_num
    rw [hpar]
    have hcomb : signVal (x ⬝ᵥ s₀) * signVal (x ⬝ᵥ τ) = signVal (x ⬝ᵥ d) := by
      rw [← signVal_xor]
      congr 1
      exact (dotProduct_add x s₀ τ).symm
    have hsplit_dot : x ⬝ᵥ d =
        ((x i && d i) ^^ ((x j && d j) ^^ ((fun r : R => x r.1) ⬝ᵥ (fun r : R => d r.1)))) := by
      rw [dotProduct, dotProduct]
      have hji : j ∈ univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (univ.erase i) _ hji]
      have hrest : ∑ l ∈ (univ.erase i).erase j, x l * d l =
          ∑ r : R, x r.1 * d r.1 :=
        Finset.sum_subtype ((univ.erase i).erase j)
          (fun l => by simp [and_comm]) (fun l => x l * d l)
      rw [hrest]
      rfl
    calc (signVal (x ⬝ᵥ s₀) * (if x i = false ∧ x j = false then (1 : ℝ) else -1)) *
            signVal (x ⬝ᵥ τ)
        = (if x i = false ∧ x j = false then (1 : ℝ) else -1) *
            (signVal (x ⬝ᵥ s₀) * signVal (x ⬝ᵥ τ)) := by ring
      _ = (if x i = false ∧ x j = false then (1 : ℝ) else -1) * signVal (x ⬝ᵥ d) := by
          rw [hcomb]
      _ = _ := by
          rw [hsplit_dot, signVal_xor, signVal_xor]
          ring
  rw [hspAmplitude]
  simp_rw [hterm]
  have hreind :
      (∑ x : BitString n,
        (if x i = false ∧ x j = false then (1 : ℝ) else -1) *
          signVal (x i && d i) * signVal (x j && d j) *
          signVal ((fun r : R => x r.1) ⬝ᵥ (fun r : R => d r.1))) =
      ∑ p : (Bool × Bool) × (R → Bool),
        (if p.1.1 = false ∧ p.1.2 = false then (1 : ℝ) else -1) *
          signVal (p.1.1 && d i) * signVal (p.1.2 && d j) *
          signVal (p.2 ⬝ᵥ (fun r : R => d r.1)) :=
    Fintype.sum_equiv splitBit _ _ (fun _ => rfl)
  rw [hreind, Fintype.sum_prod_type]
  have hfactorR :
      (∑ p : Bool × Bool, ∑ g : R → Bool,
        (if p.1 = false ∧ p.2 = false then (1 : ℝ) else -1) *
          signVal (p.1 && d i) * signVal (p.2 && d j) *
          signVal (g ⬝ᵥ (fun r : R => d r.1))) =
      (∑ p : Bool × Bool,
        (if p.1 = false ∧ p.2 = false then (1 : ℝ) else -1) *
          signVal (p.1 && d i) * signVal (p.2 && d j)) *
      (∑ g : R → Bool, signVal (g ⬝ᵥ (fun r : R => d r.1))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
  dsimp only
  rw [hfactorR]
  have hsumR :
      (∑ g : R → Bool, signVal (g ⬝ᵥ (fun r : R => d r.1))) =
        if (fun r : R => d r.1) = 0 then (2 : ℝ) ^ Fintype.card R else 0 := by
    have h0 := sum_signVal_dotProduct_mul_signVal_dotProduct (fun r : R => d r.1) (0 : R → Bool)
    have hrew : (∑ g : R → Bool, signVal (g ⬝ᵥ (fun r : R => d r.1))) =
        ∑ g : R → Bool, signVal ((fun r : R => d r.1) ⬝ᵥ g) * signVal ((0 : R → Bool) ⬝ᵥ g) :=
      Finset.sum_congr rfl fun g _ => by
        rw [dotProduct_comm g, zero_dotProduct, Bool.zero_eq_false, signVal_false, mul_one]
    rw [hrew, h0]
  rw [hsumR]
  have hrest_iff : (fun r : R => d r.1) = 0 ↔ ∀ l : Fin n, l ≠ i → l ≠ j → τ l = s₀ l := by
    constructor
    · intro h0 l hli hlj
      have hl := congrFun h0 ⟨l, hli, hlj⟩
      change (s₀ l ^^ τ l) = false at hl
      cases hs0 : s₀ l <;> cases hτ : τ l <;> simp_all
    · intro h0
      funext r
      change (s₀ r.1 ^^ τ r.1) = false
      rw [h0 r.1 r.2.1 r.2.2, Bool.xor_self]
  have hdi : d i = τ i := by change (s₀ i ^^ τ i) = τ i; simp [hs₀i]
  have hdj : d j = τ j := by change (s₀ j ^^ τ j) = τ j; simp [hs₀j]
  have hpair_sum :
      (∑ p : Bool × Bool,
        (if p.1 = false ∧ p.2 = false then (1 : ℝ) else -1) *
          signVal (p.1 && d i) * signVal (p.2 && d j)) =
        if τ i = false ∧ τ j = false then -2 else 2 := by
    rw [hdi, hdj, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    cases τ i <;> cases τ j <;> norm_num [signVal]
  have h2pow : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ Fintype.card R = 1 / 4 := by
    have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ Fintype.card R * 4 := by
      have hnat : 2 ^ n = 2 ^ Fintype.card R * 4 := by
        conv_lhs => rw [← hcardR]
        rw [pow_add]; norm_num
      exact_mod_cast hnat
    rw [h2n]
    have hpos : (2 : ℝ) ^ Fintype.card R ≠ 0 := by positivity
    field_simp [hpos]
  have hmatch : ∀ l : Fin n, l ≠ i → l ≠ j →
      s l = s₀ l ∧ s' l = s₀ l ∧ bitOr s s' l = s₀ l := fun l hli hlj => by
    simp [s₀, hagree l hli hlj]
  by_cases hR : ∀ l : Fin n, l ≠ i → l ≠ j → τ l = s₀ l
  · simp only [hrest_iff.mpr hR, ↓reduceIte]
    rw [hpair_sum]
    have hmul : ((2 : ℝ) ^ n)⁻¹ *
        ((if τ i = false ∧ τ j = false then (-2 : ℝ) else 2) * (2 : ℝ) ^ Fintype.card R) =
        if τ i = false ∧ τ j = false then -1 / 2 else 1 / 2 := by
      have : ((2 : ℝ) ^ n)⁻¹ *
          ((if τ i = false ∧ τ j = false then (-2 : ℝ) else 2) * (2 : ℝ) ^ Fintype.card R) =
          (if τ i = false ∧ τ j = false then (-2 : ℝ) else 2) *
            (((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ Fintype.card R) := by ring
      rw [this, h2pow]
      split_ifs <;> norm_num
    rw [hmul]
    -- Identify `τ` uniquely from `(τ i, τ j)`.
    have hτ_s : τ = s ↔ τ i = true ∧ τ j = false := by
      constructor
      · rintro rfl; exact ⟨hsi, hsj⟩
      · rintro ⟨hi, hj⟩; funext l
        by_cases hli : l = i
        · subst hli; rw [hi, hsi]
        · by_cases hlj : l = j
          · subst hlj; rw [hj, hsj]
          · rw [hR l hli hlj, (hmatch l hli hlj).1]
    have hτ_s' : τ = s' ↔ τ i = false ∧ τ j = true := by
      constructor
      · rintro rfl; exact ⟨hs'i, hs'j⟩
      · rintro ⟨hi, hj⟩; funext l
        by_cases hli : l = i
        · subst hli; rw [hi, hs'i]
        · by_cases hlj : l = j
          · subst hlj; rw [hj, hs'j]
          · rw [hR l hli hlj, (hmatch l hli hlj).2.1]
    have hτ_or : τ = bitOr s s' ↔ τ i = true ∧ τ j = true := by
      constructor
      · rintro rfl; simp [hsi, hs'j]
      · rintro ⟨hi, hj⟩; funext l
        by_cases hli : l = i
        · subst hli; simp [hi, hsi]
        · by_cases hlj : l = j
          · subst hlj; simp [hj, hs'j]
          · rw [hR l hli hlj, (hmatch l hli hlj).2.2]
    have hτ_and : τ = s₀ ↔ τ i = false ∧ τ j = false := by
      constructor
      · rintro rfl; exact ⟨hs₀i, hs₀j⟩
      · rintro ⟨hi, hj⟩; funext l
        by_cases hli : l = i
        · subst hli; rw [hi, hs₀i]
        · by_cases hlj : l = j
          · subst hlj; rw [hj, hs₀j]
          · exact hR l hli hlj
    cases hti : τ i <;> cases htj : τ j <;> simp [hτ_s, hτ_s', hτ_or, hτ_and, hti, htj, s₀]
  · simp only [show ¬(fun r : R => d r.1) = 0 from fun h0 => hR (hrest_iff.mp h0), ↓reduceIte,
      mul_zero]
    have hne_s : τ ≠ s := fun heq => hR fun l hli hlj => heq ▸ (hmatch l hli hlj).1
    have hne_s' : τ ≠ s' := fun heq => hR fun l hli hlj => heq ▸ (hmatch l hli hlj).2.1
    have hne_or : τ ≠ bitOr s s' := fun heq => hR fun l hli hlj => heq ▸ (hmatch l hli hlj).2.2
    have hne_and : τ ≠ s₀ := fun heq => hR fun l _ _ => heq ▸ rfl
    simp [hne_s, hne_s', hne_or, hne_and, s₀]

theorem hspAmplitude_sq {n : ℕ} {s s' : BitString n} (h : IsHSPPair s s') (τ : BitString n) :
    hspAmplitude s s' τ ^ 2 =
      if τ = s ∨ τ = s' ∨ τ = bitAnd s s' ∨ τ = bitOr s s' then 1 / 4 else 0 := by
  rw [hspAmplitude_eq h τ]
  by_cases h1 : τ = s ∨ τ = s' ∨ τ = bitOr s s'
  · have h1' : τ = s ∨ τ = s' ∨ τ = bitAnd s s' ∨ τ = bitOr s s' := by tauto
    rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
      ite_eq_left_iff.mpr (fun hn => absurd h1' hn)]
    norm_num
  · by_cases h2 : τ = bitAnd s s'
    · have h2' : τ = s ∨ τ = s' ∨ τ = bitAnd s s' ∨ τ = bitOr s s' := by tauto
      rw [ite_eq_right_iff.mpr (fun hy => absurd hy h1),
        ite_eq_left_iff.mpr (fun hn => absurd h2 hn),
        ite_eq_left_iff.mpr (fun hn => absurd h2' hn)]
      norm_num
    · have h3' : ¬(τ = s ∨ τ = s' ∨ τ = bitAnd s s' ∨ τ = bitOr s s') := by tauto
      rw [ite_eq_right_iff.mpr (fun hy => absurd hy h1),
        ite_eq_right_iff.mpr (fun hy => absurd hy h2),
        ite_eq_right_iff.mpr (fun hy => absurd hy h3')]
      norm_num

/-- **Lemma 1 (`le:rank`, `main.tex:227-232`)**:
Algorithm 1 makes `1` query to the quantum max inner product oracle `O_max` and, upon measuring
the first `n`-qubit register, outputs each of `{s, s', s ∧ s', s ∨ s'}` with exact probability
`1 / 4` (and every other string with probability `0`). -/
theorem lemma1_maxInnerProd_extraction {n : ℕ} {s s' : BitString n} (h : IsHSPPair s s')
    (τ : BitString n) :
    let ψ := runValue (addStep (V := ZMod (2 ^ answerBits n))) (alg1U n) (alg1Init n)
      (maxOracleInput {s, s'}) 1
    have hψ : ‖ψ‖ = 1 := by rw [norm_runValue, norm_alg1Init]
    measureOut ψ hψ Prod.fst τ =
      ENNReal.ofReal (if τ = s ∨ τ = s' ∨ τ = bitAnd s s' ∨ τ = bitOr s s' then 1 / 4 else 0) := by
  intro ψ hψ
  rw [measureOut_eq_ofReal_measureProb]
  congr 1
  rw [measureProb]
  have hfilt : (univ.filter fun a : BitString n × ZMod (2 ^ answerBits n) × Unit => a.1 = τ) =
      univ.image (fun y : ZMod (2 ^ answerBits n) => (τ, y, ())) := by
    ext ⟨x, y, u⟩
    simp [eq_comm]
  rw [hfilt, Finset.sum_image (fun y₁ _ y₂ _ heq => (Prod.mk.inj (Prod.mk.inj heq).2).1)]
  rw [Finset.sum_eq_single (1 : ZMod (2 ^ answerBits n))]
  · have hamp := run_alg1_apply h.two_le_len {s, s'} τ 1
    simp only [↓reduceIte] at hamp
    change ‖ψ.ofLp (τ, 1, ())‖ ^ 2 = _
    rw [hamp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have heq : (((2 : ℝ) ^ n)⁻¹ *
        ∑ x : BitString n, (-1 : ℝ) ^ maxInnerProdOracle {s, s'} x * signVal (x ⬝ᵥ τ)) =
        hspAmplitude s s' τ := by
      simp [hspAmplitude, hspRankOracle_eq_maxInnerProdOracle]
    rw [heq, hspAmplitude_sq h τ]
  · intro y _ hy
    have hamp := run_alg1_apply h.two_le_len {s, s'} τ y
    simp only [hy, ↓reduceIte] at hamp
    change ‖ψ.ofLp (τ, y, ())‖ ^ 2 = 0
    rw [hamp]; simp
  · simp

/-! ### Algorithm 2 and Theorem 1 (`th:rank`) -/

/-- Classical decoding procedure of Algorithm 2 (lines 337–344, Cases **(C1)** and **(C2)**). -/
@[expose] def decodeHSP {n : ℕ} (ω : ℕ) (samples : Fin ω → BitString n) :
    Option (Finset (BitString n)) :=
  let c1 := (univ : Finset (Fin (ω * ω))).filter fun idx =>
    let p := finProdFinEquiv.symm idx
    samples p.1 ≠ samples p.2 ∧ weight (samples p.1) = weight (samples p.2)
  if hc1 : c1.Nonempty then
    let p := finProdFinEquiv.symm (c1.min' hc1)
    some {samples p.1, samples p.2}
  else
    let c2 := (univ : Finset (Fin (ω * ω))).filter fun idx =>
      let p := finProdFinEquiv.symm idx
      weight (samples p.1) = weight (samples p.2) + 2
    if hc2 : c2.Nonempty then
      let p := finProdFinEquiv.symm (c2.min' hc2)
      some ((idxSet (samples p.1 + samples p.2)).image fun l => bitOr (samples p.2) (singleBit l))
    else
      none

/-- Soundness & exact characterization of `decodeHSP` when all samples lie in
`{s, s', s ∧ s', s ∨ s'}` (matching Eq. (9), `ab > 0 ∨ cd > 0`). -/
theorem decodeHSP_eq_some_iff {n ω : ℕ} {s s' : BitString n} (h : IsHSPPair s s')
    {samples : Fin ω → BitString n}
    (hmem : ∀ k : Fin ω, samples k = s ∨ samples k = s' ∨
      samples k = bitAnd s s' ∨ samples k = bitOr s s') :
    decodeHSP ω samples = some {s, s'} ↔
      ((∃ k₁, samples k₁ = s) ∧ (∃ k₂, samples k₂ = s')) ∨
      ((∃ k₁, samples k₁ = bitAnd s s') ∧ (∃ k₂, samples k₂ = bitOr s s')) := by
  have hne : s ≠ s' := h.ne
  have hws : weight s' = weight s := h.1.symm
  have hwand : weight (bitAnd s s') + 1 = weight s := h.weight_bitAnd
  have hwor : weight (bitOr s s') = weight s + 1 := h.weight_bitOr
  have hpos : 1 ≤ weight s := h.weight_bounds.1
  -- Case (C1) characterizes `{s, s'}` appearing.
  have hc1_mem : ∀ p : Fin ω × Fin ω,
      (samples p.1 ≠ samples p.2 ∧ weight (samples p.1) = weight (samples p.2)) ↔
        (samples p.1 = s ∧ samples p.2 = s') ∨ (samples p.1 = s' ∧ samples p.2 = s) := by
    intro p
    constructor
    · rintro ⟨hneq, hweq⟩
      rcases hmem p.1 with h1 | h1 | h1 | h1 <;>
        rcases hmem p.2 with h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at hneq hweq <;>
        try (exfalso; exact hneq rfl)
      · exact Or.inl ⟨h1, h2⟩
      · omega
      · omega
      · exact Or.inr ⟨h1, h2⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h1, h2]; exact ⟨hne, h.1⟩
      · rw [h1, h2]; exact ⟨hne.symm, h.1.symm⟩
  -- Case (C2) characterizes `{s ∧ s', s ∨ s'}` appearing.
  have hc2_mem : ∀ p : Fin ω × Fin ω,
      weight (samples p.1) = weight (samples p.2) + 2 ↔
        samples p.1 = bitOr s s' ∧ samples p.2 = bitAnd s s' := by
    intro p
    constructor
    · intro hweq
      rcases hmem p.1 with h1 | h1 | h1 | h1 <;>
        rcases hmem p.2 with h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at hweq <;>
        try omega
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]; omega
  -- Reconstruction formula for Case (C2).
  have hrecon : ((idxSet (bitOr s s' + bitAnd s s')).image fun l =>
      bitOr (bitAnd s s') (singleBit l)) = {s, s'} := by
    obtain ⟨i, j, hij, hsi, hsj, hs'i, hs'j, hagree⟩ := h.exists_diff_indices
    have hidx : idxSet (bitOr s s' + bitAnd s s') = {i, j} := by
      ext l
      simp only [mem_idxSet, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
      change (bitOr s s' l ^^ bitAnd s s' l) = true ↔ l = i ∨ l = j
      by_cases hli : l = i
      · subst hli; simp [hsi, hs'i]
      · by_cases hlj : l = j
        · subst hlj; simp [hsj, hs'j]
        · simp [hagree l hli hlj, hli, hlj]
    rw [hidx, Finset.image_insert, Finset.image_singleton]
    have h1 : bitOr (bitAnd s s') (singleBit i) = s := by
      funext l
      by_cases hli : l = i
      · subst hli; simp [hsi]
      · by_cases hlj : l = j
        · subst hlj; simp [hsj, hli]
        · simp [hli, hagree l hli hlj]
    have h2 : bitOr (bitAnd s s') (singleBit j) = s' := by
      funext l
      by_cases hlj : l = j
      · subst hlj; simp [hs'j]
      · by_cases hli : l = i
        · subst hli; simp [hs'i, hlj]
        · simp [hlj, hagree l hli hlj]
    rw [h1, h2]
  unfold decodeHSP
  dsimp only
  split_ifs with hc1 hc2
  · have hp := (Finset.mem_filter.mp (Finset.min'_mem _ hc1)).2
    have hp' := (hc1_mem _).mp hp
    have heq : ({samples (finProdFinEquiv.symm (Finset.min' _ hc1)).1,
        samples (finProdFinEquiv.symm (Finset.min' _ hc1)).2} :
        Finset (BitString n)) = {s, s'} := by
      rcases hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Finset.pair_comm]
    rw [heq]
    simp only [true_iff]
    left
    rcases hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    · exact ⟨⟨_, h2⟩, ⟨_, h1⟩⟩
  · have hp := (Finset.mem_filter.mp (Finset.min'_mem _ hc2)).2
    have hp' := (hc2_mem _).mp hp
    rw [hp'.1, hp'.2, hrecon]
    simp only [true_iff]
    right
    exact ⟨⟨_, hp'.2⟩, ⟨_, hp'.1⟩⟩
  · simp only [false_iff, not_or, not_and_or]
    constructor
    · by_contra hboth
      push Not at hboth
      obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hboth
      exact hc1 ⟨finProdFinEquiv (k₁, k₂), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          simpa using (hc1_mem (k₁, k₂)).mpr (Or.inl ⟨hk₁, hk₂⟩)⟩⟩
    · by_contra hboth
      push Not at hboth
      obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hboth
      exact hc2 ⟨finProdFinEquiv (k₂, k₁), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          simpa using (hc2_mem (k₂, k₁)).mpr ⟨hk₂, hk₁⟩⟩⟩

/-- Exact combinatorial count of winning sequences in `(Bool × Bool)^ω`:
the number of `ω`-tuples from `{0, 1}²` not constant in either coordinate is `(2^ω - 2)^2`. -/
theorem card_winning_sequences (ω : ℕ) (hω : 1 ≤ ω) :
    (univ.filter fun f : Fin ω → Bool × Bool =>
      ((∃ k₁, f k₁ = (true, false)) ∧ (∃ k₂, f k₂ = (false, true))) ∨
      ((∃ k₁, f k₁ = (false, false)) ∧ (∃ k₂, f k₂ = (true, true)))).card =
      (2 ^ ω - 2) ^ 2 := by
  let nonconst : Finset (Fin ω → Bool) :=
    univ.filter fun g => (∃ k₁, g k₁ = false) ∧ (∃ k₂, g k₂ = true)
  have hcard_nc : nonconst.card = 2 ^ ω - 2 := by
    have hcompl : nonconst =
        univ \ ({(fun _ => false), (fun _ => true)} : Finset (Fin ω → Bool)) := by
      ext g
      simp only [nonconst, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := congrFun h k₂; simp [hk₂] at this
        · have := congrFun h k₁; simp [hk₁] at this
      · rintro ⟨h1, h2⟩
        constructor
        · by_contra hno
          push Not at hno
          exact h2 (funext fun k => Bool.eq_true_of_not_eq_false (hno k))
        · by_contra hno
          push Not at hno
          exact h1 (funext fun k => Bool.eq_false_of_not_eq_true (hno k))
    have hne : (fun _ : Fin ω => false) ≠ (fun _ : Fin ω => true) := fun h => by
      have := congrFun h ⟨0, hω⟩
      simp at this
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Finset.card_pair hne]
  let e : (Fin ω → Bool × Bool) ≃ (Fin ω → Bool) × (Fin ω → Bool) :=
    { toFun := fun f => (fun k => (f k).1, fun k => (f k).2)
      invFun := fun p k => (p.1 k, p.2 k)
      left_inv := fun f => funext fun k => Prod.ext rfl rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hiff : ∀ f : Fin ω → Bool × Bool,
      (((∃ k₁, f k₁ = (true, false)) ∧ (∃ k₂, f k₂ = (false, true))) ∨
        ((∃ k₁, f k₁ = (false, false)) ∧ (∃ k₂, f k₂ = (true, true)))) ↔
      e f ∈ nonconst ×ˢ nonconst := by
    intro f
    simp only [e, Equiv.coe_fn_mk, Finset.mem_product, nonconst,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨⟨k₁, h1⟩, ⟨k₂, h2⟩⟩ | ⟨⟨k₁, h1⟩, ⟨k₂, h2⟩⟩)
      · exact ⟨⟨⟨k₂, by rw [h2]⟩, ⟨k₁, by rw [h1]⟩⟩,
          ⟨⟨k₁, by rw [h1]⟩, ⟨k₂, by rw [h2]⟩⟩⟩
      · exact ⟨⟨⟨k₁, by rw [h1]⟩, ⟨k₂, by rw [h2]⟩⟩,
          ⟨⟨k₁, by rw [h1]⟩, ⟨k₂, by rw [h2]⟩⟩⟩
    · rintro ⟨⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩⟩, ⟨⟨b₀, hb₀⟩, ⟨b₁, hb₁⟩⟩⟩
      cases hfa₀ : (f a₀).2 with
      | false =>
        cases hfa₁ : (f a₁).2 with
        | true => exact Or.inr ⟨⟨a₀, Prod.ext ha₀ hfa₀⟩, ⟨a₁, Prod.ext ha₁ hfa₁⟩⟩
        | false =>
          cases hfb₁ : (f b₁).1 with
          | true => exact Or.inr ⟨⟨a₀, Prod.ext ha₀ hfa₀⟩, ⟨b₁, Prod.ext hfb₁ hb₁⟩⟩
          | false => exact Or.inl ⟨⟨a₁, Prod.ext ha₁ hfa₁⟩, ⟨b₁, Prod.ext hfb₁ hb₁⟩⟩
      | true =>
        cases hfa₁ : (f a₁).2 with
        | false => exact Or.inl ⟨⟨a₁, Prod.ext ha₁ hfa₁⟩, ⟨a₀, Prod.ext ha₀ hfa₀⟩⟩
        | true =>
          cases hfb₀ : (f b₀).1 with
          | false => exact Or.inr ⟨⟨b₀, Prod.ext hfb₀ hb₀⟩, ⟨a₁, Prod.ext ha₁ hfa₁⟩⟩
          | true => exact Or.inl ⟨⟨b₀, Prod.ext hfb₀ hb₀⟩, ⟨a₀, Prod.ext ha₀ hfa₀⟩⟩
  have hbij : (univ.filter fun f : Fin ω → Bool × Bool =>
      ((∃ k₁, f k₁ = (true, false)) ∧ (∃ k₂, f k₂ = (false, true))) ∨
      ((∃ k₁, f k₁ = (false, false)) ∧ (∃ k₂, f k₂ = (true, true)))).card =
      (nonconst ×ˢ nonconst).card := by
    refine Finset.card_bij (fun f _ => e f) (fun f hf => (hiff f).mp (Finset.mem_filter.mp hf).2)
      (fun f₁ _ f₂ _ he => e.injective he) ?_
    intro p hp
    exact ⟨e.symm p, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hiff (e.symm p)).mpr (by rwa [e.apply_symm_apply])⟩,
      e.apply_symm_apply p⟩
  rw [hbij, Finset.card_product, hcard_nc, sq]

/-- Exact closed-form success probability formula `(1 - 1 / 2^(ω - 1))^2` (Eqs. (7)–(9)). -/
theorem winning_prob_formula (ω : ℕ) (hω : 1 ≤ ω) :
    ((2 ^ ω - 2 : ℕ) ^ 2 : ℝ) / (4 : ℝ) ^ ω = (1 - 1 / (2 : ℝ) ^ (ω - 1)) ^ 2 := by
  have h2le : 2 ≤ 2 ^ ω := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ω := Nat.pow_le_pow_right (by norm_num) hω
  have hsub : ((2 ^ ω - 2 : ℕ) : ℝ) = (2 : ℝ) ^ ω - 2 := by
    rw [Nat.cast_sub h2le]; norm_cast
  have h4 : (4 : ℝ) ^ ω = ((2 : ℝ) ^ ω) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpow : (2 : ℝ) ^ ω = 2 * (2 : ℝ) ^ (ω - 1) := by
    conv_lhs => rw [show ω = (ω - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hsub, h4, ← div_pow, hpow]
  have hpos : (2 : ℝ) ^ (ω - 1) ≠ 0 := by positivity
  congr 1
  field_simp [hpos]

/-- Multinomial form of the identification probability (Eqs. (7)–(9), `main.tex:373-393`):
summing `ω! / (a! b! c! d!) * (1/4)^ω` over `a + b + c + d = ω` with `ab > 0 ∨ cd > 0`
equals `(1 - 1 / 2^(ω - 1))^2`. -/
theorem multinomial_prob_eq (ω : ℕ) (hω : 1 ≤ ω) :
    let count4 (f : Fin ω → Bool × Bool) (p : Bool × Bool) : ℕ :=
      (univ.filter fun k => f k = p).card
    (∑ f : Fin ω → Bool × Bool,
      if count4 f (true, false) * count4 f (false, true) > 0 ∨
         count4 f (false, false) * count4 f (true, true) > 0 then
        ((1 / 4 : ℝ) ^ ω) else 0) = (1 - 1 / (2 : ℝ) ^ (ω - 1)) ^ 2 := by
  intro count4
  have hpred : ∀ f : Fin ω → Bool × Bool,
      (count4 f (true, false) * count4 f (false, true) > 0 ∨
        count4 f (false, false) * count4 f (true, true) > 0) ↔
      (((∃ k₁, f k₁ = (true, false)) ∧ (∃ k₂, f k₂ = (false, true))) ∨
        ((∃ k₁, f k₁ = (false, false)) ∧ (∃ k₂, f k₂ = (true, true)))) := by
    intro f
    have hpos_iff : ∀ p : Bool × Bool, 0 < count4 f p ↔ ∃ k, f k = p := fun p => by
      simp [count4, Finset.card_pos, Finset.Nonempty]
    have hmul_pos : ∀ a b : ℕ, 0 < a * b ↔ 0 < a ∧ 0 < b := fun a b => by
      simp [Nat.pos_iff_ne_zero]
    simp only [gt_iff_lt, hmul_pos, hpos_iff]
  rw [Finset.sum_congr rfl fun f _ => if_congr (hpred f) rfl rfl]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_winning_sequences ω hω,
    one_div, inv_pow, ← div_eq_mul_inv]
  push_cast
  exact winning_prob_formula ω hω

/-! ### Coherent `ω`-query `Cslib.Quantum.runValue` realization of Algorithm 2 -/

/-- Basis permutation swapping the query register `x` with slot `t` of the workspace
`Fin ω → BitString n`. -/
@[expose] def swapSlotEquiv {n m ω : ℕ} (t : Fin ω) :
    Equiv.Perm (BitString n × ZMod (2 ^ m) × (Fin ω → BitString n)) where
  toFun | (x, y, w) => (w t, y, Function.update w t x)
  invFun | (x, y, w) => (w t, y, Function.update w t x)
  left_inv p := by
    obtain ⟨x, y, w⟩ := p
    refine Prod.ext (by simp) (Prod.ext rfl ?_)
    funext k
    by_cases hk : k = t
    · subst hk; simp
    · simp [hk]
  right_inv p := by
    obtain ⟨x, y, w⟩ := p
    refine Prod.ext (by simp) (Prod.ext rfl ?_)
    funext k
    by_cases hk : k = t
    · subst hk; simp
    · simp [hk]

/-- Unitary swapping the query register with workspace slot `t`. -/
noncomputable def swapSlot {n m ω : ℕ} (t : Fin ω) :
    ValueState (BitString n) (ZMod (2 ^ m)) (Fin ω → BitString n) ≃ₗᵢ[ℂ]
      ValueState (BitString n) (ZMod (2 ^ m)) (Fin ω → BitString n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (swapSlotEquiv t)

private theorem swapSlot_ket {n m ω : ℕ} (t : Fin ω)
    (x : BitString n) (y : ZMod (2 ^ m)) (w : Fin ω → BitString n) :
    swapSlot (m := m) t (ket (x, y, w)) = ket (w t, y, Function.update w t x) := by
  ext p
  change (ket (x, y, w)).ofLp ((swapSlotEquiv (m := m) t).symm p) =
    (ket (w t, y, Function.update w t x)).ofLp p
  have h : swapSlotEquiv (m := m) t (x, y, w) = (w t, y, Function.update w t x) := rfl
  simp only [ket_apply, ← h, Equiv.symm_apply_eq]

/-- Initial state `|0^n⟩|0^{m-1}1⟩|0^n, ..., 0^n⟩` of Algorithm 2. -/
noncomputable def alg2Init (n ω : ℕ) :
    ValueState (BitString n) (ZMod (2 ^ answerBits n)) (Fin ω → BitString n) :=
  ket ((0 : BitString n), (1 : ZMod (2 ^ answerBits n)), (0 : Fin ω → BitString n))

theorem norm_alg2Init (n ω : ℕ) : ‖alg2Init n ω‖ = 1 :=
  norm_ket _

/-- Unitary schedule for Algorithm 2 making `ω` queries in `Cslib.Quantum.runValue`. -/
noncomputable def alg2U (n ω : ℕ) :
    ℕ → ValueState (BitString n) (ZMod (2 ^ answerBits n)) (Fin ω → BitString n) →ₗᵢ[ℂ]
      ValueState (BitString n) (ZMod (2 ^ answerBits n)) (Fin ω → BitString n) :=
  fun t =>
    if hω0 : ω = 0 then LinearIsometry.id
    else if ht0 : t = 0 then hadamardNM n (answerBits n) (Fin ω → BitString n)
    else if hlt : t < ω then
      (hadamardNM n (answerBits n) (Fin ω → BitString n)).comp
        ((swapSlot ⟨t - 1, by omega⟩).toLinearIsometry.comp
          (hadamardNM n (answerBits n) (Fin ω → BitString n)))
    else if heq : t = ω then
      (swapSlot ⟨ω - 1, by omega⟩).toLinearIsometry.comp
        (hadamardNM n (answerBits n) (Fin ω → BitString n))
    else LinearIsometry.id

private theorem alg2_step_ket {n m ω : ℕ} (hm : 1 ≤ m) (r : BitString n → ℕ)
    (t : Fin ω) (w : Fin ω → BitString n) (hwt : w t = 0) :
    swapSlot (m := m) t
      (hadamardNM n m (Fin ω → BitString n)
        (valueOracle (addStep (V := ZMod (2 ^ m))) (fun x => (r x : ZMod (2 ^ m)))
          (hadamardNM n m (Fin ω → BitString n) (ket (0, 1, w))))) =
    ∑ τ : BitString n,
      ((((2 : ℝ) ^ n)⁻¹ *
        ∑ x : BitString n, (-1 : ℝ) ^ r x * signVal (x ⬝ᵥ τ) : ℝ) : ℂ) •
          ket ((0 : BitString n), (1 : ZMod (2 ^ m)), Function.update w t τ) := by
  have hmid :
      hadamardNM n m (Fin ω → BitString n)
        (valueOracle (addStep (V := ZMod (2 ^ m))) (fun x => (r x : ZMod (2 ^ m)))
          (hadamardNM n m (Fin ω → BitString n) (ket (0, 1, w)))) =
      ∑ τ : BitString n,
        ((((2 : ℝ) ^ n)⁻¹ *
          ∑ x : BitString n, (-1 : ℝ) ^ r x * signVal (x ⬝ᵥ τ) : ℝ) : ℂ) •
            ket (τ, (1 : ZMod (2 ^ m)), w) := by
    ext ⟨x', y', w'⟩
    rw [hadamardNM_oracle_hadamardNM_ket hm r w x' y' w']
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Prod.mk.injEq]
    by_cases hyw : y' = 1 ∧ w' = w
    · obtain ⟨rfl, rfl⟩ := hyw
      simp only [and_self, ↓reduceIte, and_true]
      conv_rhs => rw [Finset.sum_eq_single x' (fun τ _ hτ => by simp [Ne.symm hτ]) (by simp)]
      simp
    · simp only [hyw, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun τ _ => by simp
  rw [hmid, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_smul, swapSlot_ket, hwt]

/-- Exact final state of Algorithm 2 after `ω` queries: a product superposition of `ω`
independent copies of Algorithm 1's output stored in the workspace `Fin ω → BitString n`. -/
theorem run_alg2_apply {n ω : ℕ} (hn : 2 ≤ n) (hω : 1 ≤ ω) (S : Finset (BitString n))
    (x : BitString n) (y : ZMod (2 ^ answerBits n)) (w : Fin ω → BitString n) :
    (runValue (addStep (V := ZMod (2 ^ answerBits n))) (alg2U n ω) (alg2Init n ω)
      (maxOracleInput S) ω).ofLp (x, y, w) =
      if x = 0 ∧ y = 1 then
        ∏ t : Fin ω,
          ((((2 : ℝ) ^ n)⁻¹ *
            ∑ z : BitString n,
              (-1 : ℝ) ^ maxInnerProdOracle S z * signVal (z ⬝ᵥ w t) : ℝ) : ℂ)
      else 0 := by
  set r := maxInnerProdOracle S
  set α : BitString n → ℂ := fun τ =>
    ((((2 : ℝ) ^ n)⁻¹ *
      ∑ z : BitString n, (-1 : ℝ) ^ r z * signVal (z ⬝ᵥ τ) : ℝ) : ℂ)
  -- For `k ≤ ω`, define the intermediate state where the first `k` slots are filled and
  -- the remaining slots are `0`.
  let prefixState (k : ℕ) :
      ValueState (BitString n) (ZMod (2 ^ answerBits n)) (Fin ω → BitString n) :=
    ∑ w' : Fin ω → BitString n,
      (if ∀ t : Fin ω, k ≤ (t : ℕ) → w' t = 0 then
        ∏ t ∈ univ.filter (fun t : Fin ω => (t : ℕ) < k), α (w' t)
      else 0) • ket ((0 : BitString n), (1 : ZMod (2 ^ answerBits n)), w')
  have hrec : ∀ k : ℕ, (hk : k ≤ ω) →
      runValue (addStep (V := ZMod (2 ^ answerBits n))) (alg2U n ω) (alg2Init n ω)
        (maxOracleInput S) k =
        if k < ω then hadamardNM n (answerBits n) (Fin ω → BitString n) (prefixState k)
        else prefixState ω := by
    intro k hk
    induction k with
    | zero =>
      have h0lt : 0 < ω := hω
      simp only [runValue, alg2U, show ω ≠ 0 by omega, ↓reduceDIte, ↓reduceIte, h0lt]
      congr 1
      rw [alg2Init]
      symm
      dsimp only [prefixState]
      rw [Finset.sum_eq_single (0 : Fin ω → BitString n)]
      · simp
      · intro w' _ hw'
        have hnot : ¬∀ t : Fin ω, w' t = 0 := fun hall => hw' (funext hall)
        simp [hnot]
      · simp
    | succ k ih =>
      have hklt : k < ω := by omega
      have hprev := ih (by omega)
      simp only [hklt, ↓reduceIte] at hprev
      have hstep_body :
          swapSlot (m := answerBits n) ⟨k, hklt⟩
            (hadamardNM n (answerBits n) (Fin ω → BitString n)
              (valueOracle (addStep (V := ZMod (2 ^ answerBits n))) (maxOracleInput S)
                (hadamardNM n (answerBits n) (Fin ω → BitString n) (prefixState k)))) =
            prefixState (k + 1) := by
        dsimp only [prefixState]
        simp only [map_sum, map_smul]
        have hterm_eq : ∀ w' : Fin ω → BitString n,
            (if ∀ t : Fin ω, k ≤ (t : ℕ) → w' t = 0 then
              ∏ t ∈ univ.filter (fun t : Fin ω => (t : ℕ) < k), α (w' t) else 0) •
            swapSlot (m := answerBits n) ⟨k, hklt⟩
              (hadamardNM n (answerBits n) (Fin ω → BitString n)
                (valueOracle (addStep (V := ZMod (2 ^ answerBits n))) (maxOracleInput S)
                  (hadamardNM n (answerBits n) (Fin ω → BitString n)
                    (ket ((0 : BitString n), (1 : ZMod (2 ^ answerBits n)), w'))))) =
            ∑ τ : BitString n,
              (if ∀ t : Fin ω, k ≤ (t : ℕ) → w' t = 0 then
                (∏ t ∈ univ.filter (fun t : Fin ω => (t : ℕ) < k), α (w' t)) * α τ else 0) •
                ket ((0 : BitString n), (1 : ZMod (2 ^ answerBits n)),
                  Function.update w' ⟨k, hklt⟩ τ) := by
          intro w'
          by_cases hw' : ∀ t : Fin ω, k ≤ (t : ℕ) → w' t = 0
          · simp only [eq_true hw', ↓reduceIte]
            have hfun : maxOracleInput S =
                fun x => (r x : ZMod (2 ^ answerBits n)) := rfl
            rw [hfun,
              alg2_step_ket (one_le_answerBits hn) r ⟨k, hklt⟩ w' (hw' ⟨k, hklt⟩ le_rfl),
              Finset.smul_sum]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [smul_smul]
          · simp only [eq_false hw', ↓reduceIte, zero_smul, Finset.sum_const_zero]
        simp_rw [hterm_eq]
        -- Match coordinates of the double sum with `prefixState (k + 1)`.
        ext ⟨x', y', w''⟩
        simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
          Prod.mk.injEq]
        by_cases hxy : x' = 0 ∧ y' = 1
        · obtain ⟨rfl, rfl⟩ := hxy
          simp only [true_and]
          let w₀ : Fin ω → BitString n := Function.update w'' ⟨k, hklt⟩ 0
          rw [Finset.sum_eq_single w₀]
          · rw [Finset.sum_eq_single (w'' ⟨k, hklt⟩)]
            · have hupd : Function.update w₀ ⟨k, hklt⟩ (w'' ⟨k, hklt⟩) = w'' := by
                funext t
                by_cases ht : t = ⟨k, hklt⟩
                · subst ht; simp
                · simp [w₀, ht]
              rw [hupd]
              simp only [↓reduceIte, mul_one]
              rw [Finset.sum_eq_single w'']
              · simp only [↓reduceIte, mul_one]
                have hcond : (∀ t : Fin ω, k ≤ (t : ℕ) → w₀ t = 0) ↔
                    (∀ t : Fin ω, k + 1 ≤ (t : ℕ) → w'' t = 0) := by
                  constructor
                  · intro h1 t ht
                    have hne : t ≠ ⟨k, hklt⟩ := fun heq => by
                      have hval : (t : ℕ) = k := congrArg Fin.val heq
                      omega
                    simpa [w₀, hne] using h1 t (by omega)
                  · intro h1 t ht
                    by_cases htk : t = ⟨k, hklt⟩
                    · subst htk; simp [w₀]
                    · have hgt : k + 1 ≤ (t : ℕ) := by
                        have : (t : ℕ) ≠ k := fun heq => htk (Fin.ext heq)
                        omega
                      simpa [w₀, htk] using h1 t hgt
                by_cases hc : ∀ t : Fin ω, k + 1 ≤ (t : ℕ) → w'' t = 0
                · simp only [eq_true (hcond.mpr hc), eq_true hc, ↓reduceIte]
                  have hfilt : (univ.filter fun t : Fin ω => (t : ℕ) < k + 1) =
                      insert ⟨k, hklt⟩ (univ.filter fun t : Fin ω => (t : ℕ) < k) := by
                    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_insert, Fin.ext_iff]
                    omega
                  have hnotmem : (⟨k, hklt⟩ : Fin ω) ∉
                      univ.filter (fun t : Fin ω => (t : ℕ) < k) := by simp
                  rw [hfilt, Finset.prod_insert hnotmem, mul_comm]
                  congr 1
                  refine Finset.prod_congr rfl fun t ht => ?_
                  have hne : t ≠ ⟨k, hklt⟩ := fun heq => by
                    subst heq; simp at ht
                  simp [w₀, hne]
                · simp only [eq_false (show ¬(∀ t : Fin ω, k ≤ (t : ℕ) → w₀ t = 0) from
                    fun h => hc (hcond.mp h)), eq_false hc, ↓reduceIte]
              · intro w1 _ hw1; simp [Ne.symm hw1]
              · simp
            · intro τ _ hτ
              have hne : w'' ≠ Function.update w₀ ⟨k, hklt⟩ τ := fun heq => by
                have := congrFun heq ⟨k, hklt⟩
                simp at this
                exact hτ this.symm
              simp [hne]
            · simp
          · intro w1 _ hw1
            refine Finset.sum_eq_zero fun τ _ => ?_
            by_cases hcond : ∀ t : Fin ω, k ≤ (t : ℕ) → w1 t = 0
            · have hne : w'' ≠ Function.update w1 ⟨k, hklt⟩ τ := fun heq => by
                apply hw1
                funext t
                by_cases htk : t = ⟨k, hklt⟩
                · subst htk; simp [w₀, hcond ⟨k, hklt⟩ le_rfl]
                · have := congrFun heq t
                  simp only [w₀, Function.update_of_ne htk] at this ⊢
                  exact this.symm
              simp [hne]
            · simp [hcond]
          · simp
        · have hlhs : (∑ w' : Fin ω → BitString n, ∑ τ : BitString n,
              (if ∀ t : Fin ω, k ≤ (t : ℕ) → w' t = 0 then
                (∏ t ∈ univ.filter (fun t : Fin ω => (t : ℕ) < k), α (w' t)) * α τ else 0) *
              if x' = 0 ∧ y' = 1 ∧ w'' = Function.update w' ⟨k, hklt⟩ τ then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun w' _ => Finset.sum_eq_zero fun τ _ => by
              have hne : ¬(x' = 0 ∧ y' = 1 ∧ w'' = Function.update w' ⟨k, hklt⟩ τ) :=
                fun h => hxy ⟨h.1, h.2.1⟩
              simp [hne]
          have hrhs : (∑ w' : Fin ω → BitString n,
              (if ∀ t : Fin ω, k + 1 ≤ (t : ℕ) → w' t = 0 then
                ∏ t ∈ univ.filter (fun t : Fin ω => (t : ℕ) < k + 1), α (w' t) else 0) *
              if x' = 0 ∧ y' = 1 ∧ w'' = w' then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun w' _ => by
              have hne : ¬(x' = 0 ∧ y' = 1 ∧ w'' = w') := fun h => hxy ⟨h.1, h.2.1⟩
              simp [hne]
          rw [hlhs, hrhs]
      rw [runValue, hprev]
      by_cases hlt1 : k + 1 < ω
      · have hne0 : ω ≠ 0 := by omega
        have hne_k : k + 1 ≠ 0 := Nat.succ_ne_zero k
        have hfin : (⟨k + 1 - 1, by omega⟩ : Fin ω) = ⟨k, hklt⟩ := Fin.ext rfl
        simp only [alg2U, hne0, hne_k, hlt1, ↓reduceDIte, ↓reduceIte, LinearIsometry.coe_comp,
          Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry, hfin]
        exact congrArg (hadamardNM n (answerBits n) (Fin ω → BitString n)) hstep_body
      · have heq : k + 1 = ω := by omega
        have hne0 : ω ≠ 0 := by omega
        have hfin : (⟨ω - 1, by omega⟩ : Fin ω) = ⟨k, hklt⟩ := Fin.ext (by dsimp; omega)
        simp only [alg2U, heq, hne0, lt_self_iff_false, ↓reduceDIte, ↓reduceIte,
          LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
          hfin]
        simpa [heq] using hstep_body
  have hfinal := hrec ω le_rfl
  simp only [lt_self_iff_false, ↓reduceIte] at hfinal
  rw [hfinal]
  dsimp only [prefixState]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
    Prod.mk.injEq]
  by_cases hxy : x = 0 ∧ y = 1
  · obtain ⟨rfl, rfl⟩ := hxy
    simp only [true_and, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single w]
    · have hvac : ∀ t : Fin ω, ω ≤ (t : ℕ) → w t = 0 := fun t ht => absurd t.isLt (by omega)
      have hall : (univ.filter fun t : Fin ω => (t : ℕ) < ω) = univ := by
        ext t; simp
      simp only [eq_true hvac, hall, ↓reduceIte, mul_one]
      rfl
    · intro w' _ hw'; simp [Ne.symm hw']
    · simp
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun w' _ => ?_
    have : ¬(x = 0 ∧ y = 1 ∧ w = w') := fun h => hxy ⟨h.1, h.2.1⟩
    simp [this]

/-- Exact success probability of Algorithm 2 with `ω ≥ 1` queries in `Cslib.Quantum.runValue`
(Section 2.2, Eqs. (7)–(9)): `Pr(decodeHSP = some {s, s'}) = (1 - 1 / 2^(ω - 1))^2`. -/
theorem alg2_success_prob_eq {n ω : ℕ} (hω : 1 ≤ ω) {s s' : BitString n} (h : IsHSPPair s s') :
    let ψ := runValue (addStep (V := ZMod (2 ^ answerBits n))) (alg2U n ω) (alg2Init n ω)
      (maxOracleInput {s, s'}) ω
    have hψ : ‖ψ‖ = 1 := by rw [norm_runValue, norm_alg2Init]
    measureOut ψ hψ (fun p => decodeHSP ω p.2.2) (some {s, s'}) =
      ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ (ω - 1)) ^ 2) := by
  intro ψ hψ
  rw [measureOut_eq_ofReal_measureProb]
  congr 1
  rw [measureProb]
  have hsum_reduce :
      (∑ p ∈ univ.filter (fun p : BitString n × ZMod (2 ^ answerBits n) × (Fin ω → BitString n) =>
          decodeHSP ω p.2.2 = some {s, s'}), ‖ψ.ofLp p‖ ^ 2) =
      ∑ w ∈ univ.filter (fun w : Fin ω → BitString n => decodeHSP ω w = some {s, s'}),
        ∏ t : Fin ω, hspAmplitude s s' (w t) ^ 2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : BitString n)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (1 : ZMod (2 ^ answerBits n))]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs
        · have hamp := run_alg2_apply h.two_le_len hω {s, s'} 0 1 w
          simp only [and_self, ↓reduceIte] at hamp
          change ‖ψ.ofLp (0, 1, w)‖ ^ 2 = _
          rw [hamp, norm_prod, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun t _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          simp [hspAmplitude, hspRankOracle_eq_maxInnerProdOracle]
        · rfl
      · intro y _ hy
        refine Finset.sum_eq_zero fun w _ => ?_
        split_ifs
        · have hamp := run_alg2_apply h.two_le_len hω {s, s'} 0 y w
          simp only [hy, and_false, ↓reduceIte] at hamp
          change ‖ψ.ofLp (0, y, w)‖ ^ 2 = 0
          rw [hamp]; simp
        · rfl
      · simp
    · intro x _ hx
      refine Finset.sum_eq_zero fun p _ => ?_
      split_ifs
      · have hamp := run_alg2_apply h.two_le_len hω {s, s'} x p.1 p.2
        simp only [hx, false_and, ↓reduceIte] at hamp
        change ‖ψ.ofLp (x, p.1, p.2)‖ ^ 2 = 0
        rw [hamp]; simp
      · rfl
    · simp
  rw [hsum_reduce]
  -- Embed `(Fin ω → Bool × Bool)` into `(Fin ω → BitString n)` via the 4 outcomes.
  let encode4 : Bool × Bool → BitString n
    | (false, false) => bitAnd s s'
    | (true, false) => s
    | (false, true) => s'
    | (true, true) => bitOr s s'
  have henc_inj : Function.Injective encode4 := by
    have hws : weight s' = weight s := h.1.symm
    have hwand : weight (bitAnd s s') + 1 = weight s := h.weight_bitAnd
    have hwor : weight (bitOr s s') = weight s + 1 := h.weight_bitOr
    have hne : s ≠ s' := h.ne
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp only [encode4] at heq ⊢
    all_goals first
      | exact absurd heq hne
      | exact absurd heq.symm hne
      | (have := congrArg weight heq; omega)
  let lift4 : (Fin ω → Bool × Bool) → (Fin ω → BitString n) := fun f t => encode4 (f t)
  have hlift_inj : Function.Injective lift4 := fun f₁ f₂ heq =>
    funext fun t => henc_inj (congrFun heq t)
  have hmem4 : ∀ w : Fin ω → BitString n,
      (∀ t : Fin ω, w t = s ∨ w t = s' ∨ w t = bitAnd s s' ∨ w t = bitOr s s') ↔
        ∃ f : Fin ω → Bool × Bool, lift4 f = w := by
    intro w
    constructor
    · intro hw
      choose f hf using fun t => show ∃ p : Bool × Bool, encode4 p = w t by
        rcases hw t with h1 | h1 | h1 | h1
        · exact ⟨(true, false), h1.symm⟩
        · exact ⟨(false, true), h1.symm⟩
        · exact ⟨(false, false), h1.symm⟩
        · exact ⟨(true, true), h1.symm⟩
      exact ⟨f, funext hf⟩
    · rintro ⟨f, rfl⟩ t
      rcases hft : f t with ⟨a, b⟩
      cases a <;> cases b <;> simp [lift4, encode4, hft]
  -- Drop terms outside the support `{s, s', s ∧ s', s ∨ s'}^ω`.
  let W_win := univ.filter fun f : Fin ω → Bool × Bool =>
    ((∃ k₁, f k₁ = (true, false)) ∧ (∃ k₂, f k₂ = (false, true))) ∨
    ((∃ k₁, f k₁ = (false, false)) ∧ (∃ k₂, f k₂ = (true, true)))
  have hsupp :
      (∑ w ∈ univ.filter (fun w : Fin ω → BitString n => decodeHSP ω w = some {s, s'}),
        ∏ t : Fin ω, hspAmplitude s s' (w t) ^ 2) =
      ∑ w ∈ W_win.image lift4, ∏ t : Fin ω, hspAmplitude s s' (w t) ^ 2 := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro w hw
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw
      have hf' := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [decodeHSP_eq_some_iff h ((hmem4 (lift4 f)).mpr ⟨f, rfl⟩)]
      rcases hf' with ⟨⟨k₁, h1⟩, ⟨k₂, h2⟩⟩ | ⟨⟨k₁, h1⟩, ⟨k₂, h2⟩⟩
      · exact Or.inl ⟨⟨k₁, by simp [lift4, h1, encode4]⟩, ⟨k₂, by simp [lift4, h2, encode4]⟩⟩
      · exact Or.inr ⟨⟨k₁, by simp [lift4, h1, encode4]⟩, ⟨k₂, by simp [lift4, h2, encode4]⟩⟩
    · intro w hw hnot
      by_cases hall : ∀ t : Fin ω, w t = s ∨ w t = s' ∨ w t = bitAnd s s' ∨ w t = bitOr s s'
      · exfalso
        obtain ⟨f, rfl⟩ := (hmem4 w).mp hall
        have hdec := (decodeHSP_eq_some_iff h hall).mp (Finset.mem_filter.mp hw).2
        apply hnot
        refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rcases hdec with ⟨⟨k₁, h1⟩, ⟨k₂, h2⟩⟩ | ⟨⟨k₁, h1⟩, ⟨k₂, h2⟩⟩
        · exact Or.inl ⟨⟨k₁, henc_inj h1⟩, ⟨k₂, henc_inj h2⟩⟩
        · exact Or.inr ⟨⟨k₁, henc_inj h1⟩, ⟨k₂, henc_inj h2⟩⟩
      · push Not at hall
        obtain ⟨t₀, ht₀⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
        rw [hspAmplitude_sq h]
        have : ¬(w t₀ = s ∨ w t₀ = s' ∨ w t₀ = bitAnd s s' ∨ w t₀ = bitOr s s') := by tauto
        simp [this]
  rw [hsupp, Finset.sum_image (fun f₁ _ f₂ _ he => hlift_inj he)]
  have hterm : ∀ f ∈ W_win, ∏ t : Fin ω, hspAmplitude s s' (lift4 f t) ^ 2 = (1 / 4 : ℝ) ^ ω := by
    intro f _
    have hall := (hmem4 (lift4 f)).mpr ⟨f, rfl⟩
    calc ∏ t : Fin ω, hspAmplitude s s' (lift4 f t) ^ 2
        = ∏ _t : Fin ω, (1 / 4 : ℝ) := Finset.prod_congr rfl fun t _ => by
            rw [hspAmplitude_sq h]; simp [hall t]
      _ = (1 / 4 : ℝ) ^ ω := by simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    card_winning_sequences ω hω, one_div, inv_pow, ← div_eq_mul_inv]
  push_cast
  exact winning_prob_formula ω hω

/-- **Algorithm 2 with `ω = 7` queries (`main.tex:332, 349-351, 396-397`)**:
uses `7` queries to `O_max` and identifies `{s, s'}` with exact probability
`3969 / 4096` (`> 0.96899 > 0.95`) for all `n ≥ 2` and every HSP pair `(s, s')`. -/
theorem theorem1_maxInnerProd_seven_queries {n : ℕ} {s s' : BitString n} (h : IsHSPPair s s') :
    let ψ := runValue (addStep (V := ZMod (2 ^ answerBits n))) (alg2U n 7) (alg2Init n 7)
      (maxOracleInput {s, s'}) 7
    have hψ : ‖ψ‖ = 1 := by rw [norm_runValue, norm_alg2Init]
    measureOut ψ hψ (fun p => decodeHSP 7 p.2.2) (some {s, s'}) = ENNReal.ofReal (3969 / 4096) ∧
      (95 / 100 : ℝ) < 3969 / 4096 ∧
      (96899 / 100000 : ℝ) < 3969 / 4096 := by
  intro ψ hψ
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [alg2_success_prob_eq (by omega : 1 ≤ 7) h]
  congr 1
  norm_num

/-- **Theorem 1 (`th:rank`, `main.tex:188-193`)**:
For any target constant success probability `p < 1` (in particular any constant `p > 1 / 2`),
there exists a constant query count `ω = O(1)` independent of `n` such that for all `n ≥ 2`
and every HSP pair `(s, s')`, Algorithm 2 uses `ω` queries to the quantum max inner product oracle
and identifies `{s, s'}` with probability at least `p`. -/
theorem theorem1_maxInnerProd {p : ℝ} (hp : p < 1) :
    ∃ ω : ℕ, 1 ≤ ω ∧ ∀ {n : ℕ} {s s' : BitString n}, IsHSPPair s s' →
      let ψ := runValue (addStep (V := ZMod (2 ^ answerBits n))) (alg2U n ω) (alg2Init n ω)
        (maxOracleInput {s, s'}) ω
      have hψ : ‖ψ‖ = 1 := by rw [norm_runValue, norm_alg2Init]
      ENNReal.ofReal p ≤ measureOut ψ hψ (fun p => decodeHSP ω p.2.2) (some {s, s'}) := by
  have hpos : 0 < 1 - p := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (1 - p))
  refine ⟨k + 1, by omega, fun {n s s'} h => ?_⟩
  intro ψ hψ
  rw [alg2_success_prob_eq (by omega) h]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2k : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hdiv : 2 / (2 : ℝ) ^ k < 1 - p := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_lt_iff₀ h2pos]
    have h1 : 2 < (k : ℝ) * (1 - p) := (div_lt_iff₀ hpos).mp hk
    nlinarith
  have hsq : 1 - 2 / (2 : ℝ) ^ k ≤ (1 - 1 / (2 : ℝ) ^ k) ^ 2 := by
    have hnn : (0 : ℝ) ≤ (1 / (2 : ℝ) ^ k) ^ 2 := sq_nonneg _
    nlinarith [show (1 - 1 / (2 : ℝ) ^ k) ^ 2 =
      1 - 2 / (2 : ℝ) ^ k + (1 / (2 : ℝ) ^ k) ^ 2 by ring]
  simpa using le_trans (by linarith : p ≤ 1 - 2 / (2 : ℝ) ^ k) hsq

end Papers.arxiv_2211_10667
