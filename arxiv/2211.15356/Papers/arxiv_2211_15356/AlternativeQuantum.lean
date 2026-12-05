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

public import Papers.arxiv_2211_15356.QuantumSAC
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternative Quantum Algorithms for Verifying SAC

Formalization of Section 5 (Alternative quantum algorithms, `main.tex:444-518`) and the
corresponding circuit gate/oracle counts in Section 6.3 (`main.tex:581-607`) of
`arXiv:2211.15356`:

* **Direct (Deutsch–Jozsa) approach** (Section 5.1, Figure 2 `\label{direct_algo}`): constructs
  the derivative oracle `U_{f'_{e_i}}` from two calls to `U_F` and two `X` gates, assembles
  `directCircuit F i` on `n + 1` qubits with complexity `(2, 2n + 4)`, and proves that the
  probability of measuring `0_n` on the input register is `f̂'_{e_i}(0_n)² = (2⁻ⁿ f̆(e_i))²`,
  vanishing for all `i` if and only if `F` satisfies SAC.
* **Forrelation approach** (Section 5.3, Eq. (11) `\label{forrelation}`, Figure 4
  `\label{forrel_algo}`): defines `k`-fold Forrelation `Φ_{f_1, …, f_k}`, proves the 3-fold
  spectral identity `Φ_{g, h, g} = ∑_w h(w) ĝ(w)²` and `m`-resilience characterization
  (Datta et al., Lemma 3), assembles `forrelationCircuit F i` on `n + 1` qubits with complexity
  `(5, 4n + 6)` using the `n`-input NOR oracle, and proves that under SAC the `0_n` measurement
  outcome occurs with probability `1`.
-/

public section

namespace Papers.arxiv_2211_15356

open Cslib Cslib.BitString Cslib.Quantum Finset

/-! ### Shared circuit helpers -/

/-- Applying `X` to input qubit `i` shifts the input basis label of `ketMinus x` by `unitVec i`. -/
theorem notGate_input_eval_ketMinus {n : ℕ} (i : Fin n) (x : BitString n) :
    (notGate (Fin.castSucc i)).eval (ketMinus x) = ketMinus (x + unitVec i) := by
  have hupd : ∀ b : Bool,
      Function.update (snocBit x b) (Fin.castSucc i) (!(snocBit x b) (Fin.castSucc i)) =
        snocBit (x + unitVec i) b := by
    intro b
    funext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [(Fin.castSucc_ne_last i).symm]
    · by_cases hk : k = i
      · subst hk
        simp only [snocBit_castSucc, Function.update_self]
        rw [add_unitVec_apply, ite_eq_left rfl]
      · simp only [snocBit_castSucc, Function.update_of_ne (Fin.castSucc_inj.ne.mpr hk)]
        rw [add_unitVec_apply, ite_eq_right hk]
  simp only [ketMinus_eq, map_smul, map_sub, notGate_eval_ket, hupd]

/-- Applying `H_n ⊗ I` to a superposition `∑ x, c x • ketMinus x` produces the Fourier-transformed
amplitudes on `ketMinus w`. -/
private theorem hadamardInputLayer_eval_sum_ketMinus {n : ℕ} (c : BitString n → ℂ) :
    (hadamardInputLayer n).eval (∑ x : BitString n, c x • ketMinus x) =
      ∑ w : BitString n,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
          ∑ x : BitString n, c x * (-1 : ℂ) ^ (x ⬝ᵥ w).toNat) • ketMinus w := by
  simp only [map_sum, map_smul, hadamardInputLayer_eval_ketMinus, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Helper: `((1 / √2) ^ n) ^ 2 = (1 / 2) ^ n` in `ℂ`. -/
private theorem inv_sqrt_two_pow_mul_self (n : ℕ) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = ((2 : ℂ)⁻¹) ^ n := by
  rw [← mul_pow, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Event that measuring the `(n + 1)`-qubit register yields all-zero input register `0_n`. -/
def inputZeroEvent (n : ℕ) : Finset (BitString (n + 1)) :=
  Finset.univ.filter fun z : BitString (n + 1) ↦ Fin.init z = fun _ ↦ false

/-- Measurement probability of observing `0_n` on the input register of a state of the form
`∑ w, c w • ketMinus w` equals `‖c 0_n‖²`. -/
theorem measureProb_sum_ketMinus_inputZeroEvent {n : ℕ} (c : BitString n → ℂ) :
    measureProb (∑ w : BitString n, c w • ketMinus w) (inputZeroEvent n) =
      ‖c (fun _ ↦ false)‖ ^ 2 := by
  have hevent : inputZeroEvent n =
      {snocBit (fun _ ↦ false) false, snocBit (fun _ ↦ false) true} := by
    ext z
    simp only [inputZeroEvent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hinit
      cases hz : z (Fin.last n)
      · left
        funext j
        refine Fin.lastCases (by simp [hz]) (fun k ↦ ?_) j
        have := congrFun hinit k
        simpa [snocBit_castSucc, Fin.init] using this
      · right
        funext j
        refine Fin.lastCases (by simp [hz]) (fun k ↦ ?_) j
        have := congrFun hinit k
        simpa [snocBit_castSucc, Fin.init] using this
    · rintro (rfl | rfl) <;> funext k <;> simp [Fin.init]
  have hne : snocBit (fun _ : Fin n ↦ false) false ≠ snocBit (fun _ : Fin n ↦ false) true := by
    intro h
    have := congrFun h (Fin.last n)
    simp at this
  have hamp : ∀ (y : BitString n) (b : Bool),
      (∑ w : BitString n, c w • ketMinus w).ofLp (snocBit y b) =
        c y * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if b then -1 else 1) := by
    intro y b
    simp only [ketMinus_eq, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ket_apply]
    have hterm : ∀ w : BitString n,
        c w * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((if snocBit y b = snocBit w false then (1 : ℂ) else 0) -
            if snocBit y b = snocBit w true then (1 : ℂ) else 0)) =
        if w = y then c y * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if b then -1 else 1) else 0 := by
      intro w
      by_cases hw : w = y
      · subst hw
        rw [ite_eq_left rfl]
        cases b
        · have hne' : snocBit w false ≠ snocBit w true := by
            intro h; have := congrFun h (Fin.last n); simp at this
          rw [ite_eq_left rfl, ite_eq_right hne']
          simp
        · have hne' : snocBit w true ≠ snocBit w false := by
            intro h; have := congrFun h (Fin.last n); simp at this
          rw [ite_eq_right hne', ite_eq_left rfl]
          simp
      · have hne0 : snocBit y b ≠ snocBit w false := fun h ↦
          hw (funext fun k ↦ by simpa [snocBit_castSucc] using (congrFun h (Fin.castSucc k)).symm)
        have hne1 : snocBit y b ≠ snocBit w true := fun h ↦
          hw (funext fun k ↦ by simpa [snocBit_castSucc] using (congrFun h (Fin.castSucc k)).symm)
        rw [ite_eq_right hne0, ite_eq_right hne1, ite_eq_right hw]
        simp
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_ite_eq']
    simp
  rw [measureProb, hevent, Finset.sum_pair hne, hamp _ false, hamp _ true]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, norm_neg, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [mul_pow, hsq]
  ring

/-! ### Section 5.1: Direct (Deutsch–Jozsa) approach (Figure 2) -/

/-- Derivative oracle circuit `U_{f'_{e_i}}` built from two calls to `U_F` and two `X` gates on
input qubit `i` (Section 5.1, `main.tex:454`, Figure 2). -/
noncomputable def derivOracleCircuit {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    Circuit (n + 1) :=
  [bitOracle F, notGate (Fin.castSucc i), bitOracle F, notGate (Fin.castSucc i)]

/-- Phase kickback of `derivOracleCircuit F i`: applies `f(x) f(x + e_i)` to `|x⟩|-⟩`. -/
theorem derivOracleCircuit_phase_kickback {n : ℕ} (F : BooleanFunction n) (i : Fin n)
    (x : BitString n) :
    (derivOracleCircuit F i).eval (ketMinus x) =
      (charForm (derivBool F (unitVec i)) x : ℂ) • ketMinus x := by
  have hadd_self : x + unitVec i + unitVec i = x := by
    funext j
    simp [Pi.add_apply, Bool.add_eq_xor]
  simp only [derivOracleCircuit, Circuit.eval_cons, Circuit.eval_nil, bitOracle_phase_kickback,
    map_smul, notGate_input_eval_ketMinus, hadd_self, smul_smul]
  congr 1
  rw [charForm_derivBool, derivChar_eq, Complex.ofReal_mul, mul_comm]

/-- One iteration of the direct SAC verification circuit (Section 5.1, Figure 2
`\label{direct_algo}`, `main.tex:456-470`). -/
noncomputable def directCircuit {n : ℕ} (F : BooleanFunction n) (i : Fin n) : Circuit (n + 1) :=
  [notGate (Fin.last n), hadamardGate (Fin.last n)] ++
    hadamardInputLayer n ++
    derivOracleCircuit F i ++
    hadamardInputLayer n

/-- Time complexity of one iteration of the direct algorithm (Section 6.3, `main.tex:583`):
`2` oracle calls and `2n + 4` non-oracle gates. -/
def directTimeComplexity (n : ℕ) : TimeComplexity :=
  ⟨2, 2 * n + 4⟩

/-- Oracle call count of one iteration of the direct algorithm is `2`. -/
@[simp] theorem directTimeComplexity_oracleCalls (n : ℕ) :
    (directTimeComplexity n).oracleCalls = 2 := by
  rfl

/-- Non-oracle gate count of one iteration of the direct algorithm is `2n + 4`. -/
@[simp] theorem directTimeComplexity_gateCount (n : ℕ) :
    (directTimeComplexity n).gateCount = 2 * n + 4 := by
  rfl

/-- Total gate list length of `directCircuit F i` equals `2 + (2n + 4)`. -/
theorem directCircuit_length {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    (directCircuit F i).length =
      (directTimeComplexity n).oracleCalls + (directTimeComplexity n).gateCount := by
  simp [directCircuit, derivOracleCircuit, directTimeComplexity]
  omega

/-- Exact final state of `directCircuit F i`: `∑_w f̂'_{e_i}(w) |w⟩|-⟩`. -/
theorem directCircuit_run_eq {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    (directCircuit F i).run (fun _ ↦ false) =
      ∑ w : BitString n, (fourierF (derivBool F (unitVec i)) w : ℂ) • ketMinus w := by
  have hinit : (fun _ : Fin (n + 1) ↦ false) = snocBit (fun _ : Fin n ↦ false) false := by
    funext j
    refine Fin.lastCases (by rw [snocBit_last]) (fun _ ↦ by rw [snocBit_castSucc]) j
  rw [Circuit.run, hinit, directCircuit]
  simp only [List.append_assoc, Circuit.eval_append]
  rw [not_hadamard_target_ket]
  have h1 : (hadamardInputLayer n).eval (ketMinus (fun _ : Fin n ↦ false)) =
      ∑ x : BitString n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n • ketMinus x := by
    rw [hadamardInputLayer_eval_ketMinus]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hdot : (fun _ : Fin n ↦ false) ⬝ᵥ x = false := by
      simp [dotProduct, Bool.mul_eq_and]
    simp [hdot]
  rw [h1]
  have h2 : (derivOracleCircuit F i).eval
      (∑ x : BitString n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n • ketMinus x) =
      ∑ x : BitString n,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (charForm (derivBool F (unitVec i)) x : ℂ)) •
          ketMinus x := by
    simp only [map_sum, map_smul, derivOracleCircuit_phase_kickback, smul_smul]
  rw [h2, hadamardInputLayer_eval_sum_ketMinus]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  congr 1
  rw [fourierF_eq_sum]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  have hpow : (((Real.sqrt 2 : ℂ)⁻¹) ^ n) * (((Real.sqrt 2 : ℂ)⁻¹) ^ n) = ((2 : ℂ)⁻¹) ^ n := by
    simpa [Complex.ofReal_inv] using inv_sqrt_two_pow_mul_self n
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcomm : w ⬝ᵥ x = x ⬝ᵥ w := dotProduct_comm w x
  rw [hcomm]
  calc (Real.sqrt 2 : ℂ)⁻¹ ^ n *
        ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (charForm (derivBool F (unitVec i)) x : ℂ) *
          (-1 : ℂ) ^ (x ⬝ᵥ w).toNat)
    _ = ((Real.sqrt 2 : ℂ)⁻¹ ^ n * (Real.sqrt 2 : ℂ)⁻¹ ^ n) *
          ((charForm (derivBool F (unitVec i)) x : ℂ) * (-1 : ℂ) ^ (x ⬝ᵥ w).toNat) := by ring
    _ = ((2 : ℂ)⁻¹) ^ n *
          ((charForm (derivBool F (unitVec i)) x : ℂ) * (-1 : ℂ) ^ (x ⬝ᵥ w).toNat) := by rw [hpow]

/-- Probability of measuring `0_n` on the input qubits in `directCircuit F i`. -/
noncomputable def directZeroProb {n : ℕ} (F : BooleanFunction n) (i : Fin n) : ℝ :=
  measureProb ((directCircuit F i).run (fun _ ↦ false)) (inputZeroEvent n)

/-- The `0_n` Fourier coefficient of the derivative equals `2⁻ⁿ f̆(e_i)`. -/
theorem fourierF_derivBool_zero {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    fourierF (derivBool F (unitVec i)) (fun _ ↦ false) = autocorr F (unitVec i) / (2 : ℝ) ^ n := by
  rw [fourierF_eq_sum, autocorr_eq_sum]
  have hdot : ∀ x : BitString n, (fun _ : Fin n ↦ false) ⬝ᵥ x = false := fun x ↦ by
    simp [dotProduct, Bool.mul_eq_and]
  have hsum : ∑ x : BitString n,
        charForm (derivBool F (unitVec i)) x * (-1 : ℝ) ^ ((fun _ : Fin n ↦ false) ⬝ᵥ x).toNat =
      ∑ x : BitString n, charForm F x * charForm F (x + unitVec i) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hdot, charForm_derivBool, derivChar_eq]
    simp
  rw [hsum, div_eq_inv_mul, inv_pow]

/-- Exact zero-outcome probability of `directCircuit F i`:
`Pr[input = 0_n] = f̂'_{e_i}(0_n)² = (f̆(e_i) / 2ⁿ)²`. -/
theorem directZeroProb_eq {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    directZeroProb F i = fourierF (derivBool F (unitVec i)) (fun _ ↦ false) ^ 2 ∧
      directZeroProb F i = (autocorr F (unitVec i) / (2 : ℝ) ^ n) ^ 2 := by
  have h1 : directZeroProb F i = fourierF (derivBool F (unitVec i)) (fun _ ↦ false) ^ 2 := by
    rw [directZeroProb, directCircuit_run_eq, measureProb_sum_ketMinus_inputZeroEvent]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨h1, ?_⟩
  rw [h1, fourierF_derivBool_zero]

/-- SAC characterization via the direct algorithm (Section 5.1, Figure 2 caption,
`main.tex:454, 468`): `F` satisfies SAC iff the measurement outcome is never all `0`'s for any
iteration `i : Fin n`. -/
theorem satisfiesSAC_iff_directZeroProb_eq_zero {n : ℕ} (F : BooleanFunction n) :
    SatisfiesSAC F ↔ ∀ i : Fin n, directZeroProb F i = 0 := by
  rw [satisfiesSAC_iff_autocorr_unitVec_eq_zero]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  refine forall_congr' fun i ↦ ?_
  rw [(directZeroProb_eq F i).2, sq_eq_zero_iff, div_eq_zero_iff, or_iff_left hpow]

/-! ### Section 5.3: `k`-fold Forrelation and the Forrelation SAC algorithm (Eq. (11), Fig. 4) -/

/-- The `k`-fold Forrelation `Φ_{f_1, …, f_k}` of `k` real-valued functions on `𝔽₂ⁿ`
(Section 5.3, Eq. (11), `main.tex:492-494`). -/
noncomputable def forrelation {n k : ℕ} (fs : Fin k → BitString n → ℝ) : ℝ :=
  ((Real.sqrt 2)⁻¹) ^ ((k + 1) * n) *
    ∑ xs : Fin k → BitString n,
      (∏ j : Fin k, fs j (xs j)) *
        ∏ j : Fin (k - 1),
          (-1 : ℝ) ^ (xs ⟨j.val, by omega⟩ ⬝ᵥ xs ⟨j.val + 1, by omega⟩).toNat

/-- 3-fold Forrelation spectral identity (`main.tex:497`):
`Φ_{g, h, g} = ∑_{w ∈ 𝔽₂ⁿ} h(w) ĝ(w)²`. -/
theorem forrelation_three_eq_sum_fourierCoeff_sq {n : ℕ} (g h : BitString n → ℝ) :
    forrelation ![g, h, g] =
      ∑ w : BitString n, h w * fourierCoeff g (supportEquiv w) ^ 2 := by
  rw [forrelation]
  have hpow : ((Real.sqrt 2)⁻¹ : ℝ) ^ ((3 + 1) * n) = ((2 : ℝ)⁻¹ ^ n) ^ 2 := by
    have hmul : (3 + 1) * n = 2 * (2 * n) := by ring
    rw [hmul, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), pow_mul, ← pow_mul, mul_comm 2 n,
      pow_mul]
  rw [hpow]
  -- Reindex `Fin 3 → BitString n` by `(x1, x2, x3)`.
  let e : (Fin 3 → BitString n) ≃ BitString n × BitString n × BitString n :=
    { toFun := fun xs ↦ (xs 0, xs 1, xs 2)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      left_inv := fun xs ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hsum : ∑ xs : Fin 3 → BitString n,
        (∏ j : Fin 3, (![g, h, g] : Fin 3 → BitString n → ℝ) j (xs j)) *
          ∏ j : Fin (3 - 1),
            (-1 : ℝ) ^ (xs ⟨j.val, by omega⟩ ⬝ᵥ xs ⟨j.val + 1, by omega⟩).toNat =
      ∑ x2 : BitString n,
        h x2 * (∑ x1 : BitString n, g x1 * (-1 : ℝ) ^ (x1 ⬝ᵥ x2).toNat) *
          (∑ x3 : BitString n, g x3 * (-1 : ℝ) ^ (x2 ⬝ᵥ x3).toNat) := by
    rw [Fintype.sum_equiv e _
      (fun t : BitString n × BitString n × BitString n ↦
        (g t.1 * h t.2.1 * g t.2.2) *
          ((-1 : ℝ) ^ (t.1 ⬝ᵥ t.2.1).toNat * (-1 : ℝ) ^ (t.2.1 ⬝ᵥ t.2.2).toNat))]
    · simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x2 _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x3 _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x1 _ ↦ ?_
      ring
    · intro xs
      have hprod2 : (∏ j : Fin (3 - 1),
          (-1 : ℝ) ^ (xs ⟨j.val, by omega⟩ ⬝ᵥ xs ⟨j.val + 1, by omega⟩).toNat) =
          (-1 : ℝ) ^ (xs 0 ⬝ᵥ xs 1).toNat * (-1 : ℝ) ^ (xs 1 ⬝ᵥ xs 2).toNat := by
        exact Fin.prod_univ_two _
      have hprod3 : (∏ j : Fin 3, (![g, h, g] : Fin 3 → BitString n → ℝ) j (xs j)) =
          g (xs 0) * h (xs 1) * g (xs 2) := by
        simp [Fin.prod_univ_three]
      rw [hprod3, hprod2]
      rfl
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hfc : fourierCoeff g (supportEquiv w) =
      (2 : ℝ)⁻¹ ^ n * ∑ x : BitString n, g x * (-1 : ℝ) ^ (w ⬝ᵥ x).toNat := by
    rw [fourierCoeff_eq_sum, Fintype.card_fin, div_eq_inv_mul, inv_pow]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [chi_supportEquiv_eq_neg_one_pow_dotProduct]
  have hcomm_sum : ∑ x1 : BitString n, g x1 * (-1 : ℝ) ^ (x1 ⬝ᵥ w).toNat =
      ∑ x : BitString n, g x * (-1 : ℝ) ^ (w ⬝ᵥ x).toNat :=
    Finset.sum_congr rfl fun x _ ↦ by rw [dotProduct_comm]
  rw [hcomm_sum, hfc]
  ring

/-- A Boolean function `G ∈ 𝔅_n` is `m`-resilient if `ĝ(w) = 0` for all `w ∈ 𝔽₂ⁿ` with
`wt(w) ≤ m` (`main.tex:497, 515`). -/
def IsResilient {n : ℕ} (m : ℕ) (G : BooleanFunction n) : Prop :=
  ∀ w : BitString n, weight w ≤ m → fourierF G w = 0

/-- Expansion of `IsResilient`. -/
theorem isResilient_iff {n : ℕ} (m : ℕ) (G : BooleanFunction n) :
    IsResilient m G ↔ ∀ w : BitString n, weight w ≤ m → fourierF G w = 0 := by
  rfl

/-- A Boolean function is `0`-resilient if and only if it is balanced (`main.tex:515`). -/
theorem isResilient_zero_iff_isBalanced {n : ℕ} (G : BooleanFunction n) :
    IsResilient 0 G ↔ IsBalanced G := by
  have hzero : ∀ w : BitString n, weight w ≤ 0 ↔ w = fun _ ↦ false := by
    intro w
    constructor
    · intro hw
      have hw0 : weight w = 0 := Nat.eq_zero_of_le_zero hw
      rw [weight_eq_sum_toNat, Finset.sum_eq_zero_iff] at hw0
      funext j
      have hj := hw0 j (Finset.mem_univ j)
      cases h : w j
      · rfl
      · simp [h] at hj
    · rintro rfl
      simp [weight_eq_sum_toNat]
  rw [IsResilient, isBalanced_iff]
  constructor
  · intro h
    have h0 := h (fun _ ↦ false) ((hzero _).mpr rfl)
    rw [fourierF_eq_sum] at h0
    have hpow : ((2 : ℝ)⁻¹ ^ n) ≠ 0 := by positivity
    rw [mul_eq_zero, or_iff_right hpow] at h0
    have hdot : ∀ x : BitString n, (fun _ : Fin n ↦ false) ⬝ᵥ x = false := fun x ↦ by
      simp [dotProduct, Bool.mul_eq_and]
    simpa [hdot] using h0
  · intro h w hw
    rw [(hzero w).mp hw, fourierF_eq_sum]
    have hdot : ∀ x : BitString n, (fun _ : Fin n ↦ false) ⬝ᵥ x = false := fun x ↦ by
      simp [dotProduct, Bool.mul_eq_and]
    simp [hdot, h]

/-- Datta et al., Lemma 3 (`main.tex:497`): if `G ∈ 𝔅_n` is `m`-resilient and `h : 𝔽₂ⁿ → ℝ`
satisfies `h(w) = 1` for all `wt(w) > m`, then the 3-fold Forrelation `Φ_{g, h, g}` equals `1`. -/
theorem forrelation3_eq_one_of_resilient {n m : ℕ} {G : BooleanFunction n}
    (hG : IsResilient m G) {h : BitString n → ℝ} (hh : ∀ w : BitString n, m < weight w → h w = 1) :
    forrelation ![charForm G, h, charForm G] = 1 := by
  rw [forrelation_three_eq_sum_fourierCoeff_sq, ← parseval_identity G]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← fourierF_eq_fourierCoeff]
  by_cases hw : weight w ≤ m
  · rw [hG w hw]
    ring
  · rw [hh w (Nat.lt_of_not_ge hw), one_mul]

/-- The `n`-input Boolean NOR gate (`main.tex:511, 515`): outputs `true` (`1`) iff all `n` input
bits are `false` (`0`), so its character form is `-1` at `0_n` and `+1` on all `w` with
`wt(w) > 0`. -/
def norBool (n : ℕ) : BooleanFunction n :=
  fun x ↦ decide (x = fun _ ↦ false)

/-- Character form of `norBool n`: `-1` at `0_n`, `+1` everywhere else. -/
theorem charForm_norBool {n : ℕ} (w : BitString n) :
    charForm (norBool n) w = if w = fun _ ↦ false then -1 else 1 := by
  rw [charForm_eq, norBool]
  by_cases hw : w = fun _ ↦ false <;> simp [hw]

/-- 3-fold Forrelation of any Boolean function `G` with the NOR gate equals `1 - 2 ĝ(0_n)²`. -/
theorem forrelation3_norBool {n : ℕ} (G : BooleanFunction n) :
    forrelation ![charForm G, charForm (norBool n), charForm G] =
      1 - 2 * fourierF G (fun _ ↦ false) ^ 2 := by
  rw [forrelation_three_eq_sum_fourierCoeff_sq]
  have hterm : ∀ w : BitString n,
      charForm (norBool n) w * fourierCoeff (charForm G) (supportEquiv w) ^ 2 =
        fourierF G w ^ 2 -
          if w = fun _ ↦ false then 2 * fourierF G w ^ 2 else 0 := by
    intro w
    rw [charForm_norBool, ← fourierF_eq_fourierCoeff]
    by_cases hw : w = fun _ ↦ false
    · simp [hw]
      ring
    · simp [hw]
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_sub_distrib, parseval_identity,
    Finset.sum_ite_eq']
  simp

/-- One iteration of the 3-fold Forrelation SAC circuit (Section 5.3, Figure 4
`\label{forrel_algo}`, `main.tex:499-517`): uses two derivative oracles `U_{f'_{e_i}}` (each
requiring `2` calls to `U_F` and `2` `X` gates) and one `n`-input NOR oracle `U_h`, separated by
four `H_n` layers. -/
noncomputable def forrelationCircuit {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    Circuit (n + 1) :=
  [notGate (Fin.last n), hadamardGate (Fin.last n)] ++
    hadamardInputLayer n ++
    derivOracleCircuit F i ++
    hadamardInputLayer n ++
    [bitOracle (norBool n)] ++
    hadamardInputLayer n ++
    derivOracleCircuit F i ++
    hadamardInputLayer n

/-- Time complexity of one iteration of the Forrelation algorithm (Section 6.3, `main.tex:583`):
`5` oracle calls (`2 + 1 + 2`) and `4n + 6` non-oracle gates. -/
def forrelationTimeComplexity (n : ℕ) : TimeComplexity :=
  ⟨5, 4 * n + 6⟩

/-- Oracle call count of one iteration of the Forrelation algorithm is `5`. -/
@[simp] theorem forrelationTimeComplexity_oracleCalls (n : ℕ) :
    (forrelationTimeComplexity n).oracleCalls = 5 := by
  rfl

/-- Non-oracle gate count of one iteration of the Forrelation algorithm is `4n + 6`. -/
@[simp] theorem forrelationTimeComplexity_gateCount (n : ℕ) :
    (forrelationTimeComplexity n).gateCount = 4 * n + 6 := by
  rfl

/-- Total gate list length of `forrelationCircuit F i` equals `5 + (4n + 6)`. -/
theorem forrelationCircuit_length {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    (forrelationCircuit F i).length =
      (forrelationTimeComplexity n).oracleCalls + (forrelationTimeComplexity n).gateCount := by
  simp [forrelationCircuit, derivOracleCircuit, forrelationTimeComplexity]
  omega

/-- Exact final state of `forrelationCircuit F i`, showing its `|0_n⟩|-⟩` amplitude equals the
3-fold Forrelation `Φ_{f'_{e_i}, h, f'_{e_i}} = 1 - 2 f̂'_{e_i}(0_n)²`. -/
theorem forrelationCircuit_run_eq {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    ∃ c : BitString n → ℂ,
      (forrelationCircuit F i).run (fun _ ↦ false) =
        ∑ w : BitString n, c w • ketMinus w ∧
      c (fun _ ↦ false) =
        ((1 - 2 * fourierF (derivBool F (unitVec i)) (fun _ ↦ false) ^ 2 : ℝ) : ℂ) := by
  set G := derivBool F (unitVec i)
  -- The first half is literally `directCircuit F i`, which yields `∑ w, f̂_G(w) |w⟩|-⟩`.
  have hprefix : forrelationCircuit F i =
      directCircuit F i ++
        [bitOracle (norBool n)] ++
        hadamardInputLayer n ++
        derivOracleCircuit F i ++
        hadamardInputLayer n := by
    simp [forrelationCircuit, directCircuit, List.append_assoc]
  rw [Circuit.run, hprefix]
  simp only [List.append_assoc, Circuit.eval_append]
  have hdir : (directCircuit F i).eval (ket (fun _ ↦ false)) =
      ∑ w : BitString n, (fourierF G w : ℂ) • ketMinus w :=
    directCircuit_run_eq F i
  rw [hdir]
  -- Apply `U_h` (`bitOracle (norBool n)`):
  have hU1 : (bitOracle (norBool n)).eval (∑ w : BitString n, (fourierF G w : ℂ) • ketMinus w) =
      ∑ w : BitString n, ((charForm (norBool n) w : ℂ) * (fourierF G w : ℂ)) • ketMinus w := by
    simp only [map_sum, map_smul, bitOracle_phase_kickback, smul_smul, mul_comm]
  rw [Circuit.eval_cons, Circuit.eval_nil, hU1]
  -- Apply `H_n`, then `U_G`, then `H_n`:
  rw [hadamardInputLayer_eval_sum_ketMinus]
  have hUG : (derivOracleCircuit F i).eval
      (∑ y : BitString n,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
          ∑ w : BitString n, ((charForm (norBool n) w : ℂ) * (fourierF G w : ℂ)) *
            (-1 : ℂ) ^ (w ⬝ᵥ y).toNat) • ketMinus y) =
      ∑ y : BitString n,
        (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
          ∑ w : BitString n, ((charForm (norBool n) w : ℂ) * (fourierF G w : ℂ)) *
            (-1 : ℂ) ^ (w ⬝ᵥ y).toNat) * (charForm G y : ℂ)) • ketMinus y := by
    simp only [map_sum, map_smul, derivOracleCircuit_phase_kickback, smul_smul, mul_comm, G]
  rw [hUG, hadamardInputLayer_eval_sum_ketMinus]
  refine ⟨_, rfl, ?_⟩
  -- Evaluate the `z = 0_n` amplitude.
  have hdot0 : ∀ y : BitString n, y ⬝ᵥ (fun _ : Fin n ↦ false) = false := fun y ↦ by
    simp [dotProduct, Bool.mul_eq_and]
  have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n =
      ((2 : ℂ)⁻¹) ^ n :=
    inv_sqrt_two_pow_mul_self n
  simp only [hdot0, Bool.toNat_false, pow_zero, mul_one]
  -- Swap sums over `y` and `w` to recover `∑ w, h(w) f̂_G(w)²`.
  have hcalc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
      ∑ y : BitString n,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
          (∑ w : BitString n, (charForm (norBool n) w : ℂ) * (fourierF G w : ℂ) *
            (-1 : ℂ) ^ (w ⬝ᵥ y).toNat) * (charForm G y : ℂ) =
      ∑ w : BitString n, (charForm (norBool n) w : ℂ) * (fourierF G w : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    have hterm : ∀ y : BitString n,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
            (∑ w : BitString n, (charForm (norBool n) w : ℂ) * (fourierF G w : ℂ) *
              (-1 : ℂ) ^ (w ⬝ᵥ y).toNat) * (charForm G y : ℂ)) =
        ∑ w : BitString n,
          (charForm (norBool n) w : ℂ) * (fourierF G w : ℂ) *
            (((2 : ℂ)⁻¹) ^ n * ((charForm G y : ℂ) * (-1 : ℂ) ^ (w ⬝ᵥ y).toNat)) := by
      intro y
      rw [← mul_assoc, ← mul_assoc, hpow, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hfc : ((2 : ℂ)⁻¹) ^ n * ∑ y : BitString n, (charForm G y : ℂ) * (-1 : ℂ) ^ (w ⬝ᵥ y).toNat =
        (fourierF G w : ℂ) := by
      rw [fourierF_eq_sum]
      push_cast
      rfl
    rw [hfc]
    ring
  rw [hcalc]
  have hforr := forrelation3_norBool G
  rw [forrelation_three_eq_sum_fourierCoeff_sq] at hforr
  have hforrC := congrArg (fun r : ℝ ↦ (r : ℂ)) hforr
  push_cast at hforrC
  simpa [fourierF_eq_fourierCoeff] using hforrC

/-- Probability of measuring `0_n` on the input register in `forrelationCircuit F i`. -/
noncomputable def forrelationZeroProb {n : ℕ} (F : BooleanFunction n) (i : Fin n) : ℝ :=
  measureProb ((forrelationCircuit F i).run (fun _ ↦ false)) (inputZeroEvent n)

/-- Exact zero-outcome probability of `forrelationCircuit F i`:
`Pr[input = 0_n] = (1 - 2 f̂'_{e_i}(0_n)²)²`. -/
theorem forrelationZeroProb_eq {n : ℕ} (F : BooleanFunction n) (i : Fin n) :
    forrelationZeroProb F i =
      (1 - 2 * fourierF (derivBool F (unitVec i)) (fun _ ↦ false) ^ 2) ^ 2 := by
  obtain ⟨c, hrun, hc0⟩ := forrelationCircuit_run_eq F i
  rw [forrelationZeroProb, hrun, measureProb_sum_ketMinus_inputZeroEvent, hc0,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Correctness of the Forrelation SAC algorithm (Section 5.3, Figure 4 caption,
`main.tex:511, 515-517`): if `F` satisfies SAC, every iteration `i : Fin n` yields measurement
outcome `0_n` with probability `1`. -/
theorem forrelationZeroProb_eq_one_of_sac {n : ℕ} {F : BooleanFunction n}
    (hF : SatisfiesSAC F) (i : Fin n) :
    forrelationZeroProb F i = 1 := by
  have hauto : autocorr F (unitVec i) = 0 :=
    (satisfiesSAC_iff_autocorr_unitVec_eq_zero F).mp hF i
  rw [forrelationZeroProb_eq, fourierF_derivBool_zero, hauto]
  norm_num

end Papers.arxiv_2211_15356
