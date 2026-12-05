module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunok Bae, Soojoon Lee, "Recursive QAOA
   outperforms the original QAOA for the MAX-CUT problem on complete graphs", arXiv:2211.15832,
   https://arxiv.org/abs/2211.15832, DOI: https://doi.org/10.1007/s11128-024-04286-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15832.Defs
public import Papers.arxiv_2211_15832.QAOABound

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Level-1 QAOA Expectation Formulas on Clique-Supported Ising Hamiltonians

This module proves from first principles (under standard Lean axioms) the exact analytical
formulas for level-1 QAOA correlations `M_{ij} = ⟨ψ_1(γ, β)| Z_i Z_j |ψ_1(γ, β)⟩` and
expectations `F_1(γ, β) = ⟨ψ_1(γ, β)| H |ψ_1(γ, β)⟩` on any clique-supported Ising Hamiltonian
`IsingHamiltonian.cliqueOn A offset` (complete graph on `A ⊆ V` plus isolated vertices `V \ A`),
recovering the Wang–Hadfield–Jiang–Rieffel [WHJR18] closed-form formula used in Section 4 of
Eunok Bae and Soojoon Lee (`arXiv:2211.15832`, `main.tex:207-218`, `main.tex:285-302`):

- Single-site Pauli algebra and explicit matrix exponentials for `phaseUnitary` (via
  `Matrix.exp_diagonal`) and `mixerUnitary` (via single-qubit Hadamard conjugation
  `H_i Z_i H_i = X_i` and `Matrix.exp_conj`).
- Exact Heisenberg-picture conjugation `U_Bᴴ (Z_i Z_j) U_B` into four Pauli strings.
- Exact correlation formula `qaoa1EdgeCorr_cliqueOn_mem`: for distinct `i, j ∈ A`,
  `M_{ij}(γ, β) = -sin(4β) sin(γ) cos^{|A|-2}(γ) + (1/2) sin²(2β) (1 - cos^{|A|-2}(2γ))`,
  and `qaoa1EdgeCorr_cliqueOn_not_mem`: `M_{ij}(γ, β) = 0` whenever `i ∉ A` or `j ∉ A`.
- Exact expectation formula `qaoa1Expect_cliqueOn`, existence of QAOA₁ maximizers on `cliqueOn A`,
  and strict negativity `M_{ij}(γ*, β*) < 0` at every maximizer when `|A| = 2m ≥ 2`.
-/

public section

namespace Papers.arxiv_2211_15832

open Matrix Finset Cslib.BitString Cslib.Quantum
open scoped Matrix InnerProductSpace

section PauliAndUnitary

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exp_neg_I_smul_pauliZSite (i : V) (β : ℝ) :
    NormedSpace.exp ((-Complex.I * (β : ℂ)) • pauliZSite i) =
      Complex.cos β • (1 : Matrix (V → Bool) (V → Bool) ℂ) -
        (Complex.I * Complex.sin β) • pauliZSite i := by
  rw [pauliZSite_eq_diagonal i, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  ext b c
  simp only [Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Pi.coe_exp, Pi.smul_apply]
  split_ifs with h
  · subst h
    rw [← Complex.exp_eq_exp_ℂ]
    cases hb : b i
    · simp only [signVal_false, Complex.ofReal_one, mul_one]
      have he : -Complex.I * (β : ℂ) = (-(β : ℂ)) * Complex.I := by ring
      rw [he, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    · simp only [signVal_true, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one]
      have he : -(-Complex.I * (β : ℂ)) = (β : ℂ) * Complex.I := by ring
      rw [he, Complex.exp_mul_I]
      ring
  · simp

private lemma exp_neg_I_smul_pauliXSite (i : V) (β : ℝ) :
    NormedSpace.exp ((-Complex.I * (β : ℂ)) • pauliXSite i) =
      Complex.cos β • (1 : Matrix (V → Bool) (V → Bool) ℂ) -
        (Complex.I * Complex.sin β) • pauliXSite i := by
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let H : Matrix (V → Bool) (V → Bool) ℂ := c • (pauliXSite i + pauliZSite i)
  have hc2 : c * c = (2 : ℂ)⁻¹ := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    rfl
  have hH2 : H * H = 1 := by
    dsimp only [H]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, mul_add, add_mul, add_mul,
      pauliXSite_mul_self, pauliZSite_mul_self, pauliZSite_mul_pauliXSite_self]
    have hsum : (1 : Matrix (V → Bool) (V → Bool) ℂ) + -(pauliXSite i * pauliZSite i) +
        (pauliXSite i * pauliZSite i + 1) = (2 : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) := by
      ext b d; simp; ring
    rw [hsum, smul_smul]
    norm_num
  have hHunit : IsUnit H := ⟨⟨H, H, hH2, hH2⟩, rfl⟩
  have hHinv : H⁻¹ = H := Matrix.inv_eq_right_inv hH2
  have hconjZ : H * pauliZSite i * H = pauliXSite i := by
    dsimp only [H]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2]
    rw [add_mul, mul_add, add_mul, add_mul, pauliZSite_mul_self, Matrix.one_mul, Matrix.mul_assoc,
      pauliZSite_mul_pauliXSite_self, Matrix.mul_neg, ← Matrix.mul_assoc, pauliXSite_mul_self,
      Matrix.one_mul, Matrix.mul_assoc, pauliZSite_mul_self, Matrix.mul_one]
    have hsum : -(pauliZSite i) + pauliXSite i + (pauliXSite i + pauliZSite i) =
        (2 : ℂ) • pauliXSite i := by
      ext b d; simp; ring
    rw [hsum, smul_smul]
    norm_num
  have harg : (-Complex.I * (β : ℂ)) • pauliXSite i =
      H * ((-Complex.I * (β : ℂ)) • pauliZSite i) * H⁻¹ := by
    rw [hHinv, Matrix.mul_smul H, Matrix.smul_mul (-Complex.I * (β : ℂ)), hconjZ]
  rw [harg, Matrix.exp_conj H _ hHunit, hHinv, exp_neg_I_smul_pauliZSite, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul H (Complex.cos β), Matrix.smul_mul (Complex.cos β),
    Matrix.mul_smul H (Complex.I * Complex.sin β), Matrix.smul_mul (Complex.I * Complex.sin β),
    Matrix.mul_one, hH2, hconjZ]

private lemma exp_neg_I_smul_pauliXSite_conjTranspose (i : V) (β : ℝ) :
    (NormedSpace.exp ((-Complex.I * (β : ℂ)) • pauliXSite i))ᴴ =
      NormedSpace.exp ((-Complex.I * ((-β : ℝ) : ℂ)) • pauliXSite i) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
    (pauliXSite_isHermitian i).eq]
  congr 1
  simp [Complex.conj_ofReal]

private lemma commute_pauliZSite_exp_sum_erase (i : V) (β : ℝ) :
    Commute (pauliZSite i)
      (NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ v ∈ Finset.univ.erase i, pauliXSite v)) := by
  have hcomm : Commute (pauliZSite i)
      ((-Complex.I * (β : ℂ)) • ∑ v ∈ Finset.univ.erase i, pauliXSite v) := by
    rw [Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact pauliZSite_mul_pauliXSite_of_ne (Finset.mem_erase.mp hv).1.symm
  exact hcomm.exp_right

/-- Heisenberg-picture conjugation of `Z_i` by `U_B(β)`:
`U_B(β)ᴴ Z_i U_B(β) = cos(2β) Z_i + i sin(2β) X_i Z_i`. -/
theorem mixerUnitary_conj_pauliZSite (i : V) (β : ℝ) :
    (mixerUnitary V β)ᴴ * pauliZSite i * mixerUnitary V β =
      Complex.cos (2 * β) • pauliZSite i +
        (Complex.I * Complex.sin (2 * β)) • (pauliXSite i * pauliZSite i) := by
  let Ui := NormedSpace.exp ((-Complex.I * (β : ℂ)) • pauliXSite i)
  let Urest := NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ v ∈ Finset.univ.erase i, pauliXSite v)
  have hsplit : mixerUnitary V β = Ui * Urest := mixerUnitary_split i β
  have hrest_unit : Urestᴴ * Urest = 1 := by
    dsimp only [Urest]
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hherm : ∑ v ∈ Finset.univ.erase i, (pauliXSite v)ᴴ =
        ∑ v ∈ Finset.univ.erase i, pauliXSite v :=
      Finset.sum_congr rfl fun v _ ↦ (pauliXSite_isHermitian v).eq
    rw [hherm, ← Matrix.exp_add_of_commute]
    · rw [← add_smul]
      have h0 : star (-Complex.I * (β : ℂ)) + (-Complex.I * (β : ℂ)) = 0 := by
        simp [Complex.conj_ofReal]
      rw [h0, zero_smul, NormedSpace.exp_zero]
    · exact ((Commute.refl _).smul_left _).smul_right _
  have hcommZ : Commute (pauliZSite i) Urest := commute_pauliZSite_exp_sum_erase i β
  have hcommZ' : Commute Urestᴴ (pauliZSite i) := by
    have h := congrArg Matrix.conjTranspose hcommZ.eq
    simpa [Commute, SemiconjBy, Matrix.conjTranspose_mul, (pauliZSite_isHermitian i).eq] using h
  have hcommU : Commute Urestᴴ Uiᴴ := by
    have hc : Commute Ui Urest := by
      have hbase : Commute ((-Complex.I * (β : ℂ)) • pauliXSite i)
          ((-Complex.I * (β : ℂ)) • ∑ v ∈ Finset.univ.erase i, pauliXSite v) := by
        rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul, smul_smul]
        congr 1
        rw [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_congr rfl fun v _ ↦ pauliXSite_comm i v
      exact hbase.exp
    have h := congrArg Matrix.conjTranspose hc.eq
    simpa [Commute, SemiconjBy, Matrix.conjTranspose_mul] using h
  have hred : (mixerUnitary V β)ᴴ * pauliZSite i * mixerUnitary V β = Uiᴴ * pauliZSite i * Ui := by
    rw [hsplit, Matrix.conjTranspose_mul]
    calc Urestᴴ * Uiᴴ * pauliZSite i * (Ui * Urest)
        = Uiᴴ * Urestᴴ * pauliZSite i * (Ui * Urest) := by rw [hcommU.eq]
      _ = Uiᴴ * (pauliZSite i * Urestᴴ) * (Ui * Urest) := by
          rw [Matrix.mul_assoc Uiᴴ, hcommZ'.eq, ← Matrix.mul_assoc Uiᴴ]
      _ = Uiᴴ * pauliZSite i * (Urestᴴ * Ui) * Urest := by simp only [Matrix.mul_assoc]
      _ = Uiᴴ * pauliZSite i * (Ui * Urestᴴ) * Urest := by
          have h1 : Commute Urestᴴ Ui := by
            have hbase : Commute ((-Complex.I * (β : ℂ)) • ∑ v ∈ Finset.univ.erase i, pauliXSite v)
                ((-Complex.I * (β : ℂ)) • pauliXSite i) := by
              rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
                Matrix.smul_mul, smul_smul, smul_smul]
              congr 1
              rw [Matrix.sum_mul, Matrix.mul_sum]
              exact Finset.sum_congr rfl fun v _ ↦ pauliXSite_comm v i
            have := hbase.exp_right
            have hc1 : Commute Urestᴴ Ui := by
              dsimp only [Urest, Ui]
              rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
              have hherm : ∑ v ∈ Finset.univ.erase i, (pauliXSite v)ᴴ =
                  ∑ v ∈ Finset.univ.erase i, pauliXSite v :=
                Finset.sum_congr rfl fun v _ ↦ (pauliXSite_isHermitian v).eq
              rw [hherm]
              have hbase2 : Commute (star (-Complex.I * (β : ℂ)) •
                  ∑ v ∈ Finset.univ.erase i, pauliXSite v)
                  ((-Complex.I * (β : ℂ)) • pauliXSite i) := by
                rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
                  Matrix.smul_mul, smul_smul, smul_smul, mul_comm (star _)]
                congr 1
                rw [Matrix.sum_mul, Matrix.mul_sum]
                exact Finset.sum_congr rfl fun v _ ↦ pauliXSite_comm v i
              exact hbase2.exp
            exact hc1
          rw [h1.eq]
      _ = Uiᴴ * pauliZSite i * Ui * (Urestᴴ * Urest) := by simp only [Matrix.mul_assoc]
      _ = Uiᴴ * pauliZSite i * Ui := by rw [hrest_unit, Matrix.mul_one]
  rw [hred]
  dsimp only [Ui]
  rw [exp_neg_I_smul_pauliXSite_conjTranspose, exp_neg_I_smul_pauliXSite,
    exp_neg_I_smul_pauliXSite]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, mul_neg, neg_smul,
    sub_neg_eq_add]
  rw [add_mul, mul_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc (pauliXSite i), pauliZSite_mul_pauliXSite_self,
    Matrix.mul_neg, ← Matrix.mul_assoc, pauliXSite_mul_self, Matrix.one_mul]
  have hcos : Complex.cos (2 * (β : ℂ)) = Complex.cos β * Complex.cos β -
      Complex.sin β * Complex.sin β := by
    rw [Complex.cos_two_mul, sq]
    have hpyth := Complex.sin_sq_add_cos_sq (β : ℂ)
    rw [sq, sq] at hpyth
    linear_combination hpyth
  have hsin : Complex.sin (2 * (β : ℂ)) = 2 * Complex.sin β * Complex.cos β :=
    Complex.sin_two_mul (β : ℂ)
  ext b c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul]
  rw [hcos, hsin]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (Complex.sin β * Complex.sin β * pauliZSite i b c) * hI2

/-- Heisenberg-picture conjugation of `Z_i Z_j` (`i ≠ j`) by `U_B(β)`, expressed in terms of
`Cslib.Quantum.pauliString`. -/
theorem mixerUnitary_conj_pauliZSite_mul {i j : V} (hij : i ≠ j) (β : ℝ) :
    (mixerUnitary V β)ᴴ * (pauliZSite i * pauliZSite j) * mixerUnitary V β =
      (Complex.cos (2 * β) ^ 2) • pauliString 0 (Pi.single i true + Pi.single j true) +
      (Complex.I * Complex.sin (2 * β) * Complex.cos (2 * β)) •
        (pauliString (Pi.single i true) (Pi.single i true + Pi.single j true) +
         pauliString (Pi.single j true) (Pi.single i true + Pi.single j true)) -
      (Complex.sin (2 * β) ^ 2) •
        pauliString (Pi.single i true + Pi.single j true) (Pi.single i true +
          Pi.single j true) := by
  have hsplit : (mixerUnitary V β)ᴴ * (pauliZSite i * pauliZSite j) * mixerUnitary V β =
      ((mixerUnitary V β)ᴴ * pauliZSite i * mixerUnitary V β) *
      ((mixerUnitary V β)ᴴ * pauliZSite j * mixerUnitary V β) := by
    calc (mixerUnitary V β)ᴴ * (pauliZSite i * pauliZSite j) * mixerUnitary V β
        = (mixerUnitary V β)ᴴ * pauliZSite i * 1 * pauliZSite j * mixerUnitary V β := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (mixerUnitary V β)ᴴ * pauliZSite i * (mixerUnitary V β * (mixerUnitary V β)ᴴ) *
            pauliZSite j * mixerUnitary V β := by rw [mixerUnitary_mul_conjTranspose]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hsplit, mixerUnitary_conj_pauliZSite i β, mixerUnitary_conj_pauliZSite j β]
  have hZZ : pauliZSite i * pauliZSite j = pauliString 0 (Pi.single i true + Pi.single j true) :=
    pauliZSite_mul_eq_pauliString i j
  have hXiZZ : pauliXSite i * pauliZSite i * pauliZSite j =
      pauliString (Pi.single i true) (Pi.single i true + Pi.single j true) :=
    pauliXSite_mul_pauliZSite_mul_eq_pauliString i j
  have hZiXjZj : pauliZSite i * (pauliXSite j * pauliZSite j) =
      pauliString (Pi.single j true) (Pi.single i true + Pi.single j true) := by
    rw [← Matrix.mul_assoc, pauliZSite_mul_pauliXSite_of_ne hij, Matrix.mul_assoc,
      pauliZSite_comm i j, ← Matrix.mul_assoc, pauliXSite_mul_pauliZSite_mul_eq_pauliString j i,
      add_comm (Pi.single j true : V → Bool)]
  have hXiZiXjZj : (pauliXSite i * pauliZSite i) * (pauliXSite j * pauliZSite j) =
      pauliString (Pi.single i true + Pi.single j true) (Pi.single i true + Pi.single j true) := by
    calc (pauliXSite i * pauliZSite i) * (pauliXSite j * pauliZSite j)
        = pauliXSite i * (pauliZSite i * pauliXSite j) * pauliZSite j := by
          simp only [Matrix.mul_assoc]
      _ = pauliXSite i * (pauliXSite j * pauliZSite i) * pauliZSite j := by
          rw [pauliZSite_mul_pauliXSite_of_ne hij]
      _ = (pauliXSite i * pauliXSite j) * (pauliZSite i * pauliZSite j) := by
          simp only [Matrix.mul_assoc]
      _ = pauliString (Pi.single i true + Pi.single j true)
            (Pi.single i true + Pi.single j true) :=
          pauliXSite_mul_pauliXSite_mul_pauliZSite_eq_pauliString i j
  rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, smul_smul, smul_smul, hZZ, hXiZZ, hZiXjZj, hXiZiXjZj]
  ext b c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination
    (Complex.sin (2 * β) * Complex.sin (2 * β) *
      pauliString (Pi.single i true + Pi.single j true)
        (Pi.single i true + Pi.single j true) b c) * hI2

/-! ### Inner Product Reduction to Boolean-Cube Sums -/

private lemma inner_toEuclideanCLM_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ,
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ψ)⟫_ℂ =
    ⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Aᴴ * M * A) ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : ∀ x : ι, (∑ j : ι, M x j * ∑ k : ι, A j k * ψ.ofLp k) *
      star (∑ l : ι, A x l * ψ.ofLp l) =
      ∑ l : ι, ∑ j : ι, ∑ k : ι,
        star (A x l) * M x j * A j k * ψ.ofLp k * star (ψ.ofLp l) := by
    intro x
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [star_mul', Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have h2 : ∀ l : ι, (∑ k : ι, (∑ j : ι, (∑ x : ι, star (A x l) * M x j) * A j k) * ψ.ofLp k) *
      star (ψ.ofLp l) =
      ∑ x : ι, ∑ j : ι, ∑ k : ι,
        star (A x l) * M x j * A j k * ψ.ofLp k * star (ψ.ofLp l) := by
    intro l
    rw [Finset.sum_mul]
    have hinner : ∀ k : ι,
        (∑ j : ι, (∑ x : ι, star (A x l) * M x j) * A j k) * ψ.ofLp k * star (ψ.ofLp l) =
        ∑ x : ι, ∑ j : ι, star (A x l) * M x j * A j k * ψ.ofLp k * star (ψ.ofLp l) := by
      intro k
      rw [Finset.sum_mul, Finset.sum_mul]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
    trans ∑ k : ι, ∑ x : ι, ∑ j : ι, star (A x l) * M x j * A j k * ψ.ofLp k * star (ψ.ofLp l)
    · exact Finset.sum_congr rfl fun k _ ↦ hinner k
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
  calc ∑ x : ι, (∑ j : ι, M x j * ∑ k : ι, A j k * ψ.ofLp k) * star (∑ l : ι, A x l * ψ.ofLp l)
      = ∑ x : ι, ∑ l : ι, ∑ j : ι, ∑ k : ι,
          star (A x l) * M x j * A j k * ψ.ofLp k * star (ψ.ofLp l) :=
        Finset.sum_congr rfl fun x _ ↦ h1 x
    _ = ∑ l : ι, ∑ x : ι, ∑ j : ι, ∑ k : ι,
          star (A x l) * M x j * A j k * ψ.ofLp k * star (ψ.ofLp l) := Finset.sum_comm
    _ = ∑ l : ι, (∑ k : ι, (∑ j : ι, (∑ x : ι, star (A x l) * M x j) * A j k) * ψ.ofLp k) *
          star (ψ.ofLp l) :=
        Finset.sum_congr rfl fun l _ ↦ (h2 l).symm

private lemma inner_phaseUnitary_ketPlus_pauliString (H : IsingHamiltonian V) (γ : ℝ)
    (a c : V → Bool) :
    let φ := Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ) (phaseUnitary H γ) (ketPlus V)
    ⟪φ, Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ) (pauliString a c) φ⟫_ℂ =
      (((2 ^ Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ y : V → Bool,
          Complex.exp (Complex.I * (γ : ℂ) *
            ((H.classicalEnergy y - H.classicalEnergy (y + a) : ℝ) : ℂ)) *
          (signVal (c ⬝ᵥ (y + a)) : ℂ) := by
  intro φ
  have hφ : ∀ y : V → Bool, φ.ofLp y =
      Complex.exp (-Complex.I * (γ : ℂ) * (H.classicalEnergy y : ℂ)) *
        (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ) := by
    intro y
    simp only [φ, Matrix.ofLp_toEuclideanCLM, phaseUnitary_eq_diagonal, Matrix.mulVec_diagonal,
      ketPlus_ofLp]
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [dotProduct, Finset.sum_eq_single (y + a)]
  · simp only [pauliString_apply, ↓reduceIte, hφ (y + a), hφ y]
    have hstar : (starRingEnd ℂ) (Complex.exp (-Complex.I * (γ : ℂ) * (H.classicalEnergy y : ℂ)) *
        (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (γ : ℂ) * (H.classicalEnergy y : ℂ)) *
        (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [Complex.conj_ofReal]
    rw [hstar]
    have hnorm2 : (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ) =
        (((2 ^ Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card V)]
    have hexp : Complex.exp (-Complex.I * (γ : ℂ) * (H.classicalEnergy (y + a) : ℂ)) *
        Complex.exp (Complex.I * (γ : ℂ) * (H.classicalEnergy y : ℂ)) =
        Complex.exp (Complex.I * (γ : ℂ) *
          ((H.classicalEnergy y - H.classicalEnergy (y + a) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (signVal (c ⬝ᵥ (y + a)) : ℂ) *
          (Complex.exp (-Complex.I * (γ : ℂ) * (H.classicalEnergy (y + a) : ℂ)) *
            (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (γ : ℂ) * (H.classicalEnergy y : ℂ)) *
            (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ))
        = ((((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * (γ : ℂ) * (H.classicalEnergy (y + a) : ℂ)) *
            Complex.exp (Complex.I * (γ : ℂ) * (H.classicalEnergy y : ℂ))) *
          (signVal (c ⬝ᵥ (y + a)) : ℂ) := by ring
      _ = _ := by rw [hnorm2, hexp]; ring
  · intro z _ hz
    simp [pauliString_apply, hz]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-! ### Clique-Supported Energy Differences and Exact Correlation Evaluation -/

omit [Fintype V] in
private lemma add_single_apply (y : V → Bool) (i v : V) :
    (y + (Pi.single i true : V → Bool)) v = if v = i then !y i else y v := by
  by_cases hv : v = i
  · subst hv
    simp only [Pi.add_apply, Pi.single_eq_same, ↓reduceIte]
    cases y v <;> rfl
  · simp [Pi.add_apply, hv]

private lemma dotProduct_pair_apply {i j : V} (_hij : i ≠ j) (z : V → Bool) :
    (Pi.single i true + Pi.single j true : V → Bool) ⬝ᵥ z = xor (z i) (z j) := by
  rw [add_dotProduct]
  have h1 : (Pi.single i true : V → Bool) ⬝ᵥ z = z i := by
    rw [dotProduct, Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same]
      cases z i <;> rfl
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : (Pi.single j true : V → Bool) ⬝ᵥ z = z j := by
    rw [dotProduct, Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]
      cases z j <;> rfl
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [h1, h2]
  rfl

private lemma classicalEnergy_cliqueOn_add_single_not_mem (A : Finset V) (offset : ℝ)
    {k : V} (hk : k ∉ A) (y : V → Bool) :
    (IsingHamiltonian.cliqueOn A offset).classicalEnergy (y + Pi.single k true) =
      (IsingHamiltonian.cliqueOn A offset).classicalEnergy y := by
  rw [classicalEnergy_cliqueOn_eq, classicalEnergy_cliqueOn_eq]
  congr 2
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  have huk : u ≠ k := fun h ↦ hk (h ▸ hu)
  have hvk : v ≠ k := fun h ↦ hk (h ▸ (Finset.mem_erase.mp hv).2)
  simp [huk, hvk]

private lemma sum_pauliString_eq_zero_of_isolated (A : Finset V) (offset : ℝ) (γ : ℝ)
    {i j : V} (hij : i ≠ j) (a : V → Bool) (hnot : i ∉ A ∨ j ∉ A) :
    ∑ y : V → Bool,
      Complex.exp (Complex.I * (γ : ℂ) *
        (((IsingHamiltonian.cliqueOn A offset).classicalEnergy y -
          (IsingHamiltonian.cliqueOn A offset).classicalEnergy (y + a) : ℝ) : ℂ)) *
      (signVal ((Pi.single i true + Pi.single j true) ⬝ᵥ (y + a)) : ℂ) = 0 := by
  have helper : ∀ (k : V), k ∉ A →
      (Pi.single i true + Pi.single j true : V → Bool) k = true →
      ∑ y : V → Bool,
        Complex.exp (Complex.I * (γ : ℂ) *
          (((IsingHamiltonian.cliqueOn A offset).classicalEnergy y -
            (IsingHamiltonian.cliqueOn A offset).classicalEnergy (y + a) : ℝ) : ℂ)) *
        (signVal ((Pi.single i true + Pi.single j true) ⬝ᵥ (y + a)) : ℂ) = 0 := by
    intro k hk hck
    set F : (V → Bool) → ℂ := fun y ↦
      Complex.exp (Complex.I * (γ : ℂ) *
        (((IsingHamiltonian.cliqueOn A offset).classicalEnergy y -
          (IsingHamiltonian.cliqueOn A offset).classicalEnergy (y + a) : ℝ) : ℂ)) *
      (signVal ((Pi.single i true + Pi.single j true) ⬝ᵥ (y + a)) : ℂ)
    have hflip : ∀ y : V → Bool, F (y + Pi.single k true) = -F y := by
      intro y
      dsimp only [F]
      have hE1 := classicalEnergy_cliqueOn_add_single_not_mem A offset hk y
      have hE2 : (IsingHamiltonian.cliqueOn A offset).classicalEnergy (y + Pi.single k true + a) =
          (IsingHamiltonian.cliqueOn A offset).classicalEnergy (y + a) := by
        rw [add_right_comm]
        exact classicalEnergy_cliqueOn_add_single_not_mem A offset hk (y + a)
      rw [hE1, hE2]
      have hdot : (Pi.single i true + Pi.single j true : V → Bool) ⬝ᵥ
          (y + Pi.single k true + a) =
          xor ((Pi.single i true + Pi.single j true : V → Bool) ⬝ᵥ (y + a)) true := by
        rw [add_right_comm, dotProduct_add]
        have hkdot : (Pi.single i true + Pi.single j true : V → Bool) ⬝ᵥ
            (Pi.single k true : V → Bool) = true := by
          rw [dotProduct, Finset.sum_eq_single k]
          · simp only [Pi.single_eq_same, hck]
            rfl
          · intro v _ hvk; simp [Pi.single_eq_of_ne hvk]
          · intro hm; exact absurd (Finset.mem_univ k) hm
        rw [hkdot]
        rfl
      rw [hdot, signVal_xor, signVal_true]
      push_cast
      ring
    let e : (V → Bool) ≃ (V → Bool) := Equiv.addRight (Pi.single k true)
    have hsum : ∑ y : V → Bool, F y = ∑ y : V → Bool, F (e y) := (e.sum_comp F).symm
    have hneg : ∑ y : V → Bool, F (e y) = -∑ y : V → Bool, F y := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ hflip y
    have h2 : (2 : ℂ) * ∑ y : V → Bool, F y = 0 := by
      linear_combination hsum + hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rcases hnot with hi | hj
  · exact helper i hi (by simp [Pi.single_eq_of_ne hij])
  · exact helper j hj (by simp [Pi.single_eq_of_ne hij.symm])

private lemma sum_pauliString_zero_eq_zero {i j : V} (hij : i ≠ j) :
    ∑ y : V → Bool,
      (signVal ((Pi.single i true + Pi.single j true) ⬝ᵥ y) : ℂ) = 0 := by
  have h := sum_pauliString_eq_zero_of_isolated (∅ : Finset V) 0 0 hij 0 (Or.inl (by simp))
  simpa using h

private lemma classicalEnergy_cliqueOn_sub_single {A : Finset V} (offset : ℝ)
    {i : V} (hi : i ∈ A) (y : V → Bool) :
    (IsingHamiltonian.cliqueOn A offset).classicalEnergy y -
      (IsingHamiltonian.cliqueOn A offset).classicalEnergy (y + Pi.single i true) =
      -∑ v ∈ A.erase i, signVal (y i) * signVal (y v) := by
  rw [classicalEnergy_cliqueOn_eq, classicalEnergy_cliqueOn_eq]
  have hdiff : ∀ u ∈ A,
      (∑ v ∈ A.erase u, signVal (y u) * signVal (y v)) -
      (∑ v ∈ A.erase u, signVal ((y + (Pi.single i true : V → Bool)) u) *
        signVal ((y + (Pi.single i true : V → Bool)) v)) =
      if u = i then 2 * ∑ v ∈ A.erase i, signVal (y i) * signVal (y v)
      else 2 * (signVal (y u) * signVal (y i)) := by
    intro u hu
    by_cases hui : u = i
    · subst hui
      simp only [↓reduceIte, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvi : v ≠ u := (Finset.mem_erase.mp hv).1
      simp only [add_single_apply, ↓reduceIte, hvi, signVal_not]
      ring
    · simp only [hui, ↓reduceIte, ← Finset.sum_sub_distrib]
      have hi_mem : i ∈ A.erase u := Finset.mem_erase.mpr ⟨Ne.symm hui, hi⟩
      rw [Finset.sum_eq_single i]
      · simp only [add_single_apply, hui, ↓reduceIte, signVal_not]
        ring
      · intro v _ hvi
        simp only [add_single_apply, hui, hvi, ↓reduceIte, sub_self]
      · intro hm; exact absurd hi_mem hm
  have hsum : (∑ u ∈ A, ∑ v ∈ A.erase u, signVal (y u) * signVal (y v)) -
      (∑ u ∈ A, ∑ v ∈ A.erase u,
        signVal ((y + (Pi.single i true : V → Bool)) u) *
          signVal ((y + (Pi.single i true : V → Bool)) v)) =
      4 * ∑ v ∈ A.erase i, signVal (y i) * signVal (y v) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hdiff, ← Finset.add_sum_erase _ _ hi]
    simp only [↓reduceIte]
    have hrest : ∑ u ∈ A.erase i,
        (if u = i then 2 * ∑ v ∈ A.erase i, signVal (y i) * signVal (y v)
          else 2 * (signVal (y u) * signVal (y i))) =
        2 * ∑ v ∈ A.erase i, signVal (y i) * signVal (y v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hui : u ≠ i := (Finset.mem_erase.mp hu).1
      simp only [hui, ↓reduceIte]
      ring
    rw [hrest]
    ring
  linarith

private lemma classicalEnergy_cliqueOn_sub_pair {A : Finset V} (offset : ℝ)
    {i j : V} (hij : i ≠ j) (hi : i ∈ A) (hj : j ∈ A) (y : V → Bool) :
    (IsingHamiltonian.cliqueOn A offset).classicalEnergy y -
      (IsingHamiltonian.cliqueOn A offset).classicalEnergy
        (y + (Pi.single i true + Pi.single j true)) =
      -∑ v ∈ (A.erase i).erase j, (signVal (y i) + signVal (y j)) * signVal (y v) := by
  have hy' : y + (Pi.single i true + Pi.single j true) =
      (y + Pi.single i true) + Pi.single j true := (add_assoc _ _ _).symm
  rw [hy']
  have h1 := classicalEnergy_cliqueOn_sub_single offset hi y
  have h2 := classicalEnergy_cliqueOn_sub_single offset hj (y + Pi.single i true)
  have hsub : (IsingHamiltonian.cliqueOn A offset).classicalEnergy y -
      (IsingHamiltonian.cliqueOn A offset).classicalEnergy
        (y + Pi.single i true + Pi.single j true) =
      (-∑ v ∈ A.erase i, signVal (y i) * signVal (y v)) +
      (-∑ v ∈ A.erase j,
        signVal ((y + (Pi.single i true : V → Bool)) j) *
          signVal ((y + (Pi.single i true : V → Bool)) v)) := by
    linarith
  rw [hsub]
  have hj_mem : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hi_mem : i ∈ A.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
  rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hi_mem]
  have hcomm_erase : (A.erase j).erase i = (A.erase i).erase j := Finset.erase_right_comm
  rw [hcomm_erase]
  have hterm : signVal ((y + (Pi.single i true : V → Bool)) j) *
      signVal ((y + (Pi.single i true : V → Bool)) i) =
      -(signVal (y i) * signVal (y j)) := by
    simp only [add_single_apply, hij.symm, ↓reduceIte, signVal_not]
    ring
  have hrest : ∑ v ∈ (A.erase i).erase j,
      signVal ((y + (Pi.single i true : V → Bool)) j) *
        signVal ((y + (Pi.single i true : V → Bool)) v) =
      ∑ v ∈ (A.erase i).erase j, signVal (y j) * signVal (y v) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    simp [hij.symm, hvi]
  rw [hterm, hrest]
  have hadd : (∑ v ∈ (A.erase i).erase j, signVal (y i) * signVal (y v)) +
      (∑ v ∈ (A.erase i).erase j, signVal (y j) * signVal (y v)) =
      ∑ v ∈ (A.erase i).erase j, (signVal (y i) + signVal (y j)) * signVal (y v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  linarith

private lemma prod_bool_sum_exp (s : ℝ) (γ : ℝ) (hs : s = 1 ∨ s = -1) :
    Complex.exp (-Complex.I * (γ : ℂ) * (s : ℂ) * 1) +
      Complex.exp (-Complex.I * (γ : ℂ) * (s : ℂ) * (-1)) =
      2 * Complex.cos γ := by
  have he_pos : Complex.exp ((γ : ℂ) * Complex.I) = Complex.cos γ + Complex.sin γ * Complex.I :=
    Complex.exp_mul_I (γ : ℂ)
  have he_neg : Complex.exp (-(γ : ℂ) * Complex.I) = Complex.cos γ - Complex.sin γ * Complex.I := by
    have h := Complex.exp_mul_I (-(γ : ℂ))
    simp only [Complex.cos_neg, Complex.sin_neg, neg_mul] at h ⊢
    linear_combination h
  rcases hs with rfl | rfl
  · push_cast
    have e1 : -Complex.I * (γ : ℂ) * 1 * 1 = -(γ : ℂ) * Complex.I := by ring
    have e2 : -Complex.I * (γ : ℂ) * 1 * -1 = (γ : ℂ) * Complex.I := by ring
    rw [e1, e2, he_neg, he_pos]
    ring
  · push_cast
    have e1 : -Complex.I * (γ : ℂ) * -1 * 1 = (γ : ℂ) * Complex.I := by ring
    have e2 : -Complex.I * (γ : ℂ) * -1 * -1 = -(γ : ℂ) * Complex.I := by ring
    rw [e1, e2, he_pos, he_neg]
    ring

private lemma prod_bool_sum_sign_exp (s : ℝ) (γ : ℝ) (hs : s = 1 ∨ s = -1) :
    (1 : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (s : ℂ) * 1) +
      (-1 : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (s : ℂ) * (-1)) =
      -2 * Complex.I * (s : ℂ) * Complex.sin γ := by
  have he_pos : Complex.exp ((γ : ℂ) * Complex.I) = Complex.cos γ + Complex.sin γ * Complex.I :=
    Complex.exp_mul_I (γ : ℂ)
  have he_neg : Complex.exp (-(γ : ℂ) * Complex.I) = Complex.cos γ - Complex.sin γ * Complex.I := by
    have h := Complex.exp_mul_I (-(γ : ℂ))
    simp only [Complex.cos_neg, Complex.sin_neg, neg_mul] at h ⊢
    linear_combination h
  rcases hs with rfl | rfl
  · push_cast
    have e1 : -Complex.I * (γ : ℂ) * 1 * 1 = -(γ : ℂ) * Complex.I := by ring
    have e2 : -Complex.I * (γ : ℂ) * 1 * -1 = (γ : ℂ) * Complex.I := by ring
    rw [e1, e2, he_neg, he_pos]
    ring
  · push_cast
    have e1 : -Complex.I * (γ : ℂ) * -1 * 1 = (γ : ℂ) * Complex.I := by ring
    have e2 : -Complex.I * (γ : ℂ) * -1 * -1 = -(γ : ℂ) * Complex.I := by ring
    rw [e1, e2, he_pos, he_neg]
    ring

private lemma sum_pauliString_single_mem {A : Finset V} (offset : ℝ) (γ : ℝ)
    {i j : V} (hij : i ≠ j) (hi : i ∈ A) (hj : j ∈ A) :
    (((2 ^ Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ y : V → Bool,
        Complex.exp (Complex.I * (γ : ℂ) *
          (((IsingHamiltonian.cliqueOn A offset).classicalEnergy y -
            (IsingHamiltonian.cliqueOn A offset).classicalEnergy (y + Pi.single i true) : ℝ) : ℂ)) *
        (signVal ((Pi.single i true + Pi.single j true) ⬝ᵥ (y + Pi.single i true)) : ℂ) =
      Complex.I * Complex.sin γ * Complex.cos γ ^ (A.card - 2) := by
  let e : (V → Bool) ≃ Bool × ({v : V // v ≠ i} → Bool) :=
    Equiv.piSplitAt i (fun _ ↦ Bool)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ bi : Bool,
      ∑ y' : {v : V // v ≠ i} → Bool,
        Complex.exp (Complex.I * (γ : ℂ) *
          (((IsingHamiltonian.cliqueOn A offset).classicalEnergy (e.symm (bi, y')) -
            (IsingHamiltonian.cliqueOn A offset).classicalEnergy
              (e.symm (bi, y') + Pi.single i true) : ℝ) : ℂ)) *
        (signVal ((Pi.single i true + Pi.single j true) ⬝ᵥ
          (e.symm (bi, y') + Pi.single i true)) : ℂ) =
      ((2 ^ (Fintype.card V - 1) : ℝ) : ℂ) *
        (Complex.I * Complex.sin γ * Complex.cos γ ^ (A.card - 2)) := by
    intro bi
    set si : ℝ := signVal bi
    have hsi : si = 1 ∨ si = -1 := by
      cases bi <;> simp [si]
    have hsi_sq : (si : ℂ) * (si : ℂ) = 1 := by
      rcases hsi with h | h <;> simp [h]
    let f : {v : V // v ≠ i} → Bool → ℂ := fun v b ↦
      if v.1 = j then
        (signVal b : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (si : ℂ) * (signVal b : ℂ))
      else if v.1 ∈ A then Complex.exp (-Complex.I * (γ : ℂ) * (si : ℂ) * (signVal b : ℂ))
      else 1
    have hterm : ∀ y' : {v : V // v ≠ i} → Bool,
        Complex.exp (Complex.I * (γ : ℂ) *
          (((IsingHamiltonian.cliqueOn A offset).classicalEnergy (e.symm (bi, y')) -
            (IsingHamiltonian.cliqueOn A offset).classicalEnergy
              (e.symm (bi, y') + Pi.single i true) : ℝ) : ℂ)) *
        (signVal ((Pi.single i true + Pi.single j true) ⬝ᵥ
          (e.symm (bi, y') + Pi.single i true)) : ℂ) =
        (-(si : ℂ)) * ∏ v : {v : V // v ≠ i}, f v (y' v) := by
      intro y'
      set y : V → Bool := e.symm (bi, y')
      have hyi : y i = bi := by simp [y, e]
      have hyv : ∀ v : {v : V // v ≠ i}, y v.1 = y' v := fun v ↦ by
        simp [y, e, Equiv.piSplitAt_symm_apply, v.2]
      rw [classicalEnergy_cliqueOn_sub_single offset hi y, dotProduct_pair_apply hij]
      have hsign : (signVal (xor ((y + (Pi.single i true : V → Bool)) i)
            ((y + (Pi.single i true : V → Bool)) j)) : ℂ) =
          (-(si : ℂ)) * (signVal (y' ⟨j, hij.symm⟩) : ℂ) := by
        simp only [signVal_xor, add_single_apply, ↓reduceIte, hij.symm, signVal_not, hyi,
          hyv ⟨j, hij.symm⟩]
        push_cast
        ring
      rw [hsign]
      have hexp : Complex.exp (Complex.I * (γ : ℂ) *
            ((-∑ v ∈ A.erase i, signVal (y i) * signVal (y v) : ℝ) : ℂ)) =
          ∏ v : {v : V // v ≠ i},
            if v.1 ∈ A then
              Complex.exp (-Complex.I * (γ : ℂ) * (si : ℂ) * (signVal (y' v) : ℂ))
            else 1 := by
        rw [Complex.ofReal_neg, Complex.ofReal_sum, mul_neg, Finset.mul_sum,
          ← Finset.sum_neg_distrib, Complex.exp_sum]
        symm
        rw [← Finset.prod_filter]
        refine Finset.prod_nbij (fun v : {v : V // v ≠ i} ↦ v.1)
          (fun v hv ↦ Finset.mem_erase.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩)
          (fun v₁ _ v₂ _ h ↦ Subtype.ext h) ?_ ?_
        · intro w hw
          exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hw).2⟩, rfl⟩
        · intro v _
          rw [hyi, hyv v]
          push_cast
          congr 1
          ring
      rw [hexp]
      let j' : {v : V // v ≠ i} := ⟨j, hij.symm⟩
      have hprod : (∏ v : {v : V // v ≠ i}, f v (y' v)) =
          (signVal (y' j') : ℂ) *
            ∏ v : {v : V // v ≠ i},
              if v.1 ∈ A then
                Complex.exp (-Complex.I * (γ : ℂ) * (si : ℂ) * (signVal (y' v) : ℂ))
              else 1 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j'),
          ← Finset.mul_prod_erase _ (fun v : {v : V // v ≠ i} ↦
            if v.1 ∈ A then
              Complex.exp (-Complex.I * (γ : ℂ) * (si : ℂ) * (signVal (y' v) : ℂ))
            else 1) (Finset.mem_univ j')]
        have hhead : f j' (y' j') = (signVal (y' j') : ℂ) *
            (if j'.1 ∈ A then
              Complex.exp (-Complex.I * (γ : ℂ) * (si : ℂ) * (signVal (y' j') : ℂ))
            else 1) := by
          simp [f, j', hj]
        have htail : ∏ v ∈ Finset.univ.erase j', f v (y' v) =
            ∏ v ∈ Finset.univ.erase j',
              if v.1 ∈ A then
                Complex.exp (-Complex.I * (γ : ℂ) * (si : ℂ) * (signVal (y' v) : ℂ))
              else 1 := by
          refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hvj : v.1 ≠ j := fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)
          simp [f, hvj]
        rw [hhead, htail, mul_assoc]
      rw [hprod]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Fintype.prod_sum]
    let j' : {v : V // v ≠ i} := ⟨j, hij.symm⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j')]
    have hjval : ∑ b : Bool, f j' b = -2 * Complex.I * (si : ℂ) * Complex.sin γ := by
      rw [Fintype.sum_bool]
      simp only [f, j', ↓reduceIte, signVal_true, signVal_false, Complex.ofReal_one,
        Complex.ofReal_neg]
      rw [add_comm]
      exact prod_bool_sum_sign_exp si γ hsi
    have hother : ∏ v ∈ Finset.univ.erase j', ∑ b : Bool, f v b =
        ∏ v ∈ Finset.univ.erase j', if v.1 ∈ A then 2 * Complex.cos γ else 2 := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvj : v.1 ≠ j := fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)
      rw [Fintype.sum_bool]
      by_cases hvA : v.1 ∈ A
      · simp only [f, hvj, hvA, ↓reduceIte, signVal_true, signVal_false, Complex.ofReal_one,
          Complex.ofReal_neg]
        rw [add_comm]
        exact prod_bool_sum_exp si γ hsi
      · simp [f, hvj, hvA]
        norm_num
    rw [hjval, hother]
    have hsplit_prod : ∏ v ∈ Finset.univ.erase j',
      (if v.1 ∈ A then (2 : ℂ) * Complex.cos γ else 2) =
        (2 : ℂ) ^ (Finset.univ.erase j').card *
        (Complex.cos γ) ^ ((Finset.univ.erase j').filter (fun v : {v : V // v ≠ i} ↦ v.1 ∈ A)).card
        := by
      have hrewrite : ∀ v ∈ Finset.univ.erase j',
          (if v.1 ∈ A then (2 : ℂ) * Complex.cos γ else 2) =
          (2 : ℂ) * (if v.1 ∈ A then Complex.cos γ else 1) := by
        intro v _; split_ifs <;> ring
      rw [Finset.prod_congr rfl hrewrite, Finset.prod_mul_distrib, Finset.prod_const,
        ← Finset.prod_filter, Finset.prod_const]
    rw [hsplit_prod]
    have hcard_total : (Finset.univ.erase j').card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j'), Finset.card_univ,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    have hcard_A : ((Finset.univ.erase j').filter (fun v : {v : V // v ≠ i} ↦ v.1 ∈ A)).card =
        A.card - 2 := by
      have hbij : ((Finset.univ.erase j').filter (fun v : {v : V // v ≠ i} ↦ v.1 ∈ A)).card =
          ((A.erase i).erase j).card := by
        refine Finset.card_bij (fun v _ ↦ v.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hv
          exact Finset.mem_erase.mpr ⟨fun h ↦ hv.1 (Subtype.ext h),
            Finset.mem_erase.mpr ⟨v.2, hv.2⟩⟩
        · intro w hw
          have hwj : w ≠ j := (Finset.mem_erase.mp hw).1
          have hwi : w ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          have hwA : w ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
          exact ⟨⟨w, hwi⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨fun h ↦ hwj (congrArg Subtype.val h), Finset.mem_univ _⟩, hwA⟩,
            rfl⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
        Finset.card_erase_of_mem hi]
      omega
    have hcardV2 : 2 ≤ Fintype.card V := by
      have : ({i, j} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_pair hij] at this
      exact this
    rw [hcard_total, hcard_A]
    have hpow2 : (2 : ℂ) * (2 : ℂ) ^ (Fintype.card V - 2) =
        ((2 ^ (Fintype.card V - 1) : ℝ) : ℂ) := by
      push_cast
      rw [← pow_succ']
      congr 1
      omega
    calc (-(si : ℂ)) * ((-2 * Complex.I * (si : ℂ) * Complex.sin γ) *
          ((2 : ℂ) ^ (Fintype.card V - 2) * Complex.cos γ ^ (A.card - 2)))
        = ((2 : ℂ) * (2 : ℂ) ^ (Fintype.card V - 2)) *
          ((si : ℂ) * (si : ℂ)) *
          (Complex.I * Complex.sin γ * Complex.cos γ ^ (A.card - 2)) := by ring
      _ = ((2 ^ (Fintype.card V - 1) : ℝ) : ℂ) *
          (Complex.I * Complex.sin γ * Complex.cos γ ^ (A.card - 2)) := by
          rw [hpow2, hsi_sq, mul_one]
  simp_rw [hinner]
  rw [Fintype.sum_bool]
  have hcardV1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hpow : (2 : ℂ) * ((2 ^ (Fintype.card V - 1) : ℝ) : ℂ) = ((2 ^ Fintype.card V : ℝ) : ℂ) := by
    push_cast
    rw [← pow_succ']
    congr 1
    omega
  have hcancel : (((2 ^ Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) * ((2 ^ Fintype.card V : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  calc (((2 ^ Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) *
        (((2 ^ (Fintype.card V - 1) : ℝ) : ℂ) *
          (Complex.I * Complex.sin γ * Complex.cos γ ^ (A.card - 2)) +
        ((2 ^ (Fintype.card V - 1) : ℝ) : ℂ) *
          (Complex.I * Complex.sin γ * Complex.cos γ ^ (A.card - 2)))
      = (((2 ^ Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) *
        ((2 : ℂ) * ((2 ^ (Fintype.card V - 1) : ℝ) : ℂ)) *
        (Complex.I * Complex.sin γ * Complex.cos γ ^ (A.card - 2)) := by ring
    _ = Complex.I * Complex.sin γ * Complex.cos γ ^ (A.card - 2) := by
        rw [hpow, hcancel, one_mul]

private lemma sum_pauliString_pair_mem {A : Finset V} (offset : ℝ) (γ : ℝ)
    {i j : V} (hij : i ≠ j) (hi : i ∈ A) (hj : j ∈ A) :
    (((2 ^ Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑ y : V → Bool,
        Complex.exp (Complex.I * (γ : ℂ) *
          (((IsingHamiltonian.cliqueOn A offset).classicalEnergy y -
            (IsingHamiltonian.cliqueOn A offset).classicalEnergy
              (y + (Pi.single i true + Pi.single j true)) : ℝ) : ℂ)) *
        (signVal ((Pi.single i true + Pi.single j true) ⬝ᵥ
          (y + (Pi.single i true + Pi.single j true))) : ℂ) =
      -((1 / 2 : ℂ) * (1 - Complex.cos (2 * γ) ^ (A.card - 2))) := by
  let e1 : (V → Bool) ≃ Bool × ({v : V // v ≠ i} → Bool) :=
    Equiv.piSplitAt i (fun _ ↦ Bool)
  let j' : {v : V // v ≠ i} := ⟨j, hij.symm⟩
  let e2 : ({v : V // v ≠ i} → Bool) ≃ Bool × ({u : {v : V // v ≠ i} // u ≠ j'} → Bool) :=
    Equiv.piSplitAt j' (fun _ ↦ Bool)
  let e : (V → Bool) ≃ Bool × (Bool × ({u : {v : V // v ≠ i} // u ≠ j'} → Bool)) :=
    e1.trans (Equiv.prodCongr (Equiv.refl Bool) e2)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ (bi bj : Bool),
      ∑ y'' : {u : {v : V // v ≠ i} // u ≠ j'} → Bool,
        Complex.exp (Complex.I * (γ : ℂ) *
          (((IsingHamiltonian.cliqueOn A offset).classicalEnergy (e.symm (bi, bj, y'')) -
            (IsingHamiltonian.cliqueOn A offset).classicalEnergy
              (e.symm (bi, bj, y'') + (Pi.single i true + Pi.single j true)) : ℝ) : ℂ)) *
        (signVal ((Pi.single i true + Pi.single j true) ⬝ᵥ
          (e.symm (bi, bj, y'') + (Pi.single i true + Pi.single j true))) : ℂ) =
      ((2 ^ (Fintype.card V - 2) : ℝ) : ℂ) *
        ((signVal bi : ℂ) * (signVal bj : ℂ) *
          Complex.cos ((γ : ℂ) * ((signVal bi + signVal bj : ℝ) : ℂ)) ^ (A.card - 2)) := by
    intro bi bj
    set s : ℝ := signVal bi + signVal bj
    let f : {u : {v : V // v ≠ i} // u ≠ j'} → Bool → ℂ := fun u b ↦
      if u.1.1 ∈ A then Complex.exp (-Complex.I * (γ : ℂ) * (s : ℂ) * (signVal b : ℂ)) else 1
    have hterm : ∀ y'' : {u : {v : V // v ≠ i} // u ≠ j'} → Bool,
        Complex.exp (Complex.I * (γ : ℂ) *
          (((IsingHamiltonian.cliqueOn A offset).classicalEnergy (e.symm (bi, bj, y'')) -
            (IsingHamiltonian.cliqueOn A offset).classicalEnergy
              (e.symm (bi, bj, y'') + (Pi.single i true + Pi.single j true)) : ℝ) : ℂ)) *
        (signVal ((Pi.single i true + Pi.single j true) ⬝ᵥ
          (e.symm (bi, bj, y'') + (Pi.single i true + Pi.single j true))) : ℂ) =
        ((signVal bi : ℂ) * (signVal bj : ℂ)) *
          ∏ u : {u : {v : V // v ≠ i} // u ≠ j'}, f u (y'' u) := by
      intro y''
      set y : V → Bool := e.symm (bi, bj, y'')
      have hyi : y i = bi := by simp [y, e, e1]
      have hyj : y j = bj := by
        have h1 : y j'.1 = e2.symm (bj, y'') j' := by
          simp [y, e, e1, Equiv.piSplitAt_symm_apply, j'.2]
        simpa [e2, j'] using h1
      have hyu : ∀ u : {u : {v : V // v ≠ i} // u ≠ j'}, y u.1.1 = y'' u := fun u ↦ by
        have h1 : y u.1.1 = e2.symm (bj, y'') u.1 := by
          simp [y, e, e1, Equiv.piSplitAt_symm_apply, u.1.2]
        rw [h1]
        simp [e2, Equiv.piSplitAt_symm_apply, u.2]
      rw [classicalEnergy_cliqueOn_sub_pair offset hij hi hj y, dotProduct_pair_apply hij]
      have hsign : (signVal (xor ((y + (Pi.single i true + Pi.single j true : V → Bool)) i)
            ((y + (Pi.single i true + Pi.single j true : V → Bool)) j)) : ℂ) =
          (signVal bi : ℂ) * (signVal bj : ℂ) := by
        have hi_app : (y + (Pi.single i true + Pi.single j true : V → Bool)) i = !bi := by
          simp only [← add_assoc, add_single_apply, hij, ↓reduceIte, hyi]
        have hj_app : (y + (Pi.single i true + Pi.single j true : V → Bool)) j = !bj := by
          simp only [← add_assoc, add_single_apply, hij.symm, ↓reduceIte, hyj]
        rw [hi_app, hj_app, signVal_xor, signVal_not, signVal_not]
        push_cast
        ring
      rw [hsign]
      have hexp : Complex.exp (Complex.I * (γ : ℂ) *
            ((-∑ v ∈ (A.erase i).erase j, (signVal (y i) + signVal (y j)) * signVal (y v) : ℝ)
              : ℂ)) =
          ∏ u : {u : {v : V // v ≠ i} // u ≠ j'}, f u (y'' u) := by
        rw [Complex.ofReal_neg, Complex.ofReal_sum, mul_neg, Finset.mul_sum,
          ← Finset.sum_neg_distrib, Complex.exp_sum]
        symm
        dsimp only [f]
        rw [← Finset.prod_filter]
        refine Finset.prod_nbij (fun u : {u : {v : V // v ≠ i} // u ≠ j'} ↦ u.1.1)
          (fun u hu ↦ Finset.mem_erase.mpr ⟨fun h ↦ u.2 (Subtype.ext h),
            Finset.mem_erase.mpr ⟨u.1.2, (Finset.mem_filter.mp hu).2⟩⟩)
          (fun u₁ _ u₂ _ h ↦ Subtype.ext (Subtype.ext h)) ?_ ?_
        · intro w hw
          have hwj : w ≠ j := (Finset.mem_erase.mp hw).1
          have hwi : w ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          have hwA : w ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
          exact ⟨⟨⟨w, hwi⟩, fun h ↦ hwj (congrArg Subtype.val h)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwA⟩, rfl⟩
        · intro u _
          rw [hyi, hyj, hyu u]
          push_cast
          congr 1
          simp only [s]
          push_cast
          ring
      rw [hexp, mul_comm]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Fintype.prod_sum]
    have hprod_eval : ∏ u : {u : {v : V // v ≠ i} // u ≠ j'}, ∑ b : Bool, f u b =
        ∏ u : {u : {v : V // v ≠ i} // u ≠ j'},
          (2 : ℂ) * (if u.1.1 ∈ A then Complex.cos ((γ : ℂ) * (s : ℂ)) else 1) := by
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [Fintype.sum_bool]
      by_cases huA : u.1.1 ∈ A
      · simp only [f, huA, ↓reduceIte, signVal_true, signVal_false, Complex.ofReal_one,
          Complex.ofReal_neg]
        have he_pos : Complex.exp ((γ : ℂ) * (s : ℂ) * Complex.I) =
            Complex.cos ((γ : ℂ) * (s : ℂ)) + Complex.sin ((γ : ℂ) * (s : ℂ)) * Complex.I :=
          Complex.exp_mul_I ((γ : ℂ) * (s : ℂ))
        have he_neg : Complex.exp (-((γ : ℂ) * (s : ℂ)) * Complex.I) =
            Complex.cos ((γ : ℂ) * (s : ℂ)) - Complex.sin ((γ : ℂ) * (s : ℂ)) * Complex.I := by
          have h := Complex.exp_mul_I (-((γ : ℂ) * (s : ℂ)))
          simp only [Complex.cos_neg, Complex.sin_neg, neg_mul] at h ⊢
          linear_combination h
        have e1 : -Complex.I * (γ : ℂ) * (s : ℂ) * -1 = (γ : ℂ) * (s : ℂ) * Complex.I := by ring
        have e2 : -Complex.I * (γ : ℂ) * (s : ℂ) * 1 = -((γ : ℂ) * (s : ℂ)) * Complex.I := by ring
        rw [e1, e2, he_pos, he_neg]
        ring
      · simp [f, huA]
        norm_num
    rw [hprod_eval, Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_filter,
      Finset.prod_const]
    have hcard_total : Fintype.card {u : {v : V // v ≠ i} // u ≠ j'} = Fintype.card V - 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq]
      omega
    have hcard_A : (Finset.univ.filter (fun u : {u : {v : V // v ≠ i} // u ≠ j'} ↦ u.1.1 ∈ A)).card
        = A.card - 2 := by
      have hbij : (Finset.univ.filter (fun u : {u : {v : V // v ≠ i} // u ≠ j'} ↦ u.1.1 ∈ A)).card
          = ((A.erase i).erase j).card := by
        refine Finset.card_bij (fun u _ ↦ u.1.1) ?_
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) ?_
        · intro u hu
          have huA : u.1.1 ∈ A := (Finset.mem_filter.mp hu).2
          exact Finset.mem_erase.mpr ⟨fun h ↦ u.2 (Subtype.ext h),
            Finset.mem_erase.mpr ⟨u.1.2, huA⟩⟩
        · intro w hw
          have hwj : w ≠ j := (Finset.mem_erase.mp hw).1
          have hwi : w ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          have hwA : w ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
          exact ⟨⟨⟨w, hwi⟩, fun h ↦ hwj (congrArg Subtype.val h)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwA⟩, rfl⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
        Finset.card_erase_of_mem hi]
      omega
    rw [Finset.card_univ, hcard_total, hcard_A]
    push_cast
    ring
  simp_rw [hinner]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [signVal_true, signVal_false, Complex.ofReal_one, Complex.ofReal_neg]
  have hcos_neg : Complex.cos ((γ : ℂ) * ((-1 + -1 : ℝ) : ℂ)) = Complex.cos (2 * γ) := by
    have harg : (γ : ℂ) * ((-1 + -1 : ℝ) : ℂ) = -(2 * (γ : ℂ)) := by push_cast; ring
    rw [harg, Complex.cos_neg]
  have hcos_pos : Complex.cos ((γ : ℂ) * ((1 + 1 : ℝ) : ℂ)) = Complex.cos (2 * γ) := by
    have harg : (γ : ℂ) * ((1 + 1 : ℝ) : ℂ) = 2 * (γ : ℂ) := by push_cast; ring
    rw [harg]
  have hcos_zero1 : Complex.cos ((γ : ℂ) * ((-1 + 1 : ℝ) : ℂ)) = 1 := by norm_num
  have hcos_zero2 : Complex.cos ((γ : ℂ) * ((1 + -1 : ℝ) : ℂ)) = 1 := by norm_num
  rw [hcos_neg, hcos_pos, hcos_zero1, hcos_zero2, one_pow]
  have hcardV2 : 2 ≤ Fintype.card V := by
    have : ({i, j} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_pair hij] at this
    exact this
  have hpow : (4 : ℂ) * ((2 ^ (Fintype.card V - 2) : ℝ) : ℂ) = ((2 ^ Fintype.card V : ℝ) : ℂ) := by
    push_cast
    rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  have hcancel : (((2 ^ Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) * ((2 ^ Fintype.card V : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  calc (((2 ^ Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) *
        (((2 ^ (Fintype.card V - 2) : ℝ) : ℂ) * (-1 * -1 * Complex.cos (2 * γ) ^ (A.card - 2)) +
          ((2 ^ (Fintype.card V - 2) : ℝ) : ℂ) * (-1 * 1 * 1) +
        (((2 ^ (Fintype.card V - 2) : ℝ) : ℂ) * (1 * -1 * 1) +
          ((2 ^ (Fintype.card V - 2) : ℝ) : ℂ) * (1 * 1 * Complex.cos (2 * γ) ^ (A.card - 2))))
      = (((2 ^ Fintype.card V : ℝ)⁻¹ : ℝ) : ℂ) *
        ((4 : ℂ) * ((2 ^ (Fintype.card V - 2) : ℝ) : ℂ)) *
        (-((1 / 2 : ℂ) * (1 - Complex.cos (2 * γ) ^ (A.card - 2)))) := by ring
    _ = -((1 / 2 : ℂ) * (1 - Complex.cos (2 * γ) ^ (A.card - 2))) := by
        rw [hpow, hcancel, one_mul]

/-- Exact two-qubit correlation `M_{ij} = ⟨ψ_1(γ, β)| Z_i Z_j |ψ_1(γ, β)⟩` on an active edge
`i, j ∈ A` (`i ≠ j`) of a clique-supported Hamiltonian `cliqueOn A offset` (the exact [WHJR18]
formula matching `main.tex:288` via `⟨C_{ij}⟩ = (1 - M_{ij}) / 2`). -/
theorem qaoa1EdgeCorr_cliqueOn_mem (A : Finset V) (offset : ℝ) (γ β : ℝ)
    {i j : V} (hij : i ≠ j) (hi : i ∈ A) (hj : j ∈ A) :
    qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β i j =
      -Real.sin (4 * β) * Real.sin γ * Real.cos γ ^ (A.card - 2) +
        (1 / 2 : ℝ) * Real.sin (2 * β) ^ 2 * (1 - Real.cos (2 * γ) ^ (A.card - 2)) := by
  rw [qaoa1EdgeCorr_eq_inner, qaoa1State_eq, map_mul, mul_apply_eq_comp,
    inner_toEuclideanCLM_conj, mixerUnitary_conj_pauliZSite_mul hij β]
  set φ := Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ)
    (phaseUnitary (IsingHamiltonian.cliqueOn A offset) γ) (ketPlus V)
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply,
    inner_sub_right, inner_add_right, inner_smul_right]
  have h1 : ⟪φ, Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ)
      (pauliString 0 (Pi.single i true + Pi.single j true)) φ⟫_ℂ = 0 := by
    rw [inner_phaseUnitary_ketPlus_pauliString]
    simp only [add_zero, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [sum_pauliString_zero_eq_zero hij, mul_zero]
  have h2 : ⟪φ, Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ)
      (pauliString (Pi.single i true) (Pi.single i true + Pi.single j true)) φ⟫_ℂ =
      Complex.I * Complex.sin γ * Complex.cos γ ^ (A.card - 2) := by
    rw [inner_phaseUnitary_ketPlus_pauliString]
    exact sum_pauliString_single_mem offset γ hij hi hj
  have h3 : ⟪φ, Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ)
      (pauliString (Pi.single j true) (Pi.single i true + Pi.single j true)) φ⟫_ℂ =
      Complex.I * Complex.sin γ * Complex.cos γ ^ (A.card - 2) := by
    rw [inner_phaseUnitary_ketPlus_pauliString]
    have hcomm : (Pi.single i true + Pi.single j true : V → Bool) =
        Pi.single j true + Pi.single i true := add_comm _ _
    rw [hcomm]
    exact sum_pauliString_single_mem offset γ hij.symm hj hi
  have h4 : ⟪φ, Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ)
      (pauliString (Pi.single i true + Pi.single j true)
        (Pi.single i true + Pi.single j true)) φ⟫_ℂ =
      -((1 / 2 : ℂ) * (1 - Complex.cos (2 * γ) ^ (A.card - 2))) := by
    rw [inner_phaseUnitary_ketPlus_pauliString]
    exact sum_pauliString_pair_mem offset γ hij hi hj
  rw [h1, h2, h3, h4]
  have hcomb : Complex.cos (2 * β) ^ 2 * 0 +
      Complex.I * Complex.sin (2 * β) * Complex.cos (2 * β) *
        (Complex.I * Complex.sin γ * Complex.cos γ ^ (A.card - 2) +
         Complex.I * Complex.sin γ * Complex.cos γ ^ (A.card - 2)) -
      Complex.sin (2 * β) ^ 2 * -((1 / 2 : ℂ) * (1 - Complex.cos (2 * γ) ^ (A.card - 2))) =
      ((-Real.sin (4 * β) * Real.sin γ * Real.cos γ ^ (A.card - 2) +
        (1 / 2 : ℝ) * Real.sin (2 * β) ^ 2 * (1 - Real.cos (2 * γ) ^ (A.card - 2)) : ℝ) : ℂ) := by
    have hsin4 : Real.sin (4 * β) = 2 * Real.sin (2 * β) * Real.cos (2 * β) := by
      simpa [show (4 : ℝ) * β = 2 * (2 * β) by ring] using Real.sin_two_mul (2 * β)
    rw [hsin4]
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination
      (2 * Complex.sin (2 * β) * Complex.cos (2 * β) * Complex.sin γ *
        Complex.cos γ ^ (A.card - 2)) * hI2
  rw [hcomb, Complex.ofReal_re]

/-- Any pair involving an isolated vertex (`i ∉ A ∨ j ∉ A`) has zero QAOA₁ correlation. -/
theorem qaoa1EdgeCorr_cliqueOn_not_mem (A : Finset V) (offset : ℝ) (γ β : ℝ)
    {i j : V} (hij : i ≠ j) (hnot : i ∉ A ∨ j ∉ A) :
    qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β i j = 0 := by
  rw [qaoa1EdgeCorr_eq_inner, qaoa1State_eq, map_mul, mul_apply_eq_comp,
    inner_toEuclideanCLM_conj, mixerUnitary_conj_pauliZSite_mul hij β]
  set φ := Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ)
    (phaseUnitary (IsingHamiltonian.cliqueOn A offset) γ) (ketPlus V)
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply,
    inner_sub_right, inner_add_right, inner_smul_right]
  have hzero : ∀ a : V → Bool,
      ⟪φ, Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ)
        (pauliString a (Pi.single i true + Pi.single j true)) φ⟫_ℂ = 0 := by
    intro a
    rw [inner_phaseUnitary_ketPlus_pauliString,
      sum_pauliString_eq_zero_of_isolated A offset γ hij a hnot, mul_zero]
  simp [hzero]

/-- `qaoa1State H γ β` is a unit vector in `EuclideanSpace ℂ (V → Bool)`. -/
theorem norm_qaoa1State (H : IsingHamiltonian V) (γ β : ℝ) :
    ‖qaoa1State H γ β‖ = 1 := by
  have hphase : (phaseUnitary H γ)ᴴ * phaseUnitary H γ = 1 := by
    rw [phaseUnitary_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext b c
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def,
      ← Complex.exp_conj]
    split_ifs with h
    · rw [← Complex.exp_add]
      have h0 : (starRingEnd ℂ) (-Complex.I * (γ : ℂ) * (H.classicalEnergy b : ℂ)) +
          -Complex.I * (γ : ℂ) * (H.classicalEnergy b : ℂ) = 0 := by
        simp [Complex.conj_ofReal]
      rw [h0, Complex.exp_zero]
    · rfl
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  have hinner : (⟪qaoa1State H γ β, qaoa1State H γ β⟫_ℂ).re = 1 := by
    rw [qaoa1State_eq]
    have h1 : ⟪Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ)
          (mixerUnitary V β * phaseUnitary H γ) (ketPlus V),
        Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ)
          (mixerUnitary V β * phaseUnitary H γ) (ketPlus V)⟫_ℂ =
        ⟪ketPlus V, ketPlus V⟫_ℂ := by
      have htmp := inner_toEuclideanCLM_conj (mixerUnitary V β * phaseUnitary H γ) 1 (ketPlus V)
      simp only [map_one, one_apply_eq_self, Matrix.mul_one] at htmp
      rw [htmp, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (mixerUnitary V β)ᴴ, mixerUnitary_conjTranspose_mul,
        Matrix.one_mul, hphase, map_one, one_apply_eq_self]
    rw [h1]
    have hnorm := norm_ketPlus (V := V)
    have hre : (⟪ketPlus V, ketPlus V⟫_ℂ).re = ‖ketPlus V‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hre, hnorm, one_pow]
  have hre : (⟪qaoa1State H γ β, qaoa1State H γ β⟫_ℂ).re = ‖qaoa1State H γ β‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  linarith

/-- Decomposition of `qaoa1Expect H γ β` into the offset plus pairwise `qaoa1EdgeCorr` terms. -/
theorem qaoa1Expect_eq_offset_add_sum (H : IsingHamiltonian V) (γ β : ℝ) :
    qaoa1Expect H γ β =
      H.offset + (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        H.coupling i j * qaoa1EdgeCorr H γ β i j :=
  qaoa1Expect_eq_offset_add_sum_of_norm H γ β (norm_qaoa1State H γ β)

/-- Exact level-1 QAOA expectation on a clique-supported Hamiltonian `cliqueOn A offset` of even
active size `A.card = 2 * m`:
`F_1(γ, β) = offset + m (2m - 1) · edgeSurplus m γ β`. -/
theorem qaoa1Expect_cliqueOn_even (A : Finset V) (offset : ℝ) {m : ℕ} (hA : A.card = 2 * m)
    (γ β : ℝ) :
    qaoa1Expect (IsingHamiltonian.cliqueOn A offset) γ β =
      offset + (m : ℝ) * (2 * (m : ℝ) - 1) * edgeSurplus m γ β := by
  rw [qaoa1Expect_eq_offset_add_sum]
  have hsum : ∑ i : V, ∑ j : V,
      (IsingHamiltonian.cliqueOn A offset).coupling i j *
        qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β i j =
      (A.card : ℝ) * ((A.card : ℝ) - 1) * edgeSurplus m γ β := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · have hinner : ∀ i ∈ A,
          ∑ j : V, (IsingHamiltonian.cliqueOn A offset).coupling i j *
            qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β i j =
          ((A.card : ℝ) - 1) * edgeSurplus m γ β := by
        intro i hi
        rw [← Finset.sum_subset (Finset.subset_univ (A.erase i))]
        · have hterm : ∀ j ∈ A.erase i,
              (IsingHamiltonian.cliqueOn A offset).coupling i j *
                qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β i j =
              edgeSurplus m γ β := by
            intro j hj
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hjA : j ∈ A := (Finset.mem_erase.mp hj).2
            have hcoup : (IsingHamiltonian.cliqueOn A offset).coupling i j = -(1 / 2 : ℝ) := by
              simp [IsingHamiltonian.cliqueOn_coupling, hi, hjA, hji.symm]
            rw [hcoup, qaoa1EdgeCorr_cliqueOn_mem A offset γ β hji.symm hi hjA, hA,
              ← neg_two_mul_edgeSurplus]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem hi,
            nsmul_eq_mul]
          have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨i, hi⟩
          rw [Nat.cast_sub hpos, Nat.cast_one]
        · intro j _ hj
          have hnot : ¬ (i ∈ A ∧ j ∈ A ∧ i ≠ j) := fun h ↦
            hj (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)
          simp [IsingHamiltonian.cliqueOn_coupling, hnot]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [IsingHamiltonian.cliqueOn_coupling, hi]
  rw [hsum, hA, IsingHamiltonian.cliqueOn_offset]
  push_cast
  ring

/-- On `cliqueOn A offset` with `A.card = 2 * m` (`m ≥ 1`), the correlation on any active edge
is `M_{ij}(γ, β) = -2 * edgeSurplus m γ β` (matching `⟨C_{ij}⟩ = 1/2 + f(γ, β)` at
`main.tex:288-300`). -/
theorem qaoa1EdgeCorr_cliqueOn_even_eq_neg_two_mul (A : Finset V) (offset : ℝ) {m : ℕ}
    (hA : A.card = 2 * m) (γ β : ℝ) {i j : V} (hij : i ≠ j) (hi : i ∈ A) (hj : j ∈ A) :
    qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β i j =
      -(2 : ℝ) * edgeSurplus m γ β := by
  rw [qaoa1EdgeCorr_cliqueOn_mem A offset γ β hij hi hj, hA, neg_two_mul_edgeSurplus]

/-- Exact QAOA₁ expectation on the complete graph `K_{2n}` (`main.tex:294-302`):
`F_1(γ, β) = n (2n - 1) (1/2 + f(γ, β))`. -/
theorem qaoa1Expect_maxCut_complete_even (n : ℕ) (γ β : ℝ) :
    qaoa1Expect (IsingHamiltonian.maxCut (⊤ : SimpleGraph (Fin (2 * n)))) γ β =
      (n : ℝ) * (2 * (n : ℝ) - 1) * (1 / 2 + edgeSurplus n γ β) := by
  rw [maxCut_top_eq_cliqueOn,
    qaoa1Expect_cliqueOn_even Finset.univ _ (m := n) (by simp [Fintype.card_fin]),
    card_edgeFinset_top, Fintype.card_fin]
  push_cast
  ring

/-- Existence of optimal level-1 QAOA parameters `(γ*, β*)` on any even clique-supported
Hamiltonian `cliqueOn A offset` (`|A| = 2m`, `m ≥ 1`). -/
theorem exists_isQAOA1Optimal_cliqueOn_even (A : Finset V) (offset : ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hA : A.card = 2 * m) :
    ∃ γ β : ℝ, IsQAOA1Optimal (IsingHamiltonian.cliqueOn A offset) γ β := by
  obtain ⟨γ, β, hmax⟩ := exists_global_max_edgeSurplus m
  refine ⟨γ, β, isQAOA1Optimal_iff.mpr fun γ' β' ↦ ?_⟩
  rw [qaoa1Expect_cliqueOn_even A offset hA, qaoa1Expect_cliqueOn_even A offset hA]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcoef : 0 ≤ (m : ℝ) * (2 * (m : ℝ) - 1) := by nlinarith
  nlinarith [hmax γ' β']

/-- Strict negativity of every active edge correlation at any QAOA₁ maximizer on `cliqueOn A`
with `|A| = 2m ≥ 2` (`main.tex:218`). -/
theorem qaoa1EdgeCorr_cliqueOn_even_neg_of_optimal (A : Finset V) (offset : ℝ) {m : ℕ}
    (hm : 1 ≤ m) (hA : A.card = 2 * m) {γ β : ℝ}
    (hopt : IsQAOA1Optimal (IsingHamiltonian.cliqueOn A offset) γ β)
    {i j : V} (hij : i ≠ j) (hi : i ∈ A) (hj : j ∈ A) :
    qaoa1EdgeCorr (IsingHamiltonian.cliqueOn A offset) γ β i j < 0 := by
  obtain ⟨γ₀, β₀, hpos⟩ := exists_pos_edgeSurplus m
  have hle := hopt.le γ₀ β₀
  rw [qaoa1Expect_cliqueOn_even A offset hA, qaoa1Expect_cliqueOn_even A offset hA] at hle
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcoef : 0 < (m : ℝ) * (2 * (m : ℝ) - 1) := by nlinarith
  have hsurplus_pos : 0 < edgeSurplus m γ β := by nlinarith
  rw [qaoa1EdgeCorr_cliqueOn_even_eq_neg_two_mul A offset hA γ β hij hi hj]
  linarith

end PauliAndUnitary

end Papers.arxiv_2211_15832
