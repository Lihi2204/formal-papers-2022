module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansis Rosmanis, "Hybrid Quantum-Classical
   Search Algorithms", arXiv:2202.11443, https://arxiv.org/abs/2202.11443. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11443.Simulation
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant Success Probability Lower Bound (Detection Search)

Formalizes Section 5 (`main.tex:352-448`) of Ansis Rosmanis,
"Hybrid Quantum-Classical Search Algorithms" (`arXiv:2202.11443`):

* Progress function `H_k^{(t)} = ‖ψ_k^t - ψ_0^t‖^2` and `H^{(t)} = (1 / n) ∑_k H_k^{(t)}`
  (`main.tex:373`).
* **Claim 4** (`clm:progFinal`, `main.tex:377-397`): if the algorithm distinguishes `x^(0)` from
  every `x^(k)` with probability at least `1 - ε`, then `H^{(τ)} ≥ 1 - 4 √ε`.
* **Claim 5** (`clm:progQ`, `main.tex:402-448`): a pseudo-classical query increases `H` by at most
  `1 / n`, and a quantum query increases `H` by at most `4 / √n`.
* **Theorem 3** (`thm:mainTechADec`, `main.tex:358-361`): any hybrid algorithm (with either
  pseudo-classical or classical queries) distinguishing Hamming weight `0` from `1` with
  probability at least `1 - ε` satisfies `τ_c + 4 √n · τ_q ≥ n (1 - 4 √ε)`.
-/

public section

namespace Papers.arxiv_2202_11443

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder

/-! ### Pure-state fidelity lower bound and Cauchy–Schwarz helpers -/

private theorem pureState_mul_self_general {ι : Type*} [Fintype ι] (φ : EuclideanSpace ℂ ι) :
    pureState φ * pureState φ = ((‖φ‖ ^ 2 : ℝ) : ℂ) • pureState φ := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    ∑ r : ι, φ.ofLp i * star (φ.ofLp r) * (φ.ofLp r * star (φ.ofLp j))
        = (∑ r : ι, star (φ.ofLp r) * φ.ofLp r) * (φ.ofLp i * star (φ.ofLp j)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            ring
    _ = ((‖φ‖ ^ 2 : ℝ) : ℂ) * (φ.ofLp i * star (φ.ofLp j)) := by
            congr 1
            rw [EuclideanSpace.norm_sq_eq]
            push_cast
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast
            rfl

private theorem quadraticForm_pureState {ι : Type*} [Fintype ι]
    (ψ₀ ψk : EuclideanSpace ℂ ι) :
    star ψ₀.ofLp ⬝ᵥ (pureState ψk *ᵥ ψ₀.ofLp) = ((‖inner ℂ ψ₀ ψk‖ ^ 2 : ℝ) : ℂ) := by
  have hinner : inner ℂ ψ₀ ψk = ∑ i : ι, star (ψ₀.ofLp i) * ψk.ofLp i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hstar : star (inner ℂ ψ₀ ψk) = ∑ j : ι, star (ψk.ofLp j) * ψ₀.ofLp j := by
    rw [hinner, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  calc
    star ψ₀.ofLp ⬝ᵥ (pureState ψk *ᵥ ψ₀.ofLp)
        = ∑ i : ι, star (ψ₀.ofLp i) * ∑ j : ι, ψk.ofLp i * star (ψk.ofLp j) * ψ₀.ofLp j := by
            simp only [dotProduct, Matrix.mulVec, pureState_apply, Pi.star_apply]
    _ = (∑ i : ι, star (ψ₀.ofLp i) * ψk.ofLp i) * (∑ j : ι, star (ψk.ofLp j) * ψ₀.ofLp j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
    _ = inner ℂ ψ₀ ψk * star (inner ℂ ψ₀ ψk) := by rw [← hinner, ← hstar]
    _ = ((‖inner ℂ ψ₀ ψk‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For a unit pure state `|ψ₀⟩⟨ψ₀|` and any positive semidefinite `ρ ⪰ |ψk⟩⟨ψk|`,
the root fidelity satisfies `|⟨ψ₀, ψk⟩| ≤ rootFidelity (pureState ψ₀) ρ` (`main.tex:388-389`). -/
theorem norm_inner_le_rootFidelity_of_pureState_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ₀ ψk : EuclideanSpace ℂ ι} {ρ : Matrix ι ι ℂ}
    (hψ₀ : ‖ψ₀‖ = 1) (hρ : ρ.PosSemidef) (hle : (ρ - pureState ψk).PosSemidef) :
    ‖inner ℂ ψ₀ ψk‖ ≤ rootFidelity (pureState ψ₀) ρ := by
  have hP : CFC.sqrt (pureState ψ₀) = pureState ψ₀ :=
    CFC.sqrt_unique (pureState_mul_self_of_norm_eq_one ψ₀ hψ₀) (posSemidef_pureState ψ₀).nonneg
  let Q := CFC.sqrt ρ
  have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hQ_herm : Qᴴ = Q := hQ_psd.isHermitian.eq
  have hQ2 : Q * Q = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  let φ : EuclideanSpace ℂ ι := Q.toEuclideanLin ψ₀
  have hgram : (pureState ψ₀ * Q)ᴴ * (pureState ψ₀ * Q) = pureState φ := by
    rw [Matrix.conjTranspose_mul, hQ_herm, (posSemidef_pureState ψ₀).isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (pureState ψ₀),
      pureState_mul_self_of_norm_eq_one ψ₀ hψ₀, ← Matrix.mul_assoc]
    simpa only [densityConj_apply, hQ_herm] using densityConj_pureState Q ψ₀
  have hfid : rootFidelity (pureState ψ₀) ρ = ‖φ‖ := by
    unfold rootFidelity Matrix.traceNorm
    rw [hP, hgram]
    by_cases hφ : φ = 0
    · rw [hφ]
      have h0 : pureState (0 : EuclideanSpace ℂ ι) = 0 := by
        ext i j; simp [pureState_apply]
      rw [h0, CFC.sqrt_zero, Matrix.trace_zero, Complex.zero_re, norm_zero]
    · have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
      let u : EuclideanSpace ℂ ι := (Real.sqrt ‖φ‖)⁻¹ • φ
      have hu_norm : ‖u‖ ^ 2 = ‖φ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          mul_pow, inv_pow, Real.sq_sqrt (norm_nonneg φ)]
        field_simp [hφ_pos.ne']
      have hu_pure : pureState u = (‖φ‖⁻¹ : ℝ) • pureState φ := by
        rw [pureState_real_smul, inv_pow, Real.sq_sqrt (norm_nonneg φ)]
      have hu_sq : pureState u * pureState u = pureState φ := by
        rw [pureState_mul_self_general u, hu_norm, hu_pure]
        rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hφ_pos.ne', Complex.ofReal_one, one_smul]
      have hsqrt : CFC.sqrt (pureState φ) = pureState u :=
        CFC.sqrt_unique hu_sq (posSemidef_pureState u).nonneg
      rw [hsqrt, trace_pureState, hu_norm, Complex.ofReal_re]
  rw [hfid]
  have hnorm_sq : ‖φ‖ ^ 2 = (star ψ₀.ofLp ⬝ᵥ (ρ *ᵥ ψ₀.ofLp)).re := by
    have h1 : ‖φ‖ ^ 2 = (inner ℂ φ φ).re := norm_sq_eq_re_inner (𝕜 := ℂ) φ
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    congr 1
    change star (Q *ᵥ ψ₀.ofLp) ⬝ᵥ (Q *ᵥ ψ₀.ofLp) = star ψ₀.ofLp ⬝ᵥ (ρ *ᵥ ψ₀.ofLp)
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQ_herm, hQ2,
      Matrix.dotProduct_mulVec]
  have hdiff_nonneg : 0 ≤ (star ψ₀.ofLp ⬝ᵥ ((ρ - pureState ψk) *ᵥ ψ₀.ofLp)).re :=
    (Complex.nonneg_iff.mp (hle.dotProduct_mulVec_nonneg ψ₀.ofLp)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, quadraticForm_pureState,
    Complex.ofReal_re] at hdiff_nonneg
  have hsq : ‖inner ℂ ψ₀ ψk‖ ^ 2 ≤ ‖φ‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (inner ℂ ψ₀ ψk), norm_nonneg φ]

/-- Cauchy–Schwarz on `Finset`: `(∑ i ∈ s, √(a i * b i))^2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, b i)`. -/
theorem sum_sqrt_mul_le {α : Type*} (s : Finset α) {a b : α → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, Real.sqrt (a i * b i) ≤
      Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (a i)) (fun i ↦ Real.sqrt (b i))
  have h1 : ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i) = ∑ i ∈ s, Real.sqrt (a i * b i) := by
    refine Finset.sum_congr rfl fun i hi ↦ (Real.sqrt_mul (ha i hi) (b i)).symm
  have h2 : ∑ i ∈ s, Real.sqrt (a i) ^ 2 = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha i hi)
  have h3 : ∑ i ∈ s, Real.sqrt (b i) ^ 2 = ∑ i ∈ s, b i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hb i hi)
  rw [h1, h2, h3] at hcs
  have hsum_a : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  have hsum_b : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg hb
  have hprod : (Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i)) ^ 2 =
      (∑ i ∈ s, a i) * (∑ i ∈ s, b i) := by
    rw [mul_pow, Real.sq_sqrt hsum_a, Real.sq_sqrt hsum_b]
  have hle_sq : (∑ i ∈ s, Real.sqrt (a i * b i)) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i)) ^ 2 := by linarith
  have hprod_nonneg : 0 ≤ Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, Real.sqrt (a i * b i) :=
    Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg (a i * b i)
  nlinarith

/-- Specialized Cauchy–Schwarz: `∑ i ∈ s, √(a i) ≤ √(|s|) * √(∑ i ∈ s, a i)`. -/
theorem sum_sqrt_le_sqrt_card_mul_sqrt_sum {α : Type*} (s : Finset α) {a : α → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, Real.sqrt (a i) ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, a i) := by
  have h := sum_sqrt_mul_le s (a := fun _ ↦ (1 : ℝ)) (b := a) (fun _ _ ↦ by norm_num) ha
  simpa only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-! ### Progress function `H` (`main.tex:373`) -/

variable {n : ℕ} {𝒜 : Type*} [Fintype 𝒜]

/-- Per-input progress function `H_k^{(t)} = ‖ψ_k^t - ψ_0^t‖^2` (`main.tex:373`). -/
noncomputable def progHk (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ)
    (ht : t ≤ alg.numQueries) : ℝ :=
  ‖alg.psiMarked k t ht - alg.psiZero t ht‖ ^ 2

/-- Average progress function `H^{(t)} = (1 / n) ∑_k H_k^{(t)}` (`main.tex:373`). -/
noncomputable def progH (alg : HybridAlgorithm n 𝒜) (t : ℕ) (ht : t ≤ alg.numQueries) : ℝ :=
  (∑ k : Fin n, progHk alg k t ht) / (n : ℝ)

/-- Equation lemma for `progHk`. -/
theorem progHk_eq (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ) (ht : t ≤ alg.numQueries) :
    progHk alg k t ht = ‖alg.psiMarked k t ht - alg.psiZero t ht‖ ^ 2 := by
  rfl

/-- Equation lemma for `progH`. -/
theorem progH_eq (alg : HybridAlgorithm n 𝒜) (t : ℕ) (ht : t ≤ alg.numQueries) :
    progH alg t ht = (∑ k : Fin n, progHk alg k t ht) / (n : ℝ) := by
  rfl

/-- Initially `H^{(0)} = 0` (`main.tex:373`). -/
theorem progH_zero (alg : HybridAlgorithm n 𝒜) : progH alg 0 (Nat.zero_le _) = 0 := by
  unfold progH progHk
  simp [HybridAlgorithm.psiMarked_zero_eq_psiZero]

/-- `H_k^{(t)} ≥ 0`. -/
theorem progHk_nonneg (alg : HybridAlgorithm n 𝒜) (k : Fin n) (t : ℕ) (ht : t ≤ alg.numQueries) :
    0 ≤ progHk alg k t ht :=
  sq_nonneg _

/-- `H^{(t)} ≥ 0`. -/
theorem progH_nonneg (alg : HybridAlgorithm n 𝒜) (t : ℕ) (ht : t ≤ alg.numQueries) :
    0 ≤ progH alg t ht := by
  unfold progH
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ progHk_nonneg alg k t ht) (Nat.cast_nonneg n)

/-! ### Claim 4 (`clm:progFinal`, `main.tex:377-397`) -/

/-- **Claim 4 (`clm:progFinal`, `main.tex:377-397`)**: If the algorithm distinguishes `x^(0)`
(outcome `false`) from every weight-1 input `x^(k)` (outcome `true`) with probability at least
`1 - ε`, then `H^{(τ)} ≥ 1 - 4 √ε`. -/
theorem progH_final_ge_of_detection (hn : 0 < n) (alg : HybridAlgorithm n Bool) {ε : ℝ}
    (h0 : 1 - ε ≤ alg.outputProbPseudoClassical (zeroInput n) false)
    (hk : ∀ k : Fin n, 1 - ε ≤ alg.outputProbPseudoClassical (marked k) true) :
    1 - 4 * Real.sqrt ε ≤ progH alg alg.numQueries le_rfl := by
  have hε_nonneg : 0 ≤ ε := by
    have hsum := alg.finalMeas.sum_densityProb (alg.finalStatePseudoClassical (zeroInput n))
    rw [(alg.isDensityMatrix_finalStatePseudoClassical (zeroInput n)).trace_eq_one,
      Complex.one_re, Fintype.sum_bool] at hsum
    have htr := alg.finalMeas.densityProb_nonneg
      (alg.isDensityMatrix_finalStatePseudoClassical (zeroInput n)).posSemidef true
    rw [alg.outputProbPseudoClassical_eq] at h0
    linarith
  have hk_bound : ∀ k : Fin n, 1 - 4 * Real.sqrt ε ≤ progHk alg k alg.numQueries le_rfl := by
    intro k
    by_cases hhalf : 1 / 2 ≤ ε
    · have hsq : 1 / 2 ≤ Real.sqrt ε ^ 2 := by rwa [Real.sq_sqrt hε_nonneg]
      have hrt : 1 / 4 ≤ Real.sqrt ε := by nlinarith [Real.sqrt_nonneg ε]
      linarith [progHk_nonneg alg k alg.numQueries le_rfl]
    · push Not at hhalf
      set ρ₀ := alg.finalStatePseudoClassical (zeroInput n)
      set ρk := alg.finalStatePseudoClassical (marked k)
      set ψ₀ := alg.psiZero alg.numQueries le_rfl
      set ψk := alg.psiMarked k alg.numQueries le_rfl
      have hρ₀_dm : IsDensityMatrix ρ₀ :=
        alg.isDensityMatrix_finalStatePseudoClassical (zeroInput n)
      have hρk_dm : IsDensityMatrix ρk := alg.isDensityMatrix_finalStatePseudoClassical (marked k)
      have hρ₀_pure : ρ₀ = pureState ψ₀ := by
        dsimp only [ρ₀]
        rw [alg.finalStatePseudoClassical_eq]
        exact alg.runState_pseudoClassical_zero alg.numQueries le_rfl
      have hρk_ge : (ρk - pureState ψk).PosSemidef := by
        dsimp only [ρk, ψk]
        rw [alg.finalStatePseudoClassical_eq, alg.psiMarked_eq_domPure]
        exact alg.posSemidef_runState_pseudoClassical_sub_pureState (marked k) alg.numQueries le_rfl
      have hsum_k := alg.finalMeas.sum_densityProb ρk
      rw [hρk_dm.trace_eq_one, Complex.one_re, Fintype.sum_bool] at hsum_k
      have hk_false : alg.finalMeas.densityProb ρk false ≤ ε := by
        have hk' : 1 - ε ≤ alg.finalMeas.densityProb ρk true := by
          simpa only [alg.outputProbPseudoClassical_eq] using hk k
        linarith
      have htd_lower : 1 - 2 * ε ≤ traceDistance ρ₀ ρk := by
        have hdiff := alg.finalMeas.abs_sum_densityProb_sub_le_traceDistance {false} hρ₀_dm hρk_dm
        simp only [Finset.sum_singleton] at hdiff
        have h0' : 1 - ε ≤ alg.finalMeas.densityProb ρ₀ false := by
          simpa only [alg.outputProbPseudoClassical_eq] using h0
        have hge : 1 - 2 * ε ≤ alg.finalMeas.densityProb ρ₀ false -
            alg.finalMeas.densityProb ρk false := by
          linarith
        exact hge.trans ((le_abs_self _).trans hdiff)
      have htd_upper : traceDistance ρ₀ ρk ≤ Real.sqrt (1 - rootFidelity ρ₀ ρk ^ 2) :=
        traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ₀_dm hρk_dm
      have hfid_lower : ‖inner ℂ ψ₀ ψk‖ ≤ rootFidelity ρ₀ ρk := by
        rw [hρ₀_pure]
        exact norm_inner_le_rootFidelity_of_pureState_le (alg.norm_psiZero alg.numQueries le_rfl)
          hρk_dm.posSemidef hρk_ge
      have h12 : 0 ≤ 1 - 2 * ε := by linarith
      have hsq1 : (1 - 2 * ε) ^ 2 ≤ 1 - rootFidelity ρ₀ ρk ^ 2 := by
        have htrans : 1 - 2 * ε ≤ Real.sqrt (1 - rootFidelity ρ₀ ρk ^ 2) :=
          htd_lower.trans htd_upper
        have hsq := mul_self_le_mul_self h12 htrans
        rw [Real.mul_self_sqrt] at hsq
        · linarith
        · by_contra hneg
          push Not at hneg
          rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at htrans
          linarith
      have hinner_sq : ‖inner ℂ ψ₀ ψk‖ ^ 2 ≤ 4 * ε := by
        have hf_sq : ‖inner ℂ ψ₀ ψk‖ ^ 2 ≤ rootFidelity ρ₀ ρk ^ 2 := by
          simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hfid_lower
        nlinarith [sq_nonneg ε]
      have hinner_le : ‖inner ℂ ψ₀ ψk‖ ≤ 2 * Real.sqrt ε := by
        have h2sq : (2 * Real.sqrt ε) ^ 2 = 4 * ε := by
          rw [mul_pow, Real.sq_sqrt hε_nonneg]; ring
        nlinarith [norm_nonneg (inner ℂ ψ₀ ψk), Real.sqrt_nonneg ε]
      have hre_le : (inner ℂ ψ₀ ψk).re ≤ ‖inner ℂ ψ₀ ψk‖ := Complex.re_le_norm _
      have hexp : ‖ψk - ψ₀‖ ^ 2 = ‖ψk‖ ^ 2 + ‖ψ₀‖ ^ 2 - 2 * (inner ℂ ψ₀ ψk).re := by
        have h := norm_sub_sq (𝕜 := ℂ) ψk ψ₀
        have hsymm : (inner ℂ ψk ψ₀).re = (inner ℂ ψ₀ ψk).re := by
          rw [← inner_conj_symm]; exact Complex.conj_re _
        change ‖ψk - ψ₀‖ ^ 2 = ‖ψk‖ ^ 2 - 2 * (inner ℂ ψk ψ₀).re + ‖ψ₀‖ ^ 2 at h
        linarith
      have hnorm0 : ‖ψ₀‖ = 1 := alg.norm_psiZero alg.numQueries le_rfl
      unfold progHk
      change 1 - 4 * Real.sqrt ε ≤ ‖ψk - ψ₀‖ ^ 2
      rw [hexp, hnorm0]
      nlinarith [sq_nonneg ‖ψk‖]
  unfold progH
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hn_pos]
  calc
    (1 - 4 * Real.sqrt ε) * (n : ℝ)
        = ∑ _k : Fin n, (1 - 4 * Real.sqrt ε) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k : Fin n, progHk alg k alg.numQueries le_rfl :=
            Finset.sum_le_sum fun k _ ↦ hk_bound k

/-! ### Claim 5 (`clm:progQ`, `main.tex:402-448`) -/

private theorem inner_proj_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P) (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ (P.toEuclideanLin ψ) φ = inner ℂ (P.toEuclideanLin ψ) (P.toEuclideanLin φ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm, dotProduct_comm (P.toEuclideanLin φ).ofLp]
  change star (P *ᵥ ψ.ofLp) ⬝ᵥ φ.ofLp = star (P *ᵥ ψ.ofLp) ⬝ᵥ (P *ᵥ φ.ofLp)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hH.eq, hP]

private theorem norm_sub_sub_proj_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P)
    (ψk ψ₀ : EuclideanSpace ℂ ι) :
    ‖((1 - P) : Matrix ι ι ℂ).toEuclideanLin ψk - ψ₀‖ ^ 2 - ‖ψk - ψ₀‖ ^ 2 =
      2 * (inner ℂ (P.toEuclideanLin ψk) (P.toEuclideanLin ψ₀)).re - ‖P.toEuclideanLin ψk‖ ^ 2 := by
  have hsub : ((1 - P) : Matrix ι ι ℂ).toEuclideanLin ψk - ψ₀ =
      (ψk - ψ₀) - P.toEuclideanLin ψk := by
    ext i
    change ((1 - P) *ᵥ ψk.ofLp) i - ψ₀.ofLp i = (ψk.ofLp i - ψ₀.ofLp i) - (P *ᵥ ψk.ofLp) i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply]
    ring
  rw [hsub]
  have hexp : ‖(ψk - ψ₀) - P.toEuclideanLin ψk‖ ^ 2 =
      ‖ψk - ψ₀‖ ^ 2 - 2 * (inner ℂ (ψk - ψ₀) (P.toEuclideanLin ψk)).re +
        ‖P.toEuclideanLin ψk‖ ^ 2 := norm_sub_sq (𝕜 := ℂ) (ψk - ψ₀) (P.toEuclideanLin ψk)
  have hinner_symm : (inner ℂ (ψk - ψ₀) (P.toEuclideanLin ψk)).re =
      (inner ℂ (P.toEuclideanLin ψk) (ψk - ψ₀)).re := by
    rw [← inner_conj_symm]; exact Complex.conj_re _
  have hinner_sub : inner ℂ (P.toEuclideanLin ψk) (ψk - ψ₀) =
      inner ℂ (P.toEuclideanLin ψk) (P.toEuclideanLin ψk) -
      inner ℂ (P.toEuclideanLin ψk) (P.toEuclideanLin ψ₀) := by
    rw [inner_sub_right, ← inner_proj_left hH hP ψk ψk, ← inner_proj_left hH hP ψk ψ₀]
  have hnorm_p : (inner ℂ (P.toEuclideanLin ψk) (P.toEuclideanLin ψk)).re =
      ‖P.toEuclideanLin ψk‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (P.toEuclideanLin ψk)).symm
  rw [hexp, hinner_symm, hinner_sub, Complex.sub_re, hnorm_p]
  ring

private theorem norm_sub_two_proj_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P)
    (ψk ψ₀ : EuclideanSpace ℂ ι) :
    ‖((1 - (2 : ℂ) • P) : Matrix ι ι ℂ).toEuclideanLin ψk - ψ₀‖ ^ 2 - ‖ψk - ψ₀‖ ^ 2 =
      4 * (inner ℂ (P.toEuclideanLin ψk) (P.toEuclideanLin ψ₀)).re := by
  have hsub : ((1 - (2 : ℂ) • P) : Matrix ι ι ℂ).toEuclideanLin ψk - ψ₀ =
      (ψk - ψ₀) - (2 : ℂ) • P.toEuclideanLin ψk := by
    ext i
    change ((1 - (2 : ℂ) • P) *ᵥ ψk.ofLp) i - ψ₀.ofLp i =
      (ψk.ofLp i - ψ₀.ofLp i) - 2 * (P *ᵥ ψk.ofLp) i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsub]
  have hexp : ‖(ψk - ψ₀) - (2 : ℂ) • P.toEuclideanLin ψk‖ ^ 2 =
      ‖ψk - ψ₀‖ ^ 2 - 2 * (inner ℂ (ψk - ψ₀) ((2 : ℂ) • P.toEuclideanLin ψk)).re +
        ‖(2 : ℂ) • P.toEuclideanLin ψk‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) (ψk - ψ₀) ((2 : ℂ) • P.toEuclideanLin ψk)
  have hnorm2 : ‖(2 : ℂ) • P.toEuclideanLin ψk‖ ^ 2 = 4 * ‖P.toEuclideanLin ψk‖ ^ 2 := by
    rw [norm_smul, Complex.norm_ofNat, mul_pow]; ring
  have hinner2 : (inner ℂ (ψk - ψ₀) ((2 : ℂ) • P.toEuclideanLin ψk)).re =
      2 * (inner ℂ (P.toEuclideanLin ψk) (ψk - ψ₀)).re := by
    rw [inner_smul_right, Complex.mul_re]
    have hre2 : (2 : ℂ).re = 2 := by norm_num
    have him2 : (2 : ℂ).im = 0 := by norm_num
    rw [hre2, him2, zero_mul, sub_zero]
    congr 1
    rw [← inner_conj_symm]
    exact Complex.conj_re _
  have hinner_sub : inner ℂ (P.toEuclideanLin ψk) (ψk - ψ₀) =
      inner ℂ (P.toEuclideanLin ψk) (P.toEuclideanLin ψk) -
      inner ℂ (P.toEuclideanLin ψk) (P.toEuclideanLin ψ₀) := by
    rw [inner_sub_right, ← inner_proj_left hH hP ψk ψk, ← inner_proj_left hH hP ψk ψ₀]
  have hnorm_p : (inner ℂ (P.toEuclideanLin ψk) (P.toEuclideanLin ψk)).re =
      ‖P.toEuclideanLin ψk‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (P.toEuclideanLin ψk)).symm
  rw [hexp, hnorm2, hinner2, hinner_sub, Complex.sub_re, hnorm_p]
  ring

/-- **Claim 5 (`clm:progQ`, pseudo-classical case, `main.tex:402-430`)**:
If step `t ∈ T_c`, then `H^{(t+1)} ≤ H^{(t)} + 1 / n`. -/
theorem progH_step_pseudoClassical (hn : 0 < n) (alg : HybridAlgorithm n 𝒜)
    (t : ℕ) (ht : t + 1 ≤ alg.numQueries)
    (hc : alg.isClassical ⟨t, Nat.lt_of_succ_le ht⟩ = true) :
    progH alg (t + 1) ht ≤ progH alg t (Nat.le_of_succ_le ht) + 1 / (n : ℝ) := by
  have ht' : t < alg.numQueries := Nat.lt_of_succ_le ht
  have ht0 : t ≤ alg.numQueries := Nat.le_of_succ_le ht
  set ψ₀ := alg.psiZero t ht0
  have hstep : ∀ k : Fin n,
      progHk alg k (t + 1) ht - progHk alg k t ht0 ≤ ‖(indexProj k).toEuclideanLin ψ₀‖ ^ 2 := by
    intro k
    set ψk := alg.psiMarked k t ht0
    have hdiff : progHk alg k (t + 1) ht =
        ‖((1 - indexProj k) : Matrix _ _ ℂ).toEuclideanLin ψk - ψ₀‖ ^ 2 := by
      unfold progHk
      rw [alg.psiMarked_eq_domPure, alg.psiZero_eq_domPure,
        alg.domPure_succ_classical (marked k) t ht hc,
        alg.domPure_succ_classical (zeroInput n) t ht hc,
        ← map_sub, norm_unitary_toEuclideanLin (alg.unitary_mem ⟨t, ht'⟩),
        ← HybridAlgorithm.castState_sub, HybridAlgorithm.norm_castState]
      rw [← alg.psiMarked_eq_domPure, ← alg.psiZero_eq_domPure]
      have hfac :
          (liftedPseudoClassicalKraus (marked k) false).toEuclideanLin ψk -
            (liftedPseudoClassicalKraus (zeroInput n) false).toEuclideanLin ψ₀ =
          (liftedPseudoClassicalKraus (zeroInput n) false).toEuclideanLin
            (((1 - indexProj k) : Matrix _ _ ℂ).toEuclideanLin ψk - ψ₀) := by
        rw [map_sub]
        congr 1
        ext p
        change (liftedPseudoClassicalKraus (marked k) false *ᵥ ψk.ofLp) p =
          (liftedPseudoClassicalKraus (zeroInput n) false *ᵥ ((1 - indexProj k) *ᵥ ψk.ofLp)) p
        rw [Matrix.mulVec_mulVec, liftedPseudoClassicalKraus_marked_eq]
      rw [hfac, norm_liftedPseudoClassicalKraus_zero]
    rw [hdiff]
    unfold progHk
    change ‖((1 - indexProj k) : Matrix _ _ ℂ).toEuclideanLin ψk - ψ₀‖ ^ 2 - ‖ψk - ψ₀‖ ^ 2 ≤ _
    rw [norm_sub_sub_proj_sq (indexProj_isHermitian k) (indexProj_mul_self k)]
    have hcs : (inner ℂ ((indexProj k).toEuclideanLin ψk) ((indexProj k).toEuclideanLin ψ₀)).re ≤
        ‖(indexProj k).toEuclideanLin ψk‖ * ‖(indexProj k).toEuclideanLin ψ₀‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    nlinarith [sq_nonneg (‖(indexProj k).toEuclideanLin ψk‖ - ‖(indexProj k).toEuclideanLin ψ₀‖)]
  have hsum_le :
      ∑ k : Fin n, (progHk alg k (t + 1) ht - progHk alg k t ht0) ≤ 1 := by
    calc
      ∑ k : Fin n, (progHk alg k (t + 1) ht - progHk alg k t ht0)
          ≤ ∑ k : Fin n, ‖(indexProj k).toEuclideanLin ψ₀‖ ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ‖ψ₀‖ ^ 2 := sum_norm_sq_indexProj ψ₀
      _ = 1 := by rw [alg.norm_psiZero t ht0, one_pow]
  rw [Finset.sum_sub_distrib] at hsum_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold progH
  rw [← add_div, div_le_div_iff_of_pos_right hn_pos]
  linarith

/-- **Claim 5 (`clm:progQ`, quantum case, `main.tex:402-448`)**:
If step `t ∈ T_q`, then `H^{(t+1)} ≤ H^{(t)} + 4 / √n`. -/
theorem progH_step_quantum (hn : 0 < n) (alg : HybridAlgorithm n 𝒜)
    (t : ℕ) (ht : t + 1 ≤ alg.numQueries)
    (hq : alg.isClassical ⟨t, Nat.lt_of_succ_le ht⟩ = false) :
    progH alg (t + 1) ht ≤ progH alg t (Nat.le_of_succ_le ht) + 4 / Real.sqrt (n : ℝ) := by
  have ht' : t < alg.numQueries := Nat.lt_of_succ_le ht
  have ht0 : t ≤ alg.numQueries := Nat.le_of_succ_le ht
  set ψ₀ := alg.psiZero t ht0
  set q := alg.targetQubit ⟨t, ht'⟩ hq
  have hstep : ∀ k : Fin n,
      progHk alg k (t + 1) ht - progHk alg k t ht0 ≤
        4 * ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ := by
    intro k
    set ψk := alg.psiMarked k t ht0
    have hdiff : progHk alg k (t + 1) ht =
        ‖((1 - (2 : ℂ) • liftedQuantumProj k q) : Matrix _ _ ℂ).toEuclideanLin ψk - ψ₀‖ ^ 2 := by
      unfold progHk
      rw [alg.psiMarked_eq_domPure, alg.psiZero_eq_domPure,
        alg.domPure_succ_quantum (marked k) t ht hq,
        alg.domPure_succ_quantum (zeroInput n) t ht hq,
        ← map_sub, norm_unitary_toEuclideanLin (alg.unitary_mem ⟨t, ht'⟩),
        ← HybridAlgorithm.castState_sub, HybridAlgorithm.norm_castState,
        liftedQuantumOracleMatrix_zero, liftedQuantumOracleMatrix_marked_eq]
      rw [← alg.psiMarked_eq_domPure, ← alg.psiZero_eq_domPure]
      have h1 : (1 : Matrix _ _ ℂ).toEuclideanLin ψ₀ = ψ₀ := by
        ext p
        change (1 *ᵥ ψ₀.ofLp) p = ψ₀.ofLp p
        rw [Matrix.one_mulVec]
      change ‖((1 - (2 : ℂ) • liftedQuantumProj k q) : Matrix _ _ ℂ).toEuclideanLin ψk -
        (1 : Matrix _ _ ℂ).toEuclideanLin ψ₀‖ ^ 2 = _
      rw [h1]
    rw [hdiff]
    unfold progHk
    change ‖((1 - (2 : ℂ) • liftedQuantumProj k q) : Matrix _ _ ℂ).toEuclideanLin ψk - ψ₀‖ ^ 2 -
      ‖ψk - ψ₀‖ ^ 2 ≤ _
    rw [norm_sub_two_proj_sq (liftedQuantumProj_isHermitian k q) (liftedQuantumProj_mul_self k q)]
    have hcs : (inner ℂ ((liftedQuantumProj k q).toEuclideanLin ψk)
          ((liftedQuantumProj k q).toEuclideanLin ψ₀)).re ≤
        ‖(liftedQuantumProj k q).toEuclideanLin ψk‖ *
          ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hle1 : ‖(liftedQuantumProj k q).toEuclideanLin ψk‖ ≤ 1 :=
      (norm_proj_le (liftedQuantumProj_isHermitian k q) (liftedQuantumProj_mul_self k q) ψk).trans
        (alg.norm_psiMarked_le_one k t ht0)
    nlinarith [norm_nonneg ((liftedQuantumProj k q).toEuclideanLin ψ₀)]
  have hsum_le :
      ∑ k : Fin n, (progHk alg k (t + 1) ht - progHk alg k t ht0) ≤ 4 * Real.sqrt (n : ℝ) := by
    have hcs := sum_sqrt_le_sqrt_card_mul_sqrt_sum (Finset.univ : Finset (Fin n))
      (a := fun k ↦ ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    simp only [Real.sqrt_sq (norm_nonneg _), Finset.card_univ, Fintype.card_fin] at hcs
    have hsum_gamma : ∑ k : Fin n, ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ ^ 2 ≤ 1 := by
      calc
        ∑ k : Fin n, ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ ^ 2
            ≤ ‖ψ₀‖ ^ 2 := sum_norm_sq_liftedQuantumProj_le q ψ₀
        _ = 1 := by rw [alg.norm_psiZero t ht0, one_pow]
    have hsqrt_le :
        Real.sqrt (∑ k : Fin n, ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ ^ 2) ≤ 1 := by
      calc
        Real.sqrt (∑ k : Fin n, ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ ^ 2)
            ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsum_gamma
        _ = 1 := Real.sqrt_one
    calc
      ∑ k : Fin n, (progHk alg k (t + 1) ht - progHk alg k t ht0)
          ≤ ∑ k : Fin n, 4 * ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ :=
              Finset.sum_le_sum fun k _ ↦ hstep k
      _ = 4 * ∑ k : Fin n, ‖(liftedQuantumProj k q).toEuclideanLin ψ₀‖ :=
              (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (Real.sqrt (n : ℝ) * 1) := by
              nlinarith [Real.sqrt_nonneg (n : ℝ)]
      _ = 4 * Real.sqrt (n : ℝ) := by ring
  rw [Finset.sum_sub_distrib] at hsum_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hrew : 4 / Real.sqrt (n : ℝ) = (4 * Real.sqrt (n : ℝ)) / (n : ℝ) := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr hn_pos).ne' hn_pos.ne']
    nlinarith
  unfold progH
  rw [hrew, ← add_div, div_le_div_iff_of_pos_right hn_pos]
  linarith

/-- Telescoped upper bound on the progress function `H^{(t)}` after `t` queries. -/
theorem progH_le_queries (hn : 0 < n) (alg : HybridAlgorithm n 𝒜) (t : ℕ)
    (ht : t ≤ alg.numQueries) :
    progH alg t ht ≤
      (classicalCountBefore alg.isClassical t : ℝ) / (n : ℝ) +
      4 * ((t - classicalCountBefore alg.isClassical t : ℕ) : ℝ) / Real.sqrt (n : ℝ) := by
  induction t with
  | zero =>
      rw [progH_zero, classicalCountBefore_zero]
      simp
  | succ t ih =>
      have ht' : t < alg.numQueries := Nat.lt_of_succ_le ht
      have ht0 : t ≤ alg.numQueries := Nat.le_of_succ_le ht
      have hih := ih ht0
      have hc_le : classicalCountBefore alg.isClassical t ≤ t :=
        classicalCountBefore_le alg.isClassical t
      cases hc : alg.isClassical ⟨t, ht'⟩
      · have hstep := progH_step_quantum hn alg t ht hc
        have hcc : classicalCountBefore alg.isClassical (t + 1) =
            classicalCountBefore alg.isClassical t := by
          rw [classicalCountBefore_succ alg.isClassical t ht', hc]; simp
        have hsub : t + 1 - classicalCountBefore alg.isClassical (t + 1) =
            (t - classicalCountBefore alg.isClassical t) + 1 := by omega
        rw [hsub, hcc]
        push_cast
        rw [mul_add, mul_one, add_div]
        linarith
      · have hstep := progH_step_pseudoClassical hn alg t ht hc
        have hcc : classicalCountBefore alg.isClassical (t + 1) =
            classicalCountBefore alg.isClassical t + 1 := by
          rw [classicalCountBefore_succ alg.isClassical t ht', hc]; simp
        have hsub : t + 1 - classicalCountBefore alg.isClassical (t + 1) =
            t - classicalCountBefore alg.isClassical t := by omega
        rw [hsub, hcc]
        push_cast
        rw [add_div]
        linarith

/-- Final upper bound `H^{(τ)} ≤ τ_c / n + 4 τ_q / √n` (`main.tex:373-448`). -/
theorem progH_final_le (hn : 0 < n) (alg : HybridAlgorithm n 𝒜) :
    progH alg alg.numQueries le_rfl ≤
      (alg.numClassical : ℝ) / (n : ℝ) + 4 * (alg.numQuantum : ℝ) / Real.sqrt (n : ℝ) := by
  have h := progH_le_queries hn alg alg.numQueries le_rfl
  rw [alg.classicalCountBefore_numQueries] at h
  have hq : alg.numQueries - alg.numClassical = alg.numQuantum := by
    have hsum := alg.numClassical_add_numQuantum
    omega
  rwa [hq] at h

/-! ### Theorem 3 (`thm:mainTechADec`, `main.tex:358-361`) -/

/-- **Theorem 3 (`thm:mainTechADec`, pseudo-classical version, `main.tex:358-361`)**:
Suppose a hybrid algorithm makes `τ_c` pseudo-classical queries and `τ_q` quantum queries, and
distinguishes whether the Hamming weight of the input is `0` or `1` with probability at least
`1 - ε`. Then `τ_c + 4 √n · τ_q ≥ n (1 - 4 √ε)`. -/
theorem detection_query_lower_bound_pseudoClassical (hn : 0 < n) (alg : HybridAlgorithm n Bool)
    {ε : ℝ}
    (h0 : 1 - ε ≤ alg.outputProbPseudoClassical (zeroInput n) false)
    (hk : ∀ k : Fin n, 1 - ε ≤ alg.outputProbPseudoClassical (marked k) true) :
    (n : ℝ) * (1 - 4 * Real.sqrt ε) ≤
      (alg.numClassical : ℝ) + 4 * Real.sqrt (n : ℝ) * (alg.numQuantum : ℝ) := by
  have hlow := progH_final_ge_of_detection hn alg h0 hk
  have hhigh := progH_final_le hn alg
  have hchain : 1 - 4 * Real.sqrt ε ≤
      (alg.numClassical : ℝ) / (n : ℝ) + 4 * (alg.numQuantum : ℝ) / Real.sqrt (n : ℝ) :=
    hlow.trans hhigh
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmul := mul_le_mul_of_nonneg_left hchain hn_pos.le
  have h1 : (n : ℝ) * ((alg.numClassical : ℝ) / (n : ℝ)) = (alg.numClassical : ℝ) :=
    mul_div_cancel₀ _ hn_pos.ne'
  have h2 : (n : ℝ) * (4 * (alg.numQuantum : ℝ) / Real.sqrt (n : ℝ)) =
      4 * Real.sqrt (n : ℝ) * (alg.numQuantum : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    field_simp [hsqrt_pos.ne']
    nlinarith
  rw [mul_add, h1, h2] at hmul
  exact hmul

/-- **Theorem 3 (`thm:mainTechADec`, classical version, `main.tex:358-361`)**:
The same query lower bound for hybrid algorithms making `τ_c` classical queries and `τ_q`
quantum queries. -/
theorem detection_query_lower_bound_classical (hn : 0 < n) (alg : HybridAlgorithm n Bool)
    {ε : ℝ}
    (h0 : 1 - ε ≤ alg.outputProbClassical (zeroInput n) false)
    (hk : ∀ k : Fin n, 1 - ε ≤ alg.outputProbClassical (marked k) true) :
    (n : ℝ) * (1 - 4 * Real.sqrt ε) ≤
      (alg.numClassical : ℝ) + 4 * Real.sqrt (n : ℝ) * (alg.numQuantum : ℝ) := by
  obtain ⟨alg', _, hc, hq, hprob⟩ := exists_pseudoClassical_simulating_classical alg
  rw [← hc, ← hq]
  exact detection_query_lower_bound_pseudoClassical hn alg'
    (by rwa [hprob]) (fun k ↦ by rw [hprob]; exact hk k)

end Papers.arxiv_2202_11443
