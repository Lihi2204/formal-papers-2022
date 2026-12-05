module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, David R. M.
   Arvidsson-Shukur, "Only Classical Parameterised States have Optimal Measurements under Least
   Squares Loss", arXiv:2205.14142, https://arxiv.org/abs/2205.14142, DOI:
   https://doi.org/10.22331/q-2023-05-11-998. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14142.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Optimality of Eigenbasis Measurements for Classical Parameterised States

This module formalizes Theorem 3.1 (`thm:clas_optimal`) and the concrete physical examples from
Section 3 of *Only Classical Parameterised States have Optimal Measurements under Least Squares
Loss* (`arXiv:2205.14142`).

## Main results

* `basisPOVM_isOptimal_of_classical` (Theorem 3.1 / `thm:clas_optimal`): if
  `ρ(θ) = ∑ i, p_i(θ) |i⟩⟨i|` for a fixed orthonormal basis `{|i⟩}` and probability weights
  `p_i(θ)`, and `L(·, θ)` is convex on `Θ`, then the projective measurement `M = {|i⟩⟨i|}` is
  optimal.
* `classical_state_has_optimal_measurement`: existential formulation of Theorem 3.1.
* `thermalState_isClassical`, `depolarizingState_isClassical`,
  `thermalState_has_optimal_measurement_leastSquares`, `depolarizingState_basisPOVM_isOptimal`,
  `depolarizingState_has_optimal_measurement_leastSquares`,
  `qubitDepolarizing_has_optimal_measurement`, `qubitDepolarizing_computationalBasis_isOptimal`:
  Section 3 physical examples (thermal states, Eq. (7), and depolarising noise on a pure state,
  Eq. (8)) and concrete optimality witnesses for Theorem 3.1.
* `machZehnderState_not_classical`: the Mach-Zehnder pure state (Eq. (9)) on `[0, 2π)` is not
  classical, providing an explicit non-classical family for Section 3.
-/

public section

namespace Papers.arxiv_2205_14142

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder

/-- **Theorem 3.1 (`thm:clas_optimal`, explicit basis form)**: if `ρ(θ) = ∑ i, p_i(θ) |i⟩⟨i|`
in a fixed `θ`-independent orthonormal basis `b`, and `L(·, θ)` is convex on `Θ` for every
`θ ∈ Θ`, then the projective measurement `basisPOVM b = {|i⟩⟨i|}` is optimal. -/
theorem basisPOVM_isOptimal_of_classical {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {ρ : E → Matrix ι ι ℂ} {Θ : Set E} {L : E → E → ℝ}
    (hL : ∀ θ ∈ Θ, ConvexOn ℝ Θ (fun x => L x θ))
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (p : E → ι → ℝ)
    (hρ : ∀ θ ∈ Θ, (∀ i, 0 ≤ p θ i) ∧ (∑ i, p θ i = 1) ∧
      ρ θ = ∑ i, (p θ i : ℂ) • pureState (b i)) :
    IsOptimalMeasurement ρ Θ L (basisPOVM b) := by
  intro n F estF hF
  let m : Fin n → ι → ℝ := fun k i => F.densityProb (pureState (b i)) k
  have hm_nn : ∀ k i, 0 ≤ m k i := fun k i =>
    F.densityProb_nonneg (posSemidef_pureState (b i)) k
  have hm_sum : ∀ i, ∑ k, m k i = 1 := fun i => by
    change ∑ k, F.densityProb (pureState (b i)) k = 1
    rw [F.sum_densityProb, trace_pureState, b.orthonormal.1 i, one_pow, Complex.ofReal_one,
      Complex.one_re]
  let estM : ι → E := fun i => ∑ k, m k i • estF k
  have hM_mem : ∀ i, estM i ∈ Θ := fun i => by
    have hex : ∃ k : Fin n, m k i ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : ∑ k, m k i = 0 := Finset.sum_eq_zero fun k _ => h k
      linarith [hm_sum i]
    obtain ⟨k₀, _⟩ := hex
    have hΘ : Convex ℝ Θ := (hL (estF k₀) (hF k₀)).1
    exact hΘ.sum_mem (fun k _ => hm_nn k i) (hm_sum i) (fun k _ => hF k)
  refine ⟨estM, hM_mem, fun θ hθ => ?_⟩
  obtain ⟨hp_nn, _, hρ_eq⟩ := hρ θ hθ
  have hprob_M : ∀ i, (basisPOVM b).densityProb (ρ θ) i = p θ i := fun i => by
    rw [hρ_eq, basisPOVM_densityProb_sum_pureState]
  have hprob_F : ∀ k, F.densityProb (ρ θ) k = ∑ i, p θ i * m k i := fun k => by
    rw [hρ_eq]
    simp only [POVM.densityProb, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
    rfl
  calc
    quantumRisk ρ L (basisPOVM b) estM θ
        = ∑ i, p θ i * L (∑ k, m k i • estF k) θ := by
            simp only [quantumRisk_eq_sum, hprob_M, estM]
    _ ≤ ∑ i, p θ i * ∑ k, m k i * L (estF k) θ := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left
              ((hL θ hθ).map_sum_le (fun k _ => hm_nn k i) (hm_sum i) (fun k _ => hF k))
              (hp_nn i)
    _ = ∑ i, ∑ k, p θ i * (m k i * L (estF k) θ) := by
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ k, ∑ i, p θ i * (m k i * L (estF k) θ) := Finset.sum_comm
    _ = ∑ k, (∑ i, p θ i * m k i) * L (estF k) θ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
    _ = quantumRisk ρ L F estF θ := by
            simp only [quantumRisk_eq_sum, hprob_F]

/-- **Theorem 3.1 (`thm:clas_optimal`)**: every classical parameterised state on `Θ` admits an
optimal measurement for any loss function convex in its first argument on `Θ`. -/
theorem classical_state_has_optimal_measurement {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {ρ : E → Matrix ι ι ℂ} {Θ : Set E} {L : E → E → ℝ}
    (hL : ∀ θ ∈ Θ, ConvexOn ℝ Θ (fun x => L x θ))
    (hclas : IsClassicalState ρ Θ) :
    ∃ M : POVM ι ι, IsOptimalMeasurement ρ Θ L M := by
  obtain ⟨b, p, hp⟩ := hclas
  exact ⟨basisPOVM b, basisPOVM_isOptimal_of_classical hL b p hp⟩

/-! ### Section 3 examples and non-vacuity witnesses -/

/-- Thermal Gibbs state `ρ(β) = e^{-β H} / Tr(e^{-β H})` for a Hermitian Hamiltonian `H`
(Section 3, Eq. (7)). -/
@[expose] noncomputable def thermalState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (β : ℝ) : Matrix ι ι ℂ :=
  ((∑ i, Real.exp (-β * hH.eigenvalues i))⁻¹ : ℂ) •
    ∑ i, (Real.exp (-β * hH.eigenvalues i) : ℂ) • pureState (hH.eigenvectorBasis i)

/-- Every thermal state `ρ(β) = e^{-β H} / Tr(e^{-β H})` on a nonempty finite-dimensional space is
a classical parameterised state in the energy eigenbasis (Section 3, Eq. (7)). -/
theorem thermalState_isClassical {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (Θ : Set ℝ) :
    IsClassicalState (thermalState H hH) Θ := by
  refine ⟨hH.eigenvectorBasis,
    fun β i => Real.exp (-β * hH.eigenvalues i) / ∑ j, Real.exp (-β * hH.eigenvalues j),
    fun β _ => ?_⟩
  have hZpos : 0 < ∑ j : ι, Real.exp (-β * hH.eigenvalues j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun i => div_nonneg (Real.exp_pos _).le hZpos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hZpos.ne']
  · simp only [thermalState, Finset.smul_sum, smul_smul, div_eq_inv_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_sum]

/-- Depolarising noise acting on a pure state `|ψ⟩` with probability `p`:
`ρ(p) = (1 - p)|ψ⟩⟨ψ| + (p / d) I` (Section 3, Eq. (8)). -/
@[expose] noncomputable def depolarizingState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (p : ℝ) : Matrix ι ι ℂ :=
  ((1 - p : ℝ) : ℂ) • pureState ψ + ((p / (Fintype.card ι : ℝ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)

/-- Depolarising noise `ρ(p) = (1 - p)|ψ⟩⟨ψ| + (p/d) I` on `[0, 1]` is classical in any
orthonormal basis containing `|ψ⟩` (Section 3, Eq. (8)). -/
theorem depolarizingState_isClassical {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (i₀ : ι) :
    IsClassicalState (depolarizingState (b i₀)) (Set.Icc (0 : ℝ) 1) := by
  let d : ℝ := Fintype.card ι
  have hd_pos : 0 < d := by
    have : Nonempty ι := ⟨i₀⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨b, fun p i => (if i = i₀ then 1 - p else 0) + p / d, fun p hp => ?_⟩
  have h0 : 0 ≤ p := hp.1
  have h1 : p ≤ 1 := hp.2
  refine ⟨fun i => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> positivity
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul : d * (p / d) = p := mul_div_cancel₀ p hd_pos.ne'
    change 1 - p + d * (p / d) = 1
    linarith
  · have hsum_one : ∑ i : ι, pureState (b i) = (1 : Matrix ι ι ℂ) := (basisPOVM b).sum_effect
    rw [depolarizingState, ← hsum_one, Finset.smul_sum]
    simp only [Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi

private theorem convexOn_leastSquaresLoss {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Θ : Set E} (hΘ : Convex ℝ Θ) (θ : E) :
    ConvexOn ℝ Θ (fun x => leastSquaresLoss x θ) := by
  refine ⟨hΘ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [leastSquaresLoss_eq_norm_sq, smul_eq_mul]
  have hdiff : a • x + b • y - θ = a • (x - θ) + b • (y - θ) := by
    calc a • x + b • y - θ = a • x + b • y - (a + b) • θ := by rw [hab, one_smul]
      _ = a • (x - θ) + b • (y - θ) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
  have hcs : inner ℝ (x - θ) (y - θ) ≤ ‖x - θ‖ * ‖y - θ‖ := real_inner_le_norm _ _
  have h2ab : 0 ≤ 2 * (a * b) := by positivity
  have hid : (a * ‖x - θ‖) ^ 2 + 2 * (a * b) * (‖x - θ‖ * ‖y - θ‖) + (b * ‖y - θ‖) ^ 2 =
      (a * ‖x - θ‖ + b * ‖y - θ‖) ^ 2 := by ring
  have hsq : (a * ‖x - θ‖ + b * ‖y - θ‖) ^ 2 ≤ a * ‖x - θ‖ ^ 2 + b * ‖y - θ‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x - θ‖ - ‖y - θ‖), mul_nonneg ha hb]
  nlinarith [mul_le_mul_of_nonneg_left hcs h2ab]

/-- Concrete optimality witness for Theorem 3.1 (`classical_state_has_optimal_measurement`): every
thermal Gibbs state `thermalState H hH` on a convex parameter set `Θ ⊆ ℝ` admits an optimal
measurement under least-squares loss. -/
theorem thermalState_has_optimal_measurement_leastSquares {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (Θ : Set ℝ) (hΘ : Convex ℝ Θ) :
    ∃ M : POVM ι ι, IsOptimalMeasurement (thermalState H hH) Θ leastSquaresLoss M :=
  classical_state_has_optimal_measurement (fun θ _ => convexOn_leastSquaresLoss hΘ θ)
    (thermalState_isClassical H hH Θ)

/-- Depolarising noise `ρ(p) = (1 - p)|ψ⟩⟨ψ| + (p/d) I` on `[0, 1]` has `basisPOVM b` as an
optimal measurement under least-squares loss whenever `|ψ⟩ = b i₀` (Section 3, Eq. (8)). -/
theorem depolarizingState_basisPOVM_isOptimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (i₀ : ι) :
    IsOptimalMeasurement (depolarizingState (b i₀)) (Set.Icc (0 : ℝ) 1) leastSquaresLoss
      (basisPOVM b) := by
  let d : ℝ := Fintype.card ι
  have hd_pos : 0 < d := by
    have : Nonempty ι := ⟨i₀⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  refine basisPOVM_isOptimal_of_classical
    (fun θ _ => convexOn_leastSquaresLoss (convex_Icc 0 1) θ) b
    (fun p i => (if i = i₀ then 1 - p else 0) + p / d) fun p hp => ?_
  have h0 : 0 ≤ p := hp.1
  have h1 : p ≤ 1 := hp.2
  refine ⟨fun i => ?_, ?_, ?_⟩
  · split_ifs
    · linarith [div_nonneg h0 hd_pos.le]
    · exact add_nonneg le_rfl (div_nonneg h0 hd_pos.le)
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul : d * (p / d) = p := mul_div_cancel₀ p hd_pos.ne'
    change 1 - p + d * (p / d) = 1
    linarith
  · have hsum_one : ∑ i : ι, pureState (b i) = (1 : Matrix ι ι ℂ) := (basisPOVM b).sum_effect
    rw [depolarizingState, ← hsum_one, Finset.smul_sum]
    simp only [Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi

/-- Existential optimality witness for depolarising noise `depolarizingState (b i₀)` on `[0, 1]`
under least-squares loss. -/
theorem depolarizingState_has_optimal_measurement_leastSquares {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (i₀ : ι) :
    ∃ M : POVM ι ι,
      IsOptimalMeasurement (depolarizingState (b i₀)) (Set.Icc (0 : ℝ) 1) leastSquaresLoss M :=
  ⟨basisPOVM b, depolarizingState_basisPOVM_isOptimal b i₀⟩

/-- Concrete qubit witness for Theorem 3.1: depolarising noise on `|0⟩` admits the computational
basis measurement `basisPOVM (EuclideanSpace.basisFun (Fin 2) ℂ)` as an optimal measurement on
`[0, 1]` under least-squares loss. -/
theorem qubitDepolarizing_computationalBasis_isOptimal :
    IsOptimalMeasurement
      (depolarizingState (EuclideanSpace.basisFun (Fin 2) ℂ 0))
      (Set.Icc (0 : ℝ) 1) leastSquaresLoss
      (basisPOVM (EuclideanSpace.basisFun (Fin 2) ℂ)) :=
  depolarizingState_basisPOVM_isOptimal (EuclideanSpace.basisFun (Fin 2) ℂ) 0

/-- Concrete existential witness for Theorem 3.1 (`classical_state_has_optimal_measurement`) on a
qubit under depolarising noise. -/
theorem qubitDepolarizing_has_optimal_measurement :
    ∃ M : POVM (Fin 2) (Fin 2),
      IsOptimalMeasurement
        (depolarizingState (EuclideanSpace.basisFun (Fin 2) ℂ 0))
        (Set.Icc (0 : ℝ) 1) leastSquaresLoss M :=
  ⟨basisPOVM (EuclideanSpace.basisFun (Fin 2) ℂ), qubitDepolarizing_computationalBasis_isOptimal⟩

/-- Concrete witness example directly instantiating `classical_state_has_optimal_measurement`
(Theorem 3.1) for qubit depolarising noise on `[0, 1]` under least-squares loss. -/
example :
    ∃ M : POVM (Fin 2) (Fin 2),
      IsOptimalMeasurement
        (depolarizingState (EuclideanSpace.basisFun (Fin 2) ℂ 0))
        (Set.Icc (0 : ℝ) 1) leastSquaresLoss M :=
  classical_state_has_optimal_measurement
    (fun θ _ => convexOn_leastSquaresLoss (convex_Icc (0 : ℝ) 1) θ)
    (depolarizingState_isClassical (EuclideanSpace.basisFun (Fin 2) ℂ) 0)

/-- The Mach-Zehnder pure state `|ψ(θ)⟩ = (|0⟩ + e^{iθ} |1⟩) / √2` (Section 3, Eq. (9)). -/
@[expose] noncomputable def machZehnderKet (θ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2
    ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * θ)]

/-- The Mach-Zehnder density matrix `ρ(θ) = |ψ(θ)⟩⟨ψ(θ)|` (Section 3, Eq. (9)). -/
@[expose] noncomputable def machZehnderState (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pureState (machZehnderKet θ)

theorem isDensityMatrix_machZehnderState (θ : ℝ) :
    IsDensityMatrix (machZehnderState θ) := by
  apply isDensityMatrix_pureState
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [machZehnderKet, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The Mach-Zehnder states at `θ = 0` and `θ = π / 2` do not commute, hence the Mach-Zehnder
family on `[0, 2π)` is not classical (Section 3). -/
theorem machZehnderState_not_commute :
    ¬ Commute (machZehnderState 0) (machZehnderState (Real.pi / 2)) := by
  intro hcomm
  have hent := congrFun (congrFun hcomm.eq 0) 0
  simp only [machZehnderState, pureState_apply, Matrix.mul_apply, Fin.sum_univ_two,
    machZehnderKet, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_div, Complex.ofReal_ofNat] at hent
  have hexp : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    rw [mul_comm, Complex.exp_pi_div_two_mul_I]
  rw [hexp] at hent
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp
  have hstI : star (Complex.I : ℂ) = -Complex.I := by simp
  simp only [star_mul', hst, hstI] at hent
  have him := congrArg Complex.im hent
  have hsqrt : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.inv_re, Complex.inv_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, Complex.normSq_ofReal] at him
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := hpos.ne'
  field_simp [hne] at him
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The Mach-Zehnder family on `[0, 2π)` is not classical. -/
theorem machZehnderState_not_classical :
    ¬ IsClassicalState machZehnderState (Set.Ico 0 (2 * Real.pi)) := by
  intro hclas
  rw [isClassicalState_iff_unitary_diagonal] at hclas
  obtain ⟨U, hU, p, hp⟩ := hclas
  have h0 : (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_rfl, by positivity [Real.pi_pos]⟩
  have hpi : Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hd0 := (hp 0 h0).2.2
  have hdpi := (hp (Real.pi / 2) hpi).2.2
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hrec (θ : ℝ) (hθ : Uᴴ * machZehnderState θ * U = diagonal (fun i => (p θ i : ℂ))) :
      machZehnderState θ = U * diagonal (fun i => (p θ i : ℂ)) * Uᴴ := by
    calc machZehnderState θ = (U * Uᴴ) * machZehnderState θ * (U * Uᴴ) := by
            rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * machZehnderState θ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => (p θ i : ℂ)) * Uᴴ := by rw [hθ]
  apply machZehnderState_not_commute
  rw [Commute, SemiconjBy, hrec 0 hd0, hrec (Real.pi / 2) hdpi]
  calc
    U * diagonal (fun i => (p 0 i : ℂ)) * Uᴴ *
        (U * diagonal (fun i => (p (Real.pi / 2) i : ℂ)) * Uᴴ)
        = U * (diagonal (fun i => (p 0 i : ℂ)) * (Uᴴ * U) *
            diagonal (fun i => (p (Real.pi / 2) i : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => (p 0 i : ℂ)) *
            diagonal (fun i => (p (Real.pi / 2) i : ℂ))) * Uᴴ := by
              rw [hUU', Matrix.mul_one]
    _ = U * (diagonal (fun i => (p (Real.pi / 2) i : ℂ)) *
            diagonal (fun i => (p 0 i : ℂ))) * Uᴴ := by
              rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
              congr 3; ext i; ring
    _ = U * (diagonal (fun i => (p (Real.pi / 2) i : ℂ)) * (Uᴴ * U) *
            diagonal (fun i => (p 0 i : ℂ))) * Uᴴ := by
              rw [hUU', Matrix.mul_one]
    _ = U * diagonal (fun i => (p (Real.pi / 2) i : ℂ)) * Uᴴ *
        (U * diagonal (fun i => (p 0 i : ℂ)) * Uᴴ) := by
              simp only [Matrix.mul_assoc]

end Papers.arxiv_2205_14142
