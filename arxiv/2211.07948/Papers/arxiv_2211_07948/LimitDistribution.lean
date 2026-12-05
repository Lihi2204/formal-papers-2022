module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Wang, "The uniform measure for quantum
   walk on hypercube: A quantum Bernoulli noises approach", arXiv:2211.07948 (arXiv:2211.07948v1),
   https://arxiv.org/abs/2211.07948, DOI: https://doi.org/10.1063/5.0070451. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07948.ProbabilityFormula
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Limit Averaged Position Distributions of Quantum Walks on Hypercubes

Formalization under standard Lean axioms of the second half of Subsection 3.4 (*Probability
distribution of the quantum walk*, lines 755–875 of `main.tex`) of
Ce Wang, *The uniform measure for quantum walk on hypercube: A quantum Bernoulli noises approach*,
`arXiv:2211.07948v1`.

Given an inhomogeneous Bernoulli noise sequence `p : ℕ → ℝ` with `0 < p m < 1`, horizon `n : ℕ`,
coin Hilbert space `K` with a finite orthonormal basis `e : OrthonormalBasis ι ℂ K`, and a coin
operator system `C : Fin (n + 1) → K →L[ℂ] K`, we define the `T`-step Cesàro time-averaged vertex
probability distribution `walkPositionProbAvg`, establish its nonnegativity, basis invariance, and
total mass `1` for every `T ≠ 0`, and prove its convergence as `T → ∞` whenever every coin-space
component `coinComponent p hp n e Φ₀ τ` of a unit initial state `Φ₀` is an eigenvector of the
vertex-weighted unitary operator `weightedCoinSum C τ` with eigenvalue `b τ`.

We also construct unit initial states `eigenInitialState p hp n v` whose coin components are
rescaled eigenvectors `v τ`, prove that the joint eigenvector hypothesis is always satisfiable on
any nontrivial finite-dimensional complex coin space `K`, and derive convergence to the uniform
distribution `1 / 2 ^ (n + 1)` on `(Finset.Iic n).powerset` whenever the eigenvalues `b τ` are
pairwise distinct.

## Main declarations

* `Papers.«arxiv-2211.07948».walkPositionProbAvg`,
  `Papers.«arxiv-2211.07948».walkPositionProbAvg_nonneg`,
  `Papers.«arxiv-2211.07948».walkPositionProbAvg_eq_of_orthonormalBasis`,
  `Papers.«arxiv-2211.07948».sum_walkPositionProbAvg_eq_one`:
  Cesàro `T`-averaged vertex probability distribution `P̄_T(σ | Φ₀)`, its nonnegativity,
  coin-basis independence, and probability normalization for `T ≠ 0`.
* `Papers.«arxiv-2211.07948».offDiagEqualEigPairs`,
  `Papers.«arxiv-2211.07948».mem_offDiagEqualEigPairs`,
  `Papers.«arxiv-2211.07948».offDiagEqualEigPairs_eq_empty_of_injective`:
  the finite set `Δ₂ = {(τ₁, τ₂) | τ₁ ≠ τ₂ ∧ b τ₁ = b τ₂}` of distinct vertex pairs sharing an
  eigenvalue.
* `Papers.«arxiv-2211.07948».offDiagEqualEigSum_im_eq_zero`,
  `Papers.«arxiv-2211.07948».ofReal_limitAvgProb_eq`,
  `Papers.«arxiv-2211.07948».tendsto_walkPositionProbAvg_complex`,
  `Papers.«arxiv-2211.07948».tendsto_walkPositionProbAvg`:
  reality of the off-diagonal equal-eigenvalue interference sum and convergence of
  `walkPositionProbAvg` to the closed-form limit distribution (both complex-valued and real-valued).
* `Papers.«arxiv-2211.07948».eigenInitialState`,
  `Papers.«arxiv-2211.07948».norm_eigenInitialState`,
  `Papers.«arxiv-2211.07948».coinComponent_eigenInitialState`,
  `Papers.«arxiv-2211.07948».hasEigenvector_coinComponent_eigenInitialState`,
  `Papers.«arxiv-2211.07948».exists_initialState_hasEigenvector_coinComponent`:
  construction of normalized initial states from coin-space eigenvectors of `weightedCoinSum C τ`,
  showing satisfiability of the eigenvector hypotheses on every nontrivial finite-dimensional coin
  space.
* `Papers.«arxiv-2211.07948».tendsto_walkPositionProbAvg_uniform`:
  convergence of `walkPositionProbAvg` to the uniform distribution `1 / 2 ^ (n + 1)` when the
  eigenvalues `b τ` are pairwise distinct.

## Source correspondence

* `arXiv:2211.07948v1` (`main.tex`), Subsection 3.4 (lines 755–875):
  * Definition 3.5 (Eq. (3.24), lines 755–762):
    `walkPositionProbAvg`, `walkPositionProbAvg_def`, `walkPositionProbAvg_nonneg`,
    `walkPositionProbAvg_eq_of_orthonormalBasis`, `sum_walkPositionProbAvg_eq_one`.
  * Theorem 3.14 (Eq. (3.25), lines 767–828):
    `offDiagEqualEigPairs`, `offDiagEqualEigPairs_def`, `mem_offDiagEqualEigPairs`,
    `offDiagEqualEigPairs_eq_empty_of_injective`, `offDiagEqualEigSum_im_eq_zero`,
    `ofReal_limitAvgProb_eq`, `tendsto_walkPositionProbAvg_complex`,
    `tendsto_walkPositionProbAvg`.
  * Remark 3.4 (lines 830–845):
    `eigenInitialState`, `eigenInitialState_def`, `norm_eigenInitialState`,
    `coinComponent_eigenInitialState`, `hasEigenvector_coinComponent_eigenInitialState`,
    `exists_initialState_hasEigenvector_coinComponent`.
  * Theorem 3.15 (Eq. (3.26), lines 852–866):
    `tendsto_walkPositionProbAvg_uniform`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_07948

open MeasureTheory ProbabilityTheory Filter
open scoped TensorProduct Topology

/-! ### Cesàro time-averaged position distribution -/

section TimeAverage

variable (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The `T`-step Cesàro time-averaged vertex probability distribution
`P̄_T(σ | Φ₀) = T⁻¹ * ∑ t ∈ Finset.range T, P_t(σ | Φ₀)` of the quantum walk on
`(Finset.Iic n).powerset` starting from initial state `Φ₀`. -/
def walkPositionProbAvg (C : Fin (n + 1) → K →L[ℂ] K)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (T : ℕ) (σ : ↥((Finset.Iic n).powerset)) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, walkPositionProb p hp n C e Φ₀ t σ

theorem walkPositionProbAvg_def (C : Fin (n + 1) → K →L[ℂ] K)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (T : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    walkPositionProbAvg p hp n C e Φ₀ T σ =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, walkPositionProb p hp n C e Φ₀ t σ := by
  rfl

/-- Every time-averaged vertex probability `walkPositionProbAvg p hp n C e Φ₀ T σ` is
nonnegative. -/
theorem walkPositionProbAvg_nonneg (C : Fin (n + 1) → K →L[ℂ] K)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (T : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    0 ≤ walkPositionProbAvg p hp n C e Φ₀ T σ := by
  rw [walkPositionProbAvg_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ ↦ walkPositionProb_nonneg p hp n C e Φ₀ t σ)

/-- `walkPositionProbAvg` is independent of the choice of finite orthonormal basis `e` of the coin
space `K`. -/
theorem walkPositionProbAvg_eq_of_orthonormalBasis (C : Fin (n + 1) → K →L[ℂ] K)
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : OrthonormalBasis ι ℂ K) (e' : OrthonormalBasis ι' ℂ K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (T : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    walkPositionProbAvg p hp n C e Φ₀ T σ = walkPositionProbAvg p hp n C e' Φ₀ T σ := by
  rw [walkPositionProbAvg_def, walkPositionProbAvg_def]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦
    walkPositionProb_eq_of_orthonormalBasis p hp n C e e' Φ₀ t σ

/-- For any coin operator system `C`, unit initial state `Φ₀`, and positive averaging horizon
`T ≠ 0`, the time-averaged vertex probabilities `walkPositionProbAvg p hp n C e Φ₀ T σ` sum to
`1` over all hypercube vertices `σ`. -/
theorem sum_walkPositionProbAvg_eq_one [CompleteSpace K]
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    {Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K} (hΦ₀ : ‖Φ₀‖ = 1) {T : ℕ} (hT : T ≠ 0) :
    (∑ σ : ↥((Finset.Iic n).powerset), walkPositionProbAvg p hp n C e Φ₀ T σ) = 1 := by
  simp_rw [walkPositionProbAvg_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner :
      (∑ t ∈ Finset.range T,
        ∑ σ : ↥((Finset.Iic n).powerset), walkPositionProb p hp n C e Φ₀ t σ) = (T : ℝ) := by
    calc
      (∑ t ∈ Finset.range T,
          ∑ σ : ↥((Finset.Iic n).powerset), walkPositionProb p hp n C e Φ₀ t σ)
        = ∑ _t ∈ Finset.range T, (1 : ℝ) :=
            Finset.sum_congr rfl fun t _ ↦ sum_walkPositionProb_eq_one p hp n hC e hΦ₀ t
      _ = (T : ℝ) := by simp
  rw [hinner, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hT)]

end TimeAverage

/-! ### Limit distribution theorem for eigenvector coin components -/

section LimitTheorem

/-- The finite set `Δ₂ = {(τ₁, τ₂) ∈ Γ_n × Γ_n | τ₁ ≠ τ₂ ∧ b τ₁ = b τ₂}` of distinct vertex pairs
whose assigned eigenvalues coincide. -/
def offDiagEqualEigPairs {n : ℕ} (b : ↥((Finset.Iic n).powerset) → ℂ) :
    Finset (↥((Finset.Iic n).powerset) × ↥((Finset.Iic n).powerset)) :=
  @Finset.filter _ (fun q ↦ q.1 ≠ q.2 ∧ b q.1 = b q.2) (Classical.decPred _) Finset.univ

theorem offDiagEqualEigPairs_def {n : ℕ} (b : ↥((Finset.Iic n).powerset) → ℂ) :
    offDiagEqualEigPairs b =
      @Finset.filter _ (fun q ↦ q.1 ≠ q.2 ∧ b q.1 = b q.2) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_offDiagEqualEigPairs {n : ℕ} (b : ↥((Finset.Iic n).powerset) → ℂ)
    {q : ↥((Finset.Iic n).powerset) × ↥((Finset.Iic n).powerset)} :
    q ∈ offDiagEqualEigPairs b ↔ q.1 ≠ q.2 ∧ b q.1 = b q.2 := by
  rw [offDiagEqualEigPairs_def]
  simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]

private def offDiagNeEigPairs {n : ℕ} (b : ↥((Finset.Iic n).powerset) → ℂ) :
    Finset (↥((Finset.Iic n).powerset) × ↥((Finset.Iic n).powerset)) :=
  @Finset.filter _ (fun q ↦ q.1 ≠ q.2 ∧ b q.1 ≠ b q.2) (Classical.decPred _) Finset.univ

private lemma mem_offDiagNeEigPairs {n : ℕ} (b : ↥((Finset.Iic n).powerset) → ℂ)
    {q : ↥((Finset.Iic n).powerset) × ↥((Finset.Iic n).powerset)} :
    q ∈ offDiagNeEigPairs b ↔ q.1 ≠ q.2 ∧ b q.1 ≠ b q.2 := by
  rw [offDiagNeEigPairs]
  simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]

/-- If `b` takes pairwise distinct values on distinct vertices of `(Finset.Iic n).powerset`, then
`offDiagEqualEigPairs b` is empty. -/
theorem offDiagEqualEigPairs_eq_empty_of_injective {n : ℕ}
    {b : ↥((Finset.Iic n).powerset) → ℂ} (hb : ∀ τ₁ τ₂, τ₁ ≠ τ₂ → b τ₁ ≠ b τ₂) :
    offDiagEqualEigPairs b = ∅ := by
  ext q
  simp only [mem_offDiagEqualEigPairs, Finset.notMem_empty, iff_false, not_and]
  exact hb q.1 q.2

private lemma offDiagEqualEigSum_conj_eq_self (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (b : ↥((Finset.Iic n).powerset) → ℂ)
    (σ : ↥((Finset.Iic n).powerset)) :
    starRingEnd ℂ
        (∑ q ∈ offDiagEqualEigPairs b,
          (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
              ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
            inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2)) =
      ∑ q ∈ offDiagEqualEigPairs b,
        (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
            ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
          inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2) := by
  rw [map_sum]
  refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
  · intro q hq
    rw [mem_offDiagEqualEigPairs] at hq ⊢
    exact ⟨hq.1.symm, hq.2.symm⟩
  · intro q₁ _ q₂ _ h
    exact Prod.swap_injective h
  · intro q hq
    refine ⟨q.swap, ?_, Prod.swap_swap q⟩
    rw [Finset.mem_coe, mem_offDiagEqualEigPairs] at hq ⊢
    exact ⟨hq.1.symm, hq.2.symm⟩
  · intro q _
    simp only [map_mul, map_pow, map_neg, map_one, inner_conj_symm, Prod.fst_swap, Prod.snd_swap,
      add_comm]

/-- The off-diagonal equal-eigenvalue interference sum appearing in the limit distribution formula
is real (its imaginary part vanishes). -/
theorem offDiagEqualEigSum_im_eq_zero (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (b : ↥((Finset.Iic n).powerset) → ℂ)
    (σ : ↥((Finset.Iic n).powerset)) :
    (∑ q ∈ offDiagEqualEigPairs b,
      (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
          ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
        inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2)).im = 0 := by
  exact Complex.conj_eq_iff_im.mp (offDiagEqualEigSum_conj_eq_self p hp n e Φ₀ b σ)

private lemma tendsto_cesaro_geom_sum_zero {r : ℂ} (hr_norm : ‖r‖ = 1) (hr_ne : r ≠ 1) :
    Tendsto (fun T : ℕ ↦ ((T : ℂ)⁻¹ * ∑ t ∈ Finset.range T, r ^ t)) atTop (𝓝 0) := by
  have hnorm_bound : ∀ T : ℕ,
      ‖(T : ℂ)⁻¹ * ∑ t ∈ Finset.range T, r ^ t‖ ≤ (2 / ‖r - 1‖) * (T : ℝ)⁻¹ := by
    intro T
    rw [geom_sum_eq hr_ne T, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
    have hnum : ‖r ^ T - 1‖ ≤ 2 := by
      calc
        ‖r ^ T - 1‖ ≤ ‖r ^ T‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, hr_norm, one_pow, norm_one]
        _ = 2 := by norm_num
    have hden : 0 ≤ ‖r - 1‖ := norm_nonneg _
    have hdiv : ‖r ^ T - 1‖ / ‖r - 1‖ ≤ 2 / ‖r - 1‖ := div_le_div_of_nonneg_right hnum hden
    calc
      (T : ℝ)⁻¹ * (‖r ^ T - 1‖ / ‖r - 1‖)
        ≤ (T : ℝ)⁻¹ * (2 / ‖r - 1‖) :=
            mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr (Nat.cast_nonneg T))
      _ = (2 / ‖r - 1‖) * (T : ℝ)⁻¹ := mul_comm _ _
  have hlim_real : Tendsto (fun T : ℕ ↦ (2 / ‖r - 1‖) * (T : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 / ‖r - 1‖)
  exact squeeze_zero_norm hnorm_bound hlim_real

private lemma walkPositionProb_ofReal_decomp
    (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    {Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K} (hΦ₀ : ‖Φ₀‖ = 1)
    {b : ↥((Finset.Iic n).powerset) → ℂ}
    (heig : ∀ τ : ↥((Finset.Iic n).powerset),
      Module.End.HasEigenvector (weightedCoinSum C (τ : Finset ℕ)).toLinearMap (b τ)
        (coinComponent p hp n e Φ₀ τ))
    (t : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    (walkPositionProb p hp n C e Φ₀ t σ : ℂ) =
      (1 / (2 ^ (n + 1) : ℂ)) *
          (1 + ∑ q ∈ offDiagEqualEigPairs b,
            (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
                ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
              inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2)) +
        (1 / (2 ^ (n + 1) : ℂ)) *
          ∑ q ∈ offDiagNeEigPairs b,
            (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
                ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
              inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2) *
              (starRingEnd ℂ (b q.1) * b q.2) ^ t := by
  classical
  have hpow : ∀ τ : ↥((Finset.Iic n).powerset),
      ((weightedCoinSum C (τ : Finset ℕ)) ^ t) (coinComponent p hp n e Φ₀ τ) =
        b τ ^ t • coinComponent p hp n e Φ₀ τ := fun τ ↦ by
    induction t with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
        have hstep :
            weightedCoinSum C (τ : Finset ℕ) (coinComponent p hp n e Φ₀ τ) =
              b τ • coinComponent p hp n e Φ₀ τ := (heig τ).apply_eq_smul
        rw [hstep, smul_smul, pow_succ]
  rw [walkPositionProb_eq_norm_sq, Complex.ofReal_mul]
  have hconst : ((1 / (2 ^ (n + 1) : ℝ) : ℝ) : ℂ) = 1 / (2 ^ (n + 1) : ℂ) := by
    push_cast; rfl
  rw [hconst, ← mul_add]
  congr 1
  simp_rw [hpow, smul_smul]
  have hnorm_sq :
      ((‖∑ τ : ↥((Finset.Iic n).powerset),
          ((-1 : ℂ) ^ ((σ : Finset ℕ) \ (τ : Finset ℕ)).card * b τ ^ t) •
            coinComponent p hp n e Φ₀ τ‖ ^ 2 : ℝ) : ℂ) =
        ∑ q : ↥((Finset.Iic n).powerset) × ↥((Finset.Iic n).powerset),
          (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
              ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
            inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2) *
            (starRingEnd ℂ (b q.1) * b q.2) ^ t := by
    have hself :
        inner ℂ
            (∑ τ : ↥((Finset.Iic n).powerset),
              ((-1 : ℂ) ^ ((σ : Finset ℕ) \ (τ : Finset ℕ)).card * b τ ^ t) •
                coinComponent p hp n e Φ₀ τ)
            (∑ τ : ↥((Finset.Iic n).powerset),
              ((-1 : ℂ) ^ ((σ : Finset ℕ) \ (τ : Finset ℕ)).card * b τ ^ t) •
                coinComponent p hp n e Φ₀ τ) =
          ((‖∑ τ : ↥((Finset.Iic n).powerset),
              ((-1 : ℂ) ^ ((σ : Finset ℕ) \ (τ : Finset ℕ)).card * b τ ^ t) •
                coinComponent p hp n e Φ₀ τ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [← hself, sum_inner]
    simp_rw [inner_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [inner_smul_left, inner_smul_right]
    simp only [map_mul, map_pow, map_neg, map_one, pow_add, mul_pow]
    ring
  rw [hnorm_sq]
  let f : ↥((Finset.Iic n).powerset) × ↥((Finset.Iic n).powerset) → ℂ := fun q ↦
    (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
        ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
      inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2) *
      (starRingEnd ℂ (b q.1) * b q.2) ^ t
  change ∑ q ∈ Finset.univ, f q = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q ↦ q.1 = q.2) f]
  have hdiag :
      (∑ q ∈ Finset.univ.filter (fun q ↦ q.1 = q.2), f q) = 1 := by
    have hbij :
        (∑ q ∈ Finset.univ.filter (fun q ↦ q.1 = q.2), f q) =
          ∑ τ : ↥((Finset.Iic n).powerset), f (τ, τ) := by
      refine Finset.sum_nbij Prod.fst ?_ ?_ ?_ ?_
      · intro q _; exact Finset.mem_univ q.1
      · intro q₁ hq₁ q₂ hq₂ hfst
        have h1 : q₁.1 = q₁.2 := (Finset.mem_filter.mp hq₁).2
        have h2 : q₂.1 = q₂.2 := (Finset.mem_filter.mp hq₂).2
        exact Prod.ext hfst (h1.symm.trans (hfst.trans h2))
      · intro τ _
        exact ⟨(τ, τ), by simp, rfl⟩
      · intro q hq
        have h1 : q.1 = q.2 := (Finset.mem_filter.mp hq).2
        exact congrArg f (Prod.ext rfl h1.symm)
    rw [hbij]
    have hterm : ∀ τ : ↥((Finset.Iic n).powerset),
        f (τ, τ) = ((‖coinComponent p hp n e Φ₀ τ‖ ^ 2 : ℝ) : ℂ) := fun τ ↦ by
      dsimp only [f]
      have hsign :
          (-1 : ℂ) ^ (((σ : Finset ℕ) \ (τ : Finset ℕ)).card +
              ((σ : Finset ℕ) \ (τ : Finset ℕ)).card) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      have hunit : starRingEnd ℂ (b τ) * b τ = 1 :=
        conj_mul_eigenvalue_eq_one_of_isCoinOperatorSystem hC (heig τ)
      rw [hsign, one_mul, hunit, one_pow, mul_one, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    simp_rw [hterm, ← Complex.ofReal_sum, sum_norm_sq_coinComponent, hΦ₀, one_pow,
      Complex.ofReal_one]
  rw [hdiag, add_assoc]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun q ↦ ¬ q.1 = q.2))
    (fun q ↦ b q.1 = b q.2) f]
  have hfilt2 :
      (Finset.univ.filter (fun q ↦ ¬ q.1 = q.2)).filter (fun q ↦ b q.1 = b q.2) =
        offDiagEqualEigPairs b := by
    ext q
    simp [mem_offDiagEqualEigPairs]
  have hfilt3 :
      (Finset.univ.filter (fun q ↦ ¬ q.1 = q.2)).filter (fun q ↦ ¬ b q.1 = b q.2) =
        offDiagNeEigPairs b := by
    ext q
    simp [mem_offDiagNeEigPairs]
  rw [hfilt2, hfilt3]
  congr 1
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hbeq : b q.1 = b q.2 := (mem_offDiagEqualEigPairs b).mp hq |>.2
  have hunit : starRingEnd ℂ (b q.1) * b q.2 = 1 := by
    rw [← hbeq]
    exact conj_mul_eigenvalue_eq_one_of_isCoinOperatorSystem hC (heig q.1)
  dsimp only [f]
  rw [hunit, one_pow, mul_one]

/-- Complex-valued limit theorem for the time-averaged vertex probability distribution
`walkPositionProbAvg`: when every coin-space component `coinComponent p hp n e Φ₀ τ` of a unit
initial state `Φ₀` is an eigenvector of `weightedCoinSum C τ` with eigenvalue `b τ`, the
complex-cast time average `(walkPositionProbAvg p hp n C e Φ₀ T σ : ℂ)` converges as `T → ∞` to
`(1 / 2 ^ (n + 1)) * (1 + ∑ q ∈ offDiagEqualEigPairs b, (-1) ^ (#(σ \ q.1) + #(σ \ q.2)) *
⟪u_{q.1}, u_{q.2}⟫)`. -/
theorem tendsto_walkPositionProbAvg_complex
    (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    {Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K} (hΦ₀ : ‖Φ₀‖ = 1)
    {b : ↥((Finset.Iic n).powerset) → ℂ}
    (heig : ∀ τ : ↥((Finset.Iic n).powerset),
      Module.End.HasEigenvector (weightedCoinSum C (τ : Finset ℕ)).toLinearMap (b τ)
        (coinComponent p hp n e Φ₀ τ))
    (σ : ↥((Finset.Iic n).powerset)) :
    Tendsto (fun T : ℕ ↦ (walkPositionProbAvg p hp n C e Φ₀ T σ : ℂ)) atTop
      (𝓝 ((1 / (2 ^ (n + 1) : ℂ)) *
        (1 + ∑ q ∈ offDiagEqualEigPairs b,
          (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
              ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
            inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2)))) := by
  let L : ℂ :=
    (1 / (2 ^ (n + 1) : ℂ)) *
      (1 + ∑ q ∈ offDiagEqualEigPairs b,
        (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
            ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
          inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2))
  let c : ↥((Finset.Iic n).powerset) × ↥((Finset.Iic n).powerset) → ℂ := fun q ↦
    (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
        ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
      inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2)
  have hformula : ∀ᶠ T : ℕ in atTop,
      (walkPositionProbAvg p hp n C e Φ₀ T σ : ℂ) =
        L + (1 / (2 ^ (n + 1) : ℂ)) *
          ∑ q ∈ offDiagNeEigPairs b,
            c q * ((T : ℂ)⁻¹ * ∑ t ∈ Finset.range T, (starRingEnd ℂ (b q.1) * b q.2) ^ t) := by
    filter_upwards [eventually_ne_atTop 0] with T hT
    rw [walkPositionProbAvg_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum]
    have hsum := Finset.sum_congr (s₁ := Finset.range T) (s₂ := Finset.range T) rfl
      fun t _ ↦ walkPositionProb_ofReal_decomp p hp n hC e hΦ₀ heig t σ
    rw [hsum, Finset.sum_add_distrib, mul_add]
    congr 1
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hT), one_mul]
    · rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.mul_sum, mul_left_comm]
  have hterm_lim : ∀ q ∈ offDiagNeEigPairs b,
      Tendsto
        (fun T : ℕ ↦ c q * ((T : ℂ)⁻¹ * ∑ t ∈ Finset.range T, (starRingEnd ℂ (b q.1) * b q.2) ^ t))
        atTop (𝓝 0) := fun q hq ↦ by
    have hq' : q.1 ≠ q.2 ∧ b q.1 ≠ b q.2 := (mem_offDiagNeEigPairs b).mp hq
    have hnorm1 : ‖b q.1‖ = 1 :=
      norm_eigenvalue_eq_one_of_isCoinOperatorSystem hC (heig q.1)
    have hnorm2 : ‖b q.2‖ = 1 :=
      norm_eigenvalue_eq_one_of_isCoinOperatorSystem hC (heig q.2)
    have hr_norm : ‖starRingEnd ℂ (b q.1) * b q.2‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, hnorm1, hnorm2, mul_one]
    have hr_ne : starRingEnd ℂ (b q.1) * b q.2 ≠ 1 := by
      intro hEq
      have h1 : starRingEnd ℂ (b q.1) * b q.1 = 1 :=
        conj_mul_eigenvalue_eq_one_of_isCoinOperatorSystem hC (heig q.1)
      have hconj_ne : starRingEnd ℂ (b q.1) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      exact hq'.2 (mul_left_cancel₀ hconj_ne (h1.trans hEq.symm))
    simpa [mul_zero] using (tendsto_cesaro_geom_sum_zero hr_norm hr_ne).const_mul (c q)
  have hrem_lim :
      Tendsto
        (fun T : ℕ ↦
          L + (1 / (2 ^ (n + 1) : ℂ)) *
            ∑ q ∈ offDiagNeEigPairs b,
              c q * ((T : ℂ)⁻¹ * ∑ t ∈ Finset.range T, (starRingEnd ℂ (b q.1) * b q.2) ^ t))
        atTop (𝓝 L) := by
    have hsum_lim :
        Tendsto
          (fun T : ℕ ↦
            ∑ q ∈ offDiagNeEigPairs b,
              c q * ((T : ℂ)⁻¹ * ∑ t ∈ Finset.range T, (starRingEnd ℂ (b q.1) * b q.2) ^ t))
          atTop (𝓝 0) := by
      classical
      have hsum_eq :
          ∀ s : Finset (↥((Finset.Iic n).powerset) × ↥((Finset.Iic n).powerset)),
            (∀ q ∈ s,
              Tendsto (fun T : ℕ ↦
                c q * ((T : ℂ)⁻¹ * ∑ t ∈ Finset.range T, (starRingEnd ℂ (b q.1) * b q.2) ^ t))
                atTop (𝓝 0)) →
            Tendsto (fun T : ℕ ↦
              ∑ q ∈ s,
                c q * ((T : ℂ)⁻¹ * ∑ t ∈ Finset.range T, (starRingEnd ℂ (b q.1) * b q.2) ^ t))
              atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            intro _
            simp
        | insert q s hq ih =>
            intro h
            have h1 := h q (Finset.mem_insert_self q s)
            have h2 := ih fun r hr ↦ h r (Finset.mem_insert_of_mem hr)
            simpa [Finset.sum_insert hq] using h1.add h2
      exact hsum_eq (offDiagNeEigPairs b) hterm_lim
    simpa [mul_zero, add_zero] using
      (hsum_lim.const_mul (1 / (2 ^ (n + 1) : ℂ))).const_add L
  exact hrem_lim.congr' (hformula.mono fun _ h ↦ h.symm)

/-- The real limit formula casts back identically to the complex limit formula, because the
off-diagonal equal-eigenvalue sum has vanishing imaginary part. -/
theorem ofReal_limitAvgProb_eq
    (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (b : ↥((Finset.Iic n).powerset) → ℂ)
    (σ : ↥((Finset.Iic n).powerset)) :
    (((1 / (2 ^ (n + 1) : ℝ)) *
        (1 + (∑ q ∈ offDiagEqualEigPairs b,
          (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
              ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
            inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2)).re) : ℝ) : ℂ) =
      (1 / (2 ^ (n + 1) : ℂ)) *
        (1 + ∑ q ∈ offDiagEqualEigPairs b,
          (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
              ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
            inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2)) := by
  have him :
      (∑ q ∈ offDiagEqualEigPairs b,
        (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
            ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
          inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2)).im = 0 :=
    offDiagEqualEigSum_im_eq_zero p hp n e Φ₀ b σ
  push_cast
  congr 2
  exact Complex.ext (by simp) (by simp [him])

/-- Real-valued limit theorem for the time-averaged vertex probability distribution
`walkPositionProbAvg`: when every coin-space component `coinComponent p hp n e Φ₀ τ` of a unit
initial state `Φ₀` is an eigenvector of `weightedCoinSum C τ` with eigenvalue `b τ`,
`walkPositionProbAvg p hp n C e Φ₀ T σ` converges as `T → ∞` to
`(1 / 2 ^ (n + 1)) * (1 + Re ∑ q ∈ offDiagEqualEigPairs b, (-1) ^ (#(σ \ q.1) + #(σ \ q.2)) *
⟪u_{q.1}, u_{q.2}⟫)`. -/
theorem tendsto_walkPositionProbAvg
    (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    {Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K} (hΦ₀ : ‖Φ₀‖ = 1)
    {b : ↥((Finset.Iic n).powerset) → ℂ}
    (heig : ∀ τ : ↥((Finset.Iic n).powerset),
      Module.End.HasEigenvector (weightedCoinSum C (τ : Finset ℕ)).toLinearMap (b τ)
        (coinComponent p hp n e Φ₀ τ))
    (σ : ↥((Finset.Iic n).powerset)) :
    Tendsto (fun T : ℕ ↦ walkPositionProbAvg p hp n C e Φ₀ T σ) atTop
      (𝓝 ((1 / (2 ^ (n + 1) : ℝ)) *
        (1 + (∑ q ∈ offDiagEqualEigPairs b,
          (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
              ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
            inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2)).re))) := by
  let L : ℝ :=
    (1 / (2 ^ (n + 1) : ℝ)) *
      (1 + (∑ q ∈ offDiagEqualEigPairs b,
        (-1 : ℂ) ^ (((σ : Finset ℕ) \ (q.1 : Finset ℕ)).card +
            ((σ : Finset ℕ) \ (q.2 : Finset ℕ)).card) *
          inner ℂ (coinComponent p hp n e Φ₀ q.1) (coinComponent p hp n e Φ₀ q.2)).re)
  have hcomplex :
      Tendsto (fun T : ℕ ↦ (walkPositionProbAvg p hp n C e Φ₀ T σ : ℂ)) atTop (𝓝 (L : ℂ)) := by
    rw [ofReal_limitAvgProb_eq p hp n e Φ₀ b σ]
    exact tendsto_walkPositionProbAvg_complex p hp n hC e hΦ₀ heig σ
  have hre : Tendsto (fun T : ℕ ↦ ((walkPositionProbAvg p hp n C e Φ₀ T σ : ℂ)).re) atTop
      (𝓝 ((L : ℂ).re)) := (Complex.continuous_re.tendsto (L : ℂ)).comp hcomplex
  simpa only [Complex.ofReal_re] using hre

/-- Uniform limit distribution theorem: when every coin-space component
`coinComponent p hp n e Φ₀ τ` of a unit initial state `Φ₀` is an eigenvector of
`weightedCoinSum C τ` with pairwise distinct eigenvalues `b τ`, the time-averaged position
distribution `walkPositionProbAvg p hp n C e Φ₀ T σ` converges to the uniform probability
`1 / 2 ^ (n + 1)` at every vertex `σ : ↥((Finset.Iic n).powerset)`. -/
theorem tendsto_walkPositionProbAvg_uniform
    (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    {Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K} (hΦ₀ : ‖Φ₀‖ = 1)
    {b : ↥((Finset.Iic n).powerset) → ℂ}
    (heig : ∀ τ : ↥((Finset.Iic n).powerset),
      Module.End.HasEigenvector (weightedCoinSum C (τ : Finset ℕ)).toLinearMap (b τ)
        (coinComponent p hp n e Φ₀ τ))
    (hb : ∀ τ₁ τ₂ : ↥((Finset.Iic n).powerset), τ₁ ≠ τ₂ → b τ₁ ≠ b τ₂)
    (σ : ↥((Finset.Iic n).powerset)) :
    Tendsto (fun T : ℕ ↦ walkPositionProbAvg p hp n C e Φ₀ T σ) atTop
      (𝓝 (1 / (2 ^ (n + 1) : ℝ))) := by
  have hlim := tendsto_walkPositionProbAvg p hp n hC e hΦ₀ heig σ
  rwa [offDiagEqualEigPairs_eq_empty_of_injective hb, Finset.sum_empty, Complex.zero_re,
    add_zero, mul_one] at hlim

end LimitTheorem

/-! ### Construction and satisfiability of eigenvector initial states -/

section EigenInitialState

variable (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Normalized initial state
`Φ₀ = (√(∑ γ, ‖v γ‖ ^ 2))⁻¹ • ∑ γ, Ẑ_γ ⊗ v_γ` built from a family `v` of coin vectors indexed by
hypercube vertices. -/
def eigenInitialState (v : ↥((Finset.Iic n).powerset) → K) :
    ↥(bernoulliSubspace p hp n) ⊗[ℂ] K :=
  ((Real.sqrt (∑ γ : ↥((Finset.Iic n).powerset), ‖v γ‖ ^ 2) : ℂ))⁻¹ •
    ∑ γ : ↥((Finset.Iic n).powerset), dualChaosVec p hp n γ ⊗ₜ[ℂ] v γ

theorem eigenInitialState_def (v : ↥((Finset.Iic n).powerset) → K) :
    eigenInitialState p hp n v =
      ((Real.sqrt (∑ γ : ↥((Finset.Iic n).powerset), ‖v γ‖ ^ 2) : ℂ))⁻¹ •
        ∑ γ : ↥((Finset.Iic n).powerset), dualChaosVec p hp n γ ⊗ₜ[ℂ] v γ := by
  rfl

/-- Whenever at least one vector `v γ` is nonzero, `eigenInitialState p hp n v` is a unit vector
in `↥(bernoulliSubspace p hp n) ⊗[ℂ] K`. -/
theorem norm_eigenInitialState {v : ↥((Finset.Iic n).powerset) → K}
    (hv : ∃ γ : ↥((Finset.Iic n).powerset), v γ ≠ 0) :
    ‖eigenInitialState p hp n v‖ = 1 := by
  obtain ⟨γ₀, hγ₀⟩ := hv
  have hpos : 0 < ∑ γ : ↥((Finset.Iic n).powerset), ‖v γ‖ ^ 2 := by
    have hterm : 0 < ‖v γ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hγ₀)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun γ _ ↦ sq_nonneg ‖v γ‖) (Finset.mem_univ γ₀))
  have hsum_norm :
      ‖∑ γ : ↥((Finset.Iic n).powerset), dualChaosVec p hp n γ ⊗ₜ[ℂ] v γ‖ =
        Real.sqrt (∑ γ : ↥((Finset.Iic n).powerset), ‖v γ‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sum_dualChaosVec_tmul_sq]
  rw [eigenInitialState_def, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), hsum_norm,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)]

/-- The `τ`-th coin-space component of `eigenInitialState p hp n v` equals the rescaled vector
`(√(∑ γ, ‖v γ‖ ^ 2))⁻¹ • v τ`. -/
@[simp, grind =]
theorem coinComponent_eigenInitialState {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (v : ↥((Finset.Iic n).powerset) → K) (τ : ↥((Finset.Iic n).powerset)) :
    coinComponent p hp n e (eigenInitialState p hp n v) τ =
      ((Real.sqrt (∑ γ : ↥((Finset.Iic n).powerset), ‖v γ‖ ^ 2) : ℂ))⁻¹ • v τ := by
  rw [eigenInitialState_def, coinComponent_smul, coinComponent_sum_dualChaosVec_tmul]

/-- If each `v γ` is an eigenvector of `weightedCoinSum C γ` with eigenvalue `b γ`, then every
coin-space component `coinComponent p hp n e (eigenInitialState p hp n v) τ` is an eigenvector of
`weightedCoinSum C τ` with the same eigenvalue `b τ`. -/
theorem hasEigenvector_coinComponent_eigenInitialState
    {C : Fin (n + 1) → K →L[ℂ] K} {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    {b : ↥((Finset.Iic n).powerset) → ℂ} {v : ↥((Finset.Iic n).powerset) → K}
    (heig : ∀ γ : ↥((Finset.Iic n).powerset),
      Module.End.HasEigenvector (weightedCoinSum C (γ : Finset ℕ)).toLinearMap (b γ) (v γ))
    (τ : ↥((Finset.Iic n).powerset)) :
    Module.End.HasEigenvector (weightedCoinSum C (τ : Finset ℕ)).toLinearMap (b τ)
      (coinComponent p hp n e (eigenInitialState p hp n v) τ) := by
  rw [coinComponent_eigenInitialState]
  have hpos : 0 < ∑ γ : ↥((Finset.Iic n).powerset), ‖v γ‖ ^ 2 := by
    have hterm : 0 < ‖v τ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (heig τ).2)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun γ _ ↦ sq_nonneg ‖v γ‖) (Finset.mem_univ τ))
  have hc_ne : ((Real.sqrt (∑ γ : ↥((Finset.Iic n).powerset), ‖v γ‖ ^ 2) : ℂ))⁻¹ ≠ 0 := by
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos))
  rw [Module.End.hasEigenvector_iff]
  refine ⟨Submodule.smul_mem _ _ (heig τ).1, smul_ne_zero hc_ne (heig τ).2⟩

/-- On any nontrivial finite-dimensional complex coin space `K` (witnessed by a finite orthonormal
basis `e : OrthonormalBasis ι ℂ K` with `[Nonempty ι]`), for any operator family `C` there exist a
unit initial state `Φ₀` and eigenvalues `b` such that every coin-space component
`coinComponent p hp n e Φ₀ τ` is an eigenvector of `weightedCoinSum C τ` with eigenvalue `b τ`. -/
theorem exists_initialState_hasEigenvector_coinComponent
    {ι : Type*} [Fintype ι] [Nonempty ι] (e : OrthonormalBasis ι ℂ K)
    (C : Fin (n + 1) → K →L[ℂ] K) :
    ∃ (Φ₀ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) (b : ↥((Finset.Iic n).powerset) → ℂ),
      ‖Φ₀‖ = 1 ∧
        ∀ τ : ↥((Finset.Iic n).powerset),
          Module.End.HasEigenvector (weightedCoinSum C (τ : Finset ℕ)).toLinearMap (b τ)
            (coinComponent p hp n e Φ₀ τ) := by
  have : FiniteDimensional ℂ K := Module.Finite.of_basis e.toBasis
  have : Nontrivial K := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨⟨e i₀, 0, e.orthonormal.ne_zero i₀⟩⟩
  have hex : ∀ γ : ↥((Finset.Iic n).powerset),
      ∃ b : ℂ, ∃ v : K,
        Module.End.HasEigenvector (weightedCoinSum C (γ : Finset ℕ)).toLinearMap b v := fun γ ↦ by
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (weightedCoinSum C (γ : Finset ℕ)).toLinearMap
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    exact ⟨μ, v, hv⟩
  choose b v hv using hex
  refine ⟨eigenInitialState p hp n v, b, ?_, ?_⟩
  · obtain ⟨γ₀⟩ := (inferInstance : Nonempty ↥((Finset.Iic n).powerset))
    exact norm_eigenInitialState p hp n ⟨γ₀, (hv γ₀).2⟩
  · intro τ
    exact hasEigenvector_coinComponent_eigenInitialState p hp n e hv τ

end EigenInitialState

end Papers.arxiv_2211_07948

end
