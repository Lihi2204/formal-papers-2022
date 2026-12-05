module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xie Xie, Chen He, Feifei Gao, Zhu Han, and Z. Jane Wang, "Joint Precoding for Active Intelligent
Transmitting Surface Empowered Outdoor-to-Indoor Communication in mmWave Cellular Networks",
arXiv:2206.13801 (v1), https://arxiv.org/abs/2206.13801. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2206_13801.ChannelAndSystem

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Independence.Integration

/-!
# Active Intelligent Transmitting Surface WMMSE Reformulation and Equivalence

Formalizes the weighted minimum mean-square error (WMMSE) problem reformulation, stochastic MMSE
derivation, closed-form optimal receive filter and auxiliary weight matrix, Woodbury capacitance
identity, and global variational WMMSE--WSR equivalence for active intelligent transmitting surface
(active-ITS) downlink communication.

## Main declarations

* `Papers.«arxiv-2206.13801».estimatedSignal`: linear receive beamforming estimate `ŝ_k = U_kᴴ y_k`.
* `Papers.«arxiv-2206.13801».mmseMatrix`, `Papers.«arxiv-2206.13801».mmseMatrix_eq_expectation`,
  `Papers.«arxiv-2206.13801».mmseMatrix_eq_quadratic`,
  `Papers.«arxiv-2206.13801».mmseMatrix_isHermitian`,
  `Papers.«arxiv-2206.13801».mmseMatrix_posSemidef`: per-user MMSE error covariance matrix `E_k`,
  its stochastic expectation derivation from independent zero-mean symbol and noise vectors,
  quadratic expansion, Hermiticity, and positive semidefiniteness.
* `Papers.«arxiv-2206.13801».wmmseUserObj`, `Papers.«arxiv-2206.13801».wmmseTotalObj`,
  `Papers.«arxiv-2206.13801».wmmseTotalObj_eq_const_sub_trace`,
  `Papers.«arxiv-2206.13801».wmmseTotalObj_le_iff_trace_ge`: per-user and weighted total WMMSE
  objectives `h_k(F, U, W, Φ)` and `∑_k α_k h_k(F, U, W, Φ)`, and equivalence with weighted MMSE
  trace minimization for fixed `(F, U)`.
* `Papers.«arxiv-2206.13801».optMmseReceiver`,
  `Papers.«arxiv-2206.13801».mmseMatrix_sub_optMmseReceiver_eq`,
  `Papers.«arxiv-2206.13801».optMmseReceiver_loewner_min`,
  `Papers.«arxiv-2206.13801».optMmseReceiver_minimizes_trace`,
  `Papers.«arxiv-2206.13801».optMmseReceiver_maximizes_wmmse`: repaired optimal MMSE receiver
  `U_k^⋆ = κ V̄_k⁻¹ H_kᴴ Φ G W_k` and its Loewner, trace, and WMMSE optimality.
* `Papers.«arxiv-2206.13801».optMmseMatrix`,
  `Papers.«arxiv-2206.13801».mmseMatrix_optMmseReceiver_eq`,
  `Papers.«arxiv-2206.13801».optMmseMatrix_eq_inv_one_add`,
  `Papers.«arxiv-2206.13801».optMmseMatrix_posDef`: repaired optimal MMSE matrix
  `E_k^⋆ = I_s - κ^2 W_kᴴ Gᴴ Φᴴ H_k V̄_k⁻¹ H_kᴴ Φ G W_k`, Woodbury inversion identity
  `E_k^⋆ = (I_s + S_kᴴ V_k⁻¹ S_k)⁻¹`, and positive definiteness.
* `Papers.«arxiv-2206.13801».optAuxWeight`, `Papers.«arxiv-2206.13801».optAuxWeight_eq_one_add`,
  `Papers.«arxiv-2206.13801».optAuxWeight_posDef`: optimal auxiliary weight matrix
  `F_k^⋆ = (E_k^⋆)⁻¹ = I_s + S_kᴴ V_k⁻¹ S_k`.
* `Papers.«arxiv-2206.13801».wmmseUserObj_le_achievableRate`,
  `Papers.«arxiv-2206.13801».wmmseUserObj_opt_eq_achievableRate`,
  `Papers.«arxiv-2206.13801».wmmse_equivalence`,
  `Papers.«arxiv-2206.13801».erratum_unscaled_mmseReceiver_suboptimal`: global variational upper
  bound, exact attainment proving equivalence between WMMSE maximization and weighted sum-rate
  maximization, and counterexample to the unscaled receiver formula.

## Source correspondence

Corresponds to `2022June11Arxiv.tex` (`arXiv:2206.13801v1`),
Section III (`\label{sec3}`), Subsection III.A:
* Linear estimator and MMSE matrix: `estimatedSignal`, `mmseMatrix`, `mmseMatrix_eq_expectation`,
  `mmseMatrix_eq_quadratic`.
* WMMSE reformulated objective and trace subproblem reduction (`\eqref{p2s}`, `\eqref{p2o}`,
  `\eqref{p2S}`, `\eqref{p3S}`): `wmmseUserObj`, `wmmseTotalObj`,
  `wmmseTotalObj_eq_const_sub_trace`, `wmmseTotalObj_le_iff_trace_ge`.
* Optimal MMSE receiver and auxiliary weight updates (`\eqref{uk}`, `\eqref{fk}`):
  `optMmseReceiver`, `optMmseMatrix`, `optAuxWeight`, `wmmse_equivalence`.

## Formalization notes

In `arXiv:2206.13801v1`, Subsection III.A (`\eqref{uk}` and the unnumbered display for `E_k^⋆`),
the active-ITS loss factor `κ` is omitted in `U_k^⋆ = V̄_k⁻¹ H_kᴴ Φ G W_k` (missing `κ`) and
`E_k^⋆ = I_s - W_kᴴ Gᴴ Φᴴ H_k V̄_k⁻¹ H_kᴴ Φ G W_k` (missing `κ^2`), whereas the signal model and
MMSE expansion retain `κ` (`S_k = κ H_kᴴ Φ G W_k`). Restoring `κ` in `optMmseReceiver` and `κ^2` in
`optMmseMatrix` yields the exact stationary point of the MMSE matrix and restores equality with
the weighted sum-rate objective; see `erratum_unscaled_mmseReceiver_suboptimal`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2206_13801

/-! ### 1. Linear MMSE estimator and MMSE error covariance matrix -/

section MMSEMatrix

/-- Linear receive beamforming estimate `ŝ_k = U_kᴴ y_k` at the `k`-th UE. -/
def estimatedSignal {M_r s : ℕ} (U_k : Matrix (Fin M_r) (Fin s) ℂ) (y_k : Fin M_r → ℂ) :
    Fin s → ℂ :=
  U_kᴴ *ᵥ y_k

/-- Definitional equation for `ActiveITS.estimatedSignal`. -/
theorem estimatedSignal_def {M_r s : ℕ} (U_k : Matrix (Fin M_r) (Fin s) ℂ)
    (y_k : Fin M_r → ℂ) :
    estimatedSignal U_k y_k = U_kᴴ *ᵥ y_k := rfl

/-- Mean-square error (MMSE) matrix `E_k = 𝔼[(ŝ_k - s_k)(ŝ_k - s_k)ᴴ]` at the `k`-th UE. -/
def mmseMatrix {M_t M_r N K s : ℕ} (κ δ σSq : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H_k : Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U_k : Matrix (Fin M_r) (Fin s) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) : Matrix (Fin s) (Fin s) ℂ :=
  (∑ i : Fin K,
      ((κ ^ 2 : ℝ) : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k * U_k)) +
    ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (U_kᴴ * H_kᴴ * Φ * Φᴴ * H_k * U_k) +
    (σSq : ℂ) • (U_kᴴ * U_k) + 1 -
    (κ : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W k) -
    (κ : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * H_k * U_k)

/-- Definitional equation for `ActiveITS.mmseMatrix`. -/
theorem mmseMatrix_def {M_t M_r N K s : ℕ} (κ δ σSq : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (H_k : Matrix (Fin N) (Fin M_r) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (U_k : Matrix (Fin M_r) (Fin s) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    mmseMatrix κ δ σSq G H_k Φ U_k W k =
      (∑ i : Fin K,
          ((κ ^ 2 : ℝ) : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k * U_k)) +
        ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (U_kᴴ * H_kᴴ * Φ * Φᴴ * H_k * U_k) +
        (σSq : ℂ) • (U_kᴴ * U_k) + 1 -
        (κ : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W k) -
        (κ : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * H_k * U_k) := rfl

private theorem integrable_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {X : Ω → (Fin d → ℂ)} (hX : Integrable X μ) (j : Fin d) :
    Integrable (fun ω ↦ X ω j) μ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j).integrable_comp hX

private theorem integral_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {X : Ω → (Fin d → ℂ)} (hX : Integrable X μ) (j : Fin d) :
    ∫ ω, X ω j ∂μ = (∫ ω, X ω ∂μ) j :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j).integral_comp_comm hX

private theorem integrable_star_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {X : Ω → (Fin d → ℂ)} (hX : Integrable X μ) (j : Fin d) :
    Integrable (fun ω ↦ star (X ω j)) μ :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_coord hX j)

private theorem integrable_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_entry_mul_star_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d₁ d₂ : ℕ} {X : Ω → (Fin d₁ → ℂ)} {Y : Ω → (Fin d₂ → ℂ)}
    (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : IndepFun X Y μ)
    (j : Fin d₁) (l : Fin d₂) :
    Integrable (fun ω ↦ X ω j * star (Y ω l)) μ ∧
      ∫ ω, X ω j * star (Y ω l) ∂μ = (∫ ω, X ω j ∂μ) * star (∫ ω, Y ω l ∂μ) := by
  have hXj := integrable_coord hX j
  have hYl := integrable_star_coord hY l
  have hind : IndepFun (fun ω ↦ X ω j) (fun ω ↦ star (Y ω l)) μ :=
    hXY.comp (measurable_pi_apply j) (continuous_star.measurable.comp (measurable_pi_apply l))
  refine ⟨hind.integrable_mul hXj hYl, ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral hXj.1 hYl.1, Complex.star_def, integral_conj,
    ← Complex.star_def]

private theorem integrable_entry_mul_star_self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {X : Ω → (Fin d → ℂ)} (hX : Integrable X μ)
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (j l : Fin d) :
    Integrable (fun ω ↦ X ω j * star (X ω l)) μ := by
  have haes : AEStronglyMeasurable (fun ω ↦ X ω j * star (X ω l)) μ :=
    (integrable_coord hX j).1.mul (integrable_star_coord hX l).1
  refine hX2.mono' haes (Filter.Eventually.of_forall fun ω ↦ ?_)
  calc ‖X ω j * star (X ω l)‖
      = ‖X ω j‖ * ‖X ω l‖ := by rw [norm_mul, norm_star]
    _ ≤ ‖X ω‖ * ‖X ω‖ :=
        mul_le_mul (norm_le_pi_norm (X ω) j) (norm_le_pi_norm (X ω) l)
          (norm_nonneg _) (norm_nonneg _)
    _ = ‖X ω‖ ^ 2 := (sq _).symm

private theorem integral_sum_mulVec_mul_star_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} [Fintype ι] {s : ℕ} {dim : ι → ℕ}
    (Z : (m : ι) → Ω → (Fin (dim m) → ℂ))
    (M : (m : ι) → Matrix (Fin s) (Fin (dim m)) ℂ)
    (R : (m : ι) → Matrix (Fin (dim m)) (Fin (dim m)) ℂ)
    (hZ_int : ∀ m, Integrable (Z m) μ)
    (hZ_sq : ∀ m, Integrable (fun ω ↦ ‖Z m ω‖ ^ 2) μ)
    (hZ_mean : ∀ m, ∫ ω, Z m ω ∂μ = 0)
    (hZ_cov : ∀ m j l, ∫ ω, Z m ω j * star (Z m ω l) ∂μ = R m j l)
    (hZ_indep : ∀ ⦃m₁ m₂⦄, m₁ ≠ m₂ → IndepFun (Z m₁) (Z m₂) μ)
    (p q : Fin s) :
    ∫ ω, (∑ m : ι, (M m *ᵥ Z m ω) p) * star (∑ m : ι, (M m *ᵥ Z m ω) q) ∂μ =
      ∑ m : ι, (M m * R m * (M m)ᴴ) p q := by
  classical
  have hterm_int :
      ∀ (m₁ m₂ : ι) (j : Fin (dim m₁)) (l : Fin (dim m₂)),
        Integrable
          (fun ω ↦ (M m₁ p j * star (M m₂ q l)) * (Z m₁ ω j * star (Z m₂ ω l))) μ := by
    intro m₁ m₂ j l
    refine Integrable.const_mul ?_ _
    by_cases h : m₁ = m₂
    · subst h
      exact integrable_entry_mul_star_self (hZ_int m₁) (hZ_sq m₁) j l
    · exact (integrable_entry_mul_star_indep (hZ_int m₁) (hZ_int m₂) (hZ_indep h) j l).1
  have hinner_int :
      ∀ (m₁ m₂ : ι) (j : Fin (dim m₁)),
        Integrable
          (fun ω ↦ ∑ l : Fin (dim m₂),
            (M m₁ p j * star (M m₂ q l)) * (Z m₁ ω j * star (Z m₂ ω l))) μ :=
    fun m₁ m₂ j ↦ integrable_finsetSum _ fun l _ ↦ hterm_int m₁ m₂ j l
  have hpair_int :
      ∀ (m₁ m₂ : ι),
        Integrable
          (fun ω ↦ ∑ j : Fin (dim m₁), ∑ l : Fin (dim m₂),
            (M m₁ p j * star (M m₂ q l)) * (Z m₁ ω j * star (Z m₂ ω l))) μ :=
    fun m₁ m₂ ↦ integrable_finsetSum _ fun j _ ↦ hinner_int m₁ m₂ j
  have hrow_int :
      ∀ (m₁ : ι),
        Integrable
          (fun ω ↦ ∑ m₂ : ι, ∑ j : Fin (dim m₁), ∑ l : Fin (dim m₂),
            (M m₁ p j * star (M m₂ q l)) * (Z m₁ ω j * star (Z m₂ ω l))) μ :=
    fun m₁ ↦ integrable_finsetSum _ fun m₂ _ ↦ hpair_int m₁ m₂
  have hexpand :
      (fun ω ↦ (∑ m : ι, (M m *ᵥ Z m ω) p) * star (∑ m : ι, (M m *ᵥ Z m ω) q)) =
        (fun ω ↦ ∑ m₁ : ι, ∑ m₂ : ι, ∑ j : Fin (dim m₁), ∑ l : Fin (dim m₂),
          (M m₁ p j * star (M m₂ q l)) * (Z m₁ ω j * star (Z m₂ ω l))) := by
    ext ω
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hexpand, integral_finsetSum _ fun m₁ _ ↦ hrow_int m₁]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [integral_finsetSum _ fun m₂ _ ↦ hpair_int m₁ m₂]
  rw [Finset.sum_eq_single m₁]
  · rw [integral_finsetSum _ fun j _ ↦ hinner_int m₁ m₁ j]
    have hinner_eval :
        ∀ j : Fin (dim m₁),
          (∫ ω, ∑ l : Fin (dim m₁),
            (M m₁ p j * star (M m₁ q l)) * (Z m₁ ω j * star (Z m₁ ω l)) ∂μ) =
          ∑ l : Fin (dim m₁), (M m₁ p j * star (M m₁ q l)) * R m₁ j l := by
      intro j
      rw [integral_finsetSum _ fun l _ ↦ hterm_int m₁ m₁ j l]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul, hZ_cov m₁ j l]
    simp_rw [hinner_eval]
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · intro m₂ _ hm
    rw [integral_finsetSum _ fun j _ ↦ hinner_int m₁ m₂ j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hterm_int m₁ m₂ j l]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [integral_const_mul,
      (integrable_entry_mul_star_indep (hZ_int m₁) (hZ_int m₂) (hZ_indep hm.symm) j l).2,
      integral_coord (hZ_int m₁) j, hZ_mean m₁]
    simp
  · intro hm
    exact absurd (Finset.mem_univ m₁) hm

/-- **Stochastic MMSE expectation identity**: on a probability space `(Ω, μ)` with zero-mean,
integrable, second-moment-integrable, pairwise-independent symbol vectors `s_rv i` (covariance
`I_s`), active-ITS noise `υ_rv` (covariance `δ^2 I_N`), and thermal noise `n_rv` (covariance
`σSq I_{M_r}`), the entrywise second moment `𝔼[(ŝ_k - s_k)(ŝ_k - s_k)ᴴ]` equals `mmseMatrix`. -/
theorem mmseMatrix_eq_expectation {M_t M_r N K s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U_k : Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (k : Fin K)
    (s_rv : Fin K → Ω → (Fin s → ℂ)) (υ_rv : Ω → (Fin N → ℂ)) (n_rv : Ω → (Fin M_r → ℂ))
    (hs_int : ∀ i, Integrable (s_rv i) μ)
    (hυ_int : Integrable υ_rv μ)
    (hn_int : Integrable n_rv μ)
    (hs_sq : ∀ i, Integrable (fun ω ↦ ‖s_rv i ω‖ ^ 2) μ)
    (hυ_sq : Integrable (fun ω ↦ ‖υ_rv ω‖ ^ 2) μ)
    (hn_sq : Integrable (fun ω ↦ ‖n_rv ω‖ ^ 2) μ)
    (hs_mean : ∀ i, ∫ ω, s_rv i ω ∂μ = 0)
    (hυ_mean : ∫ ω, υ_rv ω ∂μ = 0)
    (hn_mean : ∫ ω, n_rv ω ∂μ = 0)
    (hs_cov : ∀ i p q, ∫ ω, s_rv i ω p * star (s_rv i ω q) ∂μ =
      (1 : Matrix (Fin s) (Fin s) ℂ) p q)
    (hυ_cov : ∀ p q, ∫ ω, υ_rv ω p * star (υ_rv ω q) ∂μ =
      (((δ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) p q)
    (hn_cov : ∀ p q, ∫ ω, n_rv ω p * star (n_rv ω q) ∂μ =
      ((σSq : ℂ) • (1 : Matrix (Fin M_r) (Fin M_r) ℂ)) p q)
    (hs_indep : ∀ ⦃i j : Fin K⦄, i ≠ j → IndepFun (s_rv i) (s_rv j) μ)
    (hsυ_indep : ∀ i : Fin K, IndepFun (s_rv i) υ_rv μ)
    (hsn_indep : ∀ i : Fin K, IndepFun (s_rv i) n_rv μ)
    (hυn_indep : IndepFun υ_rv n_rv μ)
    (p q : Fin s) :
    ∫ ω,
      (estimatedSignal U_k
        (ueReceivedSignal κ G H_k Φ W (fun i ↦ s_rv i ω) (υ_rv ω) (n_rv ω) k) - s_rv k ω) p *
      star ((estimatedSignal U_k
        (ueReceivedSignal κ G H_k Φ W (fun i ↦ s_rv i ω) (υ_rv ω) (n_rv ω) k) - s_rv k ω) q) ∂μ =
    mmseMatrix κ δ σSq G H_k Φ U_k W k p q := by
  let dim : Fin K ⊕ Bool → ℕ := fun m ↦
    match m with
    | Sum.inl _ => s
    | Sum.inr true => N
    | Sum.inr false => M_r
  let Z : (m : Fin K ⊕ Bool) → Ω → (Fin (dim m) → ℂ) := fun m ↦
    match m with
    | Sum.inl i => s_rv i
    | Sum.inr true => υ_rv
    | Sum.inr false => n_rv
  let A : Fin K → Matrix (Fin s) (Fin s) ℂ := fun i ↦
    (κ : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W i)
  let M : (m : Fin K ⊕ Bool) → Matrix (Fin s) (Fin (dim m)) ℂ := fun m ↦
    match m with
    | Sum.inl i => if i = k then A k - 1 else A i
    | Sum.inr true => (κ : ℂ) • (U_kᴴ * H_kᴴ * Φ)
    | Sum.inr false => U_kᴴ
  let R : (m : Fin K ⊕ Bool) → Matrix (Fin (dim m)) (Fin (dim m)) ℂ := fun m ↦
    match m with
    | Sum.inl _ => 1
    | Sum.inr true => ((δ ^ 2 : ℝ) : ℂ) • 1
    | Sum.inr false => (σSq : ℂ) • 1
  have hZ_int : ∀ m, Integrable (Z m) μ := by
    rintro (i | b)
    · exact hs_int i
    · cases b <;> assumption
  have hZ_sq : ∀ m, Integrable (fun ω ↦ ‖Z m ω‖ ^ 2) μ := by
    rintro (i | b)
    · exact hs_sq i
    · cases b <;> assumption
  have hZ_mean : ∀ m, ∫ ω, Z m ω ∂μ = 0 := by
    rintro (i | b)
    · exact hs_mean i
    · cases b <;> assumption
  have hZ_cov : ∀ m j l, ∫ ω, Z m ω j * star (Z m ω l) ∂μ = R m j l := by
    rintro (i | b) j l
    · exact hs_cov i j l
    · cases b
      · exact hn_cov j l
      · exact hυ_cov j l
  have hZ_indep : ∀ ⦃m₁ m₂ : Fin K ⊕ Bool⦄, m₁ ≠ m₂ → IndepFun (Z m₁) (Z m₂) μ := by
    rintro (i₁ | b₁) (i₂ | b₂) hm
    · exact hs_indep fun h ↦ hm (congrArg Sum.inl h)
    · cases b₂
      · exact hsn_indep i₁
      · exact hsυ_indep i₁
    · cases b₁
      · exact (hsn_indep i₂).symm
      · exact (hsυ_indep i₂).symm
    · cases b₁ <;> cases b₂
      · exact absurd rfl hm
      · exact hυn_indep.symm
      · exact hυn_indep
      · exact absurd rfl hm
  have herr :
      ∀ (ω : Ω) (r : Fin s),
        (estimatedSignal U_k
          (ueReceivedSignal κ G H_k Φ W (fun i ↦ s_rv i ω) (υ_rv ω) (n_rv ω) k) - s_rv k ω) r =
        ∑ m : Fin K ⊕ Bool, (M m *ᵥ Z m ω) r := by
    intro ω r
    have herr_vec :
        estimatedSignal U_k
          (ueReceivedSignal κ G H_k Φ W (fun i ↦ s_rv i ω) (υ_rv ω) (n_rv ω) k) - s_rv k ω =
        (∑ i : Fin K, M (Sum.inl i) *ᵥ s_rv i ω) +
          M (Sum.inr true) *ᵥ υ_rv ω + M (Sum.inr false) *ᵥ n_rv ω := by
      rw [estimatedSignal_def, ueReceivedSignal_def, Matrix.mulVec_add,
        Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sum]
      have hterm_i :
          ∀ i : Fin K,
            U_kᴴ *ᵥ ((κ : ℂ) • ((H_kᴴ * Φ * G * W i) *ᵥ s_rv i ω)) =
              A i *ᵥ s_rv i ω := by
        intro i
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec]
        simp only [A, Matrix.mul_assoc]
      have hυ_term :
          U_kᴴ *ᵥ ((κ : ℂ) • ((H_kᴴ * Φ) *ᵥ υ_rv ω)) = M (Sum.inr true) *ᵥ υ_rv ω := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec]
        simp only [M, Matrix.mul_assoc]
      simp_rw [hterm_i, hυ_term]
      have hsub_sum :
          A k *ᵥ s_rv k ω + (∑ i ∈ Finset.univ.erase k, A i *ᵥ s_rv i ω) - s_rv k ω =
            ∑ i : Fin K, M (Sum.inl i) *ᵥ s_rv i ω := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun i ↦ M (Sum.inl i) *ᵥ s_rv i ω) (Finset.mem_univ k)]
        have herase :
            (∑ i ∈ Finset.univ.erase k, A i *ᵥ s_rv i ω) =
              ∑ i ∈ Finset.univ.erase k, M (Sum.inl i) *ᵥ s_rv i ω := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hik : i ≠ k := (Finset.mem_erase.mp hi).1
          simp [M, hik]
        rw [herase]
        simp only [M, ↓reduceIte, Matrix.sub_mulVec, Matrix.one_mulVec]
        abel
      calc A k *ᵥ s_rv k ω + (∑ i ∈ Finset.univ.erase k, A i *ᵥ s_rv i ω) +
            M (Sum.inr true) *ᵥ υ_rv ω + U_kᴴ *ᵥ n_rv ω - s_rv k ω
          = (A k *ᵥ s_rv k ω + (∑ i ∈ Finset.univ.erase k, A i *ᵥ s_rv i ω) - s_rv k ω) +
              M (Sum.inr true) *ᵥ υ_rv ω + U_kᴴ *ᵥ n_rv ω := by abel
        _ = (∑ i : Fin K, M (Sum.inl i) *ᵥ s_rv i ω) +
              M (Sum.inr true) *ᵥ υ_rv ω + M (Sum.inr false) *ᵥ n_rv ω := by
            rw [hsub_sum]
    rw [herr_vec, Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Pi.add_apply, Z, Finset.sum_apply]
    abel
  simp_rw [herr]
  rw [integral_sum_mulVec_mul_star_eq Z M R hZ_int hZ_sq hZ_mean hZ_cov hZ_indep p q]
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  have hsum_inl :
      (∑ i : Fin K, (M (Sum.inl i) * R (Sum.inl i) * (M (Sum.inl i))ᴴ) p q) =
        (((∑ i : Fin K,
            ((κ ^ 2 : ℝ) : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k * U_k)) +
          1 - (κ : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W k) -
          (κ : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * H_k * U_k) : Matrix (Fin s) (Fin s) ℂ) p q) := by
    have hmat_eq :
        (∑ i : Fin K, M (Sum.inl i) * R (Sum.inl i) * (M (Sum.inl i))ᴴ) =
          (∑ i : Fin K,
              ((κ ^ 2 : ℝ) : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k * U_k)) +
            1 - (κ : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W k) -
            (κ : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * H_k * U_k) := by
      have hAi_mul :
          ∀ i : Fin K,
            A i * (A i)ᴴ =
              ((κ ^ 2 : ℝ) : ℂ) •
                (U_kᴴ * H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k * U_k) := by
        intro i
        simp only [A, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, sq, Complex.ofReal_mul]
      have hAk_conj : (A k)ᴴ = (κ : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * H_k * U_k) := by
        simp only [A, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Finset.add_sum_erase Finset.univ
          (fun i ↦ M (Sum.inl i) * R (Sum.inl i) * (M (Sum.inl i))ᴴ) (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ
          (fun i ↦ ((κ ^ 2 : ℝ) : ℂ) •
            (U_kᴴ * H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k * U_k))
          (Finset.mem_univ k)]
      have herase :
          (∑ i ∈ Finset.univ.erase k, M (Sum.inl i) * R (Sum.inl i) * (M (Sum.inl i))ᴴ) =
            ∑ i ∈ Finset.univ.erase k,
              ((κ ^ 2 : ℝ) : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k * U_k) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        simp only [M, R, hik, ↓reduceIte, Matrix.mul_one, hAi_mul i]
      rw [herase]
      have hk_term :
          M (Sum.inl k) * R (Sum.inl k) * (M (Sum.inl k))ᴴ =
            A k * (A k)ᴴ + 1 - A k - (A k)ᴴ := by
        simp only [M, R, ↓reduceIte, Matrix.mul_one, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
        abel
      rw [hk_term, hAi_mul k, hAk_conj]
      simp only [A]
      abel
    rw [← hmat_eq]
    simp only [Matrix.sum_apply]
  have hυ_mat :
      M (Sum.inr true) * R (Sum.inr true) * (M (Sum.inr true))ᴴ =
        ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (U_kᴴ * H_kᴴ * Φ * Φᴴ * H_k * U_k) := by
    simp only [M, R, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 1
    push_cast
    ring
  have hn_mat :
      M (Sum.inr false) * R (Sum.inr false) * (M (Sum.inr false))ᴴ =
        (σSq : ℂ) • (U_kᴴ * U_k) := by
    simp only [M, R, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.conjTranspose_conjTranspose]
  rw [hsum_inl, hυ_mat, hn_mat, mmseMatrix_def]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  ring

/-- Quadratic form identity `E_k = U_kᴴ V̄_k U_k + I_s - U_kᴴ S_k - S_kᴴ U_k` for `mmseMatrix`. -/
theorem mmseMatrix_eq_quadratic {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U_k : Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (k : Fin K) :
    mmseMatrix κ δ σSq G H_k Φ U_k W k =
      U_kᴴ * totalSignalCov κ δ σSq G H_k Φ W k * U_k + 1 -
        U_kᴴ * desiredChannelMatrix κ G H_k Φ (W k) -
        (desiredChannelMatrix κ G H_k Φ (W k))ᴴ * U_k := by
  rw [mmseMatrix_def, totalSignalCov_eq_sum_all, desiredChannelMatrix_def]
  have hsum :
      U_kᴴ * (∑ i : Fin K, ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k)) *
          U_k =
        ∑ i : Fin K,
          ((κ ^ 2 : ℝ) : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k * U_k) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have h1 :
      U_kᴴ * (((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * Φᴴ * H_k)) * U_k =
        ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (U_kᴴ * H_kᴴ * Φ * Φᴴ * H_k * U_k) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have h2 :
      U_kᴴ * ((σSq : ℂ) • (1 : Matrix (Fin M_r) (Fin M_r) ℂ)) * U_k =
        (σSq : ℂ) • (U_kᴴ * U_k) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have h3 :
      U_kᴴ * ((κ : ℂ) • (H_kᴴ * Φ * G * W k)) = (κ : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W k) := by
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
  have h4 :
      ((κ : ℂ) • (H_kᴴ * Φ * G * W k))ᴴ * U_k =
        (κ : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * H_k * U_k) := by
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hsum, h1, h2, h3, h4]

private theorem isHermitian_finsetSum {n ι : Type*} (s : Finset ι)
    (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.isHermitian_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isHermitian_ofReal_smul {n : Type*} (r : ℝ)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private theorem totalSignalCov_isHermitian {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    (totalSignalCov κ δ σSq G H_k Φ W k).IsHermitian := by
  rw [totalSignalCov_eq_sum_all]
  have h1 :
      (∑ i : Fin K,
        ((κ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k)).IsHermitian := by
    refine isHermitian_finsetSum _ _ fun i _ ↦ ?_
    rw [← desiredChannelMatrix_mul_conjTranspose]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  have h2 : (((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (H_kᴴ * Φ * Φᴴ * H_k)).IsHermitian := by
    have hmul : H_kᴴ * Φ * Φᴴ * H_k = (H_kᴴ * Φ) * (H_kᴴ * Φ)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul]
    exact isHermitian_ofReal_smul _ (Matrix.isHermitian_mul_conjTranspose_self _)
  have h3 : ((σSq : ℂ) • (1 : Matrix (Fin M_r) (Fin M_r) ℂ)).IsHermitian :=
    isHermitian_ofReal_smul σSq Matrix.isHermitian_one
  exact (h1.add h2).add h3

/-- The MMSE error covariance matrix `mmseMatrix` is Hermitian. -/
theorem mmseMatrix_isHermitian {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U_k : Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (k : Fin K) :
    (mmseMatrix κ δ σSq G H_k Φ U_k W k).IsHermitian := by
  rw [mmseMatrix_eq_quadratic, Matrix.IsHermitian]
  have hV := totalSignalCov_isHermitian κ δ σSq G H_k Φ W k
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, hV.eq, Matrix.mul_assoc]
  abel

private theorem ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := by
  rw [Complex.nonneg_iff]
  exact ⟨by simpa using hr, by simp⟩

/-- The MMSE error covariance matrix `mmseMatrix` is positive semidefinite whenever `0 ≤ σSq`. -/
theorem mmseMatrix_posSemidef {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U_k : Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (k : Fin K) :
    (mmseMatrix κ δ σSq G H_k Φ U_k W k).PosSemidef := by
  let A : Fin K → Matrix (Fin s) (Fin s) ℂ := fun i ↦
    (κ : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W i)
  have hAi_mul :
      ∀ i : Fin K,
        A i * (A i)ᴴ =
          ((κ ^ 2 : ℝ) : ℂ) •
            (U_kᴴ * H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k * U_k) := by
    intro i
    simp only [A, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, sq, Complex.ofReal_mul]
  have hAk_conj : (A k)ᴴ = (κ : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * H_k * U_k) := by
    simp only [A, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hdecomp :
      mmseMatrix κ δ σSq G H_k Φ U_k W k =
        (∑ i ∈ Finset.univ.erase k, A i * (A i)ᴴ) +
          (A k - 1) * (A k - 1)ᴴ +
          ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • ((U_kᴴ * H_kᴴ * Φ) * (U_kᴴ * H_kᴴ * Φ)ᴴ) +
          (σSq : ℂ) • (U_kᴴ * U_k) := by
    rw [mmseMatrix_def,
      ← Finset.add_sum_erase Finset.univ
        (fun i ↦ ((κ ^ 2 : ℝ) : ℂ) •
          (U_kᴴ * H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k * U_k))
        (Finset.mem_univ k)]
    have herase :
        (∑ i ∈ Finset.univ.erase k,
            ((κ ^ 2 : ℝ) : ℂ) • (U_kᴴ * H_kᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H_k * U_k)) =
          ∑ i ∈ Finset.univ.erase k, A i * (A i)ᴴ :=
      Finset.sum_congr rfl fun i _ ↦ (hAi_mul i).symm
    have hAk_sq :
        (A k - 1) * (A k - 1)ᴴ = A k * (A k)ᴴ + 1 - A k - (A k)ᴴ := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    have hΦ_mul :
        (U_kᴴ * H_kᴴ * Φ) * (U_kᴴ * H_kᴴ * Φ)ᴴ = U_kᴴ * H_kᴴ * Φ * Φᴴ * H_k * U_k := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [herase, hAk_sq, hAi_mul k, hAk_conj, hΦ_mul]
    simp only [A]
    abel
  rw [hdecomp]
  have h1 : (∑ i ∈ Finset.univ.erase k, A i * (A i)ᴴ).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ ↦ Matrix.posSemidef_self_mul_conjTranspose _
  have h2 : ((A k - 1) * (A k - 1)ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  have h3 :
      (((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • ((U_kᴴ * H_kᴴ * Φ) * (U_kᴴ * H_kᴴ * Φ)ᴴ)).PosSemidef :=
    (Matrix.posSemidef_self_mul_conjTranspose _).smul (ofReal_nonneg_complex (by positivity))
  have h4 : ((σSq : ℂ) • (U_kᴴ * U_k)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self _).smul (ofReal_nonneg_complex hσ)
  exact ((h1.add h2).add h3).add h4

end MMSEMatrix

/-! ### 2. WMMSE objective, optimal MMSE receiver, and auxiliary weight matrix -/

section WMMSEOptimization

/-- Per-user WMMSE objective `h_k(F, U, W, Φ) = log det(F_k) - Tr(F_k E_k) + s`. -/
noncomputable def wmmseUserObj {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) : ℝ :=
  Real.log (F k).det.re - ((F k) * mmseMatrix κ δ (σSq k) G (H k) Φ (U k) W k).trace.re + s

/-- Definitional equation for `ActiveITS.wmmseUserObj`. -/
theorem wmmseUserObj_def {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) :
    wmmseUserObj κ δ σSq G H F U W Φ k =
      Real.log (F k).det.re - ((F k) * mmseMatrix κ δ (σSq k) G (H k) Φ (U k) W k).trace.re +
        s := rfl

/-- Weighted total WMMSE objective `∑_k α_k h_k(F, U, W, Φ)`. -/
noncomputable def wmmseTotalObj {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ k : Fin K, α k * wmmseUserObj κ δ σSq G H F U W Φ k

/-- Definitional equation for `ActiveITS.wmmseTotalObj`. -/
theorem wmmseTotalObj_def {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) :
    wmmseTotalObj κ δ σSq α G H F U W Φ =
      ∑ k : Fin K, α k * wmmseUserObj κ δ σSq G H F U W Φ k := rfl

/-- Splits `wmmseTotalObj` into a `(W, Φ)`-independent log-determinant term minus the
weighted MMSE trace sum `∑ k, α k * Re Tr(F k * E_k)`. -/
theorem wmmseTotalObj_eq_const_sub_trace {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) :
    wmmseTotalObj κ δ σSq α G H F U W Φ =
      (∑ k : Fin K, α k * (Real.log (F k).det.re + s)) -
        ∑ k : Fin K,
          α k * ((F k) * mmseMatrix κ δ (σSq k) G (H k) Φ (U k) W k).trace.re := by
  rw [wmmseTotalObj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wmmseUserObj_def]
  ring

/-- For fixed `(F, U)`, comparing `wmmseTotalObj` at `(W₁, Φ₁)` versus `(W₂, Φ₂)` is
equivalent to the reverse comparison on the weighted MMSE trace objective
`∑ k, α k * Re Tr(F k * E_k)`. -/
theorem wmmseTotalObj_le_iff_trace_ge {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (W₁ W₂ : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ₁ Φ₂ : Matrix (Fin N) (Fin N) ℂ) :
    wmmseTotalObj κ δ σSq α G H F U W₁ Φ₁ ≤ wmmseTotalObj κ δ σSq α G H F U W₂ Φ₂ ↔
      (∑ k : Fin K,
        α k * ((F k) * mmseMatrix κ δ (σSq k) G (H k) Φ₂ (U k) W₂ k).trace.re) ≤
      ∑ k : Fin K,
        α k * ((F k) * mmseMatrix κ δ (σSq k) G (H k) Φ₁ (U k) W₁ k).trace.re := by
  rw [wmmseTotalObj_eq_const_sub_trace, wmmseTotalObj_eq_const_sub_trace]
  constructor <;> intro h <;> linarith

/-- Repaired optimal MMSE receive filter `U_k^⋆ = κ V̄_k⁻¹ H_kᴴ Φ G W_k` (restoring the factor
`κ`). -/
noncomputable def optMmseReceiver {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) : Matrix (Fin M_r) (Fin s) ℂ :=
  (κ : ℂ) • ((totalSignalCov κ δ σSq G H_k Φ W k)⁻¹ * H_kᴴ * Φ * G * W k)

/-- Definitional equation for `ActiveITS.optMmseReceiver`. -/
theorem optMmseReceiver_def {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    optMmseReceiver κ δ σSq G H_k Φ W k =
      (κ : ℂ) • ((totalSignalCov κ δ σSq G H_k Φ W k)⁻¹ * H_kᴴ * Φ * G * W k) := rfl

/-- Expresses `optMmseReceiver` as `V̄_k⁻¹ * S_k`. -/
theorem optMmseReceiver_eq_inv_mul_desired {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    optMmseReceiver κ δ σSq G H_k Φ W k =
      (totalSignalCov κ δ σSq G H_k Φ W k)⁻¹ * desiredChannelMatrix κ G H_k Φ (W k) := by
  rw [optMmseReceiver_def, desiredChannelMatrix_def]
  simp only [Matrix.mul_smul, Matrix.mul_assoc]

/-- Repaired optimal MMSE matrix `E_k^⋆ = I_s - κ^2 W_kᴴ Gᴴ Φᴴ H_k V̄_k⁻¹ H_kᴴ Φ G W_k` (restoring
`κ^2`). -/
noncomputable def optMmseMatrix {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) : Matrix (Fin s) (Fin s) ℂ :=
  (1 : Matrix (Fin s) (Fin s) ℂ) -
    ((κ ^ 2 : ℝ) : ℂ) •
      ((W k)ᴴ * Gᴴ * Φᴴ * H_k * (totalSignalCov κ δ σSq G H_k Φ W k)⁻¹ * H_kᴴ * Φ * G * W k)

/-- Definitional equation for `ActiveITS.optMmseMatrix`. -/
theorem optMmseMatrix_def {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    optMmseMatrix κ δ σSq G H_k Φ W k =
      (1 : Matrix (Fin s) (Fin s) ℂ) -
        ((κ ^ 2 : ℝ) : ℂ) •
          ((W k)ᴴ * Gᴴ * Φᴴ * H_k * (totalSignalCov κ δ σSq G H_k Φ W k)⁻¹ *
            H_kᴴ * Φ * G * W k) := rfl

private theorem optMmseMatrix_eq_one_sub_desired {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    optMmseMatrix κ δ σSq G H_k Φ W k =
      (1 : Matrix (Fin s) (Fin s) ℂ) -
        (desiredChannelMatrix κ G H_k Φ (W k))ᴴ *
          (totalSignalCov κ δ σSq G H_k Φ W k)⁻¹ *
          desiredChannelMatrix κ G H_k Φ (W k) := by
  rw [optMmseMatrix_def, desiredChannelMatrix_def]
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, sq, Complex.ofReal_mul]

/-- Evaluating `mmseMatrix` at `optMmseReceiver` yields `optMmseMatrix` whenever `0 < σSq`. -/
theorem mmseMatrix_optMmseReceiver_eq {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    mmseMatrix κ δ σSq G H_k Φ (optMmseReceiver κ δ σSq G H_k Φ W k) W k =
      optMmseMatrix κ δ σSq G H_k Φ W k := by
  have hV := totalSignalCov_posDef κ δ hσ G H_k Φ W k
  have hV_det : IsUnit (totalSignalCov κ δ σSq G H_k Φ W k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hV.isUnit
  have hV_inv_herm :
      (totalSignalCov κ δ σSq G H_k Φ W k)⁻¹ᴴ = (totalSignalCov κ δ σSq G H_k Φ W k)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hV.isHermitian.eq]
  have hV_inv_mul :
      (totalSignalCov κ δ σSq G H_k Φ W k)⁻¹ * totalSignalCov κ δ σSq G H_k Φ W k = 1 :=
    Matrix.nonsing_inv_mul _ hV_det
  rw [mmseMatrix_eq_quadratic, optMmseMatrix_eq_one_sub_desired, optMmseReceiver_eq_inv_mul_desired]
  simp only [Matrix.conjTranspose_mul, hV_inv_herm, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (totalSignalCov κ δ σSq G H_k Φ W k)⁻¹
      (totalSignalCov κ δ σSq G H_k Φ W k), hV_inv_mul, Matrix.one_mul]
  abel

/-- Exact completing-the-square identity for `mmseMatrix` around `optMmseReceiver`. -/
theorem mmseMatrix_sub_optMmseReceiver_eq {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U_k : Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (k : Fin K) :
    mmseMatrix κ δ σSq G H_k Φ U_k W k -
        mmseMatrix κ δ σSq G H_k Φ (optMmseReceiver κ δ σSq G H_k Φ W k) W k =
      (U_k - optMmseReceiver κ δ σSq G H_k Φ W k)ᴴ *
        totalSignalCov κ δ σSq G H_k Φ W k *
        (U_k - optMmseReceiver κ δ σSq G H_k Φ W k) := by
  have hV := totalSignalCov_posDef κ δ hσ G H_k Φ W k
  have hV_det : IsUnit (totalSignalCov κ δ σSq G H_k Φ W k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hV.isUnit
  have hV_inv_herm :
      (totalSignalCov κ δ σSq G H_k Φ W k)⁻¹ᴴ = (totalSignalCov κ δ σSq G H_k Φ W k)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hV.isHermitian.eq]
  have hV_mul_inv :
      totalSignalCov κ δ σSq G H_k Φ W k * (totalSignalCov κ δ σSq G H_k Φ W k)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hV_det
  have hV_inv_mul :
      (totalSignalCov κ δ σSq G H_k Φ W k)⁻¹ * totalSignalCov κ δ σSq G H_k Φ W k = 1 :=
    Matrix.nonsing_inv_mul _ hV_det
  set Vbar := totalSignalCov κ δ σSq G H_k Φ W k
  set S_k := desiredChannelMatrix κ G H_k Φ (W k)
  set U_opt := optMmseReceiver κ δ σSq G H_k Φ W k
  have hU_opt : U_opt = Vbar⁻¹ * S_k := optMmseReceiver_eq_inv_mul_desired κ δ σSq G H_k Φ W k
  have hU_opt_conj : U_optᴴ = S_kᴴ * Vbar⁻¹ := by
    rw [hU_opt, Matrix.conjTranspose_mul, hV_inv_herm]
  have hVU : Vbar * U_opt = S_k := by
    rw [hU_opt, ← Matrix.mul_assoc, hV_mul_inv, Matrix.one_mul]
  have hUV : U_optᴴ * Vbar = S_kᴴ := by
    rw [hU_opt_conj, Matrix.mul_assoc, hV_inv_mul, Matrix.mul_one]
  have hUVU : U_optᴴ * Vbar * U_opt = S_kᴴ * Vbar⁻¹ * S_k := by
    rw [hUV, hU_opt, Matrix.mul_assoc]
  rw [mmseMatrix_optMmseReceiver_eq κ δ hσ, mmseMatrix_eq_quadratic,
    optMmseMatrix_eq_one_sub_desired]
  change U_kᴴ * Vbar * U_k + 1 - U_kᴴ * S_k - S_kᴴ * U_k - (1 - S_kᴴ * Vbar⁻¹ * S_k) =
    (U_k - U_opt)ᴴ * Vbar * (U_k - U_opt)
  calc U_kᴴ * Vbar * U_k + 1 - U_kᴴ * S_k - S_kᴴ * U_k - (1 - S_kᴴ * Vbar⁻¹ * S_k)
      = U_kᴴ * Vbar * U_k - U_kᴴ * (Vbar * U_opt) - (U_optᴴ * Vbar) * U_k +
          U_optᴴ * Vbar * U_opt := by
        rw [hUVU, hVU, hUV]
        abel
    _ = (U_k - U_opt)ᴴ * Vbar * (U_k - U_opt) := by
        simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        abel

/-- Loewner optimality of `optMmseReceiver`: `E_k(U_k) - E_k(U_k^⋆)` is positive semidefinite for
all `U_k` whenever `0 < σSq`. -/
theorem optMmseReceiver_loewner_min {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (U_k : Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (k : Fin K) :
    (mmseMatrix κ δ σSq G H_k Φ U_k W k -
      mmseMatrix κ δ σSq G H_k Φ (optMmseReceiver κ δ σSq G H_k Φ W k) W k).PosSemidef := by
  rw [mmseMatrix_sub_optMmseReceiver_eq κ δ hσ]
  exact (totalSignalCov_posDef κ δ hσ G H_k Φ W k).posSemidef.conjTranspose_mul_mul_same _

section TraceAndOrder

open scoped MatrixOrder

private theorem re_trace_mul_nonneg_of_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have htr : (star X * X * B).trace = (X * B * Xᴴ).trace := by
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [htr]
  exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same X).trace_nonneg).1

end TraceAndOrder

/-- Weighted trace optimality of `optMmseReceiver`: for any positive semidefinite `F_k`,
`Re Tr(F_k E_k(U_k^⋆)) ≤ Re Tr(F_k E_k(U_k))` whenever `0 < σSq`. -/
theorem optMmseReceiver_minimizes_trace {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) {F_k : Matrix (Fin s) (Fin s) ℂ} (hF : F_k.PosSemidef)
    (U_k : Matrix (Fin M_r) (Fin s) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    (F_k * mmseMatrix κ δ σSq G H_k Φ (optMmseReceiver κ δ σSq G H_k Φ W k) W k).trace.re ≤
      (F_k * mmseMatrix κ δ σSq G H_k Φ U_k W k).trace.re := by
  have hdiff := optMmseReceiver_loewner_min κ δ hσ G H_k Φ U_k W k
  have htr := re_trace_mul_nonneg_of_posSemidef hF hdiff
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at htr
  linarith

/-- Per-user WMMSE maximization with respect to the receive filter `U_k`. -/
theorem optMmseReceiver_maximizes_wmmseUserObj {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) (hσ : 0 < σSq k) (hF : (F k).PosSemidef) :
    wmmseUserObj κ δ σSq G H F U W Φ k ≤
      wmmseUserObj κ δ σSq G H F
        (fun j ↦ optMmseReceiver κ δ (σSq j) G (H j) Φ W j) W Φ k := by
  rw [wmmseUserObj_def, wmmseUserObj_def]
  have htr := optMmseReceiver_minimizes_trace κ δ hσ G (H k) Φ hF (U k) W k
  linarith

/-- Global WMMSE objective maximization with respect to the receive filter family `U`. -/
theorem optMmseReceiver_maximizes_wmmse {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq α : Fin K → ℝ)
    (hσ : ∀ k, 0 < σSq k) (hα : ∀ k, 0 ≤ α k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).PosSemidef)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    wmmseTotalObj κ δ σSq α G H F U W Φ ≤
      wmmseTotalObj κ δ σSq α G H F
        (fun k ↦ optMmseReceiver κ δ (σSq k) G (H k) Φ W k) W Φ := by
  rw [wmmseTotalObj_def, wmmseTotalObj_def]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left
      (optMmseReceiver_maximizes_wmmseUserObj κ δ σSq G H F U W Φ k (hσ k) (hF k)) (hα k)

/-- **Woodbury identity for `optMmseMatrix`**: for `0 < σSq`,
`E_k^⋆ = (I_s + S_kᴴ V_k⁻¹ S_k)⁻¹`. -/
theorem optMmseMatrix_eq_inv_one_add {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    optMmseMatrix κ δ σSq G H_k Φ W k =
      ((1 : Matrix (Fin s) (Fin s) ℂ) +
        (desiredChannelMatrix κ G H_k Φ (W k))ᴴ *
          (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹ *
          desiredChannelMatrix κ G H_k Φ (W k))⁻¹ := by
  have hP : (1 : Matrix (Fin s) (Fin s) ℂ).PosDef := Matrix.PosDef.one
  have hV := interferenceNoiseCov_posDef κ δ hσ G H_k Φ W k
  have hQ : (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹.PosDef := hV.inv
  have hwood := hP.woodbury_inv_eq_sub' hQ (desiredChannelMatrix κ G H_k Φ (W k))ᴴ
  have hV_inv_inv :
      ((interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹)⁻¹ =
        interferenceNoiseCov κ δ σSq G H_k Φ W k :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV.isUnit)
  simp only [Matrix.conjTranspose_conjTranspose, inv_one, Matrix.one_mul, Matrix.mul_one,
    hV_inv_inv] at hwood
  rw [← totalSignalCov_eq_add_desired, ← optMmseMatrix_eq_one_sub_desired] at hwood
  exact hwood.symm

/-- The repaired optimal MMSE matrix `optMmseMatrix` is positive definite whenever `0 < σSq`. -/
theorem optMmseMatrix_posDef {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    (optMmseMatrix κ δ σSq G H_k Φ W k).PosDef := by
  rw [optMmseMatrix_eq_inv_one_add κ δ hσ]
  exact (one_add_desired_conj_inv_mul_posDef κ δ hσ G H_k Φ W k).inv

/-- Optimal auxiliary weight matrix `F_k^⋆ = (E_k^⋆)⁻¹` for user `k`. -/
noncomputable def optAuxWeight {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) : Matrix (Fin s) (Fin s) ℂ :=
  (optMmseMatrix κ δ σSq G H_k Φ W k)⁻¹

/-- Definitional equation for `ActiveITS.optAuxWeight`. -/
theorem optAuxWeight_def {M_t M_r N K s : ℕ} (κ δ σSq : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    optAuxWeight κ δ σSq G H_k Φ W k = (optMmseMatrix κ δ σSq G H_k Φ W k)⁻¹ := rfl

/-- Closed-form capacitance expression `F_k^⋆ = I_s + S_kᴴ V_k⁻¹ S_k` for `0 < σSq`. -/
theorem optAuxWeight_eq_one_add {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    optAuxWeight κ δ σSq G H_k Φ W k =
      (1 : Matrix (Fin s) (Fin s) ℂ) +
        (desiredChannelMatrix κ G H_k Φ (W k))ᴴ *
          (interferenceNoiseCov κ δ σSq G H_k Φ W k)⁻¹ *
          desiredChannelMatrix κ G H_k Φ (W k) := by
  rw [optAuxWeight_def, optMmseMatrix_eq_inv_one_add κ δ hσ]
  exact Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (one_add_desired_conj_inv_mul_posDef κ δ hσ G H_k Φ W k).isUnit)

/-- The optimal auxiliary weight matrix `optAuxWeight` is positive definite whenever `0 < σSq`. -/
theorem optAuxWeight_posDef {M_t M_r N K s : ℕ} (κ δ : ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G : Matrix (Fin N) (Fin M_t) ℂ) (H_k : Matrix (Fin N) (Fin M_r) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (k : Fin K) :
    (optAuxWeight κ δ σSq G H_k Φ W k).PosDef := by
  rw [optAuxWeight_def]
  exact (optMmseMatrix_posDef κ δ hσ G H_k Φ W k).inv

end WMMSEOptimization

/-! ### 3. Variational WMMSE upper bound and global equivalence with WSR -/

section Equivalence

section SpectralBound

open scoped MatrixOrder

private theorem log_det_sub_re_trace_le_neg_log_det {s : ℕ}
    {E F : Matrix (Fin s) (Fin s) ℂ} (hE : E.PosDef) (hF : F.PosDef) :
    Real.log F.det.re - (F * E).trace.re + s ≤ -Real.log E.det.re := by
  let E_sqrt := CFC.sqrt E
  have hsqrt_nonneg : 0 ≤ E_sqrt := CFC.sqrt_nonneg E
  have hsqrt_star : star E_sqrt = E_sqrt := hsqrt_nonneg.posSemidef.isHermitian.star_eq
  have hsqrt_sq : E_sqrt * E_sqrt = E := by
    rw [← sq]
    exact CFC.sq_sqrt E hE.posSemidef.nonneg
  have hE_det_unit : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hE.isUnit
  have hcomm : E⁻¹ * E_sqrt = E_sqrt * E⁻¹ := by
    calc E⁻¹ * E_sqrt
        = E⁻¹ * E_sqrt * (E * E⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hE_det_unit, Matrix.mul_one]
      _ = E⁻¹ * (E_sqrt * (E_sqrt * E_sqrt)) * E⁻¹ := by
          rw [← hsqrt_sq]
          simp only [Matrix.mul_assoc]
      _ = E⁻¹ * ((E_sqrt * E_sqrt) * E_sqrt) * E⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (E⁻¹ * E) * E_sqrt * E⁻¹ := by
          rw [hsqrt_sq]
          simp only [Matrix.mul_assoc]
      _ = E_sqrt * E⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hE_det_unit, Matrix.one_mul]
  have hsqrt_unit : IsUnit E_sqrt :=
    ⟨⟨E_sqrt, E_sqrt * E⁻¹,
      by rw [← Matrix.mul_assoc, hsqrt_sq, Matrix.mul_nonsing_inv _ hE_det_unit],
      by rw [← hcomm, Matrix.mul_assoc, hsqrt_sq, Matrix.nonsing_inv_mul _ hE_det_unit]⟩, rfl⟩
  let M := E_sqrt * F * E_sqrt
  have hM : M.PosDef := by
    simpa only [M, hsqrt_star] using hsqrt_unit.posDef_star_left_conjugate_iff.mpr hF
  have hE_det_eq : E.det = ((∏ i : Fin s, hE.1.eigenvalues i : ℝ) : ℂ) := by
    rw [hE.1.det_eq_prod_eigenvalues]
    simp
  have hF_det_eq : F.det = ((∏ i : Fin s, hF.1.eigenvalues i : ℝ) : ℂ) := by
    rw [hF.1.det_eq_prod_eigenvalues]
    simp
  have hM_det_eq : M.det = ((∏ i : Fin s, hM.1.eigenvalues i : ℝ) : ℂ) := by
    rw [hM.1.det_eq_prod_eigenvalues]
    simp
  have hE_det_re : E.det.re = ∏ i : Fin s, hE.1.eigenvalues i := by
    rw [hE_det_eq, Complex.ofReal_re]
  have hE_det_im : E.det.im = 0 := by
    rw [hE_det_eq, Complex.ofReal_im]
  have hF_det_re : F.det.re = ∏ i : Fin s, hF.1.eigenvalues i := by
    rw [hF_det_eq, Complex.ofReal_re]
  have hF_det_im : F.det.im = 0 := by
    rw [hF_det_eq, Complex.ofReal_im]
  have hM_det_re : M.det.re = ∏ i : Fin s, hM.1.eigenvalues i := by
    rw [hM_det_eq, Complex.ofReal_re]
  have hE_det_pos : 0 < E.det.re := by
    rw [hE_det_re]
    exact Finset.prod_pos fun i _ ↦ hE.eigenvalues_pos i
  have hF_det_pos : 0 < F.det.re := by
    rw [hF_det_re]
    exact Finset.prod_pos fun i _ ↦ hF.eigenvalues_pos i
  have hM_det_mul : M.det = E.det * F.det := by
    calc M.det = E_sqrt.det * F.det * E_sqrt.det := by
          simp only [M, Matrix.det_mul]
      _ = (E_sqrt * E_sqrt).det * F.det := by
          rw [Matrix.det_mul]
          ring
      _ = E.det * F.det := by rw [hsqrt_sq]
  have hM_det_re_mul : M.det.re = E.det.re * F.det.re := by
    rw [hM_det_mul, Complex.mul_re, hE_det_im, hF_det_im]
    ring
  have hlog_eq :
      Real.log F.det.re + Real.log E.det.re = ∑ i : Fin s, Real.log (hM.1.eigenvalues i) := by
    rw [← Real.log_mul hF_det_pos.ne' hE_det_pos.ne', mul_comm, ← hM_det_re_mul, hM_det_re,
      Real.log_prod fun i _ ↦ (hM.eigenvalues_pos i).ne']
  have htr_eq : (F * E).trace.re = ∑ i : Fin s, hM.1.eigenvalues i := by
    have htr_mat : (F * E).trace = M.trace := by
      calc (F * E).trace = (F * (E_sqrt * E_sqrt)).trace := by rw [hsqrt_sq]
        _ = (E_sqrt * F * E_sqrt).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [htr_mat, hM.1.trace_eq_sum_eigenvalues]
    simp
  have hsum_le :
      (∑ i : Fin s, Real.log (hM.1.eigenvalues i)) - (∑ i : Fin s, hM.1.eigenvalues i) + s ≤ 0 := by
    have hs_eq : (s : ℝ) = ∑ _ : Fin s, (1 : ℝ) := by simp
    rw [hs_eq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    linarith [Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i)]
  linarith

end SpectralBound

/-- **Variational WMMSE upper bound**: for any positive-definite auxiliary matrix `F k` and
arbitrary receive filter `U k`, `wmmseUserObj κ δ σSq G H F U W Φ k ≤ achievableRate ... k`
whenever `0 < σSq k`. -/
theorem wmmseUserObj_le_achievableRate {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) (hσ : 0 < σSq k) (hF : (F k).PosDef) :
    wmmseUserObj κ δ σSq G H F U W Φ k ≤ achievableRate κ δ (σSq k) G (H k) Φ W k := by
  have hU_le :
      wmmseUserObj κ δ σSq G H F U W Φ k ≤
        wmmseUserObj κ δ σSq G H F
          (fun j ↦ optMmseReceiver κ δ (σSq j) G (H j) Φ W j) W Φ k :=
    optMmseReceiver_maximizes_wmmseUserObj κ δ σSq G H F U W Φ k hσ hF.posSemidef
  have hE_pos := optMmseMatrix_posDef κ δ hσ G (H k) Φ W k
  have hF_opt_pos := optAuxWeight_posDef κ δ hσ G (H k) Φ W k
  have hE_det_eq :
      (optMmseMatrix κ δ (σSq k) G (H k) Φ W k).det =
        ((∏ i : Fin s, hE_pos.1.eigenvalues i : ℝ) : ℂ) := by
    rw [hE_pos.1.det_eq_prod_eigenvalues]
    simp
  have hF_opt_det_eq :
      (optAuxWeight κ δ (σSq k) G (H k) Φ W k).det =
        ((∏ i : Fin s, hF_opt_pos.1.eigenvalues i : ℝ) : ℂ) := by
    rw [hF_opt_pos.1.det_eq_prod_eigenvalues]
    simp
  have hE_det_re :
      (optMmseMatrix κ δ (σSq k) G (H k) Φ W k).det.re =
        ∏ i : Fin s, hE_pos.1.eigenvalues i := by
    rw [hE_det_eq, Complex.ofReal_re]
  have hE_det_im : (optMmseMatrix κ δ (σSq k) G (H k) Φ W k).det.im = 0 := by
    rw [hE_det_eq, Complex.ofReal_im]
  have hF_opt_det_im : (optAuxWeight κ δ (σSq k) G (H k) Φ W k).det.im = 0 := by
    rw [hF_opt_det_eq, Complex.ofReal_im]
  have hE_det_pos : 0 < (optMmseMatrix κ δ (σSq k) G (H k) Φ W k).det.re := by
    rw [hE_det_re]
    exact Finset.prod_pos fun i _ ↦ hE_pos.eigenvalues_pos i
  have hprod_det :
      (optAuxWeight κ δ (σSq k) G (H k) Φ W k).det *
        (optMmseMatrix κ δ (σSq k) G (H k) Φ W k).det = 1 := by
    rw [← Matrix.det_mul, optAuxWeight_def,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hE_pos.isUnit),
      Matrix.det_one]
  have hprod_re :
      (optAuxWeight κ δ (σSq k) G (H k) Φ W k).det.re *
        (optMmseMatrix κ δ (σSq k) G (H k) Φ W k).det.re = 1 := by
    have hre := congrArg Complex.re hprod_det
    rw [Complex.mul_re, hF_opt_det_im, hE_det_im, Complex.one_re] at hre
    linarith
  have hinv_re :
      (optAuxWeight κ δ (σSq k) G (H k) Φ W k).det.re =
        ((optMmseMatrix κ δ (σSq k) G (H k) Φ W k).det.re)⁻¹ :=
    eq_inv_of_mul_eq_one_left hprod_re
  have hrate_eq :
      -Real.log (optMmseMatrix κ δ (σSq k) G (H k) Φ W k).det.re =
        achievableRate κ δ (σSq k) G (H k) Φ W k := by
    rw [← Real.log_inv, ← hinv_re, optAuxWeight_eq_one_add κ δ hσ,
      ← det_one_add_sinrMatrix_eq, ← achievableRate_def]
  have hbound :
      wmmseUserObj κ δ σSq G H F
        (fun j ↦ optMmseReceiver κ δ (σSq j) G (H j) Φ W j) W Φ k ≤
      achievableRate κ δ (σSq k) G (H k) Φ W k := by
    rw [wmmseUserObj_def, mmseMatrix_optMmseReceiver_eq κ δ hσ, ← hrate_eq]
    exact log_det_sub_re_trace_le_neg_log_det hE_pos hF
  exact hU_le.trans hbound

/-- **Exact attainment at the WMMSE stationary point**: evaluating `wmmseUserObj` at
`F = optAuxWeight` and `U = optMmseReceiver` recovers `achievableRate` whenever `0 < σSq k`. -/
theorem wmmseUserObj_opt_eq_achievableRate {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) (hσ : 0 < σSq k) :
    wmmseUserObj κ δ σSq G H
      (fun j ↦ optAuxWeight κ δ (σSq j) G (H j) Φ W j)
      (fun j ↦ optMmseReceiver κ δ (σSq j) G (H j) Φ W j) W Φ k =
    achievableRate κ δ (σSq k) G (H k) Φ W k := by
  have hE_pos := optMmseMatrix_posDef κ δ hσ G (H k) Φ W k
  rw [wmmseUserObj_def, mmseMatrix_optMmseReceiver_eq κ δ hσ, optAuxWeight_def,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hE_pos.isUnit),
    Matrix.trace_one, Complex.natCast_re, Fintype.card_fin, ← optAuxWeight_def,
    optAuxWeight_eq_one_add κ δ hσ, ← det_one_add_sinrMatrix_eq, ← achievableRate_def]
  ring

/-- **Global WMMSE--WSR equivalence**: for `0 < σSq k` and `0 ≤ α k` for all `k`, the weighted
WMMSE objective `wmmseTotalObj` is globally bounded above by `weightedSumRate` over all
positive-definite `F` and arbitrary `U`, with equality at `(optAuxWeight, optMmseReceiver)`. -/
theorem wmmse_equivalence {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq α : Fin K → ℝ)
    (hσ : ∀ k, 0 < σSq k) (hα : ∀ k, 0 ≤ α k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) :
    (∀ (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ),
      (∀ k, (F k).PosDef) →
      wmmseTotalObj κ δ σSq α G H F U W Φ ≤ weightedSumRate κ δ σSq α G H Φ W) ∧
    wmmseTotalObj κ δ σSq α G H
      (fun k ↦ optAuxWeight κ δ (σSq k) G (H k) Φ W k)
      (fun k ↦ optMmseReceiver κ δ (σSq k) G (H k) Φ W k) W Φ =
    weightedSumRate κ δ σSq α G H Φ W := by
  refine ⟨fun F U hF ↦ ?_, ?_⟩
  · rw [wmmseTotalObj_def, weightedSumRate_def]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left
        (wmmseUserObj_le_achievableRate κ δ σSq G H F U W Φ k (hσ k) (hF k)) (hα k)
  · rw [wmmseTotalObj_def, weightedSumRate_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [wmmseUserObj_opt_eq_achievableRate κ δ σSq G H W Φ k (hσ k)]

/-- **Source discrepancy counterexample (`arXiv:2206.13801v1`, Subsection III.A, eq. (13)–(15))**:
on a non-degenerate single-user active-ITS configuration (`M_t = M_r = N = K = s = 1`, `κ = 1/2`,
`δ = 1`, `σSq = 1`, unit channels `G = H_0 = Φ = W_0 = 1`), the unscaled receiver
`U_raw = V̄_0⁻¹ H_0ᴴ Φ G W_0` (omitting `κ`) yields strictly larger MSE than `optMmseReceiver`
(`5/6 < 1`) and fails to attain `achievableRate` under the unscaled weight `(1 - 2/3)⁻¹ = 3`
(`log 3 - 2 < log(6/5)`). -/
theorem erratum_unscaled_mmseReceiver_suboptimal :
    let κ : ℝ := 1 / 2
    let δ : ℝ := 1
    let σSq : ℝ := 1
    let G : Matrix (Fin 1) (Fin 1) ℂ := 1
    let H_0 : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Φ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let W : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let U_raw : Matrix (Fin 1) (Fin 1) ℂ :=
      (totalSignalCov κ δ σSq G H_0 Φ W 0)⁻¹ * H_0ᴴ * Φ * G * W 0
    let F_raw : Matrix (Fin 1) (Fin 1) ℂ :=
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) -
        (W 0)ᴴ * Gᴴ * Φᴴ * H_0 * (totalSignalCov κ δ σSq G H_0 Φ W 0)⁻¹ *
          H_0ᴴ * Φ * G * W 0)⁻¹
    ((mmseMatrix κ δ σSq G H_0 Φ (optMmseReceiver κ δ σSq G H_0 Φ W 0) W 0).trace.re <
        (mmseMatrix κ δ σSq G H_0 Φ U_raw W 0).trace.re) ∧
      wmmseUserObj κ δ (fun _ ↦ σSq) G (fun _ ↦ H_0) (fun _ ↦ F_raw) (fun _ ↦ U_raw) W Φ 0 <
        achievableRate κ δ σSq G H_0 Φ W 0 := by
  intro κ δ σSq G H_0 Φ W U_raw F_raw
  have hV_eq :
      totalSignalCov κ δ σSq G H_0 Φ W 0 = ((3 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [totalSignalCov_eq_sum_all]
    ext i j; fin_cases i; fin_cases j
    simp [κ, δ, σSq, G, H_0, Φ, W]
    norm_num
  have hV_inv : (totalSignalCov κ δ σSq G H_0 Φ W 0)⁻¹ =
      ((2 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [hV_eq]
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp
  have hU_raw : U_raw = ((2 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    simp only [U_raw, hV_inv, G, H_0, Φ, W, Matrix.conjTranspose_one, Matrix.mul_one]
  have hU_opt : optMmseReceiver κ δ σSq G H_0 Φ W 0 =
      ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [optMmseReceiver_def, hV_inv]
    ext i j; fin_cases i; fin_cases j
    simp [κ, G, H_0, Φ, W]; norm_num
  have hE_raw : (mmseMatrix κ δ σSq G H_0 Φ U_raw W 0).trace.re = 1 := by
    rw [mmseMatrix_def, hU_raw]
    simp [κ, δ, σSq, G, H_0, Φ, W]
    norm_num
  have hE_opt :
      (mmseMatrix κ δ σSq G H_0 Φ (optMmseReceiver κ δ σSq G H_0 Φ W 0) W 0).trace.re = 5 / 6 := by
    rw [mmseMatrix_def, hU_opt]
    simp [κ, δ, σSq, G, H_0, Φ, W, Complex.add_re, Complex.sub_re, Complex.mul_re]
    norm_num
  have hF_raw : F_raw = ((3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have hinner : (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        (W 0)ᴴ * Gᴴ * Φᴴ * H_0 * (totalSignalCov κ δ σSq G H_0 Φ W 0)⁻¹ * H_0ᴴ * Φ * G * W 0 =
        ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hV_inv]
      ext i j; fin_cases i; fin_cases j
      simp [G, H_0, Φ, W]; norm_num
    dsimp only [F_raw]
    rw [hinner]
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp
  have hwmmse_raw :
      wmmseUserObj κ δ (fun _ ↦ σSq) G (fun _ ↦ H_0) (fun _ ↦ F_raw) (fun _ ↦ U_raw) W Φ 0 =
        Real.log 3 - 2 := by
    rw [wmmseUserObj_def, hF_raw]
    have hdet : (((3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det.re = 3 := by simp
    have htr : (((3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) *
        mmseMatrix κ δ σSq G H_0 Φ U_raw W 0).trace.re = 3 := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, hE_raw]
      norm_num
    rw [hdet, htr]
    ring
  have hrate : achievableRate κ δ σSq G H_0 Φ W 0 = Real.log (6 / 5) := by
    rw [achievableRate_def, sinrMatrix_def]
    have hV0 : interferenceNoiseCov κ δ σSq G H_0 Φ W 0 =
        ((5 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [interferenceNoiseCov_def]
      ext i j; fin_cases i; fin_cases j
      simp [κ, δ, σSq, G, H_0, Φ]; norm_num
    have hV0_inv : (interferenceNoiseCov κ δ σSq G H_0 Φ W 0)⁻¹ =
        ((4 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hV0]
      refine Matrix.inv_eq_left_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp
    rw [hV0_inv]
    have hdet : ((1 : Matrix (Fin 1) (Fin 1) ℂ) +
        ((κ ^ 2 : ℝ) : ℂ) • (H_0ᴴ * Φ * G * W 0 * (W 0)ᴴ * Gᴴ * Φᴴ * H_0) *
          (((4 / 5 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).det.re = 6 / 5 := by
      simp [κ, G, H_0, Φ, W]
      norm_num
    rw [hdet]
  refine ⟨by linarith, ?_⟩
  rw [hwmmse_raw, hrate]
  have hlog : Real.log 3 - Real.log (6 / 5) = Real.log (5 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hle : Real.log (5 / 2) ≤ 3 / 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
  linarith

end Equivalence

end Papers.arxiv_2206_13801
