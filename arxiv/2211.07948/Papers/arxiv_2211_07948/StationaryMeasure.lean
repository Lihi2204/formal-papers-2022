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

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2211_07948.ProbabilityFormula

/-!
# The Uniform Measure as a Stationary Measure of the Hypercube Quantum Walk

Formalization under standard Lean axioms of Subsection 3.5 (*The uniform measure as a stationary
measure*, lines 877–977 of `main.tex`) of Ce Wang, *The uniform
measure for quantum walk on hypercube: A quantum Bernoulli noises approach*, `arXiv:2211.07948v1`.

Given a fixed nonnegative integer horizon `n : ℕ` and an inhomogeneous Bernoulli parameter sequence
`p : ℕ → ℝ` with `0 < p m < 1`, we formalize probability measures on the power-set hypercube
vertex set `↥((Finset.Iic n).powerset)`, the uniform measure `hypercubeUniformMeasure n` taking
constant value `1 / 2 ^ (n + 1)` together with its bridges to Mathlib's
`MeasureTheory.Measure.uniformOfFinset` and `ProbabilityTheory.uniformOn`, stationary measures of
the discrete-time hypercube quantum walk `quantumWalkEvolution p hp n C` (`isStationaryMeasure`),
and the predicate `producesUniformStationaryMeasure` asserting that a unit initial state produces
the uniform measure at every discrete time step `t : ℕ`.

We then prove that every pure dual Walsh–Hadamard initial state `dualChaosVec p hp n γ ⊗ₜ[ℂ] u`
with `‖u‖ ^ 2 = 1` produces the uniform measure as its stationary measure (establishing in
particular that the uniform measure is always a stationary measure whenever the coin space is
nonzero), and that any unit initial state `Ψ` whose coin-space components
`coinComponent p hp n e Ψ τ` are mutually orthogonal eigenvectors of the corresponding
vertex-weighted coin sums `weightedCoinSum C (τ : Finset ℕ)` likewise produces the uniform measure
as its stationary measure. We conclude with concrete intended-domain positive and negative
witnesses on `coordProjCoin n`.

## Main declarations

* `Papers.«arxiv-2211.07948».isHypercubeProbMeasure`,
  `Papers.«arxiv-2211.07948».hypercubeUniformMeasure`,
  `Papers.«arxiv-2211.07948».isHypercubeProbMeasure_hypercubeUniformMeasure`,
  `Papers.«arxiv-2211.07948».uniformOfFinset_apply_singleton_toReal_eq_hypercubeUniformMeasure`,
  `Papers.«arxiv-2211.07948».uniformOn_univ_apply_singleton_toReal_eq_hypercubeUniformMeasure`,
  `Papers.«arxiv-2211.07948».uniformOn_univ_toPMF_toReal_eq_hypercubeUniformMeasure`:
  probability measures and the uniform measure `κ_n` on `↥((Finset.Iic n).powerset)`, bridged to
  Mathlib's `MeasureTheory.Measure.uniformOfFinset`, `ProbabilityTheory.uniformOn`, and `PMF`.
* `Papers.«arxiv-2211.07948».isStationaryMeasure`,
  `Papers.«arxiv-2211.07948».producesUniformStationaryMeasure`,
  `Papers.«arxiv-2211.07948».isStationaryMeasure_iff_of_orthonormalBasis`,
  `Papers.«arxiv-2211.07948».producesUniformStationaryMeasure_iff_of_orthonormalBasis`,
  `Papers.«arxiv-2211.07948».producesUniformStationaryMeasure.isStationaryMeasure`:
  stationary measures and uniform-stationary initial states of the hypercube quantum walk, together
  with coin-basis independence.
* `Papers.«arxiv-2211.07948».producesUniformStationaryMeasure_dualChaosVec_tmul`,
  `Papers.«arxiv-2211.07948».isStationaryMeasure_hypercubeUniformMeasure`:
  every normalized pure dual-chaos state `Ẑ_γ ⊗ u` produces the uniform stationary measure, so the
  uniform measure `κ_n` is always stationary for any coin operator system on a nonzero
  finite-dimensional coin space.
* `Papers.«arxiv-2211.07948».producesUniformStationaryMeasure_of_eigen_orthogonal`,
  `Papers.«arxiv-2211.07948».producesUniformStationaryMeasure_of_hasEigenvector_orthogonal`:
  every unit state `Ψ` whose coin-space components `u_τ` are pairwise orthogonal eigenvectors of the
  weighted coin sums `weightedCoinSum C (τ : Finset ℕ)` produces the uniform stationary measure.
* `Papers.«arxiv-2211.07948».producesUniformStationaryMeasure_coordProjCoin_dualChaosVec_tmul`,
  `Papers.«arxiv-2211.07948».not_producesUniformStationaryMeasure_coordProjCoin_localized`:
  positive and negative intended-domain witnesses on `coordProjCoin n` and
  `EuclideanSpace ℂ (Fin (n + 1))`.

## Source correspondence

* `arXiv:2211.07948v1` (`main.tex`), Subsection 3.5 (lines 877–977):
  - Probability measures and uniform measure `κ_n` on `Γ_n` (lines 887–892):
    `isHypercubeProbMeasure`, `hypercubeUniformMeasure`,
    `isHypercubeProbMeasure_hypercubeUniformMeasure`,
    `uniformOfFinset_apply_singleton_toReal_eq_hypercubeUniformMeasure`,
    `uniformOn_univ_apply_singleton_toReal_eq_hypercubeUniformMeasure`,
    `uniformOn_univ_toPMF_toReal_eq_hypercubeUniformMeasure`.
  - Definition 3.6 (lines 893–902):
    `isStationaryMeasure`, `producesUniformStationaryMeasure`,
    `isStationaryMeasure_iff_of_orthonormalBasis`,
    `producesUniformStationaryMeasure_iff_of_orthonormalBasis`,
    `producesUniformStationaryMeasure.isStationaryMeasure`.
  - Theorem 3.16 (lines 905–933):
    `producesUniformStationaryMeasure_dualChaosVec_tmul`,
    `isStationaryMeasure_hypercubeUniformMeasure`.
  - Theorem 3.17 (lines 942–976):
    `producesUniformStationaryMeasure_of_eigen_orthogonal`,
    `producesUniformStationaryMeasure_of_hasEigenvector_orthogonal`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_07948

open MeasureTheory ProbabilityTheory
open scoped TensorProduct ENNReal

/-! ### Probability measures and the uniform measure on `↥((Finset.Iic n).powerset)` -/

section HypercubeMeasures

/-- A real-valued function `ν : ↥((Finset.Iic n).powerset) → ℝ` is a probability measure on the
power-set hypercube vertex set `↥((Finset.Iic n).powerset)` if it is pointwise nonnegative and sums
to `1`. -/
def isHypercubeProbMeasure (n : ℕ) (ν : ↥((Finset.Iic n).powerset) → ℝ) : Prop :=
  (∀ σ : ↥((Finset.Iic n).powerset), 0 ≤ ν σ) ∧
    (∑ σ : ↥((Finset.Iic n).powerset), ν σ) = 1

theorem isHypercubeProbMeasure_def (n : ℕ) (ν : ↥((Finset.Iic n).powerset) → ℝ) :
    isHypercubeProbMeasure n ν ↔
      (∀ σ : ↥((Finset.Iic n).powerset), 0 ≤ ν σ) ∧
        (∑ σ : ↥((Finset.Iic n).powerset), ν σ) = 1 := by
  rfl

@[simp, grind =]
theorem isHypercubeProbMeasure_iff {n : ℕ} {ν : ↥((Finset.Iic n).powerset) → ℝ} :
    isHypercubeProbMeasure n ν ↔
      (∀ σ : ↥((Finset.Iic n).powerset), 0 ≤ ν σ) ∧
        (∑ σ : ↥((Finset.Iic n).powerset), ν σ) = 1 := by
  rfl

/-- The uniform probability measure `κ_n(σ) = 1 / 2 ^ (n + 1)` on the power-set hypercube vertex
set `↥((Finset.Iic n).powerset)`. -/
def hypercubeUniformMeasure (n : ℕ) : ↥((Finset.Iic n).powerset) → ℝ :=
  fun _ ↦ 1 / (2 ^ (n + 1) : ℝ)

theorem hypercubeUniformMeasure_def (n : ℕ) :
    hypercubeUniformMeasure n = fun _ ↦ 1 / (2 ^ (n + 1) : ℝ) := by
  rfl

@[simp, grind =]
theorem hypercubeUniformMeasure_apply (n : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    hypercubeUniformMeasure n σ = 1 / (2 ^ (n + 1) : ℝ) := by
  rfl

/-- The uniform measure `hypercubeUniformMeasure n` is a probability measure on
`↥((Finset.Iic n).powerset)`. -/
theorem isHypercubeProbMeasure_hypercubeUniformMeasure (n : ℕ) :
    isHypercubeProbMeasure n (hypercubeUniformMeasure n) := by
  refine ⟨fun _ ↦ by rw [hypercubeUniformMeasure_apply]; positivity, ?_⟩
  simp only [hypercubeUniformMeasure_apply, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powerset, Nat.card_Iic, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_one_div_cancel (by positivity : (2 ^ (n + 1) : ℝ) ≠ 0)

/-- Bridge to Mathlib's `MeasureTheory.Measure.uniformOfFinset`: the real singleton mass of the
uniform measure on `Finset.univ : Finset ↥((Finset.Iic n).powerset)` agrees pointwise with
`hypercubeUniformMeasure n`. -/
theorem uniformOfFinset_apply_singleton_toReal_eq_hypercubeUniformMeasure
    (n : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    (Measure.uniformOfFinset (Finset.univ : Finset ↥((Finset.Iic n).powerset)) {σ}).toReal =
      hypercubeUniformMeasure n σ := by
  rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ σ),
    Finset.card_univ, Fintype.card_coe, Finset.card_powerset, Nat.card_Iic, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, hypercubeUniformMeasure_apply, one_div]

/-- Bridge to Mathlib's `ProbabilityTheory.uniformOn`: the real singleton mass of
`uniformOn (Set.univ : Set ↥((Finset.Iic n).powerset))` agrees pointwise with
`hypercubeUniformMeasure n`. -/
theorem uniformOn_univ_apply_singleton_toReal_eq_hypercubeUniformMeasure
    (n : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    (uniformOn (Set.univ : Set ↥((Finset.Iic n).powerset)) {σ}).toReal =
      hypercubeUniformMeasure n σ := by
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_coe, Finset.card_powerset,
    Nat.card_Iic, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, Nat.cast_pow,
    Nat.cast_ofNat, hypercubeUniformMeasure_apply]

/-- Bridge to Mathlib's `PMF` via `(uniformOn Set.univ).toPMF`: evaluating the uniform `PMF` on
`↥((Finset.Iic n).powerset)` and taking `.toReal` agrees pointwise with
`hypercubeUniformMeasure n`. -/
theorem uniformOn_univ_toPMF_toReal_eq_hypercubeUniformMeasure
    (n : ℕ) (σ : ↥((Finset.Iic n).powerset)) :
    ((uniformOn (Set.univ : Set ↥((Finset.Iic n).powerset))).toPMF σ).toReal =
      hypercubeUniformMeasure n σ := by
  rw [Measure.toPMF_apply, uniformOn_univ_apply_singleton_toReal_eq_hypercubeUniformMeasure]

end HypercubeMeasures

/-! ### Stationary measures and uniform-stationary initial states -/

section StationaryDefinitions

variable (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A probability measure `ν` on `↥((Finset.Iic n).powerset)` is a stationary measure of the
hypercube quantum walk associated to `C` and orthonormal coin basis `e` if there exists a unit
initial state `Ψ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K` whose time-`t` position distribution
`walkPositionProb p hp n C e Ψ t` equals `ν` for every `t : ℕ`. -/
def isStationaryMeasure (C : Fin (n + 1) → K →L[ℂ] K)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (ν : ↥((Finset.Iic n).powerset) → ℝ) : Prop :=
  isHypercubeProbMeasure n ν ∧
    ∃ Ψ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K,
      ‖Ψ‖ = 1 ∧ ∀ (σ : ↥((Finset.Iic n).powerset)) (t : ℕ),
        ν σ = walkPositionProb p hp n C e Ψ t σ

theorem isStationaryMeasure_def (C : Fin (n + 1) → K →L[ℂ] K)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (ν : ↥((Finset.Iic n).powerset) → ℝ) :
    isStationaryMeasure p hp n C e ν ↔
      isHypercubeProbMeasure n ν ∧
        ∃ Ψ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K,
          ‖Ψ‖ = 1 ∧ ∀ (σ : ↥((Finset.Iic n).powerset)) (t : ℕ),
            ν σ = walkPositionProb p hp n C e Ψ t σ := by
  rfl

@[simp, grind =]
theorem isStationaryMeasure_iff {C : Fin (n + 1) → K →L[ℂ] K}
    {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℂ K}
    {ν : ↥((Finset.Iic n).powerset) → ℝ} :
    isStationaryMeasure p hp n C e ν ↔
      isHypercubeProbMeasure n ν ∧
        ∃ Ψ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K,
          ‖Ψ‖ = 1 ∧ ∀ (σ : ↥((Finset.Iic n).powerset)) (t : ℕ),
            ν σ = walkPositionProb p hp n C e Ψ t σ := by
  rfl

/-- A state `Ψ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K` produces the uniform measure as a stationary
measure of the hypercube quantum walk if `Ψ` has unit norm and its time-`t` position distribution
equals `hypercubeUniformMeasure n` at every vertex `σ` and every time `t : ℕ`. -/
def producesUniformStationaryMeasure (C : Fin (n + 1) → K →L[ℂ] K)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Ψ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) : Prop :=
  ‖Ψ‖ = 1 ∧ ∀ (σ : ↥((Finset.Iic n).powerset)) (t : ℕ),
    hypercubeUniformMeasure n σ = walkPositionProb p hp n C e Ψ t σ

theorem producesUniformStationaryMeasure_def (C : Fin (n + 1) → K →L[ℂ] K)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (Ψ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) :
    producesUniformStationaryMeasure p hp n C e Ψ ↔
      ‖Ψ‖ = 1 ∧ ∀ (σ : ↥((Finset.Iic n).powerset)) (t : ℕ),
        hypercubeUniformMeasure n σ = walkPositionProb p hp n C e Ψ t σ := by
  rfl

@[simp, grind =]
theorem producesUniformStationaryMeasure_iff {C : Fin (n + 1) → K →L[ℂ] K}
    {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℂ K}
    {Ψ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K} :
    producesUniformStationaryMeasure p hp n C e Ψ ↔
      ‖Ψ‖ = 1 ∧ ∀ (σ : ↥((Finset.Iic n).powerset)) (t : ℕ),
        hypercubeUniformMeasure n σ = walkPositionProb p hp n C e Ψ t σ := by
  rfl

/-- Stationarity of a measure `ν` on `↥((Finset.Iic n).powerset)` is independent of the choice of
finite orthonormal basis `e` of the coin space `K`. -/
theorem isStationaryMeasure_iff_of_orthonormalBasis
    (C : Fin (n + 1) → K →L[ℂ] K) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : OrthonormalBasis ι ℂ K) (e' : OrthonormalBasis ι' ℂ K)
    (ν : ↥((Finset.Iic n).powerset) → ℝ) :
    isStationaryMeasure p hp n C e ν ↔ isStationaryMeasure p hp n C e' ν := by
  simp only [isStationaryMeasure_iff]
  simp_rw [walkPositionProb_eq_of_orthonormalBasis p hp n C e e']

/-- Whether an initial state `Ψ` produces the uniform stationary measure is independent of the
choice of finite orthonormal basis `e` of the coin space `K`. -/
theorem producesUniformStationaryMeasure_iff_of_orthonormalBasis
    (C : Fin (n + 1) → K →L[ℂ] K) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : OrthonormalBasis ι ℂ K) (e' : OrthonormalBasis ι' ℂ K)
    (Ψ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K) :
    producesUniformStationaryMeasure p hp n C e Ψ ↔
      producesUniformStationaryMeasure p hp n C e' Ψ := by
  simp only [producesUniformStationaryMeasure_iff]
  simp_rw [walkPositionProb_eq_of_orthonormalBasis p hp n C e e']

/-- If an initial state `Ψ` produces the uniform stationary measure, then
`hypercubeUniformMeasure n` is a stationary measure of the hypercube quantum walk. -/
theorem producesUniformStationaryMeasure.isStationaryMeasure
    {C : Fin (n + 1) → K →L[ℂ] K} {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℂ K}
    {Ψ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K}
    (hΨ : producesUniformStationaryMeasure p hp n C e Ψ) :
    isStationaryMeasure p hp n C e (hypercubeUniformMeasure n) :=
  ⟨isHypercubeProbMeasure_hypercubeUniformMeasure n, Ψ, hΨ.1, hΨ.2⟩

end StationaryDefinitions

/-! ### Uniform stationary measure from dual-chaos and orthogonal-eigenvector states -/

section UniformStationaryHelpers

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private lemma continuousLinearMap_pow_apply_of_apply_eq_smul
    (T : K →L[ℂ] K) {b : ℂ} {v : K} (hv : T v = b • v) (t : ℕ) :
    (T ^ t) v = b ^ t • v := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, mul_comm, pow_succ']

private lemma norm_sum_sq_of_pairwise_inner_eq_zero
    {α : Type*} (s : Finset α) (v : α → K)
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → inner ℂ (v a) (v b) = 0) :
    ‖∑ a ∈ s, v a‖ ^ 2 = ∑ a ∈ s, ‖v a‖ ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  have hsum : (∑ a ∈ s, inner ℂ (v a) (∑ b ∈ s, v b)) = ∑ a ∈ s, inner ℂ (v a) (v a) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [inner_sum]
    exact Finset.sum_eq_single a (fun b hb hba ↦ horth a ha b hb hba.symm) (fun h ↦ absurd ha h)
  rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (v a)

end UniformStationaryHelpers

section UniformStationaryTheorems

variable (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- For every coin operator system `C`, every vertex `γ : ↥((Finset.Iic n).powerset)`, and every
vector `u : K` with `‖u‖ ^ 2 = 1`, the pure dual Walsh–Hadamard state
`dualChaosVec p hp n γ ⊗ₜ[ℂ] u` produces `hypercubeUniformMeasure n` as its stationary measure. -/
theorem producesUniformStationaryMeasure_dualChaosVec_tmul
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    (γ : ↥((Finset.Iic n).powerset)) (u : K) (hu : ‖u‖ ^ 2 = 1) :
    producesUniformStationaryMeasure p hp n C e (dualChaosVec p hp n γ ⊗ₜ[ℂ] u) := by
  have hnorm_u : ‖u‖ = 1 := by
    nlinarith [norm_nonneg u]
  refine ⟨?_, fun σ t ↦ ?_⟩
  · rw [TensorProduct.norm_tmul, norm_dualChaosVec, hnorm_u, one_mul]
  · rw [walkPositionProb_dualChaosVec_tmul_of_isCoinOperatorSystem p hp n hC e γ u t σ,
      hu, mul_one, hypercubeUniformMeasure_apply]

/-- Whenever the coin space `K` has a nonempty finite orthonormal basis `e` and `C` is a coin
operator system on `K`, the uniform measure `hypercubeUniformMeasure n` is a stationary measure of
the hypercube quantum walk. -/
theorem isStationaryMeasure_hypercubeUniformMeasure
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C)
    {ι : Type*} [Fintype ι] [Nonempty ι] (e : OrthonormalBasis ι ℂ K) :
    isStationaryMeasure p hp n C e (hypercubeUniformMeasure n) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi : ‖e i‖ ^ 2 = 1 := by
    rw [e.orthonormal.1 i, one_pow]
  exact (producesUniformStationaryMeasure_dualChaosVec_tmul p hp n hC e
    ⟨∅, Finset.empty_mem_powerset _⟩ (e i) hi).isStationaryMeasure

/-- If `Ψ` is a unit initial state whose coin-space components `u_τ = coinComponent p hp n e Ψ τ`
satisfy `weightedCoinSum C (τ : Finset ℕ) u_τ = b_τ • u_τ` for some scalars `b_τ : ℂ` and are
pairwise orthogonal (`inner ℂ u_{τ₁} u_{τ₂} = 0` for `τ₁ ≠ τ₂`), then `Ψ` produces
`hypercubeUniformMeasure n` as its stationary measure. -/
theorem producesUniformStationaryMeasure_of_eigen_orthogonal
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    {Ψ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K} (hΨ : ‖Ψ‖ = 1)
    (heig : ∀ τ : ↥((Finset.Iic n).powerset), ∃ b : ℂ,
      weightedCoinSum C (τ : Finset ℕ) (coinComponent p hp n e Ψ τ) =
        b • coinComponent p hp n e Ψ τ)
    (horth : ∀ τ₁ τ₂ : ↥((Finset.Iic n).powerset), τ₁ ≠ τ₂ →
      inner ℂ (coinComponent p hp n e Ψ τ₁) (coinComponent p hp n e Ψ τ₂) = 0) :
    producesUniformStationaryMeasure p hp n C e Ψ := by
  choose b hb using heig
  refine ⟨hΨ, fun σ t ↦ ?_⟩
  rw [walkPositionProb_eq_norm_sq, hypercubeUniformMeasure_apply]
  have hpow : ∀ τ : ↥((Finset.Iic n).powerset),
      ((weightedCoinSum C (τ : Finset ℕ)) ^ t) (coinComponent p hp n e Ψ τ) =
        b τ ^ t • coinComponent p hp n e Ψ τ := fun τ ↦
    continuousLinearMap_pow_apply_of_apply_eq_smul (weightedCoinSum C (τ : Finset ℕ)) (hb τ) t
  have hterm_orth : ∀ τ₁ ∈ (Finset.univ : Finset ↥((Finset.Iic n).powerset)),
      ∀ τ₂ ∈ (Finset.univ : Finset ↥((Finset.Iic n).powerset)), τ₁ ≠ τ₂ →
        inner ℂ
          ((-1 : ℂ) ^ ((σ : Finset ℕ) \ (τ₁ : Finset ℕ)).card •
            (((weightedCoinSum C (τ₁ : Finset ℕ)) ^ t) (coinComponent p hp n e Ψ τ₁)))
          ((-1 : ℂ) ^ ((σ : Finset ℕ) \ (τ₂ : Finset ℕ)).card •
            (((weightedCoinSum C (τ₂ : Finset ℕ)) ^ t) (coinComponent p hp n e Ψ τ₂))) = 0 := by
    intro τ₁ _ τ₂ _ hne
    rw [hpow τ₁, hpow τ₂, smul_smul, smul_smul, inner_smul_left, inner_smul_right,
      horth τ₁ τ₂ hne, mul_zero, mul_zero]
  rw [norm_sum_sq_of_pairwise_inner_eq_zero Finset.univ _ hterm_orth]
  have hterm_norm : ∀ τ : ↥((Finset.Iic n).powerset),
      ‖(-1 : ℂ) ^ ((σ : Finset ℕ) \ (τ : Finset ℕ)).card •
          (((weightedCoinSum C (τ : Finset ℕ)) ^ t) (coinComponent p hp n e Ψ τ))‖ ^ 2 =
        ‖coinComponent p hp n e Ψ τ‖ ^ 2 := fun τ ↦ by
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      ContinuousLinearMap.norm_map_of_mem_unitary
        (weightedCoinSum_pow_mem_unitary hC (τ : Finset ℕ) t)]
  simp_rw [hterm_norm]
  rw [sum_norm_sq_coinComponent, hΨ, one_pow, mul_one]

/-- Specialization of `producesUniformStationaryMeasure_of_eigen_orthogonal` in terms of
`Module.End.HasEigenvector`: if `Ψ` is a unit initial state whose coin-space components
`coinComponent p hp n e Ψ τ` are pairwise orthogonal eigenvectors of
`(weightedCoinSum C (τ : Finset ℕ)).toLinearMap`, then `Ψ` produces `hypercubeUniformMeasure n`
as its stationary measure. -/
theorem producesUniformStationaryMeasure_of_hasEigenvector_orthogonal
    {C : Fin (n + 1) → K →L[ℂ] K} (hC : isCoinOperatorSystem C)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ K)
    {Ψ : ↥(bernoulliSubspace p hp n) ⊗[ℂ] K} (hΨ : ‖Ψ‖ = 1)
    (heig : ∀ τ : ↥((Finset.Iic n).powerset), ∃ b : ℂ,
      Module.End.HasEigenvector (weightedCoinSum C (τ : Finset ℕ)).toLinearMap b
        (coinComponent p hp n e Ψ τ))
    (horth : ∀ τ₁ τ₂ : ↥((Finset.Iic n).powerset), τ₁ ≠ τ₂ →
      inner ℂ (coinComponent p hp n e Ψ τ₁) (coinComponent p hp n e Ψ τ₂) = 0) :
    producesUniformStationaryMeasure p hp n C e Ψ := by
  refine producesUniformStationaryMeasure_of_eigen_orthogonal p hp n hC e hΨ ?_ horth
  intro τ
  obtain ⟨b, hb⟩ := heig τ
  exact ⟨b, hb.apply_eq_smul⟩

end UniformStationaryTheorems

/-! ### Intended-domain positive and negative witnesses on `coordProjCoin` -/

section Witnesses

variable (p : ℕ → ℝ) (hp : ∀ m, p m ∈ Set.Ioo 0 1) (n : ℕ)

/-- Concrete positive intended-domain witness: on `EuclideanSpace ℂ (Fin (n + 1))` with
`coordProjCoin n`, every pure dual-chaos basis state
`dualChaosVec p hp n γ ⊗ₜ[ℂ] EuclideanSpace.single k 1` produces the uniform stationary measure. -/
theorem producesUniformStationaryMeasure_coordProjCoin_dualChaosVec_tmul
    (γ : ↥((Finset.Iic n).powerset)) (k : Fin (n + 1)) :
    producesUniformStationaryMeasure p hp n (coordProjCoin n)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℂ)
      (dualChaosVec p hp n γ ⊗ₜ[ℂ] EuclideanSpace.single k (1 : ℂ)) := by
  refine producesUniformStationaryMeasure_dualChaosVec_tmul p hp n
    (isCoinOperatorSystem_coordProjCoin n) (EuclideanSpace.basisFun (Fin (n + 1)) ℂ) γ _ ?_
  rw [(EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin (n + 1))).1 k, one_pow]

/-- Concrete negative intended-domain witness: on `EuclideanSpace ℂ (Fin (n + 1))` with
`coordProjCoin n`, a localized initial state
`bernoulliSubspaceBasis p hp n σ₀ ⊗ₜ[ℂ] EuclideanSpace.single k 1` does not produce the uniform
stationary measure (at `t = 0`, its probability at `σ₀` is `1 ≠ 1 / 2 ^ (n + 1)`). -/
theorem not_producesUniformStationaryMeasure_coordProjCoin_localized
    (σ₀ : ↥((Finset.Iic n).powerset)) (k : Fin (n + 1)) :
    ¬ producesUniformStationaryMeasure p hp n (coordProjCoin n)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℂ)
      (bernoulliSubspaceBasis p hp n σ₀ ⊗ₜ[ℂ] EuclideanSpace.single k (1 : ℂ)) := by
  intro hprod
  have h0 := hprod.2 σ₀ 0
  rw [hypercubeUniformMeasure_apply, walkPositionProb_coordProjCoin_zero] at h0
  simp only [↓reduceIte] at h0
  have hge : (2 : ℝ) ≤ (2 ^ (n + 1) : ℝ) := by
    have hnat : 2 ≤ 2 ^ (n + 1) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos n)
    exact_mod_cast hnat
  have hlt : (1 : ℝ) / (2 ^ (n + 1) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

end Witnesses

end Papers.arxiv_2211_07948

end
