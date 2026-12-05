module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somenath Biswas, "Various proofs of the
   Fundamental Theorem of Markov Chains", arXiv:2204.00784, https://arxiv.org/abs/2204.00784.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2204_00784.Preliminaries

/-!
# Existence and Uniqueness of Stationary Distributions via Return Times

This module formalizes the opening discussion of Section 4 and Subsection 4.1.1 ("Stationarity
using probability argument") of Somenath Biswas, *"Various proofs of the Fundamental Theorem of
Markov Chains"* (`arXiv:2204.00784v1`), under standard Lean axioms. (Subsection 4.1.2 on upward
spanning trees is formalized in `Papers.«arxiv-2204.00784».SpanningTreeStationarity`.)

## Main declarations

* **Uniqueness, counterexamples, and harmonic maximum principle**:
  * `Papers.«arxiv-2204.00784».eq_of_isStationaryMeasure_of_tendsto`,
    `Papers.«arxiv-2204.00784».eq_of_isStationaryMeasure_of_forall_isProbDist_tendsto`: uniqueness
    of stationary distributions deduced from convergence.
  * `Papers.«arxiv-2204.00784».converse_of_irreducible_stationary_false`,
    `Papers.«arxiv-2204.00784».exists_pos_stationary_not_isGraphIrreducible_fin_two`: the identity
    chain on `Fin 2` is reducible yet admits a strictly positive stationary probability
    distribution.
  * `Papers.«arxiv-2204.00784».IsHarmonicFunc`,
    `Papers.«arxiv-2204.00784».isHarmonicFunc_eq_const_of_isGraphIrreducible`: finite maximum
    principle and walk-propagation constancy of harmonic functions on irreducible chains.
  * `Papers.«arxiv-2204.00784».ker_mulVecLin_sub_one_eq_span_const`,
    `Papers.«arxiv-2204.00784».finrank_ker_sub_one_eq_one`,
    `Papers.«arxiv-2204.00784».rank_sub_one_eq_card_sub_one`,
    `Papers.«arxiv-2204.00784».finrank_ker_transpose_sub_one_eq_one`,
    `Papers.«arxiv-2204.00784».eq_of_isStationaryMeasure_isProbDist_of_isGraphIrreducible`:
    nullity, rank $|\Omega| - 1$, one-dimensional left nullspace, and uniqueness of stationary
    probability distributions for irreducible chains.
* **Probabilistic return-time construction and Kac's formula**:
  * `Papers.«arxiv-2204.00784».firstReturnTime`,
    `Papers.«arxiv-2204.00784».firstReturnTime_eq_hittingAfter`,
    `Papers.«arxiv-2204.00784».firstReturnTime_orderIso_hittingAfter`: first positive return time
    $\tau_z^+ = \min\{t \ge 1 \mid X_t = z\}$ in $\mathbb{N}_\infty$ and agreement with
    `MeasureTheory.hittingAfter`.
  * `Papers.«arxiv-2204.00784».tildePi`,
    `Papers.«arxiv-2204.00784».preReturn_step_eq_mul`,
    `Papers.«arxiv-2204.00784».cond_preReturn_step_eq_cond_curr`,
    `Papers.«arxiv-2204.00784».IsTimeHomogeneousMarkovChain.preReturn_step_eq_mul`,
    `Papers.«arxiv-2204.00784».IsTimeHomogeneousMarkovChain.cond_preReturn_step_eq_cond_curr`:
    expected pre-return visit count $\tilde{\pi}_y$, Markov conditional independence of
    $\{\tau_z^+ \ge t + 1\}$, and one-step pre-return factorization.
  * `Papers.«arxiv-2204.00784».sum_tildePi_mul_eq_tsum`,
    `Papers.«arxiv-2204.00784».tsum_preReturn_succ_eq_tildePi`,
    `Papers.«arxiv-2204.00784».isStationaryMeasure_tildePi`,
    `Papers.«arxiv-2204.00784».sum_tildePi_eq_meanReturnTime`: cycle balance, stationarity, and
    mean-return-time total mass $\sum_x \tilde{\pi}_x = \mathbb{E}_z[\tau_z^+]$.
  * `Papers.«arxiv-2204.00784».probStationaryDist`,
    `Papers.«arxiv-2204.00784».isProbDist_probStationaryDist`,
    `Papers.«arxiv-2204.00784».isStationaryMeasure_probStationaryDist`,
    `Papers.«arxiv-2204.00784».probStationaryDist_pos`,
    `Papers.«arxiv-2204.00784».probStationaryDist_eq_of_isGraphIrreducible`,
    `Papers.«arxiv-2204.00784».probStationaryDist_eq_one_div_meanReturnTime`: normalized positive
    stationary distribution, base-state independence, and Kac's formula
    $\pi_x = 1 / \mathbb{E}_x[\tau_x^+]$.

## Source correspondence

* `markov-thm-5.tex`, Section 4 opening and Subsection 4.1.1
  (lines 598–713):
  * Uniqueness from convergence, failure of the converse of (a), and periodic stationary remark:
    lines 599–620.
  * Harmonic functions, finite maximum principle, rank $|\Omega| - 1$, and left-nullspace
    uniqueness: lines 621–638.
  * Subsection 4.1.1 ("Stationarity using probability argument"), Eq. (5) (`\label{lhs}`),
    pre-return conditioning, mean return time, and Kac's formula: lines 647–713.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal Topology ProbabilityTheory
open Filter Finset Function MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_00784

/-! ### 1. Uniqueness from convergence, counterexamples, and harmonic maximum principle -/

section UniquenessAndHarmonic

/-- If $\pi$ is stationary for $P$ and $\pi P^n \to \pi'$, then $\pi = \pi'$. -/
theorem eq_of_isStationaryMeasure_of_tendsto {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} {π π' : Ω → ℝ} (hπ : IsStationaryMeasure P π)
    (hlim : Tendsto (fun n : ℕ ↦ π ᵥ* P ^ n) atTop (𝓝 π')) : π = π' := by
  have hconst : (fun n : ℕ ↦ π ᵥ* P ^ n) = fun _ ↦ π :=
    funext fun n ↦ (isStationaryMeasure_iff (P ^ n) π).mp (hπ.pow n)
  rw [hconst] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Uniqueness of stationary probability distributions deduced from convergence of arbitrary initial
probability distributions to $\pi'$. -/
theorem eq_of_isStationaryMeasure_of_forall_isProbDist_tendsto {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {P : Matrix Ω Ω ℝ} {π π' : Ω → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    (hconv : ∀ σ : Ω → ℝ, IsProbDist σ → Tendsto (fun n : ℕ ↦ σ ᵥ* P ^ n) atTop (𝓝 π')) :
    π = π' :=
  eq_of_isStationaryMeasure_of_tendsto hπ_stat (hconv π hπ_prob)

/-- Counterexample to the converse of stationary existence: the $2 \times 2$ identity matrix is
row-stochastic and not graph-irreducible, yet `(fun _ ↦ 1 / 2)` is a strictly positive stationary
probability distribution for it. -/
theorem converse_of_irreducible_stationary_false :
    IsStochasticMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ IsGraphIrreducible (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∧
      IsStationaryMeasure (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∧
      ∀ x : Fin 2, 0 < (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x := by
  refine ⟨isStochasticMatrix_one, not_isGraphIrreducible_one_fin_two,
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩, ?_,
    fun _ ↦ by norm_num⟩
  rw [isStationaryMeasure_iff, Matrix.vecMul_one]

/-- Existential form of the counterexample to the converse of stationary existence on `Fin 2`. -/
theorem exists_pos_stationary_not_isGraphIrreducible_fin_two :
    ¬ IsGraphIrreducible (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ∃ π : Fin 2 → ℝ, IsProbDist π ∧
        IsStationaryMeasure (1 : Matrix (Fin 2) (Fin 2) ℝ) π ∧ ∀ x : Fin 2, 0 < π x := by
  obtain ⟨_, hnot, hprob, hstat, hpos⟩ := converse_of_irreducible_stationary_false
  exact ⟨hnot, ⟨fun _ ↦ 1 / 2, hprob, hstat, hpos⟩⟩

/-- A real-valued function $h : \Omega \to \mathbb{R}$ on a finite state space is *harmonic* for a
matrix $P$ if $P h = h$ as a column vector. -/
def IsHarmonicFunc {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℝ) (h : Ω → ℝ) : Prop :=
  P *ᵥ h = h

/-- Definitional unfolding of `IsHarmonicFunc`. -/
lemma isHarmonicFunc_def {Ω : Type*} [Fintype Ω] (P : Matrix Ω Ω ℝ) (h : Ω → ℝ) :
    IsHarmonicFunc P h = (P *ᵥ h = h) := by rfl

/-- Equivalence characterization of `IsHarmonicFunc`. -/
@[simp, grind =]
lemma isHarmonicFunc_iff {Ω : Type*} [Fintype Ω] {P : Matrix Ω Ω ℝ} {h : Ω → ℝ} :
    IsHarmonicFunc P h ↔ P *ᵥ h = h := by rfl

/-- Every constant function on a finite state space is harmonic for a row-stochastic matrix. -/
lemma isHarmonicFunc_const {Ω : Type*} [Fintype Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (c : ℝ) : IsHarmonicFunc P (fun _ ↦ c) := by
  rw [isHarmonicFunc_iff]; ext x
  simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hP.row_sum x]

private lemma harmonic_eq_of_max_of_pos {Ω : Type*} [Fintype Ω] {P : Matrix Ω Ω ℝ} {h : Ω → ℝ}
    (hP : IsStochasticMatrix P) (hh : IsHarmonicFunc P h) {x₀ z : Ω}
    (hmax : ∀ w : Ω, h w ≤ h x₀) (hpos : 0 < P x₀ z) : h z = h x₀ := by
  classical
  by_contra hne
  have hlt : h z < h x₀ := lt_of_le_of_ne (hmax z) hne
  have hx₀ : h x₀ = P x₀ z * h z + ∑ w ∈ Finset.univ.erase z, P x₀ w * h w := by
    have heval := congr_fun (isHarmonicFunc_iff.mp hh) x₀
    simp only [Matrix.mulVec, dotProduct] at heval
    rw [← heval, ← Finset.add_sum_erase Finset.univ (fun w ↦ P x₀ w * h w) (Finset.mem_univ z)]
  have hstrict : P x₀ z * h z + ∑ w ∈ Finset.univ.erase z, P x₀ w * h w <
      P x₀ z * h x₀ + ∑ w ∈ Finset.univ.erase z, P x₀ w * h x₀ :=
    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hpos)
      (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hmax w) (hP.nonneg x₀ w))
  have hsum : P x₀ z * h x₀ + ∑ w ∈ Finset.univ.erase z, P x₀ w * h x₀ = h x₀ := by
    rw [Finset.add_sum_erase Finset.univ (fun w ↦ P x₀ w * h x₀) (Finset.mem_univ z),
      ← Finset.sum_mul, hP.row_sum x₀, one_mul]
  linarith

private lemma harmonic_eq_of_max_along_walk {Ω : Type*} [Fintype Ω] {P : Matrix Ω Ω ℝ}
    {h : Ω → ℝ} (hP : IsStochasticMatrix P) (hh : IsHarmonicFunc P h) {u y : Ω}
    (w : TransitionWalk P u y) (hmax : ∀ z : Ω, h z ≤ h u) : h y = h u := by
  induction w with
  | nil => rfl
  | @cons u v y huv rest ih =>
    have hvu : h v = h u := harmonic_eq_of_max_of_pos hP hh hmax huv
    exact (ih (fun z ↦ (hmax z).trans_eq hvu.symm)).trans hvu

/-- Finite maximum-principle constancy theorem: every harmonic function for an irreducible
row-stochastic matrix on a nonempty finite state space is constant. -/
theorem isHarmonicFunc_eq_const_of_isGraphIrreducible {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} {h : Ω → ℝ} (hP : IsStochasticMatrix P)
    (hIrr : IsGraphIrreducible P) (hh : IsHarmonicFunc P h) : ∃ c : ℝ, h = fun _ ↦ c := by
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
  refine ⟨h x₀, funext fun y ↦ ?_⟩
  obtain ⟨w, _⟩ := (isGraphIrreducible_iff.mp hIrr).2 x₀ y
  exact harmonic_eq_of_max_along_walk hP hh w (fun z ↦ hx₀ z (Finset.mem_univ z))

/-- For an irreducible row-stochastic matrix $P$, the right kernel of $P - I$ equals the real span
of the constant vector $\mathbf{1}$. -/
theorem ker_mulVecLin_sub_one_eq_span_const {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : IsGraphIrreducible P) :
    LinearMap.ker (Matrix.mulVecLin (P - 1)) = Submodule.span ℝ {(fun _ : Ω ↦ (1 : ℝ))} := by
  ext h
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_zero, Submodule.mem_span_singleton]
  refine ⟨fun hh ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := isHarmonicFunc_eq_const_of_isGraphIrreducible hP hIrr
      (isHarmonicFunc_iff.mpr hh)
    exact ⟨c, by ext; simp⟩
  · have hc_eq : (c • fun _ : Ω ↦ (1 : ℝ)) = fun _ ↦ c := by ext; simp
    rw [← hc, hc_eq]
    exact isHarmonicFunc_iff.mp (isHarmonicFunc_const hP c)

/-- For an irreducible row-stochastic matrix $P$ on a nonempty finite state space, the kernel of
$P - I$ has dimension $1$. -/
theorem finrank_ker_sub_one_eq_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : IsGraphIrreducible P) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (P - 1))) = 1 := by
  rw [ker_mulVecLin_sub_one_eq_span_const hP hIrr]
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  exact finrank_span_singleton fun h0 ↦ by have hx := congr_fun h0 x₀; norm_num at hx

/-- For an irreducible row-stochastic matrix $P$ on a nonempty finite state space $\Omega$, the
matrix rank of $P - I$ equals $|\Omega| - 1$. -/
theorem rank_sub_one_eq_card_sub_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : IsGraphIrreducible P) :
    (P - 1).rank = Fintype.card Ω - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (P - 1))
  change (P - 1).rank + Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (P - 1))) =
    Module.finrank ℝ (Ω → ℝ) at hrn
  rw [finrank_ker_sub_one_eq_one hP hIrr, Module.finrank_fintype_fun_eq_card] at hrn
  omega

/-- Equality of row and column ranks implies that the left nullspace of $P - I$ (i.e., the right
kernel of $(P - I)^\mathsf{T}$, capturing solutions to $\sigma = \sigma P$) is one-dimensional for
any irreducible row-stochastic matrix on a nonempty finite state space. -/
theorem finrank_ker_transpose_sub_one_eq_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : IsGraphIrreducible P) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (P - 1)ᵀ)) = 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (P - 1)ᵀ)
  change (P - 1)ᵀ.rank + Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (P - 1)ᵀ)) =
    Module.finrank ℝ (Ω → ℝ) at hrn
  rw [Matrix.rank_transpose, rank_sub_one_eq_card_sub_one hP hIrr,
    Module.finrank_fintype_fun_eq_card] at hrn
  have hcard : 1 ≤ Fintype.card Ω := Fintype.card_pos
  omega

/-- Any two stationary probability distributions of an irreducible row-stochastic matrix on a
finite state space coincide, deduced from the one-dimensionality of $\ker((P - I)^\mathsf{T})$. -/
theorem eq_of_isStationaryMeasure_isProbDist_of_isGraphIrreducible {Ω : Type*} [Fintype Ω]
    {P : Matrix Ω Ω ℝ} {σ₁ σ₂ : Ω → ℝ} (hP : IsStochasticMatrix P)
    (hIrr : IsGraphIrreducible P) (hprob₁ : IsProbDist σ₁) (hstat₁ : IsStationaryMeasure P σ₁)
    (hprob₂ : IsProbDist σ₂) (hstat₂ : IsStationaryMeasure P σ₂) : σ₁ = σ₂ := by
  classical
  have : Nonempty Ω := hprob₁.nonempty
  have hmem_ker (σ : Ω → ℝ) (hstat : IsStationaryMeasure P σ) :
      σ ∈ LinearMap.ker (Matrix.mulVecLin (P - 1)ᵀ) := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.sub_mulVec, Matrix.mulVec_transpose, Matrix.one_mulVec,
      (isStationaryMeasure_iff P σ).mp hstat, sub_self]
  have hσ₁_ne : σ₁ ≠ 0 := fun h0 ↦ by have hs := hprob₁.sum_eq_one; simp [h0] at hs
  have hspan_le : Submodule.span ℝ {σ₁} ≤ LinearMap.ker (Matrix.mulVecLin (P - 1)ᵀ) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (hmem_ker σ₁ hstat₁)
  have hspan_eq : Submodule.span ℝ {σ₁} = LinearMap.ker (Matrix.mulVecLin (P - 1)ᵀ) :=
    Submodule.eq_of_le_of_finrank_eq hspan_le
      ((finrank_span_singleton hσ₁_ne).trans (finrank_ker_transpose_sub_one_eq_one hP hIrr).symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan_eq.symm ▸ hmem_ker σ₂ hstat₂)
  have hsum : ∑ x : Ω, σ₂ x = c * ∑ x : Ω, σ₁ x := by
    rw [← hc]; simp [Pi.smul_apply, ← Finset.mul_sum]
  rw [hprob₁.sum_eq_one, hprob₂.sum_eq_one, mul_one] at hsum
  rw [← hc, ← hsum, one_smul]

end UniquenessAndHarmonic

/-! ### 2. Probabilistic return-time construction and Kac's formula -/

section ProbabilisticStationarity

/-- The first positive return time $\tau_z^+(\omega) = \inf\{t \ge 1 \mid \omega_t = z\}$ on path
space $\mathbb{N} \to \Omega$, valued in $\mathbb{N}_\infty$ so paths that never revisit $z$ at
times $t \ge 1$ take value $\top$. -/
noncomputable def firstReturnTime {Ω : Type*} (z : Ω) (ω : ℕ → Ω) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : 1 ≤ t ∧ ω t = z), (t : ℕ∞)

/-- Definitional unfolding of `firstReturnTime`. -/
lemma firstReturnTime_def {Ω : Type*} (z : Ω) :
    firstReturnTime z = fun ω : ℕ → Ω ↦ ⨅ (t : ℕ) (_ : 1 ≤ t ∧ ω t = z), (t : ℕ∞) := by rfl

/-- Pointwise evaluation of `firstReturnTime`. -/
@[simp, grind =]
lemma firstReturnTime_apply {Ω : Type*} (z : Ω) (ω : ℕ → Ω) :
    firstReturnTime z ω = ⨅ (t : ℕ) (_ : 1 ≤ t ∧ ω t = z), (t : ℕ∞) := by rfl

/-- Every positive return time is at least $1$. -/
lemma one_le_firstReturnTime {Ω : Type*} (z : Ω) (ω : ℕ → Ω) :
    (1 : ℕ∞) ≤ firstReturnTime z ω :=
  le_iInf₂ fun _ ht ↦ Nat.cast_le.mpr ht.1

/-- Agreement between `firstReturnTime` and `MeasureTheory.hittingAfter` starting at step $1$. -/
theorem firstReturnTime_eq_hittingAfter {Ω : Type*} (z : Ω) (ω : ℕ → Ω) :
    firstReturnTime z ω =
      (MeasureTheory.hittingAfter (fun k (w : ℕ → Ω) ↦ w k) {z} 1 ω : ℕ∞) := by
  classical
  rw [firstReturnTime_apply, MeasureTheory.hittingAfter_def]
  simp only [Set.mem_singleton_iff]
  by_cases hex : ∃ t : ℕ, 1 ≤ t ∧ ω t = z
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim]
    set m := sInf {t : ℕ | 1 ≤ t ∧ ω t = z}
    have hm : 1 ≤ m ∧ ω m = z := Nat.sInf_mem (s := {t : ℕ | 1 ≤ t ∧ ω t = z}) hex
    exact le_antisymm (iInf₂_le m hm) (le_iInf₂ fun t ht ↦ Nat.cast_le.mpr (Nat.sInf_le ht))
  · rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim]
    change ⨅ (t : ℕ) (_ : 1 ≤ t ∧ ω t = z), (t : ℕ∞) = (⊤ : ℕ∞)
    simp only [iInf_eq_top]
    exact fun t ht ↦ (hex ⟨t, ht⟩).elim

/-- Explicit order isomorphism between `WithTop ℕ` and `ℕ∞` witnessing the exact agreement of
`firstReturnTime` with `MeasureTheory.hittingAfter`. -/
def withTopNatOrderIsoENat : WithTop ℕ ≃o ℕ∞ := OrderIso.refl (WithTop ℕ)

/-- Under `withTopNatOrderIsoENat`, `MeasureTheory.hittingAfter` maps identically to
`firstReturnTime`. -/
theorem firstReturnTime_orderIso_hittingAfter {Ω : Type*} (z : Ω) (ω : ℕ → Ω) :
    firstReturnTime z ω =
      withTopNatOrderIsoENat (MeasureTheory.hittingAfter (fun k (w : ℕ → Ω) ↦ w k) {z} 1 ω) :=
  firstReturnTime_eq_hittingAfter z ω

/-- Equivalence between $((t + 1 : \mathbb{N}) : \mathbb{N}_\infty) \le \tau_z^+(\omega)$ and
$(t : \mathbb{N}_\infty) < \tau_z^+(\omega)$. -/
lemma le_firstReturnTime_succ_iff_lt {Ω : Type*} (z : Ω) (t : ℕ) (ω : ℕ → Ω) :
    ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω ↔ (t : ℕ∞) < firstReturnTime z ω := by
  cases firstReturnTime z ω using ENat.recTopCoe with
  | top => simp
  | coe m => simp only [Nat.cast_le, Nat.cast_lt]; omega

/-- Prefix determination of $\{\tau_z^+ > t\}$: the event
$(t : \mathbb{N}_\infty) < \tau_z^+(\omega)$ holds if and only if $\omega_s \ne z$ for all
$1 \le s \le t$, depending solely on $\omega_0, \dots, \omega_t$. -/
theorem lt_firstReturnTime_iff_forall_ne {Ω : Type*} (z : Ω) (t : ℕ) (ω : ℕ → Ω) :
    (t : ℕ∞) < firstReturnTime z ω ↔ ∀ s : ℕ, 1 ≤ s → s ≤ t → ω s ≠ z := by
  rw [← le_firstReturnTime_succ_iff_lt, firstReturnTime_apply, le_iInf₂_iff]
  refine ⟨fun h s hs1 hst hsz ↦ ?_, fun h s ⟨hs1, hsz⟩ ↦ ?_⟩
  · have hle : t + 1 ≤ s := Nat.cast_le.mp (h s ⟨hs1, hsz⟩); omega
  · rw [Nat.cast_le]; by_contra hlt; exact h s hs1 (by omega) hsz

private lemma hittingAfter_event_eq_firstReturnTime {Ω : Type*} (z y : Ω) (t : ℕ) :
    {ω : ℕ → Ω | (t : WithTop ℕ) < MeasureTheory.hittingAfter (fun k w ↦ w k) {z} 1 ω ∧
        ω t ∈ ({y} : Set Ω)} =
      {ω : ℕ → Ω | ω t = y ∧ (t : ℕ∞) < firstReturnTime z ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, firstReturnTime_eq_hittingAfter]
  exact and_comm

private lemma measurableSet_preReturn_prefix {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {X : ℕ → Ω₀ → Ω}
    (hX : ∀ n, Measurable (X n)) (z : Ω) (t : ℕ) :
    MeasurableSet {ω₀ : Ω₀ | ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z (fun k ↦ X k ω₀)} := by
  have heq : {ω₀ : Ω₀ | ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z (fun k ↦ X k ω₀)} =
      ⋂ s ∈ Finset.Icc 1 t, (X s ⁻¹' {z})ᶜ := by
    ext ω₀
    simp only [Set.mem_ofPred_eq, le_firstReturnTime_succ_iff_lt, lt_firstReturnTime_iff_forall_ne,
      Set.mem_iInter, Finset.mem_Icc, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
      and_imp]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun s _ ↦ (hX s (measurableSet_singleton z)).compl

/-- Pre-return one-step factorization for an arbitrary time-homogeneous Markov chain $(X_n)$:
$\mu_{\mathbb{R}}\{X_t = x,\ X_{t+1} = y,\ \tau_z^+ \ge t + 1\}
= \mu_{\mathbb{R}}\{\tau_z^+ \ge t + 1,\ X_t = x\} \cdot P(x, y)$. -/
theorem IsTimeHomogeneousMarkovChain.preReturn_step_eq_mul {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ}
    (hMC : IsTimeHomogeneousMarkovChain μ X P) (z x y : Ω) (t : ℕ) :
    μ.real {ω | X t ω = x ∧ X (t + 1) ω = y ∧
        ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z (fun k ↦ X k ω)} =
      μ.real {ω | ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z (fun k ↦ X k ω) ∧ X t ω = x} *
        P x y := by
  classical
  set S : Finset (Fin (t + 1) → Ω) :=
    Finset.univ.filter fun u ↦ (∀ m : Fin (t + 1), 1 ≤ m.val → u m ≠ z) ∧ u (Fin.last t) = x
  let cyl : (Fin (t + 1) → Ω) → Set Ω₀ := fun u ↦ {ω | ∀ m : Fin (t + 1), X m ω = u m}
  have hmeas_cyl (u : Fin (t + 1) → Ω) : MeasurableSet (cyl u) := by
    have h : cyl u = ⋂ m : Fin (t + 1), X m ⁻¹' {u m} := by ext ω; simp [cyl]
    rw [h]
    exact MeasurableSet.iInter fun m ↦ hMC.measurable_step m (measurableSet_singleton (u m))
  have hdisj_cyl : Set.PairwiseDisjoint (S : Set (Fin (t + 1) → Ω)) cyl :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (funext fun m ↦ (h1 m).symm.trans (h2 m))
  have hdisj_inter : Set.PairwiseDisjoint (S : Set (Fin (t + 1) → Ω))
      (fun u ↦ cyl u ∩ {ω | X (t + 1) ω = y}) :=
    fun _ hu₁ _ hu₂ hne ↦ (hdisj_cyl hu₁ hu₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hE_eq : {ω | ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z (fun k ↦ X k ω) ∧ X t ω = x} =
      ⋃ u ∈ S, cyl u := by
    ext ω
    simp only [Set.mem_ofPred_eq, le_firstReturnTime_succ_iff_lt, lt_firstReturnTime_iff_forall_ne,
      Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and, cyl]
    refine ⟨fun ⟨hret, hxt⟩ ↦ ⟨fun m ↦ X m ω, ⟨fun m hm1 ↦ hret m hm1 (Fin.is_le m), hxt⟩,
      fun _ ↦ rfl⟩, fun ⟨u, ⟨huz, hux⟩, hωu⟩ ↦ ⟨fun s hs1 hst ↦ ?_, (hωu (Fin.last t)).trans hux⟩⟩
    have hlt : s < t + 1 := by omega
    rw [hωu ⟨s, hlt⟩]; exact huz ⟨s, hlt⟩ hs1
  have hEy_eq : {ω | X t ω = x ∧ X (t + 1) ω = y ∧
        ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z (fun k ↦ X k ω)} =
      ⋃ u ∈ S, (cyl u ∩ {ω | X (t + 1) ω = y}) := by
    ext ω
    have hmem := Set.ext_iff.mp hE_eq ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff] at hmem ⊢
    exact ⟨fun ⟨hx', hy', hret⟩ ↦ let ⟨u, huS, huc⟩ := hmem.mp ⟨hret, hx'⟩; ⟨u, huS, huc, hy'⟩,
      fun ⟨u, huS, huc, hy'⟩ ↦ let ⟨hret, hx'⟩ := hmem.mpr ⟨u, huS, huc⟩; ⟨hx', hy', hret⟩⟩
  rw [hEy_eq, hE_eq,
    measureReal_biUnion_finset hdisj_inter
      (fun u _ ↦ (hmeas_cyl u).inter (hMC.measurable_step (t + 1) (measurableSet_singleton y))),
    measureReal_biUnion_finset hdisj_cyl (fun u _ ↦ hmeas_cyl u), Finset.sum_mul]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hux : u (Fin.last t) = x := (Finset.mem_filter.mp hu).2.2
  simpa [cyl, hux] using hMC.prefix_inter_add_eq_mul_pow t 1 u y

/-- Markov conditional independence of the pre-return event $\{\tau_z^+ \ge t + 1\}$: whenever
$\mu\{X_t = x,\ X_{t+1} = y\} \ne 0$, conditioning on $\{X_t = x,\ X_{t+1} = y\}$ gives the same
probability for $\{\tau_z^+ \ge t + 1\}$ as conditioning on $\{X_t = x\}$ alone. -/
theorem IsTimeHomogeneousMarkovChain.cond_preReturn_step_eq_cond_curr {Ω₀ Ω : Type*}
    [MeasurableSpace Ω₀] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ}
    (hMC : IsTimeHomogeneousMarkovChain μ X P) (z x y : Ω) (t : ℕ)
    (hpos : μ {ω | X t ω = x ∧ X (t + 1) ω = y} ≠ 0) :
    (μ[|{ω | X t ω = x ∧ X (t + 1) ω = y}]).real
        {ω | ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z (fun k ↦ X k ω)} =
      (μ[|{ω | X t ω = x}]).real
        {ω | ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z (fun k ↦ X k ω)} := by
  classical
  set B₂ : Set Ω₀ := {ω | X t ω = x ∧ X (t + 1) ω = y}
  set B₁ : Set Ω₀ := {ω | X t ω = x}
  set E : Set Ω₀ := {ω | ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z (fun k ↦ X k ω)}
  have hB₁_meas : MeasurableSet B₁ := hMC.measurable_step t (measurableSet_singleton x)
  have hB₂_meas : MeasurableSet B₂ :=
    hB₁_meas.inter (hMC.measurable_step (t + 1) (measurableSet_singleton y))
  have hB₂_real_ne : μ.real B₂ ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ B₂)).mpr hpos
  have hjoint : μ.real B₂ = μ.real B₁ * P x y := by
    simpa [B₂, B₁, Set.inter_def, chainDist_apply] using hMC.joint_add_eq_mul_pow t 1 x y
  have hB₁_real_ne : μ.real B₁ ≠ 0 := left_ne_zero_of_mul (hjoint ▸ hB₂_real_ne)
  have hPxy_ne : P x y ≠ 0 := right_ne_zero_of_mul (hjoint ▸ hB₂_real_ne)
  have hnum₂ : μ.real (B₂ ∩ E) = μ.real (B₁ ∩ E) * P x y := by
    have hs1 : B₂ ∩ E = {ω | X t ω = x ∧ X (t + 1) ω = y ∧
        ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z (fun k ↦ X k ω)} := by ext ω; simp [B₂, E, and_assoc]
    have hs2 : B₁ ∩ E = {ω | ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z (fun k ↦ X k ω) ∧
        X t ω = x} := by ext ω; simp [B₁, E, and_comm]
    rw [hs1, hs2]; exact hMC.preReturn_step_eq_mul z x y t
  have hcond_real (S : Set Ω₀) (hS : MeasurableSet S) :
      (μ[|S]).real E = (μ.real S)⁻¹ * μ.real (S ∩ E) := by
    rw [Measure.real_def, ProbabilityTheory.cond_apply hS,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real_def, ← Measure.real_def]
  rw [hcond_real B₂ hB₂_meas, hcond_real B₁ hB₁_meas, hjoint, hnum₂]
  field_simp [hB₁_real_ne, hPxy_ne]

private lemma isTimeHomogeneousMarkovChain_congr_measure {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ₁ μ₂ : Measure Ω₀} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : ℕ → Ω₀ → Ω} {P : Matrix Ω Ω ℝ} (hμ : μ₁ = μ₂)
    (h : IsTimeHomogeneousMarkovChain μ₁ X P) :
    IsTimeHomogeneousMarkovChain μ₂ X P := by
  subst hμ
  exact (isTimeHomogeneousMarkovChain_iff _ _ _).mpr ((isTimeHomogeneousMarkovChain_iff _ _ _).mp h)

section CanonicalPathSpace

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

private lemma toMeasure_pi_single_eq_dirac (z : Ω) :
    (isProbDist_pi_single z).toPMF.toMeasure = Measure.dirac z := by
  refine Measure.ext_iff_singleton.mpr fun w ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w),
    IsProbDist.toPMF_apply, Measure.dirac_apply' _ (measurableSet_singleton w)]
  by_cases hw : w = z <;> simp [hw]

/-- The canonical path-space realization started at `Measure.dirac z` is a time-homogeneous Markov
chain with transition matrix $P$. -/
theorem isTimeHomogeneousMarkovChain_markovChainLaw_dirac {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (z : Ω) :
    IsTimeHomogeneousMarkovChain
      (TauCeti.Probability.markovChainLaw (Measure.dirac z)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic))
      (fun n (ω : ℕ → Ω) ↦ ω n) P :=
  isTimeHomogeneousMarkovChain_congr_measure
    (congrArg (fun ν ↦ TauCeti.Probability.markovChainLaw ν _) (toMeasure_pi_single_eq_dirac z))
    (isTimeHomogeneousMarkovChain_markovChainLaw hP (isProbDist_pi_single z))

/-- Expected pre-return visit count $\tilde{\pi}_y = \sum_{t = 0}^\infty \mathbb{P}_z(X_t = y,\
\tau_z^+ > t)$ under the canonical path-space Markov chain started at $z$. -/
noncomputable def tildePi {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (z y : Ω) : ℝ :=
  ∑' t : ℕ,
    (TauCeti.Probability.markovChainLaw (Measure.dirac z)
      (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real
      {ω | ω t = y ∧ (t : ℕ∞) < firstReturnTime z ω}

/-- Definitional unfolding of `tildePi`. -/
lemma tildePi_def {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (z : Ω) :
    tildePi hP z = fun y : Ω ↦
      ∑' t : ℕ,
        (TauCeti.Probability.markovChainLaw (Measure.dirac z)
          (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real
          {ω | ω t = y ∧ (t : ℕ∞) < firstReturnTime z ω} := by rfl

/-- Statewise evaluation of `tildePi`. -/
lemma tildePi_apply {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (z y : Ω) :
    tildePi hP z y =
      ∑' t : ℕ,
        (TauCeti.Probability.markovChainLaw (Measure.dirac z)
          (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real
          {ω | ω t = y ∧ (t : ℕ∞) < firstReturnTime z ω} := by rfl

/-- Pre-return step factorization on the canonical path-space Markov chain started at $z$:
$\mathbb{P}_z(X_t = x,\ X_{t+1} = y,\ \tau_z^+ \ge t + 1)
= \mathbb{P}_z(\tau_z^+ \ge t + 1,\ X_t = x) \cdot P(x, y)$. -/
theorem preReturn_step_eq_mul {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (z x y : Ω) (t : ℕ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac z)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real
        {ω | ω t = x ∧ ω (t + 1) = y ∧ ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω} =
      (TauCeti.Probability.markovChainLaw (Measure.dirac z)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real
        {ω | ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω ∧ ω t = x} * P x y :=
  (isTimeHomogeneousMarkovChain_markovChainLaw_dirac hP z).preReturn_step_eq_mul z x y t

/-- Conditional-probability Markov identity on the canonical path-space Markov chain started at $z$:
whenever $\mathbb{P}_z(X_t = x,\ X_{t+1} = y) \ne 0$,
$\mathbb{P}_z(\tau_z^+ \ge t + 1 \mid X_t = x,\ X_{t+1} = y)
= \mathbb{P}_z(\tau_z^+ \ge t + 1 \mid X_t = x)$. -/
theorem cond_preReturn_step_eq_cond_curr {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (z x y : Ω) (t : ℕ)
    (hpos : TauCeti.Probability.markovChainLaw (Measure.dirac z)
      (Matrix.rowStochastic.toKernel hP.toRowStochastic)
      {ω | ω t = x ∧ ω (t + 1) = y} ≠ 0) :
    ((TauCeti.Probability.markovChainLaw (Measure.dirac z)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic))[|{ω | ω t = x ∧ ω (t + 1) = y}]).real
        {ω | ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω} =
      ((TauCeti.Probability.markovChainLaw (Measure.dirac z)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic))[|{ω | ω t = x}]).real
        {ω | ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω} :=
  (isTimeHomogeneousMarkovChain_markovChainLaw_dirac hP z).cond_preReturn_step_eq_cond_curr
    z x y t hpos

private lemma isIrreducible_count_toKernel_of_isGraphIrreducible {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : IsGraphIrreducible P) :
    Kernel.IsIrreducible Measure.count (Matrix.rowStochastic.toKernel hP.toRowStochastic) := by
  refine Kernel.isIrreducible_count_iff_forall_reaches.mpr fun x y ↦ ?_
  obtain ⟨w, hw1⟩ := (isGraphIrreducible_iff.mp hIrr).2 x y
  refine (Kernel.reaches_def x y).mpr ⟨w.length, ?_⟩
  rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
    SubmonoidClass.coe_pow, ENNReal.coe_pos, ← NNReal.coe_pos,
    IsStochasticMatrix.coe_toRowStochastic_pow_apply hP]
  exact pow_apply_pos_of_transitionWalk hP.nonneg w hw1

/-- Every coordinate $\tilde{\pi}_y$ is nonnegative. -/
lemma tildePi_nonneg {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (z y : Ω) :
    0 ≤ tildePi hP z y := by
  rw [tildePi_apply]; exact tsum_nonneg fun _ ↦ measureReal_nonneg

/-- At the base state $z$, $\tilde{\pi}_z = 1$ since an excursion started at $z$ visits $z$ at
$t = 0$ and never again strictly before $\tau_z^+$. -/
@[simp, grind =]
theorem tildePi_self {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (z : Ω) :
    tildePi hP z z = 1 := by
  rw [tildePi_apply, tsum_eq_single 0]
  · have h0_set : {ω : ℕ → Ω | ω 0 = z ∧ ((0 : ℕ) : ℕ∞) < firstReturnTime z ω} =
        {ω | ω 0 = z} := by
      ext ω; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      exact fun _ ↦ lt_of_lt_of_le (by decide : ((0 : ℕ) : ℕ∞) < 1) (one_le_firstReturnTime z ω)
    rw [h0_set, ← toMeasure_pi_single_eq_dirac z]
    simpa [chainDist_apply] using
      congr_fun (chainDist_markovChainLaw_zero hP (isProbDist_pi_single z)) z
  · intro t ht
    have hempty : {ω : ℕ → Ω | ω t = z ∧ (t : ℕ∞) < firstReturnTime z ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun htz hlt ↦
        (lt_firstReturnTime_iff_forall_ne z t ω).mp hlt t (Nat.one_le_iff_ne_zero.mpr ht) le_rfl htz
    rw [hempty, measureReal_empty]

/-- For an irreducible stochastic matrix $P$, the pre-return visit probabilities at state $y$ form a
summable real series. -/
theorem summable_tildePi_term {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (hIrr : IsGraphIrreducible P) (z y : Ω) :
    Summable fun t : ℕ ↦
      (TauCeti.Probability.markovChainLaw (Measure.dirac z)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real
        {ω | ω t = y ∧ (t : ℕ∞) < firstReturnTime z ω} := by
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  have : Kernel.IsIrreducible Measure.count κ :=
    isIrreducible_count_toKernel_of_isGraphIrreducible hP hIrr
  have hfin : IsFiniteMeasure (κ.excursionMeasure z) :=
    (κ.isPositiveRecurrent_of_finite z).isFiniteMeasure_excursionMeasure
  have hne_top : κ.excursionMeasure z {y} ≠ ∞ := measure_ne_top (κ.excursionMeasure z) {y}
  rw [Kernel.excursionMeasure_apply κ z (measurableSet_singleton y)] at hne_top
  simp_rw [hittingAfter_event_eq_firstReturnTime z y] at hne_top
  exact ENNReal.summable_toReal hne_top

/-- Bridge identifying `tildePi hP z y` with the singleton mass of `Kernel.excursionMeasure` on an
irreducible finite Markov chain. -/
theorem tildePi_eq_excursionMeasure_real {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : IsGraphIrreducible P) (z y : Ω) :
    tildePi hP z y =
      ((Matrix.rowStochastic.toKernel hP.toRowStochastic).excursionMeasure z).real {y} := by
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  have : Kernel.IsIrreducible Measure.count κ :=
    isIrreducible_count_toKernel_of_isGraphIrreducible hP hIrr
  rw [tildePi_apply, Measure.real_def,
    Kernel.excursionMeasure_apply κ z (measurableSet_singleton y)]
  simp_rw [hittingAfter_event_eq_firstReturnTime z y]
  rw [ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]; rfl

/-- Pre-return summation identity: for an irreducible stochastic matrix $P$, reversing the order of
summation and applying the one-step pre-return factorization gives
$\sum_{x \in \Omega} \tilde{\pi}_x P(x, y)
= \sum_{t = 0}^\infty \mathbb{P}_z(X_{t+1} = y,\ \tau_z^+ \ge t + 1)$. -/
theorem sum_tildePi_mul_eq_tsum {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (hIrr : IsGraphIrreducible P) (z y : Ω) :
    ∑ x : Ω, tildePi hP z x * P x y =
      ∑' t : ℕ,
        (TauCeti.Probability.markovChainLaw (Measure.dirac z)
          (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real
          {ω | ω (t + 1) = y ∧ ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω} := by
  set μ := TauCeti.Probability.markovChainLaw (Measure.dirac z)
    (Matrix.rowStochastic.toKernel hP.toRowStochastic)
  have hMC := isTimeHomogeneousMarkovChain_markovChainLaw_dirac hP z
  have hstep_eq (x : Ω) (t : ℕ) :
      μ.real {ω | ω t = x ∧ (t : ℕ∞) < firstReturnTime z ω} * P x y =
        μ.real {ω | ω t = x ∧ ω (t + 1) = y ∧ ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω} := by
    have hev : {ω : ℕ → Ω | ω t = x ∧ (t : ℕ∞) < firstReturnTime z ω} =
        {ω : ℕ → Ω | ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω ∧ ω t = x} := by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, le_firstReturnTime_succ_iff_lt, and_comm]
    rw [hev, ← preReturn_step_eq_mul hP z x y t]
  have hterm (x : Ω) : tildePi hP z x * P x y =
      ∑' t : ℕ, μ.real {ω | ω t = x ∧ ω (t + 1) = y ∧
        ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω} := by
    rw [tildePi_apply, ← tsum_mul_right]; exact tsum_congr (hstep_eq x)
  have hsumm (x : Ω) : Summable fun t : ℕ ↦
      μ.real {ω | ω t = x ∧ ω (t + 1) = y ∧ ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω} :=
    ((summable_tildePi_term hP hIrr z x).mul_right (P x y)).congr (hstep_eq x)
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum fun x _ ↦ hsumm x]
  refine tsum_congr fun t ↦ ?_
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Ω) : Set Ω)
      (fun x : Ω ↦ {ω : ℕ → Ω | ω t = x ∧ ω (t + 1) = y ∧
        ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hmeas (x : Ω) : MeasurableSet {ω : ℕ → Ω | ω t = x ∧ ω (t + 1) = y ∧
      ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω} :=
    (hMC.measurable_step t (measurableSet_singleton x)).inter
      ((hMC.measurable_step (t + 1) (measurableSet_singleton y)).inter
        (measurableSet_preReturn_prefix hMC.measurable_step z t))
  have hunion : (⋃ x ∈ (Finset.univ : Finset Ω), {ω : ℕ → Ω | ω t = x ∧ ω (t + 1) = y ∧
        ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω}) =
      {ω : ℕ → Ω | ω (t + 1) = y ∧ ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω} := by ext ω; simp
  rw [← measureReal_biUnion_finset hdisj (fun x _ ↦ hmeas x), hunion]

/-- Shifted pre-return series identity: for an irreducible stochastic matrix $P$,
$\sum_{t = 0}^\infty \mathbb{P}_z(X_{t+1} = y,\ \tau_z^+ \ge t + 1) = \tilde{\pi}_y$. -/
theorem tsum_preReturn_succ_eq_tildePi {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : IsGraphIrreducible P) (z y : Ω) :
    (∑' t : ℕ,
      (TauCeti.Probability.markovChainLaw (Measure.dirac z)
        (Matrix.rowStochastic.toKernel hP.toRowStochastic)).real
        {ω | ω (t + 1) = y ∧ ((t + 1 : ℕ) : ℕ∞) ≤ firstReturnTime z ω}) =
      tildePi hP z y := by
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  have : Kernel.IsIrreducible Measure.count κ :=
    isIrreducible_count_toKernel_of_isGraphIrreducible hP hIrr
  have hrec : κ.IsRecurrent z := Kernel.isRecurrent_of_finite z
  have hfin : IsFiniteMeasure (κ.excursionMeasure z) :=
    hrec.isPositiveRecurrent_of_finite.isFiniteMeasure_excursionMeasure
  have hinv := congrArg (fun ν : Measure Ω ↦ ν {y}) hrec.invariant_excursionMeasure.def
  rw [Measure.bind_apply (measurableSet_singleton y) κ.aemeasurable, lintegral_fintype] at hinv
  have hreal := congrArg ENNReal.toReal hinv
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    at hreal
  have hterm (x : Ω) :
      (κ x {y} * κ.excursionMeasure z {x}).toReal = tildePi hP z x * P x y := by
    have h1 : (κ x {y}).toReal = P x y := by
      rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
        IsStochasticMatrix.coe_toRowStochastic_apply hP]
    have h2 : (κ.excursionMeasure z {x}).toReal = tildePi hP z x := by
      rw [tildePi_eq_excursionMeasure_real hP hIrr z x, Measure.real_def]
    rw [ENNReal.toReal_mul, h1, h2, mul_comm]
  simp_rw [hterm] at hreal
  have hrhs : (κ.excursionMeasure z {y}).toReal = tildePi hP z y := by
    rw [tildePi_eq_excursionMeasure_real hP hIrr z y, Measure.real_def]
  rw [← sum_tildePi_mul_eq_tsum hP hIrr z y, hreal, hrhs]

/-- For an irreducible stochastic matrix $P$, every coordinate $\tilde{\pi}_y$ is strictly
positive. -/
theorem tildePi_pos {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (hIrr : IsGraphIrreducible P) (z y : Ω) : 0 < tildePi hP z y := by
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  have : Kernel.IsIrreducible Measure.count κ :=
    isIrreducible_count_toKernel_of_isGraphIrreducible hP hIrr
  have hrec : κ.IsRecurrent z := Kernel.isRecurrent_of_finite z
  have hcomm : κ.Communicates z y :=
    Kernel.isIrreducible_count_iff_forall_communicates.mp ‹_› z y
  obtain ⟨hpos, hlt⟩ := hrec.excursionMeasure_singleton_pos_and_lt_top_of_communicates hcomm
  rw [tildePi_eq_excursionMeasure_real hP hIrr z y, Measure.real_def]
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

/-- Stationarity of the expected pre-return visit vector: for an irreducible stochastic matrix $P$,
$\tilde{\pi}$ satisfies $\tilde{\pi} P = \tilde{\pi}$. -/
theorem isStationaryMeasure_tildePi {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (hIrr : IsGraphIrreducible P) (z : Ω) : IsStationaryMeasure P (tildePi hP z) := by
  rw [isStationaryMeasure_iff]; ext y; simp only [Matrix.vecMul, dotProduct]
  exact (sum_tildePi_mul_eq_tsum hP hIrr z y).trans (tsum_preReturn_succ_eq_tildePi hP hIrr z y)

/-- Total mass of $\tilde{\pi}$ equals the finite expected return time $\mathbb{E}_z[\tau_z^+]$. -/
theorem sum_tildePi_eq_meanReturnTime {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (hIrr : IsGraphIrreducible P) (z : Ω) :
    ∑ x : Ω, tildePi hP z x =
      ((Matrix.rowStochastic.toKernel hP.toRowStochastic).meanReturnTime z).toReal := by
  let κ := Matrix.rowStochastic.toKernel hP.toRowStochastic
  have : Kernel.IsIrreducible Measure.count κ :=
    isIrreducible_count_toKernel_of_isGraphIrreducible hP hIrr
  have hfin : IsFiniteMeasure (κ.excursionMeasure z) :=
    (κ.isPositiveRecurrent_of_finite z).isFiniteMeasure_excursionMeasure
  simp_rw [tildePi_eq_excursionMeasure_real hP hIrr z, Measure.real_def]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_measure_singleton,
    Finset.coe_univ, Kernel.excursionMeasure_univ]

/-- Strictly positive total mass of $\tilde{\pi}$ for an irreducible stochastic matrix $P$. -/
lemma sum_tildePi_pos {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (hIrr : IsGraphIrreducible P) (z : Ω) : 0 < ∑ x : Ω, tildePi hP z x :=
  Finset.sum_pos (fun x _ ↦ tildePi_pos hP hIrr z x) ⟨z, Finset.mem_univ z⟩

/-- Normalized excursion probability distribution $\pi_x = \tilde{\pi}_x / \sum_w \tilde{\pi}_w$
constructed from the Markov chain started at base state $z$. -/
noncomputable def probStationaryDist {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (z x : Ω) : ℝ := tildePi hP z x / ∑ w : Ω, tildePi hP z w

/-- Definitional unfolding of `probStationaryDist`. -/
lemma probStationaryDist_def {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (z : Ω) :
    probStationaryDist hP z = fun x : Ω ↦ tildePi hP z x / ∑ w : Ω, tildePi hP z w := by rfl

/-- Statewise evaluation of `probStationaryDist`. -/
@[simp, grind =]
lemma probStationaryDist_apply {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (z x : Ω) :
    probStationaryDist hP z x = tildePi hP z x / ∑ w : Ω, tildePi hP z w := by rfl

/-- Normalization in terms of mean return time:
$\pi_x = \tilde{\pi}_x / \mathbb{E}_z[\tau_z^+]$. -/
theorem probStationaryDist_eq_div_meanReturnTime {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : IsGraphIrreducible P) (z x : Ω) :
    probStationaryDist hP z x =
      tildePi hP z x /
        ((Matrix.rowStochastic.toKernel hP.toRowStochastic).meanReturnTime z).toReal := by
  rw [probStationaryDist_apply, sum_tildePi_eq_meanReturnTime hP hIrr z]

/-- For an irreducible stochastic matrix $P$, `probStationaryDist hP z` is a probability
distribution on $\Omega$. -/
theorem isProbDist_probStationaryDist {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (hIrr : IsGraphIrreducible P) (z : Ω) : IsProbDist (probStationaryDist hP z) := by
  have hZ : 0 < ∑ w : Ω, tildePi hP z w := sum_tildePi_pos hP hIrr z
  refine isProbDist_iff.mpr ⟨fun x ↦ div_nonneg (tildePi_nonneg hP z x) hZ.le, ?_⟩
  simp_rw [probStationaryDist_apply]; rw [← Finset.sum_div, div_self hZ.ne']

/-- For an irreducible stochastic matrix $P$, `probStationaryDist hP z` is stationary for $P$. -/
theorem isStationaryMeasure_probStationaryDist {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : IsGraphIrreducible P) (z : Ω) :
    IsStationaryMeasure P (probStationaryDist hP z) := by
  have hsmul : probStationaryDist hP z = (∑ w : Ω, tildePi hP z w)⁻¹ • tildePi hP z := by
    ext x; simp [probStationaryDist_apply, div_eq_inv_mul]
  rw [isStationaryMeasure_iff, hsmul, Matrix.smul_vecMul,
    (isStationaryMeasure_iff P (tildePi hP z)).mp (isStationaryMeasure_tildePi hP hIrr z)]

/-- Every state has strictly positive probability under `probStationaryDist hP z` when $P$ is
irreducible. -/
theorem probStationaryDist_pos {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (hIrr : IsGraphIrreducible P) (z x : Ω) : 0 < probStationaryDist hP z x :=
  div_pos (tildePi_pos hP hIrr z x) (sum_tildePi_pos hP hIrr z)

/-- Base-state independence: for an irreducible stochastic matrix $P$, `probStationaryDist hP z`
does not depend on the chosen reference state $z \in \Omega$. -/
theorem probStationaryDist_eq_of_isGraphIrreducible {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : IsGraphIrreducible P) (z z' : Ω) :
    probStationaryDist hP z = probStationaryDist hP z' :=
  eq_of_isStationaryMeasure_isProbDist_of_isGraphIrreducible hP hIrr
    (isProbDist_probStationaryDist hP hIrr z)
    (isStationaryMeasure_probStationaryDist hP hIrr z)
    (isProbDist_probStationaryDist hP hIrr z')
    (isStationaryMeasure_probStationaryDist hP hIrr z')

/-- Kac's return-time formula: for an irreducible stochastic matrix $P$, setting the arbitrary base
state equal to $x$ yields $\pi_x = 1 / \mathbb{E}_x[\tau_x^+]$. -/
theorem probStationaryDist_eq_one_div_meanReturnTime {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : IsGraphIrreducible P) (z x : Ω) :
    probStationaryDist hP z x =
      1 / ((Matrix.rowStochastic.toKernel hP.toRowStochastic).meanReturnTime x).toReal := by
  rw [congr_fun (probStationaryDist_eq_of_isGraphIrreducible hP hIrr z x) x,
    probStationaryDist_eq_div_meanReturnTime hP hIrr x x, tildePi_self]

end CanonicalPathSpace

end ProbabilisticStationarity

end Papers.arxiv_2204_00784
