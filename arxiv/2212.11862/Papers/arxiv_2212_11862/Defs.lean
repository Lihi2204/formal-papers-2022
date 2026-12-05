module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Radoica Draškić,
   Jordi Tura, Vedran Dunjko, "Reduce&chop: Shallow circuits for deeper problems",
   arXiv:2212.11862, https://arxiv.org/abs/2212.11862, DOI:
   https://doi.org/10.1103/PhysRevA.108.062423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Reduce&chop (`arXiv:2212.11862`)

This module defines the fundamental objects of Adrián Pérez-Salinas, Radoica Draškić,
Jordi Tura, and Vedran Dunjko, *"Reduce&chop: Shallow circuits for deeper problems"*
(`arXiv:2212.11862`), built directly on `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`,
`Cslib.Quantum.measure`, `Cslib.Quantum.measureProb`, and `Cslib.Quantum.unitaryEquiv`.

## Main definitions

* `Papers.arxiv_2212_11862.fidelity`: pure-state fidelity `|⟨ψ|φ⟩|²`.
* `Papers.arxiv_2212_11862.cbSupport`: computational-basis support of a state.
* `Papers.arxiv_2212_11862.HasCBRankAtMost`: normalized state with at most `K` non-zero
  computational-basis amplitudes.
* `Papers.arxiv_2212_11862.HasApproxCBRankAtMost`: existence of a `K`-sparse normalized
  state achieving fidelity at least `1 - ε`.
* `Papers.arxiv_2212_11862.cbRank`: the `ε`-approximate computational basis rank
  `CB_ε(|ψ⟩)` (Definition 2.1, `def:CBd`, `main.tex:114-120`).
* `Papers.arxiv_2212_11862.truncateState`, `Papers.arxiv_2212_11862.normalizeVec`,
  `Papers.arxiv_2212_11862.normalizeTruncate`: truncation to a basis subset and normalization.
* `Papers.arxiv_2212_11862.zeroKet`: the all-zero `n`-qubit basis state `|0^n⟩`.

## Main results

* `Papers.arxiv_2212_11862.cbRank_le_iff`: characterization of `cbRank ε ψ ≤ K`.
* `Papers.arxiv_2212_11862.one_le_cbRank`, `Papers.arxiv_2212_11862.cbRank_le_card`:
  bounds `1 ≤ cbRank ε ψ ≤ Fintype.card ι`.
* `Papers.arxiv_2212_11862.cbRank_anti_eps`: `cbRank` is antitone in `ε`.
* `Papers.arxiv_2212_11862.cbRank_zero_eq_support_card`: exact `CB_0`-rank equals the
  computational-basis support size.
* `Papers.arxiv_2212_11862.fidelity_normalizeTruncate_eq`: fidelity with the normalized
  truncation to `S` equals `measureProb ψ S`.
-/

public section

namespace Papers.arxiv_2212_11862

open Cslib.Quantum Finset Matrix
open scoped ComplexInnerProductSpace

section FidelityAndSupport

variable {ι : Type*} [Fintype ι]

/-- Pure-state fidelity `|⟨ψ|φ⟩|²` between two state vectors (`main.tex:119`). -/
noncomputable def fidelity (ψ φ : EuclideanSpace ℂ ι) : ℝ :=
  ‖inner ℂ ψ φ‖ ^ 2

/-- Semantic formula relating `fidelity` to the squared norm of the complex inner product. -/
theorem fidelity_eq_norm_inner_sq (ψ φ : EuclideanSpace ℂ ι) :
    fidelity ψ φ = ‖inner ℂ ψ φ‖ ^ 2 := by
  rfl

/-- Pure-state fidelity is non-negative. -/
theorem fidelity_nonneg (ψ φ : EuclideanSpace ℂ ι) : 0 ≤ fidelity ψ φ := by
  unfold fidelity
  positivity

/-- Pure-state fidelity is symmetric. -/
theorem fidelity_symm (ψ φ : EuclideanSpace ℂ ι) : fidelity ψ φ = fidelity φ ψ := by
  simp only [fidelity, ← inner_conj_symm φ ψ, RCLike.norm_conj]

/-- Pure-state fidelity of a vector with itself is the fourth power of its norm. -/
theorem fidelity_self (ψ : EuclideanSpace ℂ ι) : fidelity ψ ψ = ‖ψ‖ ^ 4 := by
  rw [fidelity, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg ψ)]
  ring

/-- Pure-state fidelity of a unit state with itself is `1`. -/
@[simp] theorem fidelity_self_of_norm_eq_one {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    fidelity ψ ψ = 1 := by
  rw [fidelity_self, hψ, one_pow]

/-- Pure-state fidelity between two unit vectors is at most `1`. -/
theorem fidelity_le_one {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    fidelity ψ φ ≤ 1 := by
  unfold fidelity
  have hcs : ‖inner ℂ ψ φ‖ ≤ 1 := by
    calc ‖inner ℂ ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  nlinarith [norm_nonneg (inner ℂ ψ φ)]

/-- Fidelity is invariant under linear isometries. -/
theorem fidelity_map_isometry {κ : Type*} [Fintype κ]
    (U : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ κ) (ψ φ : EuclideanSpace ℂ ι) :
    fidelity (U ψ) (U φ) = fidelity ψ φ := by
  simp only [fidelity, U.inner_map_map]

/-- Fidelity is invariant under unitary matrices. -/
theorem fidelity_unitaryEquiv [DecidableEq ι] (U : unitaryGroup ι ℂ)
    (ψ φ : EuclideanSpace ℂ ι) :
    fidelity (unitaryEquiv U ψ) (unitaryEquiv U φ) = fidelity ψ φ :=
  fidelity_map_isometry (unitaryEquiv U).toLinearIsometry ψ φ

/-- Fidelity with a computational basis state `|x⟩` equals `|ψ_x|²`. -/
theorem fidelity_ket_left [DecidableEq ι] (x : ι) (ψ : EuclideanSpace ℂ ι) :
    fidelity (ket x) ψ = ‖ψ.ofLp x‖ ^ 2 := by
  simp only [fidelity, ket, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Fidelity with a computational basis state `|x⟩` on the right equals `|ψ_x|²`. -/
theorem fidelity_ket_right [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) (x : ι) :
    fidelity ψ (ket x) = ‖ψ.ofLp x‖ ^ 2 := by
  rw [fidelity_symm, fidelity_ket_left]

/-- Fidelity is invariant under global phase scaling. -/
theorem fidelity_smul_right (c : ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    fidelity ψ (c • φ) = ‖c‖ ^ 2 * fidelity ψ φ := by
  simp only [fidelity, inner_smul_right, norm_mul, mul_pow]

/-- Fidelity is invariant under unit-modulus global phase scaling. -/
theorem fidelity_smul_right_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1)
    (ψ φ : EuclideanSpace ℂ ι) :
    fidelity ψ (c • φ) = fidelity ψ φ := by
  rw [fidelity_smul_right, hc, one_pow, one_mul]

/-- Fidelity with the zero vector is `0`. -/
@[simp] theorem fidelity_zero_right (ψ : EuclideanSpace ℂ ι) : fidelity ψ 0 = 0 := by
  simp only [fidelity, inner_zero_right, norm_zero, zero_pow two_ne_zero]

/-- Fidelity with the zero vector on the left is `0`. -/
@[simp] theorem fidelity_zero_left (φ : EuclideanSpace ℂ ι) : fidelity 0 φ = 0 := by
  simp only [fidelity, inner_zero_left, norm_zero, zero_pow two_ne_zero]

/-- Computational-basis support `{x | ψ_x ≠ 0}` of a state vector `ψ`. -/
noncomputable def cbSupport (ψ : EuclideanSpace ℂ ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun x ↦ ψ.ofLp x ≠ 0

/-- Membership characterization for `cbSupport`. -/
theorem mem_cbSupport_iff (ψ : EuclideanSpace ℂ ι) (x : ι) :
    x ∈ cbSupport ψ ↔ ψ.ofLp x ≠ 0 := by
  classical
  simp only [cbSupport, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Computational-basis support is unchanged by nonzero scalar multiplication. -/
theorem cbSupport_smul {c : ℂ} (hc : c ≠ 0) (ψ : EuclideanSpace ℂ ι) :
    cbSupport (c • ψ) = cbSupport ψ := by
  ext x
  simp [mem_cbSupport_iff, hc]

/-- Computational-basis support of `|x⟩` is `{x}`. -/
@[simp] theorem cbSupport_ket [DecidableEq ι] (x : ι) : cbSupport (ket x) = {x} := by
  ext y
  simp only [mem_cbSupport_iff, ket_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not, Finset.mem_singleton]

/-- A vector has empty support iff it is zero. -/
theorem cbSupport_eq_empty_iff (ψ : EuclideanSpace ℂ ι) :
    cbSupport ψ = ∅ ↔ ψ = 0 := by
  constructor
  · intro h
    ext x
    have hx : x ∉ cbSupport ψ := by simp [h]
    rw [mem_cbSupport_iff, not_not] at hx
    simpa using hx
  · rintro rfl
    ext x
    simp [mem_cbSupport_iff]

/-- A unit vector has at least one non-zero computational-basis amplitude. -/
theorem cbSupport_nonempty_of_norm_eq_one {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    (cbSupport ψ).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, cbSupport_eq_empty_iff]
  intro h0
  rw [h0, norm_zero] at hψ
  exact zero_ne_one hψ

/-- The squared norm of `ψ` equals `measureProb ψ (cbSupport ψ)`. -/
theorem measureProb_cbSupport (ψ : EuclideanSpace ℂ ι) :
    measureProb ψ (cbSupport ψ) = ‖ψ‖ ^ 2 := by
  rw [← measureProb_univ]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
  rw [mem_cbSupport_iff, not_not] at hx
  simp [hx]

end FidelityAndSupport

section TruncationAndNormalization

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Truncate a state vector `ψ` to the computational basis subset `S` by zeroing out all
coordinates outside `S`. -/
noncomputable def truncateState (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι := by
  classical
  exact WithLp.toLp 2 fun x ↦ if x ∈ S then ψ.ofLp x else 0

omit [Fintype ι] in
/-- Coordinate formula for `truncateState`. -/
theorem truncateState_apply [DecidableEq ι] (S : Finset ι) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (truncateState S ψ).ofLp x = if x ∈ S then ψ.ofLp x else 0 := by
  classical
  simp only [truncateState, WithLp.ofLp_toLp]

/-- The support of `truncateState S ψ` is a subset of `S`. -/
theorem cbSupport_truncateState_subset (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    cbSupport (truncateState S ψ) ⊆ S := by
  classical
  intro x hx
  rw [mem_cbSupport_iff, truncateState_apply] at hx
  by_contra hnot
  simp [hnot] at hx

/-- The squared norm of `truncateState S ψ` equals `measureProb ψ S`. -/
theorem norm_sq_truncateState (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    ‖truncateState S ψ‖ ^ 2 = measureProb ψ S := by
  classical
  rw [EuclideanSpace.norm_sq_eq, measureProb]
  calc ∑ x : ι, ‖(truncateState S ψ).ofLp x‖ ^ 2
      = ∑ x : ι, if x ∈ S then ‖ψ.ofLp x‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [truncateState_apply]
        split_ifs <;> simp
    _ = ∑ x ∈ S, ‖ψ.ofLp x‖ ^ 2 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The norm of `truncateState S ψ` is `√(measureProb ψ S)`. -/
theorem norm_truncateState (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    ‖truncateState S ψ‖ = Real.sqrt (measureProb ψ S) := by
  rw [← norm_sq_truncateState, Real.sqrt_sq (norm_nonneg _)]

/-- Inner product of `ψ` with its truncation to `S` equals `measureProb ψ S`. -/
theorem inner_truncateState (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    inner ℂ ψ (truncateState S ψ) = (measureProb ψ S : ℂ) := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, measureProb]
  push_cast
  calc ∑ x : ι, (truncateState S ψ).ofLp x * star (ψ.ofLp x)
      = ∑ x : ι, if x ∈ S then ((‖ψ.ofLp x‖ : ℂ) ^ 2) else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [truncateState_apply]
        split_ifs with hx
        · rw [RCLike.star_def, RCLike.mul_conj]
          rfl
        · simp
    _ = ∑ x ∈ S, ((‖ψ.ofLp x‖ : ℂ) ^ 2) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Squared Euclidean distance from `ψ` to a vector `v` supported on `S`. -/
theorem norm_sq_sub_eq_sum_add_measureProb_compl [DecidableEq ι] (S : Finset ι)
    (ψ v : EuclideanSpace ℂ ι) (hv : cbSupport v ⊆ S) :
    ‖ψ - v‖ ^ 2 = (∑ x ∈ S, ‖v.ofLp x - ψ.ofLp x‖ ^ 2) + measureProb ψ Sᶜ := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_sum_compl S]
  congr 1
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, norm_sub_rev]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hnot : x ∉ cbSupport v := fun h ↦ (Finset.mem_compl.mp hx) (hv h)
    rw [mem_cbSupport_iff, not_not] at hnot
    simp [hnot]

/-- Normalize a vector `v` to unit norm (returning `0` if `v = 0`). -/
noncomputable def normalizeVec (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  ((‖v‖⁻¹ : ℝ) : ℂ) • v

/-- Scaling formula for `normalizeVec`. -/
theorem normalizeVec_eq_smul (v : EuclideanSpace ℂ ι) :
    normalizeVec v = ((‖v‖⁻¹ : ℝ) : ℂ) • v := by
  rfl

/-- `normalizeVec` fixes every unit vector. -/
theorem normalizeVec_of_norm_eq_one {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    normalizeVec v = v := by
  rw [normalizeVec_eq_smul, hv, inv_one, Complex.ofReal_one, one_smul]

/-- Normalization of a nonzero vector has norm `1`. -/
theorem norm_normalizeVec {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    ‖normalizeVec v‖ = 1 := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  simp only [normalizeVec, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Normalization of the zero vector is zero. -/
@[simp] theorem normalizeVec_zero : normalizeVec (0 : EuclideanSpace ℂ ι) = 0 := by
  simp [normalizeVec]

/-- Normalization does not enlarge the computational-basis support. -/
theorem cbSupport_normalizeVec_subset (v : EuclideanSpace ℂ ι) :
    cbSupport (normalizeVec v) ⊆ cbSupport v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hpos : (‖v‖⁻¹ : ℝ) ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hv)
    have hc : (((‖v‖⁻¹ : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos
    rw [normalizeVec, cbSupport_smul hc]

/-- Normalized truncation of `ψ` to the computational-basis subset `S`. -/
noncomputable def normalizeTruncate (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  normalizeVec (truncateState S ψ)

/-- The normalized truncation of `ψ` to `S` has norm `1` whenever `measureProb ψ S > 0`. -/
theorem norm_normalizeTruncate {S : Finset ι} {ψ : EuclideanSpace ℂ ι}
    (hS : 0 < measureProb ψ S) :
    ‖normalizeTruncate S ψ‖ = 1 := by
  apply norm_normalizeVec
  intro h0
  have hsq := norm_sq_truncateState S ψ
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith

/-- Support of `normalizeTruncate S ψ` is contained in `S`. -/
theorem cbSupport_normalizeTruncate_subset (S : Finset ι) (ψ : EuclideanSpace ℂ ι) :
    cbSupport (normalizeTruncate S ψ) ⊆ S :=
  (cbSupport_normalizeVec_subset _).trans (cbSupport_truncateState_subset S ψ)

/-- Absolute overlap of `ψ` with `normalizeTruncate S ψ` equals `√(measureProb ψ S)`. -/
theorem norm_inner_normalizeTruncate_eq {S : Finset ι} {ψ : EuclideanSpace ℂ ι}
    (hS : 0 < measureProb ψ S) :
    ‖inner ℂ ψ (normalizeTruncate S ψ)‖ = Real.sqrt (measureProb ψ S) := by
  have hsq : 0 < Real.sqrt (measureProb ψ S) := Real.sqrt_pos.mpr hS
  simp only [normalizeTruncate, normalizeVec, norm_truncateState, inner_smul_right,
    inner_truncateState, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hsq.le),
    Real.norm_of_nonneg hS.le]
  calc (Real.sqrt (measureProb ψ S))⁻¹ * measureProb ψ S
      = (Real.sqrt (measureProb ψ S))⁻¹ * (Real.sqrt (measureProb ψ S) *
          Real.sqrt (measureProb ψ S)) := by rw [Real.mul_self_sqrt hS.le]
    _ = Real.sqrt (measureProb ψ S) := by field_simp

/-- Fidelity of `ψ` with `normalizeTruncate S ψ` equals `measureProb ψ S`. -/
theorem fidelity_normalizeTruncate_eq {S : Finset ι} {ψ : EuclideanSpace ℂ ι}
    (hS : 0 < measureProb ψ S) :
    fidelity ψ (normalizeTruncate S ψ) = measureProb ψ S := by
  rw [fidelity, norm_inner_normalizeTruncate_eq hS, Real.sq_sqrt hS.le]

end TruncationAndNormalization

section CBRank

variable {ι : Type*} [Fintype ι]

/-- Predicate asserting that `φ` is a normalized pure state with at most `K` non-zero
amplitudes in the computational basis (`main.tex:119, 171, 654`). -/
def HasCBRankAtMost (K : ℕ) (φ : EuclideanSpace ℂ ι) : Prop :=
  ‖φ‖ = 1 ∧ (cbSupport φ).card ≤ K

/-- Characterization of `HasCBRankAtMost`. -/
theorem hasCBRankAtMost_iff (K : ℕ) (φ : EuclideanSpace ℂ ι) :
    HasCBRankAtMost K φ ↔ ‖φ‖ = 1 ∧ (cbSupport φ).card ≤ K := by
  rfl

/-- A state satisfying `HasCBRankAtMost K` is normalized. -/
theorem HasCBRankAtMost.norm_eq_one {K : ℕ} {φ : EuclideanSpace ℂ ι} (h : HasCBRankAtMost K φ) :
    ‖φ‖ = 1 :=
  h.1

/-- A state satisfying `HasCBRankAtMost K` has computational-basis support size at most `K`. -/
theorem HasCBRankAtMost.card_cbSupport_le {K : ℕ} {φ : EuclideanSpace ℂ ι}
    (h : HasCBRankAtMost K φ) : (cbSupport φ).card ≤ K :=
  h.2

/-- Monotonicity of `HasCBRankAtMost` in `K`. -/
theorem HasCBRankAtMost.mono {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {φ : EuclideanSpace ℂ ι}
    (h : HasCBRankAtMost K₁ φ) : HasCBRankAtMost K₂ φ :=
  ⟨h.1, h.2.trans hK⟩

/-- Every normalized state has `CB`-rank at least `1`. -/
theorem HasCBRankAtMost.pos {K : ℕ} {φ : EuclideanSpace ℂ ι} (h : HasCBRankAtMost K φ) :
    1 ≤ K := by
  have hne := cbSupport_nonempty_of_norm_eq_one h.1
  exact (Finset.one_le_card.mpr hne).trans h.2

/-- Every computational basis state `|x⟩` has `CB`-rank at most `K` for `K ≥ 1`. -/
theorem hasCBRankAtMost_ket [DecidableEq ι] (x : ι) {K : ℕ} (hK : 1 ≤ K) :
    HasCBRankAtMost K (ket x) := by
  refine ⟨norm_ket x, ?_⟩
  simpa only [cbSupport_ket, Finset.card_singleton] using hK

/-- Predicate asserting that `ψ` admits a normalized pure state `φ` with at most `K` non-zero
computational-basis amplitudes and fidelity `|⟨ψ|φ⟩|² ≥ 1 - ε` (`def:CBd`, `main.tex:114-120`). -/
def HasApproxCBRankAtMost (ε : ℝ) (K : ℕ) (ψ : EuclideanSpace ℂ ι) : Prop :=
  ∃ φ : EuclideanSpace ℂ ι, HasCBRankAtMost K φ ∧ 1 - ε ≤ fidelity ψ φ

/-- Characterization of `HasApproxCBRankAtMost`. -/
theorem hasApproxCBRankAtMost_iff (ε : ℝ) (K : ℕ) (ψ : EuclideanSpace ℂ ι) :
    HasApproxCBRankAtMost ε K ψ ↔
      ∃ φ : EuclideanSpace ℂ ι, HasCBRankAtMost K φ ∧ 1 - ε ≤ fidelity ψ φ := by
  rfl

/-- Monotonicity of `HasApproxCBRankAtMost` in `K`. -/
theorem HasApproxCBRankAtMost.mono_rank {ε : ℝ} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    {ψ : EuclideanSpace ℂ ι} (h : HasApproxCBRankAtMost ε K₁ ψ) :
    HasApproxCBRankAtMost ε K₂ ψ :=
  let ⟨φ, hφ, hfid⟩ := h
  ⟨φ, hφ.mono hK, hfid⟩

/-- Monotonicity of `HasApproxCBRankAtMost` in `ε`. -/
theorem HasApproxCBRankAtMost.mono_eps {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {K : ℕ}
    {ψ : EuclideanSpace ℂ ι} (h : HasApproxCBRankAtMost ε₁ K ψ) :
    HasApproxCBRankAtMost ε₂ K ψ :=
  let ⟨φ, hφ, hfid⟩ := h
  ⟨φ, hφ, by linarith⟩

/-- A unit state `ψ` always satisfies `HasApproxCBRankAtMost ε (cbSupport ψ).card ψ` for `ε ≥ 0`. -/
theorem hasApproxCBRankAtMost_support_card {ε : ℝ} (hε : 0 ≤ ε)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    HasApproxCBRankAtMost ε (cbSupport ψ).card ψ :=
  ⟨ψ, ⟨hψ, le_rfl⟩, by rw [fidelity_self_of_norm_eq_one hψ]; linarith⟩

/-- The `ε`-approximate computational basis rank `CB_ε(|ψ⟩)` (Definition 2.1, `def:CBd`,
`main.tex:114-120`): the minimum `K ∈ ℕ` such that there exists a normalized state `|φ_K⟩` with
at most `K` non-zero computational-basis amplitudes satisfying `|⟨ψ|φ_K⟩|² ≥ 1 - ε`. -/
noncomputable def cbRank (ε : ℝ) (ψ : EuclideanSpace ℂ ι) : ℕ :=
  sInf {K : ℕ | HasApproxCBRankAtMost ε K ψ}

/-- Characterization of `cbRank ε ψ ≤ K` for a unit state `ψ` and `ε ≥ 0`. -/
theorem cbRank_le_iff {ε : ℝ} (hε : 0 ≤ ε) {K : ℕ} {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) :
    cbRank ε ψ ≤ K ↔ HasApproxCBRankAtMost ε K ψ := by
  have hne : {k : ℕ | HasApproxCBRankAtMost ε k ψ}.Nonempty :=
    ⟨(cbSupport ψ).card, hasApproxCBRankAtMost_support_card hε hψ⟩
  constructor
  · intro hle
    exact (Nat.sInf_mem hne).mono_rank hle
  · intro hK
    exact Nat.sInf_le hK

/-- For a unit state `ψ` and `ε ≥ 0`, `cbRank ε ψ` is attained by a witnessing `K`-sparse state. -/
theorem hasApproxCBRankAtMost_cbRank {ε : ℝ} (hε : 0 ≤ ε) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) :
    HasApproxCBRankAtMost ε (cbRank ε ψ) ψ :=
  (cbRank_le_iff hε hψ).mp le_rfl

/-- Every unit state has `1 ≤ cbRank ε ψ` (for `ε ≥ 0`). -/
theorem one_le_cbRank {ε : ℝ} (hε : 0 ≤ ε) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    1 ≤ cbRank ε ψ := by
  obtain ⟨φ, hφ, _⟩ := hasApproxCBRankAtMost_cbRank hε hψ
  exact hφ.pos

/-- `cbRank ε ψ` is bounded above by the exact computational-basis support size. -/
theorem cbRank_le_support_card {ε : ℝ} (hε : 0 ≤ ε) {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) :
    cbRank ε ψ ≤ (cbSupport ψ).card :=
  (cbRank_le_iff hε hψ).mpr (hasApproxCBRankAtMost_support_card hε hψ)

/-- `cbRank ε ψ` is at most the Hilbert space dimension `Fintype.card ι`. -/
theorem cbRank_le_card {ε : ℝ} (hε : 0 ≤ ε) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    cbRank ε ψ ≤ Fintype.card ι :=
  (cbRank_le_support_card hε hψ).trans (Finset.card_le_univ _)

/-- `cbRank` is antitone in the error tolerance `ε`. -/
theorem cbRank_anti_eps {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    cbRank ε₂ ψ ≤ cbRank ε₁ ψ :=
  (cbRank_le_iff (hε₁.trans hε) hψ).mpr ((hasApproxCBRankAtMost_cbRank hε₁ hψ).mono_eps hε)

/-- Any basis subset `S` with `measureProb ψ S ≥ 1 - ε` and `0 < measureProb ψ S` witnesses
`cbRank ε ψ ≤ S.card`. -/
theorem cbRank_le_card_of_measureProb {ε : ℝ} (hε : 0 ≤ ε) {S : Finset ι}
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hpos : 0 < measureProb ψ S)
    (hmass : 1 - ε ≤ measureProb ψ S) :
    cbRank ε ψ ≤ S.card := by
  refine (cbRank_le_iff hε hψ).mpr ⟨normalizeTruncate S ψ, ?_, ?_⟩
  · exact ⟨norm_normalizeTruncate hpos,
      Finset.card_le_card (cbSupport_normalizeTruncate_subset S ψ)⟩
  · rwa [fidelity_normalizeTruncate_eq hpos]

/-- For any unit state `ψ` and `ε ≥ 1`, `cbRank ε ψ = 1` since `1 - ε ≤ 0` and any basis state
achieves non-negative fidelity. -/
theorem cbRank_eq_one_of_one_le {ε : ℝ} (hε : 1 ≤ ε) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    cbRank ε ψ = 1 := by
  classical
  have hε0 : 0 ≤ ε := zero_le_one.trans hε
  apply le_antisymm _ (one_le_cbRank hε0 hψ)
  obtain ⟨x, _⟩ := cbSupport_nonempty_of_norm_eq_one hψ
  refine (cbRank_le_iff hε0 hψ).mpr ⟨ket x, hasCBRankAtMost_ket x le_rfl, ?_⟩
  have h0 : 0 ≤ fidelity ψ (ket x) := fidelity_nonneg ψ (ket x)
  linarith

/-- If `K < cbRank ε ψ` and `ε < 1` (or `1 ≤ K`), then every subset `S` of size at most `K`
misses strictly more than `ε` of the measurement probability mass of `ψ`. -/
theorem lt_measureProb_compl_of_lt_cbRank [DecidableEq ι] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    {K : ℕ} {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hK : K < cbRank ε ψ)
    {S : Finset ι} (hS : S.card ≤ K) :
    ε < measureProb ψ Sᶜ := by
  by_contra hle
  push Not at hle
  have hcompl : measureProb ψ Sᶜ = 1 - measureProb ψ S := by
    rw [measureProb_compl, hψ, one_pow]
  have hmass : 1 - ε ≤ measureProb ψ S := by linarith
  have hpos : 0 < measureProb ψ S := by linarith
  have hcb : cbRank ε ψ ≤ S.card := cbRank_le_card_of_measureProb hε hψ hpos hmass
  omega

/-- For `1 ≤ K < cbRank ε ψ`, `ε < 1` holds automatically and every subset `S` of size at most
`K` misses strictly more than `ε` of the measurement probability mass of `ψ`. -/
theorem lt_measureProb_compl_of_one_le_lt_cbRank [DecidableEq ι] {ε : ℝ} (hε : 0 ≤ ε)
    {K : ℕ} (hK1 : 1 ≤ K) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hK : K < cbRank ε ψ)
    {S : Finset ι} (hS : S.card ≤ K) :
    ε < measureProb ψ Sᶜ := by
  have hε1 : ε < 1 := by
    by_contra hge
    push Not at hge
    rw [cbRank_eq_one_of_one_le hge hψ] at hK
    omega
  exact lt_measureProb_compl_of_lt_cbRank hε hε1 hψ hK hS

/-- Equality case of Cauchy–Schwarz on unit vectors: `fidelity ψ φ = 1` implies `ψ` and `φ`
differ by a unit complex scalar. -/
theorem eq_smul_of_fidelity_eq_one {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (hfid : 1 ≤ fidelity ψ φ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • φ := by
  have hle : fidelity ψ φ ≤ 1 := fidelity_le_one hψ hφ
  have heq : fidelity ψ φ = 1 := le_antisymm hle hfid
  have hnorm : ‖inner ℂ φ ψ‖ = 1 := by
    have h1 : ‖inner ℂ φ ψ‖ ^ 2 = 1 := by
      rw [← fidelity, fidelity_symm, heq]
    nlinarith [norm_nonneg (inner ℂ φ ψ)]
  refine ⟨inner ℂ φ ψ, hnorm, ?_⟩
  have hre : RCLike.re (inner ℂ ψ ((inner ℂ φ ψ) • φ)) = 1 := by
    rw [inner_smul_right, ← inner_conj_symm φ ψ, RCLike.conj_mul]
    change (((‖inner ℂ ψ φ‖ : ℂ) ^ 2)).re = 1
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact heq
  have hdiff : ‖ψ - (inner ℂ φ ψ) • φ‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hψ, norm_smul, hnorm, hφ, hre]
    ring
  have h0 : ψ - (inner ℂ φ ψ) • φ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  exact sub_eq_zero.mp h0

/-- The exact (`ε = 0`) computational-basis rank equals the computational-basis support size
(`main.tex:122`). -/
theorem cbRank_zero_eq_support_card {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    cbRank 0 ψ = (cbSupport ψ).card := by
  apply le_antisymm (cbRank_le_support_card le_rfl hψ)
  obtain ⟨φ, hφ, hfid⟩ := hasApproxCBRankAtMost_cbRank le_rfl hψ
  rw [sub_zero] at hfid
  obtain ⟨c, hc, hψeq⟩ := eq_smul_of_fidelity_eq_one hψ hφ.1 hfid
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hsup : cbSupport ψ = cbSupport φ := by rw [hψeq, cbSupport_smul hc0]
  rw [hsup]
  exact hφ.2

/-- Every computational basis state `|x⟩` has `cbRank ε |x⟩ = 1` for all `ε ≥ 0`. -/
@[simp] theorem cbRank_ket [DecidableEq ι] {ε : ℝ} (hε : 0 ≤ ε) (x : ι) :
    cbRank ε (ket x) = 1 := by
  apply le_antisymm _ (one_le_cbRank hε (norm_ket x))
  refine (cbRank_le_iff hε (norm_ket x)).mpr ⟨ket x, hasCBRankAtMost_ket x le_rfl, ?_⟩
  rw [fidelity_self_of_norm_eq_one (norm_ket x)]
  linarith

/-- The all-zero `n`-qubit computational basis state `|0^n⟩`. -/
noncomputable def zeroKet (n : ℕ) : Qubits n :=
  ket (fun _ : Fin n ↦ false)

/-- Characterization of `zeroKet n` as `ket (fun _ ↦ false)`. -/
theorem zeroKet_eq (n : ℕ) : zeroKet n = ket (fun _ : Fin n ↦ false) := by
  rfl

/-- `|0^n⟩` has norm `1`. -/
@[simp] theorem norm_zeroKet (n : ℕ) : ‖zeroKet n‖ = 1 :=
  norm_ket _

/-- `|0^n⟩` has `CB_ε`-rank `1` for every `ε ≥ 0`. -/
@[simp] theorem cbRank_zeroKet (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : cbRank ε (zeroKet n) = 1 :=
  cbRank_ket hε _

end CBRank

end Papers.arxiv_2212_11862
