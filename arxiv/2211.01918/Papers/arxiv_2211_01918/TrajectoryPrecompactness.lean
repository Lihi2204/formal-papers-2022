module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "A Dynamic
   Observer for a Class of Infinite-Dimensional Vibrating Flexible Structures",
   arXiv:2211.01918, https://arxiv.org/abs/2211.01918, DOI:
   https://doi.org/10.23919/ECC57647.2023.10178223. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.LyapunovFunction
public import PaperLib.Dynamics.Semigroup.OmegaLimit
public import Papers.arxiv_2211_01918.ErrorResolvent
public import Papers.arxiv_2211_01918.ExponentialIndependence
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import TauCeti.Analysis.Semigroups.Generator.Invariance

/-!
# Trajectory Precompactness and Asymptotic Error Stability

This module formalizes the Hilbert–Schmidt compactness of `Res(Â)`, the Dafermos–Slemrod
precompactness criterion (Lemma 2), and global asymptotic stability of the observer error system
via LaSalle's invariance principle (Theorem 1 and plant–observer convergence) from Sections IV–V of
Zuyev and Kalosha (`arXiv:2211.01918`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_01918.HasSummableInvFreqSq`,
  `Papers.arxiv_2211_01918.stateSpaceHilbertBasis`,
  `Papers.arxiv_2211_01918.hilbertSchmidtNorm_sq_errorResolventOp_le`,
  `Papers.arxiv_2211_01918.isCompactOperator_errorResolventOp`: Assumption 2, explicit Hilbert
  basis of `StateSpace`, repaired Hilbert–Schmidt estimate, and compactness of `Res(Â)`.
* `Papers.arxiv_2211_01918.isCompact_closure_orbit_of_compact_resolvent`,
  `Papers.arxiv_2211_01918.isCompact_closure_errorSemigroup_orbit`,
  `Papers.arxiv_2211_01918.isCompact_closure_errorMildSolution_orbit`: Dafermos–Slemrod
  trajectory precompactness theorem and Lemma 2.
* `Papers.arxiv_2211_01918.HasTrivialInvariantSubspaceInKerC`,
  `Papers.arxiv_2211_01918.HasNonzeroModalOutput`,
  `Papers.arxiv_2211_01918.hasTrivialInvariantSubspaceInKerC_iff_nonzeroModalOutput`,
  `Papers.arxiv_2211_01918.lyapunovFunctional`,
  `Papers.arxiv_2211_01918.IsAsymptoticallyStableZero`,
  `Papers.arxiv_2211_01918.isAsymptoticallyStableZero_errorSemigroup`,
  `Papers.arxiv_2211_01918.tendsto_plant_sub_observer_zero`: Assumptions 3–4, LaSalle
  invariance, Theorem 1, and plant–observer norm convergence.

## Source correspondence

* `root.tex`, Section IV (`\label{sec_compact}`, lines 354–379):
  `\label{assumption_cnv}`, and Lemma 2.
* `root.tex`, Section V (`\label{sec_stability}`, lines 380–422):
  `\label{assumption3}`, and `\label{conv}`.

## Formalization Notes

* Section IV, equation `\label{erres_est}` (line 372): the factor `1 / \omega_i^2` is outside
  the `+ 2` term inside the `(j, i)` sum, whereas `∑_i 2 / \omega_j^2` diverges; the repaired
  upper bound places the factor `1 / \omega_i^2` inside the squared inner term
  (`hilbertSchmidtNorm_sq_errorResolventOp_le`) and `not_summable_printed_erres_est_inner` records
  the divergence of the unguarded inner sum.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix.Norms.L2Operator NNReal ENNReal InnerProductSpace RealInnerProductSpace Ring

namespace Papers.arxiv_2211_01918

/-! ### 1. Assumption 2, Hilbert–Schmidt Compactness, and Lemma 2 -/

section PrecompactnessSection

/-- Assumption 2: `∑' i, 1 / ω_i² < ∞`. -/
def HasSummableInvFreqSq (ω : ℕ → ℝ) : Prop :=
  Summable (fun i : ℕ ↦ 1 / (ω i) ^ 2)

theorem hasSummableInvFreqSq_def (ω : ℕ → ℝ) :
    HasSummableInvFreqSq ω = Summable (fun i : ℕ ↦ 1 / (ω i) ^ 2) := rfl

@[simp, grind =] theorem hasSummableInvFreqSq_iff {ω : ℕ → ℝ} :
    HasSummableInvFreqSq ω ↔ Summable (fun i : ℕ ↦ 1 / (ω i) ^ 2) := Iff.rfl

/-- Coordinate orthonormal sequence `{(e_i, 0), (0, e_i)}` in `StateSpace`. -/
def stateSpaceBasisVec : ℕ ⊕ ℕ → StateSpace :=
  Sum.elim (fun i : ℕ ↦ mkState (lp.single 2 i 1) 0) (fun i : ℕ ↦ mkState 0 (lp.single 2 i 1))

theorem orthonormal_stateSpaceBasisVec : Orthonormal ℝ stateSpaceBasisVec := by
  refine orthonormal_iff_ite.mpr fun a b ↦ ?_
  rcases a with i | i <;> rcases b with j | j
  · simp only [stateSpaceBasisVec, Sum.elim_inl, inner_mkState, lp.coeFn_zero, Pi.zero_apply,
      mul_zero, add_zero, Sum.inl.injEq]
    split_ifs with hij
    · subst hij
      rw [tsum_eq_single i]
      · simp [lp.single_apply]
      · intro k hk; simp [lp.single_apply, hk]
    · have h0 : ∀ k : ℕ, (lp.single 2 i (1 : ℝ) : ℕ → ℝ) k *
          (lp.single 2 j (1 : ℝ) : ℕ → ℝ) k = 0 := fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp [lp.single_apply, hij]
        · simp [lp.single_apply, hki]
      simp_rw [h0, tsum_zero]
  · simp only [stateSpaceBasisVec, Sum.elim_inl, Sum.elim_inr, inner_mkState,
      lp.coeFn_zero, Pi.zero_apply, mul_zero, zero_mul, add_zero, tsum_zero,
      reduceCtorEq, ↓reduceIte]
  · simp only [stateSpaceBasisVec, Sum.elim_inl, Sum.elim_inr, inner_mkState,
      lp.coeFn_zero, Pi.zero_apply, mul_zero, zero_mul, add_zero, tsum_zero,
      reduceCtorEq, ↓reduceIte]
  · simp only [stateSpaceBasisVec, Sum.elim_inr, inner_mkState, lp.coeFn_zero, Pi.zero_apply,
      zero_mul, zero_add, Sum.inr.injEq]
    split_ifs with hij
    · subst hij
      rw [tsum_eq_single i]
      · simp [lp.single_apply]
      · intro k hk; simp [lp.single_apply, hk]
    · have h0 : ∀ k : ℕ, (lp.single 2 i (1 : ℝ) : ℕ → ℝ) k *
          (lp.single 2 j (1 : ℝ) : ℕ → ℝ) k = 0 := fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp [lp.single_apply, hij]
        · simp [lp.single_apply, hki]
      simp_rw [h0, tsum_zero]

theorem orthogonal_span_stateSpaceBasisVec :
    (Submodule.span ℝ (Set.range stateSpaceBasisVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  rw [Submodule.mem_orthogonal] at hz
  refine stateSpace_coord_ext (fun i ↦ ?_) (fun i ↦ ?_)
  · have hi := hz (stateSpaceBasisVec (Sum.inl i)) (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    rw [real_inner_comm] at hi
    have hinner : ⟪z, stateSpaceBasisVec (Sum.inl i)⟫_ℝ = stateXi z i := by
      change ⟪mkState (stateXi z) (stateEta z), mkState (lp.single 2 i 1) 0⟫_ℝ = _
      rw [inner_mkState]
      simp only [lp.coeFn_zero, Pi.zero_apply, mul_zero, add_zero]
      rw [tsum_eq_single i]
      · simp [lp.single_apply]
      · intro k hk; simp [lp.single_apply, hk]
    simpa [hinner] using hi
  · have hi := hz (stateSpaceBasisVec (Sum.inr i)) (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
    rw [real_inner_comm] at hi
    have hinner : ⟪z, stateSpaceBasisVec (Sum.inr i)⟫_ℝ = stateEta z i := by
      change ⟪mkState (stateXi z) (stateEta z), mkState 0 (lp.single 2 i 1)⟫_ℝ = _
      rw [inner_mkState]
      simp only [lp.coeFn_zero, Pi.zero_apply, mul_zero, zero_add]
      rw [tsum_eq_single i]
      · simp [lp.single_apply]
      · intro k hk; simp [lp.single_apply, hk]
    simpa [hinner] using hi

/-- Explicit canonical Hilbert basis of `StateSpace` indexed by `ℕ ⊕ ℕ`. -/
def stateSpaceHilbertBasis : HilbertBasis (ℕ ⊕ ℕ) ℝ StateSpace :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_stateSpaceBasisVec orthogonal_span_stateSpaceBasisVec

@[simp, grind =] theorem stateSpaceHilbertBasis_inl (i : ℕ) :
    stateSpaceHilbertBasis (Sum.inl i) = mkState (lp.single 2 i 1) 0 := by
  simp [stateSpaceHilbertBasis, stateSpaceBasisVec]

@[simp, grind =] theorem stateSpaceHilbertBasis_inr (i : ℕ) :
    stateSpaceHilbertBasis (Sum.inr i) = mkState 0 (lp.single 2 i 1) := by
  simp [stateSpaceHilbertBasis, stateSpaceBasisVec]

section HilbertSchmidtErrorResolvent

variable {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ) (γ : Fin r → ℝ)

private theorem summable_inv_freq_sq_bdd (hω_ne : ∀ j : ℕ, ω j ≠ 0)
    (hinv_sq : HasSummableInvFreqSq ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, 1 / (ω j) ^ 2 ≤ B := by
  have ht : Tendsto (fun j : ℕ ↦ 1 / (ω j) ^ 2) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hinv_sq.tendsto_cofinite_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 one_pos
  let s : Finset ℕ := Finset.range (N + 1)
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨max 1 (s.sup' hs_ne fun j ↦ 1 / (ω j) ^ 2), le_max_of_le_left zero_le_one, fun j ↦ ?_⟩
  by_cases hj : N ≤ j
  · have hlt := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr (sq_pos_of_ne_zero (hω_ne j)))] at hlt
    exact hlt.le.trans (le_max_left _ _)
  · have hmem : j ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_lt (not_le.mp hj))
    exact (Finset.le_sup' (fun j ↦ 1 / (ω j) ^ 2) hmem).trans (le_max_right _ _)

private theorem summable_weighted_K_sq
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (hω_ne : ∀ j : ℕ, ω j ≠ 0) (hinv_sq : HasSummableInvFreqSq ω)
    (lam : ℝ) (i : ℕ) :
    Summable (fun j : ℕ ↦ (1 / (ω j) ^ 2) *
      (∑ s : Fin r, ∑ p : Fin r,
        γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) ^ 2) := by
  let K : ℕ → ℝ := fun j ↦
    ∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i
  have hK_sq : Summable (fun j : ℕ ↦ (K j) ^ 2) := by
    have hbd (j : ℕ) : (K j) ^ 2 ≤
        ((Finset.univ : Finset (Fin r × Fin r)).card : ℝ) *
          ∑ p : Fin r × Fin r,
            (γ p.1 * (resolventMatrixM ω c γ lam)⁻¹ p.1 p.2 * c p.1 j * c p.2 i) ^ 2 := by
      have hrew : K j = ∑ p : Fin r × Fin r,
          (γ p.1 * (resolventMatrixM ω c γ lam)⁻¹ p.1 p.2 * c p.1 j * c p.2 i) * 1 := by
        simp only [K, mul_one, Fintype.sum_prod_type]
      rw [hrew]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin r))
        (fun p : Fin r × Fin r ↦
          γ p.1 * (resolventMatrixM ω c γ lam)⁻¹ p.1 p.2 * c p.1 j * c p.2 i)
        (fun _ ↦ (1 : ℝ))
      refine hcs.trans_eq ?_
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [mul_comm]
    have hsum_prod : Summable (fun j : ℕ ↦
        ∑ p : Fin r × Fin r,
          (γ p.1 * (resolventMatrixM ω c γ lam)⁻¹ p.1 p.2 * c p.1 j * c p.2 i) ^ 2) :=
      summable_sum fun p _ ↦ by
        have heq : (fun j : ℕ ↦
            (γ p.1 * (resolventMatrixM ω c γ lam)⁻¹ p.1 p.2 * c p.1 j * c p.2 i) ^ 2) =
            fun j : ℕ ↦
              (γ p.1 * (resolventMatrixM ω c γ lam)⁻¹ p.1 p.2 * c p.2 i) ^ 2 *
                (c p.1 j) ^ 2 := by
          ext j; ring
        rw [heq]; exact (hc p.1).mul_left _
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hbd (hsum_prod.mul_left _)
  obtain ⟨B, _, hB⟩ := summable_inv_freq_sq_bdd ω hω_ne hinv_sq
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun j ↦ mul_le_mul_of_nonneg_right (hB j) (sq_nonneg _)) (hK_sq.mul_left B)

private theorem norm_sq_errorResolventOp_inl_le
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (hω_ne : ∀ j : ℕ, ω j ≠ 0) (hinv_sq : HasSummableInvFreqSq ω)
    {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    ‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis (Sum.inl i))‖ ^ 2 ≤
      2 * ∑' j : ℕ, (1 / (ω j) ^ 2) * ((lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) *
        (∑ s : Fin r, ∑ p : Fin r,
          γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) ^ 2 +
        (if j = i then (1 : ℝ) else 0)) := by
  set eᵢ := stateSpaceHilbertBasis (Sum.inl i)
  let K : ℕ → ℝ := fun j ↦
    ∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i
  have hnorm : ‖errorResolventOp ω c γ hc lam hlam eᵢ‖ ^ 2 =
      ∑' j : ℕ, ((stateXi (errorResolventOp ω c γ hc lam hlam eᵢ) j) ^ 2 +
        (stateEta (errorResolventOp ω c γ hc lam hlam eᵢ) j) ^ 2) :=
    norm_stateSpace_sq_eq_tsum _
  have hterm_le (j : ℕ) :
      (stateXi (errorResolventOp ω c γ hc lam hlam eᵢ) j) ^ 2 +
          (stateEta (errorResolventOp ω c γ hc lam hlam eᵢ) j) ^ 2 ≤
        2 * ((1 / (ω j) ^ 2) * ((lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 +
          (if j = i then (1 : ℝ) else 0))) := by
    have hxi : stateXi (errorResolventOp ω c γ hc lam hlam eᵢ) j =
        resolventBlockR1 ω c γ lam j i := by
      rw [stateXi_errorResolventOp_eq_tsum_blocks ω c γ hc lam hlam eᵢ j, tsum_eq_single i]
      · simp [eᵢ, lp.single_apply]
      · intro m hm; simp [eᵢ, lp.single_apply, hm]
    have heta : stateEta (errorResolventOp ω c γ hc lam hlam eᵢ) j =
        resolventBlockR3 ω c γ lam j i := by
      rw [stateEta_errorResolventOp_eq_tsum_blocks ω c γ hc lam hlam eᵢ j, tsum_eq_single i]
      · simp [eᵢ, lp.single_apply]
      · intro m hm; simp [eᵢ, lp.single_apply, hm]
    rw [hxi, heta, resolventBlockR1_def, resolventBlockR3_def]
    have hden_j : 0 < lam ^ 2 + (ω j) ^ 2 := by positivity
    have hωj_sq : 0 < (ω j) ^ 2 := sq_pos_of_ne_zero (hω_ne j)
    have hfac_eq : (lam / (lam ^ 2 + (ω j) ^ 2) *
          (lam / (lam ^ 2 + (ω i) ^ 2) * K j - if j = i then 1 else 0)) ^ 2 +
        (-(ω j / (lam ^ 2 + (ω j) ^ 2)) *
          (lam / (lam ^ 2 + (ω i) ^ 2) * K j - if j = i then 1 else 0)) ^ 2 =
        (1 / (lam ^ 2 + (ω j) ^ 2)) *
          (lam / (lam ^ 2 + (ω i) ^ 2) * K j - if j = i then 1 else 0) ^ 2 := by
      field_simp [hden_j.ne']
    rw [hfac_eq]
    have hinv_le : 1 / (lam ^ 2 + (ω j) ^ 2) ≤ 1 / (ω j) ^ 2 :=
      one_div_le_one_div_of_le hωj_sq (le_add_of_nonneg_left (sq_nonneg _))
    have hsq_le : (lam / (lam ^ 2 + (ω i) ^ 2) * K j - if j = i then (1 : ℝ) else 0) ^ 2 ≤
        2 * ((lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 +
          (if j = i then (1 : ℝ) else 0)) := by
      have h2ab (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
        nlinarith [sq_nonneg (a + b)]
      have hite_sq : (if j = i then (1 : ℝ) else 0) ^ 2 = if j = i then (1 : ℝ) else 0 := by
        split_ifs <;> norm_num
      have hterm_sq : (lam / (lam ^ 2 + (ω i) ^ 2) * K j) ^ 2 =
          (lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 := by
        rw [mul_pow, div_pow]
      calc (lam / (lam ^ 2 + (ω i) ^ 2) * K j - if j = i then (1 : ℝ) else 0) ^ 2
          ≤ 2 * ((lam / (lam ^ 2 + (ω i) ^ 2) * K j) ^ 2 +
              (if j = i then (1 : ℝ) else 0) ^ 2) := h2ab _ _
        _ = 2 * ((lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 +
              (if j = i then (1 : ℝ) else 0)) := by rw [hterm_sq, hite_sq]
    have h1 := mul_le_mul hinv_le hsq_le (sq_nonneg _) (by positivity)
    linarith
  have hs_rhs : Summable (fun j : ℕ ↦
      2 * ((1 / (ω j) ^ 2) * ((lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 +
        (if j = i then (1 : ℝ) else 0)))) := by
    have hdom_K := summable_weighted_K_sq ω c γ hc hω_ne hinv_sq lam i
    have hite : Summable (fun j : ℕ ↦ (1 / (ω j) ^ 2) * (if j = i then (1 : ℝ) else 0)) :=
      summable_of_ne_finset_zero (s := {i}) fun j hj ↦ by
        simp only [Finset.mem_singleton] at hj; simp [hj]
    have hrew : (fun j : ℕ ↦
        2 * ((1 / (ω j) ^ 2) * ((lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 +
          (if j = i then (1 : ℝ) else 0)))) =
        fun j : ℕ ↦
          (2 * (lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2)) * ((1 / (ω j) ^ 2) * (K j) ^ 2) +
            2 * ((1 / (ω j) ^ 2) * (if j = i then (1 : ℝ) else 0)) := by
      ext j; ring
    rw [hrew]
    exact (hdom_K.mul_left _).add (hite.mul_left 2)
  have hs_lhs : Summable (fun j : ℕ ↦
      (stateXi (errorResolventOp ω c γ hc lam hlam eᵢ) j) ^ 2 +
        (stateEta (errorResolventOp ω c γ hc lam hlam eᵢ) j) ^ 2) :=
    (summable_sq_seqL2 _).add (summable_sq_seqL2 _)
  rw [hnorm, ← tsum_mul_left]
  exact hs_lhs.tsum_le_tsum hterm_le hs_rhs

private theorem norm_sq_errorResolventOp_inr_le
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (hω_ne : ∀ j : ℕ, ω j ≠ 0) (hinv_sq : HasSummableInvFreqSq ω)
    {lam : ℝ} (hlam : 0 < lam) (i : ℕ) :
    ‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis (Sum.inr i))‖ ^ 2 ≤
      2 * ∑' j : ℕ, (1 / (ω j) ^ 2) * (((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) *
        (∑ s : Fin r, ∑ p : Fin r,
          γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) ^ 2 +
        (if j = i then (1 : ℝ) else 0)) := by
  set eᵢ := stateSpaceHilbertBasis (Sum.inr i)
  let K : ℕ → ℝ := fun j ↦
    ∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i
  have hnorm : ‖errorResolventOp ω c γ hc lam hlam eᵢ‖ ^ 2 =
      ∑' j : ℕ, ((stateXi (errorResolventOp ω c γ hc lam hlam eᵢ) j) ^ 2 +
        (stateEta (errorResolventOp ω c γ hc lam hlam eᵢ) j) ^ 2) :=
    norm_stateSpace_sq_eq_tsum _
  have hterm_le (j : ℕ) :
      (stateXi (errorResolventOp ω c γ hc lam hlam eᵢ) j) ^ 2 +
          (stateEta (errorResolventOp ω c γ hc lam hlam eᵢ) j) ^ 2 ≤
        2 * ((1 / (ω j) ^ 2) * (((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 +
          (if j = i then (1 : ℝ) else 0))) := by
    have hxi : stateXi (errorResolventOp ω c γ hc lam hlam eᵢ) j =
        resolventBlockR2 ω c γ lam j i := by
      rw [stateXi_errorResolventOp_eq_tsum_blocks ω c γ hc lam hlam eᵢ j, tsum_eq_single i]
      · simp [eᵢ, lp.single_apply]
      · intro m hm; simp [eᵢ, lp.single_apply, hm]
    have heta : stateEta (errorResolventOp ω c γ hc lam hlam eᵢ) j =
        resolventBlockR4 ω c γ lam j i := by
      rw [stateEta_errorResolventOp_eq_tsum_blocks ω c γ hc lam hlam eᵢ j, tsum_eq_single i]
      · simp [eᵢ, lp.single_apply]
      · intro m hm; simp [eᵢ, lp.single_apply, hm]
    rw [hxi, heta, resolventBlockR2_def, resolventBlockR4_def]
    have hden_j : 0 < lam ^ 2 + (ω j) ^ 2 := by positivity
    have hωj_sq : 0 < (ω j) ^ 2 := sq_pos_of_ne_zero (hω_ne j)
    have hfac_eq :
        (1 / (lam ^ 2 + (ω j) ^ 2) *
          (lam * ω i / (lam ^ 2 + (ω i) ^ 2) * K j - ω j * if j = i then 1 else 0)) ^ 2 +
        (-(1 / (lam ^ 2 + (ω j) ^ 2)) *
          (ω j * ω i / (lam ^ 2 + (ω i) ^ 2) * K j +
            lam * if j = i then 1 else 0)) ^ 2 =
        (1 / (lam ^ 2 + (ω j) ^ 2)) *
          ((ω i / (lam ^ 2 + (ω i) ^ 2) * K j) ^ 2 +
            (if j = i then (1 : ℝ) else 0) ^ 2) := by
      split_ifs with hij
      · subst hij; field_simp [hden_j.ne']; ring
      · field_simp [hden_j.ne']; ring
    rw [hfac_eq]
    have hinv_le : 1 / (lam ^ 2 + (ω j) ^ 2) ≤ 1 / (ω j) ^ 2 :=
      one_div_le_one_div_of_le hωj_sq (le_add_of_nonneg_left (sq_nonneg _))
    have hite_sq : (if j = i then (1 : ℝ) else 0) ^ 2 = if j = i then (1 : ℝ) else 0 := by
      split_ifs <;> norm_num
    have hterm_sq : (ω i / (lam ^ 2 + (ω i) ^ 2) * K j) ^ 2 =
        ((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 := by
      rw [mul_pow, div_pow]
    have hsq_eq : (ω i / (lam ^ 2 + (ω i) ^ 2) * K j) ^ 2 +
        (if j = i then (1 : ℝ) else 0) ^ 2 =
        ((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 +
          (if j = i then (1 : ℝ) else 0) := by
      rw [hterm_sq, hite_sq]
    rw [hsq_eq]
    have hite_nn : 0 ≤ (if j = i then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hrhs_nn : 0 ≤ ((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 +
        (if j = i then (1 : ℝ) else 0) :=
      add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hite_nn
    have h1 := mul_le_mul_of_nonneg_right hinv_le hrhs_nn
    have h2 : (1 / (ω j) ^ 2) * (((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 +
          (if j = i then (1 : ℝ) else 0)) ≤
        2 * ((1 / (ω j) ^ 2) * (((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 +
          (if j = i then (1 : ℝ) else 0))) := by
      have hnn : 0 ≤ (1 / (ω j) ^ 2) * (((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 +
          (if j = i then (1 : ℝ) else 0)) :=
        mul_nonneg (by positivity) hrhs_nn
      linarith
    exact h1.trans h2
  have hs_rhs : Summable (fun j : ℕ ↦
      2 * ((1 / (ω j) ^ 2) * (((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 +
        (if j = i then (1 : ℝ) else 0)))) := by
    have hdom_K := summable_weighted_K_sq ω c γ hc hω_ne hinv_sq lam i
    have hite : Summable (fun j : ℕ ↦ (1 / (ω j) ^ 2) * (if j = i then (1 : ℝ) else 0)) :=
      summable_of_ne_finset_zero (s := {i}) fun j hj ↦ by
        simp only [Finset.mem_singleton] at hj; simp [hj]
    have hrew : (fun j : ℕ ↦
        2 * ((1 / (ω j) ^ 2) * (((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j) ^ 2 +
          (if j = i then (1 : ℝ) else 0)))) =
        fun j : ℕ ↦
          (2 * ((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2)) * ((1 / (ω j) ^ 2) * (K j) ^ 2) +
            2 * ((1 / (ω j) ^ 2) * (if j = i then (1 : ℝ) else 0)) := by
      ext j; ring
    rw [hrew]
    exact (hdom_K.mul_left _).add (hite.mul_left 2)
  have hs_lhs : Summable (fun j : ℕ ↦
      (stateXi (errorResolventOp ω c γ hc lam hlam eᵢ) j) ^ 2 +
        (stateEta (errorResolventOp ω c γ hc lam hlam eᵢ) j) ^ 2) :=
    (summable_sq_seqL2 _).add (summable_sq_seqL2 _)
  rw [hnorm, ← tsum_mul_left]
  exact hs_lhs.tsum_le_tsum hterm_le hs_rhs

/-- Repaired finite Hilbert–Schmidt norm-squared estimate (where the printed `1 / ω_i²` stood
outside the `+ 2` term): under Assumption 2 (`∑ 1/ω_j² < ∞`) and `∀ j, ω_j ≠ 0`, `Res(Â)` has
finite Hilbert–Schmidt energy bounded explicitly by the double sum of
`(1 / ω_j²) * (|K_{ji}|² / (λ² + ω_i²) + 2 δ_{ji})`. -/
theorem hilbertSchmidtNorm_sq_errorResolventOp_le
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (hω_ne : ∀ j : ℕ, ω j ≠ 0) (hinv_sq : HasSummableInvFreqSq ω)
    {lam : ℝ} (hlam : 0 < lam) :
    (errorResolventOp ω c γ hc lam hlam).hilbertSchmidtEnergy stateSpaceHilbertBasis ≠ ∞ ∧
      (errorResolventOp ω c γ hc lam hlam).hilbertSchmidtNorm ^ 2 ≤
        2 * ∑' j : ℕ, (1 / (ω j) ^ 2) *
          ((∑' i : ℕ, (1 / (lam ^ 2 + (ω i) ^ 2)) *
            (∑ s : Fin r, ∑ p : Fin r,
              γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) ^ 2) + 2) := by
  let K : ℕ → ℕ → ℝ := fun j i ↦
    ∑ s : Fin r, ∑ p : Fin r, γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i
  let F : ℕ × ℕ → ℝ := fun p ↦
    (1 / (ω p.1) ^ 2) * (1 / (lam ^ 2 + (ω p.2) ^ 2)) * (K p.1 p.2) ^ 2
  have hK_bd (j i : ℕ) : (K j i) ^ 2 ≤
      ((Finset.univ : Finset (Fin r × Fin r)).card : ℝ) *
        ∑ q : Fin r × Fin r,
          (γ q.1 * (resolventMatrixM ω c γ lam)⁻¹ q.1 q.2) ^ 2 *
            ((c q.1 j) ^ 2 * (c q.2 i) ^ 2) := by
    have hrew : K j i = ∑ q : Fin r × Fin r,
        (γ q.1 * (resolventMatrixM ω c γ lam)⁻¹ q.1 q.2 * c q.1 j * c q.2 i) * 1 := by
      simp only [K, mul_one, Fintype.sum_prod_type]
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin r))
      (fun q : Fin r × Fin r ↦
        γ q.1 * (resolventMatrixM ω c γ lam)⁻¹ q.1 q.2 * c q.1 j * c q.2 i)
      (fun _ ↦ (1 : ℝ))
    refine hcs.trans_eq ?_
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  obtain ⟨B, _, hB⟩ := summable_inv_freq_sq_bdd ω hω_ne hinv_sq
  have hF_summ : Summable F := by
    let Cq : Fin r × Fin r → ℝ := fun q ↦
      ((Finset.univ : Finset (Fin r × Fin r)).card : ℝ) *
        (B * (1 / lam ^ 2)) * (γ q.1 * (resolventMatrixM ω c γ lam)⁻¹ q.1 q.2) ^ 2
    have hdom_q (q : Fin r × Fin r) :
        Summable (fun p : ℕ × ℕ ↦ Cq q * ((c q.1 p.1) ^ 2 * (c q.2 p.2) ^ 2)) :=
      (((hc q.1).mul_of_nonneg (hc q.2) (fun _ ↦ sq_nonneg _)
        (fun _ ↦ sq_nonneg _))).mul_left _
    have hdom : Summable (fun p : ℕ × ℕ ↦
        ∑ q : Fin r × Fin r, Cq q * ((c q.1 p.1) ^ 2 * (c q.2 p.2) ^ 2)) :=
      summable_sum fun q _ ↦ hdom_q q
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hdom
    have hden_i : 1 / (lam ^ 2 + (ω p.2) ^ 2) ≤ 1 / lam ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hlam) (le_add_of_nonneg_right (sq_nonneg _))
    have hprod_bd : (1 / (ω p.1) ^ 2) * (1 / (lam ^ 2 + (ω p.2) ^ 2)) ≤ B * (1 / lam ^ 2) :=
      mul_le_mul (hB p.1) hden_i (by positivity) (by positivity)
    calc F p ≤ (B * (1 / lam ^ 2)) * (K p.1 p.2) ^ 2 := by
          dsimp only [F]
          exact mul_le_mul_of_nonneg_right hprod_bd (sq_nonneg _)
      _ ≤ (B * (1 / lam ^ 2)) * (((Finset.univ : Finset (Fin r × Fin r)).card : ℝ) *
            ∑ q : Fin r × Fin r,
              (γ q.1 * (resolventMatrixM ω c γ lam)⁻¹ q.1 q.2) ^ 2 *
                ((c q.1 p.1) ^ 2 * (c q.2 p.2) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hK_bd p.1 p.2) (by positivity)
      _ = ∑ q : Fin r × Fin r, Cq q * ((c q.1 p.1) ^ 2 * (c q.2 p.2) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          dsimp only [Cq]; ring
  have hF_row (j : ℕ) : Summable (fun i : ℕ ↦ F (j, i)) :=
    hF_summ.prod_factor j
  have hF_col (i : ℕ) : Summable (fun j : ℕ ↦ F (j, i)) :=
    hF_summ.prod_symm.prod_factor i
  have hF_row_outer : Summable (fun j : ℕ ↦ ∑' i : ℕ, F (j, i)) :=
    hF_summ.prod
  have hF_col_outer : Summable (fun i : ℕ ↦ ∑' j : ℕ, F (j, i)) :=
    hF_summ.prod_symm.prod
  let g_inl (i : ℕ) : ℝ :=
    2 * ∑' j : ℕ, (1 / (ω j) ^ 2) * ((lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j i) ^ 2 +
      (if j = i then (1 : ℝ) else 0))
  let g_inr (i : ℕ) : ℝ :=
    2 * ∑' j : ℕ, (1 / (ω j) ^ 2) * (((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j i) ^ 2 +
      (if j = i then (1 : ℝ) else 0))
  have hsum_in_sum (i : ℕ) :
      g_inl i + g_inr i = 2 * ((∑' j : ℕ, F (j, i)) + 2 * (1 / (ω i) ^ 2)) := by
    have hite : Summable (fun j : ℕ ↦ (1 / (ω j) ^ 2) * (if j = i then (1 : ℝ) else 0)) :=
      summable_of_ne_finset_zero (s := {i}) fun j hj ↦ by
        simp only [Finset.mem_singleton] at hj; simp [hj]
    have hite_tsum : (∑' j : ℕ, (1 / (ω j) ^ 2) * (if j = i then (1 : ℝ) else 0)) =
        1 / (ω i) ^ 2 := by
      rw [tsum_eq_single i fun j hj ↦ by split_ifs <;> simp_all]
      simp
    have hsplit1 : (∑' j : ℕ, (1 / (ω j) ^ 2) *
          ((lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j i) ^ 2 +
            (if j = i then (1 : ℝ) else 0))) =
        (lam ^ 2 / (lam ^ 2 + (ω i) ^ 2)) * (∑' j : ℕ, F (j, i)) + 1 / (ω i) ^ 2 := by
      have hrew (j : ℕ) :
          (1 / (ω j) ^ 2) * ((lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j i) ^ 2 +
            (if j = i then (1 : ℝ) else 0)) =
          (lam ^ 2 / (lam ^ 2 + (ω i) ^ 2)) * F (j, i) +
            (1 / (ω j) ^ 2) * (if j = i then (1 : ℝ) else 0) := by
        dsimp only [F]
        have hden : lam ^ 2 + (ω i) ^ 2 ≠ 0 := by positivity
        field_simp [hden]
      rw [tsum_congr hrew, ((hF_col i).mul_left _).tsum_add hite, tsum_mul_left, hite_tsum]
    have hsplit2 : (∑' j : ℕ, (1 / (ω j) ^ 2) *
          (((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j i) ^ 2 +
            (if j = i then (1 : ℝ) else 0))) =
        ((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2)) * (∑' j : ℕ, F (j, i)) + 1 / (ω i) ^ 2 := by
      have hrew (j : ℕ) :
          (1 / (ω j) ^ 2) * (((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) ^ 2) * (K j i) ^ 2 +
            (if j = i then (1 : ℝ) else 0)) =
          ((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2)) * F (j, i) +
            (1 / (ω j) ^ 2) * (if j = i then (1 : ℝ) else 0) := by
        dsimp only [F]
        have hden : lam ^ 2 + (ω i) ^ 2 ≠ 0 := by positivity
        field_simp [hden]
      rw [tsum_congr hrew, ((hF_col i).mul_left _).tsum_add hite, tsum_mul_left, hite_tsum]
    dsimp only [g_inl, g_inr]
    rw [hsplit1, hsplit2]
    have hden_pos : lam ^ 2 + (ω i) ^ 2 ≠ 0 := by positivity
    have hsum_num : lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) + (ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) = 1 := by
      field_simp [hden_pos]
    calc 2 * (lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) * ∑' j : ℕ, F (j, i) + 1 / (ω i) ^ 2) +
          2 * ((ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2) * ∑' j : ℕ, F (j, i) + 1 / (ω i) ^ 2)
        = 2 * ((lam ^ 2 / (lam ^ 2 + (ω i) ^ 2) + (ω i) ^ 2 / (lam ^ 2 + (ω i) ^ 2)) *
            (∑' j : ℕ, F (j, i)) + 2 * (1 / (ω i) ^ 2)) := by ring
      _ = 2 * ((∑' j : ℕ, F (j, i)) + 2 * (1 / (ω i) ^ 2)) := by rw [hsum_num, one_mul]
  have hs_inl : Summable (fun i : ℕ ↦
      ‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis (Sum.inl i))‖ ^ 2) := by
    have hdom_inl : Summable g_inl := by
      have hbd (i : ℕ) : g_inl i ≤ 2 * ((∑' j : ℕ, F (j, i)) + 2 * (1 / (ω i) ^ 2)) := by
        have hnn : 0 ≤ g_inr i := by
          dsimp only [g_inr]
          exact mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity)
        linarith [hsum_in_sum i]
      exact Summable.of_nonneg_of_le
        (fun i ↦ mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity))
        hbd ((hF_col_outer.add (hinv_sq.mul_left 2)).mul_left 2)
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (norm_sq_errorResolventOp_inl_le ω c γ hc hω_ne hinv_sq hlam) hdom_inl
  have hs_inr : Summable (fun i : ℕ ↦
      ‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis (Sum.inr i))‖ ^ 2) := by
    have hdom_inr : Summable g_inr := by
      have hbd (i : ℕ) : g_inr i ≤ 2 * ((∑' j : ℕ, F (j, i)) + 2 * (1 / (ω i) ^ 2)) := by
        have hnn : 0 ≤ g_inl i := by
          dsimp only [g_inl]
          exact mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity)
        linarith [hsum_in_sum i]
      exact Summable.of_nonneg_of_le
        (fun i ↦ mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity))
        hbd ((hF_col_outer.add (hinv_sq.mul_left 2)).mul_left 2)
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (norm_sq_errorResolventOp_inr_le ω c γ hc hω_ne hinv_sq hlam) hdom_inr
  have hs_tot : Summable (fun a : ℕ ⊕ ℕ ↦
      ‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis a)‖ ^ 2) :=
    hs_inl.sum _ hs_inr
  have hfin_energy :
      (errorResolventOp ω c γ hc lam hlam).hilbertSchmidtEnergy stateSpaceHilbertBasis ≠ ∞ := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hrew : (fun a : ℕ ⊕ ℕ ↦
          ‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis a)‖ₑ ^ 2) =
        fun a ↦ ENNReal.ofReal
          (‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis a)‖ ^ 2) := by
      ext a
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hrew]
    exact hs_tot.tsum_ofReal_ne_top
  refine ⟨hfin_energy, ?_⟩
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ stateSpaceHilbertBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hrew : (fun a : ℕ ⊕ ℕ ↦
        ‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis a)‖ₑ ^ 2) =
      fun a ↦ ENNReal.ofReal
        (‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis a)‖ ^ 2) := by
    ext a; rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hsplit_sum :
      (∑' a : ℕ ⊕ ℕ, ‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis a)‖ ^ 2) =
        (∑' i : ℕ, ‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis (Sum.inl i))‖ ^ 2) +
          (∑' i : ℕ,
            ‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis (Sum.inr i))‖ ^ 2) :=
    hs_inl.tsum_sum hs_inr
  rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs_tot,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _), hsplit_sum]
  have h1 := hs_inl.tsum_le_tsum
    (norm_sq_errorResolventOp_inl_le ω c γ hc hω_ne hinv_sq hlam)
    (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity))
      (fun i ↦ by
        have hnn : 0 ≤ g_inr i := mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity)
        have := hsum_in_sum i; linarith)
      ((hF_col_outer.add (hinv_sq.mul_left 2)).mul_left 2))
  have h2 := hs_inr.tsum_le_tsum
    (norm_sq_errorResolventOp_inr_le ω c γ hc hω_ne hinv_sq hlam)
    (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity))
      (fun i ↦ by
        have hnn : 0 ≤ g_inl i := mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity)
        have := hsum_in_sum i; linarith)
      ((hF_col_outer.add (hinv_sq.mul_left 2)).mul_left 2))
  have hs_g_inl : Summable g_inl := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity))
      (fun i ↦ ?_) ((hF_col_outer.add (hinv_sq.mul_left 2)).mul_left 2)
    have hnn : 0 ≤ g_inr i := mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity)
    linarith [hsum_in_sum i]
  have hs_g_inr : Summable g_inr := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity))
      (fun i ↦ ?_) ((hF_col_outer.add (hinv_sq.mul_left 2)).mul_left 2)
    have hnn : 0 ≤ g_inl i := mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity)
    linarith [hsum_in_sum i]
  have hsum_add : (∑' i : ℕ, g_inl i) + ∑' i : ℕ, g_inr i =
      2 * ((∑' j : ℕ, ∑' i : ℕ, F (j, i)) + 2 * ∑' i : ℕ, 1 / (ω i) ^ 2) := by
    rw [← hs_g_inl.tsum_add hs_g_inr, tsum_congr hsum_in_sum, tsum_mul_left,
      hF_col_outer.tsum_add (hinv_sq.mul_left 2), tsum_mul_left]
    have hcomm : ∑' i : ℕ, ∑' j : ℕ, F (j, i) = ∑' j : ℕ, ∑' i : ℕ, F (j, i) := by
      have hp1 : ∑' j : ℕ, ∑' i : ℕ, F (j, i) = ∑' p : ℕ × ℕ, F p := hF_summ.tsum_prod.symm
      have hp2 : ∑' i : ℕ, ∑' j : ℕ, F (j, i) = ∑' p : ℕ × ℕ, F p.swap :=
        hF_summ.prod_symm.tsum_prod.symm
      rw [hp1, hp2]
      exact (Equiv.prodComm ℕ ℕ).tsum_eq F
    rw [hcomm]
  have htarget :
      2 * ((∑' j : ℕ, ∑' i : ℕ, F (j, i)) + 2 * ∑' i : ℕ, 1 / (ω i) ^ 2) =
      2 * ∑' j : ℕ, (1 / (ω j) ^ 2) *
        ((∑' i : ℕ, (1 / (lam ^ 2 + (ω i) ^ 2)) * (K j i) ^ 2) + 2) := by
    have hrow_eq (j : ℕ) : (∑' i : ℕ, F (j, i)) =
        (1 / (ω j) ^ 2) * ∑' i : ℕ, (1 / (lam ^ 2 + (ω i) ^ 2)) * (K j i) ^ 2 := by
      rw [← tsum_mul_left]
      exact tsum_congr fun i ↦ by dsimp only [F]; ring
    have hs_inner (j : ℕ) :
        Summable (fun i : ℕ ↦ (1 / (lam ^ 2 + (ω i) ^ 2)) * (K j i) ^ 2) := by
      have heq : (fun i : ℕ ↦ (1 / (lam ^ 2 + (ω i) ^ 2)) * (K j i) ^ 2) =
          fun i ↦ (ω j) ^ 2 * F (j, i) := by
        ext i; dsimp only [F]; field_simp [hω_ne j]
      rw [heq]; exact (hF_row j).mul_left _
    have hsplit_j (j : ℕ) :
        (1 / (ω j) ^ 2) * ((∑' i : ℕ, (1 / (lam ^ 2 + (ω i) ^ 2)) * (K j i) ^ 2) + 2) =
        (∑' i : ℕ, F (j, i)) + 2 * (1 / (ω j) ^ 2) := by
      rw [mul_add, hrow_eq j]; ring
    rw [tsum_congr hsplit_j, hF_row_outer.tsum_add (hinv_sq.mul_left 2), tsum_mul_left]
  calc (∑' i : ℕ, ‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis (Sum.inl i))‖ ^ 2) +
        (∑' i : ℕ, ‖errorResolventOp ω c γ hc lam hlam (stateSpaceHilbertBasis (Sum.inr i))‖ ^ 2)
      ≤ (∑' i : ℕ, g_inl i) + ∑' i : ℕ, g_inr i := add_le_add h1 h2
    _ = 2 * ((∑' j : ℕ, ∑' i : ℕ, F (j, i)) + 2 * ∑' i : ℕ, 1 / (ω i) ^ 2) := hsum_add
    _ = 2 * ∑' j : ℕ, (1 / (ω j) ^ 2) *
          ((∑' i : ℕ, (1 / (lam ^ 2 + (ω i) ^ 2)) * (K j i) ^ 2) + 2) := htarget

/-- Erratum counterexample for the unguarded `+ 2` placement in `\label{erres_est}`:
in the printed double sum `∑_j ∑_i (1 / ω_j²) (… + 2)`, for any fixed `j` with `ω_j ≠ 0` the inner
series over `i` has constant lower bound `2 / ω_j² > 0` and diverges. -/
theorem not_summable_printed_erres_est_inner
    (hω_ne : ∀ j : ℕ, ω j ≠ 0) {lam : ℝ} (j : ℕ) :
    ¬ Summable (fun i : ℕ ↦ (1 / (ω j) ^ 2) * ((1 / (lam ^ 2 + (ω i) ^ 2)) *
      (∑ s : Fin r, ∑ p : Fin r,
        γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) ^ 2 + 2)) := by
  intro hsum
  have ht : Tendsto (fun i : ℕ ↦ (1 / (ω j) ^ 2) * ((1 / (lam ^ 2 + (ω i) ^ 2)) *
      (∑ s : Fin r, ∑ p : Fin r,
        γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p i) ^ 2 + 2)) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hsum.tendsto_cofinite_zero
  have hpos : 0 < 2 / (ω j) ^ 2 := div_pos zero_lt_two (sq_pos_of_ne_zero (hω_ne j))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (1 / (ω j) ^ 2)
    (one_div_pos.mpr (sq_pos_of_ne_zero (hω_ne j)))
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hlt
  have hge : 2 / (ω j) ^ 2 ≤ (1 / (ω j) ^ 2) * ((1 / (lam ^ 2 + (ω N) ^ 2)) *
      (∑ s : Fin r, ∑ p : Fin r,
        γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p N) ^ 2 + 2) := by
    have hnn : 0 ≤ (1 / (lam ^ 2 + (ω N) ^ 2)) *
        (∑ s : Fin r, ∑ p : Fin r,
          γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p N) ^ 2 := by positivity
    calc 2 / (ω j) ^ 2 = (1 / (ω j) ^ 2) * (0 + 2) := by ring
      _ ≤ (1 / (ω j) ^ 2) * ((1 / (lam ^ 2 + (ω N) ^ 2)) *
            (∑ s : Fin r, ∑ p : Fin r,
              γ s * (resolventMatrixM ω c γ lam)⁻¹ s p * c s j * c p N) ^ 2 + 2) :=
          mul_le_mul_of_nonneg_left (add_le_add_left hnn 2) (by positivity)
  have habs := le_trans hge (le_abs_self _)
  have hle_half : 1 / (ω j) ^ 2 < 2 / (ω j) ^ 2 := by
    have hωpos : 0 < 1 / (ω j) ^ 2 := one_div_pos.mpr (sq_pos_of_ne_zero (hω_ne j))
    linarith [show 2 / (ω j) ^ 2 = 2 * (1 / (ω j) ^ 2) by ring]
  linarith

/-- Under Assumption 2 and `∀ j, ω_j ≠ 0`, `Res(Â) = (Â - λ I)⁻¹` is a compact operator on
`StateSpace` for every `λ > 0`. -/
theorem isCompactOperator_errorResolventOp
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (hω_ne : ∀ j : ℕ, ω j ≠ 0) (hinv_sq : HasSummableInvFreqSq ω)
    {lam : ℝ} (hlam : 0 < lam) :
    IsCompactOperator (errorResolventOp ω c γ hc lam hlam) :=
  ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    (hilbertSchmidtNorm_sq_errorResolventOp_le ω c γ hc hω_ne hinv_sq hlam).1

end HilbertSchmidtErrorResolvent

/-! ### 2. Dafermos–Slemrod Precompactness Theorem and Lemma 2 -/

section DafermosSlemrodSection

/-- **Dafermos–Slemrod trajectory precompactness**: if a strongly continuous contraction semigroup
`S` on a Banach space `X` has compact resolvent `(λ I - A)⁻¹` at some `λ > 0` (witnessed here as
bounded right-inverse operator `R : X →L[ℝ] X` satisfying `R ((A - λ I) x) = x` on `D(A)` and
`(A - λ I) (R y) = y` on `X`), then every forward orbit `{S(t) e₀ | t ≥ 0}` has compact closure. -/
theorem isCompact_closure_orbit_of_compact_resolvent
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : TauCeti.Semigroups.ContractionSemigroup X) {lam : ℝ} (_hlam : 0 < lam)
    (R : X →L[ℝ] X) (hR_comp : IsCompactOperator R)
    (hR_left : ∀ x : S.toStronglyContinuousSemigroup.domain,
      R (S.toStronglyContinuousSemigroup.generator
          ⟨(x : X), by rw [S.toStronglyContinuousSemigroup.generator_domain]; exact x.2⟩ -
          lam • (x : X)) = (x : X))
    (e₀ : X) :
    IsCompact (closure (Set.image (fun t : ℝ ↦ S.toStronglyContinuousSemigroup.realOperator t e₀)
      (Set.Ici 0))) := by
  let T := S.toStronglyContinuousSemigroup
  let orb : Set X := Set.image (fun t : ℝ ↦ T.realOperator t e₀) (Set.Ici 0)
  have h_res_closed_ball_approx :
      ∀ {z : X}, z ∈ T.domain → ∀ {ε : ℝ}, 0 < ε →
        ∃ K : Set X, IsCompact K ∧
          Set.image (fun t : ℝ ↦ T.realOperator t z) (Set.Ici 0) ⊆ K := by
    intro z hz ε _
    let w : X := T.generator ⟨z, by rw [T.generator_domain]; exact hz⟩ - lam • z
    have hcomm (t : ℝ) (_ht : 0 ≤ t) :
        T.realOperator t z = R (T.realOperator t w) := by
      have hz_t : T.realOperator t z ∈ T.domain := T.realOperator_mem_domain hz
      have hgen_t :
          T.generator ⟨T.realOperator t z, by rw [T.generator_domain]; exact hz_t⟩ =
            T.realOperator t (T.generator ⟨z, by rw [T.generator_domain]; exact hz⟩) :=
        T.realOperator_generator_map ⟨z, hz⟩
      have hsub : T.generator ⟨T.realOperator t z, by rw [T.generator_domain]; exact hz_t⟩ -
          lam • T.realOperator t z = T.realOperator t w := by
        rw [hgen_t]
        dsimp only [w]
        rw [map_sub, map_smul]
      rw [← hsub, hR_left ⟨T.realOperator t z, hz_t⟩]
    obtain ⟨K, hK_comp, hK_sub⟩ := hR_comp.image_closedBall_subset_compact ‖w‖
    refine ⟨K, hK_comp, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change T.realOperator t z ∈ K
    rw [hcomm t ht]
    refine hK_sub ⟨T.realOperator t w, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((T.realOperator t).le_opNorm w).trans
      (mul_le_of_le_one_left (norm_nonneg w) (S.contracting_real t))
  have h_orb_tb : TotallyBounded orb := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨z, hz_dom, hz_dist⟩ :=
      (Metric.mem_closure_iff.mp ((T.dense_domain) e₀) (ε / 2) (half_pos hε))
    obtain ⟨K, hK_comp, hK_sub⟩ := h_res_closed_ball_approx hz_dom (half_pos hε)
    obtain ⟨F, hF_fin, hF_cov⟩ :=
      Metric.totallyBounded_iff.mp hK_comp.totallyBounded (ε / 2) (half_pos hε)
    refine ⟨F, hF_fin, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hmemK : T.realOperator t z ∈ K := hK_sub ⟨t, ht, rfl⟩
    obtain ⟨y, hyF, hy_ball⟩ := Set.mem_iUnion₂.mp (hF_cov hmemK)
    refine Set.mem_iUnion₂.mpr ⟨y, hyF, ?_⟩
    rw [Metric.mem_ball] at hy_ball ⊢
    have h_diff : dist (T.realOperator t e₀) (T.realOperator t z) < ε / 2 := by
      rw [dist_eq_norm, ← map_sub]
      calc ‖T.realOperator t (e₀ - z)‖ ≤ ‖T.realOperator t‖ * ‖e₀ - z‖ :=
            (T.realOperator t).le_opNorm _
        _ ≤ 1 * ‖e₀ - z‖ := mul_le_mul_of_nonneg_right (S.contracting_real t) (norm_nonneg _)
        _ = dist e₀ z := by rw [one_mul, dist_eq_norm]
        _ < ε / 2 := hz_dist
    exact (dist_triangle _ (T.realOperator t z) y).trans_lt (by linarith)
  exact h_orb_tb.closure.isCompact_of_isClosed isClosed_closure

/-- **Lemma 2**: under Assumption 2 (`∑ 1/ω_j² < ∞`) and `∀ j, ω_j ≠ 0`, every forward trajectory
of `errorSemigroup` has compact closure in `StateSpace` for arbitrary nonnegative gains
`γ_s ≥ 0`. -/
theorem isCompact_closure_errorSemigroup_orbit
    {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    (hγ : ∀ s : Fin r, 0 ≤ γ s) (hω_ne : ∀ j : ℕ, ω j ≠ 0) (hinv_sq : HasSummableInvFreqSq ω)
    (e₀ : StateSpace) :
    IsCompact (closure (Set.image (fun t : ℝ ↦
      (errorSemigroup ω c hc γ hγ).realOperator t e₀) (Set.Ici 0))) := by
  refine isCompact_closure_orbit_of_compact_resolvent
    (errorContractionSemigroup ω c hc γ hγ) one_pos
    (errorResolventOp ω c γ hc 1 one_pos)
    (isCompactOperator_errorResolventOp ω c γ hc hω_ne hinv_sq one_pos)
    (fun x ↦ ?_) e₀
  have hgen := errorContractionSemigroup_generator ω c hc γ hγ
  have hdom : (errorContractionSemigroup ω c hc γ hγ).toStronglyContinuousSemigroup.domain =
      (errorOperator ω c hc γ).domain := by
    rw [← (errorContractionSemigroup ω c hc γ hγ).toStronglyContinuousSemigroup.generator_domain,
      hgen]
  have hx' : (x : StateSpace) ∈ (errorOperator ω c hc γ).domain := hdom ▸ x.2
  have hval : (errorContractionSemigroup ω c hc γ hγ).toStronglyContinuousSemigroup.generator
        ⟨(x : StateSpace), by
          rw [(errorContractionSemigroup ω c hc γ hγ).toStronglyContinuousSemigroup
            |>.generator_domain]
          exact x.2⟩ =
      errorOperator ω c hc γ ⟨(x : StateSpace), hx'⟩ :=
    (LinearPMap.ext_iff.mp hgen).2 (x := (x : StateSpace)) (hg := hx')
  rw [hval]
  exact errorResolventOp_errorOperator_sub_smul ω c γ hc hγ one_pos ⟨(x : StateSpace), hx'⟩

/-- **Lemma 2** in mild-solution form: every mild solution `e` of `ė = Â e` with `e(0) = e₀`
has precompact range `{e(t) | t ≥ 0}` in `StateSpace`. -/
theorem isCompact_closure_errorMildSolution_orbit
    {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    (hγ : ∀ s : Fin r, 0 ≤ γ s) (hω_ne : ∀ j : ℕ, ω j ≠ 0) (hinv_sq : HasSummableInvFreqSq ω)
    {e₀ : StateSpace} {e : ℝ → StateSpace}
    (he : TauCeti.Semigroups.IsMildSolution (errorOperator ω c hc γ) e₀ e) :
    IsCompact (closure (e '' Set.Ici 0)) := by
  have he' : TauCeti.Semigroups.IsMildSolution (errorSemigroup ω c hc γ hγ).generator e₀ e := by
    rwa [errorSemigroup_generator]
  have himg : e '' Set.Ici 0 =
      (fun t : ℝ ↦ (errorSemigroup ω c hc γ hγ).realOperator t e₀) '' Set.Ici 0 := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (he'.eq_realOperator ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, he'.eq_realOperator ht⟩
  rw [himg]
  exact isCompact_closure_errorSemigroup_orbit ω c hc γ hγ hω_ne hinv_sq e₀

end DafermosSlemrodSection

/-! ### 3. Assumptions 3–4, LaSalle Invariance, and Asymptotic Stability (Theorem 1) -/

section AsymptoticStabilitySection

/-- **Assumption 3**: the largest invariant subset of `ker C` under
the unperturbed semigroup `e^{tA}` is `{0}`. -/
def HasTrivialInvariantSubspaceInKerC
    {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) : Prop :=
  ∀ e₀ : StateSpace,
    (∀ t : ℝ, 0 ≤ t →
      outputOperator c hc
        ((hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t e₀) = 0) →
    e₀ = 0

/-- **Assumption 4**: every mode `j : ℕ` has at least one nonvanishing
output coefficient `c_{sj} ≠ 0` (`s : Fin r`). -/
def HasNonzeroModalOutput {r : ℕ} (c : Fin r → ℕ → ℝ) : Prop :=
  ∀ j : ℕ, ∃ s : Fin r, c s j ≠ 0

theorem hasTrivialInvariantSubspaceInKerC_def
    {r : ℕ} (ω : ℕ → ℝ) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) :
    HasTrivialInvariantSubspaceInKerC ω c hc =
      (∀ e₀ : StateSpace,
        (∀ t : ℝ, 0 ≤ t →
          outputOperator c hc
            ((hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t e₀) = 0) →
        e₀ = 0) := rfl

@[simp, grind =] theorem hasTrivialInvariantSubspaceInKerC_iff
    {r : ℕ} {ω : ℕ → ℝ} {c : Fin r → ℕ → ℝ}
    {hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)} :
    HasTrivialInvariantSubspaceInKerC ω c hc ↔
      ∀ e₀ : StateSpace,
        (∀ t : ℝ, 0 ≤ t →
          outputOperator c hc
            ((hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t e₀) = 0) →
        e₀ = 0 := Iff.rfl

theorem hasNonzeroModalOutput_def {r : ℕ} (c : Fin r → ℕ → ℝ) :
    HasNonzeroModalOutput c = (∀ j : ℕ, ∃ s : Fin r, c s j ≠ 0) := rfl

@[simp, grind =] theorem hasNonzeroModalOutput_iff {r : ℕ} {c : Fin r → ℕ → ℝ} :
    HasNonzeroModalOutput c ↔ ∀ j : ℕ, ∃ s : Fin r, c s j ≠ 0 := Iff.rfl

/-- Equivalence of Assumptions 3 and 4 when the frequencies `ω` satisfy
`IsStrictlyIncreasingPositive ω`. -/
theorem hasTrivialInvariantSubspaceInKerC_iff_nonzeroModalOutput
    {r : ℕ} {ω : ℕ → ℝ} (hω : IsStrictlyIncreasingPositive ω) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) :
    HasTrivialInvariantSubspaceInKerC ω c hc ↔ HasNonzeroModalOutput c := by
  constructor
  · intro h3 j
    by_contra hzero
    push Not at hzero
    let e₀ : StateSpace := mkState (lp.single 2 j 1) 0
    have hout : ∀ t : ℝ, 0 ≤ t →
        outputOperator c hc
          ((hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t e₀) = 0 := by
      intro t ht
      ext s
      rw [outputOperator_apply, PiLp.zero_apply]
      have h0 : ∀ k : ℕ, c s k *
          stateXi ((hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t e₀) k =
          0 := fun k ↦ by
        rw [stateXi_hamiltonianSemigroup_realOperator ω ht]
        by_cases hk : k = j
        · subst hk; simp [hzero s]
        · simp [e₀, lp.single_apply, hk]
      simp_rw [h0, tsum_zero]
    have he0 : e₀ = 0 := h3 e₀ hout
    have hxi0 : stateXi e₀ j = 0 := by rw [he0, stateXi_zero, lp.coeFn_zero, Pi.zero_apply]
    simp [e₀, lp.single_apply] at hxi0
  · intro h4 e₀ hout
    have hvanish := eq_zero_of_lp_tsum_cos_sin_eq_zero hω.pos hω.strictMono.injective
      (rowVec c hc) (fun j ↦ by
        obtain ⟨s, hs⟩ := h4 j
        exact ⟨s, by simpa [rowVec_apply] using hs⟩)
      (stateXi e₀) (stateEta e₀) fun s t ht ↦ by
        have hst := congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v s) (hout t ht)
        rw [outputOperator_apply, PiLp.zero_apply] at hst
        refine Eq.trans (tsum_congr fun k ↦ ?_) hst
        rw [stateXi_hamiltonianSemigroup_realOperator ω ht, rowVec_apply]
    exact stateSpace_coord_ext
      (fun j ↦ by rw [hvanish.1, stateXi_zero, lp.coeFn_zero, Pi.zero_apply])
      (fun j ↦ by rw [hvanish.2, stateEta_zero, lp.coeFn_zero, Pi.zero_apply])

/-- The quadratic Lyapunov functional `V(e) = ‖e‖²` on `StateSpace`. -/
def lyapunovFunctional (e : StateSpace) : ℝ := ‖e‖ ^ 2

theorem lyapunovFunctional_def (e : StateSpace) : lyapunovFunctional e = ‖e‖ ^ 2 := rfl

@[simp, grind =] theorem lyapunovFunctional_apply (e : StateSpace) :
    lyapunovFunctional e = ‖e‖ ^ 2 := rfl

/-- Asymptotic stability of the zero equilibrium `0` for a strongly continuous semigroup `S` on a
normed space `X`: Lyapunov stability (`∀ ε > 0, ∃ δ > 0, ‖x‖ < δ → ∀ t ≥ 0, ‖S(t) x‖ < ε`)
and global attractivity (`∀ x, ‖S(t) x‖ → 0` as `t → +∞`). -/
def IsAsymptoticallyStableZero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ < δ →
    ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t x‖ < ε) ∧
  (∀ x : X, Tendsto (fun t : ℝ ↦ ‖S.realOperator t x‖) atTop (𝓝 0))

theorem isAsymptoticallyStableZero_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    IsAsymptoticallyStableZero S =
      ((∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ < δ →
        ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t x‖ < ε) ∧
      (∀ x : X, Tendsto (fun t : ℝ ↦ ‖S.realOperator t x‖) atTop (𝓝 0))) := rfl

@[simp, grind =] theorem isAsymptoticallyStableZero_iff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} :
    IsAsymptoticallyStableZero S ↔
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ < δ →
        ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t x‖ < ε) ∧
      (∀ x : X, Tendsto (fun t : ℝ ↦ ‖S.realOperator t x‖) atTop (𝓝 0)) := Iff.rfl

private theorem continuousSemigroup_of_stronglyContinuousSemigroup
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    PaperLib.Dynamics.Semigroup.IsContinuousSemigroup (fun t x ↦ S.realOperator t x) :=
  ⟨fun x ↦ S.realOperator_zero_apply x,
   fun _ _ ht hs x ↦ S.realOperator_add_apply _ _ ht hs x,
   fun t _ ↦ (S.realOperator t).continuous⟩

private theorem isStrictLyapunovFunction_errorSemigroup
    {r : ℕ} (ω : ℕ → ℝ) (hω : IsStrictlyIncreasingPositive ω) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)) (γ : Fin r → ℝ)
    (hγ : ∀ s : Fin r, 0 ≤ γ s) (hγ_pos : ∀ s : Fin r, 0 < γ s)
    (h4 : HasNonzeroModalOutput c) :
    Dynamics.Semigroup.IsStrictLyapunovFunction
      (fun t x ↦ (errorSemigroup ω c hc γ hγ).realOperator t x)
      Set.univ lyapunovFunctional := by
  refine ⟨(continuous_norm.pow 2).continuousOn, ?_, ?_⟩
  · intro x _ t ht
    simp only [lyapunovFunctional_apply]
    have hnorm := norm_errorSemigroup_anti ω c hc hγ x le_rfl ht
    rw [(errorSemigroup ω c hc γ hγ).realOperator_zero_apply] at hnorm
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  · intro x _ hconst
    rw [Dynamics.Semigroup.isStationaryPoint_iff]
    have hnorm_const : ∀ t : ℝ, 0 ≤ t →
        ‖(errorSemigroup ω c hc γ hγ).realOperator t x‖ = ‖x‖ := fun t ht ↦ by
      have hsq := hconst ht
      simp only [lyapunovFunctional_apply] at hsq
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hker : ∀ t : ℝ, 0 ≤ t →
        outputOperator c hc
          ((hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t x) = 0 :=
      fun t ht ↦ (errorSemigroup_eq_hamiltonianSemigroup_of_norm_eq
        ω c hc hγ hγ_pos hnorm_const ht).1
    have hx0 : x = 0 :=
      (hasTrivialInvariantSubspaceInKerC_iff_nonzeroModalOutput hω c hc).mpr h4 x hker
    intro t ht
    rw [hx0, map_zero]

/-- **Theorem 1**: under Assumptions 1–4 and positive gains `γ_s > 0`, the trivial equilibrium
`e = 0` of the observer error semigroup `errorSemigroup` is globally asymptotically stable in
`StateSpace`. -/
theorem isAsymptoticallyStableZero_errorSemigroup
    {r : ℕ} (ω : ℕ → ℝ) (hω : IsStrictlyIncreasingPositive ω)
    (hinv_sq : HasSummableInvFreqSq ω) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (h4 : HasNonzeroModalOutput c) (γ : Fin r → ℝ) (hγ_pos : ∀ s : Fin r, 0 < γ s) :
    IsAsymptoticallyStableZero (errorSemigroup ω c hc γ fun s ↦ (hγ_pos s).le) := by
  let hγ : ∀ s : Fin r, 0 ≤ γ s := fun s ↦ (hγ_pos s).le
  let S := errorSemigroup ω c hc γ hγ
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun x hx t ht ↦ ?_⟩, fun x ↦ ?_⟩
  · have hbd : ‖S.realOperator t x‖ ≤ ‖x‖ :=
      ((S.realOperator t).le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg x)
          (norm_errorSemigroup_realOperator_le_one ω c hc γ hγ t))
    exact hbd.trans_lt hx
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let orb : Set StateSpace := Set.image (fun t : ℝ ↦ S.realOperator t x) (Set.Ici 0)
    have hcomp : IsCompact (closure orb) :=
      isCompact_closure_errorSemigroup_orbit ω c hc γ hγ (hω.pos · |>.ne') hinv_sq x
    have hS_cont :
        PaperLib.Dynamics.Semigroup.IsContinuousSemigroup (fun t z ↦ S.realOperator t z) :=
      continuousSemigroup_of_stronglyContinuousSemigroup S
    have hΦ := isStrictLyapunovFunction_errorSemigroup ω hω c hc γ hγ hγ_pos h4
    have h_lasalle :=
      Dynamics.Semigroup.omegaLimit_singleton_subset_stationarySet_of_isStrictLyapunovFunction
        hS_cont isClosed_univ
        (PaperLib.Dynamics.Semigroup.isForwardInvariant_univ _) hΦ (Set.mem_univ x)
    have h_stat : ∀ a ∈ Dynamics.Semigroup.stationarySet (fun t z ↦ S.realOperator t z),
        a = 0 := by
      intro a ha
      rw [Dynamics.Semigroup.mem_stationarySet_iff, Dynamics.Semigroup.isStationaryPoint_iff] at ha
      have hnorm_eq : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t a‖ = ‖a‖ := fun t ht ↦ by
        rw [ha ht]
      have hker : ∀ t : ℝ, 0 ≤ t →
          outputOperator c hc
            ((hamiltonianSemigroup ω).toStronglyContinuousSemigroup.realOperator t a) = 0 :=
        fun t ht ↦ (errorSemigroup_eq_hamiltonianSemigroup_of_norm_eq
          ω c hc hγ hγ_pos hnorm_eq ht).1
      exact (hasTrivialInvariantSubspaceInKerC_iff_nonzeroModalOutput hω c hc).mpr h4 a hker
    by_contra hnot
    push Not at hnot
    have hmono : ∀ t : ℝ, 0 ≤ t → ε ≤ ‖S.realOperator t x‖ := by
      intro t ht
      obtain ⟨T, hTt, hTε⟩ := hnot t
      have hanti := norm_errorSemigroup_anti ω c hc hγ x ht hTt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hTε
      exact hTε.trans hanti
    let f : ℕ → StateSpace := fun n ↦ S.realOperator (n : ℝ) x
    have hf_mem : ∀ n : ℕ, f n ∈ closure orb := fun n ↦
      subset_closure ⟨(n : ℝ), Nat.cast_nonneg n, rfl⟩
    obtain ⟨a, ha_cl, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hf_mem
    have ha_om : a ∈ omegaLimit atTop (fun t z ↦ S.realOperator t z) {x} :=
      Dynamics.Semigroup.mem_omegaLimit_of_tendsto
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        (Eventually.of_forall fun _ ↦ Set.mem_singleton x)
        hφ_lim
    have ha0 : a = 0 := h_stat a (h_lasalle ha_om)
    rw [ha0] at hφ_lim
    have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖S.realOperator (φ n : ℝ) x‖) atTop (𝓝 0) := by
      have hcomp_norm := (continuous_norm.tendsto 0).comp hφ_lim
      simpa only [Function.comp_def, norm_zero] using hcomp_norm
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hnorm_lim) ε hε
    have hn' := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn'
    linarith [hmono (φ n : ℝ) (Nat.cast_nonneg _)]

/-- **Theorem 1** (Assumption 3 formulation): under Assumptions 1, 2, and 3 and positive gains
`γ_s > 0`, the trivial equilibrium `e = 0` of `errorSemigroup` is globally asymptotically stable in
`StateSpace`. -/
theorem isAsymptoticallyStableZero_errorSemigroup_of_kerC
    {r : ℕ} (ω : ℕ → ℝ) (hω : IsStrictlyIncreasingPositive ω)
    (hinv_sq : HasSummableInvFreqSq ω) (c : Fin r → ℕ → ℝ)
    (hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2))
    (h3 : HasTrivialInvariantSubspaceInKerC ω c hc) (γ : Fin r → ℝ)
    (hγ_pos : ∀ s : Fin r, 0 < γ s) :
    IsAsymptoticallyStableZero (errorSemigroup ω c hc γ fun s ↦ (hγ_pos s).le) :=
  isAsymptoticallyStableZero_errorSemigroup ω hω hinv_sq c hc
    ((hasTrivialInvariantSubspaceInKerC_iff_nonzeroModalOutput hω c hc).mp h3) γ hγ_pos

/-- Plant–observer error convergence: under Assumptions 1–4 and positive gains `γ_s > 0`, for any
mild solution `z` of the plant and mild solution `z̄` of the observer under the same input `u`, the
estimation error converges in norm: `‖z(t) - z̄(t)‖ → 0` as `t → +∞`. -/
theorem tendsto_plant_sub_observer_zero
    {k r : ℕ} {ω : ℕ → ℝ} (hω : IsStrictlyIncreasingPositive ω)
    (hinv_sq : HasSummableInvFreqSq ω) {b : ℕ → Fin (k + 1) → ℝ}
    {hb : ∀ i : Fin (k + 1), Summable (fun j : ℕ ↦ (b j i) ^ 2)}
    {c : Fin r → ℕ → ℝ} {hc : ∀ s : Fin r, Summable (fun j : ℕ ↦ (c s j) ^ 2)}
    (h4 : HasNonzeroModalOutput c) {γ : Fin r → ℝ} (hγ_pos : ∀ s : Fin r, 0 < γ s)
    {u : ℝ → EuclideanSpace ℝ (Fin (k + 1))} {z₀ zBar₀ : StateSpace} {z zBar : ℝ → StateSpace}
    (hz : IsPlantMildSolution ω b hb u z₀ z)
    (hzBar :
      IsObserverMildSolution ω b hb c hc γ u (fun t ↦ outputOperator c hc (z t)) zBar₀ zBar) :
    Tendsto (fun t : ℝ ↦ ‖z t - zBar t‖) atTop (𝓝 0) := by
  let hγ : ∀ s : Fin r, 0 ≤ γ s := fun s ↦ (hγ_pos s).le
  have hlim := (isAsymptoticallyStableZero_errorSemigroup ω hω hinv_sq c hc h4 γ hγ_pos).2
    (z₀ - zBar₀)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [plant_sub_observer_eq_errorSemigroup hγ hz hzBar ht]

end AsymptoticStabilitySection

end PrecompactnessSection

end Papers.arxiv_2211_01918
