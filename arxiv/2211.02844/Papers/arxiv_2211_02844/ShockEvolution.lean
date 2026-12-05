module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunter M. Schütz, "A reverse duality for
   the ASEP with open boundaries", arXiv:2211.02844 (v1), https://arxiv.org/abs/2211.02844, DOI:
   https://doi.org/10.1088/1751-8121/acda6a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02844.NShockDuality

/-!
# Single-Shock and `N`-Shock Time Evolution, Invariant Subspaces, and Witnesses

Exact semigroup evolution, stationary distributions, asymptotic convergence, finite-dimensional
Hamiltonian invariant subspaces, spectral modes, stationary-weight comparison, and joint
intended-domain witnesses (`arXiv:2211.02844v1`, Section 4, Remark l. 689, Remark ll. 1391–1395,
Theorems `\label{Theo:Evolution1shock}` and `\label{Theo:Nshockevolution}`).

## Main declarations

- **Single-shock evolution, invariant subspace, and spectral modes (`Theo:Evolution1shock`)**:
  `Papers.arxiv_2211_02844.shockInvDist1`,
  `Papers.arxiv_2211_02844.shockMeasureVec_one_evolution`,
  `Papers.arxiv_2211_02844.isProbDist_vecMul_exp_smul_shockMeasureVec1`,
  `Papers.arxiv_2211_02844.isProbDist_shockInvDist1`,
  `Papers.arxiv_2211_02844.vecMul_asepMatrix_shockInvDist1`,
  `Papers.arxiv_2211_02844.existsUnique_stationary_isProbDist_asepMatrix`,
  `Papers.arxiv_2211_02844.eq_shockInvDist1_of_stationary`,
  `Papers.arxiv_2211_02844.tendsto_vecMul_exp_smul_shockMeasureVec1`,
  `Papers.arxiv_2211_02844.shockInvDist1_eq_of_ne_one`,
  `Papers.arxiv_2211_02844.shockInvDist1_eq_one`,
  `Papers.arxiv_2211_02844.asepHamiltonian_mulVec_mem_span_oneShock`,
  `Papers.arxiv_2211_02844.exp_neg_smul_asepHamiltonian_mulVec_mem_span_oneShock`,
  `Papers.arxiv_2211_02844.asepHamiltonian_mulVec_shockMode`,
  `Papers.arxiv_2211_02844.linearIndependent_shockMeasureVec_one`,
  `Papers.arxiv_2211_02844.finrank_span_oneShock`, `Papers.arxiv_2211_02844.shockMode_ne_zero`.
- **`N`-shock evolution (`Theo:Nshockevolution`) and invariant subspaces (`l. 689`)**:
  `Papers.arxiv_2211_02844.shockInvDistN`,
  `Papers.arxiv_2211_02844.vecMul_exp_smul_shockMeasureVec`,
  `Papers.arxiv_2211_02844.isProbDist_vecMul_exp_smul_shockMeasureVec`,
  `Papers.arxiv_2211_02844.isProbDist_shockInvDistN`,
  `Papers.arxiv_2211_02844.vecMul_asepMatrix_shockInvDistN`,
  `Papers.arxiv_2211_02844.eq_shockInvDistN_of_stationary`,
  `Papers.arxiv_2211_02844.tendsto_vecMul_exp_smul_shockMeasureVec`,
  `Papers.arxiv_2211_02844.shockInvDistN_eq_current_ratio`,
  `Papers.arxiv_2211_02844.asepHamiltonian_mulVec_mem_span_nShock`,
  `Papers.arxiv_2211_02844.exp_neg_smul_asepHamiltonian_mulVec_mem_span_nShock`.
- **Stationary-weight comparison and joint intended-domain witnesses**:
  `Papers.arxiv_2211_02844.erratum_invmeasN_counterexample`,
  `Papers.arxiv_2211_02844.shockEvolution_witness_one_eq_one`,
  `Papers.arxiv_2211_02844.shockEvolution_witness_one_q_lt_one`,
  `Papers.arxiv_2211_02844.shockEvolution_witness_two_q_gt_one`,
  `Papers.arxiv_2211_02844.shockEvolution_witness_two_q_lt_one`,
  `Papers.arxiv_2211_02844.shockEvolution_witness_eq_len`.

## Source correspondence

`main.tex`:
- Remark `l. 689`: `Papers.arxiv_2211_02844.asepHamiltonian_mulVec_mem_span_oneShock`,
  `Papers.arxiv_2211_02844.exp_neg_smul_asepHamiltonian_mulVec_mem_span_oneShock`,
  `Papers.arxiv_2211_02844.linearIndependent_shockMeasureVec_one`,
  `Papers.arxiv_2211_02844.finrank_span_oneShock`,
  `Papers.arxiv_2211_02844.asepHamiltonian_mulVec_mem_span_nShock`,
  `Papers.arxiv_2211_02844.exp_neg_smul_asepHamiltonian_mulVec_mem_span_nShock`.
- `\label{Theo:Evolution1shock}` (ll. 1328–1362) & Remark (ll. 1391–1395):
  `Papers.arxiv_2211_02844.shockInvDist1`,
  `Papers.arxiv_2211_02844.shockMeasureVec_one_evolution`,
  `Papers.arxiv_2211_02844.tendsto_vecMul_exp_smul_shockMeasureVec1`,
  `Papers.arxiv_2211_02844.asepHamiltonian_mulVec_shockMode`,
  `Papers.arxiv_2211_02844.shockMode_ne_zero`.
- `\label{Theo:Nshockevolution}` (ll. 1428–1458): `Papers.arxiv_2211_02844.shockInvDistN`,
  `Papers.arxiv_2211_02844.vecMul_exp_smul_shockMeasureVec`,
  `Papers.arxiv_2211_02844.tendsto_vecMul_exp_smul_shockMeasureVec`,
  `Papers.arxiv_2211_02844.shockInvDistN_eq_current_ratio`.

## Formalization notes

**Stationary mixture weight in `\label{invmeasN}` (ll. 1457–1460, `N ≥ 2`)**: Source writes the
unnormalized invariant mixture as
`(j_N^{2 y_N} / j_1^{2 y_1}) ∑_y ∏_{i=1}^{N-1} j_i^{2(y_i - y_{i+1})} μ^y`, leaving `y_1, y_N`
unbound outside the sum, using `j_1` instead of `j_0 = j(ρ_0)`, and doubling all exponents by
`2`. Because `d_i^2 = j(ρ_i) / j(ρ_{i-1})`, the exact reversible weight telescopes to
`j(ρ_0)^{-y_1} (∏_{i=1}^{N-1} j(ρ_i)^{y_i - y_{i+1}}) j(ρ_N)^{y_N}`
(`Papers.arxiv_2211_02844.shockRevWeight_eq_current_ratio`,
`Papers.arxiv_2211_02844.shockInvDistN_eq_current_ratio`,
`Papers.arxiv_2211_02844.erratum_invmeasN_counterexample`; see
`Papers/arxiv_2211_02844/README.md` `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2211_02844

open Filter Finset Matrix ProbabilityTheory
open scoped Topology

/-! ### 1. Single-shock time evolution, ergodicity, invariant subspace, and spectral modes -/

section OneShockEvolutionAndSpectrum

/-- Single-shock stationary mixture distribution `∑ y, rwRevDist d1 L y • μ^y`. -/
noncomputable def shockInvDist1 (L : ℕ) (d1 ρ0 ρ1 ρStar : ℝ) : SpinConfig L → ℝ :=
  fun η ↦ ∑ y : Fin L, rwRevDist d1 L y *
    shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar] η

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockInvDist1`. -/
lemma shockInvDist1_def (L : ℕ) (d1 ρ0 ρ1 ρStar : ℝ) :
    shockInvDist1 L d1 ρ0 ρ1 ρStar = fun η ↦
      ∑ y : Fin L, rwRevDist d1 L y *
        shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar] η := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_02844.shockInvDist1`. -/
@[simp, grind =]
lemma shockInvDist1_apply (L : ℕ) (d1 ρ0 ρ1 ρStar : ℝ) (η : SpinConfig L) :
    shockInvDist1 L d1 ρ0 ρ1 ρStar η =
      ∑ y : Fin L, rwRevDist d1 L y *
        shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar] η := rfl

private lemma shockMeasureVec_one_intertwine {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ ρ1 : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hstab : IsShockStableStep r ℓ (leftDensity r ℓ α γ) ρ1)
    (hBM : InManifoldBM 1 1 r ℓ α β γ δ) :
    let ρ0 := leftDensity r ℓ α γ
    let ρStar := shockDensity1 α γ
    let dL := shockJumpLeft r ℓ ρ0 ρ1
    let dR := shockJumpRight r ℓ ρ0 ρ1
    rwShockMeasureMatrix L ρ0 ρ1 ρStar * asepMatrix hL r ℓ α β γ δ =
      rwMatrix dL dR L * rwShockMeasureMatrix L ρ0 ρ1 ρStar := by
  intro ρ0 ρStar dL dR
  have hRev := (reverseDual_oneShock_iff hL (ρ1 := ρ1) hr hℓ hne hα hβ hγ hδ).mpr ⟨hstab, hBM⟩
  have hdL_pos := shockJumpLeft_pos hr hℓ hne hstab
  have hdR_pos := shockJumpRight_pos hr hℓ hne hstab
  have hd1_pos := shockAsym_pos hr hℓ hne hstab
  have hrevQ := isReversibleMeasure_rwMatrix_of_div_pos (dL := dL) (dR := dR) (L := L)
    hdL_pos.ne' (div_pos hdR_pos hdL_pos).le
  exact intertwine_of_isReversibleMeasure_of_isReverseDualOperator hrevQ
    (fun x ↦ pow_ne_zero _ hd1_pos.ne') hRev

/-- Exact single-shock time evolution: starting from `μ^x`, the time-`t` open ASEP distribution
is the mixture `∑ y, rwTransitionProb w d1 L x y t • μ^y`. -/
theorem shockMeasureVec_one_evolution {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ ρ1 : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hstab : IsShockStableStep r ℓ (leftDensity r ℓ α γ) ρ1)
    (hBM : InManifoldBM 1 1 r ℓ α β γ δ) (x : Fin L) (t : ℝ) :
    let ρ0 := leftDensity r ℓ α γ
    let ρStar := shockDensity1 α γ
    let dL := shockJumpLeft r ℓ ρ0 ρ1
    let dR := shockJumpRight r ℓ ρ0 ρ1
    let d1 := shockAsym r ℓ ρ0 ρ1
    let w := rwTimeScale dL dR
    shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] ᵥ*
        NormedSpace.exp (t • asepMatrix hL r ℓ α β γ δ) =
      ∑ y : Fin L, rwTransitionProb w d1 L x y t •
        shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar] := by
  intro ρ0 ρStar dL dR d1 w
  have hInt := shockMeasureVec_one_intertwine hL hr hℓ hne hα hβ hγ hδ hstab hBM
  have hdL_pos := shockJumpLeft_pos hr hℓ hne hstab
  have hdR_pos := shockJumpRight_pos hr hℓ hne hstab
  have hev := vecMul_exp_smul_eq_of_isIntertwined hInt x t
  have hrow : rwShockMeasureMatrix L ρ0 ρ1 ρStar x =
      shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] := rfl
  have hasym : rwAsym dL dR = d1 := rfl
  rw [hrow] at hev
  rw [hev]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [exp_smul_rwMatrix_apply hL hdL_pos hdR_pos x y t, hasym]
  rfl

/-- Probability-distribution preservation along the single-shock evolution for `0 ≤ t`. -/
theorem isProbDist_vecMul_exp_smul_shockMeasureVec1 {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ ρ1 : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hρ1_0 : 0 ≤ ρ1) (hρ1_1 : ρ1 ≤ 1) (x : Fin L) {t : ℝ} (ht : 0 ≤ t) :
    IsProbDist (shockMeasureVec ((shockConfigOneEquiv L).symm x)
        ![leftDensity r ℓ α γ, ρ1] ![shockDensity1 α γ] ᵥ*
      NormedSpace.exp (t • asepMatrix hL r ℓ α β γ δ)) := by
  have hW := isMarkovGenerator_asepMatrix hL hr.le hℓ.le hα.le hβ.le hγ.le hδ.le
  refine Matrix.isProbDist_vecMul_exp_smul hW ht (isProbDist_shockMeasureVec _ ?_ ?_ ?_ ?_)
  · intro j; fin_cases j
    · exact (leftDensity_pos hα hγ).le
    · exact hρ1_0
  · intro j; fin_cases j
    · exact (leftDensity_lt_one hα hγ).le
    · exact hρ1_1
  · intro i; rw [Subsingleton.elim i 0]; exact (shockDensity1_pos hα hγ.le).le
  · intro i; rw [Subsingleton.elim i 0]; exact (shockDensity1_lt_one hα.le hγ).le

/-- `Papers.arxiv_2211_02844.shockInvDist1` is a probability distribution on `SpinConfig L`. -/
theorem isProbDist_shockInvDist1 {L : ℕ} (hL : 0 < L) (d1 : ℝ) {ρ0 ρ1 ρStar : ℝ}
    (h0a : 0 ≤ ρ0) (h0b : ρ0 ≤ 1) (h1a : 0 ≤ ρ1) (h1b : ρ1 ≤ 1)
    (hsa : 0 ≤ ρStar) (hsb : ρStar ≤ 1) :
    IsProbDist (shockInvDist1 L d1 ρ0 ρ1 ρStar) := by
  have hπ := isProbDist_rwRevDist hL d1
  have hμ : ∀ y : Fin L, IsProbDist
      (shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar]) := fun y ↦
    isProbDist_shockMeasureVec _
      (fun j ↦ by fin_cases j <;> [exact h0a; exact h1a])
      (fun j ↦ by fin_cases j <;> [exact h0b; exact h1b])
      (fun i ↦ by rw [Subsingleton.elim i 0]; exact hsa)
      (fun i ↦ by rw [Subsingleton.elim i 0]; exact hsb)
  refine isProbDist_iff.mpr ⟨fun η ↦ ?_, ?_⟩
  · rw [shockInvDist1_apply]
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hπ.nonneg y) ((hμ y).nonneg η)
  · simp_rw [shockInvDist1_apply]
    rw [Finset.sum_comm]
    calc ∑ y : Fin L, ∑ η : SpinConfig L,
          rwRevDist d1 L y * shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar] η
        = ∑ y : Fin L, rwRevDist d1 L y *
            ∑ η : SpinConfig L,
              shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar] η :=
          Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ y : Fin L, rwRevDist d1 L y * 1 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [(hμ y).sum_eq_one]
      _ = 1 := by simp only [mul_one, hπ.sum_eq_one]

/-- Stationarity `shockInvDist1 ... ᵥ* asepMatrix = 0` under single-shock stability and
`InManifoldBM 1 1`. -/
theorem vecMul_asepMatrix_shockInvDist1 {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ ρ1 : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hstab : IsShockStableStep r ℓ (leftDensity r ℓ α γ) ρ1)
    (hBM : InManifoldBM 1 1 r ℓ α β γ δ) :
    let ρ0 := leftDensity r ℓ α γ
    let ρStar := shockDensity1 α γ
    let d1 := shockAsym r ℓ ρ0 ρ1
    shockInvDist1 L d1 ρ0 ρ1 ρStar ᵥ* asepMatrix hL r ℓ α β γ δ = 0 := by
  intro ρ0 ρStar d1
  let dL := shockJumpLeft r ℓ ρ0 ρ1
  let dR := shockJumpRight r ℓ ρ0 ρ1
  have hInt := shockMeasureVec_one_intertwine hL hr hℓ hne hα hβ hγ hδ hstab hBM
  have hdL_pos := shockJumpLeft_pos hr hℓ hne hstab
  have hdR_pos := shockJumpRight_pos hr hℓ hne hstab
  have hstatQ : rwRevDist d1 L ᵥ* rwMatrix dL dR L = 0 := vecMul_rwMatrix_rwRevDist hdL_pos hdR_pos
  ext η
  calc (shockInvDist1 L d1 ρ0 ρ1 ρStar ᵥ* asepMatrix hL r ℓ α β γ δ) η
      = ∑ η' : SpinConfig L, (∑ y : Fin L, rwRevDist d1 L y *
            rwShockMeasureMatrix L ρ0 ρ1 ρStar y η') *
          asepMatrix hL r ℓ α β γ δ η' η := rfl
    _ = ∑ y : Fin L, rwRevDist d1 L y *
          (rwShockMeasureMatrix L ρ0 ρ1 ρStar * asepMatrix hL r ℓ α β γ δ) y η := by
        simp only [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun η' _ ↦ mul_assoc _ _ _
    _ = ∑ y : Fin L, rwRevDist d1 L y *
          (rwMatrix dL dR L * rwShockMeasureMatrix L ρ0 ρ1 ρStar) y η := by rw [hInt]
    _ = ∑ z : Fin L, (rwRevDist d1 L ᵥ* rwMatrix dL dR L) z *
          rwShockMeasureMatrix L ρ0 ρ1 ρStar z η := by
        simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    _ = 0 := by rw [hstatQ]; simp

/-- Uniqueness of the stationary probability distribution for the open ASEP generator when
`2 ≤ L` and `0 < r, ℓ, α, β, γ, δ`. -/
theorem existsUnique_stationary_isProbDist_asepMatrix {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃! π : SpinConfig L → ℝ, IsProbDist π ∧ π ᵥ* asepMatrix hL r ℓ α β γ δ = 0 :=
  (isMarkovGenerator_asepMatrix hL hr.le hℓ.le hα.le hβ.le hγ.le
    hδ.le).existsUnique_stationary_isProbDist_of_isIrreducible
    (isIrreducible_offDiagPart_asepMatrix hL hr hℓ hα hβ hγ hδ)

/-- Identification of the unique stationary open ASEP distribution as `shockInvDist1`. -/
theorem eq_shockInvDist1_of_stationary {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ ρ1 : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hstab : IsShockStableStep r ℓ (leftDensity r ℓ α γ) ρ1)
    (hBM : InManifoldBM 1 1 r ℓ α β γ δ)
    {π : SpinConfig L → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : π ᵥ* asepMatrix hL r ℓ α β γ δ = 0) :
    π = shockInvDist1 L (shockAsym r ℓ (leftDensity r ℓ α γ) ρ1)
      (leftDensity r ℓ α γ) ρ1 (shockDensity1 α γ) := by
  have hW := isMarkovGenerator_asepMatrix hL hr.le hℓ.le hα.le hβ.le hγ.le hδ.le
  have hIrr := isIrreducible_offDiagPart_asepMatrix hL hr hℓ hα hβ hγ hδ
  have hinv_prob := isProbDist_shockInvDist1 (L := L) (by omega)
    (shockAsym r ℓ (leftDensity r ℓ α γ) ρ1)
    (ρ0 := leftDensity r ℓ α γ) (ρ1 := ρ1) (ρStar := shockDensity1 α γ)
    (leftDensity_pos hα hγ).le (leftDensity_lt_one hα hγ).le hstab.2.2.1.le hstab.2.2.2.1.le
    (shockDensity1_pos hα hγ.le).le (shockDensity1_lt_one hα.le hγ).le
  have hinv_stat := vecMul_asepMatrix_shockInvDist1 hL hr hℓ hne hα hβ hγ hδ hstab hBM
  exact hW.eq_of_vecMul_eq_zero_of_isIrreducible hIrr hπ_stat hinv_stat
    hπ_prob.sum_eq_one hinv_prob.sum_eq_one

/-- Long-time convergence `(μ^x ᵥ* exp (t • W)) η → shockInvDist1 ... η` as `t → ∞`. -/
theorem tendsto_vecMul_exp_smul_shockMeasureVec1 {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ ρ1 : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hstab : IsShockStableStep r ℓ (leftDensity r ℓ α γ) ρ1)
    (hBM : InManifoldBM 1 1 r ℓ α β γ δ) (x : Fin L) (η : SpinConfig L) :
    let ρ0 := leftDensity r ℓ α γ
    let ρStar := shockDensity1 α γ
    let d1 := shockAsym r ℓ ρ0 ρ1
    Tendsto (fun t : ℝ ↦ (shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] ᵥ*
        NormedSpace.exp (t • asepMatrix hL r ℓ α β γ δ)) η)
      atTop (𝓝 (shockInvDist1 L d1 ρ0 ρ1 ρStar η)) := by
  intro ρ0 ρStar d1
  have hRev := (reverseDual_oneShock_iff hL (ρ1 := ρ1) hr hℓ hne hα hβ hγ hδ).mpr ⟨hstab, hBM⟩
  have hdL_pos := shockJumpLeft_pos hr hℓ hne hstab
  have hdR_pos := shockJumpRight_pos hr hℓ hne hstab
  have hd1_pos := shockAsym_pos hr hℓ hne hstab
  have hrevQ := isReversibleMeasure_rwMatrix_of_div_pos (dL := shockJumpLeft r ℓ ρ0 ρ1)
    (dR := shockJumpRight r ℓ ρ0 ρ1) (L := L) hdL_pos.ne' (div_pos hdR_pos hdL_pos).le
  have hrew : ∀ t : ℝ, (shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] ᵥ*
      NormedSpace.exp (t • asepMatrix hL r ℓ α β γ δ)) η =
      ∑ y : Fin L, rwTransitionProb (rwTimeScale (shockJumpLeft r ℓ ρ0 ρ1)
        (shockJumpRight r ℓ ρ0 ρ1)) d1 L x y t *
        shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar] η := fun t ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congr_fun (shockMeasureVec_one_evolution hL hr hℓ hne hα hβ hγ hδ hstab hBM x t) η
  simp_rw [hrew, shockInvDist1_apply]
  refine tendsto_finsetSum Finset.univ fun y _ ↦ ?_
  exact (tendsto_rwTransitionProb_atTop (rwTimeScale_pos hdL_pos hdR_pos) hd1_pos x y).mul
    tendsto_const_nhds

/-- Explicit normalized formula for `shockInvDist1` when `d1 ≠ 1`. -/
theorem shockInvDist1_eq_of_ne_one {L : ℕ} {d1 : ℝ} (hd0 : 0 < d1) (hd1 : d1 ≠ 1)
    (ρ0 ρ1 ρStar : ℝ) (η : SpinConfig L) :
    shockInvDist1 L d1 ρ0 ρ1 ρStar η =
      ((d1 ^ 2 - 1) / (d1 ^ (2 * L) - 1)) * ∑ y : Fin L,
        d1 ^ (2 * y.val) *
          shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar] η := by
  rw [shockInvDist1_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [rwRevDist_eq_of_ne_one hd0 hd1 y]; ring

/-- Explicit uniform mixture formula for `shockInvDist1` when `d1 = 1`. -/
theorem shockInvDist1_eq_one (L : ℕ) (ρ0 ρ1 ρStar : ℝ) (η : SpinConfig L) :
    shockInvDist1 L 1 ρ0 ρ1 ρStar η =
      (1 / (L : ℝ)) * ∑ y : Fin L,
        shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar] η := by
  rw [shockInvDist1_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [rwRevDist_one]

/-- The `L`-dimensional span of single-shock measures is invariant under `asepHamiltonian`. -/
theorem asepHamiltonian_mulVec_mem_span_oneShock {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ ρ1 : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hstab : IsShockStableStep r ℓ (leftDensity r ℓ α γ) ρ1)
    (hBM : InManifoldBM 1 1 r ℓ α β γ δ)
    {v : SpinConfig L → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range fun x : Fin L ↦
      shockMeasureVec ((shockConfigOneEquiv L).symm x)
        ![leftDensity r ℓ α γ, ρ1] ![shockDensity1 α γ])) :
    asepHamiltonian hL r ℓ α β γ δ *ᵥ v ∈ Submodule.span ℝ (Set.range fun x : Fin L ↦
      shockMeasureVec ((shockConfigOneEquiv L).symm x)
        ![leftDensity r ℓ α γ, ρ1] ![shockDensity1 α γ]) := by
  have hInt := shockMeasureVec_one_intertwine hL hr hℓ hne hα hβ hγ hδ hstab hBM
  rw [asepHamiltonian_def, ← Matrix.generatorHamiltonian_def]
  exact Matrix.generatorHamiltonian_mulVec_mem_span_of_intertwine hInt hv

/-- Forward semigroup evolution `exp (-t • asepHamiltonian)` preserves the single-shock span,
which has dimension at most `L`. -/
theorem exp_neg_smul_asepHamiltonian_mulVec_mem_span_oneShock {L : ℕ} (hL : 2 ≤ L)
    {r ℓ α β γ δ ρ1 : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hstab : IsShockStableStep r ℓ (leftDensity r ℓ α γ) ρ1)
    (hBM : InManifoldBM 1 1 r ℓ α β γ δ) (t : ℝ)
    {v : SpinConfig L → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range fun x : Fin L ↦
      shockMeasureVec ((shockConfigOneEquiv L).symm x)
        ![leftDensity r ℓ α γ, ρ1] ![shockDensity1 α γ])) :
    NormedSpace.exp (-t • asepHamiltonian hL r ℓ α β γ δ) *ᵥ v ∈
        Submodule.span ℝ (Set.range fun x : Fin L ↦
          shockMeasureVec ((shockConfigOneEquiv L).symm x)
            ![leftDensity r ℓ α γ, ρ1] ![shockDensity1 α γ]) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun x : Fin L ↦
          shockMeasureVec ((shockConfigOneEquiv L).symm x)
            ![leftDensity r ℓ α γ, ρ1] ![shockDensity1 α γ])) ≤ L := by
  have hInt := shockMeasureVec_one_intertwine hL hr hℓ hne hα hβ hγ hδ hstab hBM
  rw [asepHamiltonian_def, ← Matrix.generatorHamiltonian_def]
  have hres := Matrix.exp_neg_smul_generatorHamiltonian_mulVec_mem_span_of_intertwine hInt t hv
  exact ⟨hres.1, hres.2.2.trans_eq (Fintype.card_fin L)⟩

/-- Exact Hamiltonian eigenvector equation `asepHamiltonian *ᵥ Φ_p = ε_p • Φ_p` for the
single-shock spectral mode `Φ_p = ∑ x, (d_1^x * ψ_p(x)) • μ^x`. -/
theorem asepHamiltonian_mulVec_shockMode {L : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ ρ1 : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hstab : IsShockStableStep r ℓ (leftDensity r ℓ α γ) ρ1)
    (hBM : InManifoldBM 1 1 r ℓ α β γ δ) (p : ℕ) :
    let ρ0 := leftDensity r ℓ α γ
    let ρStar := shockDensity1 α γ
    let dL := shockJumpLeft r ℓ ρ0 ρ1
    let dR := shockJumpRight r ℓ ρ0 ρ1
    let d1 := shockAsym r ℓ ρ0 ρ1
    let w := rwTimeScale dL dR
    let φ : SpinConfig L → ℝ := ∑ x : Fin L, (d1 ^ x.val * rwModePsi d1 L p x) •
      shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar]
    asepHamiltonian hL r ℓ α β γ δ *ᵥ φ = rwEigenval w d1 L p • φ := by
  intro ρ0 ρStar dL dR d1 w φ
  have hdL_pos := shockJumpLeft_pos hr hℓ hne hstab
  have hdR_pos := shockJumpRight_pos hr hℓ hne hstab
  have hd1_pos := shockAsym_pos hr hℓ hne hstab
  have hd1_ne : d1 ≠ 0 := hd1_pos.ne'
  have hInt := shockMeasureVec_one_intertwine hL hr hℓ hne hα hβ hγ hδ hstab hBM
  have hH : ∀ x : Fin L, asepHamiltonian hL r ℓ α β γ δ *ᵥ
        shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] =
      -∑ y : Fin L, rwMatrix dL dR L x y •
        shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar] :=
    (intertwine_iff_asepHamiltonian hL r ℓ α β γ δ _ _).mp hInt
  have hsim := diagonal_mul_rwMatrix_mul_diagonal_inv (L := L) hdL_pos hdR_pos
  have hsymm := isSymm_symmRwMatrix w d1 L
  have hQ_symm : ∀ x y : Fin L, d1 ^ x.val * rwMatrix dL dR L x y =
      d1 ^ y.val * symmRwMatrix w d1 L y x := fun x y ↦ by
    have hent := congrFun (congrFun hsim x) y
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
    have heq : d1 ^ x.val * rwMatrix dL dR L x y * (d1 ^ y.val)⁻¹ = symmRwMatrix w d1 L x y := hent
    rw [hsymm.apply y x] at heq
    have hpow : d1 ^ y.val ≠ 0 := pow_ne_zero _ hd1_ne
    calc d1 ^ x.val * rwMatrix dL dR L x y
        = (d1 ^ x.val * rwMatrix dL dR L x y * (d1 ^ y.val)⁻¹) * d1 ^ y.val := by
            field_simp
      _ = d1 ^ y.val * symmRwMatrix w d1 L y x := by rw [heq, mul_comm]
  have heig := symmRwMatrix_mulVec_rwModePsi (w := w) (d1 := d1) (p := p) hL hd1_ne
  let c : Fin L → ℝ := fun x ↦ d1 ^ x.val * rwModePsi d1 L p x
  have hsum_c : ∀ y : Fin L, ∑ x : Fin L, c x * rwMatrix dL dR L x y =
      -(rwEigenval w d1 L p * c y) := fun y ↦ by
    have h1 : ∑ x : Fin L, c x * rwMatrix dL dR L x y =
        d1 ^ y.val * (symmRwMatrix w d1 L *ᵥ rwModePsi d1 L p) y := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [c]
      calc (d1 ^ x.val * rwModePsi d1 L p x) * rwMatrix dL dR L x y
          = (d1 ^ x.val * rwMatrix dL dR L x y) * rwModePsi d1 L p x := by ring
        _ = d1 ^ y.val * (symmRwMatrix w d1 L y x * rwModePsi d1 L p x) := by
            rw [hQ_symm x y]; ring
    rw [h1, heig, Pi.smul_apply, smul_eq_mul]
    dsimp only [c]; ring
  calc asepHamiltonian hL r ℓ α β γ δ *ᵥ φ
      = ∑ x : Fin L, c x • (asepHamiltonian hL r ℓ α β γ δ *ᵥ
          shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar]) := by
        simp only [φ, c, Matrix.mulVec_sum, Matrix.mulVec_smul]
    _ = ∑ x : Fin L, c x • (-∑ y : Fin L, rwMatrix dL dR L x y •
          shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar]) := by
        refine Finset.sum_congr rfl fun x _ ↦ by rw [hH x]
    _ = ∑ y : Fin L, (-(∑ x : Fin L, c x * rwMatrix dL dR L x y)) •
          shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar] := by
        simp only [smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.sum_smul, neg_smul]
    _ = rwEigenval w d1 L p • φ := by
        simp_rw [hsum_c, neg_neg, ← smul_smul, ← Finset.smul_sum]
        rfl

/-- Linear independence of the `L` single-shock measures `{μ^x : x ∈ Fin L}` whenever
`ρStar ≠ ρ0`. -/
theorem linearIndependent_shockMeasureVec_one {L : ℕ} {ρ0 ρ1 ρStar : ℝ} (hne : ρStar ≠ ρ0) :
    LinearIndependent ℝ (fun x : Fin L ↦
      shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar]) := by
  let μ : Fin L → SpinConfig L → ℝ := fun x ↦
    shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar]
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  have hc' : ∀ η : SpinConfig L, ∑ x : Fin L, c x * μ x η = 0 := fun η ↦ by
    simpa [μ, Finset.sum_apply, smul_eq_mul] using congrFun hc η
  have hsum0 : ∑ x : Fin L, c x = 0 := by
    calc ∑ x : Fin L, c x
        = ∑ x : Fin L, c x * ∑ η : SpinConfig L, μ x η := by
          simp_rw [μ, sum_shockMeasureVec, mul_one]
      _ = ∑ η : SpinConfig L, ∑ x : Fin L, c x * μ x η := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = 0 := by simp only [hc', Finset.sum_const_zero]
  have hzero : ∀ n : ℕ, ∀ hn : n < L, c ⟨n, hn⟩ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      let k : Fin L := ⟨n, hn⟩
      have hpre : ∀ x : Fin L, x.val < n → c x = 0 := fun x hx ↦ ih x.val hx x.isLt
      have hf_eq : (Finset.univ.erase k).filter (fun x : Fin L ↦ n < x.val) =
          Finset.univ.filter (fun x : Fin L ↦ n < x.val) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Fin.ext_iff.ne.mpr (by dsimp [k]; omega), h⟩⟩
      have hsplit_sum : ∑ x : Fin L, c x =
          c k + ∑ x ∈ Finset.univ.filter (fun x : Fin L ↦ n < x.val), c x := by
        rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ k)]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase k)
            (fun x : Fin L ↦ n < x.val), add_comm]
        have hlt0 : ∑ x ∈ (Finset.univ.erase k).filter (fun x : Fin L ↦ ¬ n < x.val), c x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hxk := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
            have hle := not_lt.mp (Finset.mem_filter.mp hx).2
            exact hpre x (lt_of_le_of_ne hle (fun hv ↦ hxk (Fin.ext hv)))
        rw [hlt0, zero_add, hf_eq]
      have htail : ∑ x ∈ Finset.univ.filter (fun x : Fin L ↦ n < x.val), c x = -c k := by
        linarith
      have hocc : ∑ x : Fin L, c x * shockSiteDensity ((shockConfigOneEquiv L).symm x)
            ![ρ0, ρ1] ![ρStar] k = 0 := by
        calc ∑ x : Fin L, c x * shockSiteDensity ((shockConfigOneEquiv L).symm x)
              ![ρ0, ρ1] ![ρStar] k
            = ∑ x : Fin L, c x * ∑ η : SpinConfig L, μ x η * occInd (η k) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [sum_shockMeasureVec_mul_occInd]
          _ = ∑ x : Fin L, ∑ η : SpinConfig L, (c x * μ x η) * occInd (η k) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp_rw [Finset.mul_sum, mul_assoc]
          _ = ∑ η : SpinConfig L, ∑ x : Fin L, (c x * μ x η) * occInd (η k) :=
              Finset.sum_comm
          _ = ∑ η : SpinConfig L, (∑ x : Fin L, c x * μ x η) * occInd (η k) := by
              refine Finset.sum_congr rfl fun η _ ↦ (Finset.sum_mul _ _ _).symm
          _ = 0 := by simp only [hc', zero_mul, Finset.sum_const_zero]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase k)
          (fun x : Fin L ↦ n < x.val)] at hocc
      have hk_val : shockSiteDensity ((shockConfigOneEquiv L).symm k) ![ρ0, ρ1] ![ρStar] k =
          ρStar := by
        have hx : ((shockConfigOneEquiv L).symm k).pos 0 = k :=
          shockConfigOneEquiv_symm_apply L k 0
        conv_lhs => arg 4; rw [← hx]
        rw [shockSiteDensity_at_shock]; rfl
      have hlt_occ : ∑ x ∈ (Finset.univ.erase k).filter (fun x : Fin L ↦ ¬ n < x.val),
          c x * shockSiteDensity ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] k = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hxk := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
          have hle := not_lt.mp (Finset.mem_filter.mp hx).2
          rw [hpre x (lt_of_le_of_ne hle (fun hv ↦ hxk (Fin.ext hv))), zero_mul]
      have hgt_occ : ∑ x ∈ (Finset.univ.erase k).filter (fun x : Fin L ↦ n < x.val),
          c x * shockSiteDensity ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar] k =
          (∑ x ∈ Finset.univ.filter (fun x : Fin L ↦ n < x.val), c x) * ρ0 := by
        rw [hf_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hlt : k < ((shockConfigOneEquiv L).symm x).pos 0 := by
          rw [shockConfigOneEquiv_symm_apply, Fin.lt_def]
          exact (Finset.mem_filter.mp hx).2
        rw [shockSiteDensity_lt_first Nat.zero_lt_one _ ![ρ0, ρ1] ![ρStar] hlt]
        rfl
      rw [hk_val, hlt_occ, hgt_occ, add_zero, htail] at hocc
      have hmul : c k * (ρStar - ρ0) = 0 := by linear_combination hocc
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
  exact fun x ↦ hzero x.val x.isLt

/-- Exact dimension `L` of the single-shock invariant subspace when `ρStar ≠ ρ0`. -/
theorem finrank_span_oneShock {L : ℕ} {ρ0 ρ1 ρStar : ℝ} (hne : ρStar ≠ ρ0) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun x : Fin L ↦
      shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar])) = L := by
  have hli := linearIndependent_shockMeasureVec_one (L := L) (ρ1 := ρ1) hne
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- Nonvanishing of each single-shock spectral eigenvector `Φ_p` for `1 ≤ p < L`
(`InManifoldBM 1 1` and `IsShockStableStep`). -/
theorem shockMode_ne_zero {L : ℕ} {r ℓ α β γ δ ρ1 : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hstab : IsShockStableStep r ℓ (leftDensity r ℓ α γ) ρ1)
    (hBM : InManifoldBM 1 1 r ℓ α β γ δ) {p : ℕ} (hp1 : 1 ≤ p) (hpL : p < L) :
    let ρ0 := leftDensity r ℓ α γ
    let ρStar := shockDensity1 α γ
    let d1 := shockAsym r ℓ ρ0 ρ1
    (∑ x : Fin L, (d1 ^ x.val * rwModePsi d1 L p x) •
      shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar]) ≠ 0 := by
  intro ρ0 ρStar d1 hzero
  have hne_s : ρStar ≠ ρ0 := by
    rcases hne.lt_or_gt with hrℓ | hℓr
    · exact (shockDensity1_between_of_inManifoldBM_one_gt hr hrℓ hα hβ hγ hδ hBM).2.ne
    · exact (shockDensity1_between_of_inManifoldBM_one_lt hℓ hℓr hα hβ hγ hδ hBM).1.ne'
  have hd1_pos : 0 < d1 := shockAsym_pos hr hℓ hne hstab
  have hli := linearIndependent_shockMeasureVec_one (L := L) (ρ1 := ρ1) hne_s
  have hc := (Fintype.linearIndependent_iff.mp hli)
    (fun x ↦ d1 ^ x.val * rwModePsi d1 L p x) hzero
  have hpsi : rwModePsi d1 L p = 0 := funext fun x ↦
    (mul_eq_zero.mp (hc x)).resolve_left (pow_ne_zero x.val hd1_pos.ne')
  exact rwModePsi_ne_zero hd1_pos hp1 hpL hpsi

end OneShockEvolutionAndSpectrum

/-! ### 2. `N`-shock time evolution and invariant subspaces (`Theo:Nshockevolution`) -/

section NShockEvolution

/-- `N`-shock stationary mixture distribution `∑ y, shockRevDist d L y • μ^y`. -/
noncomputable def shockInvDistN (L N : ℕ) (d : Fin N → ℝ) (ρ : Fin (N + 1) → ℝ)
    (ρStar : Fin N → ℝ) : SpinConfig L → ℝ :=
  fun η ↦ ∑ y : ShockConfig L N, shockRevDist d L y * shockMeasureVec y ρ ρStar η

/-- Definitional expansion of `Papers.arxiv_2211_02844.shockInvDistN`. -/
lemma shockInvDistN_def (L N : ℕ) (d : Fin N → ℝ) (ρ : Fin (N + 1) → ℝ)
    (ρStar : Fin N → ℝ) :
    shockInvDistN L N d ρ ρStar = fun η ↦
      ∑ y : ShockConfig L N, shockRevDist d L y * shockMeasureVec y ρ ρStar η := rfl

/-- Pointwise evaluation of `Papers.arxiv_2211_02844.shockInvDistN`. -/
@[simp, grind =]
lemma shockInvDistN_apply (L N : ℕ) (d : Fin N → ℝ) (ρ : Fin (N + 1) → ℝ)
    (ρStar : Fin N → ℝ) (η : SpinConfig L) :
    shockInvDistN L N d ρ ρStar η =
      ∑ y : ShockConfig L N, shockRevDist d L y * shockMeasureVec y ρ ρStar η := rfl

/-- Exact `N`-shock time evolution (`1 ≤ N ≤ L`): starting from `μ^x`, the time-`t` open ASEP
distribution is `∑ y, exp (t • shockMatrix dL dR L) x y • μ^y`. -/
theorem vecMul_exp_smul_shockMeasureVec {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N)
    {r ℓ α β γ δ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {ρ : Fin (N + 1) → ℝ} (hs : IsShockStable r ℓ ρ) (hρ0 : ρ 0 = leftDensity r ℓ α γ)
    (hBM : InManifoldBM 1 N r ℓ α β γ δ) (x : ShockConfig L N) (t : ℝ) :
    let ρStar : Fin N → ℝ := fun i ↦ shockDensityStar α γ r ℓ i.val
    let Q := shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L
    shockMeasureVec x ρ ρStar ᵥ* NormedSpace.exp (t • asepMatrix hL r ℓ α β γ δ) =
      ∑ y : ShockConfig L N, NormedSpace.exp (t • Q) x y • shockMeasureVec y ρ ρStar := by
  intro ρStar Q
  have hInt := intertwine_nShock_of_isShockStable hL hN hr hℓ hne hα hβ hγ hδ hs hρ0 hBM
  exact vecMul_exp_smul_eq_of_isIntertwined hInt x t

/-- Probability-distribution preservation along the `N`-shock evolution for `0 ≤ t`. -/
theorem isProbDist_vecMul_exp_smul_shockMeasureVec {L N : ℕ} (hL : 2 ≤ L) {r ℓ α β γ δ : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {ρ : Fin (N + 1) → ℝ} (hρ : ∀ j : Fin (N + 1), 0 ≤ ρ j ∧ ρ j ≤ 1)
    (x : ShockConfig L N) {t : ℝ} (ht : 0 ≤ t) :
    let ρStar : Fin N → ℝ := fun i ↦ shockDensityStar α γ r ℓ i.val
    IsProbDist (shockMeasureVec x ρ ρStar ᵥ*
      NormedSpace.exp (t • asepMatrix hL r ℓ α β γ δ)) := by
  intro ρStar
  have hW := isMarkovGenerator_asepMatrix hL hr.le hℓ.le hα.le hβ.le hγ.le hδ.le
  refine Matrix.isProbDist_vecMul_exp_smul hW ht
    (isProbDist_shockMeasureVec _ (fun j ↦ (hρ j).1) (fun j ↦ (hρ j).2) ?_ ?_)
  · intro i; exact (shockDensityStar_pos hα hγ hr hℓ i.val).le
  · intro i; exact (shockDensityStar_lt_one hα hγ hr hℓ i.val).le

/-- `Papers.arxiv_2211_02844.shockInvDistN` is a probability distribution whenever `N ≤ L` and
weights/marginals are in `[0, 1]`. -/
theorem isProbDist_shockInvDistN {L N : ℕ} (hNL : N ≤ L) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    {ρ : Fin (N + 1) → ℝ} (hρ : ∀ j, 0 ≤ ρ j ∧ ρ j ≤ 1)
    {ρStar : Fin N → ℝ} (hρS : ∀ i, 0 ≤ ρStar i ∧ ρStar i ≤ 1) :
    IsProbDist (shockInvDistN L N d ρ ρStar) := by
  have hπ := isProbDist_shockRevDist hNL hd
  have hμ : ∀ y : ShockConfig L N, IsProbDist (shockMeasureVec y ρ ρStar) := fun y ↦
    isProbDist_shockMeasureVec y (fun j ↦ (hρ j).1) (fun j ↦ (hρ j).2)
      (fun i ↦ (hρS i).1) (fun i ↦ (hρS i).2)
  refine isProbDist_iff.mpr ⟨fun η ↦ ?_, ?_⟩
  · rw [shockInvDistN_apply]
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hπ.nonneg y) ((hμ y).nonneg η)
  · simp_rw [shockInvDistN_apply]
    rw [Finset.sum_comm]
    calc ∑ y : ShockConfig L N, ∑ η : SpinConfig L,
          shockRevDist d L y * shockMeasureVec y ρ ρStar η
        = ∑ y : ShockConfig L N, shockRevDist d L y *
            ∑ η : SpinConfig L, shockMeasureVec y ρ ρStar η :=
          Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ y : ShockConfig L N, shockRevDist d L y * 1 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [(hμ y).sum_eq_one]
      _ = 1 := by simp only [mul_one, hπ.sum_eq_one]

/-- Stationarity `shockInvDistN ... ᵥ* asepMatrix = 0` under bulk shock stability and
`InManifoldBM 1 N`. -/
theorem vecMul_asepMatrix_shockInvDistN {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N)
    {r ℓ α β γ δ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {ρ : Fin (N + 1) → ℝ} (hs : IsShockStable r ℓ ρ) (hρ0 : ρ 0 = leftDensity r ℓ α γ)
    (hBM : InManifoldBM 1 N r ℓ α β γ δ) :
    let ρStar : Fin N → ℝ := fun i ↦ shockDensityStar α γ r ℓ i.val
    shockInvDistN L N (shockAsyms r ℓ ρ) ρ ρStar ᵥ* asepMatrix hL r ℓ α β γ δ = 0 := by
  intro ρStar
  let dL := shockLeftRates r ℓ ρ
  let dR := shockRightRates r ℓ ρ
  let d := shockAsyms r ℓ ρ
  have hInt := intertwine_nShock_of_isShockStable hL hN hr hℓ hne hα hβ hγ hδ hs hρ0 hBM
  have hdL_nn : ∀ i, 0 ≤ dL i := fun i ↦ (shockLeftRates_pos hr hℓ hne hs i).le
  have hdR_nn : ∀ i, 0 ≤ dR i := fun i ↦ (shockRightRates_pos hr hℓ hne hs i).le
  have hbal : ∀ i, d i ^ 2 * dL i = dR i := shockAsyms_sq_mul_shockLeftRates hr hℓ hne hs
  have hstatQ : shockRevDist d L ᵥ* shockMatrix dL dR L = 0 :=
    vecMul_shockMatrix_shockRevDist hdL_nn hdR_nn hbal
  ext η
  calc (shockInvDistN L N d ρ ρStar ᵥ* asepMatrix hL r ℓ α β γ δ) η
      = ∑ η' : SpinConfig L, (∑ y : ShockConfig L N, shockRevDist d L y *
            shockMeasureMatrix (L := L) ρ ρStar y η') *
          asepMatrix hL r ℓ α β γ δ η' η := rfl
    _ = ∑ y : ShockConfig L N, shockRevDist d L y *
          (shockMeasureMatrix (L := L) ρ ρStar * asepMatrix hL r ℓ α β γ δ) y η := by
        simp only [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun η' _ ↦ mul_assoc _ _ _
    _ = ∑ y : ShockConfig L N, shockRevDist d L y *
          (shockMatrix dL dR L * shockMeasureMatrix (L := L) ρ ρStar) y η := by rw [hInt]
    _ = ∑ z : ShockConfig L N, (shockRevDist d L ᵥ* shockMatrix dL dR L) z *
          shockMeasureMatrix (L := L) ρ ρStar z η := by
        simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    _ = 0 := by rw [hstatQ]; simp

private lemma shockDensity_bounds {N : ℕ} (hN : 1 ≤ N) {r ℓ : ℝ} {ρ : Fin (N + 1) → ℝ}
    (hs : IsShockStable r ℓ ρ) (j : Fin (N + 1)) : 0 < ρ j ∧ ρ j < 1 := by
  by_cases hj : j.val < N
  · have hsi := hs ⟨j.val, hj⟩
    have heq : (⟨j.val, hj⟩ : Fin N).castSucc = j := Fin.ext rfl
    rw [heq] at hsi
    exact ⟨hsi.1, hsi.2.1⟩
  · have hN1 : N - 1 < N := by omega
    have hsi := hs ⟨N - 1, hN1⟩
    have heq : (⟨N - 1, hN1⟩ : Fin N).succ = j := Fin.ext (by dsimp; omega)
    rw [heq] at hsi
    exact ⟨hsi.2.2.1, hsi.2.2.2.1⟩

/-- Identification of the unique stationary open ASEP distribution as `shockInvDistN`
(`1 ≤ N ≤ L`). -/
theorem eq_shockInvDistN_of_stationary {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N) (hNL : N ≤ L)
    {r ℓ α β γ δ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {ρ : Fin (N + 1) → ℝ} (hs : IsShockStable r ℓ ρ) (hρ0 : ρ 0 = leftDensity r ℓ α γ)
    (hBM : InManifoldBM 1 N r ℓ α β γ δ)
    {π : SpinConfig L → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : π ᵥ* asepMatrix hL r ℓ α β γ δ = 0) :
    π = shockInvDistN L N (shockAsyms r ℓ ρ) ρ (fun i ↦ shockDensityStar α γ r ℓ i.val) := by
  have hW := isMarkovGenerator_asepMatrix hL hr.le hℓ.le hα.le hβ.le hγ.le hδ.le
  have hIrr := isIrreducible_offDiagPart_asepMatrix hL hr hℓ hα hβ hγ hδ
  have hinv_prob := isProbDist_shockInvDistN hNL (shockAsyms_pos hr hℓ hne hs)
    (fun j ↦ ⟨(shockDensity_bounds hN hs j).1.le, (shockDensity_bounds hN hs j).2.le⟩)
    (fun i ↦ ⟨(shockDensityStar_pos hα hγ hr hℓ i.val).le,
      (shockDensityStar_lt_one hα hγ hr hℓ i.val).le⟩)
  have hinv_stat := vecMul_asepMatrix_shockInvDistN hL hN hr hℓ hne hα hβ hγ hδ hs hρ0 hBM
  exact hW.eq_of_vecMul_eq_zero_of_isIrreducible hIrr hπ_stat hinv_stat
    hπ_prob.sum_eq_one hinv_prob.sum_eq_one

/-- Long-time convergence `(μ^x ᵥ* exp (t • W)) η → shockInvDistN ... η` as `t → ∞` for all
`1 ≤ N ≤ L`. -/
theorem tendsto_vecMul_exp_smul_shockMeasureVec {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N) (hNL : N ≤ L)
    {r ℓ α β γ δ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {ρ : Fin (N + 1) → ℝ} (hs : IsShockStable r ℓ ρ) (hρ0 : ρ 0 = leftDensity r ℓ α γ)
    (hBM : InManifoldBM 1 N r ℓ α β γ δ) (x : ShockConfig L N) (η : SpinConfig L) :
    let ρStar : Fin N → ℝ := fun i ↦ shockDensityStar α γ r ℓ i.val
    Tendsto (fun t : ℝ ↦ (shockMeasureVec x ρ ρStar ᵥ*
        NormedSpace.exp (t • asepMatrix hL r ℓ α β γ δ)) η)
      atTop (𝓝 (shockInvDistN L N (shockAsyms r ℓ ρ) ρ ρStar η)) := by
  intro ρStar
  rcases eq_or_lt_of_le hNL with rfl | hlt
  · have hstat := (vecMul_asepMatrix_blocking_of_inManifoldBM hL hr hℓ hne hα hβ hγ hδ hBM ρ).1
    have hxdef : x = default := Subsingleton.elim x default
    have hconst : ∀ t : ℝ, (shockMeasureVec x ρ ρStar ᵥ*
        NormedSpace.exp (t • asepMatrix hL r ℓ α β γ δ)) η =
        shockInvDistN N N (shockAsyms r ℓ ρ) ρ ρStar η := fun t ↦ by
      have hvec : shockMeasureVec x ρ ρStar ᵥ*
          NormedSpace.exp (t • asepMatrix hL r ℓ α β γ δ) = shockMeasureVec x ρ ρStar := by
        rw [hxdef]
        exact Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hstat t
      have hinv : shockInvDistN N N (shockAsyms r ℓ ρ) ρ ρStar η =
          shockMeasureVec x ρ ρStar η := by
        rw [shockInvDistN_apply, Fintype.sum_unique, hxdef]
        have h1 : shockRevDist (shockAsyms r ℓ ρ) N (default : ShockConfig N N) = 1 := by
          have hp := isProbDist_shockRevDist (L := N) le_rfl (shockAsyms_pos hr hℓ hne hs)
          have hps := hp.sum_eq_one
          rwa [Fintype.sum_unique] at hps
        rw [h1, one_mul]
      rw [hvec, hinv]
    simp_rw [hconst]
    exact tendsto_const_nhds
  · let dL := shockLeftRates r ℓ ρ
    let dR := shockRightRates r ℓ ρ
    let d := shockAsyms r ℓ ρ
    let Q := shockMatrix dL dR L
    have hdL_pos := shockLeftRates_pos hr hℓ hne hs
    have hdR_pos := shockRightRates_pos hr hℓ hne hs
    have hd_pos := shockAsyms_pos hr hℓ hne hs
    have hQ := isMarkovGenerator_shockMatrix (L := L)
      (fun i ↦ (hdL_pos i).le) (fun i ↦ (hdR_pos i).le)
    have hIrr := isIrreducible_offDiagPart_shockMatrix hN hlt hdL_pos hdR_pos
    have hπ_prob := isProbDist_shockRevDist hNL hd_pos
    have hrevQ := isReversibleMeasure_shockMatrix_shockRevDist
      (L := L) (shockAsyms_sq_mul_shockLeftRates hr hℓ hne hs)
    have hR := isReverseDualOperator_nShock_of_isShockStable hL hN hr hℓ hne hα hβ hγ hδ hs hρ0 hBM
    have hR' : IsReverseDualOperator Q (asepMatrix hL r ℓ α β γ δ)
        (Matrix.of fun z ζ ↦ shockRevDist d L z * shockMeasureMatrix (L := L) ρ ρStar z ζ) := by
      have hscale : (Matrix.of fun z ζ ↦ shockRevDist d L z *
            shockMeasureMatrix (L := L) ρ ρStar z ζ) =
          (∑ z : ShockConfig L N, shockRevWeight d z)⁻¹ •
            shockDualityMatrix d ρ ρStar := by
        ext z ζ
        simp [shockDualityMatrix_apply, shockMeasureMatrix_apply, mul_assoc]
      dsimp only at hR
      rw [isReverseDualOperator_iff] at hR
      rw [isReverseDualOperator_iff, hscale, Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg ((∑ z : ShockConfig L N, shockRevWeight d z)⁻¹ • ·) hR
    have : Nonempty (ShockConfig L N) := ⟨x⟩
    have hlim := tendsto_vecMul_exp_smul_of_isIrreducible_of_isReversibleMeasure
      hQ hIrr hπ_prob hrevQ hR' x η
    have hrow : shockMeasureMatrix (L := L) ρ ρStar x = shockMeasureVec x ρ ρStar := by
      ext ζ; rw [shockMeasureMatrix_apply]
    rw [hrow] at hlim
    simpa [shockInvDistN_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hlim

/-- Explicit current-ratio formula for `shockInvDistN` (`1 ≤ N ≤ L`). -/
theorem shockInvDistN_eq_current_ratio {L N : ℕ} (hN : 1 ≤ N) {r ℓ : ℝ} (hne : r ≠ ℓ)
    {ρ : Fin (N + 1) → ℝ} (hρ : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (hstep : ∀ i : Fin N, ρ i.succ ≠ ρ i.castSucc) (ρStar : Fin N → ℝ) (η : SpinConfig L) :
    let d := shockAsyms r ℓ ρ
    let Z := ∑ x : ShockConfig L N, shockRevWeight d x
    shockInvDistN L N d ρ ρStar η =
      Z⁻¹ * ∑ x : ShockConfig L N,
        ((asepCurrent r ℓ (ρ 0)) ^ (-((x.pos ⟨0, hN⟩).val : ℤ)) *
          (∏ i : Fin (N - 1),
            (asepCurrent r ℓ (ρ ⟨i.val + 1, by omega⟩)) ^
              (((x.pos ⟨i.val, by omega⟩).val : ℤ) -
                ((x.pos ⟨i.val + 1, by omega⟩).val : ℤ))) *
          (asepCurrent r ℓ (ρ (Fin.last N))) ^ ((x.pos ⟨N - 1, by omega⟩).val : ℤ)) *
        shockMeasureVec x ρ ρStar η := by
  intro d Z
  rw [shockInvDistN_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only [d]
  rw [shockRevDist_apply, shockRevWeight_eq_current_ratio hN hne hρ hstep x, mul_assoc]

/-- The `Nat.choose L N`-dimensional span of `N`-shock measures is invariant under
`asepHamiltonian`. -/
theorem asepHamiltonian_mulVec_mem_span_nShock {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N)
    {r ℓ α β γ δ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {ρ : Fin (N + 1) → ℝ} (hs : IsShockStable r ℓ ρ) (hρ0 : ρ 0 = leftDensity r ℓ α γ)
    (hBM : InManifoldBM 1 N r ℓ α β γ δ) {v : SpinConfig L → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range fun x : ShockConfig L N ↦
      shockMeasureVec x ρ (fun i ↦ shockDensityStar α γ r ℓ i.val))) :
    asepHamiltonian hL r ℓ α β γ δ *ᵥ v ∈ Submodule.span ℝ (Set.range fun x : ShockConfig L N ↦
      shockMeasureVec x ρ (fun i ↦ shockDensityStar α γ r ℓ i.val)) := by
  have hInt := intertwine_nShock_of_isShockStable hL hN hr hℓ hne hα hβ hγ hδ hs hρ0 hBM
  rw [asepHamiltonian_def, ← Matrix.generatorHamiltonian_def]
  exact Matrix.generatorHamiltonian_mulVec_mem_span_of_intertwine hInt hv

/-- Forward semigroup evolution `exp (-t • asepHamiltonian)` preserves the `N`-shock span, which
has dimension at most `Nat.choose L N`. -/
theorem exp_neg_smul_asepHamiltonian_mulVec_mem_span_nShock {L N : ℕ} (hL : 2 ≤ L) (hN : 1 ≤ N)
    {r ℓ α β γ δ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hne : r ≠ ℓ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {ρ : Fin (N + 1) → ℝ} (hs : IsShockStable r ℓ ρ) (hρ0 : ρ 0 = leftDensity r ℓ α γ)
    (hBM : InManifoldBM 1 N r ℓ α β γ δ) (t : ℝ) {v : SpinConfig L → ℝ}
    (hv : v ∈ Submodule.span ℝ (Set.range fun x : ShockConfig L N ↦
      shockMeasureVec x ρ (fun i ↦ shockDensityStar α γ r ℓ i.val))) :
    NormedSpace.exp (-t • asepHamiltonian hL r ℓ α β γ δ) *ᵥ v ∈
        Submodule.span ℝ (Set.range fun x : ShockConfig L N ↦
          shockMeasureVec x ρ (fun i ↦ shockDensityStar α γ r ℓ i.val)) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun x : ShockConfig L N ↦
          shockMeasureVec x ρ (fun i ↦ shockDensityStar α γ r ℓ i.val))) ≤ Nat.choose L N := by
  have hInt := intertwine_nShock_of_isShockStable hL hN hr hℓ hne hα hβ hγ hδ hs hρ0 hBM
  rw [asepHamiltonian_def, ← Matrix.generatorHamiltonian_def]
  have hres := Matrix.exp_neg_smul_generatorHamiltonian_mulVec_mem_span_of_intertwine hInt t hv
  exact ⟨hres.1, hres.2.2.trans_eq (card_shockConfig L N)⟩

end NShockEvolution

/-! ### 3. Stationary-weight comparison and joint intended-domain witnesses -/

section WitnessesAndErrata

private lemma witness_two_gt_setup :
    asepQ 4 1 = 2 ∧ IsShockStable 4 1 ![1 / 5, 1 / 2, 4 / 5] ∧
      (![1 / 5, 1 / 2, 4 / 5] : Fin 3 → ℝ) 0 = leftDensity 4 1 (6 / 5) (12 / 5) ∧
      InManifoldBM 1 2 4 1 (6 / 5) (6 / 5) (12 / 5) (12 / 5) := by
  have hq : asepQ 4 1 = 2 := by
    rw [asepQ_def, show (4 : ℝ) / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt ((12 / 5 - 6 / 5 + 4 - 1 : ℝ) ^ 2 + 4 * (6 / 5) * (12 / 5)) = 27 / 5 := by
    rw [show (12 / 5 - 6 / 5 + 4 - 1 : ℝ) ^ 2 + 4 * (6 / 5) * (12 / 5) = (27 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hkp : kappaPlus 4 1 (6 / 5) (12 / 5) = 4 := by rw [kappaPlus_def, hsq]; norm_num
  have hkm : kappaMinus 4 1 (6 / 5) (12 / 5) = -1 / 2 := by rw [kappaMinus_def, hsq]; norm_num
  have hs : IsShockStable 4 1 ![1 / 5, 1 / 2, 4 / 5] := fun i ↦ by
    fin_cases i <;>
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩ <;>
      rw [hq, fugacity_def, fugacity_def] <;> norm_num
  have hρ0 : (![1 / 5, 1 / 2, 4 / 5] : Fin 3 → ℝ) 0 = leftDensity 4 1 (6 / 5) (12 / 5) := by
    rw [leftDensity_def, hkp]; norm_num
  have hBM : InManifoldBM 1 2 4 1 (6 / 5) (6 / 5) (12 / 5) (12 / 5) := by
    rw [inManifoldBM_iff, inManifoldB_iff, hkp, hkm, hq]; norm_num
  exact ⟨hq, hs, hρ0, hBM⟩

/-- Stationary mixture weight comparison (`N = 2`): the literal `\label{invmeasN}` weight
`(j_2^{2 x_1} / j_1^{2 x_0}) * j_1^{2 (x_0 - x_1)}` (with the unbound prefactor placed inside
the sum, missing `j_0` and doubling exponents by `2`) differs from the true reversible weight
`j_0^{-x_0} * j_1^{x_0 - x_1} * j_2^{x_1}` at `x = (1, 2)` in `ShockConfig 3 2` under full
standing and boundary-manifold hypotheses (`Theo:Nshockevolution`, see
`Papers/arxiv_2211_02844/README.md` `## Formalization Notes`). -/
theorem erratum_invmeasN_counterexample :
    ∃ (r ℓ α β γ δ : ℝ) (ρ : Fin 3 → ℝ) (x : ShockConfig 3 2),
      0 < r ∧ 0 < ℓ ∧ r ≠ ℓ ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
        IsShockStable r ℓ ρ ∧ ρ 0 = leftDensity r ℓ α γ ∧ InManifoldBM 1 2 r ℓ α β γ δ ∧
        (asepCurrent r ℓ (ρ 0)) ^ (-((x.pos 0).val : ℤ)) *
          (asepCurrent r ℓ (ρ 1)) ^ (((x.pos 0).val : ℤ) - ((x.pos 1).val : ℤ)) *
          (asepCurrent r ℓ (ρ 2)) ^ ((x.pos 1).val : ℤ) ≠
        ((asepCurrent r ℓ (ρ 2)) ^ (2 * ((x.pos 1).val : ℤ)) /
          (asepCurrent r ℓ (ρ 1)) ^ (2 * ((x.pos 0).val : ℤ))) *
          (asepCurrent r ℓ (ρ 1)) ^ (2 * (((x.pos 0).val : ℤ) - ((x.pos 1).val : ℤ))) := by
  let ρ : Fin 3 → ℝ := ![1 / 5, 1 / 2, 4 / 5]
  let x : ShockConfig 3 2 :=
    ⟨fun i ↦ if i = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩, fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def]⟩
  obtain ⟨_, hs, hρ0, hBM⟩ := witness_two_gt_setup
  refine ⟨4, 1, 6 / 5, 6 / 5, 12 / 5, 12 / 5, ρ, x,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hs, hρ0, hBM, ?_⟩
  have hx0 : x.pos 0 = ⟨1, by omega⟩ := rfl
  have hx1 : x.pos 1 = ⟨2, by omega⟩ := rfl
  rw [hx0, hx1]
  simp only [asepCurrent_def]
  norm_num [ρ]

/-- Joint intended-domain witness 1 (`L = 3, N = 1, d_1 = 1, q = 2 > 1`): all single-shock
evolution, uniform stationary mixture, span-invariance, and spectral mode theorems hold
simultaneously at `(r, ℓ, α, β, γ, δ, ρ1) = (4, 1, 2, 2, 2, 2, 2/3)`. -/
theorem shockEvolution_witness_one_eq_one :
    let L : ℕ := 3
    let r : ℝ := 4
    let ℓ : ℝ := 1
    let α : ℝ := 2
    let β : ℝ := 2
    let γ : ℝ := 2
    let δ : ℝ := 2
    let ρ0 := leftDensity r ℓ α γ
    let ρ1 : ℝ := 2 / 3
    let ρStar := shockDensity1 α γ
    let dL := shockJumpLeft r ℓ ρ0 ρ1; let dR := shockJumpRight r ℓ ρ0 ρ1
    let d1 := shockAsym r ℓ ρ0 ρ1
    let w := rwTimeScale dL dR
    ρ0 = 1 / 3 ∧ ρStar = 1 / 2 ∧ d1 = 1 ∧ w = 2 ∧
      IsShockStableStep r ℓ ρ0 ρ1 ∧ InManifoldBM 1 1 r ℓ α β γ δ ∧
      IsReverseDualOperator (rwMatrix dL dR L) (asepMatrix (by omega : 2 ≤ L) r ℓ α β γ δ)
        (rwShockDualityMatrix L d1 ρ0 ρ1 ρStar) ∧
      (∀ η : SpinConfig L, shockInvDist1 L d1 ρ0 ρ1 ρStar η =
        (1 / 3 : ℝ) * ∑ y : Fin L,
          shockMeasureVec ((shockConfigOneEquiv L).symm y) ![ρ0, ρ1] ![ρStar] η) ∧
      (asepHamiltonian (by omega : 2 ≤ L) r ℓ α β γ δ *ᵥ
        (∑ x : Fin L, (d1 ^ x.val * rwModePsi d1 L 1 x) •
          shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar]) =
        (2 : ℝ) • ∑ x : Fin L, (d1 ^ x.val * rwModePsi d1 L 1 x) •
          shockMeasureVec ((shockConfigOneEquiv L).symm x) ![ρ0, ρ1] ![ρStar]) := by
  intro L r ℓ α β γ δ ρ0 ρ1 ρStar dL dR d1 w
  have hsq : Real.sqrt ((2 - 2 + 4 - 1 : ℝ) ^ 2 + 4 * 2 * 2) = 5 := by
    rw [show (2 - 2 + 4 - 1 : ℝ) ^ 2 + 4 * 2 * 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hkp : kappaPlus 4 1 2 2 = 2 := by rw [kappaPlus_def, hsq]; norm_num
  have hkm : kappaMinus 4 1 2 2 = -1 / 2 := by rw [kappaMinus_def, hsq]; norm_num
  have hq : asepQ 4 1 = 2 := by
    rw [asepQ_def, show (4 : ℝ) / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hρ0 : ρ0 = 1 / 3 := by dsimp [ρ0]; rw [leftDensity_def, hkp]; norm_num
  have hρS : ρStar = 1 / 2 := by dsimp [ρStar]; rw [shockDensity1_def]; norm_num
  have hdL : dL = 2 := by
    dsimp [dL]; rw [hρ0, shockJumpLeft_def, asepCurrent_def]; norm_num [r, ℓ, ρ1]
  have hdR : dR = 2 := by
    dsimp [dR]; rw [hρ0, shockJumpRight_def, asepCurrent_def]; norm_num [r, ℓ, ρ1]
  have hd1 : d1 = 1 := by
    dsimp [d1]; rw [shockAsym_def]; change Real.sqrt (dR / dL) = 1; rw [hdL, hdR]; norm_num
  have hw : w = 2 := by
    dsimp [w]; rw [rwTimeScale_def, hdL, hdR, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hstab : IsShockStableStep r ℓ ρ0 ρ1 := by
    refine ⟨by rw [hρ0]; norm_num, by rw [hρ0]; norm_num, by norm_num [ρ1], by norm_num [ρ1], ?_⟩
    rw [hρ0, hq, fugacity_def, fugacity_def]; norm_num [ρ1]
  have hBM : InManifoldBM 1 1 r ℓ α β γ δ := by
    rw [inManifoldBM_iff, inManifoldB_iff, hkp, hkm, hq]; norm_num
  have heig_val : rwEigenval w d1 L 1 = 2 := by
    rw [rwEigenval_def, hw, hd1]
    have hcos : Real.cos (Real.pi * (1 : ℝ) / (3 : ℝ)) = 1 / 2 := by
      rw [mul_one]; exact Real.cos_pi_div_three
    dsimp [L]; norm_num [hcos]
  refine ⟨hρ0, hρS, hd1, hw, hstab, hBM,
    (reverseDual_oneShock_iff (L := 3) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr ⟨hstab, hBM⟩,
    fun η ↦ by dsimp [L]; rw [hd1]; exact shockInvDist1_eq_one 3 ρ0 ρ1 ρStar η, ?_⟩
  have hmode := asepHamiltonian_mulVec_shockMode (L := 3) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hstab hBM 1
  dsimp only [L, ρ0, ρStar, dL, dR, d1, w] at heig_val ⊢
  dsimp only at hmode
  rw [heig_val] at hmode
  exact hmode

/-- Joint intended-domain witness 2 (`L = 3, N = 1, q = 1/2 < 1`): all single-shock results hold
for `r = 1 < ℓ = 4` (`α = β = γ = δ = 2, ρ0 = 2/3, ρ1 = 1/3`). -/
theorem shockEvolution_witness_one_q_lt_one :
    let L : ℕ := 3
    let r : ℝ := 1
    let ℓ : ℝ := 4
    let α : ℝ := 2
    let β : ℝ := 2
    let γ : ℝ := 2
    let δ : ℝ := 2
    let ρ0 := leftDensity r ℓ α γ
    let ρ1 : ℝ := 1 / 3
    let ρStar := shockDensity1 α γ
    asepQ r ℓ < 1 ∧ ρ0 = 2 / 3 ∧ IsShockStableStep r ℓ ρ0 ρ1 ∧ InManifoldBM 1 1 r ℓ α β γ δ ∧
      IsReverseDualOperator (rwMatrix (shockJumpLeft r ℓ ρ0 ρ1) (shockJumpRight r ℓ ρ0 ρ1) L)
        (asepMatrix (by omega : 2 ≤ L) r ℓ α β γ δ)
        (rwShockDualityMatrix L (shockAsym r ℓ ρ0 ρ1) ρ0 ρ1 ρStar) := by
  intro L r ℓ α β γ δ ρ0 ρ1 ρStar
  have hsq : Real.sqrt ((2 - 2 + 1 - 4 : ℝ) ^ 2 + 4 * 2 * 2) = 5 := by
    rw [show (2 - 2 + 1 - 4 : ℝ) ^ 2 + 4 * 2 * 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hkp : kappaPlus 1 4 2 2 = 1 / 2 := by rw [kappaPlus_def, hsq]; norm_num
  have hkm : kappaMinus 1 4 2 2 = -2 := by rw [kappaMinus_def, hsq]; norm_num
  have hq : asepQ 1 4 = 1 / 2 := by
    rw [asepQ_def, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hρ0 : ρ0 = 2 / 3 := by dsimp [ρ0]; rw [leftDensity_def, hkp]; norm_num
  have hstab : IsShockStableStep r ℓ ρ0 ρ1 := by
    refine ⟨by rw [hρ0]; norm_num, by rw [hρ0]; norm_num, by norm_num [ρ1], by norm_num [ρ1], ?_⟩
    rw [hρ0, hq, fugacity_def, fugacity_def]; norm_num [ρ1]
  have hBM : InManifoldBM 1 1 r ℓ α β γ δ := by
    rw [inManifoldBM_iff, inManifoldB_iff, hkp, hkm, hq]; norm_num
  exact ⟨by rw [hq]; norm_num, hρ0, hstab, hBM,
    (reverseDual_oneShock_iff (L := 3) (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr ⟨hstab, hBM⟩⟩

/-- Joint intended-domain witness 3 (`L = 3, N = 2, q = 2 > 1`): `Theo:TRDNshock` and
`Theo:Nshockevolution` hold simultaneously with `d_0 = 5/4 ≠ 1`, `d_1 = 4/5 ≠ 1`. -/
theorem shockEvolution_witness_two_q_gt_one :
    let L : ℕ := 3
    let r : ℝ := 4
    let ℓ : ℝ := 1
    let α : ℝ := 6 / 5
    let β : ℝ := 6 / 5
    let γ : ℝ := 12 / 5
    let δ : ℝ := 12 / 5
    let ρ : Fin 3 → ℝ := ![1 / 5, 1 / 2, 4 / 5]
    let ρStar : Fin 2 → ℝ := fun i ↦ shockDensityStar α γ r ℓ i.val
    1 < asepQ r ℓ ∧ IsShockStable r ℓ ρ ∧ ρ 0 = leftDensity r ℓ α γ ∧
      InManifoldBM 1 2 r ℓ α β γ δ ∧
      IsReverseDualOperator (shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L)
        (asepMatrix (by omega : 2 ≤ L) r ℓ α β γ δ)
        (shockDualityMatrix (shockAsyms r ℓ ρ) ρ ρStar) ∧
      shockInvDistN L 2 (shockAsyms r ℓ ρ) ρ ρStar ᵥ*
        asepMatrix (by omega : 2 ≤ L) r ℓ α β γ δ = 0 := by
  intro L r ℓ α β γ δ ρ ρStar
  obtain ⟨hq, hs, hρ0, hBM⟩ := witness_two_gt_setup
  refine ⟨by rw [hq]; norm_num, hs, hρ0, hBM, ?_, ?_⟩
  · exact isReverseDualOperator_nShock_of_isShockStable (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hs hρ0 hBM
  · exact vecMul_asepMatrix_shockInvDistN (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hs hρ0 hBM

/-- Joint intended-domain witness 4 (`L = 3, N = 2, q = 1/2 < 1`): `Theo:TRDNshock` and
`Theo:Nshockevolution` hold simultaneously for `r = 1 < ℓ = 4`. -/
theorem shockEvolution_witness_two_q_lt_one :
    let L : ℕ := 3
    let r : ℝ := 1
    let ℓ : ℝ := 4
    let α : ℝ := 12 / 5
    let β : ℝ := 12 / 5
    let γ : ℝ := 6 / 5
    let δ : ℝ := 6 / 5
    let ρ : Fin 3 → ℝ := ![4 / 5, 1 / 2, 1 / 5]
    let ρStar : Fin 2 → ℝ := fun i ↦ shockDensityStar α γ r ℓ i.val
    asepQ r ℓ < 1 ∧ IsShockStable r ℓ ρ ∧ ρ 0 = leftDensity r ℓ α γ ∧
      InManifoldBM 1 2 r ℓ α β γ δ ∧
      IsReverseDualOperator (shockMatrix (shockLeftRates r ℓ ρ) (shockRightRates r ℓ ρ) L)
        (asepMatrix (by omega : 2 ≤ L) r ℓ α β γ δ)
        (shockDualityMatrix (shockAsyms r ℓ ρ) ρ ρStar) ∧
      shockInvDistN L 2 (shockAsyms r ℓ ρ) ρ ρStar ᵥ*
        asepMatrix (by omega : 2 ≤ L) r ℓ α β γ δ = 0 := by
  intro L r ℓ α β γ δ ρ ρStar
  have hq : asepQ 1 4 = 1 / 2 := by
    rw [asepQ_def, show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : Real.sqrt ((6 / 5 - 12 / 5 + 1 - 4 : ℝ) ^ 2 + 4 * (12 / 5) * (6 / 5)) = 27 / 5 := by
    rw [show (6 / 5 - 12 / 5 + 1 - 4 : ℝ) ^ 2 + 4 * (12 / 5) * (6 / 5) = (27 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hkp : kappaPlus 1 4 (12 / 5) (6 / 5) = 1 / 4 := by rw [kappaPlus_def, hsq]; norm_num
  have hkm : kappaMinus 1 4 (12 / 5) (6 / 5) = -2 := by rw [kappaMinus_def, hsq]; norm_num
  have hs : IsShockStable r ℓ ρ := fun i ↦ by
    fin_cases i <;>
      refine ⟨by norm_num [ρ], by norm_num [ρ], by norm_num [ρ], by norm_num [ρ], ?_⟩ <;>
      rw [hq, fugacity_def, fugacity_def] <;> norm_num [ρ]
  have hρ0 : ρ 0 = leftDensity r ℓ α γ := by rw [leftDensity_def, hkp]; norm_num [ρ]
  have hBM : InManifoldBM 1 2 r ℓ α β γ δ := by
    rw [inManifoldBM_iff, inManifoldB_iff, hkp, hkm, hq]; norm_num
  refine ⟨by rw [hq]; norm_num, hs, hρ0, hBM, ?_, ?_⟩
  · exact isReverseDualOperator_nShock_of_isShockStable (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hs hρ0 hBM
  · exact vecMul_asepMatrix_shockInvDistN (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hs hρ0 hBM

/-- Joint intended-domain witness 5 (`L = 2, N = 2` blocking measure): at `L = N = 2` on
`InManifoldBM 1 2`, the unique blocking measure is stationary with identically zero bulk current
and satisfies `shockInvDistN = shockMeasureVec default`. -/
theorem shockEvolution_witness_eq_len :
    let L : ℕ := 2
    let r : ℝ := 4
    let ℓ : ℝ := 1
    let α : ℝ := 6 / 5
    let β : ℝ := 6 / 5
    let γ : ℝ := 12 / 5
    let δ : ℝ := 12 / 5
    let ρ : Fin 3 → ℝ := ![1 / 5, 1 / 2, 4 / 5]
    let ρStar : Fin 2 → ℝ := fun i ↦ shockDensityStar α γ r ℓ i.val
    let μ := shockMeasureVec (default : ShockConfig L L) ρ ρStar
    IsShockStable r ℓ ρ ∧ InManifoldBM 1 2 r ℓ α β γ δ ∧
      μ ᵥ* asepMatrix (by omega : 2 ≤ L) r ℓ α β γ δ = 0 ∧
      (∑ η : SpinConfig L, μ η * instCurrBulk r ℓ ⟨0, by omega⟩ (by dsimp; omega) η = 0) ∧
      shockInvDistN L 2 (shockAsyms r ℓ ρ) ρ ρStar = μ := by
  intro L r ℓ α β γ δ ρ ρStar μ
  obtain ⟨_, hs, hρ0, hBM⟩ := witness_two_gt_setup
  have hblk := vecMul_asepMatrix_blocking_of_inManifoldBM (L := 2) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hBM ρ
  refine ⟨hs, hBM, hblk.1, hblk.2.1 ⟨0, by omega⟩ (by dsimp; omega), ?_⟩
  exact (eq_shockInvDistN_of_stationary (L := 2) (N := 2) le_rfl (by omega) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs hρ0 hBM
    (isProbDist_shockMeasureVec _
      (fun j ↦ (shockDensity_bounds (by omega) hs j).1.le)
      (fun j ↦ (shockDensity_bounds (by omega) hs j).2.le)
      (fun i ↦ (shockDensityStar_pos (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) i.val).le)
      (fun i ↦ (shockDensityStar_lt_one (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) i.val).le))
    hblk.1).symm

end WitnessesAndErrata

end Papers.arxiv_2211_02844
