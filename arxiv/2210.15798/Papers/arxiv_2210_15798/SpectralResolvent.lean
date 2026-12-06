module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruigang Wang, Armaghan Zafar, Ian R.
   Manchester, "Model Predictive Control of Spreading Processes via Sparse Resource Allocation",
   arXiv:2210.15798v1, https://arxiv.org/abs/2210.15798. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Papers.arxiv_2210_15798.ExponentialCone

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Radius Monotonicity, Neumann Resolvent, and Stabilizing Rate Set

This module formalizes Assumptions 5 and 7, risk finiteness, and the Lyapunov stability condition
Eq. (17) of Section III-B (`theory.tex:64-95`, `proof.tex:162, 182-190`) of Wang, Zafar,
and Manchester (`arXiv:2210.15798v1`):

## Main declarations
- `SatisfiesAssumption1`: spectral radius condition `\alpha \rho(\overline{A}) < 1`
  (Assumption 5, `theory.tex:64-66`).
- `realSpectralRadius_le_of_entrywiseLe`, `inv_one_sub_smul_nonneg`, `inv_one_sub_smul_mono`:
  elementwise monotonicity of the spectral radius and nonnegative Neumann resolvent
  `(I - \alpha A)^{-1} = \sum_{k=0}^\infty (\alpha A)^k`.
- `linRisk_finite_of_assumption1`: finiteness of the infinite-horizon discounted outbreak risk
  under `SatisfiesAssumption1` (Remark 6, `theory.tex:68-71`).
- `SatisfiesAssumption2`, `stabilizingSet_convex`, `resourceCost_convexOn_stabilizingSet`,
  `stabilizingSet_forward_invariant`, `stabilizingSet_lyapunov_pos`: Assumption 7
  (`theory.tex:73-78`), convexity of `\mathcal{A}` and `\Gamma(\overline{A}, \cdot)`
  (Remark 10, `theory.tex:93-95`), forward invariance, and strict Lyapunov inequality
  `C - (1 - \alpha) C (I - \alpha A)^{-1} > 0` (Remark 8, `theory.tex:80-86`).

## Source correspondence
- `theory.tex`.
- `proof.tex` (lines 162 and 182--190).

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2210_15798

open scoped Matrix

section SpectralAndResolvent

variable {ι : Type*} [Fintype ι]

/-- **Assumption 5** (`theory.tex:64-66`): the discount factor `\alpha` and
unmodified transition matrix `\overline{A}` satisfy `\alpha \rho(\overline{A}) < 1`. -/
@[nolint defsWithUnderscore]
def SatisfiesAssumption1 (E : Finset (ι × ι)) (h : ℝ) (β_high : ι → ι → ℝ)
    (δ_low : ι → ℝ) (α : ℝ) : Prop :=
  α * (sysMatrix E h β_high δ_low).realSpectralRadius < 1

/-- Definitional characterization of `SatisfiesAssumption1`. -/
@[simp]
lemma satisfiesAssumption1_iff (E : Finset (ι × ι)) (h : ℝ) (β_high : ι → ι → ℝ)
    (δ_low : ι → ℝ) (α : ℝ) :
    SatisfiesAssumption1 E h β_high δ_low α ↔
      α * (sysMatrix E h β_high δ_low).realSpectralRadius < 1 := Iff.rfl

/-- Powers of entrywise nonnegative matrices preserve entrywise order `0 ≤ A ≤ B → 0 ≤ A^k ≤ B^k`.
-/
private lemma matrix_pow_entrywiseLe [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : EntrywiseLe 0 A) (hAB : EntrywiseLe A B) (k : ℕ) :
    EntrywiseLe 0 (A ^ k) ∧ EntrywiseLe (A ^ k) (B ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun i j ↦ ?_, fun _ _ ↦ le_rfl⟩
    simp only [pow_zero, Matrix.zero_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    have hB : EntrywiseLe 0 B := hA.trans hAB
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih.1 i m) (hA m j)
    · rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      exact mul_le_mul (ih.2 i m) (hAB m j) (hA m j) (ih.1.trans ih.2 i m)

/-- Entrywise comparison of nonnegative matrices bounds their `l1OpNorm`. -/
private lemma l1OpNorm_le_of_entrywiseLe {A B : Matrix ι ι ℝ}
    (hA : EntrywiseLe 0 A) (hAB : EntrywiseLe A B) :
    A.l1OpNorm ≤ B.l1OpNorm := by
  have hB : EntrywiseLe 0 B := hA.trans hAB
  rw [Matrix.l1OpNorm_eq_sup_sum, Matrix.l1OpNorm_eq_sup_sum]
  exact_mod_cast Finset.sup_mono_fun fun j _ ↦ Finset.sum_le_sum fun i _ ↦ by
    refine NNReal.coe_le_coe.mp ?_
    simp [abs_of_nonneg (hA i j), abs_of_nonneg (hB i j), hAB i j]

/-- Entrywise monotonicity of `Matrix.realSpectralRadius` on nonnegative matrices (`proof.tex:162`,
Berman & Plemmons p. 15): `0 ≤ A ≤ B → \rho(A) ≤ \rho(B)`. -/
theorem realSpectralRadius_le_of_entrywiseLe {A B : Matrix ι ι ℝ}
    (hA : EntrywiseLe 0 A) (hAB : EntrywiseLe A B) :
    A.realSpectralRadius ≤ B.realSpectralRadius := by
  classical
  by_contra hnot
  have hlt : B.realSpectralRadius < A.realSpectralRadius := lt_of_not_ge hnot
  let p : ℝ := (A.realSpectralRadius + B.realSpectralRadius) / 2
  have hpB : B.realSpectralRadius < p := by dsimp [p]; linarith
  have hpA : p < A.realSpectralRadius := by dsimp [p]; linarith
  have hp_pos : 0 < p := lt_of_le_of_lt (Matrix.realSpectralRadius_nonneg B) hpB
  obtain ⟨N, _, hN⟩ := Matrix.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt B hpB
  have hbound : ∀ k ≥ max N 1, ((A ^ k).l1OpNorm) ^ (1 / (k : ℝ)) ≤ p := by
    intro k hk
    have hkN : N ≤ k := le_trans (le_max_left N 1) hk
    have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
    have hk_ne : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le zero_lt_one hk1)
    have hpow_le : (A ^ k).l1OpNorm ≤ p ^ k :=
      le_trans (l1OpNorm_le_of_entrywiseLe (matrix_pow_entrywiseLe hA hAB k).1
        (matrix_pow_entrywiseLe hA hAB k).2) (hN k hkN)
    calc
      ((A ^ k).l1OpNorm) ^ (1 / (k : ℝ))
        ≤ (p ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (Matrix.l1OpNorm_nonneg _) hpow_le (by positivity)
      _ = (p ^ k) ^ ((k : ℝ)⁻¹) := by rw [one_div]
      _ = p := Real.pow_rpow_inv_natCast hp_pos.le hk_ne
  have hlim := le_of_tendsto (Matrix.tendsto_l1OpNorm_pow_one_div_realSpectralRadius A)
    (Filter.eventually_atTop.mpr ⟨max N 1, hbound⟩)
  linarith

/-- Nonnegative scalar homogeneity upper bound
`(α • A).realSpectralRadius ≤ α * A.realSpectralRadius`. -/
lemma realSpectralRadius_smul_le {α : ℝ} (hα : 0 ≤ α) (A : Matrix ι ι ℝ) :
    (α • A).realSpectralRadius ≤ α * A.realSpectralRadius := by
  classical
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp [Matrix.realSpectralRadius_def]
  · by_contra hnot
    have hlt : α * A.realSpectralRadius < (α • A).realSpectralRadius := lt_of_not_ge hnot
    let q : ℝ := ((α • A).realSpectralRadius / α + A.realSpectralRadius) / 2
    have hqA : A.realSpectralRadius < q := by
      have hdiv : A.realSpectralRadius < (α • A).realSpectralRadius / α :=
        (lt_div_iff₀ hα_pos).mpr (by linarith)
      dsimp [q]; linarith
    have hq_pos : 0 < q := lt_of_le_of_lt (Matrix.realSpectralRadius_nonneg A) hqA
    obtain ⟨N, _, hN⟩ := Matrix.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt A hqA
    have hbound : ∀ k ≥ max N 1, (((α • A) ^ k).l1OpNorm) ^ (1 / (k : ℝ)) ≤ α * q := by
      intro k hk
      have hkN : N ≤ k := le_trans (le_max_left N 1) hk
      have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
      have hk_ne : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le zero_lt_one hk1)
      have hsmul_norm : ((α • A) ^ k).l1OpNorm ≤ (α * q) ^ k := by
        rw [smul_pow]
        have h1 : (α ^ k • A ^ k).l1OpNorm ≤ α ^ k * (A ^ k).l1OpNorm := by
          rw [Matrix.l1OpNorm_eq_sup_sum, Matrix.l1OpNorm_eq_sup_sum]
          have hnn : (0 : ℝ) ≤ α ^ k := pow_nonneg hα_pos.le k
          have hnn_eq : ‖α ^ k‖₊ = Real.toNNReal (α ^ k) :=
            NNReal.coe_inj.mp (by simp [abs_of_nonneg hα_pos.le, max_eq_left hnn])
          have hsup_le : (Finset.univ.sup fun j : ι ↦ ∑ i : ι, ‖(α ^ k • A ^ k) i j‖₊) ≤
              Real.toNNReal (α ^ k) * Finset.univ.sup fun j : ι ↦ ∑ i : ι, ‖(A ^ k) i j‖₊ := by
            refine Finset.sup_le fun j _ ↦ ?_
            have hcol_eq : (∑ i : ι, ‖(α ^ k • A ^ k) i j‖₊) =
                Real.toNNReal (α ^ k) * ∑ i : ι, ‖(A ^ k) i j‖₊ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [Matrix.smul_apply, smul_eq_mul, nnNorm_mul, hnn_eq]
            rw [hcol_eq]
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup (f := fun c : ι ↦ ∑ i : ι, ‖(A ^ k) i c‖₊) (Finset.mem_univ j))
              bot_le
          have hcast : (((Finset.univ.sup fun j : ι ↦ ∑ i : ι, ‖(α ^ k • A ^ k) i j‖₊) : NNReal) :
              ℝ) ≤ ((Real.toNNReal (α ^ k) *
                Finset.univ.sup fun j : ι ↦ ∑ i : ι, ‖(A ^ k) i j‖₊ : NNReal) : ℝ) :=
            NNReal.coe_le_coe.mpr hsup_le
          simpa [NNReal.coe_mul, Real.coe_toNNReal _ hnn] using hcast
        rw [mul_pow]
        exact le_trans h1 (mul_le_mul_of_nonneg_left (hN k hkN) (pow_nonneg hα_pos.le k))
      calc
        (((α • A) ^ k).l1OpNorm) ^ (1 / (k : ℝ))
          ≤ ((α * q) ^ k) ^ (1 / (k : ℝ)) :=
            Real.rpow_le_rpow (Matrix.l1OpNorm_nonneg _) hsmul_norm (by positivity)
        _ = ((α * q) ^ k) ^ ((k : ℝ)⁻¹) := by rw [one_div]
        _ = α * q := Real.pow_rpow_inv_natCast (mul_nonneg hα_pos.le hq_pos.le) hk_ne
    have hlim := le_of_tendsto
      (Matrix.tendsto_l1OpNorm_pow_one_div_realSpectralRadius (α • A))
      (Filter.eventually_atTop.mpr ⟨max N 1, hbound⟩)
    have hmul_div : α * ((α • A).realSpectralRadius / α) = (α • A).realSpectralRadius :=
      mul_div_cancel₀ _ hα_pos.ne'
    dsimp [q] at hlim; linarith

/-- Nonnegative scalar homogeneity of `Matrix.realSpectralRadius`:
`(α • A).realSpectralRadius = α * A.realSpectralRadius` for `0 ≤ α`. -/
lemma realSpectralRadius_smul {α : ℝ} (hα : 0 ≤ α) (A : Matrix ι ι ℝ) :
    (α • A).realSpectralRadius = α * A.realSpectralRadius := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp [Matrix.realSpectralRadius_def]
  · have h1 := realSpectralRadius_smul_le hα A
    have h2 := realSpectralRadius_smul_le (inv_nonneg.mpr hα) (α • A)
    rw [inv_smul_smul₀ hα_pos.ne' A] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hα
    rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at h3
    exact le_antisymm h1 h3

/-- Under `SatisfiesAssumption1`, every admissible transition matrix `A` satisfies
`(\alpha A).realSpectralRadius < 1`. -/
lemma realSpectralRadius_smul_sysMatrix_lt_one {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {α : ℝ} (hα : 0 ≤ α) (hasmp1 : SatisfiesAssumption1 E h β_high δ_low α)
    {β : ι → ι → ℝ} {δ : ι → ℝ} (hadm : IsAdmissibleRate E β_low β_high δ_low δ_high β δ) :
    (α • sysMatrix E h β δ).realSpectralRadius < 1 := by
  have hle_mat : EntrywiseLe (sysMatrix E h β δ) (sysMatrix E h β_high δ_low) := by
    rw [sysMatrix_le_iff hE hb.1]
    exact ⟨fun e he ↦ (hadm.1 e he).2, fun i ↦ (hadm.2.2 i).1⟩
  have hrho : (sysMatrix E h β δ).realSpectralRadius ≤
      (sysMatrix E h β_high δ_low).realSpectralRadius :=
    realSpectralRadius_le_of_entrywiseLe (sysMatrix_nonneg hb hadm) hle_mat
  calc
    (α • sysMatrix E h β δ).realSpectralRadius
      ≤ α * (sysMatrix E h β δ).realSpectralRadius := realSpectralRadius_smul_le hα _
    _ ≤ α * (sysMatrix E h β_high δ_low).realSpectralRadius :=
        mul_le_mul_of_nonneg_left hrho hα
    _ < 1 := hasmp1

/-- Entrywise bound `M i j ≤ M.l1OpNorm` for nonnegative `M`. -/
private lemma entry_le_l1OpNorm_of_nonneg {M : Matrix ι ι ℝ} (hM : EntrywiseLe 0 M) (i j : ι) :
    M i j ≤ M.l1OpNorm := by
  have h1 : ‖M i j‖₊ ≤ ∑ r : ι, ‖M r j‖₊ :=
    Finset.single_le_sum (f := fun r : ι ↦ ‖M r j‖₊) (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  have h2 : (∑ r : ι, ‖M r j‖₊) ≤ Finset.univ.sup fun c : ι ↦ ∑ r : ι, ‖M r c‖₊ :=
    Finset.le_sup (f := fun c : ι ↦ ∑ r : ι, ‖M r c‖₊) (Finset.mem_univ j)
  rw [Matrix.l1OpNorm_eq_sup_sum]
  have hcast : ((‖M i j‖₊ : NNReal) : ℝ) ≤
      ((Finset.univ.sup fun c : ι ↦ ∑ r : ι, ‖M r c‖₊ : NNReal) : ℝ) :=
    NNReal.coe_le_coe.mpr (le_trans h1 h2)
  simpa [abs_of_nonneg (hM i j)] using hcast

/-- Entrywise summability and decay to zero of `M ^ k` when `0 ≤ M` and `M.realSpectralRadius < 1`.
-/
lemma summable_pow_entry_of_realSpectralRadius_lt_one [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : EntrywiseLe 0 M) (hr : M.realSpectralRadius < 1) (i j : ι) :
    Summable (fun k : ℕ ↦ (M ^ k) i j) ∧
      Filter.Tendsto (fun k : ℕ ↦ (M ^ k) i j) Filter.atTop (nhds 0) := by
  let p : ℝ := (M.realSpectralRadius + 1) / 2
  have hpM : M.realSpectralRadius < p := by dsimp [p]; linarith
  have hp_lt_one : p < 1 := by dsimp [p]; linarith
  have hp_nonneg : 0 ≤ p := le_trans (Matrix.realSpectralRadius_nonneg M) hpM.le
  obtain ⟨N, _, hN⟩ := Matrix.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt M hpM
  have hdom : ∀ k ≥ N, ‖(M ^ k) i j‖ ≤ p ^ k := fun k hk ↦ by
    have hpow_nn := (matrix_pow_entrywiseLe hM (EntrywiseLe.refl M) k).1 i j
    rw [Real.norm_of_nonneg hpow_nn]
    exact le_trans (entry_le_l1OpNorm_of_nonneg
      (matrix_pow_entrywiseLe hM (EntrywiseLe.refl M) k).1 i j) (hN k hk)
  have hsum_geom : Summable (fun k : ℕ ↦ p ^ k) := summable_geometric_of_lt_one hp_nonneg hp_lt_one
  have hsum : Summable (fun k : ℕ ↦ (M ^ k) i j) :=
    Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ ↦ p ^ k) hsum_geom
      (Filter.eventually_atTop.mpr ⟨N, hdom⟩)
  exact ⟨hsum, hsum.tendsto_atTop_zero⟩

/-- Entrywise Neumann series matrix `\sum_{k=0}^\infty M^k`. -/
@[nolint defsWithUnderscore]
noncomputable def neumannSeries [DecidableEq ι] (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∑' k : ℕ, (M ^ k) i j

/-- Right resolvent identity `(1 - M) * neumannSeries M = 1` for `0 ≤ M`,
`M.realSpectralRadius < 1`. -/
lemma one_sub_mul_neumannSeries [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : EntrywiseLe 0 M) (hr : M.realSpectralRadius < 1) :
    (1 - M) * neumannSeries M = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum_col : ∀ m : ι, Summable (fun k : ℕ ↦ (M ^ k) m j) := fun m ↦
    (summable_pow_entry_of_realSpectralRadius_lt_one hM hr m j).1
  have hlim : Filter.Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
      ∑ m : ι, (1 - M) i m * (M ^ k) m j) Filter.atTop
      (nhds (∑ m : ι, (1 - M) i m * (neumannSeries M) m j)) := by
    have hhas : HasSum (fun k : ℕ ↦ ∑ m : ι, (1 - M) i m * (M ^ k) m j)
        (∑ m : ι, (1 - M) i m * (neumannSeries M) m j) :=
      hasSum_sum fun m _ ↦ (hsum_col m).hasSum.mul_left ((1 - M) i m)
    exact hhas.tendsto_sum_nat
  have htele : ∀ K : ℕ, (∑ k ∈ Finset.range K, ∑ m : ι, (1 - M) i m * (M ^ k) m j) =
      (1 : Matrix ι ι ℝ) i j - (M ^ K) i j := by
    intro K
    have h1 : ∀ k : ℕ, (∑ m : ι, (1 - M) i m * (M ^ k) m j) =
        (M ^ k) i j - (M ^ (k + 1)) i j := fun k ↦ by
      have hmul := congr_fun (congr_fun (sub_mul (1 : Matrix ι ι ℝ) M (M ^ k)) i) j
      rw [one_mul, ← pow_succ', Matrix.mul_apply, Matrix.sub_apply] at hmul
      exact hmul
    simp_rw [h1]
    exact Finset.sum_range_sub' (fun k ↦ (M ^ k) i j) K
  have hlim2 : Filter.Tendsto (fun K : ℕ ↦ (1 : Matrix ι ι ℝ) i j - (M ^ K) i j)
      Filter.atTop (nhds ((1 : Matrix ι ι ℝ) i j)) := by
    simpa using tendsto_const_nhds.sub (summable_pow_entry_of_realSpectralRadius_lt_one hM hr i j).2
  simp_rw [htele] at hlim
  exact tendsto_nhds_unique hlim hlim2

/-- Left resolvent identity `neumannSeries M * (1 - M) = 1` for `0 ≤ M`, `M.realSpectralRadius < 1`.
-/
lemma neumannSeries_mul_one_sub [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : EntrywiseLe 0 M) (hr : M.realSpectralRadius < 1) :
    neumannSeries M * (1 - M) = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum_row : ∀ m : ι, Summable (fun k : ℕ ↦ (M ^ k) i m) := fun m ↦
    (summable_pow_entry_of_realSpectralRadius_lt_one hM hr i m).1
  have hlim : Filter.Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
      ∑ m : ι, (M ^ k) i m * (1 - M) m j) Filter.atTop
      (nhds (∑ m : ι, (neumannSeries M) i m * (1 - M) m j)) := by
    have hhas : HasSum (fun k : ℕ ↦ ∑ m : ι, (M ^ k) i m * (1 - M) m j)
        (∑ m : ι, (neumannSeries M) i m * (1 - M) m j) :=
      hasSum_sum fun m _ ↦ (hsum_row m).hasSum.mul_right ((1 - M) m j)
    exact hhas.tendsto_sum_nat
  have htele : ∀ K : ℕ, (∑ k ∈ Finset.range K, ∑ m : ι, (M ^ k) i m * (1 - M) m j) =
      (1 : Matrix ι ι ℝ) i j - (M ^ K) i j := by
    intro K
    have h1 : ∀ k : ℕ, (∑ m : ι, (M ^ k) i m * (1 - M) m j) =
        (M ^ k) i j - (M ^ (k + 1)) i j := fun k ↦ by
      have hmul := congr_fun (congr_fun (mul_sub (M ^ k) (1 : Matrix ι ι ℝ) M) i) j
      rw [mul_one, ← pow_succ, Matrix.mul_apply, Matrix.sub_apply] at hmul
      exact hmul
    simp_rw [h1]
    exact Finset.sum_range_sub' (fun k ↦ (M ^ k) i j) K
  have hlim2 : Filter.Tendsto (fun K : ℕ ↦ (1 : Matrix ι ι ℝ) i j - (M ^ K) i j)
      Filter.atTop (nhds ((1 : Matrix ι ι ℝ) i j)) := by
    simpa using tendsto_const_nhds.sub (summable_pow_entry_of_realSpectralRadius_lt_one hM hr i j).2
  simp_rw [htele] at hlim
  exact tendsto_nhds_unique hlim hlim2

/-- Exact identification `(1 - M)⁻¹ = neumannSeries M` for `0 ≤ M`, `M.realSpectralRadius < 1`. -/
lemma inv_one_sub_eq_neumannSeries [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : EntrywiseLe 0 M) (hr : M.realSpectralRadius < 1) :
    (1 - M)⁻¹ = neumannSeries M :=
  Matrix.inv_eq_right_inv (one_sub_mul_neumannSeries hM hr)

/-- Nonnegativity `(1 - α • A)⁻¹ ≥ 0` (`proof.tex:162`). -/
lemma inv_one_sub_smul_nonneg [DecidableEq ι] {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {α : ℝ} (hα : 0 ≤ α) (hasmp1 : SatisfiesAssumption1 E h β_high δ_low α)
    {β : ι → ι → ℝ} {δ : ι → ℝ} (hadm : IsAdmissibleRate E β_low β_high δ_low δ_high β δ) :
    EntrywiseLe 0 (1 - α • sysMatrix E h β δ)⁻¹ := by
  have hM : EntrywiseLe 0 (α • sysMatrix E h β δ) := fun i j ↦
    mul_nonneg hα (sysMatrix_nonneg hb hadm i j)
  have hr := realSpectralRadius_smul_sysMatrix_lt_one hE hb hα hasmp1 hadm
  rw [inv_one_sub_eq_neumannSeries hM hr]
  intro i j
  simp only [Matrix.zero_apply, neumannSeries, Matrix.of_apply]
  exact tsum_nonneg fun k ↦ (matrix_pow_entrywiseLe hM (EntrywiseLe.refl _) k).1 i j

/-- Diagonal lower bound `1 ≤ (1 - α • A)⁻¹ i i` (`proof.tex:162`). -/
lemma inv_one_sub_smul_diag_ge_one [DecidableEq ι] {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {α : ℝ} (hα : 0 ≤ α) (hasmp1 : SatisfiesAssumption1 E h β_high δ_low α)
    {β : ι → ι → ℝ} {δ : ι → ℝ} (hadm : IsAdmissibleRate E β_low β_high δ_low δ_high β δ)
    (i : ι) :
    1 ≤ (1 - α • sysMatrix E h β δ)⁻¹ i i := by
  have hM : EntrywiseLe 0 (α • sysMatrix E h β δ) := fun r c ↦
    mul_nonneg hα (sysMatrix_nonneg hb hadm r c)
  have hr := realSpectralRadius_smul_sysMatrix_lt_one hE hb hα hasmp1 hadm
  rw [inv_one_sub_eq_neumannSeries hM hr]
  simp only [neumannSeries, Matrix.of_apply]
  have hsum := (summable_pow_entry_of_realSpectralRadius_lt_one hM hr i i).1
  have hle := hsum.le_tsum 0 fun k _ ↦ (matrix_pow_entrywiseLe hM (EntrywiseLe.refl _) k).1 i i
  simpa using hle

/-- Elementwise monotonicity of `(1 - α • A)⁻¹` with respect to `A` (`proof.tex:162`). -/
lemma inv_one_sub_smul_mono [DecidableEq ι] {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {α : ℝ} (hα : 0 ≤ α) (hasmp1 : SatisfiesAssumption1 E h β_high δ_low α)
    {β₁ β₂ : ι → ι → ℝ} {δ₁ δ₂ : ι → ℝ}
    (hadm₁ : IsAdmissibleRate E β_low β_high δ_low δ_high β₁ δ₁)
    (hadm₂ : IsAdmissibleRate E β_low β_high δ_low δ_high β₂ δ₂)
    (hle : EntrywiseLe (sysMatrix E h β₁ δ₁) (sysMatrix E h β₂ δ₂)) :
    EntrywiseLe (1 - α • sysMatrix E h β₁ δ₁)⁻¹ (1 - α • sysMatrix E h β₂ δ₂)⁻¹ := by
  have hM₁ : EntrywiseLe 0 (α • sysMatrix E h β₁ δ₁) := fun r c ↦
    mul_nonneg hα (sysMatrix_nonneg hb hadm₁ r c)
  have hM₂ : EntrywiseLe 0 (α • sysMatrix E h β₂ δ₂) := fun r c ↦
    mul_nonneg hα (sysMatrix_nonneg hb hadm₂ r c)
  have hM₁₂ : EntrywiseLe (α • sysMatrix E h β₁ δ₁) (α • sysMatrix E h β₂ δ₂) := fun r c ↦
    mul_le_mul_of_nonneg_left (hle r c) hα
  have hr₁ := realSpectralRadius_smul_sysMatrix_lt_one hE hb hα hasmp1 hadm₁
  have hr₂ := realSpectralRadius_smul_sysMatrix_lt_one hE hb hα hasmp1 hadm₂
  rw [inv_one_sub_eq_neumannSeries hM₁ hr₁, inv_one_sub_eq_neumannSeries hM₂ hr₂]
  intro i j
  simp only [neumannSeries, Matrix.of_apply]
  exact (summable_pow_entry_of_realSpectralRadius_lt_one hM₁ hr₁ i j).1.tsum_le_tsum
    (fun k ↦ (matrix_pow_entrywiseLe hM₁ hM₁₂ k).2 i j)
    (summable_pow_entry_of_realSpectralRadius_lt_one hM₂ hr₂ i j).1

/-- **Remark 6** (`theory.tex:68-71`): under `SatisfiesAssumption1`, the
infinite-horizon discounted risk of the linearized spreading process (and hence also of the
nonlinear spreading process) is summable and bounded above by
`C (I - \alpha \overline{A})^{-1} x(0)`. -/
theorem linRisk_finite_of_assumption1 [DecidableEq ι] {E : Finset (ι × ι)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {α : ℝ} (hα : 0 ≤ α)
    (hasmp1 : SatisfiesAssumption1 E h β_high δ_low α)
    {β_seq : ℕ → ι → ι → ℝ} {δ_seq : ℕ → ι → ℝ}
    (hadm : ∀ k, IsAdmissibleRate E β_low β_high δ_low δ_high (β_seq k) (δ_seq k))
    {x0 : ι → ℝ} (hx0 : ∀ i, 0 ≤ x0 i) :
    Summable (fun k : ℕ ↦ α ^ k * (∑ i : ι, c i * linTraj E h β_seq δ_seq x0 k i)) ∧
      risk c α (linTraj E h β_seq δ_seq x0) ≤
        ∑ i : ι, ∑ j : ι, c i * (1 - α • sysMatrix E h β_high δ_low)⁻¹ i j * x0 j := by
  let A_bar := sysMatrix E h β_high δ_low
  let M_bar := α • A_bar
  have hadm_bar := isAdmissibleRate_high hb
  have hA_bar_nn := sysMatrix_nonneg hb hadm_bar
  have hM_bar_nn : EntrywiseLe 0 M_bar := fun i j ↦ mul_nonneg hα (hA_bar_nn i j)
  have hr_bar := realSpectralRadius_smul_sysMatrix_lt_one hE hb hα hasmp1 hadm_bar
  have htraj_bound : ∀ k : ℕ,
      VecLe 0 (linTraj E h β_seq δ_seq x0 k) ∧
        VecLe (linTraj E h β_seq δ_seq x0 k) ((A_bar ^ k) *ᵥ x0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hx0, fun i ↦ ?_⟩
      simp [linTraj_zero]
    | succ k ih =>
      have hA_le : EntrywiseLe (sysMatrix E h (β_seq k) (δ_seq k)) A_bar := by
        rw [sysMatrix_le_iff hE hb.1]
        exact ⟨fun e he ↦ ((hadm k).1 e he).2, fun i ↦ ((hadm k).2.2 i).1⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [linTraj_succ, Matrix.mulVec]
        exact Finset.sum_nonneg fun j _ ↦
          mul_nonneg (sysMatrix_nonneg hb (hadm k) i j) (ih.1 j)
      · rw [linTraj_succ, pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, Matrix.mulVec]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul (hA_le i j) (ih.2 j) (ih.1 j) (hA_bar_nn i j)
  have hpartial : ∀ T : ℕ, partialRisk c α (linTraj E h β_seq δ_seq x0) T ≤
      ∑ i : ι, ∑ j : ι, c i * (1 - M_bar)⁻¹ i j * x0 j := by
    intro T
    rw [partialRisk_def, inv_one_sub_eq_neumannSeries hM_bar_nn hr_bar]
    calc
      ∑ k ∈ Finset.range T, α ^ k * (∑ i : ι, c i * linTraj E h β_seq δ_seq x0 k i)
        ≤ ∑ k ∈ Finset.range T, α ^ k * (∑ i : ι, c i * ((A_bar ^ k) *ᵥ x0) i) := by
          refine Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (pow_nonneg hα k)
          exact mul_le_mul_of_nonneg_left ((htraj_bound k).2 i) (hc i)
      _ = ∑ i : ι, ∑ j : ι, c i * (∑ k ∈ Finset.range T, (M_bar ^ k) i j) * x0 j := by
          dsimp only [M_bar]
          simp_rw [Matrix.mulVec, dotProduct, smul_pow, Matrix.smul_apply, smul_eq_mul,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ i : ι, ∑ j : ι, c i * (neumannSeries M_bar) i j * x0 j := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hsum_ij := (summable_pow_entry_of_realSpectralRadius_lt_one hM_bar_nn hr_bar i j).1
          have hle_ij := hsum_ij.sum_le_tsum (Finset.range T) fun k _ ↦
            (matrix_pow_entrywiseLe hM_bar_nn (EntrywiseLe.refl _) k).1 i j
          simp only [neumannSeries, Matrix.of_apply]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_ij (hc i)) (hx0 j)
  exact summable_and_risk_le_of_partialRisk_le hc hα (fun k ↦ (htraj_bound k).1) hpartial

end SpectralAndResolvent

section StabilizingSetProperties

variable {ι : Type*} [Fintype ι]

/-- **Assumption 7** (`theory.tex:73-78`): the stabilizing rate set `\mathcal{A}`
is nonempty. -/
@[nolint defsWithUnderscore]
def SatisfiesAssumption2 (E : Finset (ι × ι)) (β_low β_high : ι → ι → ℝ)
    (δ_low δ_high c : ι → ℝ) : Prop :=
  (stabilizingSet E β_low β_high δ_low δ_high c).Nonempty

/-- Definitional characterization of `SatisfiesAssumption2`. -/
@[simp]
lemma satisfiesAssumption2_iff (E : Finset (ι × ι)) (β_low β_high : ι → ι → ℝ)
    (δ_low δ_high c : ι → ℝ) :
    SatisfiesAssumption2 E β_low β_high δ_low δ_high c ↔
      (stabilizingSet E β_low β_high δ_low δ_high c).Nonempty := Iff.rfl

/-- Convexity of the stabilizing rate set `\mathcal{A}` (`theory.tex:81, 94`). -/
theorem stabilizingSet_convex (E : Finset (ι × ι)) (β_low β_high : ι → ι → ℝ)
    (δ_low δ_high c : ι → ℝ) :
    Convex ℝ (stabilizingSet E β_low β_high δ_low δ_high c) := by
  rintro ⟨β₁, δ₁⟩ h1 ⟨β₂, δ₂⟩ h2 a b ha hb hab
  simp only [mem_stabilizingSet_iff] at h1 h2 ⊢
  rcases h1 with ⟨hadm₁, hstrict₁⟩
  rcases h2 with ⟨hadm₂, hstrict₂⟩
  refine ⟨⟨fun e he ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩, fun j ↦ ?_⟩
  · dsimp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1' := mul_le_mul_of_nonneg_left (hadm₁.1 e he).1 ha
    have h2' := mul_le_mul_of_nonneg_left (hadm₂.1 e he).1 hb
    have h3' : a * β_low e.1 e.2 + b * β_low e.1 e.2 = β_low e.1 e.2 := by
      calc a * β_low e.1 e.2 + b * β_low e.1 e.2 = (a + b) * β_low e.1 e.2 := by ring
        _ = β_low e.1 e.2 := by rw [hab, one_mul]
    linarith
  · dsimp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1' := mul_le_mul_of_nonneg_left (hadm₁.1 e he).2 ha
    have h2' := mul_le_mul_of_nonneg_left (hadm₂.1 e he).2 hb
    have h3' : a * β_high e.1 e.2 + b * β_high e.1 e.2 = β_high e.1 e.2 := by
      calc a * β_high e.1 e.2 + b * β_high e.1 e.2 = (a + b) * β_high e.1 e.2 := by ring
        _ = β_high e.1 e.2 := by rw [hab, one_mul]
    linarith
  · dsimp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hadm₁.2.1 i j hij, hadm₂.2.1 i j hij]; ring
  · dsimp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1' := mul_le_mul_of_nonneg_left (hadm₁.2.2 i).1 ha
    have h2' := mul_le_mul_of_nonneg_left (hadm₂.2.2 i).1 hb
    have h3' : a * δ_low i + b * δ_low i = δ_low i := by
      calc a * δ_low i + b * δ_low i = (a + b) * δ_low i := by ring
        _ = δ_low i := by rw [hab, one_mul]
    linarith
  · dsimp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1' := mul_le_mul_of_nonneg_left (hadm₁.2.2 i).2 ha
    have h2' := mul_le_mul_of_nonneg_left (hadm₂.2.2 i).2 hb
    have h3' : a * δ_high i + b * δ_high i = δ_high i := by
      calc a * δ_high i + b * δ_high i = (a + b) * δ_high i := by ring
        _ = δ_high i := by rw [hab, one_mul]
    linarith
  · dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum_eq : (∑ i : ι, c i * (a * β₁ i j + b * β₂ i j)) =
        a * (∑ i : ι, c i * β₁ i j) + b * (∑ i : ι, c i * β₂ i j) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hstrict₂ j
    · have h1' : a * (∑ i : ι, c i * β₁ i j) < a * (c j * δ₁ j) :=
        mul_lt_mul_of_pos_left (hstrict₁ j) ha_pos
      have h2' : b * (∑ i : ι, c i * β₂ i j) ≤ b * (c j * δ₂ j) :=
        mul_le_mul_of_nonneg_left (hstrict₂ j).le hb
      linarith [show a * (c j * δ₁ j) + b * (c j * δ₂ j) = c j * (a * δ₁ j + b * δ₂ j) by ring]

/-- Convexity of the resource cost `\Gamma(\overline{A}, \cdot)` on `\mathcal{A}`
(`theory.tex:94`, Remark 10): for nonnegative weights `W`, `(\beta, \delta) \mapsto
\Gamma(\overline{A}, (\beta, \delta))` is convex on `stabilizingSet`. -/
theorem resourceCost_convexOn_stabilizingSet {E : Finset (ι × ι)}
    {h : ℝ} {W : ι → ι → ℝ} (hW : ∀ i j : ι, (i = j ∨ (i, j) ∈ E) → 0 ≤ W i j)
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar) (c : ι → ℝ) :
    ConvexOn ℝ (stabilizingSet E β_low β_high δ_low δ_high c)
      (fun p ↦ resourceCost E W Δ_bar β_high δ_low p.1 p.2) := by
  classical
  refine ⟨stabilizingSet_convex E β_low β_high δ_low δ_high c, ?_⟩
  rintro ⟨β₁, δ₁⟩ h1 ⟨β₂, δ₂⟩ h2 a b ha hb_nn hab
  rcases mem_stabilizingSet_iff.mp h1 with ⟨hadm₁, _⟩
  rcases mem_stabilizingSet_iff.mp h2 with ⟨hadm₂, _⟩
  have hlog_convex : ∀ {u₀ u₁ u₂ : ℝ}, 0 < u₀ → 0 < u₁ → 0 < u₂ →
      Real.log (u₀ / (a * u₁ + b * u₂)) ≤ a * Real.log (u₀ / u₁) + b * Real.log (u₀ / u₂) := by
    intro u₀ u₁ u₂ hu₀ hu₁ hu₂
    have hu12 : 0 < a * u₁ + b * u₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [hb1] using hu₂
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu₁) (mul_nonneg hb_nn hu₂.le)
    have hconc : a * Real.log u₁ + b * Real.log u₂ ≤ Real.log (a * u₁ + b * u₂) := by
      simpa [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 hu₁ hu₂ ha hb_nn hab
    rw [Real.log_div hu₀.ne' hu12.ne', Real.log_div hu₀.ne' hu₁.ne',
      Real.log_div hu₀.ne' hu₂.ne']
    have hconst : a * Real.log u₀ + b * Real.log u₀ = Real.log u₀ := by
      calc a * Real.log u₀ + b * Real.log u₀ = (a + b) * Real.log u₀ := by ring
        _ = Real.log u₀ := by rw [hab, one_mul]
    linarith
  simp only [smul_eq_mul, resourceCost_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hlin : a * (W i j * resourceAlloc E Δ_bar β_high δ_low β₁ δ₁ i j) +
      b * (W i j * resourceAlloc E Δ_bar β_high δ_low β₂ δ₂ i j) =
      W i j * (a * resourceAlloc E Δ_bar β_high δ_low β₁ δ₁ i j +
        b * resourceAlloc E Δ_bar β_high δ_low β₂ δ₂ i j) := by ring
  rw [hlin]
  simp only [resourceAlloc_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hij hmem
  · subst hij
    have hd₀ : 0 < Δ_bar i - δ_low i :=
      sub_pos.mpr (lt_of_le_of_lt (hb.2.2.2.1 i).2.1 (hb.2.2.2.1 i).2.2.1)
    have hd₁ : 0 < Δ_bar i - δ₁ i :=
      sub_pos.mpr (lt_of_le_of_lt (hadm₁.2.2 i).2 (hb.2.2.2.1 i).2.2.1)
    have hd₂ : 0 < Δ_bar i - δ₂ i :=
      sub_pos.mpr (lt_of_le_of_lt (hadm₂.2.2 i).2 (hb.2.2.2.1 i).2.2.1)
    have hcomb : Δ_bar i - (a * δ₁ i + b * δ₂ i) = a * (Δ_bar i - δ₁ i) + b * (Δ_bar i - δ₂ i) := by
      calc Δ_bar i - (a * δ₁ i + b * δ₂ i)
          = (a + b) * Δ_bar i - (a * δ₁ i + b * δ₂ i) := by rw [hab, one_mul]
        _ = a * (Δ_bar i - δ₁ i) + b * (Δ_bar i - δ₂ i) := by ring
    rw [hcomb]
    exact mul_le_mul_of_nonneg_left (hlog_convex hd₀ hd₁ hd₂) (hW i i (Or.inl rfl))
  · have hb₀ : 0 < β_high i j := lt_of_lt_of_le (hb.2.1 (i, j) hmem).1 (hb.2.1 (i, j) hmem).2
    have hb₁ : 0 < β₁ i j := lt_of_lt_of_le (hb.2.1 (i, j) hmem).1 (hadm₁.1 (i, j) hmem).1
    have hb₂ : 0 < β₂ i j := lt_of_lt_of_le (hb.2.1 (i, j) hmem).1 (hadm₂.1 (i, j) hmem).1
    exact mul_le_mul_of_nonneg_left (hlog_convex hb₀ hb₁ hb₂) (hW i j (Or.inr hmem))
  · simp

/-- Forward invariance of `\mathcal{A}` along monotone admissible interventions
`A(k) \in \mathcal{A} \Rightarrow A(k+1) \in \mathcal{A}` (`theory.tex:81`). -/
theorem stabilizingSet_forward_invariant {E : Finset (ι × ι)}
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high : ι → ℝ} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    {β₁ β₂ : ι → ι → ℝ} {δ₁ δ₂ : ι → ℝ}
    (h1 : (β₁, δ₁) ∈ stabilizingSet E β_low β_high δ_low δ_high c)
    (hadm₂ : IsAdmissibleRate E β_low β_high δ_low δ_high β₂ δ₂)
    (hβ_le : ∀ e ∈ E, β₂ e.1 e.2 ≤ β₁ e.1 e.2)
    (hδ_ge : ∀ i, δ₁ i ≤ δ₂ i) :
    (β₂, δ₂) ∈ stabilizingSet E β_low β_high δ_low δ_high c := by
  simp only [mem_stabilizingSet_iff] at h1 ⊢
  rcases h1 with ⟨hadm₁, hstrict₁⟩
  refine ⟨hadm₂, fun j ↦ ?_⟩
  have hsum_le : (∑ i : ι, c i * β₂ i j) ≤ ∑ i : ι, c i * β₁ i j := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hc i)
    by_cases hm : (i, j) ∈ E
    · exact hβ_le (i, j) hm
    · rw [hadm₂.2.1 i j hm, hadm₁.2.1 i j hm]
  have hδ_le : c j * δ₁ j ≤ c j * δ₂ j := mul_le_mul_of_nonneg_left (hδ_ge j) (hc j)
  linarith [hstrict₁ j]

/-- Under `SatisfiesAssumption2`, the lower rate bound `(\underline{\beta}, \overline{\delta})`
belongs to `\mathcal{A}`. -/
lemma low_mem_stabilizingSet_of_assumption2 {E : Finset (ι × ι)} {h : ℝ}
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hasmp2 : SatisfiesAssumption2 E β_low β_high δ_low δ_high c) :
    (β_low, δ_high) ∈ stabilizingSet E β_low β_high δ_low δ_high c := by
  rcases hasmp2 with ⟨⟨β_A, δ_A⟩, hA⟩
  have hA' := hA
  simp only [mem_stabilizingSet_iff] at hA'
  exact stabilizingSet_forward_invariant hc hA (isAdmissibleRate_low hb)
    (fun e he ↦ (hA'.1.1 e he).1) (fun i ↦ (hA'.1.2.2 i).2)

/-- **Lyapunov inequality on `\mathcal{A}`** (Eq. (17), `theory.tex:82-86`,
`proof.tex:182-190`): for any `(\beta, \delta) \in \mathcal{A}` and `0 < \alpha`, the stationary
priority vector `p = C (I - \alpha A)^{-1}` satisfies `C - (1 - \alpha) p > 0` componentwise. -/
theorem stabilizingSet_lyapunov_pos [DecidableEq ι] {E : Finset (ι × ι)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} {α : ℝ} (hα : 0 < α)
    (hasmp1 : SatisfiesAssumption1 E h β_high δ_low α)
    {β : ι → ι → ℝ} {δ : ι → ℝ}
    (hmem : (β, δ) ∈ stabilizingSet E β_low β_high δ_low δ_high c) (j : ι) :
    0 < c j - (1 - α) * (∑ i : ι, c i * (1 - α • sysMatrix E h β δ)⁻¹ i j) := by
  simp only [mem_stabilizingSet_iff] at hmem
  rcases hmem with ⟨hadm, hstrict⟩
  let A := sysMatrix E h β δ
  let M := α • A
  let R := (1 - M)⁻¹
  have hM_nn : EntrywiseLe 0 M := fun r s ↦ mul_nonneg hα.le (sysMatrix_nonneg hb hadm r s)
  have hr := realSpectralRadius_smul_sysMatrix_lt_one hE hb hα.le hasmp1 hadm
  let d : ι → ℝ := fun m ↦ (∑ i : ι, c i * (1 - M) i m) - (1 - α) * c m
  have hd_pos : ∀ m : ι, 0 < d m := by
    intro m
    have hrow : (∑ i : ι, c i * A i m) = c m * (1 - h * δ m) + h * ∑ i : ι, c i * β i m := by
      have hsplit : (∑ i : ι, c i * A i m) =
          c m * A m m + ∑ i ∈ Finset.univ.erase m, c i * A i m :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ c i * A i m) (Finset.mem_univ m)).symm
      rw [hsplit]
      have hdiag : A m m = 1 - h * δ m := by simp [A, sysMatrix_apply]
      have hoff : (∑ i ∈ Finset.univ.erase m, c i * A i m) = h * ∑ i : ι, c i * β i m := by
        rw [Finset.mul_sum]
        have hself0 : c m * β m m = 0 := by
          rw [hadm.2.1 m m (fun hm ↦ hE (m, m) hm rfl), mul_zero]
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ h * (c i * β i m)) (Finset.mem_univ m),
          hself0, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ m := (Finset.mem_erase.mp hi).1
        simp only [A, sysMatrix_apply, hne, ↓reduceIte]
        split_ifs with hmedge
        · ring
        · rw [hadm.2.1 i m hmedge]; ring
      rw [hdiag, hoff]
    have h1M : (∑ i : ι, c i * (1 - M) i m) = c m - α * (∑ i : ι, c i * A i m) := by
      simp only [Matrix.sub_apply, Matrix.one_apply, M, Matrix.smul_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [Finset.mul_sum]
      refine congrArg (c m - ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    dsimp only [d]
    rw [h1M, hrow]
    have hdiff : c m - α * (c m * (1 - h * δ m) + h * ∑ i : ι, c i * β i m) - (1 - α) * c m =
        α * h * (c m * δ m - ∑ i : ι, c i * β i m) := by ring
    rw [hdiff]
    exact mul_pos (mul_pos hα hb.1) (sub_pos.mpr (hstrict m))
  have hR_nn : EntrywiseLe 0 R := inv_one_sub_smul_nonneg hE hb hα.le hasmp1 hadm
  have hR_diag : 1 ≤ R j j := inv_one_sub_smul_diag_ge_one hE hb hα.le hasmp1 hadm j
  have hident : (∑ m : ι, d m * R m j) = c j - (1 - α) * (∑ i : ι, c i * R i j) := by
    have hmulR : (1 - M) * R = 1 := by
      rw [show R = neumannSeries M from inv_one_sub_eq_neumannSeries hM_nn hr]
      exact one_sub_mul_neumannSeries hM_nn hr
    calc
      ∑ m : ι, d m * R m j
        = (∑ i : ι, c i * (∑ m : ι, (1 - M) i m * R m j)) -
            (1 - α) * (∑ m : ι, c m * R m j) := by
          dsimp only [d]
          simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine congrArg₂ (· - ·)
            (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring)
            (congrArg₂ (· - ·) (Finset.sum_congr rfl fun m _ ↦ by ring)
              (Finset.sum_congr rfl fun m _ ↦ by ring))
      _ = (∑ i : ι, c i * (1 : Matrix ι ι ℝ) i j) - (1 - α) * (∑ i : ι, c i * R i j) := by
          refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
          have h1 := congr_fun (congr_fun hmulR i) j
          rw [Matrix.mul_apply] at h1
          rw [h1]
      _ = c j - (1 - α) * (∑ i : ι, c i * R i j) := by
          simp [Matrix.one_apply]
  have hsum_pos : 0 < ∑ m : ι, d m * R m j := by
    have hterm : 0 < d j * R j j := by nlinarith [hd_pos j]
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun m _ ↦ mul_nonneg (hd_pos m).le (hR_nn m j)) (Finset.mem_univ j))
  linarith

end StabilizingSetProperties

end Papers.arxiv_2210_15798
