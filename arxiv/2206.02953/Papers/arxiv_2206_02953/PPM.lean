module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Das, Bernhard Schölkopf, Michael
   Muehlebach, "Sampling without Replacement Leads to Faster Rates in Finite-Sum Minimax
   Optimization", arXiv:2206.02953, https://arxiv.org/abs/2206.02953. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02953.Defs
public import Papers.arxiv_2206_02953.Algorithms
public import Papers.arxiv_2206_02953.UsefulLemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Convergence Analysis of Full-Batch and Without-Replacement PPM

Linearization-based last-iterate convergence guarantees for the Proximal Point Method (PPM) on
finite-sum `l`-Lipschitz, `μ`-strongly monotone operators: full-batch PPM, Random Reshuffling
(PPM-RR), Single Shuffling (PPM-SO), Adversarial Shuffling (PPM-AS), and Incremental Gradient
(PPM-IG) in `arXiv:2206.02953`.

## Main declarations

- **Full-batch PPM**:
  `batchPpm_step_linearization`, `batchPpm_convergence`, `batchPpm_convergence_succ`,
  `batchPpm_convergence_zpow`.
- **Epoch linearization and inverse contraction**:
  `ppm_epoch_contraction_and_residual`.
- **PPM-RR and PPM-SO**:
  `ppm_rr_alpha_convergence`, `ppm_so_alpha_convergence`, `ppm_rr_convergence`,
  `ppm_so_convergence`, `ppm_rr_interpolation_convergence`, `ppm_so_interpolation_convergence`.
- **PPM-AS and PPM-IG**:
  `ppm_as_alpha_convergence`, `ppm_as_alpha_sup_convergence`, `ppm_as_convergence`,
  `ppm_as_sup_convergence`, `ppm_ig_convergence`.

## Source correspondence

From `arXiv:2206.02953` (`supplement.tex`, Section D):

- , , :
  `batchPpm_step_linearization`, `batchPpm_convergence`, `batchPpm_convergence_succ`,
  `batchPpm_convergence_zpow`.
- , :
  `ppm_epoch_contraction_and_residual`, `ppm_rr_alpha_convergence`, `ppm_so_alpha_convergence`,
  `ppm_rr_convergence`, `ppm_so_convergence`, `ppm_rr_interpolation_convergence`,
  `ppm_so_interpolation_convergence`.
- , :
  `ppm_as_alpha_convergence`, `ppm_as_alpha_sup_convergence`, `ppm_as_convergence`,
  `ppm_as_sup_convergence`, `ppm_ig_convergence`.

## Formalization Notes

In `arXiv:2206.02953` (`supplement.tex`,  and
), the logarithmic step-size
`α = min { μ / (5 n l^2), 2 log(‖ν(z₀)‖ √n K / μ) / (μ n K) }` (for PPM-RR/SO) and
`α = min { μ / (5 n l^2), 2 log(‖ν(z₀)‖ K / μ) / (μ n K) }` (for PPM-AS) requires the
log-positivity threshold `1 < ‖avgOperator ω z₀‖ * √n * K / μ` (respectively
`1 < ‖avgOperator ω z₀‖ * K / μ`) so that `α > 0`. Without this threshold, `α ≤ 0` can occur and
the stated bounds fail; see `Papers/arxiv_2206_02953/Counterexamples.lean` and
`README.md#formalization-notes`. The theorems `ppm_rr_convergence`, `ppm_so_convergence`,
`ppm_as_convergence`, `ppm_as_sup_convergence`, and `ppm_ig_convergence` below state the repaired
results with this explicit positivity threshold.
-/

@[expose] public section

open Finset Set
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2206_02953

/-! ### Private Operator, Numerical, and Indexing Helpers -/

section PrivateHelpers

private theorem norm_id_add_smul_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E →L[ℝ] E} {μ c : ℝ} (hμ : 0 ≤ μ) (hc : 0 ≤ c)
    (hmono : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫) (v : E) :
    (1 + c * μ) * ‖v‖ ≤ ‖(ContinuousLinearMap.id ℝ E + c • M) v‖ := by
  have hMv : μ * ‖v‖ ≤ ‖M v‖ := by
    by_cases hv : v = 0
    · subst hv; simp
    · exact le_of_mul_le_mul_right
        (by nlinarith [hmono v, real_inner_le_norm v (M v)]) (norm_pos_iff.2 hv)
  have hMv_sq : (μ * ‖v‖) ^ 2 ≤ ‖M v‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hμ (norm_nonneg v)) hMv 2
  have hsq : ((1 + c * μ) * ‖v‖) ^ 2 ≤ ‖(ContinuousLinearMap.id ℝ E + c • M) v‖ ^ 2 := by
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply]
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hc, real_inner_smul_right, mul_pow]
    nlinarith [hmono v, sq_nonneg c]
  exact (sq_le_sq₀ (mul_nonneg (by nlinarith) (norm_nonneg v)) (norm_nonneg _)).1 hsq

private theorem exists_inverse_of_coercive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (H : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : E, c * ‖v‖ ≤ ‖H v‖) :
    ∃ Hinv : E →L[ℝ] E,
      (∀ v : E, Hinv (H v) = v) ∧ (∀ v : E, H (Hinv v) = v) ∧ ‖Hinv‖ ≤ c⁻¹ := by
  have hinj : Function.Injective H.toLinearMap := fun x y hxy ↦ by
    have hle : c * ‖x - y‖ ≤ 0 := by
      simpa [show H (x - y) = 0 by rw [map_sub]; exact sub_eq_zero.2 hxy] using hcoerc (x - y)
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right hle hc)
      (norm_nonneg _)))
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo H.toLinearMap hinj
  let Hinv : E →L[ℝ] E := e.symm.toLinearMap.toContinuousLinearMap
  have hright : ∀ v : E, H (Hinv v) = v := fun v ↦ e.apply_symm_apply v
  refine ⟨Hinv, fun v ↦ e.symm_apply_apply v, hright,
    ContinuousLinearMap.opNorm_le_bound Hinv (inv_nonneg.2 hc.le) fun w ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left
    (show c * ‖Hinv w‖ ≤ ‖w‖ by simpa [hright w] using hcoerc (Hinv w)) (inv_nonneg.2 hc.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul

private theorem mul_alpha_mu_le_one_fifth {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    (hμ : 0 < μ) (hμl : μ ≤ (l : ℝ)) (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) :
    (n : ℝ) * α * μ ≤ 1 / 5 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hl_pos : 0 < (l : ℝ) := hμ.trans_le hμl
  have hmul := mul_le_mul_of_nonneg_left hα_le (show 0 ≤ (n : ℝ) * μ by positivity)
  have hrhs : (n : ℝ) * μ * (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) = μ ^ 2 / (5 * (l : ℝ) ^ 2) := by
    field_simp [hn_pos.ne', hl_pos.ne']
  have hdiv : μ ^ 2 / (5 * (l : ℝ) ^ 2) ≤ 1 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

private theorem sum_range_mul_pow_sub_one (x : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, x * ((1 + x) ^ (n - (j + 1)) - 1) = (1 + x) ^ n - 1 - (n : ℝ) * x := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']; simp only [Nat.reduceSubDiff]
    rw [Nat.sub_zero, ih]; push_cast; rw [pow_succ]; ring

private theorem exp_two_fifths_le_three_halves : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := by
  have hq := (abs_le.1 (Real.exp_bound (x := (2 / 5 : ℝ)) (n := 3) (by norm_num) (by omega))).2
  have hsum : ∑ m ∈ Finset.range 3, (2 / 5 : ℝ) ^ m / (m.factorial : ℝ) = 37 / 25 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hrem : |(2 / 5 : ℝ)| ^ 3 * ((3 : ℕ).succ / ((3 : ℕ).factorial * (3 : ℕ))) = 16 / 1125 := by
    norm_num [Nat.factorial]
  linarith

private theorem sum_range_succ_nat_cast (m : ℕ) :
    ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem ppm_geom_variance_bound {n K : ℕ} (hn : 0 < n) {μ α B : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hnαμ_le : (n : ℝ) * α * μ ≤ 1 / 5) (hB : 0 ≤ B) :
    2 * α ^ 4 * (K : ℝ) *
        ((∑ k : Fin K, (1 - (n : ℝ) * α * μ / 2) ^ (2 * (K - 1 - k.1))) * B) ≤
      4 * α ^ 3 * (K : ℝ) * B / ((n : ℝ) * μ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set ρ : ℝ := 1 - (n : ℝ) * α * μ / 2 with hρ
  have hρ0 : 0 ≤ ρ := by linarith
  have hr1 : ρ ^ 2 < 1 := by nlinarith [mul_pos (mul_pos hn_pos hα) hμ]
  have hsum_eq : ∑ k : Fin K, ρ ^ (2 * (K - 1 - k.1)) = ∑ m ∈ Finset.range K, (ρ ^ 2) ^ m := by
    have hpow : ∀ k : Fin K, ρ ^ (2 * (K - 1 - k.1)) = (ρ ^ 2) ^ (Fin.revPerm k).1 := fun k ↦ by
      rw [pow_mul, Fin.revPerm_apply, Fin.val_rev]; congr 1; omega
    simp_rw [hpow]
    rw [Equiv.sum_comp Fin.revPerm (fun k : Fin K ↦ (ρ ^ 2) ^ k.1), Fin.sum_univ_eq_sum_range]
  have hgeom : ∑ k : Fin K, ρ ^ (2 * (K - 1 - k.1)) ≤ 2 / ((n : ℝ) * α * μ) := by
    rw [hsum_eq, geom_sum_eq hr1.ne]
    have hden : (n : ℝ) * α * μ / 2 ≤ 1 - ρ ^ 2 := by nlinarith
    have hpos : 0 < (n : ℝ) * α * μ / 2 := by positivity
    have hfrac : ((ρ ^ 2) ^ K - 1) / (ρ ^ 2 - 1) ≤ (1 - ρ ^ 2)⁻¹ := by
      rw [show ((ρ ^ 2) ^ K - 1) / (ρ ^ 2 - 1) = (1 - (ρ ^ 2) ^ K) / (1 - ρ ^ 2) by
        field_simp [sub_ne_zero.2 hr1.ne, (show 1 - ρ ^ 2 ≠ 0 by linarith)]; ring, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg ρ) K]) (by linarith)
    exact hfrac.trans (by simpa [inv_div] using inv_anti₀ hpos hden)
  have hmul : 2 * α ^ 4 * (K : ℝ) * ((∑ k : Fin K, ρ ^ (2 * (K - 1 - k.1))) * B) ≤
      2 * α ^ 4 * (K : ℝ) * ((2 / ((n : ℝ) * α * μ)) * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hB) (by positivity)
  refine hmul.trans_eq ?_
  field_simp [hn_pos.ne', hα.ne', hμ.ne']; ring

private theorem ppmSoIter_eq_ppmWorRun {F : Type*} [AddCommGroup F] [Module ℝ F]
    {n : ℕ} (ω : Fin n → F → F) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : F) (K : ℕ) :
    ppmSoIter ω α τ z₀ K = ppmWorRun ω α (fun _ : Fin K ↦ τ) z₀ := by
  induction K with
  | zero => simp
  | succ K ih => rw [ppmSoIter_succ, ppmWorRun_succ, ih]

private theorem nontrivial_of_norm_avgOperator_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {ω : Fin n → E → E} {zStar z₀ : E}
    (hroot : avgOperator ω zStar = 0) (hpos : 0 < ‖avgOperator ω z₀‖) : Nontrivial E :=
  ⟨⟨z₀, zStar, fun heq ↦ by rw [heq, hroot, norm_zero] at hpos; exact lt_irrefl 0 hpos⟩⟩

end PrivateHelpers

/-! ### Full-Batch PPM -/

section FullBatchPPM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- One-step exact linearization and inverse-operator bound for full-batch PPM: for any
`l`-Lipschitz, `μ`-strongly monotone operator
`ν` with root `z*` and step-size `0 < α < 1 / l`, there exist linear operators `M, Ainv` with
`‖M‖ ≤ l`, `⟪v, M v⟫ ≥ μ ‖v‖^2`, `‖(I + α M) v‖ ≥ (1 + α μ) ‖v‖`, `Ainv (I + α M) = I`,
`‖Ainv‖ ≤ (1 + α μ)⁻¹`, and `ppmImplicitStep ν α z - z* = Ainv (z - z*)`. -/
theorem batchPpm_step_linearization {l : ℝ≥0} {μ α : ℝ} {ν : E → E} {zStar : E}
    (hν_lip : LipschitzWith l ν) (hν_mon : IsStronglyMonotone μ ν)
    (hroot : ν zStar = 0) (hα : 0 < α) (hαl : α * (l : ℝ) < 1) (z : E) :
    ∃ (M Ainv : E →L[ℝ] E),
      ‖M‖ ≤ l ∧
      (∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫) ∧
      (∀ v : E, (1 + α * μ) * ‖v‖ ≤ ‖(ContinuousLinearMap.id ℝ E + α • M) v‖) ∧
      (∀ v : E, Ainv ((ContinuousLinearMap.id ℝ E + α • M) v) = v) ∧
      ‖Ainv‖ ≤ (1 + α * μ)⁻¹ ∧
      ppmImplicitStep ν α z - zStar = Ainv (z - zStar) := by
  let w : E := ppmImplicitStep ν α z
  have hw_eq : w = z - α • ν w := ppmImplicitStep_eq hν_lip hα.le hαl z
  have hμ1 : IsStronglyMonotone μ (avgOperator (fun _ : Fin 1 ↦ ν)) := by
    rwa [show avgOperator (fun _ : Fin 1 ↦ ν) = ν from funext fun x ↦ by simp [avgOperator_apply]]
  obtain ⟨Mfun, hM_norm, hM_eq, _, hM_mono⟩ :=
    exists_simultaneous_linearization (n := 1) Nat.zero_lt_one (ω := fun _ : Fin 1 ↦ ν)
      (fun _ ↦ hν_lip) hμ1 w zStar
  let M : E →L[ℝ] E := Mfun 0
  have hM_mon : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, M v⟫ := fun v ↦ by
    simpa [show ((1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 1, Mfun i = M by simp [M]] using hM_mono v
  have hcoerc := norm_id_add_smul_ge hν_mon.pos.le hα.le hM_mon
  obtain ⟨Ainv, hleft, _, hAinv_norm⟩ := exists_inverse_of_coercive
    (ContinuousLinearMap.id ℝ E + α • M) (by nlinarith [hν_mon.pos]) hcoerc
  have hlin : z - zStar = (ContinuousLinearMap.id ℝ E + α • M) (w - zStar) := by
    have hz : z = w + α • ν w := eq_add_of_sub_eq hw_eq.symm
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
      ← show ν w = M (w - zStar) by simpa [hroot] using hM_eq 0]
    rw [hz]; abel
  exact ⟨M, Ainv, hM_norm 0, hM_mon, hcoerc, hleft, hAinv_norm, by rw [hlin, hleft]⟩

/-- Last-iterate convergence of full-batch PPM:
for an `l`-Lipschitz, `μ`-strongly monotone operator `ν` with root `z*` and step-size
`α = 1 / (2 l)`, every `K : ℕ` satisfies
`‖batchPpmIter ν (1 / (2 l)) z₀ K - z*‖ ^ 2 ≤ ((1 + 1 / (2 (l / μ))) ^ (2 K))⁻¹ ‖z₀ - z*‖ ^ 2`. -/
theorem batchPpm_convergence {l : ℝ≥0} {μ : ℝ} {ν : E → E} {zStar : E}
    (hν_lip : LipschitzWith l ν) (hν_mon : IsStronglyMonotone μ ν)
    (hroot : ν zStar = 0) (z₀ : E) (K : ℕ) :
    ‖batchPpmIter ν (1 / (2 * (l : ℝ))) z₀ K - zStar‖ ^ 2 ≤
      ((1 + 1 / (2 * ((l : ℝ) / μ))) ^ (2 * K))⁻¹ * ‖z₀ - zStar‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [Subsingleton.elim (batchPpmIter ν (1 / (2 * (l : ℝ))) z₀ K) zStar,
      Subsingleton.elim z₀ zStar]; simp
  · have hl_pos : 0 < (l : ℝ) :=
      hν_mon.pos.trans_le (le_of_isStronglyMonotone_lipschitz hν_mon hν_lip)
    set α : ℝ := 1 / (2 * (l : ℝ))
    have hα_pos : 0 < α := by positivity
    have hαl_lt : α * (l : ℝ) < 1 := by
      rw [show α * (l : ℝ) = 1 / 2 by simp only [α]; field_simp [hl_pos.ne']]; norm_num
    have hαμ_eq : α * μ = 1 / (2 * ((l : ℝ) / μ)) := by
      simp only [α]; field_simp [hl_pos.ne', hν_mon.pos.ne']
    have hstep : ∀ z : E, ‖ppmImplicitStep ν α z - zStar‖ ^ 2 ≤
        ((1 + 1 / (2 * ((l : ℝ) / μ))) ^ 2)⁻¹ * ‖z - zStar‖ ^ 2 := fun z ↦ by
      obtain ⟨_, Ainv, _, _, _, _, hAinv_norm, heq⟩ :=
        batchPpm_step_linearization hν_lip hν_mon hroot hα_pos hαl_lt z
      have hnorm : ‖ppmImplicitStep ν α z - zStar‖ ≤ (1 + α * μ)⁻¹ * ‖z - zStar‖ := by
        rw [heq]
        exact (Ainv.le_opNorm _).trans (mul_le_mul_of_nonneg_right hAinv_norm (norm_nonneg _))
      simpa [mul_pow, inv_pow, hαμ_eq] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    induction K with
    | zero => simp
    | succ k ih =>
      rw [batchPpmIter_succ]
      calc ‖ppmImplicitStep ν α (batchPpmIter ν α z₀ k) - zStar‖ ^ 2
          ≤ ((1 + 1 / (2 * ((l : ℝ) / μ))) ^ 2)⁻¹ * ‖batchPpmIter ν α z₀ k - zStar‖ ^ 2 := hstep _
        _ ≤ ((1 + 1 / (2 * ((l : ℝ) / μ))) ^ 2)⁻¹ *
              (((1 + 1 / (2 * ((l : ℝ) / μ))) ^ (2 * k))⁻¹ * ‖z₀ - zStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((1 + 1 / (2 * ((l : ℝ) / μ))) ^ (2 * (k + 1)))⁻¹ * ‖z₀ - zStar‖ ^ 2 := by
            rw [← mul_assoc, ← mul_inv, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by omega]

/-- `K + 1`-iterate form of `batchPpm_convergence` matching the indexing `z_{K+1}` in
. -/
theorem batchPpm_convergence_succ {l : ℝ≥0} {μ : ℝ} {ν : E → E} {zStar : E}
    (hν_lip : LipschitzWith l ν) (hν_mon : IsStronglyMonotone μ ν)
    (hroot : ν zStar = 0) (z₀ : E) (K : ℕ) :
    ‖batchPpmIter ν (1 / (2 * (l : ℝ))) z₀ (K + 1) - zStar‖ ^ 2 ≤
      ((1 + 1 / (2 * ((l : ℝ) / μ))) ^ (2 * K))⁻¹ * ‖z₀ - zStar‖ ^ 2 := by
  have hμ0 : 0 < μ := hν_mon.pos
  have hbase : 1 ≤ 1 + 1 / (2 * ((l : ℝ) / μ)) := by
    have : 0 ≤ 1 / (2 * ((l : ℝ) / μ)) := by positivity
    linarith
  have hinv : ((1 + 1 / (2 * ((l : ℝ) / μ))) ^ (2 * (K + 1)))⁻¹ ≤
      ((1 + 1 / (2 * ((l : ℝ) / μ))) ^ (2 * K))⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hbase (by omega))
  exact (batchPpm_convergence hν_lip hν_mon hroot z₀ (K + 1)).trans
    (mul_le_mul_of_nonneg_right hinv (sq_nonneg _))

/-- Integer-exponent (`zpow`) form of `batchPpm_convergence`. -/
theorem batchPpm_convergence_zpow {l : ℝ≥0} {μ : ℝ} {ν : E → E} {zStar : E}
    (hν_lip : LipschitzWith l ν) (hν_mon : IsStronglyMonotone μ ν)
    (hroot : ν zStar = 0) (z₀ : E) (K : ℕ) :
    ‖batchPpmIter ν (1 / (2 * (l : ℝ))) z₀ K - zStar‖ ^ 2 ≤
      (1 + 1 / (2 * ((l : ℝ) / μ))) ^ (-(2 * (K : ℤ))) * ‖z₀ - zStar‖ ^ 2 := by
  rw [zpow_neg, show (2 * (K : ℤ)) = ((2 * K : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  exact batchPpm_convergence hν_lip hν_mon hroot z₀ K

end FullBatchPPM

/-! ### Epoch Linearization and Inverse Contraction (Steps 1–2) -/

section EpochLinearization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem ppm_reversed_iter_linearization {n : ℕ} {l : ℝ≥0} {α : ℝ}
    {ω : Fin n → E → E} {zStar : E} (hω : ∀ i, LipschitzWith l (ω i))
    (hα : 0 < α) (hαl : α * (l : ℝ) < 1) (τ : Equiv.Perm (Fin n)) (z₀ : E)
    {M : Fin n → E →L[ℝ] E}
    (hM_eq : ∀ i, ω i (ppmEpoch ω α τ z₀) - ω i zStar = M i (ppmEpoch ω α τ z₀ - zStar))
    {J : ℕ → E →L[ℝ] E}
    (hJ_eq : ∀ k (hk : k < n),
      ω (revPerm τ ⟨k, hk⟩) (ppmInnerIter ω α τ z₀ (n - k)) -
        ω (revPerm τ ⟨k, hk⟩) (ppmEpoch ω α τ z₀) =
      J k (ppmInnerIter ω α τ z₀ (n - k) - ppmEpoch ω α τ z₀))
    {k : ℕ} (hk : k ≤ n) :
    ppmInnerIter ω α τ z₀ (n - k) - zStar =
      (ContinuousLinearMap.id ℝ E +
        α • ∑ j ∈ Finset.range k,
          (revProd (fun t ↦ ContinuousLinearMap.id ℝ E + α • J t) (j + 1) k).comp
            (if hj : j < n then M (revPerm τ ⟨j, hj⟩) else 0))
        (ppmEpoch ω α τ z₀ - zStar) +
      α • ∑ j ∈ Finset.range k,
        revProd (fun t ↦ ContinuousLinearMap.id ℝ E + α • J t) (j + 1) k
          (if hj : j < n then ω (revPerm τ ⟨j, hj⟩) zStar else 0) := by
  let u : ℕ → E := fun m ↦ ppmInnerIter ω α τ z₀ (n - m)
  let F : ℕ → E →L[ℝ] E := fun t ↦ ContinuousLinearMap.id ℝ E + α • J t
  let Mrev : ℕ → E →L[ℝ] E := fun j ↦ if hj : j < n then M (revPerm τ ⟨j, hj⟩) else 0
  let bvec : ℕ → E := fun j ↦ if hj : j < n then ω (revPerm τ ⟨j, hj⟩) zStar else 0
  change u k - zStar =
    (ContinuousLinearMap.id ℝ E +
      α • ∑ j ∈ Finset.range k, (revProd F (j + 1) k).comp (Mrev j)) (ppmEpoch ω α τ z₀ - zStar) +
    α • ∑ j ∈ Finset.range k, revProd F (j + 1) k (bvec j)
  induction k with
  | zero => simp [u, ppmEpoch_def]
  | succ k ih =>
    have hk_lt : k < n := by omega
    have hih := ih hk_lt.le
    have hτ_eq : τ ⟨n - 1 - k, by omega⟩ = revPerm τ ⟨k, hk_lt⟩ := by
      rw [revPerm_apply]; congr 1; ext; simp [Fin.val_rev]; omega
    have hstep_imp : u k = ppmImplicitStep (ω (revPerm τ ⟨k, hk_lt⟩)) α (u (k + 1)) := by
      change ppmInnerIter ω α τ z₀ (n - k) =
        ppmImplicitStep (ω (revPerm τ ⟨k, hk_lt⟩)) α (ppmInnerIter ω α τ z₀ (n - (k + 1)))
      rw [show n - k = (n - 1 - k) + 1 by omega, show n - (k + 1) = n - 1 - k by omega,
        ppmInnerIter_succ_of_lt _ _ _ _ (by omega : n - 1 - k < n), ← hτ_eq]
    have hback : u (k + 1) = u k + α • ω (revPerm τ ⟨k, hk_lt⟩) (u k) := by
      have hfix := ppmImplicitStep_eq (hω (revPerm τ ⟨k, hk_lt⟩)) hα.le hαl (u (k + 1))
      rw [← hstep_imp] at hfix; exact eq_add_of_sub_eq hfix.symm
    have hω_decomp : ω (revPerm τ ⟨k, hk_lt⟩) (u k) =
        bvec k + Mrev k (ppmEpoch ω α τ z₀ - zStar) +
          J k ((u k - zStar) - (ppmEpoch ω α τ z₀ - zStar)) := by
      have h1 : Mrev k (ppmEpoch ω α τ z₀ - zStar) =
          ω (revPerm τ ⟨k, hk_lt⟩) (ppmEpoch ω α τ z₀) - bvec k := by
        simp only [Mrev, bvec, hk_lt, ↓reduceDIte]; exact (hM_eq (revPerm τ ⟨k, hk_lt⟩)).symm
      have h2 : J k ((u k - zStar) - (ppmEpoch ω α τ z₀ - zStar)) =
          ω (revPerm τ ⟨k, hk_lt⟩) (u k) - ω (revPerm τ ⟨k, hk_lt⟩) (ppmEpoch ω α τ z₀) := by
        rw [show (u k - zStar) - (ppmEpoch ω α τ z₀ - zStar) = u k - ppmEpoch ω α τ z₀ by abel]
        exact (hJ_eq k hk_lt).symm
      rw [h1, h2]; abel
    have hrec : u (k + 1) - zStar =
        F k (u k - zStar) + α • (Mrev k - J k) (ppmEpoch ω α τ z₀ - zStar) + α • bvec k := by
      rw [hback, hω_decomp]
      simp only [F, add_apply, sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub]
      module
    have hF_comp : ∀ j ∈ Finset.range k,
        (F k).comp (revProd F (j + 1) k) = revProd F (j + 1) (k + 1) := fun j hj ↦
      (revProd_succ_right F (Nat.succ_le_of_lt (Finset.mem_range.1 hj))).symm
    have hH_step : (F k).comp (ContinuousLinearMap.id ℝ E +
          α • ∑ j ∈ Finset.range k, (revProd F (j + 1) k).comp (Mrev j)) + α • (Mrev k - J k) =
        ContinuousLinearMap.id ℝ E +
          α • ∑ j ∈ Finset.range (k + 1), (revProd F (j + 1) (k + 1)).comp (Mrev j) := by
      ext v
      rw [Finset.sum_range_succ, revProd_self, ContinuousLinearMap.id_comp]
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, sum_apply, map_add, map_smul, map_sum]
      rw [Finset.sum_congr rfl fun j hj ↦ show F k ((revProd F (j + 1) k) (Mrev j v)) =
          (revProd F (j + 1) (k + 1)) (Mrev j v) by
        rw [← ContinuousLinearMap.comp_apply, hF_comp j hj]]
      simp only [F, add_apply, ContinuousLinearMap.id_apply, smul_apply]; module
    have hr_step : F k (α • ∑ j ∈ Finset.range k, revProd F (j + 1) k (bvec j)) + α • bvec k =
        α • ∑ j ∈ Finset.range (k + 1), revProd F (j + 1) (k + 1) (bvec j) := by
      rw [map_smul, map_sum, Finset.sum_range_succ, smul_add, revProd_self,
        ContinuousLinearMap.id_apply]
      congr 2
      exact Finset.sum_congr rfl fun j hj ↦ by rw [← ContinuousLinearMap.comp_apply, hF_comp j hj]
    rw [hrec, hih, map_add, ← hr_step, ← hH_step]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply]; abel

/-- One-epoch linearized update rule, coercive lower bound, inverse contraction, and residual norm
bound for without-replacement PPM (Steps 1–2 of  and
), valid for any permutation `τ : Equiv.Perm (Fin n)`. -/
theorem ppm_epoch_contraction_and_residual {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hμl : μ ≤ (l : ℝ))
    (hα : 0 < α) (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
    (τ : Equiv.Perm (Fin n)) (z₀ : E) :
    ∃ (H Hinv : E →L[ℝ] E) (r : E),
      z₀ - zStar = H (ppmEpoch ω α τ z₀ - zStar) + α ^ 2 • r ∧
      (∀ v : E, (1 + 3 * (n : ℝ) * α * μ / 4) * ‖v‖ ≤ ‖H v‖) ∧
      (∀ v : E, Hinv (H v) = v) ∧
      ppmEpoch ω α τ z₀ - zStar = Hinv (z₀ - zStar - α ^ 2 • r) ∧
      ‖Hinv‖ ≤ 1 - (n : ℝ) * α * μ / 2 ∧
      ‖r‖ ≤ (l : ℝ) * Real.exp (1 / 5) *
        ∑ i ∈ Finset.range (n - 1),
          ‖∑ j ∈ Finset.range (i + 1),
            if h : j < n then ω (revPerm τ ⟨j, h⟩) zStar else 0‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl_pos : 0 < (l : ℝ) := hμ.pos.trans_le hμl
  have hnαl_le : (n : ℝ) * α * (l : ℝ) ≤ 1 / 5 := by
    have hmul := mul_le_mul_of_nonneg_left hα_le (show 0 ≤ (n : ℝ) * (l : ℝ) by positivity)
    have hrhs : (n : ℝ) * (l : ℝ) * (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) = μ / (5 * (l : ℝ)) := by
      field_simp [hn_pos.ne', hl_pos.ne']
    have hdiv : μ / (5 * (l : ℝ)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hαl_lt : α * (l : ℝ) < 1 := by
    nlinarith [mul_nonneg hα.le l.coe_nonneg]
  have hnαμ_le : (n : ℝ) * α * μ ≤ 1 / 5 := mul_alpha_mu_le_one_fifth hn hμ.pos hμl hα_le
  have hrem_le : (5 / 4 : ℝ) * ((n : ℝ) * (α * (l : ℝ))) ^ 2 ≤ (n : ℝ) * α * μ / 4 := by
    have h1 : (n : ℝ) * α * (l : ℝ) ^ 2 ≤ μ / 5 := by
      have hmul := mul_le_mul_of_nonneg_left hα_le (show 0 ≤ (n : ℝ) * (l : ℝ) ^ 2 by positivity)
      have hrhs : (n : ℝ) * (l : ℝ) ^ 2 * (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) = μ / 5 := by
        field_simp [hn_pos.ne', hl_pos.ne']
      linarith
    rw [show ((n : ℝ) * (α * (l : ℝ))) ^ 2 = ((n : ℝ) * α) * ((n : ℝ) * α * (l : ℝ) ^ 2) by ring]
    nlinarith [mul_nonneg hn_pos.le hα.le]
  obtain ⟨M, hM_norm, hM_eq, _, hM_avg_mono⟩ :=
    exists_simultaneous_linearization hn hω hμ (ppmEpoch ω α τ z₀) zStar
  have hJ_ex : ∀ k : ℕ, ∃ A : E →L[ℝ] E, ‖A‖ ≤ l ∧
      ∀ hk : k < n,
        ω (revPerm τ ⟨k, hk⟩) (ppmInnerIter ω α τ z₀ (n - k)) -
          ω (revPerm τ ⟨k, hk⟩) (ppmEpoch ω α τ z₀) =
        A (ppmInnerIter ω α τ z₀ (n - k) - ppmEpoch ω α τ z₀) := fun k ↦ by
    by_cases hk : k < n
    · obtain ⟨A, hAn, hAe⟩ := exists_linearization_of_lipschitz (hω (revPerm τ ⟨k, hk⟩))
        (ppmInnerIter ω α τ z₀ (n - k)) (ppmEpoch ω α τ z₀)
      exact ⟨A, hAn, fun _ ↦ hAe⟩
    · exact ⟨0, by simp, fun hk' ↦ absurd hk' hk⟩
  choose J hJ_norm hJ_eq using hJ_ex
  let F : ℕ → E →L[ℝ] E := fun t ↦ ContinuousLinearMap.id ℝ E + α • J t
  let Mrev : ℕ → E →L[ℝ] E := fun j ↦ if hj : j < n then M (revPerm τ ⟨j, hj⟩) else 0
  let bvec : ℕ → E := fun j ↦ if hj : j < n then ω (revPerm τ ⟨j, hj⟩) zStar else 0
  let H : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E + α • ∑ j ∈ Finset.range n, (revProd F (j + 1) n).comp (Mrev j)
  let r : E := ∑ i ∈ Finset.range (n - 1),
    revProd F (i + 2) n (J (i + 1) (∑ j ∈ Finset.range (i + 1), bvec j))
  have hb_sum : ∑ j ∈ Finset.range n, bvec j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range bvec,
      Finset.sum_congr rfl fun j _ ↦ show bvec j.1 = ω (revPerm τ j) zStar by simp [bvec, j.2],
      sum_perm_eq_nsmul_avgOperator hn ω (revPerm τ) zStar, hroot, smul_zero]
  have hsbp : α • ∑ j ∈ Finset.range n, revProd F (j + 1) n (bvec j) = α ^ 2 • r := by
    rw [show ∑ j ∈ Finset.range n, revProd F (j + 1) n (bvec j) =
        (∑ j ∈ Finset.range n, bvec j) + α • r from sum_revProd_add_smul_eq J bvec α n,
      hb_sum, zero_add, smul_smul, sq]
  have hlin : z₀ - zStar = H (ppmEpoch ω α τ z₀ - zStar) + α ^ 2 • r := by
    have hraw := ppm_reversed_iter_linearization hω hα hαl_lt τ z₀ hM_eq hJ_eq le_rfl
    rw [Nat.sub_self, ppmInnerIter_zero] at hraw
    exact hraw.trans (by rw [hsbp])
  let Mavg : E →L[ℝ] E := (n : ℝ)⁻¹ • ∑ i : Fin n, M i
  let R : E →L[ℝ] E :=
    α • ∑ j ∈ Finset.range n, (revProd F (j + 1) n - ContinuousLinearMap.id ℝ E).comp (Mrev j)
  have hMrev_sum : ∑ j ∈ Finset.range n, Mrev j = (n : ℝ) • Mavg := by
    rw [← Fin.sum_univ_eq_sum_range Mrev,
      Finset.sum_congr rfl fun j _ ↦ show Mrev j.1 = M (revPerm τ j) by simp [Mrev, j.2],
      Equiv.sum_comp (revPerm τ) M]
    simp [Mavg, smul_smul, mul_inv_cancel₀ hn_pos.ne']
  have hH_decomp : H = (ContinuousLinearMap.id ℝ E + ((n : ℝ) * α) • Mavg) + R := by
    ext v
    have hsplit : ∑ j ∈ Finset.range n, (revProd F (j + 1) n).comp (Mrev j) =
        (∑ j ∈ Finset.range n, Mrev j) +
          ∑ j ∈ Finset.range n,
            (revProd F (j + 1) n - ContinuousLinearMap.id ℝ E).comp (Mrev j) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ext w; simp
    simp only [H, R, hsplit, hMrev_sum, smul_add, smul_smul, add_apply, smul_apply,
      mul_comm α (n : ℝ)]
    abel
  have hR_norm : ‖R‖ ≤ (n : ℝ) * α * μ / 4 := by
    have hterm : ∀ j ∈ Finset.range n,
        ‖(revProd F (j + 1) n - ContinuousLinearMap.id ℝ E).comp (Mrev j)‖ ≤
          ((1 + α * (l : ℝ)) ^ (n - (j + 1)) - 1) * (l : ℝ) := fun j hj ↦ by
      have hP_sub : ‖revProd F (j + 1) n - ContinuousLinearMap.id ℝ E‖ ≤
          (1 + α * (l : ℝ)) ^ (n - (j + 1)) - 1 := by
        simpa [F, abs_of_pos hα] using
          revProd_add_smul_sub_id_norm_le (A := J) (c := α) (l := (l : ℝ)) l.coe_nonneg
            (a := j + 1) (b := n) (fun t _ _ ↦ hJ_norm t)
      have hMj : ‖Mrev j‖ ≤ (l : ℝ) := by
        simp only [Mrev, Finset.mem_range.1 hj, ↓reduceDIte]; exact hM_norm _
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hP_sub hMj (norm_nonneg _)
          (sub_nonneg.2 (one_le_pow₀ (by nlinarith [hα.le, l.coe_nonneg]))))
    have hR1 : ‖R‖ ≤
        α * ∑ j ∈ Finset.range n, ((1 + α * (l : ℝ)) ^ (n - (j + 1)) - 1) * (l : ℝ) := by
      rw [show R = α • ∑ j ∈ Finset.range n,
          (revProd F (j + 1) n - ContinuousLinearMap.id ℝ E).comp (Mrev j) from rfl,
        norm_smul, Real.norm_of_nonneg hα.le]
      exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) hα.le
    have hR2 : α * ∑ j ∈ Finset.range n, ((1 + α * (l : ℝ)) ^ (n - (j + 1)) - 1) * (l : ℝ) =
        (1 + α * (l : ℝ)) ^ n - 1 - (n : ℝ) * (α * (l : ℝ)) := by
      rw [Finset.mul_sum, ← sum_range_mul_pow_sub_one (α * (l : ℝ)) n]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hR3 := pow_one_add_sub_one_sub_mul_le (mul_nonneg hα.le l.coe_nonneg)
      (show (n : ℝ) * (α * (l : ℝ)) ≤ 1 / 5 by linarith)
    linarith
  have hcoerc : ∀ v : E, (1 + 3 * (n : ℝ) * α * μ / 4) * ‖v‖ ≤ ‖H v‖ := fun v ↦ by
    have hbase := norm_id_add_smul_ge hμ.pos.le (show 0 ≤ (n : ℝ) * α by positivity) hM_avg_mono v
    have htri : ‖(ContinuousLinearMap.id ℝ E + ((n : ℝ) * α) • Mavg) v‖ ≤ ‖H v‖ + ‖R v‖ := by
      rw [show (ContinuousLinearMap.id ℝ E + ((n : ℝ) * α) • Mavg) v = H v - R v by
        simp only [hH_decomp, add_apply]; abel]
      exact norm_sub_le (H v) (R v)
    have hRv := (R.le_opNorm v).trans (mul_le_mul_of_nonneg_right hR_norm (norm_nonneg v))
    nlinarith
  have hc_pos : 0 < 1 + 3 * (n : ℝ) * α * μ / 4 := by nlinarith [hμ.pos, hn_pos, hα]
  obtain ⟨Hinv, hleft, _, hHinv_norm⟩ := exists_inverse_of_coercive H hc_pos hcoerc
  have hHinv_le : ‖Hinv‖ ≤ 1 - (n : ℝ) * α * μ / 2 := by
    refine hHinv_norm.trans ?_
    rw [inv_le_comm₀ hc_pos (by nlinarith : 0 < 1 - (n : ℝ) * α * μ / 2),
      inv_le_iff_one_le_mul₀ (by nlinarith : 0 < 1 - (n : ℝ) * α * μ / 2)]
    nlinarith [mul_pos (mul_pos hn_pos hα) hμ.pos]
  have hinv_eq : ppmEpoch ω α τ z₀ - zStar = Hinv (z₀ - zStar - α ^ 2 • r) := by
    rw [show z₀ - zStar - α ^ 2 • r = H (ppmEpoch ω α τ z₀ - zStar) by rw [hlin]; abel, hleft]
  have hr_norm : ‖r‖ ≤ (l : ℝ) * Real.exp (1 / 5) *
      ∑ i ∈ Finset.range (n - 1), ‖∑ j ∈ Finset.range (i + 1), bvec j‖ := by
    have hP_norm : ∀ i : ℕ, ‖revProd F (i + 2) n‖ ≤ Real.exp (1 / 5) := fun i ↦ by
      have h1 : ‖revProd F (i + 2) n‖ ≤ (1 + α * (l : ℝ)) ^ (n - (i + 2)) :=
        revProd_norm_le_pow fun t _ _ ↦ by
          calc ‖F t‖ ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖α • J t‖ := norm_add_le _ _
            _ ≤ 1 + α * ‖J t‖ := by
                rw [norm_smul, Real.norm_of_nonneg hα.le]
                exact add_le_add ContinuousLinearMap.norm_id_le le_rfl
            _ ≤ 1 + α * (l : ℝ) := by gcongr; exact hJ_norm t
      have h2 := pow_le_pow_right₀ (by nlinarith [hα.le, l.coe_nonneg] : 1 ≤ 1 + α * (l : ℝ))
        (Nat.sub_le n (i + 2))
      have h3 : (1 + α * (l : ℝ)) ^ n ≤ Real.exp (1 / 5) := by
        calc (1 + α * (l : ℝ)) ^ n
            ≤ (Real.exp (α * (l : ℝ))) ^ n :=
              pow_le_pow_left₀ (by nlinarith [hα.le, l.coe_nonneg])
                (by linarith [Real.add_one_le_exp (α * (l : ℝ))]) n
          _ = Real.exp ((n : ℝ) * (α * (l : ℝ))) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (1 / 5) := Real.exp_le_exp.2 (by linarith)
      exact h1.trans (h2.trans h3)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have h1 := (revProd F (i + 2) n).le_opNorm (J (i + 1) (∑ j ∈ Finset.range (i + 1), bvec j))
    have h2 := ((J (i + 1)).le_opNorm (∑ j ∈ Finset.range (i + 1), bvec j)).trans
      (mul_le_mul_of_nonneg_right (hJ_norm (i + 1)) (norm_nonneg _))
    exact (h1.trans (mul_le_mul (hP_norm i) h2 (norm_nonneg _) (Real.exp_pos _).le)).trans_eq
      (by ring)
  exact ⟨H, Hinv, r, hlin, hcoerc, hleft, hinv_eq, hHinv_le, hr_norm⟩

end EpochLinearization

/-! ### Multi-Epoch Unrolling and Residual Variance Bounds (Steps 3–4) -/

section UnrollingAndResiduals

private noncomputable def ppmEpochResidBound {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (l : ℝ≥0) (ω : Fin n → E → E) (zStar : E) (τ : Equiv.Perm (Fin n)) : ℝ :=
  (l : ℝ) * Real.exp (1 / 5) *
    ∑ i ∈ Finset.range (n - 1),
      ‖∑ j ∈ Finset.range (i + 1),
        if h : j < n then ω (revPerm τ ⟨j, h⟩) zStar else 0‖

private theorem ppmEpochResidBound_sq_le_sum {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (l : ℝ≥0) (ω : Fin n → E → E) (zStar : E) (τ : Equiv.Perm (Fin n)) :
    (ppmEpochResidBound l ω zStar τ) ^ 2 ≤
      (l : ℝ) ^ 2 * Real.exp (2 / 5) * ((n - 1 : ℕ) : ℝ) *
        ∑ i ∈ Finset.range (n - 1),
          ‖∑ j ∈ Finset.range (i + 1),
            if h : j < n then ω (revPerm τ ⟨j, h⟩) zStar else 0‖ ^ 2 := by
  unfold ppmEpochResidBound
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (1 / 5 : ℝ) = 2 / 5 by norm_num]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (n - 1))
    (f := fun i ↦ ‖∑ j ∈ Finset.range (i + 1),
      if h : j < n then ω (revPerm τ ⟨j, h⟩) zStar else 0‖)
  rw [Finset.card_range] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs (show 0 ≤ (l : ℝ) ^ 2 * Real.exp (2 / 5) by positivity)
  linarith

private theorem unifExpect_ppmEpochResidBound_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n) {l : ℝ≥0} {ω : Fin n → E → E} {zStar : E}
    (hroot : avgOperator ω zStar = 0) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦ (ppmEpochResidBound l ω zStar τ) ^ 2) ≤
      (l : ℝ) ^ 2 * (n : ℝ) ^ 3 * gradVarianceAt ω zStar / 4 := by
  have h1 := unifExpect_mono (fun τ : Equiv.Perm (Fin n) ↦ ppmEpochResidBound_sq_le_sum l ω zStar τ)
  rw [unifExpect_const_mul, unifExpect_finset_sum] at h1
  have hmean0 : (n : ℝ)⁻¹ • ∑ k : Fin n, ω k zStar = 0 := by simpa [avgOperator_apply] using hroot
  have hwor := sum_range_unifExpect_wor_partial_sum_norm_sq_le hn (fun k : Fin n ↦ ω k zStar)
  simp_rw [hmean0, sub_zero] at hwor
  rw [show (n : ℝ)⁻¹ * ∑ k : Fin n, ‖ω k zStar‖ ^ 2 = gradVarianceAt ω zStar from rfl] at hwor
  have hrev_eq : ∀ i ∈ Finset.range (n - 1),
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦
        ‖∑ j ∈ Finset.range (i + 1),
          if h : j < n then ω (revPerm τ ⟨j, h⟩) zStar else 0‖ ^ 2) =
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦
        ‖∑ j ∈ Finset.range (i + 1), if h : j < n then ω (τ ⟨j, h⟩) zStar else 0‖ ^ 2) :=
    fun i _ ↦ unifExpect_revPerm (fun τ : Equiv.Perm (Fin n) ↦
      ‖∑ j ∈ Finset.range (i + 1), if h : j < n then ω (τ ⟨j, h⟩) zStar else 0‖ ^ 2)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    ((Finset.sum_congr rfl hrev_eq).trans_le hwor) (by positivity))
  rw [Nat.cast_sub hn, Nat.cast_one] at h2
  have hpoly : ((n : ℝ) - 1) * ((n : ℝ) * ((n : ℝ) + 1) / 6) ≤ (n : ℝ) ^ 3 / 6 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
  have hA := mul_le_mul exp_two_fifths_le_three_halves hpoly
    (mul_nonneg (sub_nonneg.2 (by exact_mod_cast hn)) (by positivity)) (by norm_num)
  have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (sq_nonneg (l : ℝ)))
    (gradVarianceAt_nonneg ω zStar)
  linarith

private theorem ppmEpochResidBound_sq_le_det {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (hn : 0 < n) {l : ℝ≥0} {ω : Fin n → E → E} {zStar : E} (τ : Equiv.Perm (Fin n)) :
    (ppmEpochResidBound l ω zStar τ) ^ 2 ≤
      3 * (l : ℝ) ^ 2 * (n : ℝ) ^ 4 * gradVarianceAt ω zStar / 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 := ppmEpochResidBound_sq_le_sum l ω zStar τ
  have htot : ∑ j ∈ Finset.range n,
        ‖if h : j < n then ω (revPerm τ ⟨j, h⟩) zStar else 0‖ ^ 2 =
      (n : ℝ) * gradVarianceAt ω zStar := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hcongr : ∑ j : Fin n, ‖if h : j.1 < n then ω (revPerm τ ⟨j.1, h⟩) zStar else 0‖ ^ 2 =
        ∑ j : Fin n, ‖ω (revPerm τ j) zStar‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
    rw [hcongr, Equiv.sum_comp (revPerm τ) (fun j : Fin n ↦ ‖ω j zStar‖ ^ 2),
      gradVarianceAt_def, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hterm : ∀ i ∈ Finset.range (n - 1),
      ‖∑ j ∈ Finset.range (i + 1),
        if h : j < n then ω (revPerm τ ⟨j, h⟩) zStar else 0‖ ^ 2 ≤
      ((i + 1 : ℕ) : ℝ) * ((n : ℝ) * gradVarianceAt ω zStar) := fun i hi ↦ by
    have hi_lt : i < n - 1 := Finset.mem_range.1 hi
    let g : ℕ → E := fun j ↦ if h : j < n then ω (revPerm τ ⟨j, h⟩) zStar else 0
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.range (i + 1)) g) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := Finset.range (i + 1)) (f := fun j ↦ ‖g j‖))
    rw [Finset.card_range] at hsq
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show i + 1 ≤ n by omega)) (f := fun j ↦ ‖g j‖ ^ 2)
      (fun _ _ _ ↦ sq_nonneg _)
    exact hsq.trans (mul_le_mul_of_nonneg_left (hsub.trans_eq htot) (Nat.cast_nonneg _))
  have hsum_le : ∑ i ∈ Finset.range (n - 1),
        ‖∑ j ∈ Finset.range (i + 1),
          if h : j < n then ω (revPerm τ ⟨j, h⟩) zStar else 0‖ ^ 2 ≤
      (((n : ℝ) - 1) * (n : ℝ) / 2) * ((n : ℝ) * gradVarianceAt ω zStar) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, sum_range_succ_nat_cast, Nat.cast_sub hn, Nat.cast_one]
    exact le_of_eq (by ring)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  rw [Nat.cast_sub hn, Nat.cast_one] at h2
  have hn_sub0 : 0 ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hpoly : ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ hn_sub0 (show (n : ℝ) - 1 ≤ n by linarith) 2
    nlinarith [sq_nonneg (n : ℝ)]
  have hA := mul_le_mul exp_two_fifths_le_three_halves hpoly (by positivity) (by norm_num)
  have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (sq_nonneg (l : ℝ)))
    (gradVarianceAt_nonneg ω zStar)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem ppmWorRun_norm_le_unrolled {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hμl : μ ≤ (l : ℝ))
    (hα : 0 < α) (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
    (τs : Fin K → Equiv.Perm (Fin n)) (z₀ : E) :
    ‖ppmWorRun ω α τs z₀ - zStar‖ ≤
      (1 - (n : ℝ) * α * μ / 2) ^ K * ‖z₀ - zStar‖ +
        α ^ 2 * ∑ k : Fin K,
          (1 - (n : ℝ) * α * μ / 2) ^ (K - 1 - k.1) *
            ppmEpochResidBound l ω zStar (τs k) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnαμ_le : (n : ℝ) * α * μ ≤ 1 / 5 := mul_alpha_mu_le_one_fifth hn hμ.pos hμl hα_le
  set ρ : ℝ := 1 - (n : ℝ) * α * μ / 2 with hρ
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ ≤ 1 := by linarith [mul_pos (mul_pos hn_pos hα) hμ.pos]
  have hone : ∀ (τ : Equiv.Perm (Fin n)) (z : E),
      ‖ppmEpoch ω α τ z - zStar‖ ≤ ρ * ‖z - zStar‖ + α ^ 2 * ppmEpochResidBound l ω zStar τ := by
    intro τ z
    obtain ⟨_, Hinv, r, _, _, _, hinv_eq, hHinv_le, hr_norm⟩ :=
      ppm_epoch_contraction_and_residual hn hω hμ hroot hμl hα hα_le τ z
    have h1 : ‖ppmEpoch ω α τ z - zStar‖ ≤ ‖Hinv‖ * ‖z - zStar - α ^ 2 • r‖ := by
      rw [hinv_eq]; exact Hinv.le_opNorm _
    have h2 : ‖z - zStar - α ^ 2 • r‖ ≤ ‖z - zStar‖ + α ^ 2 * ‖r‖ :=
      (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg α)])
    have h13 : ‖ppmEpoch ω α τ z - zStar‖ ≤ ρ * (‖z - zStar‖ + α ^ 2 * ‖r‖) := by
      rw [← hρ] at hHinv_le
      exact h1.trans (mul_le_mul hHinv_le h2 (norm_nonneg _) hρ0)
    have h4 : ρ * (α ^ 2 * ‖r‖) ≤ α ^ 2 * ppmEpochResidBound l ω zStar τ :=
      (mul_le_mul_of_nonneg_right hρ1 (mul_nonneg (sq_nonneg α) (norm_nonneg r))).trans
        (by rw [one_mul]; exact mul_le_mul_of_nonneg_left hr_norm (sq_nonneg α))
    linarith
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ppmWorRun_succ]
    have hcomb : ‖ppmEpoch ω α (τs (Fin.last K)) (ppmWorRun ω α (fun j ↦ τs j.castSucc) z₀) -
          zStar‖ ≤
        ρ * (ρ ^ K * ‖z₀ - zStar‖ +
          α ^ 2 * ∑ k : Fin K, ρ ^ (K - 1 - k.1) * ppmEpochResidBound l ω zStar (τs k.castSucc)) +
        α ^ 2 * ppmEpochResidBound l ω zStar (τs (Fin.last K)) := by
      linarith [hone (τs (Fin.last K)) (ppmWorRun ω α (fun j ↦ τs j.castSucc) z₀),
        mul_le_mul_of_nonneg_left (ih (fun j ↦ τs j.castSucc)) hρ0]
    refine hcomb.trans_eq ?_
    rw [Fin.sum_univ_castSucc, Fin.val_last, show K + 1 - 1 - K = 0 by omega, pow_zero, one_mul,
      mul_add, mul_add, ← mul_assoc, ← pow_succ', add_assoc]
    congr 1; congr 1
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show K + 1 - 1 - k.castSucc.1 = (K - 1 - k.1) + 1 by simp only [Fin.val_castSucc]; omega,
      pow_succ']
    ring

private theorem ppmWorRun_norm_sq_le_unrolled {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hμl : μ ≤ (l : ℝ))
    (hα : 0 < α) (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
    (τs : Fin K → Equiv.Perm (Fin n)) (z₀ : E) :
    ‖ppmWorRun ω α τs z₀ - zStar‖ ^ 2 ≤
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
        2 * α ^ 4 * (K : ℝ) *
          ∑ k : Fin K, (1 - (n : ℝ) * α * μ / 2) ^ (2 * (K - 1 - k.1)) *
            (ppmEpochResidBound l ω zStar (τs k)) ^ 2 := by
  have hnαμ_le : (n : ℝ) * α * μ ≤ 1 / 5 := mul_alpha_mu_le_one_fifth hn hμ.pos hμl hα_le
  set ρ : ℝ := 1 - (n : ℝ) * α * μ / 2 with hρ
  have hρ0 : 0 ≤ ρ := by linarith
  have hsq : ‖ppmWorRun ω α τs z₀ - zStar‖ ^ 2 ≤
      2 * (ρ ^ K * ‖z₀ - zStar‖) ^ 2 +
        2 * (α ^ 2 * ∑ k : Fin K, ρ ^ (K - 1 - k.1) * ppmEpochResidBound l ω zStar (τs k)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (ppmWorRun_norm_le_unrolled hn hω hμ hroot hμl hα hα_le τs z₀) 2
    nlinarith [sq_nonneg (ρ ^ K * ‖z₀ - zStar‖ -
      α ^ 2 * ∑ k : Fin K, ρ ^ (K - 1 - k.1) * ppmEpochResidBound l ω zStar (τs k))]
  have hexp : (ρ ^ K) ^ 2 ≤ Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) := by
    have hle : ρ ≤ Real.exp (-((n : ℝ) * α * μ / 2)) := by
      have := Real.add_one_le_exp (-((n : ℝ) * α * μ / 2)); linarith
    calc (ρ ^ K) ^ 2 = ρ ^ (2 * K) := by rw [← pow_mul, mul_comm]
      _ ≤ (Real.exp (-((n : ℝ) * α * μ / 2))) ^ (2 * K) := pow_le_pow_left₀ hρ0 hle (2 * K)
      _ = Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hcs : (∑ k : Fin K, ρ ^ (K - 1 - k.1) * ppmEpochResidBound l ω zStar (τs k)) ^ 2 ≤
      (K : ℝ) * ∑ k : Fin K,
        ρ ^ (2 * (K - 1 - k.1)) * (ppmEpochResidBound l ω zStar (τs k)) ^ 2 := by
    have hcs0 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K)))
      (f := fun k ↦ ρ ^ (K - 1 - k.1) * ppmEpochResidBound l ω zStar (τs k))
    simp only [Finset.card_univ, Fintype.card_fin] at hcs0
    exact hcs0.trans_eq (congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_pow, ← pow_mul, mul_comm (K - 1 - k.1) 2]))
  have hterm1 : 2 * (ρ ^ K * ‖z₀ - zStar‖) ^ 2 ≤
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg ‖z₀ - zStar‖]
  have hterm2 : 2 * (α ^ 2 * ∑ k : Fin K, ρ ^ (K - 1 - k.1) *
        ppmEpochResidBound l ω zStar (τs k)) ^ 2 ≤
      2 * α ^ 4 * (K : ℝ) *
        ∑ k : Fin K, ρ ^ (2 * (K - 1 - k.1)) * (ppmEpochResidBound l ω zStar (τs k)) ^ 2 := by
    rw [mul_pow, show (α ^ 2) ^ 2 = α ^ 4 by ring]
    linarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * α ^ 4 by positivity)]
  linarith

private theorem ppm_wor_expect_alpha_bound {Ω : Type*} [Finite Ω] [Nonempty Ω] {n K : ℕ}
    (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ} {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hα : 0 < α)
    (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) (z₀ : E)
    (sched : Ω → Fin K → Equiv.Perm (Fin n))
    (hmarg : ∀ (k : Fin K) (g : Equiv.Perm (Fin n) → ℝ),
      unifExpect (fun x : Ω ↦ g (sched x k)) = unifExpect g) :
    unifExpect (fun x : Ω ↦ ‖ppmWorRun ω α (sched x) z₀ - zStar‖ ^ 2) ≤
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
        (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) / μ := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [show (fun x : Ω ↦ ‖ppmWorRun ω α (sched x) z₀ - zStar‖ ^ 2) = fun _ ↦ (0 : ℝ) from
        funext fun x ↦ by simp [Subsingleton.elim (ppmWorRun _ _ _ _) zStar], unifExpect_const]
    have hσ0 := gradVarianceAt_nonneg ω zStar; have hμ0 := hμ.pos; positivity
  · have hμl := le_of_isStronglyMonotone_lipschitz hμ (lipschitzWith_avgOperator hn hω)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hnαμ_le := mul_alpha_mu_le_one_fifth hn hμ.pos hμl hα_le
    have h1 := unifExpect_mono (fun x : Ω ↦
      ppmWorRun_norm_sq_le_unrolled hn hω hμ hroot hμl hα hα_le (sched x) z₀)
    rw [unifExpect_add, unifExpect_const, unifExpect_const_mul, unifExpect_finset_sum] at h1
    set B : ℝ := (l : ℝ) ^ 2 * (n : ℝ) ^ 3 * gradVarianceAt ω zStar / 4
    have hB : 0 ≤ B := by have := gradVarianceAt_nonneg ω zStar; positivity
    have hsum : ∑ k : Fin K, unifExpect (fun x : Ω ↦
          (1 - (n : ℝ) * α * μ / 2) ^ (2 * (K - 1 - k.1)) *
            (ppmEpochResidBound l ω zStar (sched x k)) ^ 2) ≤
        (∑ k : Fin K, (1 - (n : ℝ) * α * μ / 2) ^ (2 * (K - 1 - k.1))) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [unifExpect_const_mul, hmarg k (fun τ ↦ (ppmEpochResidBound l ω zStar τ) ^ 2)]
      exact mul_le_mul_of_nonneg_left (unifExpect_ppmEpochResidBound_sq_le hn hroot)
        (pow_nonneg (by linarith) _)
    have hgeom := (mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ 2 * α ^ 4 * (K : ℝ) by positivity)).trans
        (ppm_geom_variance_bound hn hμ.pos hα hnαμ_le hB)
    have hsimp : 4 * α ^ 3 * (K : ℝ) * B / ((n : ℝ) * μ) =
        (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) / μ := by
      simp only [B]; field_simp [hn_pos.ne', hμ.pos.ne']
    linarith

omit [FiniteDimensional ℝ E] in
private theorem ppm_log_stepsize_bound {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ s c : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hs : 0 < s) (hc : 0 ≤ c) (z₀ : E)
    (hlog : 1 < ‖avgOperator ω z₀‖ * s * (K : ℝ) / μ) {X : ℝ}
    (hX : let α : ℝ := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
            (2 * Real.log (‖avgOperator ω z₀‖ * s * (K : ℝ) / μ) / (μ * (n : ℝ) * (K : ℝ)))
          0 < α → α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) →
          X ≤ 2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
            c * (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 3 * (K : ℝ) /
              (μ * s ^ 2)) :
    let α : ℝ := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
      (2 * Real.log (‖avgOperator ω z₀‖ * s * (K : ℝ) / μ) / (μ * (n : ℝ) * (K : ℝ)))
    0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      X ≤ 2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
        (2 * μ ^ 2 +
          8 * c * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
            (Real.log (‖avgOperator ω z₀‖ * s * (K : ℝ) / μ)) ^ 3) /
          (μ ^ 2 * s ^ 2 * (K : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hμ_pos : 0 < μ := hμ.pos
  have harg_pos : 0 < ‖avgOperator ω z₀‖ * s * (K : ℝ) / μ := by linarith
  have hnorm_pos : 0 < ‖avgOperator ω z₀‖ := by
    by_contra hle
    have h0 : ‖avgOperator ω z₀‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
    rw [h0] at harg_pos; simp at harg_pos
  have _ : Nontrivial E := nontrivial_of_norm_avgOperator_pos hroot hnorm_pos
  have hl_pos : 0 < (l : ℝ) :=
    hμ_pos.trans_le (le_of_isStronglyMonotone_lipschitz hμ (lipschitzWith_avgOperator hn hω))
  set arg : ℝ := ‖avgOperator ω z₀‖ * s * (K : ℝ) / μ with harg
  set L : ℝ := Real.log arg with hL
  have hL_pos : 0 < L := Real.log_pos hlog
  set α : ℝ := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) (2 * L / (μ * (n : ℝ) * (K : ℝ))) with hα_def
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_le1 : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) := min_le_left _ _
  have hα_le2 : α ≤ 2 * L / (μ * (n : ℝ) * (K : ℝ)) := min_le_right _ _
  refine ⟨hα_pos, hα_le1, ?_⟩
  have hbase := hX hα_pos hα_le1
  have hvar_term :
      c * (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 3 * (K : ℝ) / (μ * s ^ 2) ≤
        8 * c * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar * L ^ 3 /
          (μ ^ 2 * s ^ 2 * (K : ℝ) ^ 2) := by
    have hα3 := pow_le_pow_left₀ hα_pos.le hα_le2 3
    have hσ0 := gradVarianceAt_nonneg ω zStar
    have hmul :
        c * (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 3 * (K : ℝ) / (μ * s ^ 2) ≤
        c * (l : ℝ) ^ 2 * gradVarianceAt ω zStar * (2 * L / (μ * (n : ℝ) * (K : ℝ))) ^ 3 *
          (n : ℝ) ^ 3 * (K : ℝ) / (μ * s ^ 2) := by gcongr
    refine hmul.trans_eq ?_; field_simp [hμ_pos.ne', hn_pos.ne', hK_pos.ne', hs.ne']; ring
  have hexp_term :
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          2 * μ ^ 2 / (μ ^ 2 * s ^ 2 * (K : ℝ) ^ 2) := by
    rcases le_total (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) (2 * L / (μ * (n : ℝ) * (K : ℝ))) with
      hle | hge
    · rw [show -(n : ℝ) * α * μ * (K : ℝ) = -(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2) by
        rw [hα_def, min_eq_left hle]; field_simp [hn_pos.ne', hl_pos.ne', hμ_pos.ne']]
      linarith [show 0 ≤ 2 * μ ^ 2 / (μ ^ 2 * s ^ 2 * (K : ℝ) ^ 2) by positivity]
    · have hexp_eq : -(n : ℝ) * α * μ * (K : ℝ) = -(2 * L) := by
        rw [hα_def, min_eq_right hge]; field_simp [hn_pos.ne', hK_pos.ne', hμ_pos.ne']
      have heval : Real.exp (-(2 * L)) =
          μ ^ 2 / (‖avgOperator ω z₀‖ ^ 2 * s ^ 2 * (K : ℝ) ^ 2) := by
        rw [Real.exp_neg, show (2 : ℝ) * L = ((2 : ℕ) : ℝ) * Real.log arg by simp [hL],
          Real.exp_nat_mul, Real.exp_log harg_pos]
        simp only [harg, div_pow, mul_pow, inv_div]
      have hmon := pow_le_pow_left₀ (mul_nonneg hμ_pos.le (norm_nonneg _))
        (hμ.mul_norm_sub_le_norm hroot z₀) 2
      rw [mul_pow] at hmon
      have hbound2 : 2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 ≤
          2 * μ ^ 2 / (μ ^ 2 * s ^ 2 * (K : ℝ) ^ 2) := by
        rw [hexp_eq, heval,
          show 2 * (μ ^ 2 / (‖avgOperator ω z₀‖ ^ 2 * s ^ 2 * (K : ℝ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 =
            2 * (μ ^ 2 * ‖z₀ - zStar‖ ^ 2) / (‖avgOperator ω z₀‖ ^ 2 * s ^ 2 * (K : ℝ) ^ 2) by ring,
          show 2 * μ ^ 2 / (μ ^ 2 * s ^ 2 * (K : ℝ) ^ 2) =
            2 * ‖avgOperator ω z₀‖ ^ 2 / (‖avgOperator ω z₀‖ ^ 2 * s ^ 2 * (K : ℝ) ^ 2) by
              field_simp [hμ_pos.ne', hnorm_pos.ne', hs.ne', hK_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [show 0 ≤ 2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 by
        positivity]
  rw [add_div]; linarith

end UnrollingAndResiduals

/-! ### PPM-RR and PPM-SO Convergence -/

section PpmWorConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fixed-step-size convergence bound for PPM-RR:
for any `0 < α ≤ μ / (5 n l^2)`,
`E[‖ppmWorRun ω α τs z₀ - z*‖ ^ 2] ≤ 2 exp(-n α μ K) ‖z₀ - z*‖ ^ 2 + l^2 σ_*^2 α^3 n^2 K / μ`. -/
theorem ppm_rr_alpha_convergence {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hα : 0 < α)
    (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) (z₀ : E) :
    unifExpect (fun τs : Fin K → Equiv.Perm (Fin n) ↦
        ‖ppmWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
        (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) / μ :=
  ppm_wor_expect_alpha_bound hn hω hμ hroot hα hα_le z₀ id fun k g ↦ unifExpect_eval_coord k g

/-- Fixed-step-size convergence bound for PPM-SO:
for any `0 < α ≤ μ / (5 n l^2)`,
`E[‖ppmSoIter ω α τ z₀ K - z*‖ ^ 2] ≤ 2 exp(-n α μ K) ‖z₀ - z*‖ ^ 2 + l^2 σ_*^2 α^3 n^2 K / μ`. -/
theorem ppm_so_alpha_convergence {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hα : 0 < α)
    (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) (z₀ : E) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖ppmSoIter ω α τ z₀ K - zStar‖ ^ 2) ≤
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
        (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 2 * (K : ℝ) / μ := by
  simp_rw [ppmSoIter_eq_ppmWorRun]
  exact ppm_wor_expect_alpha_bound hn hω hμ hroot hα hα_le z₀ (fun τ _ ↦ τ) fun _ _ ↦ rfl

/-- Last-iterate convergence guarantee for PPM-RR,
repaired with the explicit log-positivity threshold `1 < ‖avgOperator ω z₀‖ * √n * K / μ`. -/
theorem ppm_rr_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (z₀ : E)
    (hlog : 1 < ‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ) :
    let α : ℝ := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
      (2 * Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ) /
        (μ * (n : ℝ) * (K : ℝ)))
    0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      unifExpect (fun τs : Fin K → Equiv.Perm (Fin n) ↦
          ‖ppmWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            8 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (n : ℝ) * (K : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := ppm_log_stepsize_bound (s := Real.sqrt (n : ℝ)) (c := 1) hn hK hω hμ hroot
    (Real.sqrt_pos.2 hn_pos) zero_le_one z₀ hlog fun hα hα_le ↦ by
      refine (ppm_rr_alpha_convergence (K := K) hn hω hμ hroot hα hα_le z₀).trans_eq ?_
      rw [Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne', hμ.pos.ne']
  simpa only [Real.sq_sqrt hn_pos.le, mul_one] using h

/-- Last-iterate convergence guarantee for PPM-SO,
repaired with the explicit log-positivity threshold `1 < ‖avgOperator ω z₀‖ * √n * K / μ`. -/
theorem ppm_so_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (z₀ : E)
    (hlog : 1 < ‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ) :
    let α : ℝ := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
      (2 * Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ) /
        (μ * (n : ℝ) * (K : ℝ)))
    0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      unifExpect (fun τ : Equiv.Perm (Fin n) ↦ ‖ppmSoIter ω α τ z₀ K - zStar‖ ^ 2) ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            8 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * Real.sqrt (n : ℝ) * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (n : ℝ) * (K : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := ppm_log_stepsize_bound (s := Real.sqrt (n : ℝ)) (c := 1) hn hK hω hμ hroot
    (Real.sqrt_pos.2 hn_pos) zero_le_one z₀ hlog fun hα hα_le ↦ by
      refine (ppm_so_alpha_convergence (K := K) hn hω hμ hroot hα hα_le z₀).trans_eq ?_
      rw [Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne', hμ.pos.ne']
  simpa only [Real.sq_sqrt hn_pos.le, mul_one] using h

omit [FiniteDimensional ℝ E] in
private theorem ppm_interpolation_of_alpha {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hvar : gradVarianceAt ω zStar = 0) (z₀ : E) {X : ℝ}
    (hsub : Subsingleton E → X = 0)
    (hbound : 0 < μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) →
      X ≤ 2 * Real.exp (-(n : ℝ) * (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) * μ * (K : ℝ)) *
            ‖z₀ - zStar‖ ^ 2 +
          (l : ℝ) ^ 2 * gradVarianceAt ω zStar * (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) ^ 3 *
            (n : ℝ) ^ 2 * (K : ℝ) / μ) :
    X ≤ 2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hs | _
  · rw [hsub hs, Subsingleton.elim z₀ zStar, sub_self, norm_zero]; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hl_pos : 0 < (l : ℝ) :=
      hμ.pos.trans_le (le_of_isStronglyMonotone_lipschitz hμ (lipschitzWith_avgOperator hn hω))
    have h := hbound (by have := hμ.pos; positivity)
    rw [hvar, show -(n : ℝ) * (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) * μ * (K : ℝ) =
      -(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2) by field_simp [hn_pos.ne', hl_pos.ne', hμ.pos.ne']] at h
    simpa using h

/-- Exponential convergence of PPM-RR in the interpolation (`gradVarianceAt ω z* = 0`) regime,
recovering the linear rate `2 exp(-K / (5 κ^2)) ‖z₀ - z*‖^2`. -/
theorem ppm_rr_interpolation_convergence {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hvar : gradVarianceAt ω zStar = 0) (z₀ : E) :
    unifExpect (fun τs : Fin K → Equiv.Perm (Fin n) ↦
        ‖ppmWorRun ω (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) τs z₀ - zStar‖ ^ 2) ≤
      2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 :=
  ppm_interpolation_of_alpha hn hω hμ hvar z₀
    (fun _ ↦ by
      rw [show (fun τs : Fin K → Equiv.Perm (Fin n) ↦
            ‖ppmWorRun ω (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) τs z₀ - zStar‖ ^ 2) = fun _ ↦ (0 : ℝ)
          from funext fun _ ↦ by simp [Subsingleton.elim (ppmWorRun _ _ _ _) zStar],
        unifExpect_const])
    (fun hα ↦ ppm_rr_alpha_convergence (K := K) hn hω hμ hroot hα le_rfl z₀)

/-- Exponential convergence of PPM-SO in the interpolation (`gradVarianceAt ω z* = 0`) regime,
recovering the linear rate `2 exp(-K / (5 κ^2)) ‖z₀ - z*‖^2`. -/
theorem ppm_so_interpolation_convergence {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hvar : gradVarianceAt ω zStar = 0) (z₀ : E) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦
        ‖ppmSoIter ω (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) τ z₀ K - zStar‖ ^ 2) ≤
      2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 :=
  ppm_interpolation_of_alpha hn hω hμ hvar z₀
    (fun _ ↦ by
      rw [show (fun τ : Equiv.Perm (Fin n) ↦
            ‖ppmSoIter ω (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) τ z₀ K - zStar‖ ^ 2) = fun _ ↦ (0 : ℝ)
          from funext fun _ ↦ by simp [Subsingleton.elim (ppmSoIter _ _ _ _ _) zStar],
        unifExpect_const])
    (fun hα ↦ ppm_so_alpha_convergence (K := K) hn hω hμ hroot hα le_rfl z₀)

end PpmWorConvergence

/-! ### PPM-AS and PPM-IG Convergence -/

section PpmAsConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise fixed-step-size convergence bound for PPM-AS,
holding uniformly for any permutation schedule `τs : Fin K → Equiv.Perm (Fin n)`. -/
theorem ppm_as_alpha_convergence {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hα : 0 < α)
    (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
    (τs : Fin K → Equiv.Perm (Fin n)) (z₀ : E) :
    ‖ppmWorRun ω α τs z₀ - zStar‖ ^ 2 ≤
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
        3 * (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 3 * (K : ℝ) / μ := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [Subsingleton.elim (ppmWorRun ω α τs z₀) zStar, sub_self, norm_zero, zero_pow two_ne_zero]
    have hσ0 := gradVarianceAt_nonneg ω zStar; have hμ0 := hμ.pos; positivity
  · have hμl := le_of_isStronglyMonotone_lipschitz hμ (lipschitzWith_avgOperator hn hω)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hnαμ_le := mul_alpha_mu_le_one_fifth hn hμ.pos hμl hα_le
    have h1 := ppmWorRun_norm_sq_le_unrolled hn hω hμ hroot hμl hα hα_le τs z₀
    set B : ℝ := 3 * (l : ℝ) ^ 2 * (n : ℝ) ^ 4 * gradVarianceAt ω zStar / 4
    have hB : 0 ≤ B := by have := gradVarianceAt_nonneg ω zStar; positivity
    have hsum : ∑ k : Fin K,
          (1 - (n : ℝ) * α * μ / 2) ^ (2 * (K - 1 - k.1)) *
            (ppmEpochResidBound l ω zStar (τs k)) ^ 2 ≤
        (∑ k : Fin K, (1 - (n : ℝ) * α * μ / 2) ^ (2 * (K - 1 - k.1))) * B := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (ppmEpochResidBound_sq_le_det hn (τs k)) (pow_nonneg (by linarith) _)
    have hgeom := (mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ 2 * α ^ 4 * (K : ℝ) by positivity)).trans
        (ppm_geom_variance_bound hn hμ.pos hα hnαμ_le hB)
    have hsimp : 4 * α ^ 3 * (K : ℝ) * B / ((n : ℝ) * μ) =
        3 * (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 3 * (K : ℝ) / μ := by
      simp only [B]; field_simp [hn_pos.ne', hμ.pos.ne']
    linarith

/-- Worst-case (`Finset.univ.sup'`) fixed-step-size convergence bound for PPM-AS. -/
theorem ppm_as_alpha_sup_convergence {n K : ℕ} (hn : 0 < n) {l : ℝ≥0} {μ α : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (hα : 0 < α)
    (hα_le : α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2)) (z₀ : E) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖ppmWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
      2 * Real.exp (-(n : ℝ) * α * μ * (K : ℝ)) * ‖z₀ - zStar‖ ^ 2 +
        3 * (l : ℝ) ^ 2 * gradVarianceAt ω zStar * α ^ 3 * (n : ℝ) ^ 3 * (K : ℝ) / μ :=
  Finset.sup'_le _ _ fun τs _ ↦ ppm_as_alpha_convergence hn hω hμ hroot hα hα_le τs z₀

/-- Pointwise last-iterate convergence guarantee for PPM-AS,
repaired with the explicit log-positivity threshold `1 < ‖avgOperator ω z₀‖ * K / μ`. -/
theorem ppm_as_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0)
    (τs : Fin K → Equiv.Perm (Fin n)) (z₀ : E)
    (hlog : 1 < ‖avgOperator ω z₀‖ * (K : ℝ) / μ) :
    let α : ℝ := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
      (2 * Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ) / (μ * (n : ℝ) * (K : ℝ)))
    0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      ‖ppmWorRun ω α τs z₀ - zStar‖ ^ 2 ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            24 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (K : ℝ) ^ 2) := by
  have h := ppm_log_stepsize_bound (s := 1) (c := 3) hn hK hω hμ hroot zero_lt_one (by norm_num)
    z₀ (by simpa using hlog) fun hα hα_le ↦ by
      simpa only [one_pow, mul_one] using ppm_as_alpha_convergence hn hω hμ hroot hα hα_le τs z₀
  norm_num only [one_pow, mul_one] at h
  exact h

/-- Worst-case (`Finset.univ.sup'`) last-iterate convergence guarantee for PPM-AS, repaired with
the explicit log-positivity threshold
`1 < ‖avgOperator ω z₀‖ * K / μ`. -/
theorem ppm_as_sup_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (z₀ : E)
    (hlog : 1 < ‖avgOperator ω z₀‖ * (K : ℝ) / μ) :
    let α : ℝ := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
      (2 * Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ) / (μ * (n : ℝ) * (K : ℝ)))
    0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      Finset.univ.sup' Finset.univ_nonempty
          (fun τs : Fin K → Equiv.Perm (Fin n) ↦ ‖ppmWorRun ω α τs z₀ - zStar‖ ^ 2) ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            24 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (K : ℝ) ^ 2) := by
  have h1 := ppm_as_convergence hn hK hω hμ hroot (fun _ : Fin K ↦ (1 : Equiv.Perm (Fin n))) z₀ hlog
  exact ⟨h1.1, h1.2.1, Finset.sup'_le _ _ fun τs _ ↦
    (ppm_as_convergence hn hK hω hμ hroot τs z₀ hlog).2.2⟩

/-- Last-iterate convergence guarantee for Incremental Gradient PPM (PPM-IG, cyclic identity
permutation `τs = fun _ ↦ 1`), obtained as a specialization of `ppm_as_convergence`. -/
theorem ppm_ig_convergence {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {l : ℝ≥0} {μ : ℝ}
    {ω : Fin n → E → E} {zStar : E}
    (hω : ∀ i, LipschitzWith l (ω i)) (hμ : IsStronglyMonotone μ (avgOperator ω))
    (hroot : avgOperator ω zStar = 0) (z₀ : E)
    (hlog : 1 < ‖avgOperator ω z₀‖ * (K : ℝ) / μ) :
    let α : ℝ := min (μ / (5 * (n : ℝ) * (l : ℝ) ^ 2))
      (2 * Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ) / (μ * (n : ℝ) * (K : ℝ)))
    0 < α ∧ α ≤ μ / (5 * (n : ℝ) * (l : ℝ) ^ 2) ∧
      ‖ppmWorRun ω α (fun _ : Fin K ↦ (1 : Equiv.Perm (Fin n))) z₀ - zStar‖ ^ 2 ≤
        2 * Real.exp (-(K : ℝ) / (5 * ((l : ℝ) / μ) ^ 2)) * ‖z₀ - zStar‖ ^ 2 +
          (2 * μ ^ 2 +
            24 * ((l : ℝ) / μ) ^ 2 * gradVarianceAt ω zStar *
              (Real.log (‖avgOperator ω z₀‖ * (K : ℝ) / μ)) ^ 3) /
            (μ ^ 2 * (K : ℝ) ^ 2) :=
  ppm_as_convergence hn hK hω hμ hroot (fun _ : Fin K ↦ (1 : Equiv.Perm (Fin n))) z₀ hlog

end PpmAsConvergence

end Papers.arxiv_2206_02953
