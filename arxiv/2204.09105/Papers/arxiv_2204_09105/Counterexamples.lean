module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eustasio del Barrio, Alberto Gonzalez-Sanz,
Jean-Michel Loubes, Jonathan Niles-Weed, "An improved central limit theorem and fast convergence
rates for entropic transportation costs", arXiv:2204.09105 (v1), https://arxiv.org/abs/2204.09105
(SIAM Journal on Mathematics of Data Science, 2023, DOI: 10.1137/22m149260x). Original paper
copyright (c) 2022-2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan
Niles-Weed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied. See
README.md.
-/

public import Papers.arxiv_2204_09105.GaussianCost
public import Papers.arxiv_2204_09105.SinkhornDivergence
public import Papers.arxiv_2204_09105.StatisticalInference

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.InfinitePi

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2204.09105v1`

Public counterexample theorems proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for the five repairable statement discrepancies in `arXiv:2204.09105v1` documented in
`README.md#formalization-notes` (`\eqref{bound1}`–`\eqref{bound2}`, ,
, small-diameter pure-$D_\Omega$ power bounds in Sections 4–5, and the
Section 6 isotropic Gaussian closed-form cost normalization).

## Main declarations

- `Papers.arxiv_2204_09105.not_uniform_small_sigma_bound1_bound2`,
  `Papers.arxiv_2204_09105.exists_normalizedOptimalPotentialPair_subgaussian_witness`.
- `Papers.arxiv_2204_09105.donsker_covering_bound_counterexamples`.
- `Papers.arxiv_2204_09105.not_beta_uniform_gibbsMonomial_smoothNorm`.
- `Papers.arxiv_2204_09105.not_pure_diam_power_technical1`,
  `Papers.arxiv_2204_09105.not_pure_diam_power_uniform_poten`,
  `Papers.arxiv_2204_09105.not_pure_diam_power_potential_rate`,
  `Papers.arxiv_2204_09105.not_pure_diam_power_sinkhornDiv_rate`.
- `Papers.arxiv_2204_09105.gaussian_closed_form_cost_discrepancy`.

## Source correspondence

- `\eqref{bound1}`–`\eqref{bound2}` (`sinkhornFINAL.tex:250–261`):
  `not_uniform_small_sigma_bound1_bound2`.
-  (`sinkhornFINAL.tex:288–292`): `donsker_covering_bound_counterexamples`.
-  (`sinkhornFINAL.tex:538–540`):
  `not_beta_uniform_gibbsMonomial_smoothNorm`.
- , , ,
   (`sinkhornFINAL.tex:596–606, 674–681, 767–774, 975–986`):
  `not_pure_diam_power_technical1`, `not_pure_diam_power_uniform_poten`,
  `not_pure_diam_power_potential_rate`, `not_pure_diam_power_sinkhornDiv_rate`.
- Isotropic Gaussian formula (`sinkhornFINAL.tex:1112`): `gaussian_closed_form_cost_discrepancy`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context and cross-references to the
repaired theorems in `Basic.lean`, `EmpiricalPotentials.lean`, `PotentialRegularity.lean`,
`TechnicalLemmas.lean`, `PotentialStability.lean`, `PotentialRates.lean`, `SinkhornDivergence.lean`,
and `GaussianCost.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

private lemma iteratedFDeriv_eq_of_eq_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (hn : n = 1) (f : E → F) (x : E)
    (u : Fin n → E) (v : E) (hu : ∀ k, u k = v) :
    iteratedFDeriv ℝ n f x u = fderiv ℝ f x v := by
  subst hn; rw [iteratedFDeriv_one_apply, hu 0]

private lemma multiIndexTuple_single_one {d : ℕ} (i₀ : Fin d)
    (k : Fin (∑ i : Fin d, (Pi.single i₀ 1 : Fin d → ℕ) i)) :
    Analysis.multiIndexTuple (Pi.single i₀ 1) k = i₀ := by
  let p := (Fintype.equivFinOfCardEq
    (by simp : Fintype.card (Σ i : Fin d, Fin ((Pi.single i₀ 1 : Fin d → ℕ) i)) =
      ∑ i, (Pi.single i₀ 1 : Fin d → ℕ) i)).symm k
  change p.1 = i₀
  by_contra hne
  exact (Fin.cast (Pi.single_eq_of_ne hne 1) p.2).elim0

private lemma partialDeriv_le_holderSmoothNorm {d s : ℕ} (hs : 1 ≤ s) (i₀ : Fin d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ s φ) :
    |Analysis.euclideanPartialDeriv (Pi.single i₀ 1) φ x₀| ≤ holderSmoothNorm s Ω φ := by
  rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
  let term_k (k : ℕ) : ℝ :=
    ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
      (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
      sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α φ x|) '' Ω)
  have hb_α : ∀ (k : ℕ), k ≤ s → ∀ α : Fin d → ℕ, ∑ i, α i = k →
      BddAbove ((fun x ↦ |Analysis.euclideanPartialDeriv α φ x|) '' Ω) :=
    fun k hks α hα ↦ (hΩ.image (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
      (by simpa [hα] using hφ.of_le (Nat.cast_le.2 hks))).continuous.abs).bddAbove
  have hterm_nn : ∀ k ∈ Finset.range (s + 1), 0 ≤ term_k k := fun k hk ↦
    Finset.sum_nonneg fun α hα ↦
      (abs_nonneg _).trans (le_csSup
        (hb_α k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) α (Finset.mem_filter.1 hα).2)
        ⟨x₀, hx₀, rfl⟩)
  have h1_le : term_k 1 ≤ ∑ k ∈ Finset.range (s + 1), term_k k :=
    Finset.single_le_sum hterm_nn (Finset.mem_range.2 (by omega))
  have hα_mem : (Pi.single i₀ 1 : Fin d → ℕ) ∈
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range 2).filter
        (fun α : Fin d → ℕ ↦ ∑ i, α i = 1) := by
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j ↦ Finset.mem_range.2 ?_, by simp⟩
    by_cases hj : j = i₀ <;> simp [hj]
  have hα_le : sSup ((fun x ↦ |Analysis.euclideanPartialDeriv (Pi.single i₀ 1) φ x|) '' Ω) ≤
      term_k 1 :=
    Finset.single_le_sum (fun α hα ↦
      (abs_nonneg _).trans (le_csSup (hb_α 1 hs α (Finset.mem_filter.1 hα).2) ⟨x₀, hx₀, rfl⟩))
      hα_mem
  have hpt_le : |Analysis.euclideanPartialDeriv (Pi.single i₀ 1) φ x₀| ≤
      sSup ((fun x ↦ |Analysis.euclideanPartialDeriv (Pi.single i₀ 1) φ x|) '' Ω) :=
    le_csSup (hb_α 1 hs (Pi.single i₀ 1) (by simp)) ⟨x₀, hx₀, rfl⟩
  exact hpt_le.trans (hα_le.trans h1_le)

/-! ### 1. Small-`σ` Discrepancy in `\eqref{bound1}`–`\eqref{bound2}` -/

/-- Counterexample to uniform small-$\sigma$ validity of `\eqref{bound1}`–`\eqref{bound2}`
(`sinkhornFINAL.tex:250–261`) at $d = 1$, $k = |\alpha| = 1$: no constant $C_{1,1} > 0$ bounds
$|\partial_0(f^* - \frac{1}{2}\|\cdot\|^2)(x)|$ across all $\sigma > 0$ by either
$C_{1,1}\sigma(\sigma + \sigma^2)$ on $\{\|x\| \le \sigma\}$ or
$C_{1,1}\sigma(\sqrt{\sigma\|x\|} + \sigma\|x\|)$ on $\{\|x\| \ge \sigma\}$. -/
theorem not_uniform_small_sigma_bound1_bound2 :
    ¬ ∃ C_11 : ℝ, 0 < C_11 ∧
      ∀ (σ : ℝ) (P Q : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q],
      IsEuclideanSubgaussian σ P → IsEuclideanSubgaussian σ Q →
      ∀ (f g : EuclideanSpace ℝ (Fin 1) → ℝ), IsNormalizedOptimalPotentialPair 1 P Q f g →
        (∀ x, ‖x‖ ≤ σ →
          |Analysis.euclideanPartialDeriv (Pi.single 0 1) (fun z ↦ f z - ‖z‖ ^ 2 / 2) x| ≤
            C_11 * σ * (σ + σ ^ 2)) ∨
        (∀ x, σ ≤ ‖x‖ →
          |Analysis.euclideanPartialDeriv (Pi.single 0 1) (fun z ↦ f z - ‖z‖ ^ 2 / 2) x| ≤
            C_11 * σ * (Real.sqrt (σ * ‖x‖) + σ * ‖x‖)) := by
  simpa only [isNormalizedOptimalPotentialPair_iff] using
    MeasureTheory.not_uniform_small_sigma_shifted_deriv_bound

/-- Non-vacuity witness for `not_uniform_small_sigma_bound1_bound2`: for every $\sigma > 0$,
$P = Q = \delta_0$ on $\mathbb{R}^1$ are $\sigma^2$-subgaussian probability measures with explicit
normalized optimal potential pair $f^*(z) = g^*(z) = \frac{1}{2}\|z\|^2$. -/
theorem exists_normalizedOptimalPotentialPair_subgaussian_witness {σ : ℝ} (hσ : 0 < σ) :
    ∃ (P Q : Measure (EuclideanSpace ℝ (Fin 1))) (f g : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      IsEuclideanSubgaussian σ P ∧ IsEuclideanSubgaussian σ Q ∧
      IsNormalizedOptimalPotentialPair 1 P Q f g := by
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  have hpair : IsSchroedingerPotentialPair 1 P P u u := by
    refine ⟨by dsimp only [u]; fun_prop, by dsimp only [u]; fun_prop,
      integrable_dirac (by simp), integrable_dirac (by simp),
      fun x ↦ ⟨integrable_dirac (by simp), ?_⟩, fun y ↦ ⟨integrable_dirac (by simp), ?_⟩⟩
    · rw [integral_dirac]; simp [u]
    · rw [integral_dirac]; simp [u, norm_neg]
  have hnorm : IsNormalizedOptimalPotentialPair 1 P P u u :=
    (isNormalizedOptimalPotentialPair_iff_integral_eq one_ne_zero).2
      ⟨(isOptimalPotentialPair_iff 1 P P u u).2 hpair, rfl⟩
  exact ⟨P, P, u, u, inferInstance, inferInstance,
    isEuclideanSubgaussian_dirac_zero hσ, isEuclideanSubgaussian_dirac_zero hσ, hnorm⟩

/-! ### 2. Covering-Number Discrepancies in  (`sinkhornFINAL.tex:288–292`) -/

/-- Counterexamples to the printed covering-number bound `\eqref{DonskerG}`:
(i) at $d = 1, s = 1, C = 1, \sigma = 1, \epsilon = 1/4$, the negative-exponent quantity
$L_{\mathrm{neg}}(w) = \frac{1}{n}\sum_{i=1}^n e^{-\|X_i\|^2/(4 d \sigma^2)}$ decays to $0$ along
1-point samples $w_R = (R e_0)$ while $\log \mathcal{N}(1/4, \mathcal{G}^1(1), L_2(P_n)) \ge
\log 3$;
(ii) at $d = 1, s = 1, \sigma = 1, \epsilon = 1$ and $w = (0)$ (where $L_{\mathrm{neg}}(w) = 1$),
no $C$-independent bound holds as $C \to \infty$; and
(iii) at $s = 0$, $\mathcal{N}(\epsilon, \mathcal{G}^0(1), L_2(P_n))$ is unbounded as
$\epsilon \to 0^+$. -/
theorem donsker_covering_bound_counterexamples :
    (¬ ∃ C_11 : ℝ, 0 < C_11 ∧
      ∀ (w : Fin 1 → EuclideanSpace ℝ (Fin 1)),
        let L_neg := Real.exp (-‖w 0‖ ^ 2 / 4);
        Metric.coveringNumber (Real.toNNReal (1 / 4 : ℝ))
          (ProbabilityTheory.toEmpiricalL2 w '' weightedClassGs 1 1 1) ≠ ⊤ ∧
        Real.log ((Metric.coveringNumber (Real.toNNReal (1 / 4 : ℝ))
            (ProbabilityTheory.toEmpiricalL2 w '' weightedClassGs 1 1 1)).toNat : ℝ) ≤
          C_11 * L_neg ^ ((1 : ℝ) / 2) * (1 / 4 : ℝ) ^ (-(1 : ℝ)) * (1 + 1 ^ 1) *
            (1 + 1 ^ 1) ^ (1 : ℝ)) ∧
    (¬ ∃ C_11 : ℝ, 0 < C_11 ∧
      ∀ C : ℝ, 0 < C →
        let w : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0;
        Metric.coveringNumber (Real.toNNReal 1)
          (ProbabilityTheory.toEmpiricalL2 w '' weightedClassGs 1 1 C) ≠ ⊤ ∧
        Real.log ((Metric.coveringNumber (Real.toNNReal 1)
            (ProbabilityTheory.toEmpiricalL2 w '' weightedClassGs 1 1 C)).toNat : ℝ) ≤
          C_11 * (1 : ℝ) ^ ((1 : ℝ) / 2) * (1 : ℝ) ^ (-(1 : ℝ)) * (1 + 1 ^ 1) *
            (1 + 1 ^ 1) ^ (1 : ℝ)) ∧
    (∀ N : ℕ, 1 ≤ N →
      ∃ (w : Fin N → EuclideanSpace ℝ (Fin 1)) (ε_N : ℝ), 0 < ε_N ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε_N →
          (2 ^ N : ℕ∞) ≤ Metric.coveringNumber (Real.toNNReal ε)
            (ProbabilityTheory.toEmpiricalL2 w '' weightedClassGs 1 0 1)) := by
  refine ⟨?_, ?_, fun N hN ↦ ?_⟩
  · rintro ⟨C_11, hC11, hall⟩
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 :=
      (PiLp.norm_single 2 (fun _ : Fin 1 ↦ ℝ) 0 (1 : ℝ)).trans (by simp)
    let R : ℝ := Real.sqrt (8 * (64 * C_11 + 1))
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    let w : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ R • e₀
    have hw_norm : ‖w 0‖ ^ 2 = 8 * (64 * C_11 + 1) := by
      dsimp only [w]
      rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hR_nn]
      exact Real.sq_sqrt (by positivity)
    let fn : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun k _ ↦ (k.1 : ℝ) - 1
    have hfn_mem : ∀ k : Fin 3, fn k ∈ weightedClassGs 1 1 1 := fun k ↦ by
      rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff]
      refine ⟨contDiff_const, fun u ↦ ?_, fun α h1 _ u ↦ ?_⟩
      · dsimp only [fn]
        have hk : |(k.1 : ℝ) - 1| ≤ 1 := by fin_cases k <;> norm_num
        linarith [pow_nonneg (norm_nonneg u) 3]
      · dsimp only [fn]
        rw [Analysis.euclideanPartialDeriv_const, ite_eq_right_iff.2 fun h0 ↦ by omega, abs_zero]
        positivity
    have hcov_ge3 : (3 : ℕ∞) ≤ Metric.coveringNumber (Real.toNNReal (1 / 4 : ℝ))
        (ProbabilityTheory.toEmpiricalL2 w '' weightedClassGs 1 1 1) := by
      simp only [Metric.coveringNumber, le_iInf_iff]
      intro C_net _ hcov
      by_cases hfin_net : C_net.Finite
      · have hex_c : ∀ k : Fin 3, ∃ c : hfin_net.toFinset,
            dist (ProbabilityTheory.toEmpiricalL2 w (fn k)) c.1 ≤ 1 / 4 := fun k ↦ by
          rcases Set.mem_iUnion₂.1 (hcov.subset_iUnion_closedBall ⟨fn k, hfn_mem k, rfl⟩) with
            ⟨c, hc, hd⟩
          rw [Metric.mem_closedBall, Real.coe_toNNReal (1 / 4 : ℝ) (by norm_num)] at hd
          exact ⟨⟨c, hfin_net.mem_toFinset.2 hc⟩, hd⟩
        choose pickC hpickC using hex_c
        have hinj : Function.Injective pickC := fun k₁ k₂ heq ↦ by
          by_contra hne
          have hd1 := hpickC k₁; have hd2 := hpickC k₂; rw [heq] at hd1
          have htri := (dist_triangle_right (ProbabilityTheory.toEmpiricalL2 w (fn k₁))
            (ProbabilityTheory.toEmpiricalL2 w (fn k₂)) (pickC k₂).1).trans (add_le_add hd1 hd2)
          have hsep : (1 : ℝ) ≤ dist (ProbabilityTheory.toEmpiricalL2 w (fn k₁))
              (ProbabilityTheory.toEmpiricalL2 w (fn k₂)) := by
            rw [ProbabilityTheory.dist_toEmpiricalL2]
            refine le_of_sq_le_sq ?_ (ProbabilityTheory.empiricalL2Dist_nonneg w _ _)
            rw [one_pow, ProbabilityTheory.empiricalL2Dist_sq,
              ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
            simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, fn]
            fin_cases k₁ <;> fin_cases k₂ <;> first | exact (hne rfl).elim | norm_num
          linarith
        have hcard : 3 ≤ hfin_net.toFinset.card := by
          simpa using Fintype.card_le_of_injective pickC hinj
        rw [hfin_net.encard_eq_coe_toFinset_card]; exact_mod_cast hcard
      · rw [Set.Infinite.encard_eq hfin_net]; exact le_top
    obtain ⟨hfin, hbd⟩ := hall w
    have h3_le : (3 : ℝ) ≤ ((Metric.coveringNumber (Real.toNNReal (1 / 4 : ℝ))
        (ProbabilityTheory.toEmpiricalL2 w '' weightedClassGs 1 1 1)).toNat : ℝ) := by
      exact_mod_cast ENat.toNat_le_toNat hcov_ge3 hfin
    have hlog_le : Real.log 3 ≤ Real.log ((Metric.coveringNumber (Real.toNNReal (1 / 4 : ℝ))
        (ProbabilityTheory.toEmpiricalL2 w '' weightedClassGs 1 1 1)).toNat : ℝ) :=
      Real.log_le_log (by norm_num) h3_le
    have hL_half : (Real.exp (-‖w 0‖ ^ 2 / 4)) ^ ((1 : ℝ) / 2) =
        Real.exp (-(64 * C_11 + 1)) := by
      rw [← Real.exp_mul, hw_norm]; congr 1; ring
    have hexp_inv : Real.exp (-(64 * C_11 + 1)) ≤ (64 * C_11 + 2)⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
      linarith [Real.add_one_le_exp (64 * C_11 + 1)]
    have hrhs_lt : C_11 * (Real.exp (-‖w 0‖ ^ 2 / 4)) ^ ((1 : ℝ) / 2) *
        (1 / 4 : ℝ) ^ (-(1 : ℝ)) * (1 + 1 ^ 1) * (1 + 1 ^ 1) ^ (1 : ℝ) ≤ 1 / 4 := by
      rw [hL_half]
      have hp1 : (1 / 4 : ℝ) ^ (-(1 : ℝ)) = 4 := by norm_num
      have hp2 : (1 + (1 : ℝ) ^ 1) ^ (1 : ℝ) = 2 := by norm_num
      rw [hp1, hp2]
      have hm := mul_le_mul_of_nonneg_left hexp_inv (show 0 ≤ 16 * C_11 by positivity)
      have hle_q : 16 * C_11 * (64 * C_11 + 2)⁻¹ ≤ 1 / 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hlog3_gt : 1 / 2 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have h := Real.add_one_le_exp (-1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (1 / 2 : ℝ))
      have hp : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]
        norm_num
      linarith
    linarith
  · rintro ⟨C_11, hC11, hall⟩
    let w : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (4 * C_11 + 1))
    let C : ℝ := 3 * ((M + 1 : ℕ) : ℝ)
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    let fn : Fin (M + 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun k _ ↦ 3 * (k.1 : ℝ)
    have hfn_mem : ∀ k : Fin (M + 1), fn k ∈ weightedClassGs 1 1 C := fun k ↦ by
      rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff]
      refine ⟨contDiff_const, fun u ↦ ?_, fun α h1 _ u ↦ ?_⟩
      · dsimp only [fn, C]
        rw [abs_of_nonneg (by positivity)]
        have hk : (k.1 : ℝ) ≤ (M + 1 : ℕ) := by exact_mod_cast k.2.le
        nlinarith [pow_nonneg (norm_nonneg u) 3]
      · dsimp only [fn]
        rw [Analysis.euclideanPartialDeriv_const, ite_eq_right_iff.2 fun h0 ↦ by omega, abs_zero]
        positivity
    have hcov_ge : ((M + 1 : ℕ) : ℕ∞) ≤ Metric.coveringNumber (Real.toNNReal 1)
        (ProbabilityTheory.toEmpiricalL2 w '' weightedClassGs 1 1 C) := by
      simp only [Metric.coveringNumber, le_iInf_iff]
      intro C_net _ hcov
      by_cases hfin_net : C_net.Finite
      · have hex_c : ∀ k : Fin (M + 1), ∃ c : hfin_net.toFinset,
            dist (ProbabilityTheory.toEmpiricalL2 w (fn k)) c.1 ≤ 1 := fun k ↦ by
          rcases Set.mem_iUnion₂.1 (hcov.subset_iUnion_closedBall ⟨fn k, hfn_mem k, rfl⟩) with
            ⟨c, hc, hd⟩
          rw [Metric.mem_closedBall, Real.coe_toNNReal 1 zero_le_one] at hd
          exact ⟨⟨c, hfin_net.mem_toFinset.2 hc⟩, hd⟩
        choose pickC hpickC using hex_c
        have hinj : Function.Injective pickC := fun k₁ k₂ heq ↦ by
          by_contra hne
          have hd1 := hpickC k₁; have hd2 := hpickC k₂; rw [heq] at hd1
          have htri := (dist_triangle_right (ProbabilityTheory.toEmpiricalL2 w (fn k₁))
            (ProbabilityTheory.toEmpiricalL2 w (fn k₂)) (pickC k₂).1).trans (add_le_add hd1 hd2)
          have hk_ne : (k₁.1 : ℤ) ≠ (k₂.1 : ℤ) := fun h ↦ hne (Fin.ext (Int.ofNat.inj h))
          have habs1 : (1 : ℝ) ≤ |(k₁.1 : ℝ) - (k₂.1 : ℝ)| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hk_ne)
          have hsep : (3 : ℝ) ≤ dist (ProbabilityTheory.toEmpiricalL2 w (fn k₁))
              (ProbabilityTheory.toEmpiricalL2 w (fn k₂)) := by
            rw [ProbabilityTheory.dist_toEmpiricalL2]
            refine le_of_sq_le_sq ?_ (ProbabilityTheory.empiricalL2Dist_nonneg w _ _)
            rw [ProbabilityTheory.empiricalL2Dist_sq,
              ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
            simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, fn]
            have hsq : (3 * (k₁.1 : ℝ) - 3 * (k₂.1 : ℝ)) ^ 2 =
                9 * |(k₁.1 : ℝ) - (k₂.1 : ℝ)| ^ 2 := by rw [sq_abs]; ring
            nlinarith
          linarith
        have hcard : M + 1 ≤ hfin_net.toFinset.card := by
          simpa using Fintype.card_le_of_injective pickC hinj
        rw [hfin_net.encard_eq_coe_toFinset_card]; exact_mod_cast hcard
      · rw [Set.Infinite.encard_eq hfin_net]; exact le_top
    obtain ⟨hfin, hbd⟩ := hall C hC_pos
    have hM_le : ((M + 1 : ℕ) : ℝ) ≤ ((Metric.coveringNumber (Real.toNNReal 1)
        (ProbabilityTheory.toEmpiricalL2 w '' weightedClassGs 1 1 C)).toNat : ℝ) := by
      exact_mod_cast ENat.toNat_le_toNat hcov_ge hfin
    have hlog_gt : 4 * C_11 + 1 < Real.log ((M + 1 : ℕ) : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      exact hM.trans_le (by exact_mod_cast Nat.le_succ M)
    have hlog_le := Real.log_le_log (by positivity) hM_le
    have hrhs_eq : C_11 * (1 : ℝ) ^ ((1 : ℝ) / 2) * (1 : ℝ) ^ (-(1 : ℝ)) * (1 + 1 ^ 1) *
        (1 + 1 ^ 1) ^ (1 : ℝ) = 4 * C_11 := by norm_num; ring
    linarith
  · rw [weightedClassGs_def]
    exact ProbabilityTheory.exists_weightedSmoothClass_unbounded_covering_at_s_zero N hN

/-! ### 3. Unbounded-`β` Discrepancy in  (`sinkhornFINAL.tex:538–540`) -/

/-- Counterexample to $\beta$-uniformity of $c_{d, s}$ across all $\beta \in \mathbb{N}^d$ in
: at $d = 1, s = 1$, $\Omega = [0, 1] e_0$ ($D_\Omega = 1$),
$P = Q = \delta_0$, $f^*(z) = g^*(z) = \frac{1}{2}\|z\|^2$, and $y = 0 \in \Omega$, the function
$x \mapsto x^\beta e^{f^*(x) + g^*(0) - \|x - 0\|^2/2} = x_0^m$ ($\beta = m e_0$) has
$\mathcal{C}^1(\Omega)$ norm $\ge m$, refuting any $\beta$-independent constant $c_{1, 1}$. -/
theorem not_beta_uniform_gibbsMonomial_smoothNorm :
    ¬ ∃ c_11 : ℝ, 0 < c_11 ∧
      ∀ (β : Fin 1 → ℕ) {Ω : Set (EuclideanSpace ℝ (Fin 1))},
        IsCompact Ω → (0 : EuclideanSpace ℝ (Fin 1)) ∈ Ω →
        ∀ {P Q : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure P]
          [IsProbabilityMeasure Q], P Ωᶜ = 0 → Q Ωᶜ = 0 →
        ∀ {f g : EuclideanSpace ℝ (Fin 1) → ℝ}, IsZeroMeanOptimalPotentialPair P Q f g →
        ∀ y ∈ Ω,
          holderSmoothNorm 1 Ω
            (fun x ↦ multiIndexMonomial β x * Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) ≤
            c_11 * Real.exp (Metric.diam Ω ^ 2) * (1 + Metric.diam Ω ^ (1 + ∑ i, β i)) := by
  rintro ⟨c_11, hc_pos, hall⟩
  let E := EuclideanSpace ℝ (Fin 1)
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (PiLp.norm_single 2 (fun _ : Fin 1 ↦ ℝ) 0 (1 : ℝ)).trans (by simp)
  let Ω : Set E := (fun t : ℝ ↦ t • e₀) '' Icc 0 1
  have hΩ_comp : IsCompact Ω := isCompact_Icc.image (continuous_id.smul continuous_const)
  have h0_mem : (0 : E) ∈ Ω := ⟨0, left_mem_Icc.2 zero_le_one, zero_smul ℝ e₀⟩
  have he₀_mem : e₀ ∈ Ω := ⟨1, right_mem_Icc.2 zero_le_one, one_smul ℝ e₀⟩
  have hdiam : Metric.diam Ω = 1 := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      rw [dist_eq_norm, ← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
    · have hd := Metric.dist_le_diam_of_mem hΩ_comp.isBounded h0_mem he₀_mem
      rwa [dist_zero_left, he₀_norm] at hd
  let P : Measure E := Measure.dirac 0
  have hPΩ : P Ωᶜ = 0 := by
    rw [Measure.dirac_apply' 0 hΩ_comp.isClosed.isOpen_compl.measurableSet]
    simp [h0_mem]
  let u : E → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  have hfg : IsZeroMeanOptimalPotentialPair P P u u := by
    refine ⟨(isOptimalPotentialPair_iff 1 P P u u).2
      ⟨by
        dsimp only [u]
        fun_prop,
      by
        dsimp only [u]
        fun_prop,
      integrable_dirac (by simp), integrable_dirac (by simp),
      fun x ↦ ⟨integrable_dirac (by simp), by
        rw [integral_dirac]
        simp [u]⟩,
      fun y ↦ ⟨integrable_dirac (by simp), by
        rw [integral_dirac]
        simp [u, norm_neg]⟩⟩,
      by
        rw [integral_dirac]
        simp [u]⟩
  obtain ⟨m_nat, hm_gt⟩ := exists_nat_gt (2 * Real.exp 1 * c_11 + 1)
  let m : ℕ := m_nat + 1
  let β : Fin 1 → ℕ := Pi.single 0 m
  have hβ_sum : (∑ i : Fin 1, β i) = m := by simp [β]
  have hbd := hall β hΩ_comp h0_mem hPΩ hPΩ hfg 0 h0_mem
  rw [hdiam, hβ_sum, one_pow, one_pow] at hbd
  let φ : E → ℝ := fun x ↦ multiIndexMonomial β x * Real.exp (u x + u 0 - ‖x - 0‖ ^ 2 / 2)
  have hφ_eq : φ = fun x : E ↦ (x 0) ^ m := by
    ext x
    dsimp only [φ, u]
    rw [multiIndexMonomial_def]
    simp [β]
  have hderiv_e₀ : |Analysis.euclideanPartialDeriv (Pi.single 0 1) φ e₀| = (m : ℝ) := by
    have hsum1 : (∑ i : Fin 1, (Pi.single 0 1 : Fin 1 → ℕ) i) = 1 := by simp
    rw [Analysis.euclideanPartialDeriv_def, hφ_eq]
    have hd0 := HasDerivAt.comp_hasFDerivAt e₀ (hasDerivAt_pow m (e₀ 0))
      ((EuclideanSpace.proj 0 : E →L[ℝ] ℝ).hasFDerivAt)
    have hd : HasFDerivAt (fun x : E ↦ (x 0) ^ m)
        (((m : ℝ) * (e₀ 0) ^ (m - 1)) • (EuclideanSpace.proj 0 : E →L[ℝ] ℝ)) e₀ :=
      hd0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [iteratedFDeriv_eq_of_eq_one hsum1 _ e₀ _ e₀
        (fun k ↦ by
          dsimp only [e₀]
          rw [multiIndexTuple_single_one]),
      hd.fderiv]
    have he₀_0 : e₀ 0 = 1 := by simp [e₀]
    change |(m : ℝ) * (e₀ 0) ^ (m - 1) * (e₀ 0)| = (m : ℝ)
    rw [he₀_0, one_pow, mul_one, mul_one]
    exact abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)
  have hφ_c1 : ContDiff ℝ 1 φ := by
    rw [hφ_eq]; exact ((EuclideanSpace.proj 0 : E →L[ℝ] ℝ).contDiff).pow m
  have hnorm_ge : (m : ℝ) ≤ holderSmoothNorm 1 Ω φ := by
    rw [← hderiv_e₀]
    exact partialDeriv_le_holderSmoothNorm le_rfl 0 hΩ_comp he₀_mem hφ_c1
  have hm_gt' : 2 * Real.exp 1 * c_11 + 1 < (m : ℝ) :=
    hm_gt.trans_le (by dsimp only [m]; exact_mod_cast Nat.le_succ m_nat)
  change holderSmoothNorm 1 Ω φ ≤ c_11 * Real.exp 1 * (1 + 1) at hbd
  linarith

/-! ### 4. Small-Diameter Pure-`D_Ω` Power Discrepancies (**Sections 4 & 5**) -/

private lemma log_half_one_add_exp_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 4 ≤ Real.log ((1 + Real.exp u) / 2) ∧ Real.log ((1 + Real.exp u) / 2) ≤ u := by
  have hpos : 0 < (1 + Real.exp u) / 2 := by positivity
  refine ⟨?_, ?_⟩
  · let t : ℝ := u / 4
    have ht0 : 0 ≤ t := by dsimp only [t]; positivity
    have ht1 : t ≤ 1 / 4 := by dsimp only [t]; linarith
    have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hm1 : (1 - t) * Real.exp t ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg t)
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    have hm2 : ((1 - t) * (1 + 2 * t)) * Real.exp t ≤ 1 + 2 * t := by
      have hm := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 1 + 2 * t)
      linarith
    have hquad_ge1 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
    have hexp_le1 : Real.exp t ≤ 1 + 2 * t := by
      have hm := mul_le_mul_of_nonneg_right hquad_ge1 (Real.exp_nonneg t)
      linarith
    have hlin_le : 1 + 2 * t ≤ (1 + Real.exp u) / 2 := by
      dsimp only [t]; linarith [Real.add_one_le_exp u]
    have hlog := Real.log_le_log (Real.exp_pos t) (hexp_le1.trans hlin_le)
    rwa [Real.log_exp] at hlog
  · have hle_exp : (1 + Real.exp u) / 2 ≤ Real.exp u := by
      linarith [Real.one_le_exp hu0]
    have hlog := Real.log_le_log hpos hle_exp
    rwa [Real.log_exp] at hlog

private abbrev twoPointOmega {d : ℕ} [NeZero d] (δ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (fun t : ℝ ↦ t • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin d))) '' Icc 0 δ

private abbrev twoPointProb {d : ℕ} [NeZero d] (δ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
    (1 / 2 : ℝ≥0∞) • Measure.dirac
      (δ • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin d)))

private abbrev twoPointPotRight {d : ℕ} [NeZero d] (δ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖y‖ ^ 2 / 2 - Real.log ((1 + Real.exp (δ * y 0)) / 2)

private lemma contDiff_norm_sq_div_two {d : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2) := by
  have h : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2) =
      fun x ↦ (∑ i : Fin d, (x i) ^ 2) / 2 :=
    funext fun x ↦ by rw [EuclideanSpace.real_norm_sq_eq]
  rw [h]
  exact (ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff).pow 2).div_const 2

private lemma contDiff_twoPointPotRight {d : ℕ} [NeZero d] (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (twoPointPotRight (d := d) δ) :=
  contDiff_norm_sq_div_two.sub
    (((contDiff_const.add (Real.contDiff_exp.comp
      (contDiff_const.mul
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff))).div_const 2).log
      fun _ ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
        positivity)

private lemma twoPointSample_spec {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] :
    let μ : Measure (ℕ → EuclideanSpace ℝ (Fin d)) := Measure.infinitePi fun _ : ℕ ↦ P;
    let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun i ω ↦ ω i;
    (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ (∀ i, HasLaw (X i) P μ) ∧
    (∀ ω : ℕ → EuclideanSpace ℝ (Fin d),
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) 0 :
        Measure (EuclideanSpace ℝ (Fin d))) = Measure.dirac (X 0 ω)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ ↦ P
  let X : ℕ → (ℕ → E) → E := fun i ω ↦ ω i
  have hX_m : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_law : ∀ i, HasLaw (X i) P μ :=
    fun i ↦ ⟨(hX_m i).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) i⟩
  have hX_ind : iIndepFun X μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX_m]
    have hid : (fun (ω : ℕ → E) (i : ℕ) ↦ X i ω) = id := rfl
    rw [hid, Measure.map_id]; dsimp only [μ]
    congr 1; funext i; exact (hX_law i).map_eq.symm
  refine ⟨hX_m, hX_ind, hX_law, fun ω ↦ ?_⟩
  rw [TauCeti.Probability.empiricalMeasure_toMeasure]; simp

private lemma twoPointInterval_spec {d : ℕ} [NeZero d] {δ : ℝ} (hδ : 0 < δ) :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ);
    let Ω_δ := twoPointOmega (d := d) δ;
    let P_δ := twoPointProb (d := d) δ;
    let Q₀ : Measure (EuclideanSpace ℝ (Fin d)) := Measure.dirac 0;
    let f_star : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2;
    let g_star := twoPointPotRight (d := d) δ;
    ‖e₀‖ = 1 ∧ IsCompact Ω_δ ∧ Convex ℝ Ω_δ ∧
    (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω_δ ∧ δ • e₀ ∈ Ω_δ ∧ Metric.diam Ω_δ = δ ∧
    IsProbabilityMeasure P_δ ∧ P_δ Ω_δᶜ = 0 ∧ Q₀ Ω_δᶜ = 0 ∧
    (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, Measurable φ →
      Integrable φ P_δ ∧ ∫ x, φ x ∂P_δ = (φ 0 + φ (δ • e₀)) / 2) ∧
    IsZeroMeanOptimalPotentialPair P_δ Q₀ f_star g_star ∧
    (∀ z : EuclideanSpace ℝ (Fin d),
      IsZeroMeanOptimalPotentialPair (Measure.dirac z) Q₀
        f_star (fun y ↦ ‖y‖ ^ 2 / 2 - ⟪z, y⟫)) ∧
    |Analysis.euclideanPartialDeriv (Pi.single 0 1)
      ((fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) - g_star) 0| = δ / 2 ∧
    (∀ s : ℕ, 1 ≤ s → holderDualNorm s Ω_δ P_δ Q₀ ≤ δ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) 0 (1 : ℝ)).trans (by simp)
  let Ω_δ : Set E := twoPointOmega (d := d) δ
  have hΩ_comp : IsCompact Ω_δ := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hΩ_conv : Convex ℝ Ω_δ := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
    dsimp only
    rw [add_smul, mul_smul, mul_smul]
  have h0_mem : (0 : E) ∈ Ω_δ := ⟨0, left_mem_Icc.2 hδ.le, zero_smul ℝ e₀⟩
  have hδ_mem : δ • e₀ ∈ Ω_δ := ⟨δ, right_mem_Icc.2 hδ.le, rfl⟩
  have hdiam : Metric.diam Ω_δ = δ := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le hδ.le ?_
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      rw [dist_eq_norm, ← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
    · have hd := Metric.dist_le_diam_of_mem hΩ_comp.isBounded h0_mem hδ_mem
      rwa [dist_zero_left, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hδ.le] at hd
  let P_δ : Measure E := twoPointProb (d := d) δ
  let Q₀ : Measure E := Measure.dirac 0
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hP_prob : IsProbabilityMeasure P_δ := by
    refine ⟨?_⟩
    simp only [P_δ, twoPointProb, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  have : IsProbabilityMeasure P_δ := hP_prob
  have hPΩ : P_δ Ω_δᶜ = 0 := by
    have hm_c := hΩ_comp.isClosed.isOpen_compl.measurableSet
    simp only [P_δ, twoPointProb, add_apply, smul_apply]
    rw [Measure.dirac_apply' _ hm_c, Measure.dirac_apply' _ hm_c,
      indicator_of_notMem (notMem_compl_iff.2 h0_mem),
      indicator_of_notMem (notMem_compl_iff.2 hδ_mem), smul_zero, add_zero]
  have hQΩ : Q₀ Ω_δᶜ = 0 := by
    rw [Measure.dirac_apply' _ hΩ_comp.isClosed.isOpen_compl.measurableSet,
      indicator_of_notMem (notMem_compl_iff.2 h0_mem)]
  have hint_P : ∀ φ : E → ℝ, Measurable φ →
      Integrable φ P_δ ∧ ∫ x, φ x ∂P_δ = (φ 0 + φ (δ • e₀)) / 2 := fun φ _ ↦ by
    have hi0 : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) :=
      (integrable_dirac (a := (0 : E)) (by simp)).smul_measure hhalf_ne
    have hi1 : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac (δ • e₀)) :=
      (integrable_dirac (a := δ • e₀) (by simp)).smul_measure hhalf_ne
    refine ⟨hi0.add_measure hi1, ?_⟩
    rw [show P_δ = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (δ • e₀)
      from rfl, integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    have hto : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rw [smul_eq_mul, smul_eq_mul, hto]
    ring
  let f_star : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let g_star : E → ℝ := twoPointPotRight (d := d) δ
  have hf_m : Measurable f_star := by
    dsimp only [f_star]
    fun_prop
  have hg_m : Measurable g_star := (contDiff_twoPointPotRight (d := d) δ).continuous.measurable
  have hinner_e₀ : ∀ y : E, ⟪δ • e₀, y⟫ = δ * y 0 := fun y ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply,
      Finset.sum_eq_single (0 : Fin d)]
    · simp [e₀]
    · intro j _ hj0
      simp [e₀, hj0]
    · intro h
      exact (h (Finset.mem_univ 0)).elim
  have hzm_star : IsZeroMeanOptimalPotentialPair P_δ Q₀ f_star g_star := by
    have hg0 : g_star 0 = 0 := by
      dsimp only [g_star, twoPointPotRight]
      have h00 : (0 : E) 0 = 0 := rfl
      rw [h00, mul_zero, Real.exp_zero]
      norm_num [Real.log_one]
    refine ⟨(isOptimalPotentialPair_iff 1 P_δ Q₀ f_star g_star).2
      ⟨hf_m, hg_m, (hint_P f_star hf_m).1, integrable_dirac (by simp),
      fun x ↦ ⟨integrable_dirac (by simp), ?_⟩,
      fun y ↦ ?_⟩, by rw [integral_dirac, hg0]⟩
    · rw [integral_dirac, hg0]
      simp [f_star]
    · have hker_m : Measurable (fun x : E ↦
          Real.exp ((f_star x + g_star y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0))) :=
        Real.measurable_exp.comp (((hf_m.add measurable_const).sub
          ((((continuous_id.sub continuous_const).norm.pow 2).measurable).div_const 2)).div_const _)
      obtain ⟨hi_k, hv_k⟩ := hint_P _ hker_m
      refine ⟨hi_k, hv_k.trans ?_⟩
      simp only [NNReal.coe_one, div_one, f_star, g_star, norm_zero, zero_pow two_ne_zero,
        zero_div, zero_add, zero_sub, norm_neg]
      have hpos_arg : 0 < (1 + Real.exp (δ * y 0)) / 2 := by positivity
      have hexp0 : Real.exp (‖y‖ ^ 2 / 2 - Real.log ((1 + Real.exp (δ * y 0)) / 2) -
          ‖y‖ ^ 2 / 2) = ((1 + Real.exp (δ * y 0)) / 2)⁻¹ := by
        rw [show ‖y‖ ^ 2 / 2 - Real.log ((1 + Real.exp (δ * y 0)) / 2) - ‖y‖ ^ 2 / 2 =
          -Real.log ((1 + Real.exp (δ * y 0)) / 2) by ring,
          Real.exp_neg, Real.exp_log hpos_arg]
      have hexp1 : Real.exp (‖δ • e₀‖ ^ 2 / 2 +
          (‖y‖ ^ 2 / 2 - Real.log ((1 + Real.exp (δ * y 0)) / 2)) -
          ‖δ • e₀ - y‖ ^ 2 / 2) =
          Real.exp (δ * y 0) * ((1 + Real.exp (δ * y 0)) / 2)⁻¹ := by
        have hsq : ‖δ • e₀‖ ^ 2 / 2 + ‖y‖ ^ 2 / 2 - ‖δ • e₀ - y‖ ^ 2 / 2 = δ * y 0 := by
          rw [norm_sub_sq_real, hinner_e₀ y]
          ring
        rw [show ‖δ • e₀‖ ^ 2 / 2 + (‖y‖ ^ 2 / 2 - Real.log ((1 + Real.exp (δ * y 0)) / 2)) -
          ‖δ • e₀ - y‖ ^ 2 / 2 = δ * y 0 - Real.log ((1 + Real.exp (δ * y 0)) / 2) by
          linarith [hsq], sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hpos_arg]
      rw [hexp0, hexp1]
      field_simp [hpos_arg.ne']
  have hzm_dirac : ∀ z : E, IsZeroMeanOptimalPotentialPair (Measure.dirac z) Q₀
      f_star (fun y ↦ ‖y‖ ^ 2 / 2 - ⟪z, y⟫) := fun z ↦ by
    let gz : E → ℝ := fun y ↦ ‖y‖ ^ 2 / 2 - ⟪z, y⟫
    have hgz_m : Measurable gz :=
      (((continuous_norm.pow 2).div_const 2).sub (continuous_const.inner continuous_id)).measurable
    refine ⟨(isOptimalPotentialPair_iff 1 (Measure.dirac z) Q₀ f_star gz).2
      ⟨hf_m, hgz_m, integrable_dirac (by simp), integrable_dirac (by simp),
      fun x ↦ ⟨integrable_dirac (by simp), ?_⟩,
      fun y ↦ ⟨integrable_dirac (by simp), ?_⟩⟩,
      by
        rw [integral_dirac]
        simp⟩
    · rw [integral_dirac]
      simp [f_star, gz]
    · rw [integral_dirac]
      simp only [NNReal.coe_one, div_one, f_star, gz]
      rw [show ‖z‖ ^ 2 / 2 + (‖y‖ ^ 2 / 2 - ⟪z, y⟫) - ‖z - y‖ ^ 2 / 2 = 0 by
        rw [norm_sub_sq_real]
        ring, Real.exp_zero]
  have hderiv0 : |Analysis.euclideanPartialDeriv (Pi.single 0 1)
      ((fun y : E ↦ ‖y‖ ^ 2 / 2) - g_star) 0| = δ / 2 := by
    have hdiff_eq : ((fun y : E ↦ ‖y‖ ^ 2 / 2) - g_star) =
        fun y : E ↦ Real.log ((1 + Real.exp (δ * y 0)) / 2) := by
      ext y
      dsimp only [Pi.sub_apply, g_star]
      ring
    have hsum1 : (∑ i : Fin d, (Pi.single 0 1 : Fin d → ℕ) i) = 1 := by simp
    rw [Analysis.euclideanPartialDeriv_def, hdiff_eq]
    let L₀ : E →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hd_in : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (δ * t)) / 2) (δ / 2) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ δ * t) δ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul δ
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (δ * t)) (Real.exp (δ * 0) * δ) 0 := h1.exp
      simpa using (h2.const_add 1).div_const 2
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log ((1 + Real.exp (δ * t)) / 2)) (δ / 2) 0 := by
      simpa using hd_in.log (by positivity)
    have hd0 := HasDerivAt.comp_hasFDerivAt 0 hd_log L₀.hasFDerivAt
    have hd_f : HasFDerivAt (fun y : E ↦ Real.log ((1 + Real.exp (δ * y 0)) / 2))
        ((δ / 2) • L₀) 0 :=
      hd0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [iteratedFDeriv_eq_of_eq_one hsum1 _ 0 _ e₀
        (fun k ↦ by
          dsimp only [e₀]
          rw [multiIndexTuple_single_one]),
      hd_f.fderiv]
    have he₀_0 : e₀ 0 = 1 := by simp [e₀]
    change |(δ / 2) * (e₀ 0)| = δ / 2
    rw [he₀_0, mul_one, abs_of_pos (half_pos hδ)]
  have hdual_le : ∀ s : ℕ, 1 ≤ s → holderDualNorm s Ω_δ P_δ Q₀ ≤ δ := fun s hs ↦ by
    let U := {f : E → ℝ // ContDiff ℝ s f ∧ holderSmoothNorm s Ω_δ f ≤ 1}
    have h0_U : (0 : E → ℝ) ∈ {f : E → ℝ | ContDiff ℝ s f ∧ holderSmoothNorm s Ω_δ f ≤ 1} := by
      refine ⟨contDiff_const, ?_⟩
      rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
      have hzero : (∑ k ∈ Finset.range (s + 1),
          ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
            (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
            sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α (0 : E → ℝ) x|) '' Ω_δ)) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun α _ ↦ by
          have himg : ((fun x ↦ |Analysis.euclideanPartialDeriv α (0 : E → ℝ) x|) '' Ω_δ) =
              {0} := by
            ext r; simp only [mem_image, mem_singleton_iff]
            constructor
            · rintro ⟨x, _, rfl⟩
              change |Analysis.euclideanPartialDeriv α (fun _ ↦ (0 : ℝ)) x| = 0
              simp [Analysis.euclideanPartialDeriv_const]
            · rintro rfl; refine ⟨0, h0_mem, ?_⟩
              change |Analysis.euclideanPartialDeriv α (fun _ ↦ (0 : ℝ)) 0| = 0
              simp [Analysis.euclideanPartialDeriv_const]
          rw [himg, csSup_singleton]
      rw [hzero]; exact zero_le_one
    have : Nonempty U := ⟨⟨0, h0_U⟩⟩
    rw [holderDualNorm_def]
    refine ciSup_le fun f ↦ ?_
    let ψ : ℝ → ℝ := fun t ↦ f.1 (t • e₀)
    have hf_c1 : ContDiff ℝ 1 f.1 := f.2.1.of_le (Nat.cast_le.2 hs)
    have hψ_deriv : ∀ t ∈ Icc 0 δ, HasDerivAt ψ
        (Analysis.euclideanPartialDeriv (Pi.single 0 1) f.1 (t • e₀)) t := fun t _ ↦ by
      have hf_d : DifferentiableAt ℝ f.1 (t • e₀) := (hf_c1.differentiable one_ne_zero) (t • e₀)
      have hsm : HasDerivAt (fun r : ℝ ↦ r • e₀) e₀ t := by
        simpa [one_smul] using (hasDerivAt_id t).smul_const e₀
      have hcomp := hf_d.hasFDerivAt.comp_hasDerivAt t hsm
      have heq_d : fderiv ℝ f.1 (t • e₀) e₀ =
          Analysis.euclideanPartialDeriv (Pi.single 0 1) f.1 (t • e₀) := by
        have hsum1 : (∑ i : Fin d, (Pi.single 0 1 : Fin d → ℕ) i) = 1 := by simp
        rw [Analysis.euclideanPartialDeriv_def,
          iteratedFDeriv_eq_of_eq_one hsum1 _ (t • e₀) _ e₀
            (fun k ↦ by dsimp only [e₀]; rw [multiIndexTuple_single_one])]
      rwa [heq_d] at hcomp
    have hψ_diff : DifferentiableOn ℝ ψ (Icc 0 δ) :=
      fun t ht ↦ (hψ_deriv t ht).differentiableAt.differentiableWithinAt
    have hψ_bd : ∀ t ∈ Icc 0 δ, ‖derivWithin ψ (Icc 0 δ) t‖ ≤ 1 := fun t ht ↦ by
      rw [(hψ_deriv t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hδ t ht),
        Real.norm_eq_abs]
      exact (partialDeriv_le_holderSmoothNorm hs 0 hΩ_comp ⟨t, ht, rfl⟩ f.2.1).trans f.2.2
    have hmvt := (convex_Icc 0 δ).norm_image_sub_le_of_norm_derivWithin_le hψ_diff hψ_bd
      (left_mem_Icc.2 hδ.le) (right_mem_Icc.2 hδ.le)
    simp only [ψ, zero_smul, Real.norm_eq_abs, sub_zero, abs_of_pos hδ, one_mul] at hmvt
    rw [integral_dirac, (hint_P f.1 hf_c1.continuous.measurable).2]
    linarith [(abs_le.1 hmvt).1, (abs_le.1 hmvt).2, hδ]
  exact ⟨he₀_norm, hΩ_comp, hΩ_conv, h0_mem, hδ_mem, hdiam, hP_prob, hPΩ, hQΩ,
    hint_P, hzm_star, hzm_dirac, hderiv0, hdual_le⟩

/-- Counterexample to the pure-$D_\Omega$ power bound in  in every
dimension $d \ge 1$ and smoothness order $s \ge 1$: as $D_\Omega = \delta \to 0^+$,
$\|D^{e_0}(g^* - g_n)\|_{\infty, \Omega_\delta}^2 \ge \delta^2 / 4$ whereas
$D_\Omega^2 e^{2 D_\Omega^2}(\|h_n - h^*\|_\infty^2 + D_\Omega^{2s}
\|P - P_n\|_{\mathcal{C}^s_1}^2) = O(\delta^4)$. -/
theorem not_pure_diam_power_technical1 {d : ℕ} [NeZero d] {s : ℕ} (hs : 1 ≤ s) :
    ¬ ∃ c_ds : ℝ, 0 < c_ds ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q Pn : Measure (EuclideanSpace ℝ (Fin d))}
        [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Pn],
      P Ωᶜ = 0 → Q Ωᶜ = 0 → Pn Ωᶜ = 0 →
      ∀ {f g fn gn : EuclideanSpace ℝ (Fin d) → ℝ},
      IsZeroMeanOptimalPotentialPair P Q f g →
      IsZeroMeanOptimalPotentialPair Pn Q fn gn →
        let α : Fin d → ℕ := Pi.single 0 1;
        let M_h := sSup ((fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          |(fn z.1 + gn z.2) - (f z.1 + g z.2)|) '' (Ω ×ˢ Ω));
        (sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α g y -
            Analysis.euclideanPartialDeriv α gn y|) '' Ω)) ^ 2 ≤
          c_ds * Metric.diam Ω ^ 2 * Real.exp (2 * Metric.diam Ω ^ 2) *
            (M_h ^ 2 + Metric.diam Ω ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2) := by
  rintro ⟨c_ds, hc_pos, hall⟩
  let E := EuclideanSpace ℝ (Fin d)
  let δ : ℝ := min 1 (1 / Real.sqrt (16 * c_ds * Real.exp 2 + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_sq_le : δ ^ 2 ≤ 1 / (16 * c_ds * Real.exp 2 + 1) := by
    have h1 := pow_le_pow_left₀ hδ_pos.le (min_le_right 1 _) 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h1
  obtain ⟨he₀, hΩ_c, _, h0_m, _, hdiam, hP_p, hPΩ, hQΩ, _, hzm_s, hzm_d, hder0, hdual⟩ :=
    twoPointInterval_spec (d := d) hδ_pos
  have : IsProbabilityMeasure (twoPointProb (d := d) δ) := hP_p
  let gn : E → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let f_star : E → ℝ := gn
  let g_star := twoPointPotRight (d := d) δ
  let Ω_δ := twoPointOmega (d := d) δ
  let P_δ := twoPointProb (d := d) δ
  let Q₀ : Measure E := Measure.dirac 0
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have hzm0 : IsZeroMeanOptimalPotentialPair Q₀ Q₀ f_star gn := by
    have h0 := hzm_d 0
    have hfn : (fun y : E ↦ ‖y‖ ^ 2 / 2 - ⟪(0 : E), y⟫) = gn := by
      ext y
      simp [gn]
    rwa [hfn] at h0
  have hbd := hall hΩ_c hPΩ hQΩ hQΩ hzm_s hzm0
  -- Upper-bound `M_h ≤ δ ^ 2` on `Ω_δ ×ˢ Ω_δ`
  have hMh_le : sSup ((fun z : E × E ↦ |(f_star z.1 + gn z.2) - (f_star z.1 + g_star z.2)|) ''
      (Ω_δ ×ˢ Ω_δ)) ≤ δ ^ 2 := by
    refine csSup_le ⟨_, ⟨(0, 0), ⟨h0_m, h0_m⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨x, y⟩, ⟨_, ⟨t, ht, rfl⟩⟩, rfl⟩
    have hy0 : (t • (EuclideanSpace.single 0 (1 : ℝ) : E)) 0 = t := by
      change t * (EuclideanSpace.single 0 (1 : ℝ) : E) 0 = t
      simp
    have harg_nn : 0 ≤ δ * t := mul_nonneg hδ_pos.le ht.1
    have harg_le1 : δ * t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2 hδ_pos.le).trans
      (by nlinarith [hδ1])
    obtain ⟨hlog0, hlog_u⟩ := log_half_one_add_exp_bounds harg_nn harg_le1
    have hdiff : |(f_star x + gn (t • (EuclideanSpace.single 0 (1 : ℝ) : E))) -
        (f_star x + g_star (t • (EuclideanSpace.single 0 (1 : ℝ) : E)))| =
        Real.log ((1 + Real.exp (δ * t)) / 2) := by
      dsimp only [gn, g_star, twoPointPotRight]
      rw [hy0, show (f_star x + ‖t • (EuclideanSpace.single 0 (1 : ℝ) : E)‖ ^ 2 / 2) -
        (f_star x + (‖t • (EuclideanSpace.single 0 (1 : ℝ) : E)‖ ^ 2 / 2 -
          Real.log ((1 + Real.exp (δ * t)) / 2))) =
        Real.log ((1 + Real.exp (δ * t)) / 2) by ring]
      exact abs_of_nonneg (by linarith)
    dsimp only
    rw [hdiff]
    exact hlog_u.trans (by nlinarith [ht.2, hδ_pos.le])
  -- Lower-bound LHS `≥ (δ / 2) ^ 2` via `y = 0 ∈ Ω_δ`
  have hlhs_ge : (δ / 2) ^ 2 ≤ (sSup ((fun y ↦
      |Analysis.euclideanPartialDeriv (Pi.single 0 1) g_star y -
       Analysis.euclideanPartialDeriv (Pi.single 0 1) gn y|) '' Ω_δ)) ^ 2 := by
    have hlin_sub : ∀ y : E, Analysis.euclideanPartialDeriv (Pi.single 0 1) g_star y -
        Analysis.euclideanPartialDeriv (Pi.single 0 1) gn y =
        -(Analysis.euclideanPartialDeriv (Pi.single 0 1) (gn - g_star) y) := fun y ↦ by
      have hg_c : ContDiff ℝ (⊤ : ℕ∞) g_star := contDiff_twoPointPotRight (d := d) δ
      have hgn_c : ContDiff ℝ (⊤ : ℕ∞) gn := contDiff_norm_sq_div_two
      rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
        Analysis.euclideanPartialDeriv_def,
        iteratedFDeriv_sub_apply (hgn_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
          (hg_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
      simp only [sub_apply]
      ring
    have hbdd : BddAbove ((fun y ↦
        |Analysis.euclideanPartialDeriv (Pi.single 0 1) g_star y -
         Analysis.euclideanPartialDeriv (Pi.single 0 1) gn y|) '' Ω_δ) := by
      have hdiff_c : ContDiff ℝ (⊤ : ℕ∞) (gn - g_star) :=
        contDiff_norm_sq_div_two.sub (contDiff_twoPointPotRight (d := d) δ)
      have heq_img : (fun y ↦ |Analysis.euclideanPartialDeriv (Pi.single 0 1) g_star y -
          Analysis.euclideanPartialDeriv (Pi.single 0 1) gn y|) =
          fun y ↦ |Analysis.euclideanPartialDeriv (Pi.single 0 1) (gn - g_star) y| := by
        ext y
        rw [hlin_sub y, abs_neg]
      rw [heq_img]
      exact (hΩ_c.image (Analysis.contDiff_euclideanPartialDeriv (s := 0) (Pi.single 0 1)
        (hdiff_c.of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove
    have h0_le : δ / 2 ≤ sSup ((fun y ↦
        |Analysis.euclideanPartialDeriv (Pi.single 0 1) g_star y -
         Analysis.euclideanPartialDeriv (Pi.single 0 1) gn y|) '' Ω_δ) := by
      have h0_val : |Analysis.euclideanPartialDeriv (Pi.single 0 1) g_star 0 -
          Analysis.euclideanPartialDeriv (Pi.single 0 1) gn 0| = δ / 2 := by
        rw [hlin_sub 0, abs_neg]
        exact hder0
      rw [← h0_val]
      exact le_csSup hbdd ⟨0, h0_m, rfl⟩
    exact pow_le_pow_left₀ (by positivity) h0_le 2
  -- Combine upper and lower bounds to reach contradiction
  have hdual_nn : 0 ≤ holderDualNorm s Ω_δ P_δ Q₀ :=
    (holderDualNorm_properties s hΩ_c ⟨0, h0_m⟩ hPΩ hQΩ hQΩ).1
  have hMh_cont : Continuous (fun z : E × E ↦
      |(f_star z.1 + gn z.2) - (f_star z.1 + g_star z.2)|) :=
    ((contDiff_norm_sq_div_two.continuous.comp continuous_fst).add
      (contDiff_norm_sq_div_two.continuous.comp continuous_snd) |>.sub
      ((contDiff_norm_sq_div_two.continuous.comp continuous_fst).add
        ((contDiff_twoPointPotRight (d := d) δ).continuous.comp continuous_snd))).abs
  have hMh_nn : 0 ≤ sSup ((fun z : E × E ↦ |(f_star z.1 + gn z.2) - (f_star z.1 + g_star z.2)|) ''
      (Ω_δ ×ˢ Ω_δ)) :=
    (abs_nonneg _).trans (le_csSup ((hΩ_c.prod hΩ_c).image hMh_cont).bddAbove
      ⟨(0, 0), ⟨h0_m, h0_m⟩, rfl⟩)
  have hpow_2s : δ ^ (2 * s) ≤ δ ^ 2 :=
    pow_le_pow_of_le_one hδ_pos.le hδ1 (by omega)
  have hdual_sq : (holderDualNorm s Ω_δ P_δ Q₀) ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ hdual_nn (hdual s hs) 2
  have hsum_inner : (sSup ((fun z : E × E ↦ |(f_star z.1 + gn z.2) - (f_star z.1 + g_star z.2)|) ''
      (Ω_δ ×ˢ Ω_δ))) ^ 2 + δ ^ (2 * s) * (holderDualNorm s Ω_δ P_δ Q₀) ^ 2 ≤ 2 * δ ^ 4 := by
    have h1 : (sSup ((fun z : E × E ↦ |(f_star z.1 + gn z.2) - (f_star z.1 + g_star z.2)|) ''
        (Ω_δ ×ˢ Ω_δ))) ^ 2 ≤ δ ^ 4 := by
      have := pow_le_pow_left₀ hMh_nn hMh_le 2
      rwa [show (δ ^ 2) ^ 2 = δ ^ 4 by ring] at this
    have h2 : δ ^ (2 * s) * (holderDualNorm s Ω_δ P_δ Q₀) ^ 2 ≤ δ ^ 4 :=
      (mul_le_mul hpow_2s hdual_sq (sq_nonneg _) (by positivity)).trans_eq (by ring)
    linarith
  have hexp_le : Real.exp (2 * δ ^ 2) ≤ Real.exp 2 :=
    Real.exp_le_exp.2 (by nlinarith [hδ_pos.le, hδ1])
  rw [hdiam] at hbd
  have hrhs_le : c_ds * δ ^ 2 * Real.exp (2 * δ ^ 2) *
      ((sSup ((fun z : E × E ↦ |(f_star z.1 + gn z.2) - (f_star z.1 + g_star z.2)|) ''
        (Ω_δ ×ˢ Ω_δ))) ^ 2 + δ ^ (2 * s) * (holderDualNorm s Ω_δ P_δ Q₀) ^ 2) ≤
      2 * c_ds * Real.exp 2 * δ ^ 6 := by
    calc _ ≤ c_ds * δ ^ 2 * Real.exp 2 * (2 * δ ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hsum_inner
            (by positivity) (by positivity)
      _ = 2 * c_ds * Real.exp 2 * δ ^ 6 := by ring
  have hδ6_lt : 2 * c_ds * Real.exp 2 * δ ^ 6 < (δ / 2) ^ 2 := by
    have h1 : 2 * c_ds * Real.exp 2 * δ ^ 4 < 1 / 4 := by
      have hδ4_le : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ_pos.le hδ1 (by omega)
      have hm1 := mul_le_mul_of_nonneg_left (hδ4_le.trans hδ_sq_le)
        (show 0 ≤ 2 * c_ds * Real.exp 2 by positivity)
      refine hm1.trans_lt ?_
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      linarith [mul_pos hc_pos (Real.exp_pos 2)]
    have hm2 := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hδ_pos)
    linarith [show 2 * c_ds * Real.exp 2 * δ ^ 4 * δ ^ 2 = 2 * c_ds * Real.exp 2 * δ ^ 6 by ring,
      show (1 / 4 : ℝ) * δ ^ 2 = (δ / 2) ^ 2 by ring]
  linarith [hlhs_ge.trans (hbd.trans hrhs_le)]

/-- Counterexample to the pure-$D_\Omega^{2s}$ bound in  in every
dimension $d \ge 1$ and smoothness order $s \ge 2$: on $\Omega_\delta = [0, \delta] e_0$ with
$P_\delta = \frac{1}{2}(\delta_0 + \delta_{\delta e_0})$, $Q = \delta_0$, $P_n = \delta_0$, the
marginal $L^2$ sum is identically $0$ while $\frac{1}{2} e^{-2 D_\Omega^2}(\|f_n - f^*\|_\infty^2 +
\|g_n - g^*\|_\infty^2) - c_{d, s} D_\Omega^{2s} \|P - P_n\|_{\mathcal{C}^s_1}^2 > 0$ for small
$\delta > 0$. -/
theorem not_pure_diam_power_uniform_poten {d : ℕ} [NeZero d] {s : ℕ} (hs : 2 ≤ s) :
    ¬ ∃ c_ds : ℝ, 0 < c_ds ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q Pn : Measure (EuclideanSpace ℝ (Fin d))}
        [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Pn],
      P Ωᶜ = 0 → Q Ωᶜ = 0 → Pn Ωᶜ = 0 →
      ∀ {f g fn gn : EuclideanSpace ℝ (Fin d) → ℝ},
      IsZeroMeanOptimalPotentialPair P Q f g →
      IsZeroMeanOptimalPotentialPair Pn Q fn gn →
        (1 / 2 : ℝ) * Real.exp (-2 * Metric.diam Ω ^ 2) *
            ((sSup ((fun x ↦ |fn x - f x|) '' Ω)) ^ 2 +
             (sSup ((fun y ↦ |gn y - g y|) '' Ω)) ^ 2) -
          c_ds * Metric.diam Ω ^ (2 * s) * (holderDualNorm s Ω P Pn) ^ 2 ≤
          (∫ x, (fn x - f x) ^ 2 ∂P) + ∫ y, (gn y - g y) ^ 2 ∂Q := by
  rintro ⟨c_ds, hc_pos, hall⟩
  let E := EuclideanSpace ℝ (Fin d)
  let δ : ℝ := min 1 (1 / Real.sqrt (64 * c_ds * Real.exp 2 + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_sq_le : δ ^ 2 ≤ 1 / (64 * c_ds * Real.exp 2 + 1) := by
    have h1 := pow_le_pow_left₀ hδ_pos.le (min_le_right 1 _) 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h1
  obtain ⟨_, hΩ_c, _, h0_m, hδ_m, hdiam, hP_p, hPΩ, hQΩ, _, hzm_s, hzm_d, _, hdual⟩ :=
    twoPointInterval_spec (d := d) hδ_pos
  have : IsProbabilityMeasure (twoPointProb (d := d) δ) := hP_p
  let gn : E → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let f_star : E → ℝ := gn
  let g_star := twoPointPotRight (d := d) δ
  let Ω_δ := twoPointOmega (d := d) δ
  let P_δ := twoPointProb (d := d) δ
  let Q₀ : Measure E := Measure.dirac 0
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have hzm0 : IsZeroMeanOptimalPotentialPair Q₀ Q₀ f_star gn := by
    have h0 := hzm_d 0
    have hfn : (fun y : E ↦ ‖y‖ ^ 2 / 2 - ⟪(0 : E), y⟫) = gn := by
      ext y
      simp [gn]
    rwa [hfn] at h0
  have hbd := hall hΩ_c hPΩ hQΩ hQΩ hzm_s hzm0
  -- RHS is `0` since `fn = f_star` and `gn 0 = g_star 0 = 0`
  have hrhs0 : (∫ x, (f_star x - f_star x) ^ 2 ∂P_δ) + ∫ y, (gn y - g_star y) ^ 2 ∂Q₀ = 0 := by
    simp only [sub_self, zero_pow two_ne_zero, integral_zero, zero_add]
    rw [integral_dirac]
    dsimp only [gn, g_star]
    simp [Real.log_one]
  -- Lower-bound `sSup |gn - g_star| ≥ δ ^ 2 / 4` via `y = δ • e₀ ∈ Ω_δ`
  have hsup_g_ge : δ ^ 2 / 4 ≤ sSup ((fun y ↦ |gn y - g_star y|) '' Ω_δ) := by
    have hcont : Continuous (fun y : E ↦ |gn y - g_star y|) :=
      (contDiff_norm_sq_div_two.continuous.sub
        (contDiff_twoPointPotRight (d := d) δ).continuous).abs
    have hpt : δ ^ 2 / 4 ≤ |gn (δ • e₀) - g_star (δ • e₀)| := by
      have hy0 : (δ • e₀) 0 = δ := by
        change δ * e₀ 0 = δ
        simp [e₀]
      have harg_le1 : δ * δ ≤ 1 := by nlinarith [hδ_pos.le, hδ1]
      obtain ⟨hlow, _⟩ := log_half_one_add_exp_bounds (by positivity : 0 ≤ δ * δ) harg_le1
      dsimp only [gn, g_star, twoPointPotRight]
      rw [hy0, show ‖δ • e₀‖ ^ 2 / 2 - (‖δ • e₀‖ ^ 2 / 2 - Real.log ((1 + Real.exp (δ * δ)) / 2)) =
        Real.log ((1 + Real.exp (δ * δ)) / 2) by ring, abs_of_nonneg (by linarith)]
      linarith [show δ * δ / 4 = δ ^ 2 / 4 by ring]
    exact hpt.trans (le_csSup (hΩ_c.image hcont).bddAbove ⟨δ • e₀, hδ_m, rfl⟩)
  have hsup_sq : δ ^ 4 / 16 ≤
      (sSup ((fun x ↦ |f_star x - f_star x|) '' Ω_δ)) ^ 2 +
      (sSup ((fun y ↦ |gn y - g_star y|) '' Ω_δ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsup_g_ge 2
    linarith [sq_nonneg (sSup ((fun x ↦ |f_star x - f_star x|) '' Ω_δ)),
      show (δ ^ 2 / 4) ^ 2 = δ ^ 4 / 16 by ring]
  have hexp_ge : Real.exp (-2) ≤ Real.exp (-2 * δ ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [hδ_pos.le, hδ1])
  have hpos_term : (1 / 32 : ℝ) * Real.exp (-2) * δ ^ 4 ≤
      (1 / 2 : ℝ) * Real.exp (-2 * δ ^ 2) *
        ((sSup ((fun x ↦ |f_star x - f_star x|) '' Ω_δ)) ^ 2 +
         (sSup ((fun y ↦ |gn y - g_star y|) '' Ω_δ)) ^ 2) := by
    calc (1 / 32 : ℝ) * Real.exp (-2) * δ ^ 4
      _ = (1 / 2 : ℝ) * Real.exp (-2) * (δ ^ 4 / 16) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-2 * δ ^ 2) *
            ((sSup ((fun x ↦ |f_star x - f_star x|) '' Ω_δ)) ^ 2 +
             (sSup ((fun y ↦ |gn y - g_star y|) '' Ω_δ)) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_ge (by positivity)) hsup_sq
            (by positivity) (by positivity)
  have hdual_nn : 0 ≤ holderDualNorm s Ω_δ P_δ Q₀ :=
    (holderDualNorm_properties s hΩ_c ⟨0, h0_m⟩ hPΩ hQΩ hQΩ).1
  have hneg_term : c_ds * δ ^ (2 * s) * (holderDualNorm s Ω_δ P_δ Q₀) ^ 2 ≤ c_ds * δ ^ 6 := by
    have hp : δ ^ (2 * s) ≤ δ ^ 4 := pow_le_pow_of_le_one hδ_pos.le hδ1 (by omega)
    have hd2 : (holderDualNorm s Ω_δ P_δ Q₀) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ hdual_nn (hdual s (by omega)) 2
    calc c_ds * δ ^ (2 * s) * (holderDualNorm s Ω_δ P_δ Q₀) ^ 2
      _ ≤ c_ds * δ ^ 4 * δ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp hc_pos.le) hd2 (sq_nonneg _) (by positivity)
      _ = c_ds * δ ^ 6 := by ring
  rw [hdiam, hrhs0] at hbd
  have hstrict : c_ds * δ ^ 6 < (1 / 32 : ℝ) * Real.exp (-2) * δ ^ 4 := by
    have h1 : c_ds * δ ^ 2 < (1 / 32 : ℝ) * Real.exp (-2) := by
      have hm := mul_le_mul_of_nonneg_left hδ_sq_le hc_pos.le
      refine hm.trans_lt ?_
      rw [mul_one_div, Real.exp_neg, lt_mul_inv_iff₀ (Real.exp_pos 2),
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith [mul_pos hc_pos (Real.exp_pos 2)]
    have hm2 := mul_lt_mul_of_pos_right h1 (pow_pos hδ_pos 4)
    linarith [show c_ds * δ ^ 2 * δ ^ 4 = c_ds * δ ^ 6 by ring]
  linarith

/-- Counterexample to the pure-$D_\Omega^{5(d+1)}$ bound in  in every
dimension $d \ge 1$: as $D_\Omega = \delta \to 0^+$,
$\mathbb{E}[\|g_0 - g^*\|_{\mathcal{C}^s(\Omega_\delta)}^2] \ge \delta^2 / 8$ while
$C_d D_\Omega^{5(d+1)} e^{15 D_\Omega^2} = O(\delta^{10})$. -/
theorem not_pure_diam_power_potential_rate {d : ℕ} [NeZero d] :
    ¬ ∃ C_d : ℝ, 0 < C_d ∧
      ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
        {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q], P Ωᶜ = 0 → Q Ωᶜ = 0 →
      ∀ {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)},
      (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, HasLaw (X i) P μ) →
      ∀ {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ},
      IsZeroMeanOptimalPotentialPair P Q f_star g_star →
      let s := (d + 1) / 2 + 1;
      ∀ (n : ℕ) {fn gn : Ω₀ → EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ᵐ ω ∂μ, IsZeroMeanOptimalPotentialPair
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _) Q (fn ω) (gn ω)) →
        ∫ ω, (holderSmoothNorm s Ω (gn ω - g_star)) ^ 2 ∂μ ≤
          C_d * Metric.diam Ω ^ (5 * (d + 1)) * Real.exp (15 * Metric.diam Ω ^ 2) /
            ((n + 1 : ℕ) : ℝ) := by
  rintro ⟨C_d, hC_pos, hall⟩
  let E := EuclideanSpace ℝ (Fin d)
  let δ : ℝ := min 1 (1 / Real.sqrt (16 * C_d * Real.exp 15 + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_sq_le : δ ^ 2 ≤ 1 / (16 * C_d * Real.exp 15 + 1) := by
    have h1 := pow_le_pow_left₀ hδ_pos.le (min_le_right 1 _) 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h1
  obtain ⟨_, hΩ_c, _, _, _, hdiam, hP_p, hPΩ, hQΩ, hint_P, hzm_s, hzm_d, hder0, _⟩ :=
    twoPointInterval_spec (d := d) hδ_pos
  have : IsProbabilityMeasure (twoPointProb (d := d) δ) := hP_p
  obtain ⟨hX_m, hX_ind, hX_law, hemp0⟩ := twoPointSample_spec (P := twoPointProb (d := d) δ)
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  let Ω_δ := twoPointOmega (d := d) δ
  let P_δ := twoPointProb (d := d) δ
  let Q₀ : Measure E := Measure.dirac 0
  let f_star : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let g_star := twoPointPotRight (d := d) δ
  let Ω₀ := ℕ → E
  let μ : Measure Ω₀ := Measure.infinitePi fun _ : ℕ ↦ P_δ
  let X : ℕ → Ω₀ → E := fun i ω ↦ ω i
  let fn : Ω₀ → E → ℝ := fun _ ↦ f_star
  let gn : Ω₀ → E → ℝ := fun ω y ↦ ‖y‖ ^ 2 / 2 - ⟪X 0 ω, y⟫
  have hae_zm : ∀ᵐ ω ∂μ, IsZeroMeanOptimalPotentialPair
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) 0 : Measure E) Q₀ (fn ω) (gn ω) :=
    ae_of_all _ fun ω ↦ by rw [hemp0 ω]; exact hzm_d (X 0 ω)
  have hbd := hall hΩ_c hPΩ hQΩ hX_m hX_ind hX_law hzm_s 0 hae_zm
  -- Factor `ω ↦ (holderSmoothNorm s Ω_δ (gn ω - g_star)) ^ 2` through `X 0`
  let s := (d + 1) / 2 + 1
  let Φ : E → ℝ := fun z ↦
    (holderSmoothNorm s Ω_δ ((fun y : E ↦ ‖y‖ ^ 2 / 2 - ⟪z, y⟫) - g_star)) ^ 2
  have hΦ_m : Measurable Φ := by
    -- Any function on `E` restricted to the 2-point support `P_δ`? No: prove `Continuous Φ`!
    -- Even simpler: `holderSmoothNorm` of affine perturbation `z ↦ -⟪z, ·⟫` is continuous in `z`!
    have hterm_c : ∀ (k : ℕ) (α : Fin d → ℕ),
        Continuous (fun z : E ↦ sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α
          ((fun u : E ↦ ‖u‖ ^ 2 / 2 - ⟪z, u⟫) - g_star) y|) '' Ω_δ)) := fun k α ↦ by
      have hg_s : ContDiff ℝ (⊤ : ℕ∞) g_star := contDiff_twoPointPotRight (d := d) δ
      have hlin_α : ∀ (z y : E),
          Analysis.euclideanPartialDeriv α ((fun u : E ↦ ‖u‖ ^ 2 / 2 - ⟪z, u⟫) - g_star) y =
            Analysis.euclideanPartialDeriv α (fun u : E ↦ ‖u‖ ^ 2 / 2 - g_star u) y -
            Analysis.euclideanPartialDeriv α (fun u : E ↦ ⟪z, u⟫) y := fun z y ↦ by
        have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : E ↦ ‖u‖ ^ 2 / 2 - g_star u) :=
          contDiff_norm_sq_div_two.sub hg_s
        have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun u : E ↦ ⟪z, u⟫) := (innerSL ℝ z).contDiff
        have heq_f : ((fun u : E ↦ ‖u‖ ^ 2 / 2 - ⟪z, u⟫) - g_star) =
            (fun u : E ↦ ‖u‖ ^ 2 / 2 - g_star u) - (fun u : E ↦ ⟪z, u⟫) := by
          ext u
          dsimp only [Pi.sub_apply]
          ring
        rw [heq_f, Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
          Analysis.euclideanPartialDeriv_def,
          iteratedFDeriv_sub_apply (h1.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
            (h2.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
        rfl
      have hinner_α : Continuous (fun p : E × E ↦
          Analysis.euclideanPartialDeriv α (fun u : E ↦ ⟪p.1, u⟫) p.2) := by
        rcases Nat.eq_zero_or_pos (∑ i, α i) with h0 | hpos
        · have heq0 : (fun p : E × E ↦
              Analysis.euclideanPartialDeriv α (fun u : E ↦ ⟪p.1, u⟫) p.2) =
              fun p ↦ ⟪p.1, p.2⟫ := by
            ext p
            have hα0 : α = 0 := funext fun i ↦
              Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ i)).trans h0.le)
            subst hα0
            exact Analysis.euclideanPartialDeriv_zero _ _
          rw [heq0]
          exact continuous_fst.inner continuous_snd
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1_eq | hgt1
          · have heq1 : (fun p : E × E ↦
                Analysis.euclideanPartialDeriv α (fun u : E ↦ ⟪p.1, u⟫) p.2) =
                fun p ↦ ⟪p.1, EuclideanSpace.single
                  (Analysis.multiIndexTuple α ⟨0, by omega⟩) 1⟫ := by
              ext p
              have hf_lin : (fun u : E ↦ ⟪p.1, u⟫) = (innerSL ℝ p.1 : E → ℝ) := rfl
              rw [Analysis.euclideanPartialDeriv_def,
                iteratedFDeriv_eq_of_eq_one h1_eq.symm (fun u : E ↦ ⟪p.1, u⟫) p.2 _
                  (EuclideanSpace.single (Analysis.multiIndexTuple α ⟨0, by omega⟩) 1)
                  (fun k ↦ by
                    congr 2
                    exact Fin.ext (by omega)),
                hf_lin, (innerSL ℝ p.1).fderiv, innerSL_apply_apply]
            rw [heq1]
            exact continuous_fst.inner continuous_const
          · have heq2 : (fun p : E × E ↦
                Analysis.euclideanPartialDeriv α (fun u : E ↦ ⟪p.1, u⟫) p.2) = fun _ ↦ 0 := by
              ext p
              have hit0 : ∀ n : ℕ, 2 ≤ n →
                  iteratedFDeriv ℝ n (fun u : E ↦ ⟪p.1, u⟫) p.2 = 0 := fun n hn ↦ by
                obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
                have hf_lin : (fun u : E ↦ ⟪p.1, u⟫) = (innerSL ℝ p.1 : E → ℝ) := rfl
                rw [hf_lin, iteratedFDeriv_succ_eq_comp_right]
                simp only [Function.comp_apply]
                have hf1 : fderiv ℝ (innerSL ℝ p.1 : E → ℝ) = fun _ ↦ innerSL ℝ p.1 :=
                  funext fun _ ↦ (innerSL ℝ p.1).fderiv
                rw [hf1, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
                rfl
              rw [Analysis.euclideanPartialDeriv_def, hit0 (∑ i, α i) (by omega)]
              rfl
            rw [heq2]
            exact continuous_const
      have hjoint_c : Continuous (fun p : E × E ↦
          |Analysis.euclideanPartialDeriv α
            ((fun u : E ↦ ‖u‖ ^ 2 / 2 - ⟪p.1, u⟫) - g_star) p.2|) := by
        have heq_p : (fun p : E × E ↦
            |Analysis.euclideanPartialDeriv α
              ((fun u : E ↦ ‖u‖ ^ 2 / 2 - ⟪p.1, u⟫) - g_star) p.2|) =
            fun p ↦ |Analysis.euclideanPartialDeriv α (fun u : E ↦ ‖u‖ ^ 2 / 2 - g_star u) p.2 -
              Analysis.euclideanPartialDeriv α (fun u : E ↦ ⟪p.1, u⟫) p.2| :=
          funext fun p ↦ by rw [hlin_α p.1 p.2]
        rw [heq_p]
        have hbase_c : Continuous (fun y : E ↦
            Analysis.euclideanPartialDeriv α (fun u : E ↦ ‖u‖ ^ 2 / 2 - g_star u) y) :=
          (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
            ((contDiff_norm_sq_div_two.sub hg_s).of_le
              (WithTop.coe_le_coe.2 le_top))).continuous
        exact ((hbase_c.comp continuous_snd).sub hinner_α).abs
      -- Uniform continuity on compact `{z'} × Ω_δ` gives continuity of `sSup` over `Ω_δ`
      refine Metric.continuous_iff.2 fun z₀ ε hε ↦ ?_
      have hK_c : IsCompact (Metric.closedBall z₀ 1 ×ˢ Ω_δ) :=
        (isCompact_closedBall z₀ 1).prod hΩ_c
      obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.1
        (hK_c.uniformContinuousOn_of_continuous hjoint_c.continuousOn) (ε / 2) (half_pos hε)
      refine ⟨min 1 η, lt_min zero_lt_one hη, fun z hz ↦ ?_⟩
      rw [Real.dist_eq]
      have hz_ball : z ∈ Metric.closedBall z₀ 1 :=
        Metric.mem_closedBall.2 ((lt_of_lt_of_le hz (min_le_left _ _)).le)
      have hz₀_ball : z₀ ∈ Metric.closedBall z₀ 1 := Metric.mem_closedBall_self zero_le_one
      have hpt_close : ∀ y ∈ Ω_δ,
          |(|Analysis.euclideanPartialDeriv α ((fun u : E ↦ ‖u‖ ^ 2 / 2 - ⟪z, u⟫) - g_star) y|) -
           (|Analysis.euclideanPartialDeriv α ((fun u : E ↦ ‖u‖ ^ 2 / 2 - ⟪z₀, u⟫) - g_star) y|)| <
            ε / 2 := fun y hy ↦ by
        have hd_p : dist (z, y) (z₀, y) < η := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact lt_of_lt_of_le hz (min_le_right _ _)
        simpa [Real.dist_eq] using hunif (z, y) ⟨hz_ball, hy⟩ (z₀, y) ⟨hz₀_ball, hy⟩ hd_p
      have h0_Ω : (0 : E) ∈ Ω_δ := ⟨0, left_mem_Icc.2 hδ_pos.le, zero_smul ℝ e₀⟩
      have hb_z : ∀ w : E, BddAbove ((fun y ↦
          |Analysis.euclideanPartialDeriv α ((fun u : E ↦ ‖u‖ ^ 2 / 2 - ⟪w, u⟫) - g_star) y|) ''
          Ω_δ) := fun w ↦
        (hΩ_c.image (hjoint_c.comp (continuous_const.prodMk continuous_id))).bddAbove
      have hle1 : sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α
          ((fun u : E ↦ ‖u‖ ^ 2 / 2 - ⟪z, u⟫) - g_star) y|) '' Ω_δ) ≤
          sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α
            ((fun u : E ↦ ‖u‖ ^ 2 / 2 - ⟪z₀, u⟫) - g_star) y|) '' Ω_δ) + ε / 2 := by
        refine csSup_le ⟨_, ⟨0, h0_Ω, rfl⟩⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        have h1 := (abs_lt.1 (hpt_close y hy)).2
        have h2 := le_csSup (hb_z z₀) ⟨y, hy, rfl⟩
        linarith
      have hle2 : sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α
          ((fun u : E ↦ ‖u‖ ^ 2 / 2 - ⟪z₀, u⟫) - g_star) y|) '' Ω_δ) ≤
          sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α
            ((fun u : E ↦ ‖u‖ ^ 2 / 2 - ⟪z, u⟫) - g_star) y|) '' Ω_δ) + ε / 2 := by
        refine csSup_le ⟨_, ⟨0, h0_Ω, rfl⟩⟩ ?_
        rintro _ ⟨y, hy, rfl⟩
        have h1 := (abs_lt.1 (hpt_close y hy)).1
        have h2 := le_csSup (hb_z z) ⟨y, hy, rfl⟩
        linarith
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have hnorm_c : Continuous (fun z : E ↦
        holderSmoothNorm s Ω_δ ((fun y : E ↦ ‖y‖ ^ 2 / 2 - ⟪z, y⟫) - g_star)) := by
      have heq_n : (fun z : E ↦
          holderSmoothNorm s Ω_δ ((fun y : E ↦ ‖y‖ ^ 2 / 2 - ⟪z, y⟫) - g_star)) =
          fun z ↦ ∑ k ∈ Finset.range (s + 1),
            ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
              (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
              sSup ((fun y ↦ |Analysis.euclideanPartialDeriv α
                ((fun u : E ↦ ‖u‖ ^ 2 / 2 - ⟪z, u⟫) - g_star) y|) '' Ω_δ) :=
        funext fun _ ↦ by rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
      rw [heq_n]
      exact continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun α _ ↦ hterm_c k α
    exact (hnorm_c.pow 2).measurable
  have hint_eq : ∫ ω, (holderSmoothNorm s Ω_δ (gn ω - g_star)) ^ 2 ∂μ =
      (Φ 0 + Φ (δ • e₀)) / 2 := by
    have hfn_eq : (fun ω : Ω₀ ↦ (holderSmoothNorm s Ω_δ (gn ω - g_star)) ^ 2) =
        fun ω ↦ Φ (X 0 ω) := rfl
    rw [hfn_eq, ← integral_map (hX_m 0).aemeasurable hΦ_m.aestronglyMeasurable,
      (hX_law 0).map_eq, (hint_P Φ hΦ_m).2]
  have hΦ0_ge : (δ / 2) ^ 2 ≤ Φ 0 := by
    dsimp only [Φ]
    have h0_eq : (fun y : E ↦ ‖y‖ ^ 2 / 2 - ⟪(0 : E), y⟫) = fun y ↦ ‖y‖ ^ 2 / 2 := by
      ext y; simp
    rw [h0_eq]
    have h1_le_s : 1 ≤ s := by dsimp only [s]; omega
    have h0_Ω : (0 : E) ∈ Ω_δ := ⟨0, left_mem_Icc.2 hδ_pos.le, zero_smul ℝ e₀⟩
    have hc_diff : ContDiff ℝ s ((fun y : E ↦ ‖y‖ ^ 2 / 2) - g_star) :=
      (contDiff_norm_sq_div_two.sub (contDiff_twoPointPotRight (d := d) δ)).of_le
        (WithTop.coe_le_coe.2 le_top)
    have hge := partialDeriv_le_holderSmoothNorm h1_le_s 0 hΩ_c h0_Ω hc_diff
    rw [hder0] at hge
    exact pow_le_pow_left₀ (by positivity) hge 2
  have hlhs_ge : δ ^ 2 / 8 ≤ ∫ ω, (holderSmoothNorm s Ω_δ (gn ω - g_star)) ^ 2 ∂μ := by
    rw [hint_eq]
    have hΦ1_nn : 0 ≤ Φ (δ • e₀) := sq_nonneg _
    linarith [show (δ / 2) ^ 2 / 2 = δ ^ 2 / 8 by ring]
  -- Upper-bound RHS by `C_d * e^15 * δ ^ 4 < δ ^ 2 / 8`
  rw [hdiam, Nat.zero_add, Nat.cast_one, div_one] at hbd
  have hpow_le : δ ^ (5 * (d + 1)) ≤ δ ^ 4 := by
    have hd1 : 1 ≤ d := NeZero.one_le
    exact pow_le_pow_of_le_one hδ_pos.le hδ1 (by omega)
  have hexp_le : Real.exp (15 * δ ^ 2) ≤ Real.exp 15 :=
    Real.exp_le_exp.2 (by nlinarith [hδ_pos.le, hδ1])
  have hrhs_le : C_d * δ ^ (5 * (d + 1)) * Real.exp (15 * δ ^ 2) ≤
      C_d * Real.exp 15 * δ ^ 4 := by
    calc C_d * δ ^ (5 * (d + 1)) * Real.exp (15 * δ ^ 2)
      _ ≤ C_d * δ ^ 4 * Real.exp 15 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC_pos.le) hexp_le
            (Real.exp_nonneg _) (by positivity)
      _ = C_d * Real.exp 15 * δ ^ 4 := by ring
  have hstrict : C_d * Real.exp 15 * δ ^ 4 < δ ^ 2 / 8 := by
    have h1 : C_d * Real.exp 15 * δ ^ 2 < 1 / 8 := by
      have hm := mul_le_mul_of_nonneg_left hδ_sq_le (show 0 ≤ C_d * Real.exp 15 by positivity)
      refine hm.trans_lt ?_
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      linarith [mul_pos hC_pos (Real.exp_pos 15)]
    have hm2 := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hδ_pos)
    linarith [show C_d * Real.exp 15 * δ ^ 2 * δ ^ 2 = C_d * Real.exp 15 * δ ^ 4 by ring]
  linarith [hlhs_ge.trans (hbd.trans hrhs_le)]

/-- Counterexample to the pure-$D_\Omega^{\frac{3d}{2} + 1}$ bound in
 in every dimension $d \ge 1$: on $\Omega_\delta = [0, \delta] e_0$
with $P_\delta = \frac{1}{2}(\delta_0 + \delta_{\delta e_0})$, at $n = 0$ ($1$ sample),
$\mathbb{E}[D_1(P_0, P_\delta)] \ge \delta^2 / 16$ while
$c_d D_\Omega^{\frac{3d}{2} + 1} \frac{32}{(d+1)^2} e^{\frac{19}{2} D_\Omega^2} = O(\delta^{5/2})
= o(\delta^2)$ as $\delta \to 0^+$. -/
theorem not_pure_diam_power_sinkhornDiv_rate {d : ℕ} [NeZero d] :
    ¬ ∃ c_d : ℝ, 0 < c_d ∧
      ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
        {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P], P Ωᶜ = 0 →
      ∀ {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)},
      (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, HasLaw (X i) P μ) →
      ∀ n : ℕ,
        ∫ ω, unitSinkhornDiv
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _) P ∂μ ≤
          (c_d / ((n + 1 : ℕ) : ℝ)) *
            (Metric.diam Ω ^ ((3 * (d : ℝ)) / 2 + 1) *
              (32 / ((d + 1 : ℝ) ^ 2)) *
              Real.exp ((19 / 2 : ℝ) * Metric.diam Ω ^ 2)) := by
  rintro ⟨c_d, hc_pos, hall⟩
  let E := EuclideanSpace ℝ (Fin d)
  let K_rhs : ℝ := 32 * c_d * Real.exp (19 / 2 : ℝ)
  have hK_pos : 0 < K_rhs := by dsimp only [K_rhs]; positivity
  let δ : ℝ := min 1 ((1 / (32 * K_rhs + 1)) ^ 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hsqrt_δ : Real.sqrt δ ≤ 1 / (32 * K_rhs + 1) := by
    have h1 := Real.sqrt_le_sqrt (min_le_right 1 ((1 / (32 * K_rhs + 1)) ^ 2))
    rwa [Real.sqrt_sq (by positivity)] at h1
  obtain ⟨he₀, hΩ_c, _, h0_m, hδ_m, hdiam, hP_p, hPΩ, hQΩ, hint_P, hzm_s, _, _, _⟩ :=
    twoPointInterval_spec (d := d) hδ_pos
  have : IsProbabilityMeasure (twoPointProb (d := d) δ) := hP_p
  obtain ⟨hX_m, hX_ind, hX_law, hemp0⟩ := twoPointSample_spec (P := twoPointProb (d := d) δ)
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  let Ω_δ := twoPointOmega (d := d) δ
  let P_δ := twoPointProb (d := d) δ
  let Q₀ : Measure E := Measure.dirac 0
  let Ω₀ := ℕ → E
  let μ : Measure Ω₀ := Measure.infinitePi fun _ : ℕ ↦ P_δ
  let X : ℕ → Ω₀ → E := fun i ω ↦ ω i
  have hbd := hall hΩ_c hPΩ hX_m hX_ind hX_law 0
  -- 1. `entropicCost 1 Q₀ Q₀ = 0`
  have hcost_00 : entropicCost 1 Q₀ Q₀ = 0 := by
    let u₀ : E → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
    have hp00 : IsSchroedingerPotentialPair 1 Q₀ Q₀ u₀ u₀ :=
      ⟨by
        dsimp only [u₀]
        fun_prop,
      by
        dsimp only [u₀]
        fun_prop,
      integrable_dirac (by simp), integrable_dirac (by simp),
      fun x ↦ ⟨integrable_dirac (by simp), by
        rw [integral_dirac]
        simp [u₀]⟩,
      fun y ↦ ⟨integrable_dirac (by simp), by
        rw [integral_dirac]
        simp [u₀, norm_neg]⟩⟩
    rw [entropicCost_def, (hp00.entropicTransportCost_toReal_eq one_ne_zero).2, integral_dirac]
    simp [u₀]
  -- 2. `entropicCost 1 Q₀ P_δ = δ ^ 2 / 4`
  have hcost_0P : entropicCost 1 Q₀ P_δ = δ ^ 2 / 4 := by
    have hp_s : IsSchroedingerPotentialPair 1 P_δ Q₀
        (fun x : E ↦ ‖x‖ ^ 2 / 2) (twoPointPotRight (d := d) δ) :=
      (isOptimalPotentialPair_iff 1 _ _ _ _).1 hzm_s.1
    rw [entropicCost_symm 1 Q₀ P_δ, entropicCost_def,
      (hp_s.entropicTransportCost_toReal_eq one_ne_zero).2, hzm_s.2, add_zero,
      (hint_P (fun x : E ↦ ‖x‖ ^ 2 / 2) (by fun_prop)).2]
    rw [norm_zero, norm_smul, he₀, mul_one, Real.norm_of_nonneg hδ_pos.le]
    ring
  -- 3. `entropicCost 1 P_δ P_δ ≤ δ ^ 2 / 4` via independent coupling `P_δ.prod P_δ`
  have hcost_PP_le : entropicCost 1 P_δ P_δ ≤ δ ^ 2 / 4 := by
    have hle_enn := TauCeti.entropicTransportCost_le
      (TauCeti.isCoupling_prod P_δ P_δ) quadraticTransportCost 1
    rw [klDiv_self, mul_zero, add_zero] at hle_enn
    have hc_m : Measurable (quadraticTransportCost (d := d)) := by
      have heq : quadraticTransportCost (d := d) =
          fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := funext quadraticTransportCost_def
      rw [heq]; fun_prop
    have hrow_P : ∀ x : E,
        ∫⁻ y, quadraticTransportCost (x, y) ∂P_δ =
          ENNReal.ofReal ((‖x‖ ^ 2 / 2 + ‖x - δ • e₀‖ ^ 2 / 2) / 2) := fun x ↦ by
      have hfn : (fun y : E ↦ quadraticTransportCost (x, y)) =
          fun y ↦ ENNReal.ofReal (‖x - y‖ ^ 2 / 2) :=
        funext fun y ↦ quadraticTransportCost_def (x, y)
      rw [hfn, ← ofReal_integral_eq_lintegral_ofReal
        (hint_P (fun y : E ↦ ‖x - y‖ ^ 2 / 2) (by fun_prop)).1
        (ae_of_all _ fun _ ↦ by positivity),
        (hint_P (fun y : E ↦ ‖x - y‖ ^ 2 / 2) (by fun_prop)).2, sub_zero]
    have hprod_val : ∫⁻ z, quadraticTransportCost z ∂P_δ.prod P_δ =
        ENNReal.ofReal (δ ^ 2 / 4) := by
      rw [lintegral_prod _ hc_m.aemeasurable]
      simp_rw [hrow_P]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hint_P (fun x : E ↦ (‖x‖ ^ 2 / 2 + ‖x - δ • e₀‖ ^ 2 / 2) / 2) (by fun_prop)).1
        (ae_of_all _ fun _ ↦ by positivity),
        (hint_P (fun x : E ↦ (‖x‖ ^ 2 / 2 + ‖x - δ • e₀‖ ^ 2 / 2) / 2) (by fun_prop)).2]
      congr 1
      rw [sub_self, zero_sub, norm_zero, norm_neg, norm_smul, he₀, mul_one,
        Real.norm_of_nonneg hδ_pos.le]
      ring
    rw [hprod_val] at hle_enn
    rw [entropicCost_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  -- 4. Hence `unitSinkhornDiv Q₀ P_δ ≥ δ ^ 2 / 8` and `E[D_1(P_0, P_δ)] ≥ δ ^ 2 / 16`
  have hdiv0_ge : δ ^ 2 / 8 ≤ unitSinkhornDiv Q₀ P_δ := by
    rw [unitSinkhornDiv_def, sinkhornDiv_eq_entropicCost, hcost_0P, hcost_00, zero_add]
    linarith
  have hdiv_δ_nn : 0 ≤ unitSinkhornDiv (Measure.dirac (δ • e₀)) P_δ := by
    rw [unitSinkhornDiv_def]
    refine sinkhornDiv_nonneg_of_compact one_ne_zero hΩ_c ?_ hPΩ
    rw [Measure.dirac_apply' _ hΩ_c.isClosed.isOpen_compl.measurableSet,
      indicator_of_notMem (notMem_compl_iff.2 hδ_m)]
  let Ψ : E → ℝ := fun z ↦ unitSinkhornDiv (Measure.dirac z) P_δ
  have hΨ_m : Measurable Ψ := by
    have heq_Ψ : Ψ = (fun w : Fin 1 → E ↦
        sinkhornDiv 1 (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E) P_δ) ∘
        (fun z : E ↦ fun _ : Fin 1 ↦ z) := funext fun z ↦ by
      dsimp only [Ψ, unitSinkhornDiv_def, Function.comp_apply]
      have hd_eq : (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin 1 ↦ z) : Measure E) =
          Measure.dirac z := by
        rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
        simp
      rw [hd_eq]
    rw [heq_Ψ]
    obtain ⟨σ_P, hP_sub⟩ := isEuclideanSubgaussian_of_compact_support hΩ_c hPΩ
    exact (continuous_sinkhornDiv_empirical_oneSample (κ := Fin 1) one_ne_zero hP_sub
      |>.measurable).comp (measurable_pi_iff.2 fun _ ↦ measurable_id)
  have hint_div : ∫ ω, unitSinkhornDiv
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) 0 : Measure E) P_δ ∂μ =
      (Ψ 0 + Ψ (δ • e₀)) / 2 := by
    have hfn : (fun ω : Ω₀ ↦ unitSinkhornDiv
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) 0 : Measure E) P_δ) =
        fun ω ↦ Ψ (X 0 ω) := funext fun ω ↦ by dsimp only [Ψ]; rw [hemp0 ω]
    rw [hfn, ← integral_map (hX_m 0).aemeasurable hΨ_m.aestronglyMeasurable,
      (hX_law 0).map_eq, (hint_P Ψ hΨ_m).2]
  have hlhs_ge : δ ^ 2 / 16 ≤ ∫ ω, unitSinkhornDiv
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) 0 : Measure E) P_δ ∂μ := by
    rw [hint_div]; dsimp only [Ψ]
    linarith [hdiv0_ge, hdiv_δ_nn]
  -- 5. Upper-bound RHS by `K_rhs * δ ^ (5 / 2) < δ ^ 2 / 16`
  rw [hdiam, Nat.zero_add, Nat.cast_one, div_one] at hbd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have hrpow_le : δ ^ ((3 * (d : ℝ)) / 2 + 1) ≤ δ ^ ((5 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ1 (by linarith)
  have hrpow_52 : δ ^ ((5 : ℝ) / 2) = δ ^ 2 * Real.sqrt δ := by
    rw [show ((5 : ℝ) / 2) = (2 : ℝ) + (1 : ℝ) / 2 by ring, Real.rpow_add hδ_pos,
      Real.rpow_two, Real.sqrt_eq_rpow]
  have h32_le : 32 / ((d + 1 : ℝ) ^ 2) ≤ 32 :=
    div_le_self (by norm_num) (by nlinarith)
  have hexp_le : Real.exp ((19 / 2 : ℝ) * δ ^ 2) ≤ Real.exp (19 / 2 : ℝ) :=
    Real.exp_le_exp.2 (by nlinarith [hδ_pos.le, hδ1])
  have hrhs_le : c_d * (δ ^ ((3 * (d : ℝ)) / 2 + 1) * (32 / ((d + 1 : ℝ) ^ 2)) *
      Real.exp ((19 / 2 : ℝ) * δ ^ 2)) ≤ K_rhs * δ ^ 2 * Real.sqrt δ := by
    calc c_d * (δ ^ ((3 * (d : ℝ)) / 2 + 1) * (32 / ((d + 1 : ℝ) ^ 2)) *
            Real.exp ((19 / 2 : ℝ) * δ ^ 2))
      _ ≤ c_d * (δ ^ ((5 : ℝ) / 2) * 32 * Real.exp (19 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hrpow_le h32_le (by positivity) (by positivity))
              hexp_le (Real.exp_nonneg _) (by positivity)) hc_pos.le
      _ = K_rhs * δ ^ 2 * Real.sqrt δ := by rw [hrpow_52]; dsimp only [K_rhs]; ring
  have hstrict : K_rhs * δ ^ 2 * Real.sqrt δ < δ ^ 2 / 16 := by
    have h1 : K_rhs * Real.sqrt δ < 1 / 16 := by
      have hm := mul_le_mul_of_nonneg_left hsqrt_δ hK_pos.le
      refine hm.trans_lt ?_
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      linarith
    have hm2 := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hδ_pos)
    linarith [show K_rhs * Real.sqrt δ * δ ^ 2 = K_rhs * δ ^ 2 * Real.sqrt δ by ring]
  linarith [hlhs_ge.trans (hbd.trans hrhs_le)]

/-! ### 5. Cost-Normalization Discrepancy in Gaussian Closed Form (`sinkhornFINAL.tex:1112`) -/

/-- Exact relation and strict separation at $(d, \varepsilon) = (1, 2)$ between
`entropicCost ε (isotropicHalfGaussian d 0) (isotropicHalfGaussian d 1)` and the displayed formula
on `sinkhornFINAL.tex:1112`: the displayed formula equals
$2 \cdot \mathrm{entropicCost}\;(\varepsilon / 2)\;(P, Q)$ (corresponding to unhalved cost
$\|x - y\|^2$), and at $d = 1, \varepsilon = 2$ exceeds the true $\frac{1}{2}\|x - y\|^2$ entropic
cost by more than $1 / 2$. -/
theorem gaussian_closed_form_cost_discrepancy :
    (∀ (d : ℕ) {ε : ℝ≥0}, ε ≠ 0 →
      (2 : ℝ) * (d : ℝ) - ((ε : ℝ) / 2) *
        ((d : ℝ) * Real.sqrt (1 + 4 / (ε : ℝ) ^ 2) -
          (d : ℝ) * Real.log (1 + Real.sqrt (1 + 4 / (ε : ℝ) ^ 2)) +
          (d : ℝ) * Real.log 2 - (d : ℝ)) =
        2 * entropicCost (ε / 2) (isotropicHalfGaussian d 0) (isotropicHalfGaussian d 1)) ∧
    entropicCost 2 (isotropicHalfGaussian 1 0) (isotropicHalfGaussian 1 1) + 1 / 2 <
      (2 : ℝ) * (1 : ℝ) - ((2 : ℝ) / 2) *
        ((1 : ℝ) * Real.sqrt (1 + 4 / (2 : ℝ) ^ 2) -
          (1 : ℝ) * Real.log (1 + Real.sqrt (1 + 4 / (2 : ℝ) ^ 2)) +
          (1 : ℝ) * Real.log 2 - (1 : ℝ)) := by
  refine ⟨fun d {ε} hε ↦ ?_, ?_⟩
  · have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
    have hε2_ne : (ε / 2 : ℝ≥0) ≠ 0 := by
      intro h; have hc := congr_arg (fun z : ℝ≥0 ↦ (z : ℝ)) h
      simp only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_zero] at hc
      linarith
    rw [entropicCost_isotropicHalfGaussian d hε2_ne]
    simp only [NNReal.coe_div, NNReal.coe_ofNat]
    have hdiv : 1 / ((ε : ℝ) / 2) ^ 2 = 4 / (ε : ℝ) ^ 2 := by field_simp [hε_pos.ne']; ring
    rw [hdiv]; ring
  · rw [entropicCost_isotropicHalfGaussian 1 (by norm_num : (2 : ℝ≥0) ≠ 0)]
    simp only [Nat.cast_one, NNReal.coe_ofNat, one_mul]
    have h54 : (1 : ℝ) + 1 / (2 : ℝ) ^ 2 = 5 / 4 := by norm_num
    have h2 : (1 : ℝ) + 4 / (2 : ℝ) ^ 2 = 2 := by norm_num
    rw [h54, h2]
    have hs1 : (1 : ℝ) < Real.sqrt (5 / 4 : ℝ) := by
      rw [Real.lt_sqrt zero_le_one]; norm_num
    have hs2 : Real.sqrt (5 / 4 : ℝ) < Real.sqrt 2 :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs3 : Real.sqrt 2 < (3 / 2 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hlog_lt : Real.log (1 + Real.sqrt (5 / 4 : ℝ)) < Real.log (1 + Real.sqrt 2) :=
      Real.log_lt_log (by linarith) (by linarith)
    linarith

end Papers.arxiv_2204_09105
