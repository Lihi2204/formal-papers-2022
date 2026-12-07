module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Mathieu Gerber,
   "Higher-order stochastic integration through cubic stratification", arXiv:2210.01554 (v2),
   https://arxiv.org/abs/2210.01554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01554.Vanishing
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.Variance

/-!
# Error Bounds and Multi-Run Variance Estimation for the Vanishing Estimator

Non-asymptotic RMSE, almost-sure, and sub-Gaussian concentration bounds (`thm:main_vanish`) and
multi-run sample variance estimation (`sub:variance`) for Chopin & Gerber (2022),
*Higher-order stochastic integration through cubic stratification* (`arXiv:2210.01554v2`), under
standard Lean axioms:

- Global multivariate Lagrange Taylor formula on $\mathbb{R}^s$ (`taylor_rn`), cell-level Taylor
  cancellation (`vanishCellEval_sub_zeroExt_eq_and_le`), and centred cell residual bound
  (`abs_vanishCellResidual_le`, `eq:van_int`).
- Main non-asymptotic error theorem for $\widehat{\mathcal{I}}^0_{r,k}(f)$ (`thm_main_vanish`,
  `thm:main_vanish`).
- Multi-run sample variance estimator $\widehat{V}$ (`multiRunVarEst`), exact unbiasedness
  $\mathbb{E}[\widehat{V}] = \mathrm{Var}(\widehat{\mathcal{I}}^0_{r,k}(f))$
  (`integral_multiRunVarEst_eq_variance`), and variance rate
  $\mathrm{Var}(\widehat{V}) = O(n^{-3 - 4r/s})$ (`variance_multiRunVarEst_le`).

## Main declarations

- `Papers.«arxiv-2210.01554».taylor_rn`, `Papers.«arxiv-2210.01554».vanishCellResidual`,
  `Papers.«arxiv-2210.01554».abs_vanishCellResidual_le`,
  `Papers.«arxiv-2210.01554».estVanish_unbiased`, `Papers.«arxiv-2210.01554».thm_main_vanish`,
  `Papers.«arxiv-2210.01554».thm_main_vanish_uniform`,
  `Papers.«arxiv-2210.01554».multiRunMeasure`, `Papers.«arxiv-2210.01554».multiRunVarEst`,
  `Papers.«arxiv-2210.01554».integral_multiRunVarEst_eq_variance`,
  `Papers.«arxiv-2210.01554».variance_multiRunVarEst_le`.

## Source correspondence

- `paper.tex:1410-1460` (`\label{thm:main_vanish}`, `\label{eq:van_int}`) and
  `paper.tex:1496-1540` (`\label{sub:variance}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff Topology Nat NNReal

namespace Papers.arxiv_2210_01554

/-! ### Global Multivariate Taylor Expansion on $\mathbb{R}^s$ and Cell Residual Bound -/

section CellResidual

variable {s : ℕ}

private lemma vec_eq_sum_pi_single_rn (w : Fin s → ℝ) :
    w = ∑ i : Fin s, w i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]

private lemma iteratedFDeriv_eq_of_deg {k : ℕ} {α : MultiIndex s}
    (hdeg : α.degree = k) {g : (Fin s → ℝ) → ℝ} {x : Fin s → ℝ}
    (hg : ContDiff ℝ k g) (idx : Fin k → Fin s) (hcnt : countFun idx = α) :
    iteratedFDeriv ℝ k g x (fun j ↦ Pi.single (idx j) (1 : ℝ)) = partialDeriv α g x := by
  subst hdeg; rw [partialDeriv_def]
  obtain ⟨σ, hσ⟩ := exists_perm_of_countFun_eq ((countFun_dirIndex α).trans hcnt.symm)
  have hv : (fun j ↦ Pi.single (idx j) (1 : ℝ)) = dirTuple α ∘ σ := by
    funext j; simp only [Function.comp_apply, dirTuple_apply, ← hσ]
  rw [hv]; exact iteratedFDeriv_perm hg.contDiffAt σ (dirTuple α)

private lemma multilinear_apply_const_rn {k : ℕ} {g : (Fin s → ℝ) → ℝ}
    (hg : ContDiff ℝ k g) (y w : Fin s → ℝ) :
    iteratedFDeriv ℝ k g y (fun _ : Fin k ↦ w) =
      (k ! : ℝ) * ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) k,
        (MultiIndex.factorial α : ℝ)⁻¹ * partialDeriv α g y * MultiIndex.monomial w α := by
  classical
  let M := iteratedFDeriv ℝ k g y
  have hw : (fun _ : Fin k ↦ w) = fun _ : Fin k ↦ ∑ i : Fin s, w i • Pi.single i (1 : ℝ) := by
    funext _; exact vec_eq_sum_pi_single_rn w
  change M (fun _ : Fin k ↦ w) = _; rw [hw, M.map_sum]
  have hterm : ∀ idx : Fin k → Fin s,
      M (fun j ↦ w (idx j) • Pi.single (idx j) (1 : ℝ)) =
        MultiIndex.monomial w (countFun idx) * partialDeriv (countFun idx) g y := fun idx ↦ by
    rw [M.map_smul_univ, smul_eq_mul]; congr 1
    · rw [MultiIndex.monomial_def]
      have huniv : (Finset.univ : Finset (Fin k)) =
          Finset.univ.biUnion fun i : Fin s ↦ Finset.univ.filter fun j : Fin k ↦ idx j = i := by
        ext j; simp
      conv_lhs => rw [huniv]
      rw [Finset.prod_biUnion]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_congr rfl fun j hj ↦
          show w (idx j) = w i by rw [(Finset.mem_filter.mp hj).2],
          Finset.prod_const, countFun_apply]
      · intro i _ i' _ hii'; exact Finset.disjoint_left.mpr fun j hji hji' ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hji hji'
          exact hii' (hji.symm.trans hji')
    · exact iteratedFDeriv_eq_of_deg (degree_countFun idx) hg idx rfl
  simp_rw [hterm]
  have hmem : ∀ idx ∈ (Finset.univ : Finset (Fin k → Fin s)),
      countFun idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) k := fun idx _ ↦
    Finset.mem_piAntidiag.mpr
      ⟨by simpa [MultiIndex.degree_def] using degree_countFun idx, fun _ _ ↦ Finset.mem_univ _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : MultiIndex.degree α = k :=
    (MultiIndex.degree_def α).trans (Finset.mem_piAntidiag.mp hα).1
  have hcongr : ∑ idx ∈ Finset.univ.filter (fun idx : Fin k → Fin s ↦ countFun idx = α),
      MultiIndex.monomial w (countFun idx) * partialDeriv (countFun idx) g y =
      ∑ _idx ∈ Finset.univ.filter (fun idx : Fin k → Fin s ↦ countFun idx = α),
        MultiIndex.monomial w α * partialDeriv α g y :=
    Finset.sum_congr rfl fun idx hidx ↦ by rw [(Finset.mem_filter.mp hidx).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_countFun_eq α hdeg]
  have hspec : (MultiIndex.factorial α : ℝ) * (Nat.multinomial Finset.univ α : ℝ) =
      (k ! : ℝ) := by
    have hnat := Nat.multinomial_spec Finset.univ α
    rw [← MultiIndex.factorial_def, ← MultiIndex.degree_def, hdeg] at hnat
    exact_mod_cast hnat
  have hfac_ne : (MultiIndex.factorial α : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero α
  rw [← hspec]; field_simp [hfac_ne]

private lemma iteratedDerivWithin_line_rn {r k : ℕ} {g : (Fin s → ℝ) → ℝ}
    {u v : Fin s → ℝ} (hg : ContDiff ℝ r g) (hk : k ≤ r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (fun τ : ℝ ↦ g (u + τ • (v - u))) (Icc (0 : ℝ) 1) t =
      (k ! : ℝ) * ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) k,
        (MultiIndex.factorial α : ℝ)⁻¹ * partialDeriv α g (u + t • (v - u)) *
          MultiIndex.monomial (v - u) α := by
  let γ : ℝ →ᴬ[ℝ] (Fin s → ℝ) := ContinuousAffineMap.lineMap u v
  have hγ_apply : ∀ τ : ℝ, γ τ = u + τ • (v - u) := fun τ ↦ by
    simp [γ, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module', add_comm]
  have hp : HasFTaylorSeriesUpToOn r (g ∘ γ)
      (fun τ m ↦
        (ftaylorSeriesWithin ℝ g Set.univ (γ τ) m).compContinuousLinearMap fun _ ↦ γ.contLinear)
      (Icc (0 : ℝ) 1) :=
    (((hg.contDiffOn : ContDiffOn ℝ r g Set.univ).ftaylorSeriesWithin
      uniqueDiffOn_univ).comp_continuousAffineMap γ).mono (fun _ _ ↦ mem_univ _)
  have heq := hp.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by norm_cast)
    uniqueDiffOn_Icc_zero_one ht
  have hfun : (fun τ : ℝ ↦ g (u + τ • (v - u))) = g ∘ γ := by funext τ; simp [hγ_apply]
  rw [hfun, iteratedDerivWithin_eq_iteratedFDerivWithin, ← heq]
  have hdir : (fun _ : Fin k ↦ γ.contLinear (1 : ℝ)) = fun _ : Fin k ↦ v - u := by
    funext _; simp [γ]
  change iteratedFDerivWithin ℝ k g Set.univ (γ t) (fun _ ↦ γ.contLinear 1) = _
  rw [iteratedFDerivWithin_univ, hdir, hγ_apply]
  exact multilinear_apply_const_rn (hg.of_le (by norm_cast)) (u + t • (v - u)) (v - u)

/-- Global multivariate Lagrange Taylor formula on $\mathbb{R}^s$ (`paper.tex:1395-1402`). -/
theorem taylor_rn {r : ℕ} (hr : 1 ≤ r) {g : (Fin s → ℝ) → ℝ}
    (hg : ContDiff ℝ r g) (u v : Fin s → ℝ) :
    ∃ τ ∈ Icc (0 : ℝ) 1, g v =
      (∑ l ∈ Finset.range r, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
        MultiIndex.monomial (v - u) α * (partialDeriv α g u / (MultiIndex.factorial α : ℝ))) +
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
        (partialDeriv α g (u + τ • (v - u)) / (MultiIndex.factorial α : ℝ)) *
          MultiIndex.monomial (v - u) α := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨m, rfl⟩
  let lineFn : ℝ → ℝ := fun t ↦ g (u + t • (v - u))
  have hlineFn : ContDiffOn ℝ (m + 1 : ℕ) lineFn (Icc (0 : ℝ) 1) :=
    (hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffOn
  have huIcc : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  have huIoo : uIoo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := uIoo_of_lt zero_lt_one
  have hd : DifferentiableOn ℝ (iteratedDerivWithin m lineFn (uIcc 0 1)) (uIoo 0 1) := by
    rw [huIcc, huIoo]
    exact (hlineFn.differentiableOn_iteratedDerivWithin (by norm_cast; omega)
      uniqueDiffOn_Icc_zero_one).mono Ioo_subset_Icc_self
  obtain ⟨τ, hτ_open, hlag⟩ := taylor_mean_remainder_lagrange (x₀ := (0 : ℝ)) (x := 1)
    zero_ne_one (by rw [huIcc]; exact hlineFn.of_succ) hd
  rw [huIcc] at hlag; rw [huIoo] at hτ_open
  have hτ : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ_open
  refine ⟨τ, hτ, ?_⟩
  have hlineFn1 : lineFn 1 = g v := by simp [lineFn]
  have heval : taylorWithinEval lineFn m (Icc (0 : ℝ) 1) 0 1 =
      ∑ l ∈ Finset.range (m + 1), ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
        MultiIndex.monomial (v - u) α *
          (partialDeriv α g u / (MultiIndex.factorial α : ℝ)) := by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [iteratedDerivWithin_line_rn hg (Nat.le_of_lt (Finset.mem_range.mp hl))
      ⟨le_rfl, zero_le_one⟩]
    have hlfac : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    simp only [sub_zero, one_pow, mul_one, zero_smul, add_zero, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hlfac, one_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrem : iteratedDerivWithin (m + 1) lineFn (Icc (0 : ℝ) 1) τ * (1 - 0 : ℝ) ^ (m + 1) /
      ((m + 1)! : ℝ) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (m + 1),
        (partialDeriv α g (u + τ • (v - u)) / (MultiIndex.factorial α : ℝ)) *
          MultiIndex.monomial (v - u) α := by
    rw [iteratedDerivWithin_line_rn hg le_rfl hτ]
    have hmfac : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [sub_zero, one_pow, mul_one]; rw [mul_div_right_comm, div_self hmfac, one_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [hlag, hlineFn1, heval, hrem]

private lemma sum_inv_factorial_piAntidiag_le (r : ℕ) :
    ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
      (MultiIndex.factorial α : ℝ)⁻¹ ≤ (s : ℝ) ^ r := by
  have hspec : ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
      (Nat.multinomial Finset.univ α : ℝ) = (s : ℝ) ^ r := by
    simpa using (Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin s))
      (fun _ : Fin s ↦ (1 : ℝ)) r).symm
  rw [← hspec]; refine Finset.sum_le_sum fun α hα ↦ ?_
  have hdeg : MultiIndex.degree α = r :=
    (MultiIndex.degree_def α).trans (Finset.mem_piAntidiag.mp hα).1
  have hmul : (MultiIndex.factorial α : ℝ) * (Nat.multinomial Finset.univ α : ℝ) = (r ! : ℝ) := by
    have hnat := Nat.multinomial_spec Finset.univ α
    rw [← MultiIndex.factorial_def, ← MultiIndex.degree_def, hdeg] at hnat; exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < MultiIndex.factorial α := by exact_mod_cast MultiIndex.factorial_pos α
  rw [inv_le_iff_one_le_mul₀ hfac_pos, mul_comm, hmul]; exact_mod_cast Nat.factorial_pos r

private lemma abs_monomial_le_of_mem_localCube {k r : ℕ}
    {u : Fin s → ℝ} (hu : u ∈ localCube s k) {α : MultiIndex s} (hα : MultiIndex.degree α = r) :
    |MultiIndex.monomial u α| ≤ ((2 * (k : ℝ)) ^ r)⁻¹ := by
  rw [MultiIndex.monomial_def, Finset.abs_prod]
  calc
    ∏ i : Fin s, |u i ^ α i| ≤ ∏ i : Fin s, ((2 * (k : ℝ)) ^ α i)⁻¹ := by
      gcongr with i; rw [abs_pow, ← inv_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa only [one_div] using abs_le.mpr ((mem_localCube_iff.mp hu) i)) _
    _ = (∏ i : Fin s, (2 * (k : ℝ)) ^ α i)⁻¹ := by rw [Finset.prod_inv_distrib]
    _ = ((2 * (k : ℝ)) ^ r)⁻¹ := by rw [Finset.prod_pow_eq_pow_sum, ← MultiIndex.degree_def, hα]

/-- Exact remainder representation and bound for $g_{r,c}(u) - \bar{f}(c)$ (`eq:Taylor_gcr`,
`paper.tex:1302-1306`, `1395-1403`). -/
theorem vanishCellEval_sub_zeroExt_eq_and_le {r : ℕ} (hr : 1 ≤ r)
    {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f) (c u : Fin s → ℝ) :
    ∃ R : Fin r → MultiIndex s → ℝ,
      (∀ (j : Fin r) (α : MultiIndex s), MultiIndex.degree α = r → |R j α| ≤ crNorm r f) ∧
      vanishCellEval r f c u - zeroExt f c =
        ∑ j : Fin r, vanishCoeffs r j * (vanishScale j.1 : ℝ) ^ r *
          ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
            (R j α / (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial u α := by
  have hcd : ContDiff ℝ r (zeroExt f) := contDiff_zeroExt hf
  have htay : ∀ j : Fin r, ∃ τ ∈ Icc (0 : ℝ) 1,
      zeroExt f (c + (vanishScale j.1 : ℝ) • u) =
        (∑ l ∈ Finset.range r, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
          MultiIndex.monomial ((vanishScale j.1 : ℝ) • u) α *
            (partialDeriv α (zeroExt f) c / (MultiIndex.factorial α : ℝ))) +
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
          (partialDeriv α (zeroExt f) (c + τ • ((vanishScale j.1 : ℝ) • u)) /
            (MultiIndex.factorial α : ℝ)) *
            MultiIndex.monomial ((vanishScale j.1 : ℝ) • u) α := fun j ↦ by
    obtain ⟨τ, hτ, heq⟩ := taylor_rn hr hcd c (c + (vanishScale j.1 : ℝ) • u)
    rw [add_sub_cancel_left] at heq; exact ⟨τ, hτ, heq⟩
  choose τ _ hτ_eq using htay
  refine ⟨fun j α ↦ partialDeriv α (zeroExt f) (c + τ j • ((vanishScale j.1 : ℝ) • u)),
    fun j α hα ↦ abs_partialDeriv_zeroExt_le_crNorm hf hα _, ?_⟩
  rw [vanishCellEval_apply]; simp_rw [hτ_eq, mul_add, Finset.sum_add_distrib]
  have hpoly : ∑ j : Fin r, vanishCoeffs r j *
      (∑ l ∈ Finset.range r, ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
        MultiIndex.monomial ((vanishScale j.1 : ℝ) • u) α *
          (partialDeriv α (zeroExt f) c / (MultiIndex.factorial α : ℝ))) = zeroExt f c := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨m, rfl⟩
    have hsplit : ∀ j : Fin (m + 1), vanishCoeffs (m + 1) j *
        (∑ l ∈ Finset.range (m + 1), ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) l,
          MultiIndex.monomial ((vanishScale j.1 : ℝ) • u) α *
            (partialDeriv α (zeroExt f) c / (MultiIndex.factorial α : ℝ))) =
        vanishCoeffs (m + 1) j * zeroExt f c +
        ∑ k ∈ Finset.range m, vanishCoeffs (m + 1) j *
          ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (k + 1),
            MultiIndex.monomial ((vanishScale j.1 : ℝ) • u) α *
              (partialDeriv α (zeroExt f) c / (MultiIndex.factorial α : ℝ)) := fun j ↦ by
      rw [Finset.sum_range_succ', mul_add, add_comm]; congr 1
      · simp [Finset.piAntidiag_zero, MultiIndex.monomial_def, partialDeriv_zero,
          MultiIndex.factorial_zero]
      · exact Finset.mul_sum _ _ _
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_vanishCoeffs_eq_one (by omega), one_mul,
      Finset.sum_comm]
    have hpos : ∑ k ∈ Finset.range m, ∑ x : Fin (m + 1), vanishCoeffs (m + 1) x *
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (k + 1),
          MultiIndex.monomial ((vanishScale x.1 : ℝ) • u) α *
            (partialDeriv α (zeroExt f) c / (MultiIndex.factorial α : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hdeg : MultiIndex.degree α = k + 1 :=
        (MultiIndex.degree_def α).trans (Finset.mem_piAntidiag.mp hα).1
      have hterm : ∀ x : Fin (m + 1),
          vanishCoeffs (m + 1) x * (MultiIndex.monomial ((vanishScale x.1 : ℝ) • u) α *
            (partialDeriv α (zeroExt f) c / (MultiIndex.factorial α : ℝ))) =
          (vanishCoeffs (m + 1) x * (vanishScale x.1 : ℝ) ^ (k + 1)) *
            (MultiIndex.monomial u α *
              (partialDeriv α (zeroExt f) c / (MultiIndex.factorial α : ℝ))) := fun x ↦ by
        rw [MultiIndex.monomial_smul, hdeg]; ring
      simp_rw [hterm, ← Finset.sum_mul,
        sum_vanishCoeffs_mul_pow_eq_zero (Nat.succ_pos k) hk_lt, zero_mul]
    rw [hpos, add_zero]
  rw [hpoly, add_sub_cancel_left]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : MultiIndex.degree α = r :=
    (MultiIndex.degree_def α).trans (Finset.mem_piAntidiag.mp hα).1
  rw [MultiIndex.monomial_smul, hdeg]; ring

/-- Pointwise bound on $|g_{r,c}(u) - \bar{f}(c)|$ for $u \in [-1/(2k), 1/(2k)]^s$. -/
theorem abs_vanishCellEval_sub_zeroExt_le {r k : ℕ} (hr : 1 ≤ r)
    {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f) (c : Fin s → ℝ)
    {u : Fin s → ℝ} (hu : u ∈ localCube s k) :
    |vanishCellEval r f c u - zeroExt f c| ≤
      crNorm r f * (∑ j : Fin r, |vanishCoeffs r j * (vanishScale j.1 : ℝ) ^ r|) *
        (s : ℝ) ^ r * ((2 * (k : ℝ)) ^ r)⁻¹ := by
  obtain ⟨R, hR, heq⟩ := vanishCellEval_sub_zeroExt_eq_and_le hr hf c u
  rw [heq]; have hcr : 0 ≤ crNorm r f := crNorm_nonneg r f
  have hinner : ∀ j : Fin r,
      |∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
        (R j α / (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial u α| ≤
        crNorm r f * (s : ℝ) ^ r * ((2 * (k : ℝ)) ^ r)⁻¹ := fun j ↦ by
    calc
      |∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
          (R j α / (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial u α|
        ≤ ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
            crNorm r f * (MultiIndex.factorial α : ℝ)⁻¹ * ((2 * (k : ℝ)) ^ r)⁻¹ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
          have hdeg : MultiIndex.degree α = r :=
            (MultiIndex.degree_def α).trans (Finset.mem_piAntidiag.mp hα).1
          have hfac_nn : (0 : ℝ) ≤ MultiIndex.factorial α := Nat.cast_nonneg _
          rw [abs_mul, abs_div, abs_of_nonneg hfac_nn, div_eq_mul_inv]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (hR j α hdeg) (inv_nonneg.mpr hfac_nn))
            (abs_monomial_le_of_mem_localCube hu hdeg)
            (abs_nonneg _) (mul_nonneg hcr (inv_nonneg.mpr hfac_nn))
      _ = crNorm r f * (∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
            (MultiIndex.factorial α : ℝ)⁻¹) * ((2 * (k : ℝ)) ^ r)⁻¹ := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ crNorm r f * (s : ℝ) ^ r * ((2 * (k : ℝ)) ^ r)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_inv_factorial_piAntidiag_le r) hcr) (by positivity)
  calc
    |∑ j : Fin r, vanishCoeffs r j * (vanishScale j.1 : ℝ) ^ r *
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) r,
          (R j α / (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial u α|
      ≤ ∑ j : Fin r, |vanishCoeffs r j * (vanishScale j.1 : ℝ) ^ r| *
          (crNorm r f * (s : ℝ) ^ r * ((2 * (k : ℝ)) ^ r)⁻¹) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hinner j) (abs_nonneg _))
    _ = crNorm r f * (∑ j : Fin r, |vanishCoeffs r j * (vanishScale j.1 : ℝ) ^ r|) *
          (s : ℝ) ^ r * ((2 * (k : ℝ)) ^ r)⁻¹ := by rw [← Finset.sum_mul]; ring

/-- Centred cell-level residual $h_{k,c}(u) := g_{r,c}(u) - \mathbb{E}[g_{r,c}(U_c)]$
(`paper.tex:1429-1433`). -/
def vanishCellResidual (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) : ℝ :=
  vanishCellEval r f c u - ∫ v, vanishCellEval r f c v ∂cellUniformMeasure s k

theorem vanishCellResidual_apply (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) :
    vanishCellResidual r k f c u =
      vanishCellEval r f c u - ∫ v, vanishCellEval r f c v ∂cellUniformMeasure s k := by
  rw [vanishCellResidual]

/-- Explicit cell-residual constant $C^{\mathrm{cell}}_{f,s,r}$ (`eq:van_int`,
`paper.tex:1440-1455`). -/
def vanishCellConst (s r : ℕ) (f : (Fin s → ℝ) → ℝ) : ℝ :=
  2 * crNorm r f * (∑ j : Fin r, |vanishCoeffs r j * (vanishScale j.1 : ℝ) ^ r|) *
    (s : ℝ) ^ r * ((2 : ℝ) ^ r)⁻¹

theorem vanishCellConst_nonneg (s r : ℕ) (f : (Fin s → ℝ) → ℝ) :
    0 ≤ vanishCellConst s r f := by
  rw [vanishCellConst]
  have hcr : 0 ≤ crNorm r f := crNorm_nonneg r f
  have hsum : 0 ≤ ∑ j : Fin r, |vanishCoeffs r j * (vanishScale j.1 : ℝ) ^ r| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  positivity

private lemma continuous_vanishCellEval {r : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : IsVanishingCr r f) (c : Fin s → ℝ) :
    Continuous (vanishCellEval r f c) := by
  have hcd : Continuous (zeroExt f) := (contDiff_zeroExt hf).continuous
  rw [funext (vanishCellEval_apply r f c)]; fun_prop

private lemma isCompact_localCube_aux (k : ℕ) : IsCompact (localCube s k) := by
  rw [localCube_def, cubeCell_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma memLp_vanishCellEval {r k : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : IsVanishingCr r f) (c : Fin s → ℝ) (hk : 0 < k) (p : ENNReal) :
    MemLp (vanishCellEval r f c) p (cellUniformMeasure s k) := by
  have : IsProbabilityMeasure (cellUniformMeasure s k) :=
    isProbabilityMeasure_cellUniformMeasure hk
  obtain ⟨B, hB⟩ := (isCompact_localCube_aux (s := s) k).bddAbove_image
    (continuous_vanishCellEval hf c).norm.continuousOn
  refine memLp_of_bounded (a := -max B 0) (b := max B 0) ?_
    (continuous_vanishCellEval hf c).aestronglyMeasurable p
  filter_upwards [ae_mem_localCube_cellUniformMeasure hk] with u hu
  exact abs_le.mp ((hB ⟨u, hu, rfl⟩).trans (le_max_left B 0))

private lemma integrable_vanishCellEval {r k : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : IsVanishingCr r f) (c : Fin s → ℝ) (hk : 0 < k) :
    Integrable (vanishCellEval r f c) (cellUniformMeasure s k) := by
  have : IsProbabilityMeasure (cellUniformMeasure s k) :=
    isProbabilityMeasure_cellUniformMeasure hk
  exact (memLp_vanishCellEval hf c hk 1).integrable le_rfl

theorem integral_vanishCellResidual_eq_zero {r k : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : IsVanishingCr r f) (c : Fin s → ℝ) (hk : 0 < k) :
    (∫ u, vanishCellResidual r k f c u ∂cellUniformMeasure s k) = 0 := by
  have : IsProbabilityMeasure (cellUniformMeasure s k) :=
    isProbabilityMeasure_cellUniformMeasure hk
  simp_rw [vanishCellResidual_apply]
  rw [integral_sub (integrable_vanishCellEval hf c hk) (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self]

/-- Centred cell-residual bound $|h_{k,c}(u)| \le C^{\mathrm{cell}}_{f,s,r} k^{-r}$ for all
$u \in [-1/(2k), 1/(2k)]^s$ (`eq:van_int`, `paper.tex:1438-1456`). -/
theorem abs_vanishCellResidual_le {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f) (c : Fin s → ℝ)
    {u : Fin s → ℝ} (hu : u ∈ localCube s k) :
    |vanishCellResidual r k f c u| ≤ vanishCellConst s r f * ((k : ℝ) ^ r)⁻¹ := by
  have hk_pos : 0 < k := by omega
  have : IsProbabilityMeasure (cellUniformMeasure s k) :=
    isProbabilityMeasure_cellUniformMeasure hk_pos
  rw [vanishCellResidual_apply]
  set B : ℝ := crNorm r f * (∑ j : Fin r, |vanishCoeffs r j * (vanishScale j.1 : ℝ) ^ r|) *
    (s : ℝ) ^ r * ((2 * (k : ℝ)) ^ r)⁻¹
  have h1 : |vanishCellEval r f c u - zeroExt f c| ≤ B :=
    abs_vanishCellEval_sub_zeroExt_le hr hf c hu
  have hint_sub : Integrable (fun v ↦ vanishCellEval r f c v - zeroExt f c)
      (cellUniformMeasure s k) :=
    (integrable_vanishCellEval hf c hk_pos).sub (integrable_const _)
  have h2 : |(∫ v, vanishCellEval r f c v ∂cellUniformMeasure s k) - zeroExt f c| ≤ B := by
    rw [show (∫ v, vanishCellEval r f c v ∂cellUniformMeasure s k) - zeroExt f c =
        ∫ v, (vanishCellEval r f c v - zeroExt f c) ∂cellUniformMeasure s k by
      rw [integral_sub (integrable_vanishCellEval hf c hk_pos) (integrable_const _),
        integral_const, probReal_univ, one_smul]]
    calc
      |∫ v, (vanishCellEval r f c v - zeroExt f c) ∂cellUniformMeasure s k|
        ≤ ∫ v, |vanishCellEval r f c v - zeroExt f c| ∂cellUniformMeasure s k :=
          by simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun v ↦ vanishCellEval r f c v - zeroExt f c)
      _ ≤ ∫ _v, B ∂cellUniformMeasure s k := by
          refine integral_mono_ae hint_sub.abs (integrable_const B) ?_
          filter_upwards [ae_mem_localCube_cellUniformMeasure hk_pos] with v hv
          exact abs_vanishCellEval_sub_zeroExt_le hr hf c hv
      _ = B := by rw [integral_const, probReal_univ, one_smul]
  rw [show vanishCellEval r f c u - ∫ v, vanishCellEval r f c v ∂cellUniformMeasure s k =
      (vanishCellEval r f c u - zeroExt f c) -
        ((∫ v, vanishCellEval r f c v ∂cellUniformMeasure s k) - zeroExt f c) by ring]
  have h2B : 2 * B = vanishCellConst s r f * ((k : ℝ) ^ r)⁻¹ := by
    simp only [B, vanishCellConst, mul_pow, mul_inv_rev]; ring
  linarith [abs_sub (vanishCellEval r f c u - zeroExt f c)
    ((∫ v, vanishCellEval r f c v ∂cellUniformMeasure s k) - zeroExt f c)]

end CellResidual

/-! ### Theorem 3: Unbiasedness, RMSE, Almost-Sure, and Sub-Gaussian Tail Bounds -/

section MainVanishingBounds

private lemma integrable_finset_sum_vb {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (S : Finset β) (g : β → α → ℝ) (hg : ∀ i ∈ S, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ S, g i x) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a S, g i x) = fun x ↦ g a x + ∑ i ∈ S, g i x by
      funext x; exact Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_vb {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (S : Finset β) (g : β → α → ℝ) (hg : ∀ i ∈ S, Integrable (g i) μ) :
    (∫ x, ∑ i ∈ S, g i x ∂μ) = ∑ i ∈ S, ∫ x, g i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a S, g i x) = fun x ↦ g a x + ∑ i ∈ S, g i x by
        funext x; exact Finset.sum_insert ha,
      integral_add (hg a (Finset.mem_insert_self a S))
        (integrable_finset_sum_vb S g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

/-- Unbiasedness of $\widehat{\mathcal{I}}^0_{r,k}(f)$ (`thm:main_vanish`,
`paper.tex:1411-1412`). -/
theorem estVanish_unbiased {s r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f) :
    (∫ η, estVanish r k f η ∂stratMeasure s (vanishMargin r) k) = cubeIntegral f := by
  have hk_pos : 0 < k := by omega
  have hf_int : IntegrableOn f (QMC.unitCube s) :=
    (isVanishingCr_iff.mp hf).1.continuousOn.integrableOn_compact isCompact_unitCube
  have hrewrite : ∀ η : StratSample s (vanishMargin r) k, estVanish r k f η =
      ∑ j : Fin r, vanishCoeffs r j * (((k : ℝ) ^ s)⁻¹ *
        ∑ c : gridFinset s (vanishMargin r) k,
          zeroExt f (c.1 + (vanishScale j.1 : ℝ) • η c)) := fun η ↦ by
    rw [estVanish_apply]; simp_rw [vanishCellEval_apply]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, mul_left_comm]
  simp_rw [hrewrite]
  have hint_j : ∀ j : Fin r, Integrable (fun η : StratSample s (vanishMargin r) k ↦
      vanishCoeffs r j * (((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s (vanishMargin r) k,
        zeroExt f (c.1 + (vanishScale j.1 : ℝ) • η c)))
      (stratMeasure s (vanishMargin r) k) := fun j ↦ by
    have : IsProbabilityMeasure (cellUniformMeasure s k) :=
      isProbabilityMeasure_cellUniformMeasure hk_pos
    have : IsProbabilityMeasure (stratMeasure s (vanishMargin r) k) :=
      isProbabilityMeasure_stratMeasure hk_pos
    refine Integrable.const_mul
      (Integrable.const_mul (integrable_finset_sum_vb _ _ fun c _ ↦ ?_) _) _
    have hcd : Continuous (zeroExt f) := (contDiff_zeroExt hf).continuous
    have hcont : Continuous
        (fun u : Fin s → ℝ ↦ zeroExt f (c.1 + (vanishScale j.1 : ℝ) • u)) := by fun_prop
    obtain ⟨B, hB⟩ := (isCompact_localCube_aux (s := s) k).bddAbove_image hcont.norm.continuousOn
    have hcell : Integrable (fun u : Fin s → ℝ ↦ zeroExt f (c.1 + (vanishScale j.1 : ℝ) • u))
        (cellUniformMeasure s k) := by
      refine (memLp_of_bounded (a := -max B 0) (b := max B 0) ?_
        hcont.aestronglyMeasurable 1).integrable le_rfl
      filter_upwards [ae_mem_localCube_cellUniformMeasure hk_pos] with u hu
      exact abs_le.mp ((hB ⟨u, hu, rfl⟩).trans (le_max_left B 0))
    exact (measurePreserving_eval_stratMeasure hk_pos c).integrable_comp_of_integrable hcell
  rw [integral_finset_sum_vb _ _ fun j _ ↦ hint_j j]
  have hterm : ∀ j : Fin r, (∫ η : StratSample s (vanishMargin r) k,
      vanishCoeffs r j * (((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s (vanishMargin r) k,
        zeroExt f (c.1 + (vanishScale j.1 : ℝ) • η c))
      ∂stratMeasure s (vanishMargin r) k) = vanishCoeffs r j * cubeIntegral f := fun j ↦ by
    rw [integral_const_mul]; congr 1
    exact lemma_expectation hf_int (odd_vanishScale j.1) hk
      ((natAbs_vanishScale_sub_one_div_two j.1).trans_le
        (vanishScale_div_two_le_vanishMargin j.2))
  simp_rw [hterm, ← Finset.sum_mul, sum_vanishCoeffs_eq_one hr, one_mul]

/-- Decomposition $\widehat{\mathcal{I}}^0_{r,k}(f) - \mathcal{I}(f) =
k^{-s} \sum_{c \in \mathfrak{C}_{m_r,k}} h_{k,c}(U_c)$ (`paper.tex:1433`). -/
theorem estVanish_sub_cubeIntegral_eq_sum {s r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f) (η : StratSample s (vanishMargin r) k) :
    estVanish r k f η - cubeIntegral f = ((k : ℝ) ^ s)⁻¹ *
      ∑ c : gridFinset s (vanishMargin r) k, vanishCellResidual r k f c.1 (η c) := by
  have hk_pos : 0 < k := by omega
  rw [← estVanish_unbiased hr hk hf, estVanish_apply]
  have hint : ∀ c : gridFinset s (vanishMargin r) k,
      Integrable (fun η' : StratSample s (vanishMargin r) k ↦ vanishCellEval r f c.1 (η' c))
        (stratMeasure s (vanishMargin r) k) := fun c ↦
    (measurePreserving_eval_stratMeasure hk_pos c).integrable_comp_of_integrable
      (integrable_vanishCellEval hf c.1 hk_pos)
  have hexp : (∫ η', estVanish r k f η' ∂stratMeasure s (vanishMargin r) k) =
      ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s (vanishMargin r) k,
        ∫ v, vanishCellEval r f c.1 v ∂cellUniformMeasure s k := by
    simp_rw [estVanish_apply]
    rw [integral_const_mul, integral_finset_sum_vb _ _ fun c _ ↦ hint c]; congr 1
    exact Finset.sum_congr rfl fun c _ ↦
      integral_eval_stratMeasure hk_pos c (continuous_vanishCellEval hf c.1).aestronglyMeasurable
  rw [hexp, ← mul_sub, ← Finset.sum_sub_distrib]; rfl

private lemma estVanish_eq_cubeIntegral_of_dim_zero {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (f : (Fin 0 → ℝ) → ℝ) (η : StratSample 0 (vanishMargin r) k) :
    estVanish r k f η = cubeIntegral f := by
  have huniq : ∀ x : Fin 0 → ℝ, x = 0 := fun x ↦ Subsingleton.elim x 0
  have hcard : Fintype.card (gridFinset 0 (vanishMargin r) k) = 1 := by
    rw [Fintype.card_coe, card_gridFinset (by omega), pow_zero]
  have hcell : ∀ c : gridFinset 0 (vanishMargin r) k, vanishCellEval r f c.1 (η c) = f 0 :=
    fun c ↦ by
      rw [vanishCellEval_apply]
      have h0 : ∀ j : Fin r, zeroExt f (c.1 + (vanishScale j.1 : ℝ) • η c) = f 0 := fun j ↦ by
        rw [huniq (c.1 + (vanishScale j.1 : ℝ) • η c), zeroExt_of_mem f zero_mem_unitCube]
      simp_rw [h0, ← Finset.sum_mul, sum_vanishCoeffs_eq_one hr, one_mul]
  rw [estVanish_apply, pow_zero, inv_one, one_mul]
  simp_rw [hcell, Finset.sum_const, Finset.card_univ, hcard, one_smul]
  have hvol : volume (QMC.unitCube 0) = 1 := by
    rw [QMC.unitCube_def, MeasureTheory.volume_pi_pi]; simp
  conv_rhs =>
    rw [cubeIntegral_def,
      show f = fun _ : Fin 0 → ℝ ↦ f 0 from funext fun x ↦ congrArg f (huniq x),
      setIntegral_const, Measure.real, hvol]
  simp

private lemma vanishMargin_le_self (r : ℕ) : vanishMargin r ≤ r := by
  rw [vanishMargin_def]; split_ifs <;> omega

private lemma padded_side_le_mul {r k : ℕ} (hk : 2 ≤ k) :
    ((k + 2 * vanishMargin r : ℕ) : ℝ) ≤ ((1 + r : ℕ) : ℝ) * (k : ℝ) := by
  have hm : vanishMargin r ≤ r := vanishMargin_le_self r
  have hnat : k + 2 * vanishMargin r ≤ (1 + r) * k :=
    (by omega : k + 2 * vanishMargin r ≤ k + 2 * r).trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_right r hk) k).trans_eq (by ring))
  exact_mod_cast hnat

private lemma inv_k_le_rpow_eval_count {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    ((k : ℝ))⁻¹ ≤ ((r : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (1 + (r : ℝ))) *
      ((r * (k + 2 * vanishMargin r) ^ s : ℕ) : ℝ) ^ (-(1 : ℝ) / (s : ℝ)) := by
  set n : ℕ := r * (k + 2 * vanishMargin r) ^ s
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.mul_pos hr (pow_pos (by omega) s)
  have hn_le : (n : ℝ) ≤ (r : ℝ) * (((1 + r : ℕ) : ℝ) * (k : ℝ)) ^ s := by
    simpa [n] using mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (padded_side_le_mul (r := r) hk) s) hr_pos.le
  have hrpow : ((n : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) ≤
      ((r : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (1 + (r : ℝ))) * (k : ℝ) := by
    calc
      ((n : ℝ)) ^ ((1 : ℝ) / (s : ℝ))
        ≤ ((r : ℝ) * (((1 + r : ℕ) : ℝ) * (k : ℝ)) ^ s) ^ ((1 : ℝ) / (s : ℝ)) :=
          Real.rpow_le_rpow hn_pos.le hn_le (by positivity)
      _ = (r : ℝ) ^ ((1 : ℝ) / (s : ℝ)) *
            ((((1 + r : ℕ) : ℝ) * (k : ℝ)) ^ s) ^ ((1 : ℝ) / (s : ℝ)) :=
          Real.mul_rpow hr_pos.le (by positivity)
      _ = (r : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (((1 + r : ℕ) : ℝ) * (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hs_pos.ne', Real.rpow_one]
      _ = ((r : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (1 + (r : ℝ))) * (k : ℝ) := by push_cast; ring
  rw [neg_div, Real.rpow_neg hn_pos.le]
  have hfac_pos : 0 < (r : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (1 + (r : ℝ)) := by positivity
  calc
    (k : ℝ)⁻¹ = ((r : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (1 + (r : ℝ))) *
        (((r : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (1 + (r : ℝ))) * (k : ℝ))⁻¹ := by
      field_simp [hfac_pos.ne', hk_pos.ne']
    _ ≤ ((r : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (1 + (r : ℝ))) *
          (((n : ℝ)) ^ ((1 : ℝ) / (s : ℝ)))⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hrpow) hfac_pos.le

/-- Explicit constant $\widehat{C}^0_{f,s,r}$ in Theorem 3 (`thm:main_vanish`,
`paper.tex:1413`). -/
def vanishErrorConst {s : ℕ} (r : ℕ) (f : (Fin s → ℝ) → ℝ) : ℝ :=
  if s = 0 then 0
  else vanishCellConst s r f * (1 + (r : ℝ)) ^ s *
    ((r : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (1 + (r : ℝ))) ^ ((s : ℝ) / 2 + (r : ℝ))

theorem vanishErrorConst_nonneg {s : ℕ} (r : ℕ) (f : (Fin s → ℝ) → ℝ) :
    0 ≤ vanishErrorConst r f := by
  rw [vanishErrorConst]; split_ifs
  · exact le_rfl
  · have := vanishCellConst_nonneg s r f; positivity

private lemma padded_grid_card_le {s r k : ℕ} (hk : 2 ≤ k) :
    ((Fintype.card (gridFinset s (vanishMargin r) k) : ℕ) : ℝ) ≤
      (1 + (r : ℝ)) ^ s * (k : ℝ) ^ s := by
  rw [Fintype.card_coe, card_gridFinset (by omega)]
  calc
    (((k + 2 * vanishMargin r) ^ s : ℕ) : ℝ)
      = ((k + 2 * vanishMargin r : ℕ) : ℝ) ^ s := by push_cast; rfl
    _ ≤ (((1 + r : ℕ) : ℝ) * (k : ℝ)) ^ s :=
      pow_le_pow_left₀ (by positivity) (padded_side_le_mul (r := r) hk) s
    _ = (1 + (r : ℝ)) ^ s * (k : ℝ) ^ s := by push_cast; rw [mul_pow]

private lemma variance_estVanish_le_cell {s r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f) :
    variance (estVanish r k f) (stratMeasure s (vanishMargin r) k) ≤
      (1 + (r : ℝ)) ^ s * (vanishCellConst s r f) ^ 2 * ((k : ℝ) ^ (s + 2 * r))⁻¹ := by
  have hk_pos : 0 < k := by omega
  have : IsProbabilityMeasure (cellUniformMeasure s k) :=
    isProbabilityMeasure_cellUniformMeasure hk_pos
  have : IsProbabilityMeasure (stratMeasure s (vanishMargin r) k) :=
    isProbabilityMeasure_stratMeasure hk_pos
  have hcont_est : Continuous (estVanish r k f) := by
    rw [funext (estVanish_apply (s := s) r k f)]
    have hcell : ∀ c : gridFinset s (vanishMargin r) k, Continuous (vanishCellEval r f c.1) :=
      fun c ↦ continuous_vanishCellEval hf c.1
    fun_prop
  have hvar_shift : variance (estVanish r k f) (stratMeasure s (vanishMargin r) k) =
      variance (fun η ↦ estVanish r k f η - cubeIntegral f)
        (stratMeasure s (vanishMargin r) k) := by
    simpa only [sub_eq_add_neg] using
      (variance_add_const hcont_est.aestronglyMeasurable (-cubeIntegral f)).symm
  rw [hvar_shift, funext (estVanish_sub_cubeIntegral_eq_sum hr hk hf), variance_const_mul]
  have hmem_cell : ∀ c : gridFinset s (vanishMargin r) k,
      MemLp (vanishCellResidual r k f c.1) 2 (cellUniformMeasure s k) := fun c ↦ by
    rw [funext (vanishCellResidual_apply r k f c.1)]
    exact (memLp_vanishCellEval hf c.1 hk_pos 2).sub (memLp_const _)
  have hsum_pi : variance (fun η : StratSample s (vanishMargin r) k ↦
      ∑ c : gridFinset s (vanishMargin r) k, vanishCellResidual r k f c.1 (η c))
      (stratMeasure s (vanishMargin r) k) =
      ∑ c : gridFinset s (vanishMargin r) k,
        variance (vanishCellResidual r k f c.1) (cellUniformMeasure s k) := by
    rw [stratMeasure_def, show (fun η : StratSample s (vanishMargin r) k ↦
        ∑ c : gridFinset s (vanishMargin r) k, vanishCellResidual r k f c.1 (η c)) =
        ∑ c : gridFinset s (vanishMargin r) k, fun η ↦ vanishCellResidual r k f c.1 (η c) by
      ext η; simp]
    exact ProbabilityTheory.variance_sum_pi
      (μ := fun _ : gridFinset s (vanishMargin r) k ↦ cellUniformMeasure s k)
      (X := fun c ↦ vanishCellResidual r k f c.1) hmem_cell
  rw [hsum_pi]
  set B : ℝ := vanishCellConst s r f * ((k : ℝ) ^ r)⁻¹
  have hcell_var : ∀ c : gridFinset s (vanishMargin r) k,
      variance (vanishCellResidual r k f c.1) (cellUniformMeasure s k) ≤ B ^ 2 := fun c ↦ by
    have hbdd : ∀ᵐ u ∂cellUniformMeasure s k,
        vanishCellResidual r k f c.1 u ∈ Icc (-B) B := by
      filter_upwards [ae_mem_localCube_cellUniformMeasure hk_pos] with u hu
      exact abs_le.mp (abs_vanishCellResidual_le hr (by omega) hf c.1 hu)
    simpa [show (B - -B) / 2 = B by ring] using
      variance_le_sq_of_bounded hbdd (hmem_cell c).aemeasurable
  calc
    (((k : ℝ) ^ s)⁻¹) ^ 2 * ∑ c : gridFinset s (vanishMargin r) k,
        variance (vanishCellResidual r k f c.1) (cellUniformMeasure s k)
      ≤ (((k : ℝ) ^ s)⁻¹) ^ 2 * (((1 + (r : ℝ)) ^ s * (k : ℝ) ^ s) * B ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        calc
          ∑ c : gridFinset s (vanishMargin r) k,
              variance (vanishCellResidual r k f c.1) (cellUniformMeasure s k)
            ≤ ∑ _c : gridFinset s (vanishMargin r) k, B ^ 2 :=
              Finset.sum_le_sum fun c _ ↦ hcell_var c
          _ = ((Fintype.card (gridFinset s (vanishMargin r) k) : ℕ) : ℝ) * B ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ((1 + (r : ℝ)) ^ s * (k : ℝ) ^ s) * B ^ 2 :=
              mul_le_mul_of_nonneg_right (padded_grid_card_le hk) (sq_nonneg B)
    _ = (1 + (r : ℝ)) ^ s * (vanishCellConst s r f) ^ 2 * ((k : ℝ) ^ (s + 2 * r))⁻¹ := by
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [B, pow_add, pow_mul, mul_pow, mul_inv_rev]; field_simp [hk_ne]; ring

/-- **Theorem 3 (Uniform Constant Form)** (`thm:main_vanish`, `paper.tex:1410-1425`):
for $f \in \mathcal{C}^r_0([0, 1]^s)$ with $r \ge 1$, the constant
$\widehat{C}^0_{f,s,r} = \text{`vanishErrorConst r f`}$ (independent of $k$) simultaneously
satisfies unbiasedness, the $O(n^{-1/2 - r/s})$ RMSE bound, the $O(n^{-r/s})$ almost-sure error
bound, and the sub-Gaussian concentration inequality for every $k \ge 2$ with
$n = r (k + 2 m_r)^s$. -/
theorem thm_main_vanish_uniform {s r : ℕ} (hr : 1 ≤ r)
    {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 2 ≤ k →
      let n : ℕ := r * (k + 2 * vanishMargin r) ^ s
      (∫ η, estVanish r k f η ∂stratMeasure s (vanishMargin r) k) = cubeIntegral f ∧
      (∫ η, (estVanish r k f η - cubeIntegral f) ^ 2
        ∂stratMeasure s (vanishMargin r) k) ^ ((1 : ℝ) / 2) ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) ∧
      (∀ᵐ η ∂stratMeasure s (vanishMargin r) k,
        |estVanish r k f η - cubeIntegral f| ≤ C * (n : ℝ) ^ (-(r : ℝ) / (s : ℝ))) ∧
      (∀ δ ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ (stratMeasure s (vanishMargin r) k).real
        {η | |estVanish r k f η - cubeIntegral f| ≤
          (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) * C *
            Real.sqrt (2 * Real.log (2 / δ))}) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · refine ⟨0, le_rfl, fun k hk ↦ ?_⟩; dsimp only
    have hk_pos : 0 < k := by omega
    have : IsProbabilityMeasure (stratMeasure 0 (vanishMargin r) k) :=
      isProbabilityMeasure_stratMeasure hk_pos
    have hzero : ∀ η : StratSample 0 (vanishMargin r) k,
        estVanish r k f η - cubeIntegral f = 0 := fun η ↦
      sub_eq_zero.mpr (estVanish_eq_cubeIntegral_of_dim_zero hr (by omega) f η)
    refine ⟨estVanish_unbiased hr hk hf, by simp_rw [hzero]; norm_num,
      Filter.Eventually.of_forall fun η ↦ by simp [hzero η], fun δ hδ ↦ ?_⟩
    have huniv : {η : StratSample 0 (vanishMargin r) k |
        |estVanish r k f η - cubeIntegral f| ≤
          ((r * (k + 2 * vanishMargin r) ^ 0 : ℕ) : ℝ) ^
            (-(1 : ℝ) / 2 - (r : ℝ) / ((0 : ℕ) : ℝ)) * 0 *
            Real.sqrt (2 * Real.log (2 / δ))} = Set.univ := by ext η; simp [hzero η]
    rw [huniv, probReal_univ]; linarith [hδ.1]
  · have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
    refine ⟨vanishErrorConst r f, vanishErrorConst_nonneg r f, fun k hk ↦ ?_⟩; dsimp only
    set n : ℕ := r * (k + 2 * vanishMargin r) ^ s
    have hk_pos : 0 < k := by omega
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.mul_pos hr (pow_pos (by omega) s)
    have : IsProbabilityMeasure (cellUniformMeasure s k) :=
      isProbabilityMeasure_cellUniformMeasure hk_pos
    have : IsProbabilityMeasure (stratMeasure s (vanishMargin r) k) :=
      isProbabilityMeasure_stratMeasure hk_pos
    set A : ℝ := (r : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (1 + (r : ℝ))
    have hA_ge1 : 1 ≤ A := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / (s : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast hr) (by positivity)
      have h1r : (2 : ℝ) ≤ 1 + (r : ℝ) := by linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr]
      nlinarith
    have hA_pos : 0 < A := by linarith
    have hC_eq : vanishErrorConst r f =
        vanishCellConst s r f * (1 + (r : ℝ)) ^ s * A ^ ((s : ℝ) / 2 + (r : ℝ)) := by
      simp [vanishErrorConst, hs0, A]
    have hk_rpow : ∀ p : ℝ, 0 ≤ p →
        ((k : ℝ)⁻¹) ^ p ≤ A ^ p * (n : ℝ) ^ (-p / (s : ℝ)) := fun p hp ↦ by
      calc
        ((k : ℝ)⁻¹) ^ p ≤ (A * (n : ℝ) ^ (-(1 : ℝ) / (s : ℝ))) ^ p :=
          Real.rpow_le_rpow (by positivity) (inv_k_le_rpow_eval_count hs hr hk) hp
        _ = A ^ p * ((n : ℝ) ^ (-(1 : ℝ) / (s : ℝ))) ^ p :=
          Real.mul_rpow hA_pos.le (by positivity)
        _ = A ^ p * (n : ℝ) ^ (-p / (s : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le]; congr 2; ring
    set σ_cell : ℝ := (1 + (r : ℝ)) ^ ((s : ℝ) / 2) * vanishCellConst s r f *
      ((k : ℝ)⁻¹) ^ ((s : ℝ) / 2 + (r : ℝ))
    have hσ_le : σ_cell ≤
        vanishErrorConst r f * (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) := by
      have h1r_ge : (1 + (r : ℝ)) ^ ((s : ℝ) / 2) ≤ (1 + (r : ℝ)) ^ s := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) r])
          (by linarith)
      have hexp_eq : -((s : ℝ) / 2 + (r : ℝ)) / (s : ℝ) = -(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ) := by
        field_simp [hs_pos.ne']; ring
      calc
        σ_cell ≤ (1 + (r : ℝ)) ^ s * vanishCellConst s r f *
            (A ^ ((s : ℝ) / 2 + (r : ℝ)) *
              (n : ℝ) ^ (-((s : ℝ) / 2 + (r : ℝ)) / (s : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1r_ge (vanishCellConst_nonneg s r f))
            (hk_rpow _ (by positivity)) (by positivity)
            (mul_nonneg (by positivity) (vanishCellConst_nonneg s r f))
        _ = vanishErrorConst r f * (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) := by
          rw [hC_eq, hexp_eq]; ring
    have hsq_sigma : σ_cell ^ 2 =
        (1 + (r : ℝ)) ^ s * (vanishCellConst s r f) ^ 2 * ((k : ℝ) ^ (s + 2 * r))⁻¹ := by
      have h1 : ((1 + (r : ℝ)) ^ ((s : ℝ) / 2)) ^ 2 = (1 + (r : ℝ)) ^ s := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          show (s : ℝ) / 2 * (2 : ℕ) = (s : ℝ) by push_cast; ring, Real.rpow_natCast]
      have h2 : (((k : ℝ)⁻¹) ^ ((s : ℝ) / 2 + (r : ℝ))) ^ 2 = ((k : ℝ) ^ (s + 2 * r))⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          show ((s : ℝ) / 2 + (r : ℝ)) * (2 : ℕ) = ((s + 2 * r : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, inv_pow]
      calc
        σ_cell ^ 2 = ((1 + (r : ℝ)) ^ ((s : ℝ) / 2)) ^ 2 * (vanishCellConst s r f) ^ 2 *
            (((k : ℝ)⁻¹) ^ ((s : ℝ) / 2 + (r : ℝ))) ^ 2 := by simp only [σ_cell]; ring
        _ = (1 + (r : ℝ)) ^ s * (vanishCellConst s r f) ^ 2 * ((k : ℝ) ^ (s + 2 * r))⁻¹ := by
          rw [h1, h2]
    have hcont_est : Continuous (estVanish r k f) := by
      rw [funext (estVanish_apply (s := s) r k f)]
      have hcell : ∀ c : gridFinset s (vanishMargin r) k, Continuous (vanishCellEval r f c.1) :=
        fun c ↦ continuous_vanishCellEval hf c.1
      fun_prop
    refine ⟨estVanish_unbiased hr hk hf, ?_, ?_, ?_⟩
    · rw [show (∫ η, (estVanish r k f η - cubeIntegral f) ^ 2
            ∂stratMeasure s (vanishMargin r) k) =
          variance (estVanish r k f) (stratMeasure s (vanishMargin r) k) by
        rw [variance_eq_integral hcont_est.aemeasurable, estVanish_unbiased hr hk hf]]
      have hvar_le : variance (estVanish r k f) (stratMeasure s (vanishMargin r) k) ≤
          σ_cell ^ 2 := hsq_sigma.symm ▸ variance_estVanish_le_cell hr hk hf
      have hσ_nn : 0 ≤ σ_cell := by have := vanishCellConst_nonneg s r f; positivity
      calc
        (variance (estVanish r k f) (stratMeasure s (vanishMargin r) k)) ^ ((1 : ℝ) / 2)
          ≤ (σ_cell ^ 2) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (variance_nonneg _ _) hvar_le (by positivity)
        _ = σ_cell := by rw [← Real.rpow_natCast σ_cell 2, ← Real.rpow_mul hσ_nn]; norm_num
        _ ≤ vanishErrorConst r f * (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) := hσ_le
    · filter_upwards [ae_forall_mem_localCube_stratMeasure (m := vanishMargin r) hk_pos] with η hη
      rw [estVanish_sub_cubeIntegral_eq_sum hr hk hf η, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) ^ s)⁻¹)]
      set B : ℝ := vanishCellConst s r f * ((k : ℝ) ^ r)⁻¹
      have hsum_le : |∑ c : gridFinset s (vanishMargin r) k,
          vanishCellResidual r k f c.1 (η c)| ≤
          ((Fintype.card (gridFinset s (vanishMargin r) k) : ℕ) : ℝ) * B := by
        calc
          |∑ c : gridFinset s (vanishMargin r) k, vanishCellResidual r k f c.1 (η c)|
            ≤ ∑ _c : gridFinset s (vanishMargin r) k, B :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦
                abs_vanishCellResidual_le hr (by omega) hf c.1 (hη c))
          _ = ((Fintype.card (gridFinset s (vanishMargin r) k) : ℕ) : ℝ) * B := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hB_nn : 0 ≤ B := mul_nonneg (vanishCellConst_nonneg s r f) (by positivity)
      have hk_ne : (k : ℝ) ^ s ≠ 0 := by positivity
      calc
        ((k : ℝ) ^ s)⁻¹ * |∑ c : gridFinset s (vanishMargin r) k,
            vanishCellResidual r k f c.1 (η c)|
          ≤ ((k : ℝ) ^ s)⁻¹ * (((1 + (r : ℝ)) ^ s * (k : ℝ) ^ s) * B) :=
            mul_le_mul_of_nonneg_left
              (hsum_le.trans (mul_le_mul_of_nonneg_right (padded_grid_card_le hk) hB_nn))
              (by positivity)
        _ = vanishCellConst s r f * (1 + (r : ℝ)) ^ s * ((k : ℝ)⁻¹) ^ (r : ℝ) := by
            rw [Real.rpow_natCast, inv_pow]; simp only [B]
            have hkr_ne : (k : ℝ) ^ r ≠ 0 := by positivity
            field_simp [hk_ne, hkr_ne]
        _ ≤ vanishCellConst s r f * (1 + (r : ℝ)) ^ s *
              (A ^ ((s : ℝ) / 2 + (r : ℝ)) * (n : ℝ) ^ (-(r : ℝ) / (s : ℝ))) :=
            mul_le_mul_of_nonneg_left
              ((hk_rpow (r : ℝ) (Nat.cast_nonneg r)).trans
                (mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le hA_ge1 (by linarith)) (by positivity)))
              (mul_nonneg (vanishCellConst_nonneg s r f) (by positivity))
        _ = vanishErrorConst r f * (n : ℝ) ^ (-(r : ℝ) / (s : ℝ)) := by rw [hC_eq]; ring
    · intro δ hδ; have hδ_pos : 0 < δ := hδ.1
      set t : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) * vanishErrorConst r f *
        Real.sqrt (2 * Real.log (2 / δ))
      have hlog_pos : 0 < Real.log (2 / δ) :=
        Real.log_pos (by rw [lt_div_iff₀ hδ_pos]; linarith [hδ.2])
      have ht_nn : 0 ≤ t := by have := vanishErrorConst_nonneg r f; positivity
      set X : gridFinset s (vanishMargin r) k → StratSample s (vanishMargin r) k → ℝ :=
        fun c η ↦ vanishCellResidual r k f c.1 (η c)
      have hres_cont : ∀ c : gridFinset s (vanishMargin r) k,
          Continuous (vanishCellResidual r k f c.1) := fun c ↦ by
        rw [funext (vanishCellResidual_apply r k f c.1)]
        exact (continuous_vanishCellEval hf c.1).sub continuous_const
      have hindep : iIndepFun X (stratMeasure s (vanishMargin r) k) :=
        (iIndepFun_stratSample s (vanishMargin r) k hk_pos).comp _
          fun c ↦ (hres_cont c).measurable
      set B : ℝ := vanishCellConst s r f * ((k : ℝ) ^ r)⁻¹
      set c_sg : ℝ≥0 := ⟨B ^ 2, sq_nonneg B⟩
      have hc_sg_coe : (c_sg : ℝ) = B ^ 2 := rfl
      have hB_nn : 0 ≤ B := mul_nonneg (vanishCellConst_nonneg s r f) (by positivity)
      have hsubg : ∀ c : gridFinset s (vanishMargin r) k,
          HasSubgaussianMGF (X c) c_sg (stratMeasure s (vanishMargin r) k) := fun c ↦ by
        have hbdd_X : ∀ᵐ η ∂stratMeasure s (vanishMargin r) k, X c η ∈ Icc (-B) B := by
          filter_upwards [ae_forall_mem_localCube_stratMeasure (m := vanishMargin r) hk_pos]
            with η hη
          exact abs_le.mp (abs_vanishCellResidual_le hr (by omega) hf c.1 (hη c))
        have hmean_X : (∫ η, X c η ∂stratMeasure s (vanishMargin r) k) = 0 := by
          rw [integral_eval_stratMeasure hk_pos c (hres_cont c).aestronglyMeasurable]
          exact integral_vanishCellResidual_eq_zero hf c.1 hk_pos
        have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
          ((hres_cont c).comp (continuous_apply c)).aemeasurable hbdd_X hmean_X
        have hparam : ((‖B - -B‖₊ / 2) ^ 2 : ℝ≥0) = c_sg := by
          ext; push_cast
          rw [hc_sg_coe, Real.norm_eq_abs, sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
        rwa [hparam] at hsg
      set V : ℝ := (c_sg : ℝ) * ∑ _c : gridFinset s (vanishMargin r) k, (((k : ℝ) ^ s)⁻¹) ^ 2
      have hV_nn : 0 ≤ V := by positivity
      have hV_le_sigma : V ≤ σ_cell ^ 2 := by
        rw [hsq_sigma]
        calc
          V = B ^ 2 * (((Fintype.card (gridFinset s (vanishMargin r) k) : ℕ) : ℝ) *
                (((k : ℝ) ^ s)⁻¹) ^ 2) := by
              simp only [V, hc_sg_coe, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ B ^ 2 * (((1 + (r : ℝ)) ^ s * (k : ℝ) ^ s) * (((k : ℝ) ^ s)⁻¹) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (padded_grid_card_le hk) (sq_nonneg _)) (sq_nonneg B)
          _ = (1 + (r : ℝ)) ^ s * (vanishCellConst s r f) ^ 2 * ((k : ℝ) ^ (s + 2 * r))⁻¹ := by
              have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              simp only [B, pow_add, pow_mul, mul_pow, mul_inv_rev]; field_simp [hk_ne]; ring
      have hmeas_evt : MeasurableSet {η : StratSample s (vanishMargin r) k |
          |estVanish r k f η - cubeIntegral f| ≤ t} :=
        measurableSet_le (hcont_est.sub continuous_const).abs.measurable measurable_const
      by_cases hV0 : V = 0
      · have hB0 : B = 0 := by
          have hsum_pos :
              (0 : ℝ) < ∑ _c : gridFinset s (vanishMargin r) k, (((k : ℝ) ^ s)⁻¹) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : (0 : ℝ) < Fintype.card (gridFinset s (vanishMargin r) k) := by
              rw [Fintype.card_coe, card_gridFinset hk_pos]; exact_mod_cast pow_pos (by omega) s
            positivity
          have hmul0 :
              B ^ 2 * ∑ _c : gridFinset s (vanishMargin r) k, (((k : ℝ) ^ s)⁻¹) ^ 2 = 0 := by
            simpa only [V, hc_sg_coe] using hV0
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_right hsum_pos.ne')
        have hae_evt : ∀ᵐ η ∂stratMeasure s (vanishMargin r) k,
            |estVanish r k f η - cubeIntegral f| ≤ t := by
          filter_upwards [ae_forall_mem_localCube_stratMeasure (m := vanishMargin r) hk_pos]
            with η hη
          rw [estVanish_sub_cubeIntegral_eq_sum hr hk hf η, abs_mul]
          have h0 : ∑ c : gridFinset s (vanishMargin r) k,
              vanishCellResidual r k f c.1 (η c) = 0 :=
            Finset.sum_eq_zero fun c _ ↦ abs_nonpos_iff.mp
              (hB0 ▸ abs_vanishCellResidual_le hr (by omega) hf c.1 (hη c))
          rw [h0, abs_zero, mul_zero]; exact ht_nn
        have hcompl_zero : (stratMeasure s (vanishMargin r) k)
            ({η | |estVanish r k f η - cubeIntegral f| ≤ t}ᶜ) = 0 := ae_iff.mp hae_evt
        have hadd := probReal_compl_eq_one_sub hmeas_evt (μ := stratMeasure s (vanishMargin r) k)
        have hcr0 : (stratMeasure s (vanishMargin r) k).real
            ({η | |estVanish r k f η - cubeIntegral f| ≤ t}ᶜ) = 0 := by
          simp [Measure.real, hcompl_zero]
        linarith
      · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
        have hsum_eq : ∀ η : StratSample s (vanishMargin r) k,
            ∑ c : gridFinset s (vanishMargin r) k, ((k : ℝ) ^ s)⁻¹ * X c η =
              estVanish r k f η - cubeIntegral f := fun η ↦ by
          rw [← Finset.mul_sum, estVanish_sub_cubeIntegral_eq_sum hr hk hf η]
        have htail := hindep.measureReal_abs_sum_mul_ge_le_of_iIndepFun_const
          hsubg (fun _ ↦ ((k : ℝ) ^ s)⁻¹) ht_nn
        simp_rw [hsum_eq] at htail
        have ht_ge : Real.sqrt (2 * V * Real.log (2 / δ)) ≤ t := by
          have hσ_nn : 0 ≤ σ_cell := by have := vanishCellConst_nonneg s r f; positivity
          have h1 : V ≤ (vanishErrorConst r f *
              (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ))) ^ 2 :=
            hV_le_sigma.trans (pow_le_pow_left₀ hσ_nn hσ_le 2)
          calc
            Real.sqrt (2 * V * Real.log (2 / δ))
              ≤ Real.sqrt ((vanishErrorConst r f *
                  (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ))) ^ 2 *
                  (2 * Real.log (2 / δ))) :=
                Real.sqrt_le_sqrt (by
                  have := mul_le_mul_of_nonneg_right h1
                    (by positivity : 0 ≤ 2 * Real.log (2 / δ))
                  linarith)
            _ = (vanishErrorConst r f * (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ))) *
                  Real.sqrt (2 * Real.log (2 / δ)) := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
                  (mul_nonneg (vanishErrorConst_nonneg r f) (Real.rpow_nonneg hn_pos.le _))]
            _ = t := by simp only [t]; ring
        have hexp_le : 2 * Real.exp (-t ^ 2 / (2 * V)) ≤ δ := by
          have ht2 : 2 * V * Real.log (2 / δ) ≤ t ^ 2 := by
            have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht_ge 2
            rwa [Real.sq_sqrt (by positivity)] at hsq
          have hdiv : -t ^ 2 / (2 * V) ≤ -Real.log (2 / δ) := by
            rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]; linarith
          calc
            2 * Real.exp (-t ^ 2 / (2 * V)) ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) (by norm_num)
            _ = 2 * (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
            _ = δ := by field_simp [hδ_pos.ne']
        have hcompl_sub : ({η : StratSample s (vanishMargin r) k |
            |estVanish r k f η - cubeIntegral f| ≤ t})ᶜ ⊆
            {η | t ≤ |estVanish r k f η - cubeIntegral f|} := fun η hη ↦ by
          simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hη ⊢; exact hη.le
        have hprob_compl : (stratMeasure s (vanishMargin r) k).real
            ({η | |estVanish r k f η - cubeIntegral f| ≤ t}ᶜ) ≤ δ :=
          (measureReal_mono hcompl_sub).trans (htail.trans hexp_le)
        have hadd := probReal_compl_eq_one_sub hmeas_evt (μ := stratMeasure s (vanishMargin r) k)
        linarith

/-- **Theorem 3** (`thm:main_vanish`, `paper.tex:1410-1425`) specialized at any grid parameter
$k \ge 2$ with $n = r (k + 2 m_r)^s$. -/
theorem thm_main_vanish {s r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f) :
    let n : ℕ := r * (k + 2 * vanishMargin r) ^ s
    (∫ η, estVanish r k f η ∂stratMeasure s (vanishMargin r) k) = cubeIntegral f ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∫ η, (estVanish r k f η - cubeIntegral f) ^ 2
        ∂stratMeasure s (vanishMargin r) k) ^ ((1 : ℝ) / 2) ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) ∧
      (∀ᵐ η ∂stratMeasure s (vanishMargin r) k,
        |estVanish r k f η - cubeIntegral f| ≤ C * (n : ℝ) ^ (-(r : ℝ) / (s : ℝ))) ∧
      (∀ δ ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ (stratMeasure s (vanishMargin r) k).real
        {η | |estVanish r k f η - cubeIntegral f| ≤
          (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) * C *
            Real.sqrt (2 * Real.log (2 / δ))}) := by
  obtain ⟨C, hC_nn, hC⟩ := thm_main_vanish_uniform hr hf
  obtain ⟨hunb, hrmse, has, htail⟩ := hC k hk
  exact ⟨hunb, C, hC_nn, hrmse, has, htail⟩

end MainVanishingBounds

/-! ### Section 4.1: Multi-Run Sample Variance Estimator (`sub:variance`) -/

section MultiRunVariance

/-- Joint product law of $l$ independent runs of `stratMeasure s m k` (`paper.tex:1514-1515`). -/
def multiRunMeasure (s m k l : ℕ) : Measure (Fin l → StratSample s m k) :=
  Measure.pi fun _ : Fin l ↦ stratMeasure s m k

theorem multiRunMeasure_def (s m k l : ℕ) :
    multiRunMeasure s m k l = Measure.pi fun _ : Fin l ↦ stratMeasure s m k := by
  rw [multiRunMeasure]

theorem isProbabilityMeasure_multiRunMeasure {s m k l : ℕ} (hk : 0 < k) :
    IsProbabilityMeasure (multiRunMeasure s m k l) := by
  rw [multiRunMeasure_def]
  have : IsProbabilityMeasure (stratMeasure s m k) := isProbabilityMeasure_stratMeasure hk
  infer_instance

/-- Multi-run sample variance estimator $\widehat{V}$ from $l$ independent realisations of the
vanishing estimator (`paper.tex:1521-1524`). -/
def multiRunVarEst {s : ℕ} (r k l : ℕ) (f : (Fin s → ℝ) → ℝ)
    (ξ : Fin l → StratSample s (vanishMargin r) k) : ℝ :=
  (((k : ℝ) ^ s)⁻¹) ^ 2 * ∑ c : gridFinset s (vanishMargin r) k,
    ((l : ℝ) - 1)⁻¹ * ∑ j : Fin l,
      (vanishCellEval r f c.1 (ξ j c) -
        (l : ℝ)⁻¹ * ∑ j' : Fin l, vanishCellEval r f c.1 (ξ j' c)) ^ 2

theorem multiRunVarEst_apply {s : ℕ} (r k l : ℕ) (f : (Fin s → ℝ) → ℝ)
    (ξ : Fin l → StratSample s (vanishMargin r) k) :
    multiRunVarEst r k l f ξ =
      (((k : ℝ) ^ s)⁻¹) ^ 2 * ∑ c : gridFinset s (vanishMargin r) k,
        ((l : ℝ) - 1)⁻¹ * ∑ j : Fin l,
          (vanishCellEval r f c.1 (ξ j c) -
            (l : ℝ)⁻¹ * ∑ j' : Fin l, vanishCellEval r f c.1 (ξ j' c)) ^ 2 := by
  rw [multiRunVarEst]

private lemma cell_sample_var_eq_pairs {l : ℕ} (hl : 1 ≤ l) (y : Fin l → ℝ) :
    ((l : ℝ) - 1)⁻¹ * ∑ j : Fin l, (y j - (l : ℝ)⁻¹ * ∑ j' : Fin l, y j') ^ 2 =
      ((2 : ℝ) * (l : ℝ) * ((l : ℝ) - 1))⁻¹ *
        ∑ j₁ : Fin l, ∑ j₂ : Fin l, (y j₁ - y j₂) ^ 2 := by
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hl1 : l = 1
  · subst hl1; norm_num
  · have hl1_ne : (l : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : 2 ≤ l)
      linarith
    set S : ℝ := ∑ j : Fin l, y j
    set Q : ℝ := ∑ j : Fin l, (y j) ^ 2
    have h1 : ∑ j : Fin l, (y j - (l : ℝ)⁻¹ * S) ^ 2 = Q - (l : ℝ)⁻¹ * S ^ 2 := by
      have hexp : ∀ j : Fin l, (y j - (l : ℝ)⁻¹ * S) ^ 2 =
          (y j) ^ 2 - 2 * (l : ℝ)⁻¹ * S * y j + ((l : ℝ)⁻¹ * S) ^ 2 := fun _ ↦ by ring
      simp_rw [hexp]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change Q - 2 * (l : ℝ)⁻¹ * S * S + (l : ℝ) * ((l : ℝ)⁻¹ * S) ^ 2 = Q - (l : ℝ)⁻¹ * S ^ 2
      field_simp [hl_ne]; ring
    have h2 : ∑ j₁ : Fin l, ∑ j₂ : Fin l, (y j₁ - y j₂) ^ 2 = 2 * (l : ℝ) * Q - 2 * S ^ 2 := by
      have hexp2 : ∀ j₁ j₂ : Fin l, (y j₁ - y j₂) ^ 2 =
          (y j₁) ^ 2 + (y j₂) ^ 2 - 2 * y j₁ * y j₂ := fun _ _ ↦ by ring
      simp_rw [hexp2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have ha : ∑ j₁ : Fin l, ∑ _j₂ : Fin l, (y j₁) ^ 2 = (l : ℝ) * Q := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]
      have hb : ∑ _j₁ : Fin l, ∑ j₂ : Fin l, (y j₂) ^ 2 = (l : ℝ) * Q := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hc : ∑ j₁ : Fin l, ∑ j₂ : Fin l, 2 * y j₁ * y j₂ = 2 * S ^ 2 := by
        have hmul : ∀ j₁ : Fin l, ∑ j₂ : Fin l, 2 * y j₁ * y j₂ = 2 * y j₁ * S := fun j₁ ↦ by
          rw [← Finset.mul_sum]
        have hmul2 : ∀ j₁ : Fin l, 2 * y j₁ * S = 2 * S * y j₁ := fun _ ↦ by ring
        simp_rw [hmul, hmul2, mul_assoc]; rw [← Finset.mul_sum, ← Finset.mul_sum]
        change 2 * (S * S) = 2 * S ^ 2; ring
      rw [ha, hb, hc]; ring
    rw [h1, h2]; field_simp [hl_ne, hl1_ne]

private def multiRunSwapEquiv (s m k l : ℕ) :
    (Fin l → StratSample s m k) ≃ᵐ (gridFinset s m k → Fin l → Fin s → ℝ) where
  toEquiv := Equiv.piComm _
  measurable_toFun := Measurable.of_eval fun c ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply c).comp (measurable_pi_apply j)
  measurable_invFun := Measurable.of_eval fun j ↦ Measurable.of_eval fun c ↦
    (measurable_pi_apply j).comp (measurable_pi_apply c)

private lemma measurePreserving_curry_pi {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ α) (Measure.pi fun _ : ι × κ ↦ μ)
      (Measure.pi fun _ : ι ↦ Measure.pi fun _ : κ ↦ μ) := by
  refine ⟨(MeasurableEquiv.curry ι κ α).measurable, ?_⟩; symm
  refine Measure.pi_eq fun A hA ↦ ?_
  rw [Measure.map_apply (MeasurableEquiv.curry ι κ α).measurable (MeasurableSet.univ_pi hA)]
  let ν : Measure (ι × κ → α) := Measure.map (MeasurableEquiv.curry ι κ α).symm
    (Measure.pi fun _ : ι ↦ Measure.pi fun _ : κ ↦ μ)
  have hν_eq : Measure.pi (fun _ : ι × κ ↦ μ) = ν := by
    refine Measure.pi_eq fun B hB ↦ ?_; dsimp only [ν]
    rw [Measure.map_apply (MeasurableEquiv.curry ι κ α).symm.measurable
      (MeasurableSet.univ_pi hB)]
    have hrect : (MeasurableEquiv.curry ι κ α).symm ⁻¹' (Set.univ.pi B) =
        Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ B (i, j) := by
      ext g; simp [MeasurableEquiv.curry_symm_apply, Function.uncurry]
    rw [hrect, Measure.pi_pi]; simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : ι × κ ↦ μ (B p)).symm
  rw [hν_eq]; dsimp only [ν]
  rw [Measure.map_apply (MeasurableEquiv.curry ι κ α).symm.measurable
    ((MeasurableEquiv.curry ι κ α).measurable (MeasurableSet.univ_pi hA))]
  have himg : (MeasurableEquiv.curry ι κ α).symm ⁻¹'
      ((MeasurableEquiv.curry ι κ α) ⁻¹' (Set.univ.pi A)) = Set.univ.pi A := by ext g; simp
  rw [himg, Measure.pi_pi]

private lemma measurePreserving_multiRunSwapEquiv {s m k l : ℕ} (hk : 0 < k) :
    MeasurePreserving (multiRunSwapEquiv s m k l) (multiRunMeasure s m k l)
      (Measure.pi fun _ : gridFinset s m k ↦
        Measure.pi fun _ : Fin l ↦ cellUniformMeasure s k) := by
  have : IsProbabilityMeasure (cellUniformMeasure s k) :=
    isProbabilityMeasure_cellUniformMeasure hk
  have : IsProbabilityMeasure (stratMeasure s m k) := isProbabilityMeasure_stratMeasure hk
  let e₁ := MeasurableEquiv.curry (Fin l) (gridFinset s m k) (Fin s → ℝ)
  let e₂ := MeasurableEquiv.curry (gridFinset s m k) (Fin l) (Fin s → ℝ)
  let eswap : ((Fin l × gridFinset s m k) → Fin s → ℝ) ≃ᵐ
      ((gridFinset s m k × Fin l) → Fin s → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Fin s → ℝ) (Equiv.prodComm _ _)
  have h1 : MeasurePreserving e₁
      (Measure.pi fun _ : Fin l × gridFinset s m k ↦ cellUniformMeasure s k)
      (multiRunMeasure s m k l) := by
    rw [multiRunMeasure_def, stratMeasure_def]
    exact measurePreserving_curry_pi (cellUniformMeasure s k)
  have h2 : MeasurePreserving e₂
      (Measure.pi fun _ : gridFinset s m k × Fin l ↦ cellUniformMeasure s k)
      (Measure.pi fun _ : gridFinset s m k ↦ Measure.pi fun _ : Fin l ↦ cellUniformMeasure s k) :=
    measurePreserving_curry_pi (cellUniformMeasure s k)
  have hswap : MeasurePreserving eswap
      (Measure.pi fun _ : Fin l × gridFinset s m k ↦ cellUniformMeasure s k)
      (Measure.pi fun _ : gridFinset s m k × Fin l ↦ cellUniformMeasure s k) :=
    measurePreserving_piCongrLeft (fun _ : gridFinset s m k × Fin l ↦ cellUniformMeasure s k)
      (Equiv.prodComm (Fin l) (gridFinset s m k))
  have hcomp : (multiRunSwapEquiv s m k l :
      (Fin l → StratSample s m k) → gridFinset s m k → Fin l → Fin s → ℝ) =
      e₂ ∘ eswap ∘ e₁.symm := by ext ξ c j i; rfl
  rw [hcomp]; exact h2.comp (hswap.comp (h1.symm e₁))

/-- Cell-level sample variance functional on $l$ copies in cell $c$. -/
private def cellSampleVar {s : ℕ} (l : ℕ) (g : (Fin s → ℝ) → ℝ) (u : Fin l → Fin s → ℝ) : ℝ :=
  ((l : ℝ) - 1)⁻¹ * ∑ j : Fin l, (g (u j) - (l : ℝ)⁻¹ * ∑ j' : Fin l, g (u j')) ^ 2

private lemma continuous_cellSampleVar {s l : ℕ} {g : (Fin s → ℝ) → ℝ} (hg : Continuous g) :
    Continuous (cellSampleVar l g) := by unfold cellSampleVar; fun_prop

private lemma cellSampleVar_sub_const {s : ℕ} (l : ℕ) (g : (Fin s → ℝ) → ℝ) (μ₀ : ℝ)
    (u : Fin l → Fin s → ℝ) :
    cellSampleVar l (fun x ↦ g x - μ₀) u = cellSampleVar l g u := by
  unfold cellSampleVar; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hl : l = 0
  · subst hl; exact Fin.elim0 j
  · have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
    have hsum : ∑ j' : Fin l, (g (u j') - μ₀) = (∑ j' : Fin l, g (u j')) - (l : ℝ) * μ₀ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum]; congr 1; field_simp [hl_ne]; ring

private lemma integrable_cellSampleVar {s k l : ℕ} (hk : 0 < k) (hl : 1 ≤ l)
    {g : (Fin s → ℝ) → ℝ} (hmem : MemLp g 2 (cellUniformMeasure s k)) :
    Integrable (cellSampleVar l g) (Measure.pi fun _ : Fin l ↦ cellUniformMeasure s k) := by
  have : IsProbabilityMeasure (cellUniformMeasure s k) :=
    isProbabilityMeasure_cellUniformMeasure hk
  have hpairs : ∀ u : Fin l → Fin s → ℝ, cellSampleVar l g u =
      ((2 : ℝ) * (l : ℝ) * ((l : ℝ) - 1))⁻¹ *
        ∑ j₁ : Fin l, ∑ j₂ : Fin l, (g (u j₁) - g (u j₂)) ^ 2 :=
    fun u ↦ cell_sample_var_eq_pairs hl fun j ↦ g (u j)
  rw [funext hpairs]; refine Integrable.const_mul (integrable_finset_sum_vb _ _ fun j₁ _ ↦
    integrable_finset_sum_vb _ _ fun j₂ _ ↦ ?_) _
  exact ((hmem.comp_measurePreserving (measurePreserving_eval _ j₁)).sub
    (hmem.comp_measurePreserving (measurePreserving_eval _ j₂))).integrable_sq

private lemma integral_cellSampleVar_eq_variance {s k l : ℕ} (hk : 0 < k) (hl : 2 ≤ l)
    {g : (Fin s → ℝ) → ℝ} (hg : Continuous g) (hmem : MemLp g 2 (cellUniformMeasure s k)) :
    (∫ u, cellSampleVar l g u ∂Measure.pi fun _ : Fin l ↦ cellUniformMeasure s k) =
      variance g (cellUniformMeasure s k) := by
  have : IsProbabilityMeasure (cellUniformMeasure s k) :=
    isProbabilityMeasure_cellUniformMeasure hk
  let ν : Measure (Fin l → Fin s → ℝ) := Measure.pi fun _ : Fin l ↦ cellUniformMeasure s k
  have hpairs : ∀ u : Fin l → Fin s → ℝ, cellSampleVar l g u =
      ((2 : ℝ) * (l : ℝ) * ((l : ℝ) - 1))⁻¹ *
        ∑ j₁ : Fin l, ∑ j₂ : Fin l, (g (u j₁) - g (u j₂)) ^ 2 :=
    fun u ↦ cell_sample_var_eq_pairs (by omega) fun j ↦ g (u j)
  simp_rw [hpairs]; rw [integral_const_mul]
  have hint_pair : ∀ j₁ j₂ : Fin l,
      Integrable (fun u : Fin l → Fin s → ℝ ↦ (g (u j₁) - g (u j₂)) ^ 2) ν := fun j₁ j₂ ↦
    ((hmem.comp_measurePreserving (measurePreserving_eval _ j₁)).sub
      (hmem.comp_measurePreserving (measurePreserving_eval _ j₂))).integrable_sq
  rw [integral_finset_sum_vb _ _ fun j₁ _ ↦
    integrable_finset_sum_vb _ _ fun j₂ _ ↦ hint_pair j₁ j₂]
  have hpair_val : ∀ j₁ j₂ : Fin l, (∫ u, (g (u j₁) - g (u j₂)) ^ 2 ∂ν) =
      if j₁ = j₂ then 0 else 2 * variance g (cellUniformMeasure s k) := fun j₁ j₂ ↦ by
    split_ifs with hjj
    · subst hjj; simp
    · have hindep : IndepFun (fun u : Fin l → Fin s → ℝ ↦ u j₁)
          (fun u : Fin l → Fin s → ℝ ↦ u j₂) ν :=
        (iIndepFun_pi (μ := fun _ : Fin l ↦ cellUniformMeasure s k)
          fun _ ↦ aemeasurable_id).indepFun hjj
      have hm_eval : ∀ j : Fin l, Measurable (fun u : Fin l → Fin s → ℝ ↦ u j) :=
        fun j ↦ measurable_pi_apply j
      have hmap_eval : ∀ j : Fin l,
          Measure.map (fun u : Fin l → Fin s → ℝ ↦ u j) ν = cellUniformMeasure s k :=
        fun j ↦ (measurePreserving_eval (fun _ : Fin l ↦ cellUniformMeasure s k) j).map_eq
      have hmap_prod : Measure.map (fun u : Fin l → Fin s → ℝ ↦ (u j₁, u j₂)) ν =
          (cellUniformMeasure s k).prod (cellUniformMeasure s k) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map (hm_eval j₁).aemeasurable
          (hm_eval j₂).aemeasurable).mp hindep, hmap_eval j₁, hmap_eval j₂]
      have hcont_sq : Continuous (fun z : (Fin s → ℝ) × (Fin s → ℝ) ↦ (g z.1 - g z.2) ^ 2) :=
        ((hg.comp continuous_fst).sub (hg.comp continuous_snd)).pow 2
      have hmap_int : (∫ z : (Fin s → ℝ) × (Fin s → ℝ), (g z.1 - g z.2) ^ 2
          ∂Measure.map (fun u : Fin l → Fin s → ℝ ↦ (u j₁, u j₂)) ν) =
          ∫ u, (g (u j₁) - g (u j₂)) ^ 2 ∂ν :=
        integral_map ((hm_eval j₁).prodMk (hm_eval j₂)).aemeasurable
          (by rw [hmap_prod]; exact hcont_sq.aestronglyMeasurable)
      rw [← hmap_int, hmap_prod]
      have htau := TauCeti.integral_norm_sub_sq_prod (μ := cellUniformMeasure s k) hmem
      simp only [Real.norm_eq_abs, sq_abs, probReal_univ, one_mul] at htau
      rw [htau, variance_eq_sub hmem]; rfl
  have hinner : ∀ j₁ : Fin l, (∫ u, ∑ j₂ : Fin l, (g (u j₁) - g (u j₂)) ^ 2 ∂ν) =
      ((l : ℝ) - 1) * (2 * variance g (cellUniformMeasure s k)) := fun j₁ ↦ by
    rw [integral_finset_sum_vb _ _ fun j₂ _ ↦ hint_pair j₁ j₂]; simp_rw [hpair_val j₁]
    classical
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; congr 1
    have hsub : (Finset.univ.filter fun x : Fin l ↦ ¬j₁ = x) = Finset.univ.erase j₁ := by
      ext x; simp [eq_comm]
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl1_ne : (l : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  field_simp [hl_ne, hl1_ne]

/-- **Unbiasedness of the Multi-Run Sample Variance Estimator** (`sub:variance`,
`paper.tex:1517-1524`): for $r \ge 1$, $k \ge 2$, $l \ge 2$, and
$f \in \mathcal{C}^r_0([0, 1]^s)$,
$\mathbb{E}[\widehat{V}] = \mathrm{Var}(\widehat{\mathcal{I}}^0_{r,k}(f))$. -/
theorem integral_multiRunVarEst_eq_variance {s r k l : ℕ} (_hr : 1 ≤ r) (hk : 2 ≤ k)
    (hl : 2 ≤ l) {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f) :
    (∫ ξ, multiRunVarEst r k l f ξ ∂multiRunMeasure s (vanishMargin r) k l) =
      variance (estVanish r k f) (stratMeasure s (vanishMargin r) k) := by
  have hk_pos : 0 < k := by omega
  have : IsProbabilityMeasure (cellUniformMeasure s k) :=
    isProbabilityMeasure_cellUniformMeasure hk_pos
  have : IsProbabilityMeasure (stratMeasure s (vanishMargin r) k) :=
    isProbabilityMeasure_stratMeasure hk_pos
  let ν_cell : Measure (Fin l → Fin s → ℝ) := Measure.pi fun _ : Fin l ↦ cellUniformMeasure s k
  let μ_swap : Measure (gridFinset s (vanishMargin r) k → Fin l → Fin s → ℝ) :=
    Measure.pi fun _ : gridFinset s (vanishMargin r) k ↦ ν_cell
  let G : (gridFinset s (vanishMargin r) k → Fin l → Fin s → ℝ) → ℝ :=
    fun ζ ↦ (((k : ℝ) ^ s)⁻¹) ^ 2 * ∑ c : gridFinset s (vanishMargin r) k,
      cellSampleVar l (vanishCellEval r f c.1) (ζ c)
  have hmp :=
    measurePreserving_multiRunSwapEquiv (s := s) (m := vanishMargin r) (k := k) (l := l) hk_pos
  have hcomp_eq : multiRunVarEst r k l f =
      fun ξ ↦ G (multiRunSwapEquiv s (vanishMargin r) k l ξ) := by
    ext ξ; rw [multiRunVarEst_apply]; rfl
  rw [hcomp_eq, hmp.integral_comp' G]; dsimp only [G]; rw [integral_const_mul]
  have hint_cell : ∀ c : gridFinset s (vanishMargin r) k,
      Integrable (fun ζ : gridFinset s (vanishMargin r) k → Fin l → Fin s → ℝ ↦
        cellSampleVar l (vanishCellEval r f c.1) (ζ c)) μ_swap :=
    fun c ↦ (measurePreserving_eval (fun _ : gridFinset s (vanishMargin r) k ↦ ν_cell)
      c).integrable_comp_of_integrable
      (integrable_cellSampleVar hk_pos (by omega) (memLp_vanishCellEval hf c.1 hk_pos 2))
  change (((k : ℝ) ^ s)⁻¹) ^ 2 *
      (∫ ζ, ∑ c : gridFinset s (vanishMargin r) k,
        cellSampleVar l (vanishCellEval r f c.1) (ζ c) ∂μ_swap) =
    variance (estVanish r k f) (stratMeasure s (vanishMargin r) k)
  rw [integral_finset_sum_vb _ _ fun c _ ↦ hint_cell c]
  have hterm_eq : ∀ c : gridFinset s (vanishMargin r) k,
      (∫ ζ, cellSampleVar l (vanishCellEval r f c.1) (ζ c) ∂μ_swap) =
        variance (vanishCellEval r f c.1) (cellUniformMeasure s k) := fun c ↦ by
    have hmp_c := measurePreserving_eval (fun _ : gridFinset s (vanishMargin r) k ↦ ν_cell) c
    have hism : AEStronglyMeasurable (cellSampleVar l (vanishCellEval r f c.1)) ν_cell :=
      (continuous_cellSampleVar (continuous_vanishCellEval hf c.1)).aestronglyMeasurable
    rw [← integral_map (measurable_pi_apply c).aemeasurable
      (by rw [hmp_c.map_eq]; exact hism), hmp_c.map_eq]
    exact integral_cellSampleVar_eq_variance hk_pos hl (continuous_vanishCellEval hf c.1)
      (memLp_vanishCellEval hf c.1 hk_pos 2)
  simp_rw [hterm_eq]
  rw [funext (estVanish_apply r k f), variance_const_mul, stratMeasure_def]
  have hsum_fn : (fun η : StratSample s (vanishMargin r) k ↦
      ∑ c : gridFinset s (vanishMargin r) k, vanishCellEval r f c.1 (η c)) =
      ∑ c : gridFinset s (vanishMargin r) k, fun η ↦ vanishCellEval r f c.1 (η c) := by
    ext η; simp
  rw [hsum_fn, ProbabilityTheory.variance_sum_pi
    (μ := fun _ : gridFinset s (vanishMargin r) k ↦ cellUniformMeasure s k)
    (X := fun c ↦ vanishCellEval r f c.1)
    (fun c ↦ memLp_vanishCellEval hf c.1 hk_pos 2)]

/-- **Variance Rate of the Multi-Run Sample Variance Estimator** (`sub:variance`,
`paper.tex:1526-1534`): for fixed $r \ge 1$, $l \ge 2$, and $f \in \mathcal{C}^r_0([0, 1]^s)$,
there exists $C \ge 0$ independent of $k$ such that for all $k \ge 2$ and
$n = r (k + 2 m_r)^s$, $\mathrm{Var}(\widehat{V}) \le C n^{-3 - 4r/s}$. -/
theorem variance_multiRunVarEst_le {s r l : ℕ} (hr : 1 ≤ r) (hl : 2 ≤ l)
    {f : (Fin s → ℝ) → ℝ} (hf : IsVanishingCr r f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 2 ≤ k →
      let n : ℕ := r * (k + 2 * vanishMargin r) ^ s
      variance (multiRunVarEst r k l f) (multiRunMeasure s (vanishMargin r) k l) ≤
        C * (n : ℝ) ^ (-(3 : ℝ) - 4 * (r : ℝ) / (s : ℝ)) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · refine ⟨0, le_rfl, fun k hk ↦ ?_⟩; dsimp only
    have hzero : multiRunVarEst r k l f = 0 := by
      ext ξ; rw [Pi.zero_apply, multiRunVarEst_apply]
      have hconst : ∀ (c : gridFinset 0 (vanishMargin r) k) (u : Fin 0 → ℝ),
          vanishCellEval r f c.1 u = f 0 := fun c u ↦ by
        rw [vanishCellEval_apply]
        have hpt : ∀ j : Fin r, zeroExt f (c.1 + (vanishScale j.1 : ℝ) • u) = f 0 := fun j ↦ by
          rw [Subsingleton.elim (c.1 + (vanishScale j.1 : ℝ) • u) 0,
            zeroExt_of_mem f zero_mem_unitCube]
        simp_rw [hpt, ← Finset.sum_mul, sum_vanishCoeffs_eq_one hr, one_mul]
      simp_rw [hconst]
      have hmean : (l : ℝ)⁻¹ * ∑ _j' : Fin l, f 0 = f 0 := by
        have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hl_ne]
      simp_rw [hmean, sub_self]; norm_num
    rw [hzero, zero_mul, variance_zero]
  · have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    set A : ℝ := (r : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (1 + (r : ℝ))
    have hA_pos : 0 < A := by positivity
    set C : ℝ := 16 * (1 + (r : ℝ)) ^ s * (vanishCellConst s r f) ^ 4 *
      A ^ (3 * (s : ℝ) + 4 * (r : ℝ))
    have hC_nn : 0 ≤ C := by have := vanishCellConst_nonneg s r f; positivity
    refine ⟨C, hC_nn, fun k hk ↦ ?_⟩; dsimp only
    set n : ℕ := r * (k + 2 * vanishMargin r) ^ s
    have hk_pos : 0 < k := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.mul_pos hr (pow_pos (by omega) s)
    have : IsProbabilityMeasure (cellUniformMeasure s k) :=
      isProbabilityMeasure_cellUniformMeasure hk_pos
    have : IsProbabilityMeasure (stratMeasure s (vanishMargin r) k) :=
      isProbabilityMeasure_stratMeasure hk_pos
    let ν_cell : Measure (Fin l → Fin s → ℝ) := Measure.pi fun _ : Fin l ↦ cellUniformMeasure s k
    let μ_swap : Measure (gridFinset s (vanishMargin r) k → Fin l → Fin s → ℝ) :=
      Measure.pi fun _ : gridFinset s (vanishMargin r) k ↦ ν_cell
    let G : (gridFinset s (vanishMargin r) k → Fin l → Fin s → ℝ) → ℝ :=
      fun ζ ↦ (((k : ℝ) ^ s)⁻¹) ^ 2 * ∑ c : gridFinset s (vanishMargin r) k,
        cellSampleVar l (vanishCellResidual r k f c.1) (ζ c)
    have hmp :=
      measurePreserving_multiRunSwapEquiv (s := s) (m := vanishMargin r) (k := k) (l := l) hk_pos
    have hcell_cont : ∀ c : gridFinset s (vanishMargin r) k,
        Continuous (cellSampleVar l (vanishCellResidual r k f c.1)) := fun c ↦ by
      rw [funext (vanishCellResidual_apply r k f c.1)]
      exact continuous_cellSampleVar ((continuous_vanishCellEval hf c.1).sub continuous_const)
    have hG_cont : Continuous G := by dsimp only [G]; fun_prop
    have hcomp_eq : multiRunVarEst r k l f =
        G ∘ (multiRunSwapEquiv s (vanishMargin r) k l) := by
      ext ξ; simp only [Function.comp_apply, multiRunVarEst_apply, G]; congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [funext (vanishCellResidual_apply r k f c.1), cellSampleVar_sub_const]; rfl
    have hvar_eq : variance (multiRunVarEst r k l f) (multiRunMeasure s (vanishMargin r) k l) =
        variance G μ_swap := by
      change variance (multiRunVarEst r k l f) (multiRunMeasure s (vanishMargin r) k l) =
        variance G (Measure.pi fun _ : gridFinset s (vanishMargin r) k ↦
          Measure.pi fun _ : Fin l ↦ cellUniformMeasure s k)
      rw [hcomp_eq, ← hmp.map_eq,
        variance_map (by rw [hmp.map_eq]; exact hG_cont.aemeasurable) hmp.measurable.aemeasurable]
    rw [hvar_eq]; dsimp only [G]; rw [variance_const_mul]
    set B : ℝ := vanishCellConst s r f * ((k : ℝ) ^ r)⁻¹
    have hae_bdd : ∀ c : gridFinset s (vanishMargin r) k,
        ∀ᵐ u ∂ν_cell, cellSampleVar l (vanishCellResidual r k f c.1) u ∈ Icc 0 (8 * B ^ 2) :=
      fun c ↦ by
        have hae_all : ∀ᵐ u ∂ν_cell, ∀ j : Fin l, u j ∈ localCube s k :=
          ae_all_iff.mpr fun j ↦ (measurePreserving_eval (fun _ : Fin l ↦ cellUniformMeasure s k)
            j).quasiMeasurePreserving.ae (ae_mem_localCube_cellUniformMeasure hk_pos)
        filter_upwards [hae_all] with u hu
        have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
        have hl1_pos : (0 : ℝ) < (l : ℝ) - 1 := by linarith
        refine ⟨mul_nonneg (inv_nonneg.mpr hl1_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ?_⟩
        unfold cellSampleVar
        have h_abs_j : ∀ j : Fin l, |vanishCellResidual r k f c.1 (u j)| ≤ B :=
          fun j ↦ abs_vanishCellResidual_le hr (by omega) hf c.1 (hu j)
        have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
        have h_abs_mean :
            |(l : ℝ)⁻¹ * ∑ j' : Fin l, vanishCellResidual r k f c.1 (u j')| ≤ B := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hl_pos)]
          calc
            (l : ℝ)⁻¹ * |∑ j' : Fin l, vanishCellResidual r k f c.1 (u j')|
              ≤ (l : ℝ)⁻¹ * ∑ _j' : Fin l, B :=
                mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun j' _ ↦ h_abs_j j')) (by positivity)
            _ = B := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hl_pos.ne']
        have h_sq_j : ∀ j : Fin l,
            (vanishCellResidual r k f c.1 (u j) -
              (l : ℝ)⁻¹ * ∑ j' : Fin l, vanishCellResidual r k f c.1 (u j')) ^ 2 ≤ 4 * B ^ 2 :=
          fun j ↦ by
            have hsub : |vanishCellResidual r k f c.1 (u j) -
                (l : ℝ)⁻¹ * ∑ j' : Fin l, vanishCellResidual r k f c.1 (u j')| ≤ 2 * B :=
              (abs_sub _ _).trans (by linarith [h_abs_j j, h_abs_mean])
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
            rwa [sq_abs, show (2 * B) ^ 2 = 4 * B ^ 2 by ring] at hsq
        have hratio : ((l : ℝ) - 1)⁻¹ * (l : ℝ) ≤ 2 :=
          (inv_mul_le_iff₀ hl1_pos).mpr (by linarith)
        calc
          ((l : ℝ) - 1)⁻¹ * ∑ j : Fin l,
              (vanishCellResidual r k f c.1 (u j) -
                (l : ℝ)⁻¹ * ∑ j' : Fin l, vanishCellResidual r k f c.1 (u j')) ^ 2
            ≤ ((l : ℝ) - 1)⁻¹ * ∑ _j : Fin l, 4 * B ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ h_sq_j j)
                (inv_nonneg.mpr hl1_pos.le)
          _ = (((l : ℝ) - 1)⁻¹ * (l : ℝ)) * (4 * B ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ 8 * B ^ 2 := by nlinarith [sq_nonneg B]
    have hmem_cell : ∀ c : gridFinset s (vanishMargin r) k,
        MemLp (cellSampleVar l (vanishCellResidual r k f c.1)) 2 ν_cell := fun c ↦ by
      refine MemLp.of_bound (hcell_cont c).aestronglyMeasurable (8 * B ^ 2) ?_
      filter_upwards [hae_bdd c] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg hu.1]; exact hu.2
    have hsum_fn : (fun ζ : gridFinset s (vanishMargin r) k → Fin l → Fin s → ℝ ↦
        ∑ c : gridFinset s (vanishMargin r) k,
          cellSampleVar l (vanishCellResidual r k f c.1) (ζ c)) =
        ∑ c : gridFinset s (vanishMargin r) k,
          fun ζ ↦ cellSampleVar l (vanishCellResidual r k f c.1) (ζ c) := by ext ζ; simp
    rw [hsum_fn, ProbabilityTheory.variance_sum_pi hmem_cell]
    have hvar_cell : ∀ c : gridFinset s (vanishMargin r) k,
        variance (cellSampleVar l (vanishCellResidual r k f c.1)) ν_cell ≤ 16 * B ^ 4 := fun c ↦
      (variance_le_sq_of_bounded (hae_bdd c) (hmem_cell c).aemeasurable).trans_eq (by ring)
    have hk_rpow : ((k : ℝ)⁻¹) ^ (3 * (s : ℝ) + 4 * (r : ℝ)) ≤
        A ^ (3 * (s : ℝ) + 4 * (r : ℝ)) * (n : ℝ) ^ (-(3 : ℝ) - 4 * (r : ℝ) / (s : ℝ)) := by
      calc
        ((k : ℝ)⁻¹) ^ (3 * (s : ℝ) + 4 * (r : ℝ))
          ≤ (A * (n : ℝ) ^ (-(1 : ℝ) / (s : ℝ))) ^ (3 * (s : ℝ) + 4 * (r : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (inv_k_le_rpow_eval_count hs hr hk) (by positivity)
        _ = A ^ (3 * (s : ℝ) + 4 * (r : ℝ)) *
              ((n : ℝ) ^ (-(1 : ℝ) / (s : ℝ))) ^ (3 * (s : ℝ) + 4 * (r : ℝ)) :=
            Real.mul_rpow hA_pos.le (by positivity)
        _ = A ^ (3 * (s : ℝ) + 4 * (r : ℝ)) *
              (n : ℝ) ^ (-(3 : ℝ) - 4 * (r : ℝ) / (s : ℝ)) := by
            rw [← Real.rpow_mul hn_pos.le]; congr 2; field_simp [hs_pos.ne']; ring
    have hk_pow_eq : ((((k : ℝ) ^ s)⁻¹) ^ 2) ^ 2 * ((k : ℝ) ^ s * (((k : ℝ) ^ r)⁻¹) ^ 4) =
        ((k : ℝ)⁻¹) ^ (3 * (s : ℝ) + 4 * (r : ℝ)) := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show (3 * (s : ℝ) + 4 * (r : ℝ)) = ((3 * s + 4 * r : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      simp only [inv_pow]
      rw [show (k : ℝ) ^ (3 * s + 4 * r) = ((k : ℝ) ^ s) ^ 3 * ((k : ℝ) ^ r) ^ 4 by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring]
      field_simp [hk_ne]
    calc
      ((((k : ℝ) ^ s)⁻¹) ^ 2) ^ 2 * ∑ c : gridFinset s (vanishMargin r) k,
          variance (cellSampleVar l (vanishCellResidual r k f c.1)) ν_cell
        ≤ ((((k : ℝ) ^ s)⁻¹) ^ 2) ^ 2 *
            (((1 + (r : ℝ)) ^ s * (k : ℝ) ^ s) * (16 * B ^ 4)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          calc
            ∑ c : gridFinset s (vanishMargin r) k,
                variance (cellSampleVar l (vanishCellResidual r k f c.1)) ν_cell
              ≤ ∑ _c : gridFinset s (vanishMargin r) k, 16 * B ^ 4 :=
                Finset.sum_le_sum fun c _ ↦ hvar_cell c
            _ = ((Fintype.card (gridFinset s (vanishMargin r) k) : ℕ) : ℝ) * (16 * B ^ 4) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ ((1 + (r : ℝ)) ^ s * (k : ℝ) ^ s) * (16 * B ^ 4) :=
                mul_le_mul_of_nonneg_right (padded_grid_card_le hk) (by positivity)
      _ = 16 * (1 + (r : ℝ)) ^ s * (vanishCellConst s r f) ^ 4 *
            ((k : ℝ)⁻¹) ^ (3 * (s : ℝ) + 4 * (r : ℝ)) := by
          rw [← hk_pow_eq]; simp only [B]; ring
      _ ≤ C * (n : ℝ) ^ (-(3 : ℝ) - 4 * (r : ℝ) / (s : ℝ)) := by
          simp only [C]
          have := mul_le_mul_of_nonneg_left hk_rpow
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * (1 + (r : ℝ)) ^ s)
              (pow_nonneg (vanishCellConst_nonneg s r f) 4))
          linarith

end MultiRunVariance

end Papers.arxiv_2210_01554
