module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09080.Defs
public import Papers.arxiv_2210_09080.StirlingBounds

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Multinomial.Poisson

/-!
# Working-Model Likelihood Ratios, Robbins Sandwich Bounds, and Weak Limits

This module formalizes Chapters 3 and 4 of `arXiv:2210.09080v1`: the finite-pool Binomial-to-Poisson
limit (`initial_droplet/hpomu.tex:50–127`), sequential pool depletion (`without_repl.tex:20–22`),
exact likelihood and log-likelihood ratios comparing `hTPMH`, `hPoDM`, and `hNBDM` against `hPoMu`
(`model_comparison/llr.tex:10–165`), the Stirling/Robbins remainder decompositions and two-sided
sandwich bounds (`without_repl.tex:90–269`, `comp_het.tex:80–177`, `dens_het.tex:130–319`) —
including the strictly tighter marginal vs. hierarchical Robbins bounds for `hNBDM` and a
counterexample to the missing `exp` in `eq:hNBDM_fudge_factor` (`dens_het.tex:219`) — and pointwise
PMF convergence of `hTPMH`, `DirMult`/`hPoDM`, and `NB`/`hNBDM` to `Mult`, `Pois`, and `hPoMu`.

## Main declarations

* `tendsto_binomial_pmf_poisson`: Binomial-to-Poisson singleton limit (`hpomu.tex:67–115`).
* `poolRemaining`, `poolRemaining_def`, `poolRemaining_nil`, `poolRemaining_cons`,
  `totalCount_poolRemaining`: sequential pool depletion (`without_repl.tex:20–22`).
* `exact_lr_htpmh`, `exact_log_lr_htpmh`, `exact_log_lr_htpmh_loggamma`, `exact_lr_hpodm`,
  `exact_log_lr_hpodm`, `exact_lr_hnbdm`, `exact_log_lr_hnbdm`: exact LRs/LLRs (`llr.tex:10–165`).
* `robbinsRemMHg`, `mhg_stirling_factorization`, `mhg_lr_fudge_factor`, `htpmh_lr_fudge_factor`,
  `htpmh_log_lr_fudge`, `robbinsRemMHg_bounds`: `MHg`/`hTPMH` Stirling/Robbins theory.
* `robbinsRemDM`, `dm_stirling_factorization`, `dm_lr_fudge_factor`, `hpodm_lr_fudge_factor`,
  `dm_log_lr_fudge`, `robbinsRemDM_bounds`: `DirMult`/`hPoDM` Stirling/Robbins theory.
* `robbinsRemNB`, `nb_stirling_factorization`, `nb_lr_fudge_factor`, `robbinsRemNB_bounds`,
  `robbinsRemHNBDM`, `robbinsRemHNBDM_eq_nb_add_dm`, `robbinsRemHNBDM_eq_sum_nb`,
  `hnbdm_lr_fudge_factor`, `hnbdm_log_lr_fudge`,
  `hnbdm_fudge_factor_unexponentiated_counterexample`,
  `robbinsRemHNBDM_hierarchical_bounds`, `robbinsRemHNBDM_tight_bounds`,
  `robbinsRemHNBDM_marginal_strictly_tighter`: `NB`/`hNBDM` Stirling/Robbins theory.
* `tendsto_hTPMHMeasure_real_singleton_of_depletion`, `tendsto_hTPMHMeasure_real_singleton`,
  `tendsto_dirichletMultinomialMeasure_real_singleton`, `tendsto_hPoDMMeasure_real_singleton`,
  `tendsto_krinsmanNBMeasure_real_singleton`, `tendsto_hNBDMMeasure_real_singleton`: PMF limits.

## Formalization notes

* `initial_droplet/dens_het.tex:219` (`eq:hNBDM_fudge_factor`, `arXiv:2210.09080v1`): the final
  factor omits `Real.exp` on `\mysteryseq[hNBDM]`, whereas `eq:hNBDM_log_fudge` at `:318` treats it
  as exponentiated. At `ι = Unit`, `f = fun _ ↦ 1`, `lam = 1`, `zeta = 1`, `k = 0`,
  `robbinsRemHNBDM = 0` so the un-exponentiated RHS is `0`, while the actual likelihood ratio is
  `Real.exp 1 / 2 > 0` (`hnbdm_fudge_factor_unexponentiated_counterexample`).
-/

public section

namespace Papers.arxiv_2210_09080

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Binomial-to-Poisson Singleton Limit (`initial_droplet/hpomu.tex:50–127`) -/

section BinomialToPoisson

private lemma tendsto_choose_div_pow (n : ℕ) :
    Tendsto (fun K : ℕ ↦ (K.choose n : ℝ) / (K : ℝ) ^ n) atTop (𝓝 (1 / (n.factorial : ℝ))) := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hdesc : Tendsto (fun K : ℕ ↦ ((K.descFactorial n : ℝ) / (K : ℝ) ^ n)) atTop (𝓝 1) := by
    have hprod := tendsto_finsetProd (Finset.range n) fun i _ ↦ by
      simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (i : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    simp only [Finset.prod_const_one] at hprod
    refine hprod.congr' ((eventually_ge_atTop (max 1 n)).mono fun K hK ↦ ?_)
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast le_trans (le_max_left _ _) hK
    have hKn : n ≤ K := le_trans (le_max_right _ _) hK
    have hdesc_prod : (K.descFactorial n : ℝ) = ∏ i ∈ Finset.range n, ((K : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact Finset.prod_congr rfl fun i hi ↦
        Nat.cast_sub (le_trans (le_of_lt (Finset.mem_range.mp hi)) hKn)
    dsimp only; rw [hdesc_prod, show (K : ℝ) ^ n = ∏ _ ∈ Finset.range n, (K : ℝ) by simp,
      ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by field_simp [hK_pos.ne']
  refine (hdesc.div_const (n.factorial : ℝ)).congr'
    ((eventually_ge_atTop (1 : ℕ)).mono fun K _ ↦ ?_)
  have hch : (K.choose n : ℝ) = (K.descFactorial n : ℝ) / (n.factorial : ℝ) := by
    rw [eq_div_iff hfac, mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose K n).symm
  dsimp only; rw [hch]; ring

/-- Law of Small Numbers (Poisson Limit Theorem) on singletons: for any `0 ≤ lam` and `n : ℕ`,
`K.choose n * (lam / K) ^ n * (1 - lam / K) ^ (K - n) → exp (-lam) * lam ^ n / n!` as `K → ∞`
(`initial_droplet/hpomu.tex:67–76, 106–115`). -/
theorem tendsto_binomial_pmf_poisson {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    Tendsto
      (fun K : ℕ ↦ (K.choose n : ℝ) * (lam / (K : ℝ)) ^ n * (1 - lam / (K : ℝ)) ^ (K - n))
      atTop (𝓝 (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ))) := by
  have hinv_base : Tendsto (fun K : ℕ ↦ (1 - lam / (K : ℝ)) ^ n) atTop (𝓝 1) := by
    simpa [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := lam)).div_atTop tendsto_natCast_atTop_atTop)).pow n
  have hpow_sub : Tendsto (fun K : ℕ ↦ (1 - lam / (K : ℝ)) ^ (K - n)) atTop
      (𝓝 (Real.exp (-lam))) := by
    have hq := (Real.tendsto_one_add_div_pow_exp (-lam)).div hinv_base one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ((eventually_ge_atTop (max n (Nat.floor lam + 1))).mono fun K hK ↦ ?_)
    have hKn : n ≤ K := le_trans (le_max_left _ _) hK
    have hKlam : lam < (K : ℝ) := by
      have : (Nat.floor lam : ℝ) + 1 ≤ K := by exact_mod_cast le_trans (le_max_right _ _) hK
      linarith [Nat.lt_floor_add_one lam]
    have hpos : 0 < 1 - lam / (K : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; exact hKlam
    have hKpow : (1 - lam / (K : ℝ)) ^ K =
        (1 - lam / (K : ℝ)) ^ (K - n) * (1 - lam / (K : ℝ)) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hKn]
    dsimp only [Pi.div_apply]
    rw [show 1 + (-lam) / (K : ℝ) = 1 - lam / (K : ℝ) by ring, hKpow,
      mul_div_cancel_right₀ _ (pow_ne_zero n hpos.ne')]
  have hlim := ((tendsto_choose_div_pow n).mul_const (lam ^ n)).mul hpow_sub
  rw [show 1 / (n.factorial : ℝ) * lam ^ n * Real.exp (-lam) =
      Real.exp (-lam) * lam ^ n / (n.factorial : ℝ) by ring] at hlim
  exact hlim.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun K _ ↦ by dsimp only; rw [div_pow]; ring)

end BinomialToPoisson

/-! ### 2. Sequential Pool Depletion and Singleton Mass Helpers -/

section PoolDepletion

variable {ι : Type*}

/-- Remaining per-strain pool counts `K₀ s - ∑ δ < d, draws δ s` after forming `d` prior droplets
(`initial_droplet/without_repl.tex:20–22`, `eq:population_decremented_vector_defn`). -/
def poolRemaining (K₀ : ι → ℕ) (draws : List (ι → ℕ)) (s : ι) : ℕ :=
  K₀ s - (draws.map fun N ↦ N s).sum

theorem poolRemaining_def (K₀ : ι → ℕ) (draws : List (ι → ℕ)) (s : ι) :
    poolRemaining K₀ draws s = K₀ s - (draws.map fun N ↦ N s).sum := (rfl)

@[simp]
theorem poolRemaining_nil (K₀ : ι → ℕ) : poolRemaining K₀ [] = K₀ := by
  ext s; simp [poolRemaining_def]

theorem poolRemaining_cons (K₀ : ι → ℕ) (N : ι → ℕ) (draws : List (ι → ℕ)) (s : ι) :
    poolRemaining K₀ (N :: draws) s = poolRemaining K₀ draws s - N s := by
  simp only [poolRemaining_def, List.map_cons, List.sum_cons, add_comm (N s), Nat.sub_add_eq]

/-- Total remaining cells after sequential depletion equals initial total minus cumulative drawn
counts whenever no strain is overdrawn (`initial_droplet/without_repl.tex:20–22`). -/
theorem totalCount_poolRemaining [Fintype ι] {K₀ : ι → ℕ} {draws : List (ι → ℕ)}
    (hle : ∀ s, (draws.map fun N ↦ N s).sum ≤ K₀ s) :
    totalCount (poolRemaining K₀ draws) = totalCount K₀ - (draws.map totalCount).sum := by
  have hsum_eq : ∀ ds : List (ι → ℕ), ∑ s, (ds.map fun N ↦ N s).sum = (ds.map totalCount).sum := by
    intro ds; induction ds with
    | nil => simp
    | cons N ds ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, totalCount_def]
  have htot : totalCount (poolRemaining K₀ draws) + (draws.map totalCount).sum = totalCount K₀ := by
    rw [← hsum_eq draws, totalCount_def, totalCount_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [poolRemaining_def, Nat.sub_add_cancel (hle s)]
  omega

end PoolDepletion

section SingletonMassHelpers

private lemma prod_rpow_eq_rpow_sum {α : Type*} {p : ℝ} (hp : 0 < p) (s : Finset α) (g : α → ℝ) :
    (∏ i ∈ s, p ^ g i) = p ^ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hp]

private lemma poissonMeasure_Iic_pos (K : ℕ) (lam : ℝ≥0) :
    0 < (poissonMeasure lam).real (Set.Iic K) :=
  lt_of_lt_of_le (by rw [poissonMeasure_real_singleton]; simp [Real.exp_pos])
    (measureReal_mono (Set.singleton_subset_iff.mpr (Nat.zero_le K)))

private lemma truncatedPoissonMeasure_real_singleton (K : ℕ) (lam : ℝ≥0) {n : ℕ} (hn : n ≤ K) :
    (truncatedPoissonMeasure K lam).real {n} =
      ((poissonMeasure lam).real (Set.Iic K))⁻¹ *
        (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)) := by
  rw [truncatedPoissonMeasure_def,
    cond_real_of_subset (measurableSet_singleton n) (Set.singleton_subset_iff.mpr hn),
    poissonMeasure_real_singleton, div_eq_inv_mul]

private lemma hierarchical_real_singleton {ι : Type*} [Fintype ι] (μ : Measure ℕ)
    (κ : ℕ → Measure (ι → ℕ)) (hκ_prob : ∀ n, IsProbabilityMeasure (κ n))
    (hκ_supp : ∀ n, κ n {k | totalCount k = n} = 1) (k : ι → ℕ) :
    (hierarchicalCountMeasure μ κ).real {k} =
      μ.real {totalCount k} * (κ (totalCount k)).real {k} := by
  rw [hierarchicalCountMeasure_def, measureReal_def,
    Measure.bind_apply (measurableSet_singleton k) (Measurable.of_discrete).aemeasurable,
    lintegral_countable', tsum_eq_single (totalCount k) fun n hn ↦ by
      have _ : IsProbabilityMeasure (κ n) := hκ_prob n
      have hk0 : κ n {k} = 0 := measure_mono_null
        (Set.singleton_subset_iff.mpr fun h ↦ hn (Eq.symm h))
        (by rw [prob_compl_eq_zero_iff (.of_discrete), hκ_supp n])
      simp [hk0], ENNReal.toReal_mul, mul_comm]; rfl

private lemma hPoMuMeasure_real_singleton_aux {ι : Type*} [Fintype ι] (lam : ℝ≥0)
    (f : StdSimplex ℝ≥0 ι) (k : ι → ℕ) :
    (hPoMuMeasure lam f).real {k} =
      (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ totalCount k / ((totalCount k).factorial : ℝ)) *
        (((totalCount k).factorial : ℝ) / (∏ s, ((k s).factorial : ℝ)) *
          ∏ s, (f.weights s : ℝ) ^ k s) := by
  rw [hPoMuMeasure_def,
    hierarchical_real_singleton (poissonMeasure lam) (fun n ↦ multinomialMeasure n f)
      (fun n ↦ isProbabilityMeasure_multinomialMeasure n f)
      (fun n ↦ by simpa only [totalCount_def] using multinomialMeasure_sum_eq n f) k,
    poissonMeasure_real_singleton, multinomialMeasure_real_singleton,
    ite_eq_left (totalCount_def k).symm]

private lemma hPoMuMeasure_real_singleton_prod_aux {ι : Type*} [Fintype ι] (lam : ℝ≥0)
    (f : StdSimplex ℝ≥0 ι) (k : ι → ℕ) :
    (hPoMuMeasure lam f).real {k} =
      ∏ s, (Real.exp (-((lam : ℝ) * (f.weights s : ℝ))) *
        ((lam : ℝ) * (f.weights s : ℝ)) ^ k s / ((k s).factorial : ℝ)) := by
  rw [hPoMuMeasure_def, hierarchicalCountMeasure_def, bind_poissonMeasure_multinomialMeasure,
    measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun s _ ↦ by
    simpa only [← measureReal_def, NNReal.coe_mul] using
      poissonMeasure_real_singleton (lam * f.weights s) (k s)

private lemma nat_choose_eq_factorial_div {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℝ) = (a.factorial : ℝ) / (((b.factorial : ℝ) * ((a - b).factorial : ℝ))) := by
  rw [eq_div_iff (by positivity), ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private lemma mhg_real_singleton_factorial {ι : Type*} [Fintype ι] {K k : ι → ℕ}
    (hk : ∀ s, k s ≤ K s) :
    (multivariateHypergeometricMeasure K (totalCount k)).real {k} =
      (((totalCount K - totalCount k).factorial : ℝ) / ((totalCount K).factorial : ℝ)) *
        (∏ s, ((K s).factorial : ℝ) / (((K s - k s).factorial : ℝ))) *
        (((totalCount k).factorial : ℝ) / (∏ s, ((k s).factorial : ℝ))) := by
  have htot : totalCount k ≤ totalCount K := by
    rw [totalCount_def, totalCount_def]; exact Finset.sum_le_sum fun s _ ↦ hk s
  rw [multivariateHypergeometricMeasure_real_singleton, ite_eq_left (totalCount_def k).symm,
    ← totalCount_def K, nat_choose_eq_factorial_div htot,
    Finset.prod_congr rfl fun s _ ↦ nat_choose_eq_factorial_div (hk s)]
  simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  field_simp [(by positivity : ((totalCount K).factorial : ℝ) ≠ 0),
    (by positivity : ((totalCount k).factorial : ℝ) ≠ 0),
    (by positivity : ((totalCount K - totalCount k).factorial : ℝ) ≠ 0),
    (by positivity : (∏ s, ((k s).factorial : ℝ)) ≠ 0),
    (by positivity : (∏ s, ((K s - k s).factorial : ℝ)) ≠ 0)]

private lemma hTPMHMeasure_real_singleton_aux {ι : Type*} [Fintype ι] (K k : ι → ℕ) (lam : ℝ≥0) :
    (hTPMHMeasure K lam).real {k} =
      (truncatedPoissonMeasure (totalCount K) lam).real {totalCount k} *
        (multivariateHypergeometricMeasure K (totalCount k)).real {k} := by
  rw [hTPMHMeasure_def, hierarchicalCountMeasure_def, measureReal_def,
    Measure.bind_apply (measurableSet_singleton k) (Measurable.of_discrete).aemeasurable,
    lintegral_countable', tsum_eq_single (totalCount k) fun n hn ↦ by
      rw [multivariateHypergeometricMeasure_singleton, ← totalCount_def, ite_eq_right hn.symm,
        zero_mul], ENNReal.toReal_mul, mul_comm]; rfl

private lemma dirichletMultinomialMeasure_totalCount_eq_one_aux {ι : Type*} [Fintype ι]
    [Nonempty ι] {a : ι → ℝ} (ha : ∀ s, 0 < a s) (n : ℕ) :
    dirichletMultinomialMeasure n a {k | totalCount k = n} = 1 := by
  classical
  have _ := isProbabilityMeasure_dirichletMultinomialMeasure ha n
  rw [← prob_compl_eq_zero_iff (.of_discrete), dirichletMultinomialMeasure_eq_sum_dirac ha n,
    _root_.sum_apply]
  exact Finset.sum_eq_zero fun k hk ↦ by
    simp [show totalCount k = n by rw [totalCount_def]; exact (Finset.mem_piAntidiag.mp hk).1]

private lemma hPoDMMeasure_real_singleton_aux {ι : Type*} [Fintype ι] [Nonempty ι]
    {zetaC : ℝ} {f : ι → ℝ} (hzetaC : 0 < zetaC) (hf_pos : ∀ s, 0 < f s)
    (hf_sum : ∑ s, f s = 1) (lam : ℝ≥0) (k : ι → ℕ) :
    (hPoDMMeasure zetaC lam f).real {k} =
      (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ totalCount k / ((totalCount k).factorial : ℝ)) *
        (((totalCount k).factorial : ℝ) / (∏ s, ((k s).factorial : ℝ)) *
          (Real.Gamma (zetaC * (Fintype.card ι : ℝ)) /
            Real.Gamma (zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ)) *
            ∏ s, Real.Gamma (zetaC * (Fintype.card ι : ℝ) * f s + (k s : ℝ)) /
              Real.Gamma (zetaC * (Fintype.card ι : ℝ) * f s))) := by
  have ha (s : ι) : 0 < zetaC * (Fintype.card ι : ℝ) * f s :=
    mul_pos (mul_pos hzetaC (Nat.cast_pos.mpr Fintype.card_pos)) (hf_pos s)
  have hsum_a : ∑ s, zetaC * (Fintype.card ι : ℝ) * f s = zetaC * (Fintype.card ι : ℝ) := by
    rw [← Finset.mul_sum, hf_sum, mul_one]
  rw [hPoDMMeasure_def, hierarchical_real_singleton (poissonMeasure lam) _
      (fun n ↦ isProbabilityMeasure_dirichletMultinomialMeasure ha n)
      (fun n ↦ dirichletMultinomialMeasure_totalCount_eq_one_aux ha n) k,
    poissonMeasure_real_singleton, dirichletMultinomialMeasure_real_singleton ha (totalCount k) k,
    ite_eq_left (totalCount_def k).symm, hsum_a]

private lemma krinsmanNBMeasure_real_singleton_aux {r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (n : ℕ) :
    (krinsmanNBMeasure r lam).real {n} =
      Real.Gamma (r + (n : ℝ)) / Real.Gamma r *
        (r ^ r / (r + lam) ^ (r + (n : ℝ))) * (lam ^ n / (n.factorial : ℝ)) := by
  have hden : 0 < r + lam := by linarith
  have h1mp : 1 - r / (r + lam) = lam / (r + lam) := by field_simp [hden.ne']; ring
  rw [krinsmanNBMeasure_def, negativeBinomialMeasure_real_singleton hr.le (div_pos hr hden)
      ((div_le_one hden).mpr (by linarith)),
    negativeBinomialWeightReal_eq_gamma hr.ne' n, h1mp, add_comm (n : ℝ) r, Real.rpow_eq_pow,
    Real.div_rpow hr.le hden.le r, div_pow, ← Real.rpow_natCast (r + lam) n,
    Real.rpow_add hden r (n : ℝ)]; ring

private lemma hNBDMMeasure_real_singleton_prod_aux {ι : Type*} [Fintype ι] [Nonempty ι]
    {zeta lam : ℝ} {f : ι → ℝ} (hzeta : 0 < zeta) (hlam : 0 ≤ lam)
    (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) (k : ι → ℕ) :
    (hNBDMMeasure zeta lam f).real {k} =
      ∏ s, (Real.Gamma (zeta * (Fintype.card ι : ℝ) * f s + (k s : ℝ)) /
          Real.Gamma (zeta * (Fintype.card ι : ℝ) * f s) *
          ((zeta * (Fintype.card ι : ℝ) * f s) ^ (zeta * (Fintype.card ι : ℝ) * f s) /
            (zeta * (Fintype.card ι : ℝ) * f s + f s * lam) ^
              (zeta * (Fintype.card ι : ℝ) * f s + (k s : ℝ))) *
          ((f s * lam) ^ k s / ((k s).factorial : ℝ))) := by
  set S : ℝ := (Fintype.card ι : ℝ)
  have hzetaS : 0 < zeta * S := mul_pos hzeta (Nat.cast_pos.mpr Fintype.card_pos)
  have hden : 0 < zeta * S + lam := by linarith
  have ha (s : ι) : 0 < zeta * S * f s := mul_pos hzetaS (hf_pos s)
  have hsum_a : ∑ s, zeta * S * f s = zeta * S := by rw [← Finset.mul_sum, hf_sum, mul_one]
  rw [hNBDMMeasure_def, ghNBDMMeasure_def, hierarchical_real_singleton _ _
      (fun n ↦ isProbabilityMeasure_dirichletMultinomialMeasure ha n)
      (fun n ↦ dirichletMultinomialMeasure_totalCount_eq_one_aux ha n) k,
    krinsmanNBMeasure_real_singleton_aux hzetaS hlam (totalCount k),
    dirichletMultinomialMeasure_real_singleton ha (totalCount k) k,
    ite_eq_left (totalCount_def k).symm, hsum_a]
  have hterm (s : ι) : (zeta * S * f s) ^ (zeta * S * f s) /
        (zeta * S * f s + f s * lam) ^ (zeta * S * f s + (k s : ℝ)) *
        ((f s * lam) ^ k s / ((k s).factorial : ℝ)) =
      (zeta * S / (zeta * S + lam)) ^ (zeta * S * f s) *
        (lam / (zeta * S + lam)) ^ k s / ((k s).factorial : ℝ) := by
    have hfs := hf_pos s
    rw [show zeta * S * f s + f s * lam = f s * (zeta * S + lam) by ring,
      Real.rpow_add (mul_pos hfs hden), Real.rpow_natCast, Real.mul_rpow hfs.le hden.le, mul_pow,
      mul_pow (f s) lam, show zeta * S * f s = f s * (zeta * S) by ring,
      Real.mul_rpow hfs.le hzetaS.le, Real.div_rpow hzetaS.le hden.le, div_pow]
    field_simp [(Real.rpow_pos_of_pos hfs _).ne', pow_ne_zero _ hfs.ne',
      (Real.rpow_pos_of_pos hden _).ne', pow_ne_zero _ hden.ne',
      (by positivity : ((k s).factorial : ℝ) ≠ 0)]
  have hrhs_rew : (∏ s, (Real.Gamma (zeta * S * f s + (k s : ℝ)) / Real.Gamma (zeta * S * f s) *
          ((zeta * S * f s) ^ (zeta * S * f s) /
            (zeta * S * f s + f s * lam) ^ (zeta * S * f s + (k s : ℝ))) *
          ((f s * lam) ^ k s / ((k s).factorial : ℝ)))) =
      (∏ s, Real.Gamma (zeta * S * f s + (k s : ℝ)) / Real.Gamma (zeta * S * f s)) *
        ((zeta * S / (zeta * S + lam)) ^ (zeta * S) *
          (lam / (zeta * S + lam)) ^ totalCount k / (∏ s, ((k s).factorial : ℝ))) := by
    rw [Finset.prod_congr rfl fun s _ ↦ by rw [mul_assoc, hterm s], Finset.prod_mul_distrib]
    congr 1; rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,
      prod_rpow_eq_rpow_sum (div_pos hzetaS hden) Finset.univ (fun s ↦ zeta * S * f s),
      hsum_a, Finset.prod_pow_eq_pow_sum, ← totalCount_def]
  rw [hrhs_rew, Real.div_rpow hzetaS.le hden.le, div_pow, Real.rpow_add hden, Real.rpow_natCast]
  field_simp [(Real.Gamma_pos_of_pos hzetaS).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < zeta * S + (totalCount k : ℝ))).ne',
    (by positivity : ((totalCount k).factorial : ℝ) ≠ 0),
    (by positivity : (∏ s, ((k s).factorial : ℝ)) ≠ 0),
    (Real.rpow_pos_of_pos hden _).ne', pow_ne_zero _ hden.ne']

end SingletonMassHelpers

/-! ### 3. Exact Likelihood Ratios and Log-Likelihood Ratios (`model_comparison/llr.tex`) -/

section ExactLikelihoodRatios

variable {ι : Type*} [Fintype ι]

private lemma log_mul_mul_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (a * b * c⁻¹) = Real.log a + Real.log b - Real.log c := by
  rw [Real.log_mul (mul_pos ha hb).ne' (inv_pos.mpr hc).ne', Real.log_mul ha.ne' hb.ne',
    Real.log_inv, sub_eq_add_neg]

private lemma log_prod_pow {f : ι → ℝ} (hf : ∀ s, 0 < f s) (k : ι → ℕ) :
    Real.log (∏ s, (f s) ^ k s) = ∑ s, (k s : ℝ) * Real.log (f s) := by
  rw [Real.log_prod fun s _ ↦ (pow_pos (hf s) _).ne']
  exact Finset.sum_congr rfl fun s _ ↦ Real.log_pow (f s) (k s)

private lemma log_prod_div {g h : ι → ℝ} (hg : ∀ s, 0 < g s) (hh : ∀ s, 0 < h s) :
    Real.log (∏ s, g s / h s) = ∑ s, (Real.log (g s) - Real.log (h s)) := by
  rw [Real.log_prod fun s _ ↦ (div_pos (hg s) (hh s)).ne']
  exact Finset.sum_congr rfl fun s _ ↦ Real.log_div (hg s).ne' (hh s).ne'

/-- Exact likelihood ratio of `hTPMH` with respect to `hPoMu`
(`model_comparison/llr.tex:10–24`, `eq:exact_lr_htpmh`). -/
theorem exact_lr_htpmh {K k : ι → ℕ} {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hlam : 0 < lam) (hf : ∀ s, 0 < f.weights s) (hk : ∀ s, k s ≤ K s) :
    (hTPMHMeasure K lam).real {k} / (hPoMuMeasure lam f).real {k} =
      ((poissonMeasure lam).real (Set.Iic (totalCount K)))⁻¹ *
        (((totalCount K - totalCount k).factorial : ℝ) / ((totalCount K).factorial : ℝ)) *
        (∏ s, ((K s).factorial : ℝ) / (((K s - k s).factorial : ℝ))) *
        (∏ s, (f.weights s : ℝ) ^ k s)⁻¹ := by
  have htot : totalCount k ≤ totalCount K := by
    rw [totalCount_def, totalCount_def]; exact Finset.sum_le_sum fun s _ ↦ hk s
  rw [hTPMHMeasure_real_singleton_aux K k lam, mhg_real_singleton_factorial hk,
    truncatedPoissonMeasure_real_singleton (totalCount K) lam htot,
    hPoMuMeasure_real_singleton_aux lam f k]
  have hlam' : (0 : ℝ) < lam := hlam
  field_simp [(by positivity :
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ totalCount k / ((totalCount k).factorial : ℝ) ≠ 0),
    (by positivity : ((totalCount k).factorial : ℝ) / (∏ s, ((k s).factorial : ℝ)) ≠ 0),
    (Finset.prod_ne_zero_iff.mpr fun s _ ↦ pow_ne_zero _ (NNReal.coe_pos.mpr (hf s)).ne')]

/-- Exact log-likelihood ratio of `hTPMH` with respect to `hPoMu` in factorial form
(`model_comparison/llr.tex:27–46`, `eq:exact_log_lr_htpmh`). -/
theorem exact_log_lr_htpmh {K k : ι → ℕ} {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hlam : 0 < lam) (hf : ∀ s, 0 < f.weights s) (hk : ∀ s, k s ≤ K s) :
    Real.log ((hTPMHMeasure K lam).real {k} / (hPoMuMeasure lam f).real {k}) =
      -Real.log ((poissonMeasure lam).real (Set.Iic (totalCount K))) +
        Real.log ((totalCount K - totalCount k).factorial : ℝ) -
        Real.log ((totalCount K).factorial : ℝ) +
        (∑ s, (Real.log ((K s).factorial : ℝ) - Real.log ((K s - k s).factorial : ℝ))) -
        ∑ s, (k s : ℝ) * Real.log (f.weights s : ℝ) := by
  rw [exact_lr_htpmh hlam hf hk]
  have hp := inv_pos.mpr (poissonMeasure_Iic_pos (totalCount K) lam)
  have ha : 0 < ((totalCount K - totalCount k).factorial : ℝ) / ((totalCount K).factorial : ℝ) :=
    by positivity
  rw [log_mul_mul_inv (mul_pos hp ha) (Finset.prod_pos fun s _ ↦ by positivity)
      (Finset.prod_pos fun s _ ↦ pow_pos (NNReal.coe_pos.mpr (hf s)) _),
    Real.log_mul hp.ne' ha.ne', Real.log_inv, Real.log_div (by positivity) (by positivity),
    log_prod_div (fun s ↦ by positivity) (fun s ↦ by positivity),
    log_prod_pow (fun s ↦ NNReal.coe_pos.mpr (hf s)) k]; ring

/-- Exact log-likelihood ratio of `hTPMH` with respect to `hPoMu` in log-Gamma form
(`model_comparison/llr.tex:49–68`, `eq:exact_log_lr_htpmh_loggamma`). -/
theorem exact_log_lr_htpmh_loggamma {K k : ι → ℕ} {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hlam : 0 < lam) (hf : ∀ s, 0 < f.weights s) (hk : ∀ s, k s ≤ K s) :
    Real.log ((hTPMHMeasure K lam).real {k} / (hPoMuMeasure lam f).real {k}) =
      -Real.log ((poissonMeasure lam).real (Set.Iic (totalCount K))) +
        Real.log (Real.Gamma (((totalCount K - totalCount k : ℕ) : ℝ) + 1)) -
        Real.log (Real.Gamma ((totalCount K : ℝ) + 1)) +
        (∑ s, (Real.log (Real.Gamma ((K s : ℝ) + 1)) -
          Real.log (Real.Gamma (((K s - k s : ℕ) : ℝ) + 1)))) -
        ∑ s, (k s : ℝ) * Real.log (f.weights s : ℝ) := by
  simpa only [Real.Gamma_nat_eq_factorial] using exact_log_lr_htpmh hlam hf hk

/-- Exact likelihood ratio of `hPoDM` with respect to `hPoMu`
(`model_comparison/llr.tex:78–94`, `eq:exact_lr_hpodm`). -/
theorem exact_lr_hpodm [Nonempty ι] {zetaC : ℝ} {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hzetaC : 0 < zetaC) (hlam : 0 < lam) (hf : ∀ s, 0 < f.weights s) (k : ι → ℕ) :
    (hPoDMMeasure zetaC lam (fun s ↦ (f.weights s : ℝ))).real {k} /
        (hPoMuMeasure lam f).real {k} =
      (Real.Gamma (zetaC * (Fintype.card ι : ℝ)) /
        Real.Gamma (zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ))) *
      (∏ s, Real.Gamma (zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ) + (k s : ℝ)) /
        Real.Gamma (zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ))) *
      (∏ s, (f.weights s : ℝ) ^ k s)⁻¹ := by
  have hf_pos : ∀ s, 0 < (f.weights s : ℝ) := fun s ↦ NNReal.coe_pos.mpr (hf s)
  have hf_sum : ∑ s, (f.weights s : ℝ) = 1 := by exact_mod_cast f.sum_coe_weights
  rw [hPoDMMeasure_real_singleton_aux hzetaC hf_pos hf_sum lam k,
    hPoMuMeasure_real_singleton_aux lam f k]
  have hlam' : (0 : ℝ) < lam := hlam
  field_simp [(by positivity :
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ totalCount k / ((totalCount k).factorial : ℝ) ≠ 0),
    (by positivity : ((totalCount k).factorial : ℝ) / (∏ s, ((k s).factorial : ℝ)) ≠ 0),
    (Finset.prod_ne_zero_iff.mpr fun s _ ↦ pow_ne_zero _ (hf_pos s).ne')]

/-- Exact log-likelihood ratio of `hPoDM` with respect to `hPoMu`
(`model_comparison/llr.tex:97–113`, `eq:exact_log_lr_hpodm`). -/
theorem exact_log_lr_hpodm [Nonempty ι] {zetaC : ℝ} {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hzetaC : 0 < zetaC) (hlam : 0 < lam) (hf : ∀ s, 0 < f.weights s) (k : ι → ℕ) :
    Real.log ((hPoDMMeasure zetaC lam (fun s ↦ (f.weights s : ℝ))).real {k} /
        (hPoMuMeasure lam f).real {k}) =
      Real.log (Real.Gamma (zetaC * (Fintype.card ι : ℝ))) -
        Real.log (Real.Gamma (zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ))) +
        (∑ s, (Real.log (Real.Gamma (zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ) +
            (k s : ℝ))) -
          Real.log (Real.Gamma (zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ))))) -
        ∑ s, (k s : ℝ) * Real.log (f.weights s : ℝ) := by
  rw [exact_lr_hpodm hzetaC hlam hf k]
  have hzetaS := mul_pos hzetaC (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card ι : ℝ))
  have hf_pos (s : ι) : 0 < (f.weights s : ℝ) := NNReal.coe_pos.mpr (hf s)
  have hg1 := Real.Gamma_pos_of_pos hzetaS
  have hg2 := Real.Gamma_pos_of_pos (by positivity : 0 < zetaC * (Fintype.card ι : ℝ) +
    (totalCount k : ℝ))
  have hgs (s : ι) := Real.Gamma_pos_of_pos (mul_pos hzetaS (hf_pos s))
  have hgsk (s : ι) := Real.Gamma_pos_of_pos
    (add_pos_of_pos_of_nonneg (mul_pos hzetaS (hf_pos s)) (Nat.cast_nonneg (k s)))
  rw [log_mul_mul_inv (div_pos hg1 hg2) (Finset.prod_pos fun s _ ↦ div_pos (hgsk s) (hgs s))
      (Finset.prod_pos fun s _ ↦ pow_pos (hf_pos s) _),
    Real.log_div hg1.ne' hg2.ne', log_prod_div hgsk hgs, log_prod_pow hf_pos k]

/-- Exact likelihood ratio of `hNBDM` with respect to `hPoMu`
(`model_comparison/llr.tex:121–141`, `eq:exact_lr_hnbdm`). -/
theorem exact_lr_hnbdm [Nonempty ι] {zeta : ℝ} {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hzeta : 0 < zeta) (hlam : 0 < lam) (hf : ∀ s, 0 < f.weights s) (k : ι → ℕ) :
    (hNBDMMeasure zeta (lam : ℝ) (fun s ↦ (f.weights s : ℝ))).real {k} /
        (hPoMuMeasure lam f).real {k} =
      (∏ s, (Real.Gamma (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ) + (k s : ℝ)) /
          Real.Gamma (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ)) *
          ((zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ)) ^
            (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ)) /
            (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ) +
              (f.weights s : ℝ) * (lam : ℝ)) ^
              (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ) + (k s : ℝ))))) *
        (∏ s, Real.exp (-((f.weights s : ℝ) * (lam : ℝ))))⁻¹ := by
  have hf_pos : ∀ s, 0 < (f.weights s : ℝ) := fun s ↦ NNReal.coe_pos.mpr (hf s)
  have hf_sum : ∑ s, (f.weights s : ℝ) = 1 := by exact_mod_cast f.sum_coe_weights
  have hlam' : (0 : ℝ) < lam := hlam
  rw [hNBDMMeasure_real_singleton_prod_aux hzeta hlam'.le hf_pos hf_sum k,
    hPoMuMeasure_real_singleton_prod_aux lam f k, ← Finset.prod_div_distrib,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [mul_comm (lam : ℝ) (f.weights s : ℝ)]
  field_simp [(mul_pos (hf_pos s) hlam').ne', (by positivity : ((k s).factorial : ℝ) ≠ 0),
    Real.exp_ne_zero _]

/-- Exact log-likelihood ratio of `hNBDM` with respect to `hPoMu`
(`model_comparison/llr.tex:144–163`, `eq:exact_log_lr_hnbdm`). -/
theorem exact_log_lr_hnbdm [Nonempty ι] {zeta : ℝ} {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hzeta : 0 < zeta) (hlam : 0 < lam) (hf : ∀ s, 0 < f.weights s) (k : ι → ℕ) :
    Real.log ((hNBDMMeasure zeta (lam : ℝ) (fun s ↦ (f.weights s : ℝ))).real {k} /
        (hPoMuMeasure lam f).real {k}) =
      (∑ s, (Real.log (Real.Gamma (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ) + (k s : ℝ))) -
          Real.log (Real.Gamma (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ))) +
          (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ)) *
            Real.log (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ)) -
          (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ) + (k s : ℝ)) *
            Real.log (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ) +
              (f.weights s : ℝ) * (lam : ℝ)))) +
        ∑ s, (f.weights s : ℝ) * (lam : ℝ) := by
  rw [exact_lr_hnbdm hzeta hlam hf k]
  let α : ι → ℝ := fun s ↦ zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ)
  have hf_pos : ∀ s, 0 < (f.weights s : ℝ) := fun s ↦ NNReal.coe_pos.mpr (hf s)
  have ha (s : ι) : 0 < α s :=
    mul_pos (mul_pos hzeta (Nat.cast_pos.mpr Fintype.card_pos)) (hf_pos s)
  have hden (s : ι) : 0 < α s + (f.weights s : ℝ) * (lam : ℝ) :=
    add_pos (ha s) (mul_pos (hf_pos s) hlam)
  have hg1 (s : ι) := Real.Gamma_pos_of_pos (by have := ha s; positivity : 0 < α s + (k s : ℝ))
  have hg2 (s : ι) := Real.Gamma_pos_of_pos (ha s)
  have hp1 (s : ι) := Real.rpow_pos_of_pos (ha s) (α s)
  have hp2 (s : ι) := Real.rpow_pos_of_pos (hden s) (α s + (k s : ℝ))
  have htp (s : ι) := mul_pos (div_pos (hg1 s) (hg2 s)) (div_pos (hp1 s) (hp2 s))
  rw [Real.log_mul (Finset.prod_pos fun s _ ↦ htp s).ne'
      (inv_pos.mpr (Finset.prod_pos fun s _ ↦ Real.exp_pos _)).ne',
    Real.log_inv, Real.log_prod fun s _ ↦ (htp s).ne', Real.log_prod fun s _ ↦ Real.exp_ne_zero _]
  simp only [Real.log_exp, Finset.sum_neg_distrib, neg_neg]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Real.log_mul (div_pos (hg1 s) (hg2 s)).ne' (div_pos (hp1 s) (hp2 s)).ne',
      Real.log_div (hg1 s).ne' (hg2 s).ne', Real.log_div (hp1 s).ne' (hp2 s).ne',
      Real.log_rpow (ha s), Real.log_rpow (hden s)]; ring

end ExactLikelihoodRatios

/-! ### 4. Stirling / Robbins Decompositions and Sandwich Bounds -/

private lemma mul_four_rearrange (e1 e2 a1 a2 p1 p2 q1 q2 : ℝ) :
    (e1 * a1 * p1 * q1) * (e2 * a2 * p2 * q2) = (e1 * e2) * (a1 * a2) * p1 * p2 * (q1 * q2) := by
  ring

private lemma log_rpow_div_eq_fudge {x y c : ℝ} (hx : 0 < x) (hxy : 0 < x + y) :
    Real.log (((x + y) / x) ^ (x + c)) = fudgeFunction x y c := by
  rw [Real.log_rpow (div_pos hxy hx), Real.log_div hxy.ne' hx.ne', fudgeFunction_def]

private lemma log_rpow_div_neg_eq_fudge {x y c : ℝ} (hx : 0 < x) (hxy : 0 < x + y) :
    Real.log ((x / (x + y)) ^ (x + c)) = -fudgeFunction x y c := by
  rw [Real.log_rpow (div_pos hx hxy), Real.log_div hx.ne' hxy.ne', fudgeFunction_def]; ring

private lemma totalAbundance_add_natCast {ι : Type*} [Fintype ι] (α : ι → ℝ) (k : ι → ℕ) :
    totalAbundance (fun s ↦ α s + (k s : ℝ)) = totalAbundance α + (totalCount k : ℝ) := by
  rw [totalAbundance_def, totalAbundance_def, totalCount_def, Finset.sum_add_distrib, Nat.cast_sum]

section MHgRobbins

variable {ι : Type*} [Fintype ι]

/-- Multivariate-hypergeometric Robbins remainder `R_{MHg}(k, K)` defined as the combined
factorial Robbins-remainder sum (`initial_droplet/without_repl.tex:107, 142–146`, `eq:MHg_stirling`,
`eq:MHg_Robbins`). -/
def robbinsRemMHg (k K : ι → ℕ) : ℝ :=
  (Real.robbinsRem (totalCount K - totalCount k) - Real.robbinsRem (totalCount K)) +
    ∑ s, (Real.robbinsRem (K s) - Real.robbinsRem (K s - k s))

theorem robbinsRemMHg_def (k K : ι → ℕ) :
    robbinsRemMHg k K =
      (Real.robbinsRem (totalCount K - totalCount k) - Real.robbinsRem (totalCount K)) +
        ∑ s, (Real.robbinsRem (K s) - Real.robbinsRem (K s - k s)) := (rfl)

private lemma factorial_ratio_sub_eq {a b : ℕ} (hb : b < a) :
    ((a - b).factorial : ℝ) / (a.factorial : ℝ) =
      Real.exp (Real.robbinsRem (a - b) - Real.robbinsRem a) * Real.exp (b : ℝ) *
        (((a : ℝ) - (b : ℝ)) / (a : ℝ)) ^ ((a : ℝ) - (b : ℝ) + 1 / 2) *
        (a : ℝ) ^ (-(b : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 1 ≤ a)
  have hab_pos : (0 : ℝ) < (a : ℝ) - (b : ℝ) := sub_pos.mpr (by exact_mod_cast hb)
  have hlog := log_factorial_ratio_eq_robbinsRem_sub (by omega : 1 ≤ a) (by omega : 1 ≤ a - b)
  rw [Nat.cast_sub hb.le, show -((a : ℝ) - (b : ℝ) - (a : ℝ)) = (b : ℝ) by ring,
    show (a : ℝ) - (b : ℝ) - (a : ℝ) = -(b : ℝ) by ring] at hlog
  have hden := mul_pos (mul_pos (Real.exp_pos (b : ℝ))
    (Real.rpow_pos_of_pos (div_pos hab_pos ha_pos) ((a : ℝ) - (b : ℝ) + 1 / 2)))
    (Real.rpow_pos_of_pos ha_pos (-(b : ℝ)))
  have hid := congrArg Real.exp hlog
  rw [Real.exp_log (div_pos (by positivity) hden), div_eq_iff hden.ne'] at hid
  rw [hid]; ring

private lemma factorial_ratio_asc_eq {a b : ℕ} (hb : b < a) :
    (a.factorial : ℝ) / ((a - b).factorial : ℝ) =
      Real.exp (Real.robbinsRem a - Real.robbinsRem (a - b)) * Real.exp (-(b : ℝ)) *
        ((a : ℝ) / ((a : ℝ) - (b : ℝ))) ^ ((a : ℝ) - (b : ℝ) + 1 / 2) * (a : ℝ) ^ b := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 1 ≤ a)
  have hab_pos : (0 : ℝ) < (a : ℝ) - (b : ℝ) := sub_pos.mpr (by exact_mod_cast hb)
  have hinv := congrArg Inv.inv (factorial_ratio_sub_eq hb)
  rw [inv_div] at hinv
  rw [hinv, mul_inv_rev, mul_inv_rev, mul_inv_rev, ← Real.exp_neg, ← Real.exp_neg, neg_sub,
    ← Real.inv_rpow (div_pos hab_pos ha_pos).le, inv_div, ← Real.rpow_neg ha_pos.le, neg_neg,
    Real.rpow_natCast]; ring

/-- Exact Stirling factorization of the multivariate-hypergeometric factorial ratio when every
strain leaves at least one remaining cell `k s < K s` (`initial_droplet/without_repl.tex:100–138`,
`eq:MHg_stirling`). -/
theorem mhg_stirling_factorization [Nonempty ι] {K k : ι → ℕ} {f : ι → ℝ}
    (hk : ∀ s, k s < K s) (hf : ∀ s, 0 < f s) :
    (((totalCount K - totalCount k).factorial : ℝ) / ((totalCount K).factorial : ℝ)) *
        (∏ s, ((K s).factorial : ℝ) / (((K s - k s).factorial : ℝ))) =
      Real.exp (robbinsRemMHg k K) *
        ((((totalCount K : ℝ) - (totalCount k : ℝ)) / (totalCount K : ℝ)) ^
          ((totalCount K : ℝ) - (totalCount k : ℝ) + 1 / 2)) *
        (∏ s, (((K s : ℝ) / ((K s : ℝ) - (k s : ℝ))) ^
          ((K s : ℝ) - (k s : ℝ) + 1 / 2))) *
        (∏ s, ((K s : ℝ) / (f s * (totalCount K : ℝ))) ^ k s) *
        (∏ s, (f s) ^ k s) := by
  have htot_lt : totalCount k < totalCount K := by
    rw [totalCount_def, totalCount_def]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ hk s
  have htot_pos : (0 : ℝ) < totalCount K := by exact_mod_cast (by omega : 1 ≤ totalCount K)
  rw [factorial_ratio_sub_eq htot_lt,
    Finset.prod_congr rfl fun s _ ↦ factorial_ratio_asc_eq (hk s)]
  simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, ← Nat.cast_sum,
    ← totalCount_def, robbinsRemMHg_def, Real.exp_add]
  have hcancel_exp : Real.exp (totalCount k : ℝ) * Real.exp (-(totalCount k : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcancel_K : (totalCount K : ℝ) ^ (-(totalCount k : ℝ)) * (∏ s, (K s : ℝ) ^ k s) =
      (∏ s, ((K s : ℝ) / (f s * (totalCount K : ℝ))) ^ k s) * (∏ s, (f s) ^ k s) := by
    rw [← Finset.prod_mul_distrib, Real.rpow_neg htot_pos.le, Real.rpow_natCast,
      show (totalCount K : ℝ) ^ totalCount k = ∏ s, ((totalCount K : ℝ) ^ k s) by
        rw [Finset.prod_pow_eq_pow_sum, ← totalCount_def],
      inv_mul_eq_div, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun s _ ↦ by
      rw [div_pow, mul_pow]; field_simp [pow_ne_zero _ (hf s).ne', pow_ne_zero _ htot_pos.ne']
  rw [mul_four_rearrange, hcancel_exp, hcancel_K]; ring

/-- Stirling fudge-factor decomposition of the `MHg` / `Mult` likelihood ratio
(`initial_droplet/without_repl.tex:164–196`, `eq:MHg_fudge_factor`). -/
theorem mhg_lr_fudge_factor [Nonempty ι] {K k : ι → ℕ} {f : StdSimplex ℝ≥0 ι}
    (hk : ∀ s, k s < K s) (hf : ∀ s, 0 < f.weights s) :
    (multivariateHypergeometricMeasure K (totalCount k)).real {k} /
        (multinomialMeasure (totalCount k) f).real {k} =
      Real.exp (robbinsRemMHg k K) *
        ((((totalCount K : ℝ) - (totalCount k : ℝ)) / (totalCount K : ℝ)) ^
          ((totalCount K : ℝ) - (totalCount k : ℝ) + 1 / 2)) *
        (∏ s, (((K s : ℝ) / ((K s : ℝ) - (k s : ℝ))) ^
          ((K s : ℝ) - (k s : ℝ) + 1 / 2))) *
        (∏ s, ((K s : ℝ) / ((f.weights s : ℝ) * (totalCount K : ℝ))) ^ k s) := by
  have hf_pos : ∀ s, 0 < (f.weights s : ℝ) := fun s ↦ NNReal.coe_pos.mpr (hf s)
  rw [mhg_real_singleton_factorial (fun s ↦ (hk s).le), multinomialMeasure_real_singleton,
    ite_eq_left (totalCount_def k).symm, mhg_stirling_factorization hk hf_pos]
  field_simp [(by positivity : ((totalCount k).factorial : ℝ) / (∏ s, ((k s).factorial : ℝ)) ≠ 0),
    (Finset.prod_ne_zero_iff.mpr fun s _ ↦ pow_ne_zero _ (hf_pos s).ne')]

/-- Stirling fudge-factor decomposition of the `hTPMH` / `hPoMu` likelihood ratio
(`initial_droplet/without_repl.tex:202–232`, `eq:hTPMH_fudge_factor`). -/
theorem htpmh_lr_fudge_factor [Nonempty ι] {K k : ι → ℕ} {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hlam : 0 < lam) (hf : ∀ s, 0 < f.weights s) (hk : ∀ s, k s < K s) :
    (hTPMHMeasure K lam).real {k} / (hPoMuMeasure lam f).real {k} =
      ((poissonMeasure lam).real (Set.Iic (totalCount K)))⁻¹ *
        Real.exp (robbinsRemMHg k K) *
        ((((totalCount K : ℝ) - (totalCount k : ℝ)) / (totalCount K : ℝ)) ^
          ((totalCount K : ℝ) - (totalCount k : ℝ) + 1 / 2)) *
        (∏ s, (((K s : ℝ) / ((K s : ℝ) - (k s : ℝ))) ^
          ((K s : ℝ) - (k s : ℝ) + 1 / 2))) *
        (∏ s, ((K s : ℝ) / ((f.weights s : ℝ) * (totalCount K : ℝ))) ^ k s) := by
  have hf_pos : ∀ s, 0 < (f.weights s : ℝ) := fun s ↦ NNReal.coe_pos.mpr (hf s)
  rw [exact_lr_htpmh hlam hf (fun s ↦ (hk s).le), mul_assoc ((poissonMeasure lam).real _)⁻¹,
    mhg_stirling_factorization hk hf_pos]
  field_simp [Finset.prod_ne_zero_iff.mpr fun s _ ↦ pow_ne_zero _ (hf_pos s).ne']

/-- Logarithmic fudge-function form of the `hTPMH` / `hPoMu` log-likelihood ratio
(`initial_droplet/without_repl.tex:256–269`, `eq:hTPMH_log_fudge`). -/
theorem htpmh_log_lr_fudge [Nonempty ι] {K k : ι → ℕ} {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hlam : 0 < lam) (hf : ∀ s, 0 < f.weights s) (hk : ∀ s, k s < K s) :
    Real.log ((hTPMHMeasure K lam).real {k} / (hPoMuMeasure lam f).real {k}) =
      -Real.log ((poissonMeasure lam).real (Set.Iic (totalCount K))) +
        (∑ s, fudgeFunction ((K s : ℝ) - (k s : ℝ)) (k s : ℝ) (1 / 2)) -
        fudgeFunction ((totalCount K : ℝ) - (totalCount k : ℝ)) (totalCount k : ℝ) (1 / 2) +
        (∑ s, (k s : ℝ) * (Real.log (K s : ℝ) -
          Real.log ((f.weights s : ℝ) * (totalCount K : ℝ)))) +
        robbinsRemMHg k K := by
  have hf_pos : ∀ s, 0 < (f.weights s : ℝ) := fun s ↦ NNReal.coe_pos.mpr (hf s)
  have htot_lt : totalCount k < totalCount K := by
    rw [totalCount_def, totalCount_def]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ hk s
  have htot_pos : (0 : ℝ) < totalCount K := by exact_mod_cast (by omega : 1 ≤ totalCount K)
  have htot_sub_pos : (0 : ℝ) < (totalCount K : ℝ) - (totalCount k : ℝ) :=
    sub_pos.mpr (by exact_mod_cast htot_lt)
  have hKs_pos (s : ι) : (0 : ℝ) < K s := by have := hk s; exact_mod_cast (by omega : 1 ≤ K s)
  have hKmk_pos (s : ι) : (0 : ℝ) < (K s : ℝ) - (k s : ℝ) := sub_pos.mpr (by exact_mod_cast hk s)
  rw [htpmh_lr_fudge_factor hlam hf hk]
  have hp := inv_pos.mpr (poissonMeasure_Iic_pos (totalCount K) lam)
  have h1 := Real.rpow_pos_of_pos (div_pos htot_sub_pos htot_pos)
    ((totalCount K : ℝ) - (totalCount k : ℝ) + 1 / 2)
  have h2 : 0 < ∏ s, ((K s : ℝ) / ((K s : ℝ) - (k s : ℝ))) ^ ((K s : ℝ) - (k s : ℝ) + 1 / 2) :=
    Finset.prod_pos fun s _ ↦ Real.rpow_pos_of_pos (div_pos (hKs_pos s) (hKmk_pos s)) _
  have h3 : 0 < ∏ s, ((K s : ℝ) / ((f.weights s : ℝ) * (totalCount K : ℝ))) ^ k s :=
    Finset.prod_pos fun s _ ↦ pow_pos (div_pos (hKs_pos s) (mul_pos (hf_pos s) htot_pos)) _
  rw [Real.log_mul (mul_pos (mul_pos (mul_pos hp (Real.exp_pos _)) h1) h2).ne' h3.ne',
    Real.log_mul (mul_pos (mul_pos hp (Real.exp_pos _)) h1).ne' h2.ne',
    Real.log_mul (mul_pos hp (Real.exp_pos _)).ne' h1.ne', Real.log_mul hp.ne' (Real.exp_pos _).ne',
    Real.log_inv, Real.log_exp,
    Real.log_prod fun s _ ↦ (Real.rpow_pos_of_pos (div_pos (hKs_pos s) (hKmk_pos s)) _).ne',
    Real.log_prod fun s _ ↦ (pow_pos (div_pos (hKs_pos s) (mul_pos (hf_pos s) htot_pos)) _).ne']
  have htot_f : Real.log ((((totalCount K : ℝ) - (totalCount k : ℝ)) / (totalCount K : ℝ)) ^
      ((totalCount K : ℝ) - (totalCount k : ℝ) + 1 / 2)) =
      -fudgeFunction ((totalCount K : ℝ) - (totalCount k : ℝ)) (totalCount k : ℝ) (1 / 2) := by
    have h := log_rpow_div_neg_eq_fudge (y := (totalCount k : ℝ)) (c := 1 / 2) htot_sub_pos
      (by simpa only [sub_add_cancel] using htot_pos)
    simpa only [sub_add_cancel] using h
  have hsum_f : ∑ s, Real.log (((K s : ℝ) / ((K s : ℝ) - (k s : ℝ))) ^
        ((K s : ℝ) - (k s : ℝ) + 1 / 2)) =
      ∑ s, fudgeFunction ((K s : ℝ) - (k s : ℝ)) (k s : ℝ) (1 / 2) :=
    Finset.sum_congr rfl fun s _ ↦ by
      have h := log_rpow_div_eq_fudge (y := (k s : ℝ)) (c := 1 / 2) (hKmk_pos s)
        (by simpa only [sub_add_cancel] using hKs_pos s)
      simpa only [sub_add_cancel] using h
  have hsum_q : ∑ s, Real.log (((K s : ℝ) / ((f.weights s : ℝ) * (totalCount K : ℝ))) ^ k s) =
      ∑ s, (k s : ℝ) * (Real.log (K s : ℝ) - Real.log ((f.weights s : ℝ) * (totalCount K : ℝ))) :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [Real.log_pow, Real.log_div (hKs_pos s).ne' (mul_pos (hf_pos s) htot_pos).ne']
  rw [htot_f, hsum_f, hsum_q]; ring

/-- Two-sided strict vector Robbins sandwich bounds for `robbinsRemMHg k K`
(`initial_droplet/without_repl.tex:142–146`, `eq:MHg_Robbins`). -/
theorem robbinsRemMHg_bounds [Nonempty ι] {K k : ι → ℕ} (hk : ∀ s, k s < K s) :
    lowerRobbins (fun s ↦ ((K s - k s : ℕ) : ℝ)) (fun s ↦ (K s : ℝ)) < robbinsRemMHg k K ∧
      robbinsRemMHg k K < upperRobbins (fun s ↦ ((K s - k s : ℕ) : ℝ)) (fun s ↦ (K s : ℝ)) := by
  have hK1 : ∀ s, 1 ≤ K s := fun s ↦ by have := hk s; omega
  have hKmk1 : ∀ s, 1 ≤ K s - k s := fun s ↦ by have := hk s; omega
  have htot_sub : totalCount (fun s ↦ K s - k s) = totalCount K - totalCount k := by
    have hadd : totalCount (fun s ↦ K s - k s) + totalCount k = totalCount K := by
      simp_rw [totalCount_def]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ Nat.sub_add_cancel (hk s).le
    omega
  have hlow := lowerRobbins_lt_robbinsRem_sum hKmk1 hK1
  have hup := robbinsRem_sum_lt_upperRobbins hKmk1 hK1
  rw [htot_sub, ← robbinsRemMHg_def] at hlow hup
  exact ⟨hlow, hup⟩

end MHgRobbins

section DMRobbins

variable {ι : Type*} [Fintype ι]

/-- Dirichlet-Multinomial Binet/Robbins remainder `R_{DM}(k, α)`
(`initial_droplet/comp_het.tex:109`, `eq:DM_stirling`, `eq:DM_Robbins`). -/
def robbinsRemDM (α : ι → ℝ) (k : ι → ℕ) : ℝ :=
  (Real.binetMu (totalAbundance α) - Real.binetMu (totalAbundance α + (totalCount k : ℝ))) +
    ∑ s, (Real.binetMu (α s + (k s : ℝ)) - Real.binetMu (α s))

theorem robbinsRemDM_def (α : ι → ℝ) (k : ι → ℕ) :
    robbinsRemDM α k =
      (Real.binetMu (totalAbundance α) - Real.binetMu (totalAbundance α + (totalCount k : ℝ))) +
        ∑ s, (Real.binetMu (α s + (k s : ℝ)) - Real.binetMu (α s)) := (rfl)

private lemma gamma_ratio_asc_eq {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Real.Gamma (r + (n : ℝ)) / Real.Gamma r =
      Real.exp (Real.binetMu (r + (n : ℝ)) - Real.binetMu r) * Real.exp (-(n : ℝ)) *
        ((r + (n : ℝ)) / r) ^ (r + (n : ℝ) - 1 / 2) * r ^ n := by
  have hrn : 0 < r + (n : ℝ) := by positivity
  have hden := mul_pos (mul_pos (Real.exp_pos (-(n : ℝ)))
    (Real.rpow_pos_of_pos (div_pos hrn hr) (r + (n : ℝ) - 1 / 2))) (Real.rpow_pos_of_pos hr (n : ℝ))
  have hid := congrArg Real.exp (log_gamma_ratio_eq_binetMu_sub hr hrn)
  rw [Real.exp_log (div_pos (div_pos (Real.Gamma_pos_of_pos hrn) (Real.Gamma_pos_of_pos hr)) hden),
    div_eq_iff hden.ne', Real.rpow_natCast] at hid
  rw [hid]; ring

private lemma gamma_ratio_desc_eq {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Real.Gamma r / Real.Gamma (r + (n : ℝ)) =
      Real.exp (Real.binetMu r - Real.binetMu (r + (n : ℝ))) * Real.exp (n : ℝ) *
        (r / (r + (n : ℝ))) ^ (r + (n : ℝ) - 1 / 2) * r ^ (-(n : ℝ)) := by
  have hrn : 0 < r + (n : ℝ) := by positivity
  have hinv := congrArg Inv.inv (gamma_ratio_asc_eq hr n)
  rw [inv_div] at hinv
  rw [hinv, mul_inv_rev, mul_inv_rev, mul_inv_rev, ← Real.exp_neg, ← Real.exp_neg, neg_sub,
    neg_neg, ← Real.inv_rpow (div_pos hrn hr).le, inv_div, ← Real.rpow_natCast r n,
    ← Real.rpow_neg hr.le]; ring

/-- Exact Stirling–Gordon factorization of the Dirichlet-Multinomial Gamma ratio
(`initial_droplet/comp_het.tex:100–130`, `eq:DM_stirling`). -/
theorem dm_stirling_factorization [Nonempty ι] {zetaC : ℝ} {f : ι → ℝ}
    (hzetaC : 0 < zetaC) (hf_pos : ∀ s, 0 < f s) (hf_sum : ∑ s, f s = 1) (k : ι → ℕ) :
    (Real.Gamma (zetaC * (Fintype.card ι : ℝ)) /
        Real.Gamma (zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ))) *
      (∏ s, Real.Gamma (zetaC * (Fintype.card ι : ℝ) * f s + (k s : ℝ)) /
        Real.Gamma (zetaC * (Fintype.card ι : ℝ) * f s)) =
      Real.exp (robbinsRemDM (fun s ↦ zetaC * (Fintype.card ι : ℝ) * f s) k) *
        ((zetaC * (Fintype.card ι : ℝ)) /
          (zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ))) ^
          (zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ) - 1 / 2) *
        (∏ s, ((zetaC * (Fintype.card ι : ℝ) * f s + (k s : ℝ)) /
          (zetaC * (Fintype.card ι : ℝ) * f s)) ^
          (zetaC * (Fintype.card ι : ℝ) * f s + (k s : ℝ) - 1 / 2)) *
        (∏ s, (f s) ^ k s) := by
  set S : ℝ := (Fintype.card ι : ℝ)
  set α : ι → ℝ := fun s ↦ zetaC * S * f s
  have hzetaS : 0 < zetaC * S := mul_pos hzetaC (Nat.cast_pos.mpr Fintype.card_pos)
  have htot_α : totalAbundance α = zetaC * S := by
    rw [totalAbundance_def]; dsimp only [α]; rw [← Finset.mul_sum, hf_sum, mul_one]
  rw [gamma_ratio_desc_eq hzetaS (totalCount k)]
  change _ * (∏ s, Real.Gamma (α s + (k s : ℝ)) / Real.Gamma (α s)) = _
  rw [Finset.prod_congr rfl fun s _ ↦ gamma_ratio_asc_eq (mul_pos hzetaS (hf_pos s)) (k s)]
  simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, ← Nat.cast_sum,
    ← totalCount_def, robbinsRemDM_def, htot_α, Real.exp_add]
  have hcancel_exp : Real.exp (totalCount k : ℝ) * Real.exp (-(totalCount k : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcancel_pow : (zetaC * S) ^ (-(totalCount k : ℝ)) * (∏ s, (α s) ^ k s) =
      ∏ s, (f s) ^ k s := by
    have hprod_α : ∏ s, (α s) ^ k s = (zetaC * S) ^ totalCount k * ∏ s, (f s) ^ k s := by
      dsimp only [α]
      simp_rw [mul_pow (zetaC * S) (f _), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← totalCount_def]
    rw [hprod_α, Real.rpow_neg hzetaS.le, Real.rpow_natCast, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hzetaS.ne'), one_mul]
  rw [mul_four_rearrange, hcancel_exp, hcancel_pow]; ring

/-- Stirling fudge-factor decomposition of the `DirMult` / `Mult` likelihood ratio
(`initial_droplet/comp_het.tex:142–162`, `eq:DM_fudge_factor`). -/
theorem dm_lr_fudge_factor [Nonempty ι] {zetaC : ℝ} {f : StdSimplex ℝ≥0 ι}
    (hzetaC : 0 < zetaC) (hf : ∀ s, 0 < f.weights s) (k : ι → ℕ) :
    (dirichletMultinomialMeasure (totalCount k)
        (fun s ↦ zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ))).real {k} /
        (multinomialMeasure (totalCount k) f).real {k} =
      Real.exp (robbinsRemDM (fun s ↦ zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ)) k) *
        ((zetaC * (Fintype.card ι : ℝ)) /
          (zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ))) ^
          (zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ) - 1 / 2) *
        (∏ s, ((zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ) + (k s : ℝ)) /
          (zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ))) ^
          (zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ) + (k s : ℝ) - 1 / 2)) := by
  have hf_pos : ∀ s, 0 < (f.weights s : ℝ) := fun s ↦ NNReal.coe_pos.mpr (hf s)
  have hf_sum : ∑ s, (f.weights s : ℝ) = 1 := by exact_mod_cast f.sum_coe_weights
  have ha : ∀ s, 0 < zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ) :=
    fun s ↦ mul_pos (mul_pos hzetaC (Nat.cast_pos.mpr Fintype.card_pos)) (hf_pos s)
  have hsum_a : ∑ s, zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ) =
      zetaC * (Fintype.card ι : ℝ) := by rw [← Finset.mul_sum, hf_sum, mul_one]
  rw [dirichletMultinomialMeasure_real_singleton ha (totalCount k) k,
    multinomialMeasure_real_singleton, ite_eq_left (totalCount_def k).symm,
    ite_eq_left (totalCount_def k).symm, hsum_a, dm_stirling_factorization hzetaC hf_pos hf_sum k]
  field_simp [(by positivity : ((totalCount k).factorial : ℝ) / (∏ s, ((k s).factorial : ℝ)) ≠ 0),
    (Finset.prod_ne_zero_iff.mpr fun s _ ↦ pow_ne_zero _ (hf_pos s).ne')]

/-- Stirling fudge-factor decomposition of the `hPoDM` / `hPoMu` likelihood ratio
(`initial_droplet/comp_het.tex:140–162`, `eq:DM_fudge_factor`). -/
theorem hpodm_lr_fudge_factor [Nonempty ι] {zetaC : ℝ} {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hzetaC : 0 < zetaC) (hlam : 0 < lam) (hf : ∀ s, 0 < f.weights s) (k : ι → ℕ) :
    (hPoDMMeasure zetaC lam (fun s ↦ (f.weights s : ℝ))).real {k} /
        (hPoMuMeasure lam f).real {k} =
      Real.exp (robbinsRemDM (fun s ↦ zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ)) k) *
        ((zetaC * (Fintype.card ι : ℝ)) /
          (zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ))) ^
          (zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ) - 1 / 2) *
        (∏ s, ((zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ) + (k s : ℝ)) /
          (zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ))) ^
          (zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ) + (k s : ℝ) - 1 / 2)) := by
  have hf_pos : ∀ s, 0 < (f.weights s : ℝ) := fun s ↦ NNReal.coe_pos.mpr (hf s)
  have hf_sum : ∑ s, (f.weights s : ℝ) = 1 := by exact_mod_cast f.sum_coe_weights
  rw [exact_lr_hpodm hzetaC hlam hf k, dm_stirling_factorization hzetaC hf_pos hf_sum k]
  field_simp [Finset.prod_ne_zero_iff.mpr fun s _ ↦ pow_ne_zero _ (hf_pos s).ne']

/-- Logarithmic fudge-function form of the `hPoDM` / `hPoMu` log-likelihood ratio
(`initial_droplet/comp_het.tex:174–177`, `eq:DM_log_fudge`). -/
theorem dm_log_lr_fudge [Nonempty ι] {zetaC : ℝ} {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hzetaC : 0 < zetaC) (hlam : 0 < lam) (hf : ∀ s, 0 < f.weights s) (k : ι → ℕ) :
    Real.log ((hPoDMMeasure zetaC lam (fun s ↦ (f.weights s : ℝ))).real {k} /
        (hPoMuMeasure lam f).real {k}) =
      (∑ s, fudgeFunction (zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ))
          (k s : ℝ) ((k s : ℝ) - 1 / 2)) -
        fudgeFunction (zetaC * (Fintype.card ι : ℝ)) (totalCount k : ℝ)
          ((totalCount k : ℝ) - 1 / 2) +
        robbinsRemDM (fun s ↦ zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ)) k := by
  rw [hpodm_lr_fudge_factor hzetaC hlam hf k]
  let α : ι → ℝ := fun s ↦ zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ)
  have hzetaS : 0 < zetaC * (Fintype.card ι : ℝ) :=
    mul_pos hzetaC (Nat.cast_pos.mpr Fintype.card_pos)
  have htot_pos : 0 < zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ) := by positivity
  have ha (s : ι) : 0 < α s := mul_pos hzetaS (NNReal.coe_pos.mpr (hf s))
  have hak (s : ι) : 0 < α s + (k s : ℝ) := add_pos_of_pos_of_nonneg (ha s) (Nat.cast_nonneg _)
  have hp1 := Real.rpow_pos_of_pos (div_pos hzetaS htot_pos)
    (zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ) - 1 / 2)
  have hp2 : 0 < ∏ s, ((α s + (k s : ℝ)) / α s) ^ (α s + (k s : ℝ) - 1 / 2) :=
    Finset.prod_pos fun s _ ↦ Real.rpow_pos_of_pos (div_pos (hak s) (ha s)) _
  have hsum : ∑ s, Real.log (((α s + (k s : ℝ)) / α s) ^ (α s + (k s : ℝ) - 1 / 2)) =
      ∑ s, fudgeFunction (α s) (k s : ℝ) ((k s : ℝ) - 1 / 2) :=
    Finset.sum_congr rfl fun s _ ↦ by
      simpa only [add_sub_assoc] using log_rpow_div_eq_fudge (ha s) (hak s) (c := (k s : ℝ) - 1 / 2)
  have htot_f : Real.log ((zetaC * (Fintype.card ι : ℝ) /
      (zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ))) ^
      (zetaC * (Fintype.card ι : ℝ) + (totalCount k : ℝ) - 1 / 2)) =
      -fudgeFunction (zetaC * (Fintype.card ι : ℝ)) (totalCount k : ℝ)
        ((totalCount k : ℝ) - 1 / 2) := by
    simpa only [add_sub_assoc] using
      log_rpow_div_neg_eq_fudge hzetaS htot_pos (c := (totalCount k : ℝ) - 1 / 2)
  rw [Real.log_mul (mul_pos (Real.exp_pos _) hp1).ne' hp2.ne',
    Real.log_mul (Real.exp_pos _).ne' hp1.ne', Real.log_exp, htot_f,
    Real.log_prod fun s _ ↦ (Real.rpow_pos_of_pos (div_pos (hak s) (ha s)) _).ne', hsum]; ring

/-- Two-sided strict Robbins–Gordon sandwich bounds for `robbinsRemDM α k`
(`initial_droplet/comp_het.tex:133–137`, `eq:DM_Robbins`). -/
theorem robbinsRemDM_bounds [Nonempty ι] {α : ι → ℝ} (hα : ∀ s, 0 < α s) (k : ι → ℕ) :
    lowerRobbins α (fun s ↦ α s + (k s : ℝ)) < robbinsRemDM α k ∧
      robbinsRemDM α k < upperRobbins α (fun s ↦ α s + (k s : ℝ)) := by
  have hαk : ∀ s, 0 < α s + (k s : ℝ) := fun s ↦ add_pos_of_pos_of_nonneg (hα s) (Nat.cast_nonneg _)
  have hlow := lowerRobbins_lt_binetMu_sum hα hαk
  have hup := binetMu_sum_lt_upperRobbins hα hαk
  rw [totalAbundance_add_natCast, ← robbinsRemDM_def] at hlow hup
  exact ⟨hlow, hup⟩

end DMRobbins

section NBandHNBDMRobbins

/-- Univariate negative-binomial Binet/Robbins remainder `R_{NB}(r, n)`
(`initial_droplet/dens_het.tex:149–157`, `eq:NB_stirling`, `eq:NB_Robbins`). -/
def robbinsRemNB (r : ℝ) (n : ℕ) : ℝ := Real.binetMu (r + (n : ℝ)) - Real.binetMu r

theorem robbinsRemNB_def (r : ℝ) (n : ℕ) :
    robbinsRemNB r n = Real.binetMu (r + (n : ℝ)) - Real.binetMu r := (rfl)

/-- Exact Stirling–Gordon factorization of `Gamma (r + n) / Gamma r`
(`initial_droplet/dens_het.tex:131–150`, `eq:NB_stirling`). -/
theorem nb_stirling_factorization {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Real.Gamma (r + (n : ℝ)) / Real.Gamma r =
      Real.exp (-(n : ℝ)) * ((r + (n : ℝ)) / r) ^ (r + (n : ℝ) - 1 / 2) *
        r ^ n * Real.exp (robbinsRemNB r n) := by
  rw [gamma_ratio_asc_eq hr n, robbinsRemNB_def]; ring

/-- Two-sided strict Gordon bounds for `robbinsRemNB r n`
(`initial_droplet/dens_het.tex:153–157`, `eq:NB_Robbins`). -/
theorem robbinsRemNB_bounds {r : ℝ} (hr : 0 < r) (n : ℕ) :
    1 / (12 * (r + (n : ℝ)) + 1) - 1 / (12 * r) < robbinsRemNB r n ∧
      robbinsRemNB r n < 1 / (12 * (r + (n : ℝ))) - 1 / (12 * r + 1) := by
  have hrn : 0 < r + (n : ℝ) := by positivity
  rw [robbinsRemNB_def]
  exact ⟨by linarith [one_div_twelve_mul_add_one_lt_binetMu_of_pos hrn,
      Real.binetMu_lt_inv_twelve_mul hr],
    by linarith [Real.binetMu_lt_inv_twelve_mul hrn,
      one_div_twelve_mul_add_one_lt_binetMu_of_pos hr]⟩

/-- Stirling fudge-factor decomposition of the univariate `NB` / `Pois` likelihood ratio
(`initial_droplet/dens_het.tex:160–181`, `eq:NB_fudge_factor`). -/
theorem nb_lr_fudge_factor {r : ℝ} {lam : ℝ≥0} (hr : 0 < r) (hlam : 0 < lam) (n : ℕ) :
    (krinsmanNBMeasure r (lam : ℝ)).real {n} / (poissonMeasure lam).real {n} =
      Real.exp (-(n : ℝ)) * ((r + (n : ℝ)) / r) ^ (r + (n : ℝ) - 1 / 2) *
        (r / (r + (lam : ℝ))) ^ (r + (n : ℝ)) *
        Real.exp (lam : ℝ) * Real.exp (robbinsRemNB r n) := by
  have hlam' : (0 : ℝ) < lam := hlam
  have hden : 0 < r + (lam : ℝ) := by linarith
  rw [krinsmanNBMeasure_real_singleton_aux hr hlam'.le n, poissonMeasure_real_singleton,
    nb_stirling_factorization hr n, Real.div_rpow hr.le hden.le,
    Real.rpow_add hr, Real.rpow_natCast]
  field_simp [pow_ne_zero n hlam'.ne', (by positivity : (n.factorial : ℝ) ≠ 0),
    Real.exp_ne_zero (-(lam : ℝ)), (Real.rpow_pos_of_pos hden _).ne']
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

variable {ι : Type*} [Fintype ι]

/-- Multivariate `hNBDM` Binet/Robbins remainder `R_{hNBDM}(α, k) = ∑ s, R_{NB}(α s, k s)`
(`initial_droplet/dens_het.tex:225–228`, `eq:hNBDM_Robbins`). -/
def robbinsRemHNBDM (α : ι → ℝ) (k : ι → ℕ) : ℝ := ∑ s, robbinsRemNB (α s) (k s)

theorem robbinsRemHNBDM_def (α : ι → ℝ) (k : ι → ℕ) :
    robbinsRemHNBDM α k = ∑ s, robbinsRemNB (α s) (k s) := (rfl)

/-- Hierarchical remainder identity `robbinsRemHNBDM α k = robbinsRemNB (totalAbundance α)
(totalCount k) + robbinsRemDM α k` (`initial_droplet/dens_het.tex:226`, `eq:hNBDM_Robbins`). -/
theorem robbinsRemHNBDM_eq_nb_add_dm (α : ι → ℝ) (k : ι → ℕ) :
    robbinsRemHNBDM α k = robbinsRemNB (totalAbundance α) (totalCount k) + robbinsRemDM α k := by
  rw [robbinsRemHNBDM_def, robbinsRemNB_def, robbinsRemDM_def]; simp_rw [robbinsRemNB_def]; ring

/-- Marginal remainder identity `robbinsRemHNBDM α k = ∑ s, robbinsRemNB (α s) (k s)`
(`initial_droplet/dens_het.tex:227`, `eq:hNBDM_Robbins`). -/
theorem robbinsRemHNBDM_eq_sum_nb (α : ι → ℝ) (k : ι → ℕ) :
    robbinsRemHNBDM α k = ∑ s, robbinsRemNB (α s) (k s) := robbinsRemHNBDM_def α k

/-- Repaired Stirling fudge-factor decomposition of the `hNBDM` / `hPoMu` likelihood ratio with
`Real.exp (robbinsRemHNBDM ...)` (`initial_droplet/dens_het.tex:192–222`, `eq:hNBDM_fudge_factor`,
consistent with `eq:hNBDM_log_fudge` at `:318`). -/
theorem hnbdm_lr_fudge_factor [Nonempty ι] {zeta : ℝ} {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hzeta : 0 < zeta) (hlam : 0 < lam) (hf : ∀ s, 0 < f.weights s) (k : ι → ℕ) :
    (hNBDMMeasure zeta (lam : ℝ) (fun s ↦ (f.weights s : ℝ))).real {k} /
        (hPoMuMeasure lam f).real {k} =
      (∏ s, (Real.exp (-(k s : ℝ)) *
          ((zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ) + (k s : ℝ)) /
            (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ))) ^
            (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ) + (k s : ℝ) - 1 / 2) *
          ((zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ)) /
            (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ) + (f.weights s : ℝ) * (lam : ℝ))) ^
            (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ) + (k s : ℝ)) *
          Real.exp ((f.weights s : ℝ) * (lam : ℝ)))) *
        Real.exp (robbinsRemHNBDM (fun s ↦ zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ)) k) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_pos (s : ι) : 0 < (f.weights s : ℝ) := NNReal.coe_pos.mpr (hf s)
  have hf_sum : ∑ s, (f.weights s : ℝ) = 1 := by exact_mod_cast f.sum_coe_weights
  have hlam' : (0 : ℝ) < lam := hlam
  rw [hNBDMMeasure_real_singleton_prod_aux hzeta hlam'.le hf_pos hf_sum k,
    hPoMuMeasure_real_singleton_prod_aux lam f k, ← Finset.prod_div_distrib,
    robbinsRemHNBDM_def, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hr := mul_pos (mul_pos hzeta hS) (hf_pos s)
  have h1 := nb_lr_fudge_factor hr (mul_pos hlam (hf s)) (k s)
  rw [krinsmanNBMeasure_real_singleton_aux hr (NNReal.coe_nonneg _) (k s),
    poissonMeasure_real_singleton] at h1
  simpa only [NNReal.coe_mul, mul_comm (lam : ℝ) (f.weights s : ℝ)] using h1

/-- Logarithmic fudge-function form of the `hNBDM` / `hPoMu` log-likelihood ratio
(`initial_droplet/dens_het.tex:311–319`, `eq:hNBDM_log_fudge`). -/
theorem hnbdm_log_lr_fudge [Nonempty ι] {zeta : ℝ} {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hzeta : 0 < zeta) (hlam : 0 < lam) (hf : ∀ s, 0 < f.weights s) (k : ι → ℕ) :
    Real.log ((hNBDMMeasure zeta (lam : ℝ) (fun s ↦ (f.weights s : ℝ))).real {k} /
        (hPoMuMeasure lam f).real {k}) =
      (lam : ℝ) - (totalCount k : ℝ) +
        (∑ s, fudgeFunction (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ))
          (k s : ℝ) ((k s : ℝ) - 1 / 2)) -
        (∑ s, fudgeFunction (zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ))
          ((f.weights s : ℝ) * (lam : ℝ)) (k s : ℝ)) +
        robbinsRemHNBDM (fun s ↦ zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ)) k := by
  rw [hnbdm_lr_fudge_factor hzeta hlam hf k]
  let α : ι → ℝ := fun s ↦ zeta * (Fintype.card ι : ℝ) * (f.weights s : ℝ)
  have hf_pos (s : ι) : 0 < (f.weights s : ℝ) := NNReal.coe_pos.mpr (hf s)
  have hf_sum : ∑ s, (f.weights s : ℝ) = 1 := by exact_mod_cast f.sum_coe_weights
  have ha (s : ι) : 0 < α s :=
    mul_pos (mul_pos hzeta (Nat.cast_pos.mpr Fintype.card_pos)) (hf_pos s)
  have hak (s : ι) : 0 < α s + (k s : ℝ) := add_pos_of_pos_of_nonneg (ha s) (Nat.cast_nonneg _)
  have hal (s : ι) : 0 < α s + (f.weights s : ℝ) * (lam : ℝ) :=
    add_pos (ha s) (mul_pos (hf_pos s) hlam)
  have hp1 (s : ι) := Real.rpow_pos_of_pos (div_pos (hak s) (ha s)) (α s + (k s : ℝ) - 1 / 2)
  have hp2 (s : ι) := Real.rpow_pos_of_pos (div_pos (ha s) (hal s)) (α s + (k s : ℝ))
  have htp (s : ι) := mul_pos (mul_pos (mul_pos (Real.exp_pos (-(k s : ℝ))) (hp1 s)) (hp2 s))
    (Real.exp_pos ((f.weights s : ℝ) * (lam : ℝ)))
  have hsum : ∑ s, Real.log (Real.exp (-(k s : ℝ)) *
          ((α s + (k s : ℝ)) / α s) ^ (α s + (k s : ℝ) - 1 / 2) *
          (α s / (α s + (f.weights s : ℝ) * (lam : ℝ))) ^ (α s + (k s : ℝ)) *
          Real.exp ((f.weights s : ℝ) * (lam : ℝ))) =
      ∑ s, ((f.weights s : ℝ) * (lam : ℝ) - (k s : ℝ) +
        fudgeFunction (α s) (k s : ℝ) ((k s : ℝ) - 1 / 2) -
        fudgeFunction (α s) ((f.weights s : ℝ) * (lam : ℝ)) (k s : ℝ)) :=
    Finset.sum_congr rfl fun s _ ↦ by
      have h12 := mul_pos (mul_pos (Real.exp_pos (-(k s : ℝ))) (hp1 s)) (hp2 s)
      rw [Real.log_mul h12.ne' (Real.exp_pos _).ne',
        Real.log_mul (mul_pos (Real.exp_pos _) (hp1 s)).ne' (hp2 s).ne',
        Real.log_mul (Real.exp_pos _).ne' (hp1 s).ne', Real.log_exp, Real.log_exp,
        show α s + (k s : ℝ) - 1 / 2 = α s + ((k s : ℝ) - 1 / 2) by ring,
        log_rpow_div_eq_fudge (ha s) (hak s), log_rpow_div_neg_eq_fudge (ha s) (hal s)]; ring
  rw [Real.log_mul (Finset.prod_pos fun s _ ↦ htp s).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_prod fun s _ ↦ (htp s).ne', hsum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hf_sum, one_mul, ← Nat.cast_sum, ← totalCount_def]

/-- Counterexample showing that the missing `Real.exp` on `\mysteryseq[hNBDM]` in
`initial_droplet/dens_het.tex:219` (`eq:hNBDM_fudge_factor`, `arXiv:2210.09080v1`) makes the literal
un-exponentiated right-hand side vanish (`= 0`) at `ι = Unit`, `f = fun _ ↦ 1`, `lam = 1`,
`zeta = 1`, `k = 0`, whereas the actual likelihood ratio is `Real.exp 1 / 2 > 0`. -/
theorem hnbdm_fudge_factor_unexponentiated_counterexample :
    let f : StdSimplex ℝ≥0 Unit := StdSimplex.single ()
    let α : Unit → ℝ := fun s ↦ (1 : ℝ) * (Fintype.card Unit : ℝ) * (f.weights s : ℝ)
    let k : Unit → ℕ := 0
    robbinsRemHNBDM α k = 0 ∧
      (hNBDMMeasure 1 (1 : ℝ) (fun s ↦ (f.weights s : ℝ))).real {k} /
          (hPoMuMeasure (1 : ℝ≥0) f).real {k} = Real.exp 1 / 2 ∧
      (hNBDMMeasure 1 (1 : ℝ) (fun s ↦ (f.weights s : ℝ))).real {k} /
          (hPoMuMeasure (1 : ℝ≥0) f).real {k} ≠
        (∏ s : Unit, (Real.exp (-(k s : ℝ)) *
            ((α s + (k s : ℝ)) / α s) ^ (α s + (k s : ℝ) - 1 / 2) *
            (α s / (α s + (f.weights s : ℝ) * (1 : ℝ))) ^ (α s + (k s : ℝ)) *
            Real.exp ((f.weights s : ℝ) * (1 : ℝ)))) *
          robbinsRemHNBDM α k := by
  intro f α k
  have hf_one : f.weights () = 1 := by simp [f, StdSimplex.single]
  have hf_pos : ∀ s : Unit, 0 < f.weights s := fun s ↦ by cases s; simp [hf_one]
  have hrem : robbinsRemHNBDM α k = 0 := by simp [robbinsRemHNBDM_def, robbinsRemNB_def, k]
  have hlr : (hNBDMMeasure 1 (1 : ℝ) (fun s ↦ (f.weights s : ℝ))).real {k} /
      (hPoMuMeasure (1 : ℝ≥0) f).real {k} = Real.exp 1 / 2 := by
    have h := hnbdm_lr_fudge_factor (zeta := 1) (lam := 1) (f := f) one_pos one_pos hf_pos k
    change (hNBDMMeasure 1 (1 : ℝ) (fun s ↦ (f.weights s : ℝ))).real {k} /
        (hPoMuMeasure (1 : ℝ≥0) f).real {k} = _ at h
    rw [h, hrem, Real.exp_zero, mul_one]
    simp only [Fintype.univ_punit, Finset.prod_singleton, Fintype.card_unique, Nat.cast_one,
      Pi.zero_apply, Nat.cast_zero, neg_zero, Real.exp_zero, one_mul, add_zero, hf_one,
      NNReal.coe_one, mul_one, k]; norm_num; ring
  refine ⟨hrem, hlr, ?_⟩
  rw [hlr, hrem, mul_zero]; exact (div_pos (Real.exp_pos 1) two_pos).ne'

/-- Hierarchical two-sided Robbins–Gordon bounds for `robbinsRemHNBDM α k` obtained by adding the
`DM` and `NB` bounds (`initial_droplet/dens_het.tex:232–279`, `eq:hNBDM_Robbins_hierarchical`). -/
theorem robbinsRemHNBDM_hierarchical_bounds [Nonempty ι] {α : ι → ℝ} (hα : ∀ s, 0 < α s)
    (k : ι → ℕ) :
    lowerRobbins α (fun s ↦ α s + (k s : ℝ)) +
        (1 / (12 * (totalAbundance α + (totalCount k : ℝ)) + 1) - 1 / (12 * totalAbundance α)) <
        robbinsRemHNBDM α k ∧
      robbinsRemHNBDM α k < upperRobbins α (fun s ↦ α s + (k s : ℝ)) +
        (1 / (12 * (totalAbundance α + (totalCount k : ℝ))) - 1 / (12 * totalAbundance α + 1)) := by
  have htot_pos : 0 < totalAbundance α := by
    rw [totalAbundance_def]; exact Finset.sum_pos (fun s _ ↦ hα s) Finset.univ_nonempty
  have hdm := robbinsRemDM_bounds hα k
  have hnb := robbinsRemNB_bounds htot_pos (totalCount k)
  rw [robbinsRemHNBDM_eq_nb_add_dm]; exact ⟨by linarith, by linarith⟩

/-- Marginal two-sided Robbins–Gordon bounds for `robbinsRemHNBDM α k` obtained by summing the
per-strain `NB` bounds (`initial_droplet/dens_het.tex:283–297`, `eq:hNBDM_Robbins_tight`). -/
theorem robbinsRemHNBDM_tight_bounds [Nonempty ι] {α : ι → ℝ} (hα : ∀ s, 0 < α s) (k : ι → ℕ) :
    (∑ s, (1 / (12 * (α s + (k s : ℝ)) + 1) - 1 / (12 * α s))) < robbinsRemHNBDM α k ∧
      robbinsRemHNBDM α k < ∑ s, (1 / (12 * (α s + (k s : ℝ))) - 1 / (12 * α s + 1)) := by
  rw [robbinsRemHNBDM_def]
  exact ⟨Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦
      (robbinsRemNB_bounds (hα s) (k s)).1,
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦
      (robbinsRemNB_bounds (hα s) (k s)).2⟩

/-- The marginal Robbins–Gordon bounds (`eq:hNBDM_Robbins_tight`) are strictly tighter on both
sides than the hierarchical bounds (`eq:hNBDM_Robbins_hierarchical`) for every positive abundance
vector `α` and every count vector `k` (and in particular whenever `0 < totalCount k`,
`initial_droplet/dens_het.tex:281–298`). -/
theorem robbinsRemHNBDM_marginal_strictly_tighter [Nonempty ι] {α : ι → ℝ} (hα : ∀ s, 0 < α s)
    (k : ι → ℕ) :
    lowerRobbins α (fun s ↦ α s + (k s : ℝ)) +
        (1 / (12 * (totalAbundance α + (totalCount k : ℝ)) + 1) - 1 / (12 * totalAbundance α)) <
        (∑ s, (1 / (12 * (α s + (k s : ℝ)) + 1) - 1 / (12 * α s))) ∧
      (∑ s, (1 / (12 * (α s + (k s : ℝ))) - 1 / (12 * α s + 1))) <
        upperRobbins α (fun s ↦ α s + (k s : ℝ)) +
          (1 / (12 * (totalAbundance α + (totalCount k : ℝ))) -
            1 / (12 * totalAbundance α + 1)) := by
  have htot_pos : 0 < totalAbundance α := by
    rw [totalAbundance_def]; exact Finset.sum_pos (fun s _ ↦ hα s) Finset.univ_nonempty
  have htot_n_pos : 0 < totalAbundance α + (totalCount k : ℝ) := by positivity
  have hgap1 : 1 / (12 * totalAbundance α + 1) < 1 / (12 * totalAbundance α) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hgap2 : 1 / (12 * (totalAbundance α + (totalCount k : ℝ)) + 1) <
      1 / (12 * (totalAbundance α + (totalCount k : ℝ))) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hlow_id := lowerRobbins_add_total_eq α (fun s ↦ α s + (k s : ℝ))
  have hup_id := upperRobbins_add_total_eq α (fun s ↦ α s + (k s : ℝ))
  rw [totalAbundance_add_natCast] at hlow_id hup_id; exact ⟨by linarith, by linarith⟩

end NBandHNBDMRobbins

/-! ### 5. Pointwise PMF Convergence of Working Models to `hPoMu` -/

section PointwiseLimits

private lemma tendsto_poissonMeasure_Iic_atTop (lam : ℝ≥0) :
    Tendsto (fun K : ℕ ↦ (poissonMeasure lam).real (Set.Iic K)) atTop (𝓝 1) := by
  have ht := tendsto_measure_iUnion_atTop (μ := poissonMeasure lam)
    (show Monotone (fun K : ℕ ↦ (Set.Iic K : Set ℕ)) from fun _ _ h _ hx ↦ le_trans hx h)
  rw [show (⋃ K : ℕ, (Set.Iic K : Set ℕ)) = Set.univ from Set.eq_univ_iff_forall.mpr fun n ↦
    Set.mem_iUnion.mpr ⟨n, Set.mem_Iic.mpr le_rfl⟩, measure_univ] at ht
  simpa [Function.comp_def, measureReal_def] using
    (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht

private lemma tendsto_inv_linear_sub_zero {a : ℝ} (ha : 0 < a) (b₁ b₂ : ℝ) :
    Tendsto (fun z : ℝ ↦ 1 / (a * z + b₁) - 1 / (a * z + b₂)) atTop (𝓝 0) := by
  have h (b : ℝ) : Tendsto (fun z : ℝ ↦ (1 : ℝ) / (a * z + b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop b (tendsto_id.const_mul_atTop ha))
  simpa [sub_zero] using (h b₁).sub (h b₂)

private lemma tendsto_exp_ratio_mul_right {a : ℝ} (ha : 0 < a) (c y₁ y₂ : ℝ) :
    Tendsto (fun z : ℝ ↦ ((z * a + y₁) / (z * a + y₂)) ^ (z * a + c))
      atTop (𝓝 (Real.exp (y₁ - y₂))) :=
  (exponential_ratios_tendsto_exp_sub ha c y₁ y₂).congr fun z ↦ by
    congr 1 <;> [congr 1 <;> ring; ring]

private lemma tendsto_ratio_mul_natCast_sub {a : ℝ} (ha : 0 < a) (c y₁ y₂ : ℝ) :
    Tendsto (fun m : ℕ ↦ ((a * (m : ℝ) + y₁) / (a * (m : ℝ) + y₂)) ^ (a * (m : ℝ) + c))
      atTop (𝓝 (Real.exp (y₁ - y₂))) :=
  (exponential_ratios_tendsto_exp_sub ha c y₁ y₂).comp tendsto_natCast_atTop_atTop

private lemma tendsto_mul_const_cancel {α : Type*} {l : Filter α} {g : α → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hg : Tendsto (fun x ↦ g x / c) l (𝓝 1)) : Tendsto g l (𝓝 c) := by
  simpa [one_mul, div_mul_cancel₀ _ hc] using hg.mul_const c

variable {ι : Type*} [Fintype ι]

private lemma tendsto_htpmh_robbins_zero [Nonempty ι] {K₀ d₀ : ι → ℕ}
    (hK₀ : ∀ s, 0 < K₀ s) (k : ι → ℕ)
    (hK_ev : ∀ᶠ m : ℕ in atTop, ∀ s, k s < m * K₀ s - d₀ s) :
    Tendsto (fun m : ℕ ↦ robbinsRemMHg k (fun s ↦ m * K₀ s - d₀ s)) atTop (𝓝 0) := by
  have hlin (c : ι → ℕ) (hc : ∀ᶠ m : ℕ in atTop, ∀ s, c s ≤ m * K₀ s) (s : ι) :
      Tendsto (fun m : ℕ ↦ ((m * K₀ s - c s : ℕ) : ℝ)) atTop atTop := by
    refine (tendsto_atTop_add_const_right atTop (-(c s : ℝ))
      (tendsto_natCast_atTop_atTop.const_mul_atTop (Nat.cast_pos.mpr (hK₀ s)))).congr'
      (hc.mono fun m hm ↦ ?_)
    dsimp only; rw [Nat.cast_sub (hm s), Nat.cast_mul, mul_comm (m : ℝ), sub_eq_add_neg]
  have hv (s : ι) : Tendsto (fun m : ℕ ↦ ((m * K₀ s - d₀ s - k s : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.sub_sub] using
      hlin (fun s ↦ d₀ s + k s) (hK_ev.mono fun _ hm s ↦ by have := hm s; omega) s
  have hw (s : ι) := hlin d₀ (hK_ev.mono fun _ hm s ↦ by have := hm s; omega) s
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_lowerRobbins_zero hv hw)
    (tendsto_upperRobbins_zero hv hw) (hK_ev.mono fun _ hm ↦ (robbinsRemMHg_bounds hm).1.le)
    (hK_ev.mono fun _ hm ↦ (robbinsRemMHg_bounds hm).2.le)

/-- Pointwise PMF convergence of `hTPMH` with finite prior depletion `m * K₀ s - d₀ s` to `hPoMu`
as the pool scale `m → ∞` (`initial_droplet/without_repl.tex:236–280`, `eq:hTPMH_fudge_factor`,
`eq:plug_in_definitions`). -/
theorem tendsto_hTPMHMeasure_real_singleton_of_depletion [Nonempty ι] {K₀ d₀ : ι → ℕ}
    {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι} (hlam : 0 < lam) (hK₀ : ∀ s, 0 < K₀ s)
    (hf : ∀ s, (f.weights s : ℝ) = (K₀ s : ℝ) / (totalCount K₀ : ℝ)) (k : ι → ℕ) :
    Tendsto (fun m : ℕ ↦ (hTPMHMeasure (fun s ↦ m * K₀ s - d₀ s) lam).real {k})
      atTop (𝓝 ((hPoMuMeasure lam f).real {k})) := by
  have htotK₀_pos : (0 : ℝ) < totalCount K₀ := by
    rw [totalCount_def, Nat.cast_sum]
    exact Finset.sum_pos (fun s _ ↦ Nat.cast_pos.mpr (hK₀ s)) Finset.univ_nonempty
  have hf_pos (s : ι) : 0 < f.weights s := by
    rw [← NNReal.coe_pos, hf s]; exact div_pos (Nat.cast_pos.mpr (hK₀ s)) htotK₀_pos
  have hK_ev : ∀ᶠ m : ℕ in atTop, ∀ s, k s < m * K₀ s - d₀ s := by
    filter_upwards [eventually_ge_atTop (Finset.univ.sup fun s ↦ d₀ s + k s + 1)] with m hm s
    have := le_trans (Finset.le_sup (f := fun s ↦ d₀ s + k s + 1) (Finset.mem_univ s)) hm
    have := Nat.le_mul_of_pos_right m (hK₀ s); omega
  have hdtot_ev : ∀ᶠ m : ℕ in atTop, totalCount d₀ ≤ m * totalCount K₀ := hK_ev.mono fun m hm ↦ by
    rw [totalCount_def, totalCount_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ ↦ by have := hm s; omega
  have htot_eq_ev : ∀ᶠ m : ℕ in atTop,
      totalCount (fun s ↦ m * K₀ s - d₀ s) = m * totalCount K₀ - totalCount d₀ :=
    hK_ev.mono fun m hm ↦ by
      have : totalCount (fun s ↦ m * K₀ s - d₀ s) + totalCount d₀ = m * totalCount K₀ := by
        simp_rw [totalCount_def]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ Nat.sub_add_cancel (by have := hm s; omega)
      omega
  have htot_div : Tendsto (fun m : ℕ ↦ totalCount (fun s ↦ m * K₀ s - d₀ s)) atTop atTop :=
    ((tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (B + totalCount d₀)).mono fun m hm ↦ by
      have := Nat.le_mul_of_pos_right m (Nat.cast_pos.mp htotK₀_pos); omega)).congr'
      (htot_eq_ev.mono fun _ h ↦ h.symm)
  have hpois_inv : Tendsto
      (fun m : ℕ ↦ ((poissonMeasure lam).real (Set.Iic (totalCount (fun s ↦ m * K₀ s - d₀ s))))⁻¹)
      atTop (𝓝 1) := by
    simpa [inv_one] using ((tendsto_poissonMeasure_Iic_atTop lam).comp htot_div).inv₀ one_ne_zero
  have hexp_rem : Tendsto (fun m : ℕ ↦ Real.exp (robbinsRemMHg k (fun s ↦ m * K₀ s - d₀ s)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp (tendsto_htpmh_robbins_zero hK₀ k hK_ev)
  have htot_pow : Tendsto
      (fun m : ℕ ↦ (((totalCount (fun s ↦ m * K₀ s - d₀ s) : ℝ) - (totalCount k : ℝ)) /
          (totalCount (fun s ↦ m * K₀ s - d₀ s) : ℝ)) ^
        ((totalCount (fun s ↦ m * K₀ s - d₀ s) : ℝ) - (totalCount k : ℝ) + 1 / 2))
      atTop (𝓝 (Real.exp (-(totalCount k : ℝ)))) := by
    have h1 := tendsto_ratio_mul_natCast_sub htotK₀_pos
      (-(totalCount d₀ : ℝ) - (totalCount k : ℝ) + 1 / 2)
      (-(totalCount d₀ : ℝ) - (totalCount k : ℝ)) (-(totalCount d₀ : ℝ))
    rw [show -(totalCount d₀ : ℝ) - (totalCount k : ℝ) - -(totalCount d₀ : ℝ) =
        -(totalCount k : ℝ) by ring] at h1
    refine h1.congr' ?_; filter_upwards [htot_eq_ev, hdtot_ev] with m htot hle
    rw [htot, Nat.cast_sub hle, Nat.cast_mul, mul_comm (m : ℝ)]
    congr 1 <;> [(congr 1; ring); ring]
  have hcoord (s : ι) : Tendsto
      (fun m : ℕ ↦ (((m * K₀ s - d₀ s : ℕ) : ℝ) / (((m * K₀ s - d₀ s : ℕ) : ℝ) - (k s : ℝ))) ^
        (((m * K₀ s - d₀ s : ℕ) : ℝ) - (k s : ℝ) + 1 / 2))
      atTop (𝓝 (Real.exp (k s : ℝ))) := by
    have h1 := tendsto_ratio_mul_natCast_sub (Nat.cast_pos.mpr (hK₀ s))
      (-(d₀ s : ℝ) - (k s : ℝ) + 1 / 2) (-(d₀ s : ℝ)) (-(d₀ s : ℝ) - (k s : ℝ))
    rw [show -(d₀ s : ℝ) - (-(d₀ s : ℝ) - (k s : ℝ)) = (k s : ℝ) by ring] at h1
    refine h1.congr' (hK_ev.mono fun m hm ↦ ?_)
    dsimp only; rw [Nat.cast_sub (by have := hm s; omega : d₀ s ≤ m * K₀ s), Nat.cast_mul,
      mul_comm (m : ℝ)]; congr 1 <;> [(congr 1; ring); ring]
  have hprod_coord := tendsto_finsetProd Finset.univ fun s _ ↦ hcoord s
  rw [← Real.exp_sum, ← Nat.cast_sum, ← totalCount_def] at hprod_coord
  have hfreq (s : ι) : Tendsto
      (fun m : ℕ ↦ (((m * K₀ s - d₀ s : ℕ) : ℝ) /
        ((f.weights s : ℝ) * (totalCount (fun s' ↦ m * K₀ s' - d₀ s') : ℝ))) ^ k s)
      atTop (𝓝 1) := by
    have hKs_pos : (0 : ℝ) < K₀ s := Nat.cast_pos.mpr (hK₀ s)
    refine ((simple_lhospital_tendsto hKs_pos.ne' (k s : ℝ) (-(d₀ s : ℝ))
      (-((f.weights s : ℝ) * (totalCount d₀ : ℝ)))).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [htot_eq_ev, hdtot_ev, hK_ev] with m htot hdtot hm
    have hfk : (f.weights s : ℝ) * (totalCount K₀ : ℝ) = (K₀ s : ℝ) := by
      rw [hf s, div_mul_cancel₀ _ htotK₀_pos.ne']
    simp only [Function.comp_apply, Real.rpow_natCast]
    rw [Nat.cast_sub (by have := hm s; omega : d₀ s ≤ m * K₀ s), htot, Nat.cast_sub hdtot,
      Nat.cast_mul, Nat.cast_mul]
    congr 1; rw [mul_sub, ← mul_assoc, mul_comm (f.weights s : ℝ) (m : ℝ), mul_assoc, hfk]
    congr 1 <;> ring
  have hprod_freq := tendsto_finsetProd Finset.univ fun s _ ↦ hfreq s
  simp only [Finset.prod_const_one] at hprod_freq
  have hhpomu_pos : 0 < (hPoMuMeasure lam f).real {k} := by
    rw [hPoMuMeasure_real_singleton_prod_aux]; have hlam' : (0 : ℝ) < lam := hlam
    exact Finset.prod_pos fun s _ ↦ by have := NNReal.coe_pos.mpr (hf_pos s); positivity
  refine tendsto_mul_const_cancel hhpomu_pos.ne' ?_
  have hprod := (((hpois_inv.mul hexp_rem).mul htot_pow).mul hprod_coord).mul hprod_freq
  rw [show (1 : ℝ) * 1 * Real.exp (-(totalCount k : ℝ)) * Real.exp (totalCount k : ℝ) * 1 = 1 by
    rw [one_mul, one_mul, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]] at hprod
  exact hprod.congr' (hK_ev.mono fun m hm ↦ (htpmh_lr_fudge_factor hlam hf_pos hm).symm)

/-- Pointwise PMF convergence of undepleted `hTPMH` on scaled pools `m * K₀` to `hPoMu`
(`initial_droplet/without_repl.tex:236–280`). -/
theorem tendsto_hTPMHMeasure_real_singleton [Nonempty ι] {K₀ : ι → ℕ} {lam : ℝ≥0}
    {f : StdSimplex ℝ≥0 ι} (hlam : 0 < lam) (hK₀ : ∀ s, 0 < K₀ s)
    (hf : ∀ s, (f.weights s : ℝ) = (K₀ s : ℝ) / (totalCount K₀ : ℝ)) (k : ι → ℕ) :
    Tendsto (fun m : ℕ ↦ (hTPMHMeasure (fun s ↦ m * K₀ s) lam).real {k})
      atTop (𝓝 ((hPoMuMeasure lam f).real {k})) := by
  simpa using tendsto_hTPMHMeasure_real_singleton_of_depletion (d₀ := 0) hlam hK₀ hf k

/-- Pointwise PMF convergence of `DirMult` to `Mult` as compositional concentration `zetaC → ∞`
(`initial_droplet/comp_het.tex:165–177`). -/
theorem tendsto_dirichletMultinomialMeasure_real_singleton [Nonempty ι] {f : StdSimplex ℝ≥0 ι}
    (hf : ∀ s, 0 < f.weights s) (n : ℕ) (k : ι → ℕ) :
    Tendsto (fun zetaC : ℝ ↦ (dirichletMultinomialMeasure n
        (fun s ↦ zetaC * (Fintype.card ι : ℝ) * (f.weights s : ℝ))).real {k})
      atTop (𝓝 ((multinomialMeasure n f).real {k})) := by
  set S : ℝ := (Fintype.card ι : ℝ)
  have hS : 0 < S := Nat.cast_pos.mpr Fintype.card_pos
  have hf_pos : ∀ s, 0 < (f.weights s : ℝ) := fun s ↦ NNReal.coe_pos.mpr (hf s)
  by_cases hsum : totalCount k = n
  · subst hsum
    have hv_div (s : ι) : Tendsto (fun z : ℝ ↦ z * S * (f.weights s : ℝ)) atTop atTop := by
      simpa [mul_assoc, mul_comm] using tendsto_id.const_mul_atTop (mul_pos hS (hf_pos s))
    have hw_div (s : ι) := tendsto_atTop_add_const_right atTop (k s : ℝ) (hv_div s)
    have hexp_rem : Tendsto (fun z : ℝ ↦
        Real.exp (robbinsRemDM (fun s ↦ z * S * (f.weights s : ℝ)) k)) atTop (𝓝 1) := by
      have hrem := tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_lowerRobbins_zero hv_div hw_div) (tendsto_upperRobbins_zero hv_div hw_div)
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ hz ↦
          (robbinsRemDM_bounds (fun s ↦ mul_pos (mul_pos hz hS) (hf_pos s)) k).1.le)
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ hz ↦
          (robbinsRemDM_bounds (fun s ↦ mul_pos (mul_pos hz hS) (hf_pos s)) k).2.le)
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hrem
    have htot_pow : Tendsto
        (fun z : ℝ ↦ (z * S / (z * S + (totalCount k : ℝ))) ^ (z * S + (totalCount k : ℝ) - 1 / 2))
        atTop (𝓝 (Real.exp (-(totalCount k : ℝ)))) := by
      simpa [zero_sub, add_zero, add_sub_assoc] using
        tendsto_exp_ratio_mul_right hS ((totalCount k : ℝ) - 1 / 2) 0 (totalCount k : ℝ)
    have hcoord (s : ι) : Tendsto
        (fun z : ℝ ↦ ((z * S * (f.weights s : ℝ) + (k s : ℝ)) / (z * S * (f.weights s : ℝ))) ^
          (z * S * (f.weights s : ℝ) + (k s : ℝ) - 1 / 2))
        atTop (𝓝 (Real.exp (k s : ℝ))) := by
      have h1 := tendsto_exp_ratio_mul_right (mul_pos hS (hf_pos s)) ((k s : ℝ) - 1 / 2) (k s : ℝ) 0
      rw [sub_zero] at h1; exact h1.congr fun z ↦ by congr 1 <;> [congr 1 <;> ring; ring]
    have hprod_coord := tendsto_finsetProd Finset.univ fun s _ ↦ hcoord s
    rw [← Real.exp_sum, ← Nat.cast_sum, ← totalCount_def] at hprod_coord
    have hmult_pos : 0 < (multinomialMeasure (totalCount k) f).real {k} := by
      rw [multinomialMeasure_real_singleton, ite_eq_left (totalCount_def k).symm]
      have := Finset.prod_pos fun s (_ : s ∈ Finset.univ) ↦ pow_pos (hf_pos s) (k s); positivity
    refine tendsto_mul_const_cancel hmult_pos.ne' ?_
    have hprod := (hexp_rem.mul htot_pow).mul hprod_coord
    rw [show (1 : ℝ) * Real.exp (-(totalCount k : ℝ)) * Real.exp (totalCount k : ℝ) = 1 by
      rw [one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]] at hprod
    exact hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hz ↦
      (dm_lr_fudge_factor hz hf k).symm)
  · rw [multinomialMeasure_real_singleton, ← totalCount_def, ite_eq_right hsum]
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hz ↦ ?_)
    dsimp only; rw [dirichletMultinomialMeasure_real_singleton
      (fun s ↦ mul_pos (mul_pos hz hS) (hf_pos s)) n k, ← totalCount_def, ite_eq_right hsum]

/-- Pointwise PMF convergence of `hPoDM` to `hPoMu` as compositional concentration `zetaC → ∞`
(`initial_droplet/comp_het.tex:165–177`). -/
theorem tendsto_hPoDMMeasure_real_singleton [Nonempty ι] {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hf : ∀ s, 0 < f.weights s) (k : ι → ℕ) :
    Tendsto (fun zetaC : ℝ ↦ (hPoDMMeasure zetaC lam (fun s ↦ (f.weights s : ℝ))).real {k})
      atTop (𝓝 ((hPoMuMeasure lam f).real {k})) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_pos : ∀ s, 0 < (f.weights s : ℝ) := fun s ↦ NNReal.coe_pos.mpr (hf s)
  have hf_sum : ∑ s, (f.weights s : ℝ) = 1 := by exact_mod_cast f.sum_coe_weights
  have hmul := (tendsto_dirichletMultinomialMeasure_real_singleton hf (totalCount k) k).const_mul
    ((poissonMeasure lam).real {totalCount k})
  rw [show (poissonMeasure lam).real {totalCount k} *
      (multinomialMeasure (totalCount k) f).real {k} = (hPoMuMeasure lam f).real {k} by
    rw [hPoMuMeasure_real_singleton_aux, poissonMeasure_real_singleton,
      multinomialMeasure_real_singleton, ite_eq_left (totalCount_def k).symm]] at hmul
  refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ ?_)
  have hsum_a : ∑ s, z * (Fintype.card ι : ℝ) * (f.weights s : ℝ) = z * (Fintype.card ι : ℝ) := by
    rw [← Finset.mul_sum, hf_sum, mul_one]
  dsimp only
  rw [hPoDMMeasure_real_singleton_aux hz hf_pos hf_sum lam k, poissonMeasure_real_singleton,
    dirichletMultinomialMeasure_real_singleton (fun s ↦ mul_pos (mul_pos hz hS) (hf_pos s))
      (totalCount k) k, ite_eq_left (totalCount_def k).symm, hsum_a]

/-- Pointwise PMF convergence of `krinsmanNBMeasure (zetaD * S) lam` to `poissonMeasure lam` as
`zetaD → ∞` (`initial_droplet/dens_het.tex:183–185`, `eq:NB_fudge_factor`). -/
theorem tendsto_krinsmanNBMeasure_real_singleton {S : ℝ} {lam : ℝ≥0} (hS : 0 < S) (n : ℕ) :
    Tendsto (fun zetaD : ℝ ↦ (krinsmanNBMeasure (zetaD * S) (lam : ℝ)).real {n})
      atTop (𝓝 ((poissonMeasure lam).real {n})) := by
  by_cases hlam : lam = 0
  · subst hlam
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ ?_)
    have hr := mul_pos hz hS
    dsimp only; rw [NNReal.coe_zero, krinsmanNBMeasure_real_singleton_aux hr le_rfl n,
      poissonMeasure_real_singleton]
    cases n with
    | zero =>
      simp [div_self (Real.Gamma_pos_of_pos hr).ne', div_self (Real.rpow_pos_of_pos hr (z * S)).ne']
    | succ m => simp
  · have hlam_pos : 0 < lam := pos_iff_ne_zero.mpr hlam
    have h12S : 0 < 12 * S := by positivity
    have hlow : Tendsto
        (fun z : ℝ ↦ 1 / (12 * (z * S + (n : ℝ)) + 1) - 1 / (12 * (z * S))) atTop (𝓝 0) :=
      (tendsto_inv_linear_sub_zero h12S (12 * (n : ℝ) + 1) 0).congr fun z ↦ by
        congr 1 <;> [congr 1; congr 1] <;> ring
    have hup : Tendsto
        (fun z : ℝ ↦ 1 / (12 * (z * S + (n : ℝ))) - 1 / (12 * (z * S) + 1)) atTop (𝓝 0) :=
      (tendsto_inv_linear_sub_zero h12S (12 * (n : ℝ)) 1).congr fun z ↦ by
        congr 1 <;> [congr 1; congr 1] <;> ring
    have hexp_rem : Tendsto (fun z : ℝ ↦ Real.exp (robbinsRemNB (z * S) n)) atTop (𝓝 1) := by
      have hrem := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ hz ↦ (robbinsRemNB_bounds (mul_pos hz hS) n).1.le)
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ hz ↦ (robbinsRemNB_bounds (mul_pos hz hS) n).2.le)
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hrem
    have hp1 : Tendsto (fun z : ℝ ↦ ((z * S + (n : ℝ)) / (z * S)) ^ (z * S + (n : ℝ) - 1 / 2))
        atTop (𝓝 (Real.exp (n : ℝ))) := by
      simpa [sub_zero, add_zero, add_sub_assoc] using
        tendsto_exp_ratio_mul_right hS ((n : ℝ) - 1 / 2) (n : ℝ) 0
    have hp2 : Tendsto (fun z : ℝ ↦ (z * S / (z * S + (lam : ℝ))) ^ (z * S + (n : ℝ)))
        atTop (𝓝 (Real.exp (-(lam : ℝ)))) := by
      simpa [zero_sub, add_zero] using tendsto_exp_ratio_mul_right hS (n : ℝ) 0 (lam : ℝ)
    refine tendsto_mul_const_cancel (poissonMeasure_real_singleton_pos n hlam_pos).ne' ?_
    have hprod := (((hp1.const_mul (Real.exp (-(n : ℝ)))).mul hp2).mul_const
      (Real.exp (lam : ℝ))).mul hexp_rem
    rw [show Real.exp (-(n : ℝ)) * Real.exp (n : ℝ) * Real.exp (-(lam : ℝ)) *
        Real.exp (lam : ℝ) * 1 = 1 by
      rw [mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero]] at hprod
    exact hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hz ↦
      (nb_lr_fudge_factor (mul_pos hz hS) hlam_pos n).symm)

/-- Pointwise PMF convergence of `hNBDM` to `hPoMu` as concentration `zeta → ∞`
(`initial_droplet/dens_het.tex:300–319`). -/
theorem tendsto_hNBDMMeasure_real_singleton [Nonempty ι] {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hf : ∀ s, 0 < f.weights s) (k : ι → ℕ) :
    Tendsto (fun zeta : ℝ ↦ (hNBDMMeasure zeta (lam : ℝ) (fun s ↦ (f.weights s : ℝ))).real {k})
      atTop (𝓝 ((hPoMuMeasure lam f).real {k})) := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_pos : ∀ s, 0 < (f.weights s : ℝ) := fun s ↦ NNReal.coe_pos.mpr (hf s)
  have hf_sum : ∑ s, (f.weights s : ℝ) = 1 := by exact_mod_cast f.sum_coe_weights
  have hprod := tendsto_finsetProd Finset.univ fun s _ ↦
    tendsto_krinsmanNBMeasure_real_singleton (lam := lam * f.weights s)
      (mul_pos hS (hf_pos s)) (k s)
  rw [show (∏ s, (poissonMeasure (lam * f.weights s)).real {k s}) =
      (hPoMuMeasure lam f).real {k} by
    rw [hPoMuMeasure_real_singleton_prod_aux]
    exact Finset.prod_congr rfl fun s _ ↦ by
      simpa only [NNReal.coe_mul] using poissonMeasure_real_singleton (lam * f.weights s) (k s)]
    at hprod
  refine hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ ?_)
  dsimp only; rw [hNBDMMeasure_real_singleton_prod_aux hz (NNReal.coe_nonneg lam) hf_pos hf_sum k]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [krinsmanNBMeasure_real_singleton_aux (mul_pos hz (mul_pos hS (hf_pos s)))
    (NNReal.coe_nonneg _), NNReal.coe_mul, mul_comm (lam : ℝ) (f.weights s : ℝ),
    ← mul_assoc z (Fintype.card ι : ℝ) (f.weights s : ℝ)]

end PointwiseLimits

end

end Papers.arxiv_2210_09080
