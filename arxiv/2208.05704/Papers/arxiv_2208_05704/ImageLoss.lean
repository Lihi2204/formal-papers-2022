module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Yiheng Duan, Shuo Shao, Meixia
   Tao, "Learning Based Joint Coding-Modulation for Digital Semantic Communication Systems",
   arXiv:2208.05704 (v1), https://arxiv.org/abs/2208.05704. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2208_05704.Defs
public import Papers.arxiv_2208_05704.GaussianCrossEntropy

import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Loss Function Design for Image Semantic Communications

This module formalizes Section III-B and the empirical batch objective Eq. (4) of Bo, Duan,
Shuo Shao, and Tao (`arXiv:2208.05704v1`), building on the isotropic Gaussian and categorical
cross-entropy identities in `Papers.arxiv_2208_05704.GaussianCrossEntropy`:

- Single-variable variational inference lower bound `vilb_single_bound` (cf. Lemma 1, Eqs. (5)-(8)).
- Population image loss `populationImageLoss` and the variational lower bound specialization
  `image_vilb_population_bound` (Corollary 1).
- Empirical batch loss `empiricalImageLoss` (Eq. (4)), unbiasedness
  `expected_empiricalImageLoss`, exact population expectation
  `expected_sampleImageLoss_eq_population`, and almost-sure convergence
  `empiricalImageLoss_tendsto_ae` via the strong law of large numbers
  (`ProbabilityTheory.strong_law_ae_real`).
- Case-1 disproof and sharp repair for Corollary 1 (`conference_101719.tex:254`):
  `expected_sample_mse_eq` and `mse_lln_limit_ne_mean_mse` show that the strong-law limit of the
  empirical MSE term exceeds the posterior-mean MSE by `m * sigma_1^2`, while
  `image_vilb_empirical_limit_bound` proves the sharp empirical-limit variational lower bound in
  which the `lam * m * sigma_1^2 / (2 * sigma_2^2)` terms cancel cleanly.

## Main declarations

- `Papers.arxiv_2208_05704.vilb_single_bound`: single-variable variational inference lower
  bound `-E[CE(p(.|z) || q(.|z))] + H(U) <= I(U; Z)`.
- `Papers.arxiv_2208_05704.populationImageLoss` / `image_vilb_population_bound`: population
  image loss and variational inference lower bound (Corollary 1).
- `Papers.arxiv_2208_05704.sampleImageLoss` / `empiricalImageLoss`: per-sample and `N`-sample
  empirical batch objective (Eq. (4)).
- `Papers.arxiv_2208_05704.expected_empiricalImageLoss` /
  `expected_sampleImageLoss_eq_population` / `empiricalImageLoss_tendsto_ae`: unbiasedness,
  exact population expectation, and strong-law almost-sure convergence.
- `Papers.arxiv_2208_05704.expected_sample_mse_eq` / `mse_lln_limit_ne_mean_mse` /
  `image_vilb_empirical_limit_bound`: Case-1 disproof and sharp repair of the LLN limit in
  Corollary 1 (`conference_101719.tex:254`).

## Source correspondence

- `conference_101719.tex` Section II (`\label{empirical obj}`,
  Eq. (4)) and Section III-B (`\label{co1}`, Corollary 1; `\label{true posterior}`, Eq. (11);
  `\label{variational}`, Eq. (12); `\label{mse}`, Eq. (15)).

## Formalization Notes

- See `README.md#formalization-notes` for Eq. (15) (`conference_101719.tex:268`, normalizing
  exponent `sigma_1^m`, proved in `Papers.arxiv_2208_05704.GaussianCrossEntropy`) and
  Corollary 1 (`conference_101719.tex:254`, LLN limit of the empirical MSE term vs. mean-error
  MSE, proved in `expected_sample_mse_eq`, `mse_lln_limit_ne_mean_mse`, and repaired in
  `image_vilb_empirical_limit_bound`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Topology
open scoped ENNReal NNReal Function

namespace Papers.arxiv_2208_05704

section VariationalImageBoundAndEmpiricalLoss

private lemma integral_sum_range_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ j < N, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range N, f j ω) P ∧
      ∫ ω, ∑ j ∈ Finset.range N, f j ω ∂P = ∑ j ∈ Finset.range N, ∫ ω, f j ω ∂P := by
  induction N with
  | zero => simp
  | succ k ih =>
    obtain ⟨hint_k, hsum_k⟩ := ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
    have h_eq : (fun ω ↦ ∑ j ∈ Finset.range (k + 1), f j ω) =
        fun ω ↦ (∑ j ∈ Finset.range k, f j ω) + f k ω :=
      funext fun ω ↦ Finset.sum_range_succ _ _
    refine ⟨h_eq ▸ hint_k.add (hf k (Nat.lt_succ_self k)), ?_⟩
    rw [h_eq, Finset.sum_range_succ, integral_add hint_k (hf k (Nat.lt_succ_self k)), hsum_k]

private lemma integrable_ce_of_dec {𝒵hat : Type*} [MeasurableSpace 𝒵hat] {M : ℕ}
    {P_Zhat : Measure 𝒵hat} [SFinite P_Zhat]
    {p_post p_dec : 𝒵hat → PMF (Fin M)} {κ_post κ_dec : Kernel 𝒵hat (Fin M)}
    [IsMarkovKernel κ_post] (hκ_post : ∀ zhat, κ_post zhat = (p_post zhat).toMeasure)
    (hκ_dec : ∀ zhat, κ_dec zhat = (p_dec zhat).toMeasure)
    (hint : Integrable
      (fun p : 𝒵hat × Fin M ↦ Real.log (((κ_dec p.1).rnDeriv Measure.count p.2).toReal))
      (P_Zhat ⊗ₘ κ_post)) :
    Integrable
      (fun zhat ↦ refCrossEntropy Measure.count (p_post zhat).toMeasure (p_dec zhat).toMeasure)
      P_Zhat := by
  have heq : (fun zhat ↦ -∫ s, Real.log (((κ_dec zhat).rnDeriv Measure.count s).toReal)
        ∂κ_post zhat) =
      fun zhat ↦ refCrossEntropy Measure.count (p_post zhat).toMeasure (p_dec zhat).toMeasure := by
    ext zhat
    rw [← hκ_post zhat, ← hκ_dec zhat, refCrossEntropy_def]
  exact heq ▸ hint.integral_compProd.neg

/-- Single-variable variational inference lower bound (cf. Lemma 1, Eqs. (5)-(8)):
for random variables `(U, Z)` under `P` with posterior disintegration `P_{Z,U} = P_Z (x) kappa_{UZ}`
and variational decoder kernel `q_dec : Kernel Z_hat U`,
`-E_{P_Z}[CE_mu(kappa_{UZ}(z) || q_dec(z))] + H_mu(P_U) <= I(U; Z)`. -/
theorem vilb_single_bound {Ω 𝒰 𝒵hat : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒵hat]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒵hat 𝒰]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → 𝒰) (Z : Ω → 𝒵hat) (hU : Measurable U) (hZ : Measurable Z)
    (μ_U : Measure 𝒰) [SigmaFinite μ_U]
    (κ_UZ q_dec : Kernel 𝒵hat 𝒰) [IsMarkovKernel κ_UZ] [IsMarkovKernel q_dec]
    (hdis : P.map (fun ω ↦ (Z ω, U ω)) = (P.map Z) ⊗ₘ κ_UZ)
    (hac_post : ∀ᵐ z ∂(P.map Z), κ_UZ z ≪ q_dec z)
    (hac_marg : P.map U ≪ μ_U)
    (hac_dec : ∀ z, q_dec z ≪ μ_U)
    (hfin_mi : mutualInfoRV U Z P ≠ ∞)
    (hint_marg : Integrable (llr (P.map U) μ_U) (P.map U))
    (hint_dec : Integrable (fun p : 𝒵hat × 𝒰 ↦ Real.log (((q_dec p.1).rnDeriv μ_U p.2).toReal))
      (P.map (fun ω ↦ (Z ω, U ω)))) :
    -∫ z, refCrossEntropy μ_U (κ_UZ z) (q_dec z) ∂(P.map Z) + refDiffEntropy μ_U (P.map U) ≤
      (mutualInfoRV U Z P).toReal := by
  have hPU_prob : IsProbabilityMeasure (P.map U) :=
    inferInstanceAs (IsProbabilityMeasure (P.map U))
  have hPZ_prob : IsProbabilityMeasure (P.map Z) :=
    inferInstanceAs (IsProbabilityMeasure (P.map Z))
  have hZU_prob : IsProbabilityMeasure (P.map (fun ω ↦ (Z ω, U ω))) :=
    inferInstanceAs (IsProbabilityMeasure (P.map (fun ω ↦ (Z ω, U ω))))
  have hfst : (P.map (fun ω ↦ (Z ω, U ω))).fst = P.map Z := Measure.fst_map_prodMk hZ hU
  have hsnd : (P.map (fun ω ↦ (Z ω, U ω))).snd = P.map U := Measure.snd_map_prodMk hZ hU
  have hswap : (P.map (fun ω ↦ (Z ω, U ω))).map Prod.swap = P.map (fun ω ↦ (U ω, Z ω)) := by
    rw [Measure.map_map measurable_swap (hZ.prodMk hU)]
    rfl
  have hmi_eq :
      mutualInfoRV U Z P = klDiv (P.map (fun ω ↦ (Z ω, U ω))) ((P.map Z).prod (P.map U)) := by
    rw [mutualInfoRV_def, ← hswap, mutualInfo_swap, mutualInfo_def, hfst, hsnd]
  obtain ⟨h_ac_prod, hint_mi⟩ := klDiv_ne_top_iff.mp (hmi_eq ▸ hfin_mi)
  have h_kl_comp : klDiv ((P.map Z) ⊗ₘ κ_UZ) ((P.map Z).prod (P.map U)) ≠ ∞ := by
    rw [← hdis, ← hmi_eq]
    exact hfin_mi
  have h_kl_prod : klDiv ((P.map Z) ⊗ₘ κ_UZ) ((P.map Z) ⊗ₘ Kernel.const 𝒵hat (P.map U)) =
      ∫⁻ z, klDiv (κ_UZ z) (P.map U) ∂(P.map Z) := TauCeti.klDiv_compProd_right
  have h_kl_fin_ae : ∀ᵐ z ∂(P.map Z), klDiv (κ_UZ z) (P.map U) ≠ ∞ := by
    have hlt : ∀ᵐ z ∂(P.map Z), klDiv (κ_UZ z) ((Kernel.const 𝒵hat (P.map U)) z) < ∞ := by
      apply ae_lt_top' (Kernel.measurable_klDiv κ_UZ (Kernel.const 𝒵hat (P.map U))).aemeasurable
      simp only [Kernel.const_apply]
      rw [← h_kl_prod, Measure.compProd_const]
      exact h_kl_comp
    exact hlt.mono fun z hz ↦ hz.ne
  have h_ac_marg_ae : ∀ᵐ z ∂(P.map Z), κ_UZ z ≪ P.map U :=
    h_kl_fin_ae.mono fun z hz ↦ (klDiv_ne_top_iff.mp hz).1
  have h_chain_ae : ∀ᵐ z ∂(P.map Z),
      llr (κ_UZ z) (q_dec z) + llr (q_dec z) μ_U =ᵐ[κ_UZ z]
        llr (κ_UZ z) (P.map U) + llr (P.map U) μ_U := by
    filter_upwards [hac_post, h_ac_marg_ae] with z hz_dec hz_marg
    have h1 := TauCeti.llr_add_llr hz_dec (hz_dec.trans (hac_dec z))
    have h2 := TauCeti.llr_add_llr hz_marg (hz_marg.trans hac_marg)
    filter_upwards [h1, h2] with u hu1 hu2
    exact hu1.trans hu2.symm
  have h_int_llr_marg_ae : ∀ᵐ z ∂(P.map Z), Integrable (llr (κ_UZ z) (P.map U)) (κ_UZ z) :=
    h_kl_fin_ae.mono fun z hz ↦ (klDiv_ne_top_iff.mp hz).2
  have h_int_dec_fib : ∀ᵐ z ∂(P.map Z),
      Integrable (fun u ↦ Real.log (((q_dec z).rnDeriv μ_U u).toReal)) (κ_UZ z) := by
    have hint_dec' : Integrable
        (fun p : 𝒵hat × 𝒰 ↦ Real.log (((q_dec p.1).rnDeriv μ_U p.2).toReal))
        ((P.map Z) ⊗ₘ κ_UZ) := hdis ▸ hint_dec
    exact ((Measure.integrable_compProd_iff hint_dec'.1).mp hint_dec').1
  have h_snd_eq : κ_UZ ∘ₘ (P.map Z) = P.map U := by
    rw [← Measure.snd_compProd, ← hdis, hsnd]
  have hint_pmarg_prod : Integrable (fun p : 𝒵hat × 𝒰 ↦ llr (P.map U) μ_U p.2)
      ((P.map Z) ⊗ₘ κ_UZ) := by
    refine (Measure.integrable_compProd_snd_iff ?_).mpr ?_
    · rw [h_snd_eq]
      exact hint_marg.1
    · rw [h_snd_eq]
      exact hint_marg
  have h_int_pmarg_fib : ∀ᵐ z ∂(P.map Z), Integrable (llr (P.map U) μ_U) (κ_UZ z) :=
    ((Measure.integrable_compProd_iff hint_pmarg_prod.1).mp hint_pmarg_prod).1
  have h_fib_ineq : ∀ᵐ z ∂(P.map Z),
      -refCrossEntropy μ_U (κ_UZ z) (q_dec z) - ∫ u, llr (P.map U) μ_U u ∂(κ_UZ z) ≤
        (klDiv (κ_UZ z) (P.map U)).toReal := by
    filter_upwards [hac_post, h_ac_marg_ae, h_chain_ae, h_int_llr_marg_ae, h_int_dec_fib,
      h_int_pmarg_fib] with z hz_dec hz_marg hch hint1 hint2 hint3
    have hint_dec_llr : Integrable (llr (q_dec z) μ_U) (κ_UZ z) :=
      (llr_def (q_dec z) μ_U).symm ▸ hint2
    have hint_lhs : Integrable (llr (κ_UZ z) (q_dec z) + llr (q_dec z) μ_U) (κ_UZ z) :=
      (integrable_congr hch).mpr (hint1.add hint3)
    have hint_kl_dec : Integrable (llr (κ_UZ z) (q_dec z)) (κ_UZ z) := by
      simpa using hint_lhs.sub hint_dec_llr
    have h_nonneg : 0 ≤ ∫ u, llr (κ_UZ z) (q_dec z) u ∂(κ_UZ z) := by
      simpa only [probReal_univ, add_sub_cancel_right] using
        integral_llr_add_sub_measure_univ_nonneg hz_dec hint_kl_dec
    have h_int_eq := integral_congr_ae hch
    rw [Pi.add_def, Pi.add_def, integral_add hint_kl_dec hint_dec_llr,
      integral_add hint1 hint3] at h_int_eq
    have h_kl_val :
        (klDiv (κ_UZ z) (P.map U)).toReal = ∫ u, llr (κ_UZ z) (P.map U) u ∂(κ_UZ z) := by
      rw [klDiv_of_ac_of_integrable hz_marg hint1,
        ENNReal.toReal_ofReal (integral_llr_add_sub_measure_univ_nonneg hz_marg hint1)]
      simp only [probReal_univ, add_sub_cancel_right]
    have h_ce_val :
        ∫ u, llr (q_dec z) μ_U u ∂(κ_UZ z) = -refCrossEntropy μ_U (κ_UZ z) (q_dec z) := by
      simp [refCrossEntropy_def, llr_def]
    rw [← h_kl_val, h_ce_val] at h_int_eq
    have h_nonneg' : 0 ≤ ∫ a, llr (κ_UZ z) (q_dec z) a ∂(κ_UZ z) := h_nonneg
    linarith [h_int_eq, h_nonneg']
  have hint_ce_z : Integrable (fun z ↦ -refCrossEntropy μ_U (κ_UZ z) (q_dec z)) (P.map Z) := by
    have hint_dec' : Integrable
        (fun p : 𝒵hat × 𝒰 ↦ Real.log (((q_dec p.1).rnDeriv μ_U p.2).toReal))
        ((P.map Z) ⊗ₘ κ_UZ) := hdis ▸ hint_dec
    simpa [refCrossEntropy_def] using hint_dec'.integral_compProd
  have hint_pmarg_z : Integrable (fun z ↦ ∫ u, llr (P.map U) μ_U u ∂(κ_UZ z)) (P.map Z) :=
    hint_pmarg_prod.integral_compProd
  have hint_kl_z : Integrable (fun z ↦ (klDiv (κ_UZ z) (P.map U)).toReal) (P.map Z) := by
    have h_lint_ne : ∫⁻ z, klDiv (κ_UZ z) ((Kernel.const 𝒵hat (P.map U)) z) ∂(P.map Z) ≠ ∞ := by
      simp only [Kernel.const_apply]
      rw [← h_kl_prod, Measure.compProd_const]
      exact h_kl_comp
    simpa only [Kernel.const_apply] using
      integrable_toReal_of_lintegral_ne_top
        (Kernel.measurable_klDiv κ_UZ (Kernel.const 𝒵hat (P.map U))).aemeasurable h_lint_ne
  have h_int_ineq := integral_mono_ae (hint_ce_z.sub hint_pmarg_z) hint_kl_z h_fib_ineq
  rw [Pi.sub_def, integral_sub hint_ce_z hint_pmarg_z, integral_neg] at h_int_ineq
  have h_marg_term : ∫ z, ∫ u, llr (P.map U) μ_U u ∂(κ_UZ z) ∂(P.map Z) =
      -refDiffEntropy μ_U (P.map U) := by
    have h_snd_map : ((P.map Z) ⊗ₘ κ_UZ).map Prod.snd = P.map U := by
      rw [← Measure.snd, Measure.snd_compProd, h_snd_eq]
    rw [← Measure.integral_compProd hint_pmarg_prod,
      ← integral_map measurable_snd.aemeasurable (h_snd_map ▸ hint_marg.1),
      h_snd_map, refDiffEntropy_def, relDiffEntropy_def,
      TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac_marg,
      TauCeti.potentialEnergy_of_integrable hint_marg]
    simp
  have h_mi_term :
      ∫ z, (klDiv (κ_UZ z) (P.map U)).toReal ∂(P.map Z) = (mutualInfoRV U Z P).toReal := by
    have h_lint : ∫⁻ z, klDiv (κ_UZ z) ((Kernel.const 𝒵hat (P.map U)) z) ∂(P.map Z) =
        mutualInfoRV U Z P := by
      simp only [Kernel.const_apply]
      rw [← h_kl_prod, Measure.compProd_const, ← hdis, ← hmi_eq]
    rw [← h_lint]
    simpa only [Kernel.const_apply] using
      integral_toReal (Kernel.measurable_klDiv κ_UZ (Kernel.const 𝒵hat (P.map U))).aemeasurable
        (h_kl_fin_ae.mono fun z hz ↦ hz.lt_top)
  rw [h_marg_term, h_mi_term] at h_int_ineq
  change -∫ z, refCrossEntropy μ_U (κ_UZ z) (q_dec z) ∂(P.map Z) - -refDiffEntropy μ_U (P.map U) ≤
    (mutualInfoRV U Z P).toReal at h_int_ineq
  linarith [h_int_ineq]

/-- Population image loss function from Corollary 1:
`E_{Z_hat}[CE_count(p_post(Z_hat) || p_dec(Z_hat)) + lam * a * ||mu(Z_hat) - f_psi(Z_hat)||_2^2]`.
-/
noncomputable def populationImageLoss {𝒵hat : Type*} [MeasurableSpace 𝒵hat]
    (P_Zhat : Measure 𝒵hat) {M m : ℕ}
    (p_post p_dec : 𝒵hat → PMF (Fin M))
    (μ f_psi : 𝒵hat → Fin m → ℝ) (lam a : ℝ) : ℝ :=
  ∫ zhat,
    (refCrossEntropy Measure.count (p_post zhat).toMeasure (p_dec zhat).toMeasure +
      lam * a * ∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2) ∂P_Zhat

/-- Definitional unfolding of `populationImageLoss`. -/
lemma populationImageLoss_def {𝒵hat : Type*} [MeasurableSpace 𝒵hat]
    (P_Zhat : Measure 𝒵hat) {M m : ℕ}
    (p_post p_dec : 𝒵hat → PMF (Fin M))
    (μ f_psi : 𝒵hat → Fin m → ℝ) (lam a : ℝ) :
    populationImageLoss P_Zhat p_post p_dec μ f_psi lam a =
      ∫ zhat,
        (refCrossEntropy Measure.count (p_post zhat).toMeasure (p_dec zhat).toMeasure +
          lam * a * ∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2) ∂P_Zhat := rfl

/-- Decomposition of `populationImageLoss` into expected categorical cross-entropy plus
`lam * a` times expected squared Euclidean mean error. -/
theorem populationImageLoss_eq_add {𝒵hat : Type*} [MeasurableSpace 𝒵hat]
    (P_Zhat : Measure 𝒵hat) {M m : ℕ}
    (p_post p_dec : 𝒵hat → PMF (Fin M))
    (μ f_psi : 𝒵hat → Fin m → ℝ) (lam a : ℝ)
    (hint_ce : Integrable
      (fun zhat ↦ refCrossEntropy Measure.count (p_post zhat).toMeasure (p_dec zhat).toMeasure)
      P_Zhat)
    (hint_mse : Integrable (fun zhat ↦ ∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2) P_Zhat) :
    populationImageLoss P_Zhat p_post p_dec μ f_psi lam a =
      (∫ zhat, refCrossEntropy Measure.count (p_post zhat).toMeasure (p_dec zhat).toMeasure
        ∂P_Zhat) +
        lam * a * ∫ zhat, (∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2) ∂P_Zhat := by
  rw [populationImageLoss_def, integral_add hint_ce (hint_mse.const_mul _), integral_const_mul]

/-- **Corollary 1 (`\label{co1}`, population variational inference lower bound for images)**:
Combining the variational inference lower bound (`vilb_single_bound`, Lemma 1 / Theorem 1)
with categorical semantic cross-entropy and the isotropic Gaussian MSE cross-entropy identity
Eq. (15), `miObj >= -populationImageLoss + lam * b + K`. -/
theorem image_vilb_population_bound {𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat] {M m : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated 𝒵hat (Fin M)]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒵hat (Fin m → ℝ)]
    (P_SX : Measure (Fin M × (Fin m → ℝ))) [IsProbabilityMeasure P_SX]
    (κ_en : Kernel (Fin m → ℝ) 𝒵) [IsMarkovKernel κ_en]
    (κ_ch : Kernel 𝒵 𝒵hat) [IsMarkovKernel κ_ch]
    (p_post p_dec : 𝒵hat → PMF (Fin M))
    (κ_post_S κ_dec_S : Kernel 𝒵hat (Fin M))
    [IsMarkovKernel κ_post_S] [IsMarkovKernel κ_dec_S]
    (hκ_post_S : ∀ zhat, κ_post_S zhat = (p_post zhat).toMeasure)
    (hκ_dec_S : ∀ zhat, κ_dec_S zhat = (p_dec zhat).toMeasure)
    (hsub_S : ∀ zhat, (p_post zhat).support ⊆ (p_dec zhat).support)
    (μ f_psi : 𝒵hat → Fin m → ℝ)
    {lam σ₁ σ₂ : ℝ} (hlam : 0 ≤ lam) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (κ_post_X κ_dec_X : Kernel 𝒵hat (Fin m → ℝ))
    [IsMarkovKernel κ_post_X] [IsMarkovKernel κ_dec_X]
    (hκ_post_X : ∀ zhat, κ_post_X zhat = isoGaussianMeasure m (μ zhat) (stdSqNNReal σ₁))
    (hκ_dec_X : ∀ zhat, κ_dec_X zhat = isoGaussianMeasure m (f_psi zhat) (stdSqNNReal σ₂))
    (hdis_S : (jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, ω.1.1)) =
      (channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_S)
    (hdis_X : (jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, ω.1.2)) =
      (channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X)
    (hfin_mi_X : mutualInfoRV (fun ω ↦ ω.1.2) (fun ω ↦ ω.2.2)
      (jointSystemMeasure P_SX κ_en κ_ch) ≠ ∞)
    (hac_X : P_SX.snd ≪ volume)
    (hint_H_X : Integrable (llr P_SX.snd volume) P_SX.snd)
    (hint_dec_S : Integrable
      (fun p : 𝒵hat × Fin M ↦ Real.log (((κ_dec_S p.1).rnDeriv Measure.count p.2).toReal))
      ((jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, ω.1.1))))
    (hint_dec_X : Integrable
      (fun p : 𝒵hat × (Fin m → ℝ) ↦ Real.log (((κ_dec_X p.1).rnDeriv volume p.2).toReal))
      ((jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, ω.1.2)))) :
    -populationImageLoss (channelOutputMarginal P_SX κ_en κ_ch) p_post p_dec μ f_psi lam
        (1 / (2 * σ₂ ^ 2)) +
      lam * (-(m : ℝ) / 2 * Real.log (2 * Real.pi) - (m : ℝ) * Real.log σ₂ -
        (m : ℝ) * σ₁ ^ 2 / (2 * σ₂ ^ 2)) +
      (refDiffEntropy Measure.count P_SX.fst + lam * refDiffEntropy volume P_SX.snd) ≤
      miObj P_SX κ_en κ_ch lam := by
  have hv₁ : stdSqNNReal σ₁ ≠ 0 := stdSqNNReal_ne_zero hσ₁.ne'
  have hv₂ : stdSqNNReal σ₂ ≠ 0 := stdSqNNReal_ne_zero hσ₂.ne'
  have hPZ_prob : IsProbabilityMeasure (channelOutputMarginal P_SX κ_en κ_ch) :=
    inferInstanceAs
      (IsProbabilityMeasure ((jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ ω.2.2)))
  have hfin_mi_S :
      mutualInfoRV (fun ω ↦ ω.1.1) (fun ω ↦ ω.2.2)
        (jointSystemMeasure P_SX κ_en κ_ch) ≠ ∞ := by
    rw [mutualInfoRV_def, ← mutualInfo_swap]
    exact mutualInfo_ne_top_of_finite_right _
  have hint_H_S : Integrable (llr P_SX.fst Measure.count) P_SX.fst := Integrable.of_finite
  have hint_ce := integrable_ce_of_dec hκ_post_S hκ_dec_S (hdis_S ▸ hint_dec_S)
  have hint_mse : Integrable (fun zhat ↦ ∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2)
      (channelOutputMarginal P_SX κ_en κ_ch) := by
    have hint_dec_X' : Integrable
        (fun p : 𝒵hat × (Fin m → ℝ) ↦ Real.log (((κ_dec_X p.1).rnDeriv volume p.2).toReal))
        ((channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X) := hdis_X ▸ hint_dec_X
    have hce_X : Integrable
        (fun zhat ↦ refCrossEntropy volume (κ_post_X zhat) (κ_dec_X zhat))
        (channelOutputMarginal P_SX κ_en κ_ch) := by
      simpa [refCrossEntropy_def] using hint_dec_X'.integral_compProd.neg
    let b : ℝ := -(m : ℝ) / 2 * Real.log (2 * Real.pi) - (m : ℝ) * Real.log σ₂ -
      (m : ℝ) * σ₁ ^ 2 / (2 * σ₂ ^ 2)
    have h2 : Integrable
        (fun zhat ↦ (2 * σ₂ ^ 2) * (refCrossEntropy volume (κ_post_X zhat) (κ_dec_X zhat) + b))
        (channelOutputMarginal P_SX κ_en κ_ch) :=
      (hce_X.add (integrable_const b)).const_mul (2 * σ₂ ^ 2)
    have heq : (fun zhat ↦
          (2 * σ₂ ^ 2) * (refCrossEntropy volume (κ_post_X zhat) (κ_dec_X zhat) + b)) =
        fun zhat ↦ ∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2 := by
      ext zhat
      rw [hκ_post_X zhat, hκ_dec_X zhat,
        gaussian_refCrossEntropy_eq_mse (μ zhat) (f_psi zhat) hσ₁ hσ₂]
      dsimp only [b]
      have hσ₂_ne : 2 * σ₂ ^ 2 ≠ 0 := by positivity
      field_simp [hσ₂_ne]
      ring
    exact heq ▸ h2
  have hac_S : P_SX.fst ≪ (Measure.count : Measure (Fin M)) := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
    simp [Measure.count_eq_zero_iff.mp hs0]
  have h_ac_post_S : ∀ zhat, κ_post_S zhat ≪ κ_dec_S zhat := by
    intro zhat
    rw [hκ_post_S, hκ_dec_S]
    refine Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_
    rw [(p_post zhat).toMeasure_apply hs]
    simp only [tsum_eq_zero_iff]
    intro x
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx]
      by_cases hpx : p_post zhat x = 0
      · exact hpx
      · have hqx : p_dec zhat x ≠ 0 :=
          hsub_S zhat ((p_post zhat).mem_support_iff x |>.2 hpx)
        have hq0 : (p_dec zhat).toMeasure {x} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr hx) hqs
        rw [(p_dec zhat).toMeasure_apply_singleton x (measurableSet_singleton x)] at hq0
        exact absurd hq0 hqx
    · exact Set.indicator_of_notMem hx _
  have h_ac_post_X : ∀ zhat, κ_post_X zhat ≪ κ_dec_X zhat := by
    intro zhat
    rw [hκ_post_X, hκ_dec_X]
    refine (isoGaussianMeasure_absolutelyContinuous m (μ zhat) hv₁).trans ?_
    rw [isoGaussianMeasure_eq_withDensity m (f_psi zhat) hv₂]
    refine withDensity_absolutelyContinuous'
      (measurable_isoGaussianPDF m (f_psi zhat) _).aemeasurable ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [isoGaussianPDF_eq_ofReal, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact isoGaussianPDFReal_pos m (f_psi zhat) hv₂ x
  have h_vilb_S := vilb_single_bound (jointSystemMeasure P_SX κ_en κ_ch)
    (fun ω ↦ ω.1.1) (fun ω ↦ ω.2.2) measurable_fst.fst measurable_snd.snd
    Measure.count κ_post_S κ_dec_S hdis_S (ae_of_all _ h_ac_post_S)
    (by simp [jointSystemMeasure_map_S, hac_S])
    (fun zhat ↦ by
      refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
      simp [Measure.count_eq_zero_iff.mp hs0])
    hfin_mi_S
    (by rw [jointSystemMeasure_map_S]; exact hint_H_S)
    hint_dec_S
  have h_vilb_X := vilb_single_bound (jointSystemMeasure P_SX κ_en κ_ch)
    (fun ω ↦ ω.1.2) (fun ω ↦ ω.2.2) (measurable_snd.comp measurable_fst) measurable_snd.snd
    volume κ_post_X κ_dec_X hdis_X (ae_of_all _ h_ac_post_X)
    (by simp [jointSystemMeasure_map_X, hac_X])
    (fun zhat ↦ by
      rw [hκ_dec_X]
      exact isoGaussianMeasure_absolutelyContinuous m (f_psi zhat) hv₂)
    hfin_mi_X
    (by simp only [jointSystemMeasure_map_X]; exact hint_H_X)
    hint_dec_X
  rw [jointSystemMeasure_map_S] at h_vilb_S
  rw [jointSystemMeasure_map_X] at h_vilb_X
  change -∫ zhat, refCrossEntropy Measure.count (κ_post_S zhat) (κ_dec_S zhat)
      ∂channelOutputMarginal P_SX κ_en κ_ch + refDiffEntropy Measure.count P_SX.fst ≤
    (mutualInfoRV (fun ω ↦ ω.1.1) (fun ω ↦ ω.2.2)
      (jointSystemMeasure P_SX κ_en κ_ch)).toReal at h_vilb_S
  change -∫ zhat, refCrossEntropy volume (κ_post_X zhat) (κ_dec_X zhat)
      ∂channelOutputMarginal P_SX κ_en κ_ch + refDiffEntropy volume P_SX.snd ≤
    (mutualInfoRV (fun ω ↦ ω.1.2) (fun ω ↦ ω.2.2)
      (jointSystemMeasure P_SX κ_en κ_ch)).toReal at h_vilb_X
  have h_vilb_X_mul : lam *
      (-∫ zhat, refCrossEntropy volume (κ_post_X zhat) (κ_dec_X zhat)
        ∂channelOutputMarginal P_SX κ_en κ_ch + refDiffEntropy volume P_SX.snd) ≤
      lam * (mutualInfoRV (fun ω ↦ ω.1.2) (fun ω ↦ ω.2.2)
        (jointSystemMeasure P_SX κ_en κ_ch)).toReal :=
    mul_le_mul_of_nonneg_left h_vilb_X hlam
  simp_rw [hκ_post_S, hκ_dec_S] at h_vilb_S
  simp_rw [hκ_post_X, hκ_dec_X] at h_vilb_X_mul
  rw [gaussian_expected_neg_crossEntropy_eq_mse
      (channelOutputMarginal P_SX κ_en κ_ch) μ f_psi hσ₁ hσ₂ hint_mse] at h_vilb_X_mul
  rw [populationImageLoss_eq_add
      (channelOutputMarginal P_SX κ_en κ_ch) p_post p_dec μ f_psi lam (1 / (2 * σ₂ ^ 2))
      hint_ce hint_mse, miObj_def]
  linarith

/-- Single-sample image loss term inside Eq. (4):
`sum_{s : Fin M} -p_s(s) * log(p_de_s(s)) + lam * sum_{i : Fin m} (x_i - f_psi_z_i)^2`. -/
noncomputable def sampleImageLoss {M m : ℕ}
    (p_s p_de_s : Fin M → ℝ) (x f_psi_z : Fin m → ℝ) (lam : ℝ) : ℝ :=
  (∑ s : Fin M, -p_s s * Real.log (p_de_s s)) +
    lam * ∑ i : Fin m, (x i - f_psi_z i) ^ 2

/-- Definitional unfolding of `sampleImageLoss`. -/
lemma sampleImageLoss_def {M m : ℕ}
    (p_s p_de_s : Fin M → ℝ) (x f_psi_z : Fin m → ℝ) (lam : ℝ) :
    sampleImageLoss p_s p_de_s x f_psi_z lam =
      (∑ s : Fin M, -p_s s * Real.log (p_de_s s)) +
        lam * ∑ i : Fin m, (x i - f_psi_z i) ^ 2 := rfl

/-- Empirical batch objective `L(theta, phi, psi; X^N, S^N)` from Eq. (4):
`(1 / N) * sum_{j=1}^N [ sum_{m=1}^M -p(s_j=m|zhat_j) log p_{de,s}(shat_j=m|zhat_j, phi) +
  lam * ||x_j - f_psi(zhat_j)||_2^2 ]`. -/
noncomputable def empiricalImageLoss {N M m : ℕ}
    (p_s p_de_s : Fin N → Fin M → ℝ) (x f_psi_z : Fin N → Fin m → ℝ) (lam : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, sampleImageLoss (p_s j) (p_de_s j) (x j) (f_psi_z j) lam

/-- Definitional unfolding of `empiricalImageLoss`. -/
lemma empiricalImageLoss_def {N M m : ℕ}
    (p_s p_de_s : Fin N → Fin M → ℝ) (x f_psi_z : Fin N → Fin m → ℝ) (lam : ℝ) :
    empiricalImageLoss p_s p_de_s x f_psi_z lam =
      (1 / (N : ℝ)) * ∑ j : Fin N,
        ((∑ s : Fin M, -p_s j s * Real.log (p_de_s j s)) +
          lam * ∑ i : Fin m, (x j i - f_psi_z j i) ^ 2) := rfl

/-- Rewrite `empiricalImageLoss` on `Fin N` as a `Finset.range N` average divided by `N`. -/
theorem empiricalImageLoss_eq_sum_range {N M m : ℕ}
    (p_s p_de_s : ℕ → Fin M → ℝ) (x f_psi_z : ℕ → Fin m → ℝ) (lam : ℝ) :
    empiricalImageLoss (fun j : Fin N ↦ p_s j.1) (fun j : Fin N ↦ p_de_s j.1)
        (fun j : Fin N ↦ x j.1) (fun j : Fin N ↦ f_psi_z j.1) lam =
      (∑ j ∈ Finset.range N, sampleImageLoss (p_s j) (p_de_s j) (x j) (f_psi_z j) lam) /
        (N : ℝ) := by
  rw [empiricalImageLoss, Fin.sum_univ_eq_sum_range (fun j ↦
    sampleImageLoss (p_s j) (p_de_s j) (x j) (f_psi_z j) lam), one_div_mul_eq_div]

/-- Unbiasedness of `empiricalImageLoss` for identically distributed samples: for `0 < N`, the
expectation of the `N`-sample empirical batch objective equals the single-sample expected loss. -/
theorem expected_empiricalImageLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N M m : ℕ} (hN : 0 < N)
    (p_s p_de_s : ℕ → Ω → Fin M → ℝ) (x f_psi_z : ℕ → Ω → Fin m → ℝ) (lam : ℝ)
    (hint : Integrable
      (fun ω ↦ sampleImageLoss (p_s 0 ω) (p_de_s 0 ω) (x 0 ω) (f_psi_z 0 ω) lam) P)
    (hident : ∀ j, IdentDistrib
      (fun ω ↦ sampleImageLoss (p_s j ω) (p_de_s j ω) (x j ω) (f_psi_z j ω) lam)
      (fun ω ↦ sampleImageLoss (p_s 0 ω) (p_de_s 0 ω) (x 0 ω) (f_psi_z 0 ω) lam) P P) :
    ∫ ω, empiricalImageLoss (fun j : Fin N ↦ p_s j.1 ω) (fun j : Fin N ↦ p_de_s j.1 ω)
        (fun j : Fin N ↦ x j.1 ω) (fun j : Fin N ↦ f_psi_z j.1 ω) lam ∂P =
      ∫ ω, sampleImageLoss (p_s 0 ω) (p_de_s 0 ω) (x 0 ω) (f_psi_z 0 ω) lam ∂P := by
  have h_eq : (fun ω ↦ empiricalImageLoss (fun j : Fin N ↦ p_s j.1 ω)
      (fun j : Fin N ↦ p_de_s j.1 ω) (fun j : Fin N ↦ x j.1 ω)
      (fun j : Fin N ↦ f_psi_z j.1 ω) lam) =
      fun ω ↦ (N : ℝ)⁻¹ *
        ∑ j ∈ Finset.range N, sampleImageLoss (p_s j ω) (p_de_s j ω) (x j ω) (f_psi_z j ω) lam := by
    ext ω
    rw [empiricalImageLoss_eq_sum_range (fun j ↦ p_s j ω) (fun j ↦ p_de_s j ω)
      (fun j ↦ x j ω) (fun j ↦ f_psi_z j ω) lam, div_eq_inv_mul]
  rw [h_eq, integral_const_mul,
    (integral_sum_range_eq N _ fun j _ ↦ (hident j).integrable_iff.mpr hint).2]
  simp_rw [fun j ↦ (hident j).integral_eq]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

/-- Exact single-sample population expectation of `sampleImageLoss` when `Z_hat ~ P_Zhat` and
`X | Z_hat = zhat ~ N(mu(zhat), sigma_1^2 I_m)` with weight `lam * a`:
`E[sampleImageLoss] = populationImageLoss + lam * a * m * sigma_1^2`. -/
theorem expected_sampleImageLoss_eq_population {𝒵hat : Type*} [MeasurableSpace 𝒵hat]
    (P_Zhat : Measure 𝒵hat) [IsProbabilityMeasure P_Zhat] {M m : ℕ}
    (p_post p_dec : 𝒵hat → PMF (Fin M))
    (μ f_psi : 𝒵hat → Fin m → ℝ)
    {lam a : ℝ} (σ₁ : ℝ)
    (κ_X : Kernel 𝒵hat (Fin m → ℝ)) [IsMarkovKernel κ_X]
    (hκ_X : ∀ zhat, κ_X zhat = isoGaussianMeasure m (μ zhat) (stdSqNNReal σ₁))
    (hint_int : Integrable
      (fun zx : 𝒵hat × (Fin m → ℝ) ↦
        sampleImageLoss (fun s ↦ (p_post zx.1 s).toReal) (fun s ↦ (p_dec zx.1 s).toReal)
          zx.2 (f_psi zx.1) (lam * a))
      (P_Zhat ⊗ₘ κ_X)) :
    ∫ zx, sampleImageLoss (fun s ↦ (p_post zx.1 s).toReal) (fun s ↦ (p_dec zx.1 s).toReal)
        zx.2 (f_psi zx.1) (lam * a) ∂(P_Zhat ⊗ₘ κ_X) =
      populationImageLoss P_Zhat p_post p_dec μ f_psi lam a +
        lam * a * (m : ℝ) * σ₁ ^ 2 := by
  rw [Measure.integral_compProd hint_int]
  have h1_eq :
      (fun zhat ↦ ∫ x, sampleImageLoss (fun s ↦ (p_post zhat s).toReal)
        (fun s ↦ (p_dec zhat s).toReal) x (f_psi zhat) (lam * a) ∂κ_X zhat) =
      fun zhat ↦
        (refCrossEntropy Measure.count (p_post zhat).toMeasure (p_dec zhat).toMeasure +
          lam * a * ∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2) +
          lam * a * (m : ℝ) * σ₁ ^ 2 := by
    ext zhat
    rw [hκ_X zhat]
    simp_rw [sampleImageLoss_def]
    have hint_sq := integrable_sum_sq_isoGaussianMeasure m (μ zhat) (f_psi zhat) (stdSqNNReal σ₁)
    rw [integral_add (integrable_const _) (hint_sq.const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_sum_sq_isoGaussianMeasure, coe_stdSqNNReal,
      categorical_refCrossEntropy_eq_sum (p_post zhat) (p_dec zhat)]
    ring
  rw [h1_eq]
  have hint_z : Integrable
      (fun zhat ↦ refCrossEntropy Measure.count (p_post zhat).toMeasure (p_dec zhat).toMeasure +
        lam * a * ∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2) P_Zhat := by
    have h1 := hint_int.integral_compProd
    simp only [Kernel.prodMkLeft_apply, Kernel.const_apply] at h1
    rw [h1_eq] at h1
    have h2 := h1.sub (integrable_const (lam * a * (m : ℝ) * σ₁ ^ 2))
    simp only [Pi.sub_def, add_sub_cancel_right] at h2
    exact h2
  rw [integral_add hint_z (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, populationImageLoss_def]

/-- Exact population expectation of the sample squared Euclidean error `||X - f_psi(Z_hat)||_2^2`
when `X | Z_hat = zhat ~ N(mu(zhat), sigma_1^2 I_m)`:
`E[||X - f_psi(Z_hat)||_2^2] = E[||mu(Z_hat) - f_psi(Z_hat)||_2^2] + m * sigma_1^2`. -/
theorem expected_sample_mse_eq {𝒵hat : Type*} [MeasurableSpace 𝒵hat]
    (P_Zhat : Measure 𝒵hat) [IsProbabilityMeasure P_Zhat] {m : ℕ}
    (μ f_psi : 𝒵hat → Fin m → ℝ) (σ₁ : ℝ)
    (κ_X : Kernel 𝒵hat (Fin m → ℝ)) [IsMarkovKernel κ_X]
    (hκ_X : ∀ zhat, κ_X zhat = isoGaussianMeasure m (μ zhat) (stdSqNNReal σ₁))
    (hint_int : Integrable
      (fun zx : 𝒵hat × (Fin m → ℝ) ↦ ∑ i : Fin m, (zx.2 i - f_psi zx.1 i) ^ 2)
      (P_Zhat ⊗ₘ κ_X)) :
    ∫ zx, (∑ i : Fin m, (zx.2 i - f_psi zx.1 i) ^ 2) ∂(P_Zhat ⊗ₘ κ_X) =
      (∫ zhat, (∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2) ∂P_Zhat) +
        (m : ℝ) * σ₁ ^ 2 := by
  rw [Measure.integral_compProd hint_int]
  have h1_eq : (fun zhat ↦ ∫ x, (∑ i : Fin m, (x i - f_psi zhat i) ^ 2) ∂κ_X zhat) =
      fun zhat ↦ (∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2) + (m : ℝ) * σ₁ ^ 2 := by
    ext zhat
    rw [hκ_X zhat, integral_sum_sq_isoGaussianMeasure, coe_stdSqNNReal]
    ring
  rw [h1_eq]
  have hint_z : Integrable (fun zhat ↦ ∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2) P_Zhat := by
    have h1 := hint_int.integral_compProd
    simp only [Kernel.prodMkLeft_apply, Kernel.const_apply] at h1
    rw [h1_eq] at h1
    have h2 := h1.sub (integrable_const ((m : ℝ) * σ₁ ^ 2))
    simp only [Pi.sub_def, add_sub_cancel_right] at h2
    exact h2
  rw [integral_add hint_z (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Case-1 disproof for the LLN identification in Corollary 1 (`conference_101719.tex:254`):
for every `m > 0` and posterior standard deviation `sigma_1 > 0`, the strong-law limit
`E[||X - f_psi(Z_hat)||_2^2]` of the empirical MSE term does not equal the posterior-mean MSE
`E[||mu(Z_hat) - f_psi(Z_hat)||_2^2]` (it is strictly larger by `m * sigma_1^2 > 0`). -/
theorem mse_lln_limit_ne_mean_mse {𝒵hat : Type*} [MeasurableSpace 𝒵hat]
    (P_Zhat : Measure 𝒵hat) [IsProbabilityMeasure P_Zhat] {m : ℕ} (hm : 0 < m)
    (μ f_psi : 𝒵hat → Fin m → ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    (κ_X : Kernel 𝒵hat (Fin m → ℝ)) [IsMarkovKernel κ_X]
    (hκ_X : ∀ zhat, κ_X zhat = isoGaussianMeasure m (μ zhat) (stdSqNNReal σ₁))
    (hint_int : Integrable
      (fun zx : 𝒵hat × (Fin m → ℝ) ↦ ∑ i : Fin m, (zx.2 i - f_psi zx.1 i) ^ 2)
      (P_Zhat ⊗ₘ κ_X)) :
    ∫ zx, (∑ i : Fin m, (zx.2 i - f_psi zx.1 i) ^ 2) ∂(P_Zhat ⊗ₘ κ_X) ≠
      ∫ zhat, (∑ i : Fin m, (μ zhat i - f_psi zhat i) ^ 2) ∂P_Zhat := by
  rw [expected_sample_mse_eq P_Zhat μ f_psi σ₁ κ_X hκ_X hint_int]
  have hpos : 0 < (m : ℝ) * σ₁ ^ 2 := by positivity
  linarith

/-- **Sharp empirical-limit repair of Corollary 1 (`conference_101719.tex:254`)**:
Combining `image_vilb_population_bound` with `expected_sampleImageLoss_eq_population` at
`a = 1 / (2 * sigma_2^2)`, the `lam * m * sigma_1^2 / (2 * sigma_2^2)` shift between the
empirical-MSE LLN limit and the posterior-mean MSE cancels identically with the `-m * sigma_1^2 /
(2 * sigma_2^2)` term in `b`, yielding a variational lower bound directly in terms of the
single-sample empirical loss expectation with constant `-(m/2) log(2 pi) - m log(sigma_2)`. -/
theorem image_vilb_empirical_limit_bound {𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat] {M m : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated 𝒵hat (Fin M)]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒵hat (Fin m → ℝ)]
    (P_SX : Measure (Fin M × (Fin m → ℝ))) [IsProbabilityMeasure P_SX]
    (κ_en : Kernel (Fin m → ℝ) 𝒵) [IsMarkovKernel κ_en]
    (κ_ch : Kernel 𝒵 𝒵hat) [IsMarkovKernel κ_ch]
    (p_post p_dec : 𝒵hat → PMF (Fin M))
    (κ_post_S κ_dec_S : Kernel 𝒵hat (Fin M))
    [IsMarkovKernel κ_post_S] [IsMarkovKernel κ_dec_S]
    (hκ_post_S : ∀ zhat, κ_post_S zhat = (p_post zhat).toMeasure)
    (hκ_dec_S : ∀ zhat, κ_dec_S zhat = (p_dec zhat).toMeasure)
    (hsub_S : ∀ zhat, (p_post zhat).support ⊆ (p_dec zhat).support)
    (μ f_psi : 𝒵hat → Fin m → ℝ)
    {lam σ₁ σ₂ : ℝ} (hlam : 0 ≤ lam) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (κ_post_X κ_dec_X : Kernel 𝒵hat (Fin m → ℝ))
    [IsMarkovKernel κ_post_X] [IsMarkovKernel κ_dec_X]
    (hκ_post_X : ∀ zhat, κ_post_X zhat = isoGaussianMeasure m (μ zhat) (stdSqNNReal σ₁))
    (hκ_dec_X : ∀ zhat, κ_dec_X zhat = isoGaussianMeasure m (f_psi zhat) (stdSqNNReal σ₂))
    (hdis_S : (jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, ω.1.1)) =
      (channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_S)
    (hdis_X : (jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, ω.1.2)) =
      (channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X)
    (hfin_mi_X : mutualInfoRV (fun ω ↦ ω.1.2) (fun ω ↦ ω.2.2)
      (jointSystemMeasure P_SX κ_en κ_ch) ≠ ∞)
    (hac_X : P_SX.snd ≪ volume)
    (hint_H_X : Integrable (llr P_SX.snd volume) P_SX.snd)
    (hint_dec_S : Integrable
      (fun p : 𝒵hat × Fin M ↦ Real.log (((κ_dec_S p.1).rnDeriv Measure.count p.2).toReal))
      ((jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, ω.1.1))))
    (hint_dec_X : Integrable
      (fun p : 𝒵hat × (Fin m → ℝ) ↦ Real.log (((κ_dec_X p.1).rnDeriv volume p.2).toReal))
      ((jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, ω.1.2)))) :
    -∫ zx, sampleImageLoss (fun s ↦ (p_post zx.1 s).toReal) (fun s ↦ (p_dec zx.1 s).toReal)
          zx.2 (f_psi zx.1) (lam * (1 / (2 * σ₂ ^ 2)))
        ∂((channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X) +
      lam * (-(m : ℝ) / 2 * Real.log (2 * Real.pi) - (m : ℝ) * Real.log σ₂) +
      (refDiffEntropy Measure.count P_SX.fst + lam * refDiffEntropy volume P_SX.snd) ≤
      miObj P_SX κ_en κ_ch lam := by
  have hPZ_prob : IsProbabilityMeasure (channelOutputMarginal P_SX κ_en κ_ch) :=
    inferInstanceAs
      (IsProbabilityMeasure ((jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ ω.2.2)))
  have hv₁ : stdSqNNReal σ₁ ≠ 0 := stdSqNNReal_ne_zero hσ₁.ne'
  have hv₂ : stdSqNNReal σ₂ ≠ 0 := stdSqNNReal_ne_zero hσ₂.ne'
  have hint_ce := integrable_ce_of_dec hκ_post_S hκ_dec_S (hdis_S ▸ hint_dec_S)
  have hint_ce_prod : Integrable
      (fun zx : 𝒵hat × (Fin m → ℝ) ↦
        ∑ s : Fin M, -(p_post zx.1 s).toReal * Real.log (p_dec zx.1 s).toReal)
      ((channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X) := by
    have hfst_map : ((channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X).map Prod.fst =
        channelOutputMarginal P_SX κ_en κ_ch := by
      rw [← Measure.fst, Measure.fst_compProd]
    have h1 : Integrable
        (fun zx : 𝒵hat × (Fin m → ℝ) ↦
          refCrossEntropy Measure.count (p_post zx.1).toMeasure (p_dec zx.1).toMeasure)
        ((channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X) :=
      (integrable_map_measure (hfst_map.symm ▸ hint_ce.1) measurable_fst.aemeasurable).mp
        (hfst_map.symm ▸ hint_ce)
    have heq : (fun zx : 𝒵hat × (Fin m → ℝ) ↦
          refCrossEntropy Measure.count (p_post zx.1).toMeasure (p_dec zx.1).toMeasure) =
        fun zx ↦ ∑ s : Fin M, -(p_post zx.1 s).toReal * Real.log (p_dec zx.1 s).toReal := by
      ext zx
      exact categorical_refCrossEntropy_eq_sum (p_post zx.1) (p_dec zx.1)
    exact heq ▸ h1
  have hint_sq_prod : Integrable
      (fun zx : 𝒵hat × (Fin m → ℝ) ↦ ∑ i : Fin m, (zx.2 i - f_psi zx.1 i) ^ 2)
      ((channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X) := by
    have hf_coord : ∀ i : Fin m, Measurable fun zhat ↦ f_psi zhat i := by
      intro i
      have hsm : StronglyMeasurable fun zhat ↦ ∫ x, x i ∂κ_dec_X zhat :=
        StronglyMeasurable.integral_kernel_prod_right
          (f := fun (_ : 𝒵hat) (x : Fin m → ℝ) ↦ x i)
          ((continuous_apply i).stronglyMeasurable.comp_measurable measurable_snd)
      have heq : (fun zhat ↦ ∫ x, x i ∂κ_dec_X zhat) = fun zhat ↦ f_psi zhat i := by
        ext zhat
        rw [hκ_dec_X zhat, integral_coord_isoGaussianMeasure]
      exact (heq ▸ hsm).measurable
    let g : 𝒵hat × (Fin m → ℝ) → ℝ := fun zx ↦
      -(m : ℝ) / 2 * Real.log (2 * Real.pi) - (m : ℝ) * Real.log σ₂ -
        (1 / (2 * σ₂ ^ 2)) * ∑ i : Fin m, (zx.2 i - f_psi zx.1 i) ^ 2
    have hg_meas : Measurable g := by
      refine measurable_const.sub (measurable_const.mul ?_)
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact (((measurable_pi_apply i).comp measurable_snd).sub
        ((hf_coord i).comp measurable_fst)).pow_const 2
    have hint_dec_X' : Integrable
        (fun p : 𝒵hat × (Fin m → ℝ) ↦ Real.log (((κ_dec_X p.1).rnDeriv volume p.2).toReal))
        ((channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X) := hdis_X ▸ hint_dec_X
    set f' := hint_dec_X'.1.mk
    have hf'_meas : Measurable f' := hint_dec_X'.1.stronglyMeasurable_mk.measurable
    have hf'_ae : (fun p : 𝒵hat × (Fin m → ℝ) ↦
        Real.log (((κ_dec_X p.1).rnDeriv volume p.2).toReal)) =ᵐ[
          (channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X] f' := hint_dec_X'.1.ae_eq_mk
    have hfib : ∀ zhat : 𝒵hat, ∀ᵐ x ∂κ_post_X zhat,
        Real.log (((κ_dec_X zhat).rnDeriv volume x).toReal) = g (zhat, x) := by
      intro zhat
      rw [hκ_post_X zhat, hκ_dec_X zhat]
      filter_upwards [rnDeriv_isoGaussianMeasure_ae m (μ zhat) (f_psi zhat) hv₁ hv₂] with x hx
      rw [hx, toReal_isoGaussianPDF, log_isoGaussianPDFReal_eq (f_psi zhat) hσ₂ x]
    have hae_f'_g : f' =ᵐ[(channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X] g := by
      rw [Filter.EventuallyEq, Measure.ae_compProd_iff (measurableSet_eq_fun hf'_meas hg_meas)]
      filter_upwards [Measure.ae_ae_of_ae_compProd hf'_ae] with zhat hzhat
      filter_upwards [hzhat, hfib zhat] with x hx1 hx2
      exact hx1.symm.trans hx2
    have hint_g : Integrable g ((channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X) :=
      hint_dec_X'.congr (hf'_ae.trans hae_f'_g)
    set c : ℝ := -(m : ℝ) / 2 * Real.log (2 * Real.pi) - (m : ℝ) * Real.log σ₂
    have hlin : Integrable (fun zx : 𝒵hat × (Fin m → ℝ) ↦ (2 * σ₂ ^ 2) * (c - g zx))
        ((channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X) :=
      ((integrable_const c).sub hint_g).const_mul (2 * σ₂ ^ 2)
    have heq : (fun zx : 𝒵hat × (Fin m → ℝ) ↦ (2 * σ₂ ^ 2) * (c - g zx)) =
        fun zx ↦ ∑ i : Fin m, (zx.2 i - f_psi zx.1 i) ^ 2 := by
      ext zx
      dsimp only [g, c]
      have hσ₂_ne : 2 * σ₂ ^ 2 ≠ 0 := by positivity
      field_simp [hσ₂_ne]
      ring
    exact heq ▸ hlin
  have hint_sample : Integrable
      (fun zx : 𝒵hat × (Fin m → ℝ) ↦
        sampleImageLoss (fun s ↦ (p_post zx.1 s).toReal) (fun s ↦ (p_dec zx.1 s).toReal)
          zx.2 (f_psi zx.1) (lam * (1 / (2 * σ₂ ^ 2))))
      ((channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X) :=
    hint_ce_prod.add (hint_sq_prod.const_mul _)
  have hpop := image_vilb_population_bound P_SX κ_en κ_ch p_post p_dec κ_post_S κ_dec_S
    hκ_post_S hκ_dec_S hsub_S μ f_psi hlam hσ₁ hσ₂ κ_post_X κ_dec_X hκ_post_X hκ_dec_X
    hdis_S hdis_X hfin_mi_X hac_X hint_H_X hint_dec_S hint_dec_X
  have hexp := expected_sampleImageLoss_eq_population (channelOutputMarginal P_SX κ_en κ_ch)
    p_post p_dec μ f_psi (lam := lam) (a := 1 / (2 * σ₂ ^ 2)) σ₁ κ_post_X hκ_post_X hint_sample
  have hcancel :
      lam * (1 / (2 * σ₂ ^ 2)) * (m : ℝ) * σ₁ ^ 2 = lam * ((m : ℝ) * σ₁ ^ 2 / (2 * σ₂ ^ 2)) := by
    ring
  linarith

/-- **Almost-sure convergence of the empirical batch objective (Corollary 1, lines 250-256)**:
For i.i.d. sample losses with finite expectation, `empiricalImageLoss` converges almost surely as
`N -> infinity` to the population single-sample expectation by
`ProbabilityTheory.strong_law_ae_real`.
-/
theorem empiricalImageLoss_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M m : ℕ} (p_s p_de_s : ℕ → Ω → Fin M → ℝ) (x f_psi_z : ℕ → Ω → Fin m → ℝ) (lam : ℝ)
    (hint : Integrable
      (fun ω ↦ sampleImageLoss (p_s 0 ω) (p_de_s 0 ω) (x 0 ω) (f_psi_z 0 ω) lam) P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on fun j ω ↦
      sampleImageLoss (p_s j ω) (p_de_s j ω) (x j ω) (f_psi_z j ω) lam))
    (hident : ∀ j, IdentDistrib
      (fun ω ↦ sampleImageLoss (p_s j ω) (p_de_s j ω) (x j ω) (f_psi_z j ω) lam)
      (fun ω ↦ sampleImageLoss (p_s 0 ω) (p_de_s 0 ω) (x 0 ω) (f_psi_z 0 ω) lam) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ empiricalImageLoss (fun j : Fin N ↦ p_s j.1 ω)
        (fun j : Fin N ↦ p_de_s j.1 ω) (fun j : Fin N ↦ x j.1 ω)
        (fun j : Fin N ↦ f_psi_z j.1 ω) lam)
      atTop
      (𝓝 (∫ ω', sampleImageLoss (p_s 0 ω') (p_de_s 0 ω') (x 0 ω') (f_psi_z 0 ω') lam ∂P)) := by
  have hslln := strong_law_ae_real
    (fun j ω ↦ sampleImageLoss (p_s j ω) (p_de_s j ω) (x j ω) (f_psi_z j ω) lam)
    hint hindep hident
  filter_upwards [hslln] with ω hω
  have h_tend_eq :
      (fun N : ℕ ↦ empiricalImageLoss (fun j : Fin N ↦ p_s j.1 ω)
        (fun j : Fin N ↦ p_de_s j.1 ω) (fun j : Fin N ↦ x j.1 ω)
        (fun j : Fin N ↦ f_psi_z j.1 ω) lam) =
      fun N : ℕ ↦
        (∑ j ∈ Finset.range N, sampleImageLoss (p_s j ω) (p_de_s j ω) (x j ω) (f_psi_z j ω) lam) /
          (N : ℝ) :=
    funext fun N ↦ empiricalImageLoss_eq_sum_range (fun j ↦ p_s j ω) (fun j ↦ p_de_s j ω)
      (fun j ↦ x j ω) (fun j ↦ f_psi_z j ω) lam
  rw [h_tend_eq]
  exact hω

end VariationalImageBoundAndEmpiricalLoss

end Papers.arxiv_2208_05704
