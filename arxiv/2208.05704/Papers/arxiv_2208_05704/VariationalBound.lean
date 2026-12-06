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

public import Papers.arxiv_2208_05704.Defs
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Variational Inference Lower Bound (VILB) for Joint Coding-Modulation

This module formalizes Section III-A of Bo, Duan, Shao, and Tao (`arXiv:2208.05704v1`):

- The single-variable Barber-Agakov variational mutual information identity and lower bound
  (Eqs. (5)-(8)), decomposing `I(U; Z_hat)` into
  reference-measure differential entropy `H_mu(U)`, expected decoder cross-entropy
  `E_{p(z_hat)}[CE_mu(p(u | z_hat) || q(u | z_hat))]`, and conditional KL divergence
  `E_{p(z_hat)}[KL(p(u | z_hat) || q(u | z_hat))] >= 0`.
- **Lemma 1** (`variational_lower_bound_lemma`, Eq. (3)): the
  intermediate variational lower bound on `MI-OBJ = I(S; Z_hat) + lam * I(X; Z_hat)` for `lam >= 0`
  and stochastic decoders `q_S` and `q_X`.
- **Theorem 1 (VILB)** (`vilb_theorem`, Eq. (2)): the operational
  variational inference lower bound obtained by expanding the expectation over `p(z_hat)` via the
  Markov chain `S -> X -> Z -> Z_hat` (Eq. (8)).
- **BPSK-AWGN Specialization** (`vilb_bpsk_awgn_theorem`): explicit instantiation of Theorem 1
  for the Bernoulli product BPSK encoder `bpskEncoderKernel` (Eq. (9)) and AWGN
  channel `bpskAwgnChannel`.

## Main declarations

- `Papers.arxiv_2208_05704.barber_agakov_mutualInfo_eq`: exact variational decomposition of
  `(mutualInfoRV U Zhat P).toReal`.
- `Papers.arxiv_2208_05704.barber_agakov_mutualInfo_lower_bound`: Barber-Agakov lower bound
  (Eqs. (5)-(8)).
- `Papers.arxiv_2208_05704.variational_lower_bound_lemma`: Lemma 1 (Eq. (3)).
- `Papers.arxiv_2208_05704.vilb_theorem`: Theorem 1 (VILB, Eq. (2)).
- `Papers.arxiv_2208_05704.vilb_bpsk_awgn_theorem`: BPSK-AWGN specialization of Theorem 1 with
  the discrete codeword expectation expanded as a finite sum over `Fin n -> Bool`.

## Source correspondence

- `conference_101719.tex` Section III-A: Eqs. (5)-(8), Lemma 1 (Eq. (3)),
  and Theorem 1 (Eq. (2)).

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2208_05704

section RadonNikodymHelpers

/-- On a product `μ.prod ν₁ ≪ μ.prod ν₂` with `[IsProbabilityMeasure μ]`, `[SigmaFinite ν₁]`, and
`[SigmaFinite ν₂]`, the Radon-Nikodym derivative agrees almost everywhere with
`(ν₁.rnDeriv ν₂) ∘ Prod.snd`. -/
private lemma rnDeriv_prod_right_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {ν₁ ν₂ : Measure β} [SigmaFinite ν₁] [SigmaFinite ν₂]
    (h_ac : ν₁ ≪ ν₂) :
    (μ.prod ν₁).rnDeriv (μ.prod ν₂) =ᵐ[μ.prod ν₂] fun p ↦ ν₁.rnDeriv ν₂ p.2 := by
  have hwd : μ.prod ν₁ = (μ.prod ν₂).withDensity fun p ↦ ν₁.rnDeriv ν₂ p.2 := by
    have h_eq1 : μ.prod ν₁ = μ.prod (ν₂.withDensity (ν₁.rnDeriv ν₂)) := by
      rw [Measure.withDensity_rnDeriv_eq ν₁ ν₂ h_ac]
    have : SigmaFinite (ν₂.withDensity (ν₁.rnDeriv ν₂)) := by
      rw [← Measure.withDensity_rnDeriv_eq ν₁ ν₂ h_ac]; infer_instance
    rw [h_eq1]
    refine Measure.prod_eq (μ := μ) (ν := ν₂.withDensity (ν₁.rnDeriv ν₂)) fun s t hs ht ↦ ?_
    rw [withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict s t,
      lintegral_prod (fun p : α × β ↦ ν₁.rnDeriv ν₂ p.2)
        ((Measure.measurable_rnDeriv ν₁ ν₂).comp measurable_snd).aemeasurable]
    simp_rw [lintegral_const, Measure.restrict_apply_univ]
    rw [← withDensity_apply _ ht, mul_comm]
  rw [hwd]
  exact Measure.rnDeriv_withDensity (μ.prod ν₂)
    ((Measure.measurable_rnDeriv ν₁ ν₂).comp measurable_snd)

/-- If `q a ≪ ν` for `μ`-almost every `a`, then `μ ⊗ₘ q ≪ μ.prod ν`. -/
private lemma compProd_ac_prod_of_ae_ac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] (q : Kernel α β) [IsSFiniteKernel q]
    (ν : Measure β) [SigmaFinite ν] (h_ac : ∀ᵐ a ∂μ, q a ≪ ν) :
    μ ⊗ₘ q ≪ μ.prod ν := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [Measure.prod_apply hs, lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)] at h0
  rw [Measure.compProd_apply hs,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)]
  filter_upwards [h0, h_ac] with a ha0 ha_ac
  exact ha_ac ha0

/-- Finite intersection of generating sets indexed by a list of natural numbers. -/
private noncomputable def genListSet (β : Type*) [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] (l : List ℕ) : Set β :=
  l.foldr (fun k s ↦ MeasurableSpace.natGeneratingSequence β k ∩ s) Set.univ

private lemma genListSet_nil (β : Type*) [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] :
    genListSet β [] = Set.univ := by simp [genListSet]

private lemma genListSet_append (β : Type*) [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] (l₁ l₂ : List ℕ) :
    genListSet β (l₁ ++ l₂) = genListSet β l₁ ∩ genListSet β l₂ := by
  induction l₁ with
  | nil => simp [genListSet]
  | cons k l₁ ih =>
    simp only [List.cons_append, genListSet, List.foldr_cons] at ih ⊢
    rw [ih, Set.inter_assoc]

private lemma measurableSet_genListSet (β : Type*) [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] (l : List ℕ) :
    MeasurableSet (genListSet β l) := by
  induction l with
  | nil => exact MeasurableSet.univ
  | cons k l ih =>
    exact (MeasurableSpace.measurableSet_natGeneratingSequence k).inter ih

/-- Slice-wise identification of the joint Radon-Nikodym derivative `∂(μ ⊗ₘ q)/∂(μ.prod ν)`
with the fiberwise derivative `∂(q a)/∂ν` when `β` is countably generated and `ν` is σ-finite. -/
private lemma ae_rnDeriv_compProd_prod_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β]
    (μ : Measure α) [IsFiniteMeasure μ] (q : Kernel α β) [IsFiniteKernel q]
    (ν : Measure β) [SigmaFinite ν] (h_ac : ∀ᵐ a ∂μ, q a ≪ ν) :
    ∀ᵐ a ∂μ, (fun b ↦ ((μ ⊗ₘ q).rnDeriv (μ.prod ν)) (a, b)) =ᵐ[ν] (q a).rnDeriv ν := by
  set Q := μ ⊗ₘ q
  set R₀ := μ.prod ν
  set f := Q.rnDeriv R₀
  have hf_meas : Measurable f := Measure.measurable_rnDeriv Q R₀
  have hQR₀ : Q ≪ R₀ := compProd_ac_prod_of_ae_ac μ q ν h_ac
  have h_slice_set : ∀ (B : Set β), MeasurableSet B →
      ∀ᵐ a ∂μ, ∫⁻ b in B, f (a, b) ∂ν = q a B := by
    intro B hB
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (hf_meas.lintegral_prod_right' (ν := ν.restrict B))
      (Kernel.measurable_coe q hB)
      fun A hA _ ↦ ?_
    have h1 : ∫⁻ a in A, (∫⁻ b in B, f (a, b) ∂ν) ∂μ = Q (A ×ˢ B) := by
      have hind : Set.EqOn (fun a ↦ ∫⁻ b in B, f (a, b) ∂ν)
          (fun a ↦ ∫⁻ b, (A ×ˢ B).indicator f (a, b) ∂ν) A := by
        intro a ha
        dsimp only
        rw [← lintegral_indicator hB]
        refine lintegral_congr fun b ↦ ?_
        by_cases hb : b ∈ B <;> simp [ha, hb]
      rw [setLIntegral_congr_fun hA hind, ← lintegral_indicator hA]
      have hind2 : ∀ a : α, A.indicator (fun a ↦ ∫⁻ b, (A ×ˢ B).indicator f (a, b) ∂ν) a =
          ∫⁻ b, (A ×ˢ B).indicator f (a, b) ∂ν := by
        intro a
        by_cases ha : a ∈ A
        · simp [ha]
        · have hzero : (fun b ↦ (A ×ˢ B).indicator f (a, b)) = fun _ ↦ 0 := by ext b; simp [ha]
          rw [hzero, lintegral_zero]
          simp [ha]
      simp_rw [hind2]
      rw [← lintegral_prod _ (hf_meas.indicator (hA.prod hB)).aemeasurable,
        lintegral_indicator (hA.prod hB), ← withDensity_apply _ (hA.prod hB),
        Measure.withDensity_rnDeriv_eq Q R₀ hQR₀]
    have h2 : ∫⁻ a in A, q a B ∂μ = Q (A ×ˢ B) := by
      rw [Measure.compProd_apply (hA.prod hB)]
      have hset : ∀ a : α, q a (Prod.mk a ⁻¹' (A ×ˢ B)) = A.indicator (fun a ↦ q a B) a := by
        intro a
        by_cases ha : a ∈ A
        · have hpre : Prod.mk a ⁻¹' (A ×ˢ B) = B := by ext b; simp [ha]
          simp [ha, hpre]
        · have hpre : Prod.mk a ⁻¹' (A ×ˢ B) = ∅ := by ext b; simp [ha]
          simp [ha, hpre]
      simp_rw [hset]
      rw [lintegral_indicator hA]
    exact h1.trans h2.symm
  let C : Set (Set β) := Set.range (genListSet β)
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩ _
    exact ⟨l₁ ++ l₂, genListSet_append β l₁ l₂⟩
  have hC_gen : ‹MeasurableSpace β› = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence β]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨k, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨[k], ?_⟩
      simp [genListSet]
    · rintro _ ⟨l, rfl⟩
      exact measurableSet_genListSet β l
  have h_all : ∀ᵐ a ∂μ, ∀ (l : List ℕ) (m : ℕ),
      ∫⁻ b in genListSet β l ∩ spanningSets ν m, f (a, b) ∂ν =
        q a (genListSet β l ∩ spanningSets ν m) := by
    rw [ae_all_iff]
    intro l
    rw [ae_all_iff]
    intro m
    exact h_slice_set (genListSet β l ∩ spanningSets ν m)
      ((measurableSet_genListSet β l).inter (measurableSet_spanningSets ν m))
  filter_upwards [h_all, h_ac] with a ha ha_ac
  have h_meas_eq : ν.withDensity (fun b ↦ f (a, b)) = q a := by
    have h_res : ∀ m : ℕ, (ν.withDensity (fun b ↦ f (a, b))).restrict (spanningSets ν m) =
        (q a).restrict (spanningSets ν m) := by
      intro m
      have hm_meas := measurableSet_spanningSets ν m
      have h_fin_qa : IsFiniteMeasure ((q a).restrict (spanningSets ν m)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top (q a) _⟩
      have h_univ : (ν.withDensity (fun b ↦ f (a, b))).restrict (spanningSets ν m) Set.univ =
          (q a).restrict (spanningSets ν m) Set.univ := by
        rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ,
          withDensity_apply _ hm_meas]
        simpa [genListSet_nil] using ha [] m
      have h_fin_wd : IsFiniteMeasure
          ((ν.withDensity (fun b ↦ f (a, b))).restrict (spanningSets ν m)) :=
        ⟨h_univ ▸ measure_lt_top ((q a).restrict (spanningSets ν m)) Set.univ⟩
      refine ext_of_generate_finite C hC_gen hC_pi (fun B hB ↦ ?_) h_univ
      rcases hB with ⟨l, rfl⟩
      rw [Measure.restrict_apply (measurableSet_genListSet β l),
        Measure.restrict_apply (measurableSet_genListSet β l),
        withDensity_apply _ ((measurableSet_genListSet β l).inter hm_meas)]
      exact ha l m
    refine Measure.ext fun s hs ↦ ?_
    have h_span_eq : ∀ M : Measure β, M s = ⨆ m : ℕ, (M.restrict (spanningSets ν m)) s := by
      intro M
      have h_mono : Monotone fun m : ℕ ↦ s ∩ spanningSets ν m :=
        fun _ _ hmn ↦ Set.inter_subset_inter_right s (monotone_spanningSets ν hmn)
      have h_union : (⋃ m : ℕ, s ∩ spanningSets ν m) = s := by
        rw [← Set.inter_iUnion, iUnion_spanningSets ν, Set.inter_univ]
      calc M s = M (⋃ m : ℕ, s ∩ spanningSets ν m) := by rw [h_union]
        _ = ⨆ m : ℕ, M (s ∩ spanningSets ν m) := h_mono.measure_iUnion
        _ = ⨆ m : ℕ, (M.restrict (spanningSets ν m)) s := by
          simp_rw [Measure.restrict_apply hs]
    rw [h_span_eq, h_span_eq (q a)]
    congr with m
    exact congrFun (congrArg DFunLike.coe (h_res m)) s
  have h_wd_eq : ν.withDensity (fun b ↦ f (a, b)) = ν.withDensity ((q a).rnDeriv ν) :=
    h_meas_eq.trans (Measure.withDensity_rnDeriv_eq (q a) ν ha_ac).symm
  have h1 := Measure.rnDeriv_withDensity ν (hf_meas.comp (measurable_prodMk_left (x := a)))
  change (ν.withDensity fun b ↦ f (a, b)).rnDeriv ν =ᵐ[ν] fun b ↦ f (a, b) at h1
  have h2 := Measure.rnDeriv_withDensity ν (Measure.measurable_rnDeriv (q a) ν)
  rw [h_wd_eq] at h1
  exact h1.symm.trans h2

end RadonNikodymHelpers

section BarberAgakovSingleVariable

/-- First marginal of the swapped joint pushforward `P.map (fun ω ↦ (Zhat ω, U ω))`. -/
private lemma fst_map_swap_pair {Ω 𝒰 𝒵hat : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒵hat]
    (P : Measure Ω) {U : Ω → 𝒰} {Zhat : Ω → 𝒵hat} (hU : Measurable U) (hZhat : Measurable Zhat) :
    (P.map fun ω ↦ (Zhat ω, U ω)).fst = P.map Zhat := by
  rw [Measure.fst, Measure.map_map measurable_fst (hZhat.prodMk hU)]
  rfl

/-- Second marginal of the swapped joint pushforward `P.map (fun ω ↦ (Zhat ω, U ω))`. -/
private lemma snd_map_swap_pair {Ω 𝒰 𝒵hat : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒵hat]
    (P : Measure Ω) {U : Ω → 𝒰} {Zhat : Ω → 𝒵hat} (hU : Measurable U) (hZhat : Measurable Zhat) :
    (P.map fun ω ↦ (Zhat ω, U ω)).snd = P.map U := by
  rw [Measure.snd, Measure.map_map measurable_snd (hZhat.prodMk hU)]
  rfl

/-- Mutual information `mutualInfoRV U Zhat P` written as relative entropy of the swapped joint
law `P.map (fun ω ↦ (Zhat ω, U ω))` against `(P.map Zhat).prod (P.map U)`. -/
private lemma mutualInfoRV_eq_klDiv_swap {Ω 𝒰 𝒵hat : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒵hat]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → 𝒰} {Zhat : Ω → 𝒵hat} (hU : Measurable U) (hZhat : Measurable Zhat) :
    mutualInfoRV U Zhat P =
      klDiv (P.map fun ω ↦ (Zhat ω, U ω)) ((P.map Zhat).prod (P.map U)) := by
  have := Measure.isProbabilityMeasure_of_map (μ := P) (hU.prodMk hZhat).aemeasurable
  have hswap : (P.map fun ω ↦ (U ω, Zhat ω)).map Prod.swap =
      P.map fun ω ↦ (Zhat ω, U ω) := by
    rw [Measure.map_map measurable_swap (hU.prodMk hZhat)]
    rfl
  rw [mutualInfoRV_def, ← mutualInfo_swap (P.map fun ω ↦ (U ω, Zhat ω)), hswap,
    mutualInfo_def, fst_map_swap_pair P hU hZhat, snd_map_swap_pair P hU hZhat]

/-- Under joint log-likelihood integrability `h_int_log_q`, the conditional reference cross-entropy
`zhat ↦ refCrossEntropy μ_U (P_UZhat_swap.condKernel zhat) (q zhat)` is integrable against
`P.map Zhat`. -/
theorem integrable_refCrossEntropy_condKernel
    {Ω 𝒰 𝒵hat : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒵hat]
    [StandardBorelSpace 𝒰] [Nonempty 𝒰]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → 𝒰} {Zhat : Ω → 𝒵hat} (hU : Measurable U) (hZhat : Measurable Zhat)
    (μ_U : Measure 𝒰) (q : Kernel 𝒵hat 𝒰)
    (h_int_log_q : Integrable (fun p : 𝒵hat × 𝒰 ↦
      Real.log (((q p.1).rnDeriv μ_U p.2).toReal)) (P.map fun ω ↦ (Zhat ω, U ω))) :
    Integrable (fun zhat ↦
      refCrossEntropy μ_U ((P.map fun ω ↦ (Zhat ω, U ω)).condKernel zhat) (q zhat))
      (P.map Zhat) := by
  set P_UZhat_swap := P.map fun ω ↦ (Zhat ω, U ω)
  have := Measure.isProbabilityMeasure_of_map (μ := P) (hZhat.prodMk hU).aemeasurable
  have h_dis : P_UZhat_swap.fst ⊗ₘ P_UZhat_swap.condKernel = P_UZhat_swap :=
    P_UZhat_swap.disintegrate P_UZhat_swap.condKernel
  have h_comp : Integrable (fun p : 𝒵hat × 𝒰 ↦
      Real.log (((q p.1).rnDeriv μ_U p.2).toReal))
      (P_UZhat_swap.fst ⊗ₘ P_UZhat_swap.condKernel) := by
    rwa [h_dis]
  rw [← fst_map_swap_pair P hU hZhat]
  have h_res := h_comp.integral_compProd.neg
  simp only [Kernel.prodMkLeft_apply, Kernel.const_apply] at h_res
  simpa only [refCrossEntropy_def, Pi.neg_def, P_UZhat_swap] using h_res

/-- **Single-Variable Barber-Agakov Variational Identity** (Eqs. (5)-(8) of
Bo-Duan-Shao-Tao, `arXiv:2208.05704v1`): for a variational decoder Markov kernel `q : Kernel 𝒵hat 𝒰`
and reference measure `μ_U`,
`I(U; Z_hat) = E_{p(z_hat)}[KL(p(u | z_hat) || q(u | z_hat))]`
`- E_{p(z_hat)}[CE_{μ_U}(p(u | z_hat) || q(u | z_hat))] + H_{μ_U}(U)`. -/
theorem barber_agakov_mutualInfo_eq
    {Ω 𝒰 𝒵hat : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒵hat]
    [StandardBorelSpace 𝒰] [Nonempty 𝒰]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → 𝒰} {Zhat : Ω → 𝒵hat} (hU : Measurable U) (hZhat : Measurable Zhat)
    (μ_U : Measure 𝒰) [SigmaFinite μ_U]
    (q : Kernel 𝒵hat 𝒰) [IsMarkovKernel q]
    (h_mi : mutualInfoRV U Zhat P ≠ ∞)
    (h_ac_U : P.map U ≪ μ_U)
    (h_int_U : Integrable (fun u ↦
      ((P.map U).rnDeriv μ_U u).toReal * Real.log ((P.map U).rnDeriv μ_U u).toReal) μ_U)
    (h_ac_q : ∀ᵐ zhat ∂(P.map Zhat),
      (P.map fun ω ↦ (Zhat ω, U ω)).condKernel zhat ≪ q zhat)
    (h_q_ac_μ : ∀ᵐ zhat ∂(P.map Zhat), q zhat ≪ μ_U)
    (h_int_log_q : Integrable (fun p : 𝒵hat × 𝒰 ↦
      Real.log (((q p.1).rnDeriv μ_U p.2).toReal)) (P.map fun ω ↦ (Zhat ω, U ω))) :
    (mutualInfoRV U Zhat P).toReal =
      ∫ zhat, (klDiv ((P.map fun ω ↦ (Zhat ω, U ω)).condKernel zhat) (q zhat)).toReal
          ∂(P.map Zhat) -
        ∫ zhat, refCrossEntropy μ_U
          ((P.map fun ω ↦ (Zhat ω, U ω)).condKernel zhat) (q zhat) ∂(P.map Zhat) +
        refDiffEntropy μ_U (P.map U) := by
  set P_Zhat := P.map Zhat
  set P_U := P.map U
  set ρ := P.map fun ω ↦ (Zhat ω, U ω)
  have := Measure.isProbabilityMeasure_of_map (μ := P) hZhat.aemeasurable
  have := Measure.isProbabilityMeasure_of_map (μ := P) hU.aemeasurable
  have := Measure.isProbabilityMeasure_of_map (μ := P) (hZhat.prodMk hU).aemeasurable
  have hρ_fst : ρ.fst = P_Zhat := fst_map_swap_pair P hU hZhat
  have hρ_snd : ρ.snd = P_U := snd_map_swap_pair P hU hZhat
  set κ := ρ.condKernel
  have h_dis : P_Zhat ⊗ₘ κ = ρ := by
    rw [← hρ_fst]; exact ρ.disintegrate κ
  set Q := P_Zhat ⊗ₘ q
  set π₀ := P_Zhat.prod P_U
  set R₀ := P_Zhat.prod μ_U
  -- Step 1: Relate `klDiv ρ π₀` (= `mutualInfoRV U Zhat P`) and `refDiffEntropy μ_U P_U` via `R₀`.
  have hkl_ρπ₀ : klDiv ρ π₀ ≠ ∞ := by
    rwa [← mutualInfoRV_eq_klDiv_swap P hU hZhat]
  obtain ⟨hρπ₀, h_llr_ρπ₀⟩ := klDiv_ne_top_iff.mp hkl_ρπ₀
  have h_mi_int : (mutualInfoRV U Zhat P).toReal = ∫ p, llr ρ π₀ p ∂ρ := by
    rw [mutualInfoRV_eq_klDiv_swap P hU hZhat, ← toReal_klDiv_of_measure_eq hρπ₀ (by simp)]
  have hπ₀R₀ : π₀ ≪ R₀ := Measure.AbsolutelyContinuous.rfl.prod h_ac_U
  have hρR₀ : ρ ≪ R₀ := hρπ₀.trans hπ₀R₀
  have h_llr_π₀R₀ : llr π₀ R₀ =ᵐ[ρ] fun p ↦ llr P_U μ_U p.2 := by
    filter_upwards [hρR₀.ae_le (rnDeriv_prod_right_eq P_Zhat h_ac_U)] with p hp
    change Real.log (((P_Zhat.prod P_U).rnDeriv (P_Zhat.prod μ_U) p).toReal) =
      Real.log ((P_U.rnDeriv μ_U p.2).toReal)
    rw [hp]
  have h_int_llr_U : Integrable (llr P_U μ_U) P_U :=
    (integrable_rnDeriv_smul_iff h_ac_U).mp h_int_U
  have h_aesm_snd : AEStronglyMeasurable (llr P_U μ_U) (ρ.map Prod.snd) := by
    rw [← Measure.snd, hρ_snd]; exact h_int_llr_U.aestronglyMeasurable
  have h_int_llr_π₀R₀ : Integrable (llr π₀ R₀) ρ := by
    refine (integrable_congr h_llr_π₀R₀.symm).mp ?_
    have h_snd_int : Integrable (fun u ↦ llr P_U μ_U u) (ρ.map Prod.snd) := by
      rwa [← Measure.snd, hρ_snd]
    exact (integrable_map_measure h_aesm_snd measurable_snd.aemeasurable).mp h_snd_int
  have h_int_π₀R₀_eq : ∫ p, llr π₀ R₀ p ∂ρ = -refDiffEntropy μ_U P_U := by
    rw [integral_congr_ae h_llr_π₀R₀]
    have h_map_int : ∫ p, llr P_U μ_U p.2 ∂ρ = ∫ u, llr P_U μ_U u ∂(ρ.map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable h_aesm_snd).symm
    rw [h_map_int, ← Measure.snd, hρ_snd, refDiffEntropy_def,
      relDiffEntropy_eq_neg_integral_llr h_ac_U h_int_U, EReal.toReal_coe, neg_neg]
  have h_chain_1 : llr ρ π₀ + llr π₀ R₀ =ᵐ[ρ] llr ρ R₀ :=
    TauCeti.llr_add_llr hρπ₀ hρR₀
  have h_int_llr_ρR₀ : Integrable (llr ρ R₀) ρ :=
    (integrable_congr h_chain_1).mp (h_llr_ρπ₀.add h_int_llr_π₀R₀)
  have h_rhs_eq : ∫ p, llr ρ R₀ p ∂ρ =
      (mutualInfoRV U Zhat P).toReal - refDiffEntropy μ_U P_U := by
    rw [← integral_congr_ae h_chain_1, Pi.add_def, integral_add h_llr_ρπ₀ h_int_llr_π₀R₀,
      h_mi_int, h_int_π₀R₀_eq, sub_eq_add_neg]
  -- Step 2: Relate `llr ρ R₀` to `klDiv ρ Q` and `llr Q R₀` via `TauCeti.llr_add_llr`.
  have hρQ : ρ ≪ Q := by
    rw [← h_dis]
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [Measure.compProd_apply hs,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)] at h0 ⊢
    filter_upwards [h0, h_ac_q] with zhat hz0 hac
    exact hac hz0
  have h_chain_2 : llr ρ Q + llr Q R₀ =ᵐ[ρ] llr ρ R₀ :=
    TauCeti.llr_add_llr hρQ hρR₀
  have h_slice : ∀ᵐ zhat ∂P_Zhat,
      (fun u ↦ Q.rnDeriv R₀ (zhat, u)) =ᵐ[μ_U] (q zhat).rnDeriv μ_U :=
    ae_rnDeriv_compProd_prod_slice P_Zhat q μ_U h_q_ac_μ
  have h_llr_QR₀_slice : ∀ᵐ zhat ∂P_Zhat,
      (fun u ↦ llr Q R₀ (zhat, u)) =ᵐ[κ zhat]
        fun u ↦ Real.log (((q zhat).rnDeriv μ_U u).toReal) := by
    filter_upwards [h_slice, h_ac_q, h_q_ac_μ] with zhat hzhat hac_kq hac_qμ
    filter_upwards [(hac_kq.trans hac_qμ).ae_le hzhat] with u hu
    simp [llr_def, hu]
  have h_int_log_q_comp : Integrable (fun p : 𝒵hat × 𝒰 ↦
      Real.log (((q p.1).rnDeriv μ_U p.2).toReal)) (P_Zhat ⊗ₘ κ) := by
    rwa [h_dis]
  let g₀ := h_int_log_q_comp.aemeasurable.mk
    (fun p : 𝒵hat × 𝒰 ↦ Real.log (((q p.1).rnDeriv μ_U p.2).toReal))
  have hg₀_meas : Measurable g₀ := h_int_log_q_comp.aemeasurable.measurable_mk
  have hg₀_ae : (fun p : 𝒵hat × 𝒰 ↦ Real.log (((q p.1).rnDeriv μ_U p.2).toReal)) =ᵐ[P_Zhat ⊗ₘ κ]
      g₀ := h_int_log_q_comp.aemeasurable.ae_eq_mk
  have h_llr_QR₀_eq : llr Q R₀ =ᵐ[ρ] fun p ↦ Real.log (((q p.1).rnDeriv μ_U p.2).toReal) := by
    rw [← h_dis]
    have h1 : llr Q R₀ =ᵐ[P_Zhat ⊗ₘ κ] g₀ := by
      refine Measure.ae_compProd_of_ae_ae
        (measurableSet_eq_fun (measurable_llr Q R₀) hg₀_meas) ?_
      filter_upwards [h_llr_QR₀_slice, Measure.ae_ae_of_ae_compProd hg₀_ae] with zhat h1 h2
      exact h1.trans h2
    exact h1.trans hg₀_ae.symm
  have h_int_llr_QR₀ : Integrable (llr Q R₀) ρ :=
    (integrable_congr h_llr_QR₀_eq.symm).mp h_int_log_q
  have h_int_llr_ρQ : Integrable (llr ρ Q) ρ := by
    have hdiff : llr ρ Q =ᵐ[ρ] llr ρ R₀ - llr Q R₀ := by
      filter_upwards [h_chain_2] with p hp
      have hp' : llr ρ Q p + llr Q R₀ p = llr ρ R₀ p := hp
      simp [Pi.sub_apply]
      linarith
    exact (integrable_congr hdiff.symm).mp (h_int_llr_ρR₀.sub h_int_llr_QR₀)
  have h_lhs_split : ∫ p, llr ρ Q p ∂ρ + ∫ p, llr Q R₀ p ∂ρ = ∫ p, llr ρ R₀ p ∂ρ := by
    rw [← integral_add h_int_llr_ρQ h_int_llr_QR₀]
    exact integral_congr_ae h_chain_2
  -- Step 3: Evaluate `∫ llr ρ Q ∂ρ` via `TauCeti.klDiv_compProd_right` and
  -- `∫ llr Q R₀ ∂ρ` via Fubini.
  have hkl_ρQ_ne_top : klDiv ρ Q ≠ ∞ := klDiv_ne_top hρQ h_int_llr_ρQ
  have hkl_ρQ_lint : klDiv ρ Q = ∫⁻ zhat, klDiv (κ zhat) (q zhat) ∂P_Zhat := by
    rw [← h_dis, TauCeti.klDiv_compProd_right]
  have h_lint_ne_top : ∫⁻ zhat, klDiv (κ zhat) (q zhat) ∂P_Zhat ≠ ∞ := by
    rwa [← hkl_ρQ_lint]
  have h_kl_cond_eq : ∫ p, llr ρ Q p ∂ρ =
      ∫ zhat, (klDiv (κ zhat) (q zhat)).toReal ∂P_Zhat := by
    rw [← toReal_klDiv_of_measure_eq hρQ (by simp), hkl_ρQ_lint,
      integral_toReal (ProbabilityTheory.Kernel.measurable_klDiv κ q).aemeasurable
        (ae_lt_top' (ProbabilityTheory.Kernel.measurable_klDiv κ q).aemeasurable h_lint_ne_top)]
  have h_ce_eq : ∫ p, llr Q R₀ p ∂ρ =
      -∫ zhat, refCrossEntropy μ_U (κ zhat) (q zhat) ∂P_Zhat := by
    rw [integral_congr_ae h_llr_QR₀_eq, ← h_dis, Measure.integral_compProd h_int_log_q_comp,
      ← integral_neg]
    simp only [refCrossEntropy_def, neg_neg]
  rw [h_kl_cond_eq, h_ce_eq, h_rhs_eq] at h_lhs_split
  linarith

/-- **Single-Variable Barber-Agakov Variational Lower Bound** (Eqs. (5)-(8) of
Bo-Duan-Shao-Tao, `arXiv:2208.05704v1`): dropping the non-negative expected conditional KL
divergence gives
`I(U; Z_hat) >= -E_{p(z_hat)}[CE_{μ_U}(p(u | z_hat) || q(u | z_hat))] + H_{μ_U}(U)`. -/
theorem barber_agakov_mutualInfo_lower_bound
    {Ω 𝒰 𝒵hat : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒵hat]
    [StandardBorelSpace 𝒰] [Nonempty 𝒰]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → 𝒰} {Zhat : Ω → 𝒵hat} (hU : Measurable U) (hZhat : Measurable Zhat)
    (μ_U : Measure 𝒰) [SigmaFinite μ_U]
    (q : Kernel 𝒵hat 𝒰) [IsMarkovKernel q]
    (h_mi : mutualInfoRV U Zhat P ≠ ∞)
    (h_ac_U : P.map U ≪ μ_U)
    (h_int_U : Integrable (fun u ↦
      ((P.map U).rnDeriv μ_U u).toReal * Real.log ((P.map U).rnDeriv μ_U u).toReal) μ_U)
    (h_ac_q : ∀ᵐ zhat ∂(P.map Zhat),
      (P.map fun ω ↦ (Zhat ω, U ω)).condKernel zhat ≪ q zhat)
    (h_q_ac_μ : ∀ᵐ zhat ∂(P.map Zhat), q zhat ≪ μ_U)
    (h_int_log_q : Integrable (fun p : 𝒵hat × 𝒰 ↦
      Real.log (((q p.1).rnDeriv μ_U p.2).toReal)) (P.map fun ω ↦ (Zhat ω, U ω))) :
    (mutualInfoRV U Zhat P).toReal ≥
      -∫ zhat, refCrossEntropy μ_U
          ((P.map fun ω ↦ (Zhat ω, U ω)).condKernel zhat) (q zhat) ∂(P.map Zhat) +
        refDiffEntropy μ_U (P.map U) := by
  have heq := barber_agakov_mutualInfo_eq P hU hZhat μ_U q h_mi h_ac_U h_int_U
    h_ac_q h_q_ac_μ h_int_log_q
  have hnonneg : 0 ≤ ∫ zhat,
      (klDiv ((P.map fun ω ↦ (Zhat ω, U ω)).condKernel zhat) (q zhat)).toReal ∂(P.map Zhat) :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  linarith

end BarberAgakovSingleVariable

section LemmaOneAndTheoremOne

/-- **Lemma 1** (Eq. (3) of Bo-Duan-Shao-Tao, `arXiv:2208.05704v1`):
for `lam >= 0` and variational decoder Markov kernels `q_S : Kernel 𝒵hat 𝒮` and
`q_X : Kernel 𝒵hat 𝒳`,
`MI-OBJ >= -E_{p(z_hat)}[CE_{μ_S}(p(s|z_hat) || q_S(s|z_hat))`
`+ lam * CE_{μ_X}(p(x|z_hat) || q_X(x|z_hat))] + H_{μ_S}(S) + lam * H_{μ_X}(X)`. -/
theorem variational_lower_bound_lemma
    {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    [StandardBorelSpace 𝒮] [Nonempty 𝒮] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    (P_SX : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure P_SX]
    (κ_en : Kernel 𝒳 𝒵) [IsMarkovKernel κ_en]
    (κ_ch : Kernel 𝒵 𝒵hat) [IsMarkovKernel κ_ch]
    {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_S : Measure 𝒮) [SigmaFinite μ_S]
    (μ_X : Measure 𝒳) [SigmaFinite μ_X]
    (q_S : Kernel 𝒵hat 𝒮) [IsMarkovKernel q_S]
    (q_X : Kernel 𝒵hat 𝒳) [IsMarkovKernel q_X]
    (h_mi_S : mutualInfoRV (fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ ω.1.1) (fun ω ↦ ω.2.2)
      (jointSystemMeasure P_SX κ_en κ_ch) ≠ ∞)
    (h_mi_X : mutualInfoRV (fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ ω.1.2) (fun ω ↦ ω.2.2)
      (jointSystemMeasure P_SX κ_en κ_ch) ≠ ∞)
    (h_ac_S : P_SX.fst ≪ μ_S)
    (h_int_S : Integrable (fun s ↦
      (P_SX.fst.rnDeriv μ_S s).toReal * Real.log (P_SX.fst.rnDeriv μ_S s).toReal) μ_S)
    (h_ac_X : P_SX.snd ≪ μ_X)
    (h_int_X : Integrable (fun x ↦
      (P_SX.snd.rnDeriv μ_X x).toReal * Real.log (P_SX.snd.rnDeriv μ_X x).toReal) μ_X)
    (h_ac_qS : ∀ᵐ zhat ∂channelOutputMarginal P_SX κ_en κ_ch,
      ((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.1)).condKernel zhat ≪
        q_S zhat)
    (h_qS_ac_μ : ∀ᵐ zhat ∂channelOutputMarginal P_SX κ_en κ_ch, q_S zhat ≪ μ_S)
    (h_int_log_qS : Integrable (fun p : 𝒵hat × 𝒮 ↦
      Real.log (((q_S p.1).rnDeriv μ_S p.2).toReal))
      ((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.1)))
    (h_ac_qX : ∀ᵐ zhat ∂channelOutputMarginal P_SX κ_en κ_ch,
      ((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.2)).condKernel zhat ≪
        q_X zhat)
    (h_qX_ac_μ : ∀ᵐ zhat ∂channelOutputMarginal P_SX κ_en κ_ch, q_X zhat ≪ μ_X)
    (h_int_log_qX : Integrable (fun p : 𝒵hat × 𝒳 ↦
      Real.log (((q_X p.1).rnDeriv μ_X p.2).toReal))
      ((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.2))) :
    miObj P_SX κ_en κ_ch lam ≥
      -∫ zhat, (refCrossEntropy μ_S
          (((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.1)).condKernel zhat)
          (q_S zhat) +
        lam * refCrossEntropy μ_X
          (((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.2)).condKernel zhat)
          (q_X zhat)) ∂channelOutputMarginal P_SX κ_en κ_ch +
        (refDiffEntropy μ_S P_SX.fst + lam * refDiffEntropy μ_X P_SX.snd) := by
  set P := jointSystemMeasure P_SX κ_en κ_ch
  have hS_meas : Measurable (fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ ω.1.1) :=
    measurable_fst.comp measurable_fst
  have hX_meas : Measurable (fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ ω.1.2) :=
    measurable_snd.comp measurable_fst
  have hZ_meas : Measurable (fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ ω.2.2) :=
    measurable_snd.comp measurable_snd
  have hmapS : P.map (fun ω ↦ ω.1.1) = P_SX.fst := jointSystemMeasure_map_S P_SX κ_en κ_ch
  have hmapX : P.map (fun ω ↦ ω.1.2) = P_SX.snd := jointSystemMeasure_map_X P_SX κ_en κ_ch
  have hmapZ : P.map (fun ω ↦ ω.2.2) = channelOutputMarginal P_SX κ_en κ_ch := by
    rw [channelOutputMarginal_def]
  have hboundS := barber_agakov_mutualInfo_lower_bound P hS_meas hZ_meas μ_S q_S
    h_mi_S (hmapS ▸ h_ac_S) (hmapS ▸ h_int_S)
    (hmapZ ▸ h_ac_qS) (hmapZ ▸ h_qS_ac_μ) h_int_log_qS
  have hboundX := barber_agakov_mutualInfo_lower_bound P hX_meas hZ_meas μ_X q_X
    h_mi_X (hmapX ▸ h_ac_X) (hmapX ▸ h_int_X)
    (hmapZ ▸ h_ac_qX) (hmapZ ▸ h_qX_ac_μ) h_int_log_qX
  rw [hmapS, hmapZ] at hboundS
  rw [hmapX, hmapZ] at hboundX
  have hint_ceS := integrable_refCrossEntropy_condKernel P hS_meas hZ_meas μ_S q_S h_int_log_qS
  have hint_ceX := integrable_refCrossEntropy_condKernel P hX_meas hZ_meas μ_X q_X h_int_log_qX
  rw [hmapZ] at hint_ceS hint_ceX
  have hsum_int :
      ∫ zhat, (refCrossEntropy μ_S
          ((P.map fun ω ↦ (ω.2.2, ω.1.1)).condKernel zhat) (q_S zhat) +
        lam * refCrossEntropy μ_X
          ((P.map fun ω ↦ (ω.2.2, ω.1.2)).condKernel zhat) (q_X zhat))
        ∂channelOutputMarginal P_SX κ_en κ_ch =
      ∫ zhat, refCrossEntropy μ_S
          ((P.map fun ω ↦ (ω.2.2, ω.1.1)).condKernel zhat) (q_S zhat)
        ∂channelOutputMarginal P_SX κ_en κ_ch +
      lam * ∫ zhat, refCrossEntropy μ_X
          ((P.map fun ω ↦ (ω.2.2, ω.1.2)).condKernel zhat) (q_X zhat)
        ∂channelOutputMarginal P_SX κ_en κ_ch := by
    rw [integral_add hint_ceS (hint_ceX.const_mul lam), integral_const_mul]
  rw [miObj_def, hsum_int]
  have hmulX := mul_le_mul_of_nonneg_left hboundX hlam
  linarith

/-- **Theorem 1 (Variational Inference Lower Bound, VILB)** (Eq. (2)
of Bo-Duan-Shao-Tao, `arXiv:2208.05704v1`): expanding the channel-output marginal expectation in
Lemma 1 via `integral_channelOutputMarginal_eq` yields the triple expectation over `P_SX`,
`κ_en`, and `κ_ch`. -/
theorem vilb_theorem
    {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    [StandardBorelSpace 𝒮] [Nonempty 𝒮] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    (P_SX : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure P_SX]
    (κ_en : Kernel 𝒳 𝒵) [IsMarkovKernel κ_en]
    (κ_ch : Kernel 𝒵 𝒵hat) [IsMarkovKernel κ_ch]
    {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_S : Measure 𝒮) [SigmaFinite μ_S]
    (μ_X : Measure 𝒳) [SigmaFinite μ_X]
    (q_S : Kernel 𝒵hat 𝒮) [IsMarkovKernel q_S]
    (q_X : Kernel 𝒵hat 𝒳) [IsMarkovKernel q_X]
    (h_mi_S : mutualInfoRV (fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ ω.1.1) (fun ω ↦ ω.2.2)
      (jointSystemMeasure P_SX κ_en κ_ch) ≠ ∞)
    (h_mi_X : mutualInfoRV (fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ ω.1.2) (fun ω ↦ ω.2.2)
      (jointSystemMeasure P_SX κ_en κ_ch) ≠ ∞)
    (h_ac_S : P_SX.fst ≪ μ_S)
    (h_int_S : Integrable (fun s ↦
      (P_SX.fst.rnDeriv μ_S s).toReal * Real.log (P_SX.fst.rnDeriv μ_S s).toReal) μ_S)
    (h_ac_X : P_SX.snd ≪ μ_X)
    (h_int_X : Integrable (fun x ↦
      (P_SX.snd.rnDeriv μ_X x).toReal * Real.log (P_SX.snd.rnDeriv μ_X x).toReal) μ_X)
    (h_ac_qS : ∀ᵐ zhat ∂channelOutputMarginal P_SX κ_en κ_ch,
      ((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.1)).condKernel zhat ≪
        q_S zhat)
    (h_qS_ac_μ : ∀ᵐ zhat ∂channelOutputMarginal P_SX κ_en κ_ch, q_S zhat ≪ μ_S)
    (h_int_log_qS : Integrable (fun p : 𝒵hat × 𝒮 ↦
      Real.log (((q_S p.1).rnDeriv μ_S p.2).toReal))
      ((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.1)))
    (h_ac_qX : ∀ᵐ zhat ∂channelOutputMarginal P_SX κ_en κ_ch,
      ((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.2)).condKernel zhat ≪
        q_X zhat)
    (h_qX_ac_μ : ∀ᵐ zhat ∂channelOutputMarginal P_SX κ_en κ_ch, q_X zhat ≪ μ_X)
    (h_int_log_qX : Integrable (fun p : 𝒵hat × 𝒳 ↦
      Real.log (((q_X p.1).rnDeriv μ_X p.2).toReal))
      ((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.2))) :
    miObj P_SX κ_en κ_ch lam ≥
      -∫ sx, (∫ z, (∫ zhat,
        (refCrossEntropy μ_S
            (((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.1)).condKernel zhat)
            (q_S zhat) +
          lam * refCrossEntropy μ_X
            (((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.2)).condKernel zhat)
            (q_X zhat))
        ∂κ_ch z) ∂κ_en sx.2) ∂P_SX +
        (refDiffEntropy μ_S P_SX.fst + lam * refDiffEntropy μ_X P_SX.snd) := by
  set P := jointSystemMeasure P_SX κ_en κ_ch
  have hS_meas : Measurable (fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ ω.1.1) :=
    measurable_fst.comp measurable_fst
  have hX_meas : Measurable (fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ ω.1.2) :=
    measurable_snd.comp measurable_fst
  have hZ_meas : Measurable (fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ ω.2.2) :=
    measurable_snd.comp measurable_snd
  have hint_ceS := integrable_refCrossEntropy_condKernel P hS_meas hZ_meas μ_S q_S h_int_log_qS
  have hint_ceX := integrable_refCrossEntropy_condKernel P hX_meas hZ_meas μ_X q_X h_int_log_qX
  have hint_comb : Integrable (fun zhat ↦
      refCrossEntropy μ_S
          ((P.map fun ω ↦ (ω.2.2, ω.1.1)).condKernel zhat) (q_S zhat) +
        lam * refCrossEntropy μ_X
          ((P.map fun ω ↦ (ω.2.2, ω.1.2)).condKernel zhat) (q_X zhat))
      (channelOutputMarginal P_SX κ_en κ_ch) := by
    rw [channelOutputMarginal_def]
    exact hint_ceS.add (hint_ceX.const_mul lam)
  have h_lemma := variational_lower_bound_lemma P_SX κ_en κ_ch hlam μ_S μ_X q_S q_X
    h_mi_S h_mi_X h_ac_S h_int_S h_ac_X h_int_X
    h_ac_qS h_qS_ac_μ h_int_log_qS h_ac_qX h_qX_ac_μ h_int_log_qX
  rwa [integral_channelOutputMarginal_eq P_SX κ_en κ_ch hint_comb] at h_lemma

end LemmaOneAndTheoremOne

section BpskAwgnSpecialization

/-- **Concrete BPSK-AWGN Specialization of Theorem 1 (VILB)**: instantiating `vilb_theorem` on
the Bernoulli product BPSK encoder `bpskEncoderKernel p hp_meas hp0 hp1` (Eq. (9))
and AWGN channel `bpskAwgnChannel n v` expands the inner codeword expectation into the finite
sum over `z : Fin n -> Bool` weighted by `bpskJointWeight (p sx.2) z`. -/
theorem vilb_bpsk_awgn_theorem
    {𝒮 𝒳 : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒳]
    [StandardBorelSpace 𝒮] [Nonempty 𝒮] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    (P_SX : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure P_SX]
    {n : ℕ} (p : 𝒳 → Fin n → ℝ) (hp_meas : Measurable p)
    (hp0 : ∀ x i, 0 ≤ p x i) (hp1 : ∀ x i, p x i ≤ 1)
    (v : ℝ≥0)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (μ_S : Measure 𝒮) [SigmaFinite μ_S]
    (μ_X : Measure 𝒳) [SigmaFinite μ_X]
    (q_S : Kernel (Fin n → ℝ) 𝒮) [IsMarkovKernel q_S]
    (q_X : Kernel (Fin n → ℝ) 𝒳) [IsMarkovKernel q_X]
    (h_mi_S : mutualInfoRV (fun ω : (𝒮 × 𝒳) × ((Fin n → Bool) × (Fin n → ℝ)) ↦ ω.1.1)
      (fun ω ↦ ω.2.2)
      (jointSystemMeasure P_SX (bpskEncoderKernel p hp_meas hp0 hp1)
        (bpskAwgnChannel n v)) ≠ ∞)
    (h_mi_X : mutualInfoRV (fun ω : (𝒮 × 𝒳) × ((Fin n → Bool) × (Fin n → ℝ)) ↦ ω.1.2)
      (fun ω ↦ ω.2.2)
      (jointSystemMeasure P_SX (bpskEncoderKernel p hp_meas hp0 hp1)
        (bpskAwgnChannel n v)) ≠ ∞)
    (h_ac_S : P_SX.fst ≪ μ_S)
    (h_int_S : Integrable (fun s ↦
      (P_SX.fst.rnDeriv μ_S s).toReal * Real.log (P_SX.fst.rnDeriv μ_S s).toReal) μ_S)
    (h_ac_X : P_SX.snd ≪ μ_X)
    (h_int_X : Integrable (fun x ↦
      (P_SX.snd.rnDeriv μ_X x).toReal * Real.log (P_SX.snd.rnDeriv μ_X x).toReal) μ_X)
    (h_ac_qS : ∀ᵐ zhat ∂channelOutputMarginal P_SX
        (bpskEncoderKernel p hp_meas hp0 hp1) (bpskAwgnChannel n v),
      ((jointSystemMeasure P_SX (bpskEncoderKernel p hp_meas hp0 hp1)
        (bpskAwgnChannel n v)).map fun ω ↦ (ω.2.2, ω.1.1)).condKernel zhat ≪ q_S zhat)
    (h_qS_ac_μ : ∀ᵐ zhat ∂channelOutputMarginal P_SX
        (bpskEncoderKernel p hp_meas hp0 hp1) (bpskAwgnChannel n v),
      q_S zhat ≪ μ_S)
    (h_int_log_qS : Integrable (fun r : (Fin n → ℝ) × 𝒮 ↦
      Real.log (((q_S r.1).rnDeriv μ_S r.2).toReal))
      ((jointSystemMeasure P_SX (bpskEncoderKernel p hp_meas hp0 hp1)
        (bpskAwgnChannel n v)).map fun ω ↦ (ω.2.2, ω.1.1)))
    (h_ac_qX : ∀ᵐ zhat ∂channelOutputMarginal P_SX
        (bpskEncoderKernel p hp_meas hp0 hp1) (bpskAwgnChannel n v),
      ((jointSystemMeasure P_SX (bpskEncoderKernel p hp_meas hp0 hp1)
        (bpskAwgnChannel n v)).map fun ω ↦ (ω.2.2, ω.1.2)).condKernel zhat ≪ q_X zhat)
    (h_qX_ac_μ : ∀ᵐ zhat ∂channelOutputMarginal P_SX
        (bpskEncoderKernel p hp_meas hp0 hp1) (bpskAwgnChannel n v),
      q_X zhat ≪ μ_X)
    (h_int_log_qX : Integrable (fun r : (Fin n → ℝ) × 𝒳 ↦
      Real.log (((q_X r.1).rnDeriv μ_X r.2).toReal))
      ((jointSystemMeasure P_SX (bpskEncoderKernel p hp_meas hp0 hp1)
        (bpskAwgnChannel n v)).map fun ω ↦ (ω.2.2, ω.1.2))) :
    miObj P_SX (bpskEncoderKernel p hp_meas hp0 hp1) (bpskAwgnChannel n v) lam ≥
      -∫ sx, (∑ z : Fin n → Bool, bpskJointWeight (p sx.2) z *
        ∫ zhat, (refCrossEntropy μ_S
            (((jointSystemMeasure P_SX (bpskEncoderKernel p hp_meas hp0 hp1)
              (bpskAwgnChannel n v)).map fun ω ↦ (ω.2.2, ω.1.1)).condKernel zhat) (q_S zhat) +
          lam * refCrossEntropy μ_X
            (((jointSystemMeasure P_SX (bpskEncoderKernel p hp_meas hp0 hp1)
              (bpskAwgnChannel n v)).map fun ω ↦ (ω.2.2, ω.1.2)).condKernel zhat) (q_X zhat))
        ∂bpskAwgnChannel n v z) ∂P_SX +
        (refDiffEntropy μ_S P_SX.fst + lam * refDiffEntropy μ_X P_SX.snd) := by
  have h_vilb := vilb_theorem P_SX
    (bpskEncoderKernel p hp_meas hp0 hp1) (bpskAwgnChannel n v)
    hlam μ_S μ_X q_S q_X h_mi_S h_mi_X h_ac_S h_int_S h_ac_X h_int_X
    h_ac_qS h_qS_ac_μ h_int_log_qS h_ac_qX h_qX_ac_μ h_int_log_qX
  have h_sum : ∀ sx : 𝒮 × 𝒳,
      ∫ z, (∫ zhat, (refCrossEntropy μ_S
          (((jointSystemMeasure P_SX (bpskEncoderKernel p hp_meas hp0 hp1)
            (bpskAwgnChannel n v)).map fun ω ↦ (ω.2.2, ω.1.1)).condKernel zhat) (q_S zhat) +
        lam * refCrossEntropy μ_X
          (((jointSystemMeasure P_SX (bpskEncoderKernel p hp_meas hp0 hp1)
            (bpskAwgnChannel n v)).map fun ω ↦ (ω.2.2, ω.1.2)).condKernel zhat) (q_X zhat))
        ∂bpskAwgnChannel n v z) ∂bpskEncoderKernel p hp_meas hp0 hp1 sx.2 =
      ∑ z : Fin n → Bool, bpskJointWeight (p sx.2) z *
        ∫ zhat, (refCrossEntropy μ_S
            (((jointSystemMeasure P_SX (bpskEncoderKernel p hp_meas hp0 hp1)
              (bpskAwgnChannel n v)).map fun ω ↦ (ω.2.2, ω.1.1)).condKernel zhat) (q_S zhat) +
          lam * refCrossEntropy μ_X
            (((jointSystemMeasure P_SX (bpskEncoderKernel p hp_meas hp0 hp1)
              (bpskAwgnChannel n v)).map fun ω ↦ (ω.2.2, ω.1.2)).condKernel zhat) (q_X zhat))
        ∂bpskAwgnChannel n v z := by
    intro sx
    rw [bpskEncoderKernel_apply, PMF.integral_eq_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [bpskEncoderPMF_apply, smul_eq_mul,
      ENNReal.toReal_ofReal (bpskJointWeight_nonneg (hp0 sx.2) (hp1 sx.2) z)]
  simp_rw [h_sum] at h_vilb
  exact h_vilb

end BpskAwgnSpecialization

end Papers.arxiv_2208_05704
