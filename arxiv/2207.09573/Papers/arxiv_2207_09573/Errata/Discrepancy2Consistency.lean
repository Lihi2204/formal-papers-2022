module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "Consistency of the
   Bayes Estimator of a Regression Curve", arXiv:2207.09573, https://arxiv.org/abs/2207.09573.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.DoobConsistency
public import Papers.arxiv_2207_09573.Framework

import Mathlib.Probability.Kernel.CondDistrib

/-!
# Source Discrepancy 2 (Part II): Joint $(Q \otimes R^{p_1})$-a.e. Regression Consistency

Formalization of the repaired $(Q \otimes R^{p_1})$-a.e. posterior regression consistency theorem
for Section 3 (`main.tex`, lines 275–282) of Agustin G. Nogales,
*Consistency of the Bayes Estimator of a Regression Curve* (`arXiv:2207.09573`).

## Main results

* `Papers.arxiv_2207_09573.jointRegCurve_ae_eq_condDistrib`: $(Q \otimes R^{p_1})$-a.e.
  agreement between the jointly measurable regression curve and the fiberwise conditional
  expectation.
* `Papers.arxiv_2207_09573.tendsto_ae_posteriorRegCurve_compProd`: sharp repaired strong
  consistency for $(Q \otimes R^{p_1})$-almost every $(\theta, x_1)$.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2207_09573

section Discrepancy2Consistency

private lemma exists_countable_piSystem_generateFrom_aux (𝓧 : Type*) [MeasurableSpace 𝓧]
    [MeasurableSpace.CountablyGenerated 𝓧] :
    ∃ B : ℕ → Set 𝓧, (∀ m, MeasurableSet (B m)) ∧ IsPiSystem (Set.range B) ∧
      IsCountablySpanning (Set.range B) ∧
      ‹MeasurableSpace 𝓧› = MeasurableSpace.generateFrom (Set.range B) := by
  classical
  let A : ℕ → Set 𝓧 := MeasurableSpace.natGeneratingSequence 𝓧
  let C : Set (Set 𝓧) := Set.range (fun I : Finset ℕ ↦ ⋂ n ∈ I, A n)
  have hC_count : C.Countable := Set.countable_range _
  have hC_univ : Set.univ ∈ C := ⟨∅, by simp⟩
  let _ : Countable C := hC_count.to_subtype
  let _ : Nonempty C := ⟨⟨Set.univ, hC_univ⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat C
  let B : ℕ → Set 𝓧 := fun m ↦ (f m).1
  have hB_range : Set.range B = C := by
    ext s
    refine ⟨fun ⟨m, hm⟩ ↦ hm ▸ (f m).2, fun hs ↦ ?_⟩
    obtain ⟨m, hm⟩ := hf ⟨s, hs⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  have hB_span : IsCountablySpanning (Set.range B) := by
    obtain ⟨m₀, hm₀⟩ := hB_range.symm ▸ hC_univ
    exact ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨m₀, hm₀⟩, iUnion_const _⟩
  refine ⟨B, fun m ↦ ?_, ?_, hB_span, ?_⟩
  · have hm : B m ∈ C := hB_range ▸ Set.mem_range_self m
    rcases hm with ⟨I, hI⟩
    rw [← hI]
    exact MeasurableSet.biInter (Finset.countable_toSet I) fun n _ ↦
      MeasurableSpace.measurableSet_natGeneratingSequence n
  · rw [hB_range]
    rintro _ ⟨I₁, rfl⟩ _ ⟨I₂, rfl⟩ _
    refine ⟨I₁ ∪ I₂, ?_⟩
    ext x
    simp [or_imp, forall_and]
  · rw [hB_range]
    refine le_antisymm ?_ ?_
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence 𝓧]
      refine MeasurableSpace.generateFrom_mono fun s hs ↦ ?_
      rcases hs with ⟨n, rfl⟩
      exact ⟨{n}, by simp [A]⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨I, rfl⟩
      exact MeasurableSet.biInter (Finset.countable_toSet I) fun n _ ↦
        MeasurableSpace.measurableSet_natGeneratingSequence n

/-- Jointly measurable conditional distribution of `X₂` given `(θ, X₁)` under `Q ⊗ₘ R`. -/
noncomputable def jointCondDistrib {Θ Ω₁ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]
    (Q : Measure Θ) [IsFiniteMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    Kernel (Θ × Ω₁) ℝ :=
  condDistrib (fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2) (fun p ↦ (p.1, p.2.1)) (Q ⊗ₘ R)

instance instIsMarkovKernelJointCondDistrib {Θ Ω₁ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω₁] (Q : Measure Θ) [IsFiniteMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    IsMarkovKernel (jointCondDistrib Q R) := by
  rw [jointCondDistrib]; infer_instance

/-- Jointly measurable regression curve `E_θ(X₂ | X₁ = x₁)` induced by `jointCondDistrib Q R`. -/
noncomputable def jointRegCurve {Θ Ω₁ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]
    (Q : Measure Θ) [IsFiniteMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R]
    (θ : Θ) (x₁ : Ω₁) : ℝ :=
  ∫ x₂ : ℝ, x₂ ∂(jointCondDistrib Q R (θ, x₁))

private lemma measurable_jointRegCurve {Θ Ω₁ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]
    (Q : Measure Θ) [IsFiniteMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    Measurable (Function.uncurry (jointRegCurve Q R)) :=
  measurable_snd.stronglyMeasurable.integral_kernel_prod_right'.measurable

/-- `jointRegCurve Q R θ x₁` agrees with the fiberwise conditional expectation
`∫ x₂, x₂ ∂(condDistrib Prod.snd Prod.fst (R θ) x₁)` for `(Q ⊗ₘ R.map Prod.fst)`-almost every
`(θ, x₁)`. -/
theorem jointRegCurve_ae_eq_condDistrib {Θ Ω₁ : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] :
    ∀ᵐ θ ∂Q, ∀ᵐ x₁ ∂((R θ).map Prod.fst),
      jointRegCurve Q R θ x₁ = ∫ x₂ : ℝ, x₂ ∂(condDistrib Prod.snd Prod.fst (R θ) x₁) := by
  have : IsMarkovKernel (R.map Prod.fst) := Kernel.IsMarkovKernel.map R measurable_fst
  let μ : Measure (Θ × (Ω₁ × ℝ)) := Q ⊗ₘ R
  let π : Θ × (Ω₁ × ℝ) → Θ × Ω₁ := fun p ↦ (p.1, p.2.1)
  have hmap_π : μ.map π = Q ⊗ₘ (R.map Prod.fst) := by
    have hcomp : π = Prod.map id Prod.fst := rfl
    rw [hcomp, ← Measure.compProd_map measurable_fst]
  have hdis : (Q ⊗ₘ (R.map Prod.fst)) ⊗ₘ jointCondDistrib Q R =
      μ.map (fun p ↦ (π p, p.2.2)) := by
    rw [← hmap_π, jointCondDistrib]
    dsimp only [π, μ]
    exact compProd_map_condDistrib (μ := Q ⊗ₘ R) (X := fun p : Θ × (Ω₁ × ℝ) ↦ (p.1, p.2.1))
      (Y := fun p : Θ × (Ω₁ × ℝ) ↦ p.2.2)
      (by fun_prop : Measurable (fun p : Θ × (Ω₁ × ℝ) ↦ (p.1, p.2.1))).aemeasurable
      (measurable_snd.comp measurable_snd).aemeasurable
  have h_ae_comp : ∀ᵐ θ ∂Q,
      ((R θ).map Prod.fst) ⊗ₘ
        ((jointCondDistrib Q R).comap (Prod.mk θ) measurable_prodMk_left) = R θ := by
    rcases exists_countable_piSystem_generateFrom_aux Ω₁ with
      ⟨B₁, hB₁_meas, hB₁_pi, hB₁_span, hB₁_gen⟩
    rcases exists_countable_piSystem_generateFrom_aux ℝ with
      ⟨B₂, hB₂_meas, hB₂_pi, hB₂_span, hB₂_gen⟩
    have h_rect : ∀ m n : ℕ, ∀ᵐ θ ∂Q,
        (((R θ).map Prod.fst) ⊗ₘ
          ((jointCondDistrib Q R).comap (Prod.mk θ) measurable_prodMk_left)) (B₁ m ×ˢ B₂ n) =
        R θ (B₁ m ×ˢ B₂ n) := by
      intro m n
      have hm1 : Measurable (fun θ ↦ (((R θ).map Prod.fst) ⊗ₘ
          ((jointCondDistrib Q R).comap (Prod.mk θ) measurable_prodMk_left))
            (B₁ m ×ˢ B₂ n)) := by
        simp_rw [Measure.compProd_apply_prod (hB₁_meas m) (hB₂_meas n), Kernel.comap_apply]
        have heq : (fun θ ↦ ∫⁻ x₁ in B₁ m, jointCondDistrib Q R (θ, x₁) (B₂ n)
            ∂((R θ).map Prod.fst)) =
            fun θ ↦ ∫⁻ x₁, (Set.univ ×ˢ B₁ m).indicator
              (fun p : Θ × Ω₁ ↦ jointCondDistrib Q R p (B₂ n)) (θ, x₁)
              ∂((R.map Prod.fst) θ) := by
          ext θ
          rw [← lintegral_indicator (hB₁_meas m), Kernel.map_apply _ measurable_fst]
          refine lintegral_congr fun x₁ ↦ ?_
          by_cases hx₁ : x₁ ∈ B₁ m <;> simp [hx₁]
        rw [heq]
        exact Measurable.lintegral_kernel_prod_right
          (f := fun θ x₁ ↦ (Set.univ ×ˢ B₁ m).indicator
            (fun p : Θ × Ω₁ ↦ jointCondDistrib Q R p (B₂ n)) (θ, x₁))
          (((jointCondDistrib Q R).measurable_coe (hB₂_meas n)).indicator
            (MeasurableSet.univ.prod (hB₁_meas m)))
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm1
        (R.measurable_coe ((hB₁_meas m).prod (hB₂_meas n))) fun T hT _ ↦ ?_
      have h1 : ∫⁻ θ in T, (((R θ).map Prod.fst) ⊗ₘ
          ((jointCondDistrib Q R).comap (Prod.mk θ) measurable_prodMk_left))
            (B₁ m ×ˢ B₂ n) ∂Q =
          ((Q ⊗ₘ (R.map Prod.fst)) ⊗ₘ jointCondDistrib Q R) ((T ×ˢ B₁ m) ×ˢ B₂ n) := by
        rw [Measure.compProd_apply_prod (hT.prod (hB₁_meas m)) (hB₂_meas n),
          Measure.setLIntegral_compProd
            ((jointCondDistrib Q R).measurable_coe (hB₂_meas n)) hT (hB₁_meas m)]
        refine setLIntegral_congr_fun hT fun θ _ ↦ ?_
        rw [Measure.compProd_apply_prod (hB₁_meas m) (hB₂_meas n),
          Kernel.map_apply _ measurable_fst]
        simp_rw [Kernel.comap_apply]
      have h2 : ((Q ⊗ₘ (R.map Prod.fst)) ⊗ₘ jointCondDistrib Q R) ((T ×ˢ B₁ m) ×ˢ B₂ n) =
          ∫⁻ θ in T, R θ (B₁ m ×ˢ B₂ n) ∂Q := by
        rw [hdis, Measure.map_apply (by fun_prop) ((hT.prod (hB₁_meas m)).prod (hB₂_meas n))]
        have hpre : (fun p : Θ × (Ω₁ × ℝ) ↦ (π p, p.2.2)) ⁻¹' ((T ×ˢ B₁ m) ×ˢ B₂ n) =
            T ×ˢ (B₁ m ×ˢ B₂ n) := by ext p; simp [π, Set.mem_prod, and_assoc]
        rw [hpre, Measure.compProd_apply_prod hT ((hB₁_meas m).prod (hB₂_meas n))]
      exact h1.trans h2
    have h_all : ∀ᵐ θ ∂Q, ∀ m n : ℕ,
        (((R θ).map Prod.fst) ⊗ₘ
          ((jointCondDistrib Q R).comap (Prod.mk θ) measurable_prodMk_left)) (B₁ m ×ˢ B₂ n) =
        R θ (B₁ m ×ˢ B₂ n) :=
      ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ h_rect m n
    filter_upwards [h_all] with θ hθ
    refine MeasureTheory.ext_of_generate_finite
      (Set.image2 (· ×ˢ ·) (Set.range B₁) (Set.range B₂))
      (by rw [hB₁_gen, hB₂_gen]; exact generateFrom_prod_eq hB₁_span hB₂_span)
      (hB₁_pi.prod hB₂_pi)
      (by rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩; exact hθ m n) (by simp)
  filter_upwards [h_ae_comp] with θ hθ
  let κ_θ : Kernel Ω₁ ℝ := (jointCondDistrib Q R).comap (Prod.mk θ) measurable_prodMk_left
  have hθ' : (R θ).map (fun x ↦ (x.1, x.2)) = ((R θ).map Prod.fst) ⊗ₘ κ_θ := by
    have hid : (fun x : Ω₁ × ℝ ↦ (x.1, x.2)) = id := rfl
    rw [hid, Measure.map_id, hθ]
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
    measurable_snd.aemeasurable hθ'] with x₁ hx₁
  change ∫ x₂ : ℝ, x₂ ∂(κ_θ x₁) = _
  rw [← hx₁]

/-- Sharp repaired consistency theorem for Section 3: when `(θ, x₁) ↦ E_θ(X₂ | X₁ = x₁)` is
`(Q ⊗ R^{p₁})`-integrable, the posterior regression curve converges `R_θ^ℕ`-almost surely to
`E_θ(X₂ | X₁ = x₁)` for `(Q ⊗ R^{p₁})`-almost every `(θ, x₁)`. -/
theorem tendsto_ae_posteriorRegCurve_compProd {Θ Ω₁ : Type*} [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁]
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R : Kernel Θ (Ω₁ × ℝ)) [IsMarkovKernel R] (hR : Function.Injective R)
    (hY_int_marginal :
      Integrable (Function.uncurry (jointRegCurve Q R)) (Q ⊗ₘ (R.map Prod.fst))) :
    (∀ᵐ p ∂(Q ⊗ₘ (R.map Prod.fst)), ∀ᵐ x' ∂(Kernel.iidSample R p.1),
      Tendsto (fun n : ℕ ↦ ∫ θ', jointRegCurve Q R θ' p.2
          ∂(((Kernel.finSample R n ×ₖ R.map Prod.fst)†Q) (fun i : Fin n ↦ x' i, p.2)))
        atTop (𝓝 (jointRegCurve Q R p.1 p.2))) ∧
    (∀ᵐ θ ∂Q, ∀ᵐ x₁ ∂((R θ).map Prod.fst), ∀ᵐ x' ∂(Kernel.iidSample R θ),
      Tendsto (fun n : ℕ ↦ ∫ θ', jointRegCurve Q R θ' x₁
          ∂(((Kernel.finSample R n ×ₖ R.map Prod.fst)†Q) (fun i : Fin n ↦ x' i, x₁)))
        atTop (𝓝 (jointRegCurve Q R θ x₁))) := by
  have : IsMarkovKernel (R.map Prod.fst) := Kernel.IsMarkovKernel.map R measurable_fst
  let Y : Θ × Ω₁ → ℝ := Function.uncurry (jointRegCurve Q R)
  have hY_meas : Measurable Y := measurable_jointRegCurve Q R
  let μ_aug : Measure (Θ × (ℕ → Ω₁ × ℝ) × Ω₁) :=
    Q ⊗ₘ (Kernel.iidSample R ×ₖ R.map Prod.fst)
  have hY_int : Integrable (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ Y (p.1, p.2.2)) μ_aug := by
    have hmp : MeasurePreserving (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ (p.1, p.2.2))
        μ_aug (Q ⊗ₘ (R.map Prod.fst)) := by
      refine ⟨by fun_prop, ?_⟩
      have hcomp : (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ (p.1, p.2.2)) = Prod.map id Prod.snd := rfl
      rw [hcomp, ← Measure.compProd_map measurable_snd]
      congr 1; ext θ : 1
      rw [Kernel.map_apply _ measurable_snd, Kernel.prod_apply]
      exact Measure.snd_prod
    exact hmp.integrable_comp_of_integrable hY_int_marginal
  have htend_aug := tendsto_ae_condExp_iidSample_prod hR (R.map Prod.fst) Q hY_meas hY_int
  have hcond_eq : ∀ n : ℕ, ∀ᵐ p ∂μ_aug,
      μ_aug[fun p' ↦ Y (p'.1, p'.2.2) | augPrefixFiltration Θ (Ω₁ × ℝ) Ω₁ n] p =
        ∫ θ', Y (θ', p.2.2)
          ∂(((Kernel.finSample R n ×ₖ R.map Prod.fst)†Q) (fun i : Fin n ↦ p.2.1 i, p.2.2)) := by
    intro n
    let π_n : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ → (Fin n → Ω₁ × ℝ) × Ω₁ :=
      fun p ↦ (fun i : Fin n ↦ p.2.1 i, p.2.2)
    have hπ_meas : Measurable π_n := by fun_prop
    let K_n : Kernel Θ ((Fin n → Ω₁ × ℝ) × Ω₁) := Kernel.finSample R n ×ₖ R.map Prod.fst
    have hf_meas : StronglyMeasurable (fun q : ((Fin n → Ω₁ × ℝ) × Ω₁) × Θ ↦ Y (q.2, q.1.2)) :=
      (hY_meas.comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).stronglyMeasurable
    have hcd := condExp_prod_ae_eq_integral_condDistrib hπ_meas measurable_fst.aemeasurable
      hf_meas hY_int
    have hmap_π : μ_aug.map π_n = K_n ∘ₘ Q := by
      have hcomp : π_n = Prod.map (fun x' (i : Fin n) ↦ x' i) id ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) measurable_snd]
      change Measure.map (Prod.map (fun x' (i : Fin n) ↦ x' i) id) μ_aug.snd = K_n ∘ₘ Q
      rw [Measure.snd_compProd, Measure.map_comp Q _ (by fun_prop)]
      congr 1; ext θ : 1
      rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.prod_apply,
        ← Measure.map_prod_map (Kernel.iidSample R θ) ((R.map Prod.fst) θ)
          (by fun_prop) measurable_id,
        ← Kernel.map_apply _ (by fun_prop), Kernel.iidSample_map_finRestrict, Measure.map_id]
    have hpost : condDistrib Prod.fst π_n μ_aug =ᵐ[μ_aug.map π_n] K_n†Q := by
      refine condDistrib_ae_eq_of_measure_eq_compProd hπ_meas.aemeasurable
        measurable_fst.aemeasurable ?_
      have hpair : (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ (π_n p, p.1)) =
          Prod.swap ∘ Prod.map id (fun q : (ℕ → Ω₁ × ℝ) × Ω₁ ↦ (fun i : Fin n ↦ q.1 i, q.2)) :=
        rfl
      have hprod_map : μ_aug.map
          (Prod.map id (fun q : (ℕ → Ω₁ × ℝ) × Ω₁ ↦ (fun i : Fin n ↦ q.1 i, q.2))) =
          Q ⊗ₘ K_n := by
        rw [← Measure.compProd_map (by fun_prop)]
        congr 1; ext θ : 1
        rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.prod_apply]
        change Measure.map (Prod.map (fun x' (i : Fin n) ↦ x' i) id)
          ((Kernel.iidSample R θ).prod ((R.map Prod.fst) θ)) = _
        rw [← Measure.map_prod_map (Kernel.iidSample R θ) ((R.map Prod.fst) θ)
            (by fun_prop) measurable_id,
          ← Kernel.map_apply _ (by fun_prop), Kernel.iidSample_map_finRestrict, Measure.map_id]
      rw [hpair, ← Measure.map_map measurable_swap (measurable_id.prodMap (by fun_prop)),
        hprod_map, ← compProd_posterior_eq_map_swap, hmap_π]
    filter_upwards [hcd, ae_of_ae_map hπ_meas.aemeasurable hpost] with p hp_cd hp_post
    change μ_aug[fun a ↦ Y (a.1, (π_n a).2) | MeasurableSpace.comap π_n inferInstance] p = _
    rw [hp_cd, hp_post]
  rw [← ae_all_iff] at hcond_eq
  have htend_post : ∀ᵐ p ∂μ_aug,
      Tendsto (fun n : ℕ ↦ ∫ θ', Y (θ', p.2.2)
          ∂(((Kernel.finSample R n ×ₖ R.map Prod.fst)†Q) (fun i : Fin n ↦ p.2.1 i, p.2.2)))
        atTop (𝓝 (Y (p.1, p.2.2))) := by
    filter_upwards [htend_aug, hcond_eq] with p hp hpeq
    exact hp.congr hpeq
  let reorder : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ → (Θ × Ω₁) × (ℕ → Ω₁ × ℝ) :=
    fun p ↦ ((p.1, p.2.2), p.2.1)
  have hreorder_meas : Measurable reorder :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  let κ_iid : Kernel (Θ × Ω₁) (ℕ → Ω₁ × ℝ) :=
    (Kernel.iidSample R).comap Prod.fst measurable_fst
  have hmap_reorder : μ_aug.map reorder = (Q ⊗ₘ (R.map Prod.fst)) ⊗ₘ κ_iid := by
    refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
    let ν₁ : Measure (Θ × Ω₁) :=
      (μ_aug.restrict (reorder ⁻¹' (Set.univ ×ˢ B))).map (fun p ↦ (p.1, p.2.2))
    let ν₂ : Measure (Θ × Ω₁) :=
      (Q ⊗ₘ (R.map Prod.fst)).withDensity (fun q ↦ κ_iid q B)
    have hproj_meas : Measurable (fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ (p.1, p.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have h12 : ν₁ = ν₂ := by
      refine Measure.ext_prod fun {T} {A₁} hT hA₁ ↦ ?_
      dsimp only [ν₁, ν₂]
      rw [Measure.map_apply hproj_meas (hT.prod hA₁),
        Measure.restrict_apply (hproj_meas (hT.prod hA₁)),
        withDensity_apply _ (hT.prod hA₁),
        Measure.setLIntegral_compProd (κ_iid.measurable_coe hB) hT hA₁,
        show ((fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ (p.1, p.2.2)) ⁻¹' (T ×ˢ A₁)) ∩
          (reorder ⁻¹' (Set.univ ×ˢ B)) = T ×ˢ (B ×ˢ A₁) by
          ext p; simp [reorder, Set.mem_prod, and_assoc, and_comm],
        Measure.compProd_apply_prod hT (hB.prod hA₁)]
      refine setLIntegral_congr_fun hT fun θ _ ↦ ?_
      dsimp only [κ_iid, Kernel.comap_apply]
      rw [Kernel.prod_apply_prod, setLIntegral_const, mul_comm]
    have heval := congrArg (fun ν : Measure (Θ × Ω₁) ↦ ν A) h12
    dsimp only [ν₁, ν₂] at heval
    rw [Measure.map_apply hproj_meas hA,
      Measure.restrict_apply (hproj_meas hA),
      withDensity_apply _ hA, ← Measure.compProd_apply_prod hA hB] at heval
    rw [Measure.map_apply hreorder_meas (hA.prod hB),
      show reorder ⁻¹' (A ×ˢ B) =
        ((fun p : Θ × (ℕ → Ω₁ × ℝ) × Ω₁ ↦ (p.1, p.2.2)) ⁻¹' A) ∩ (reorder ⁻¹' (Set.univ ×ˢ B)) by
        ext p; simp [reorder], heval]
  have h_set_meas : MeasurableSet {q : (Θ × Ω₁) × (ℕ → Ω₁ × ℝ) |
      Tendsto (fun n ↦ ∫ θ', Y (θ', q.1.2)
          ∂(((Kernel.finSample R n ×ₖ R.map Prod.fst)†Q) (fun i : Fin n ↦ q.2 i, q.1.2)))
        atTop (𝓝 (Y (q.1.1, q.1.2)))} := by
    refine MeasureTheory.measurableSet_tendsto_fun (fun n ↦ ?_)
      (hY_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst)))
    have hsm : StronglyMeasurable (fun z : (Fin n → Ω₁ × ℝ) × Ω₁ ↦
        ∫ θ', Y (θ', z.2) ∂(((Kernel.finSample R n ×ₖ R.map Prod.fst)†Q) z)) :=
      (hY_meas.comp (measurable_snd.prodMk
        (measurable_snd.comp measurable_fst))).stronglyMeasurable.integral_kernel_prod_right'
    exact hsm.measurable.comp (by fun_prop)
  have h_ae_reordered : ∀ᵐ q ∂((Q ⊗ₘ (R.map Prod.fst)) ⊗ₘ κ_iid),
      Tendsto (fun n ↦ ∫ θ', Y (θ', q.1.2)
          ∂(((Kernel.finSample R n ×ₖ R.map Prod.fst)†Q) (fun i : Fin n ↦ q.2 i, q.1.2)))
        atTop (𝓝 (Y (q.1.1, q.1.2))) := by
    rw [← hmap_reorder, ae_map_iff hreorder_meas.aemeasurable h_set_meas]
    exact htend_post
  have h_first : ∀ᵐ p ∂(Q ⊗ₘ (R.map Prod.fst)), ∀ᵐ x' ∂(Kernel.iidSample R p.1),
      Tendsto (fun n ↦ ∫ θ', jointRegCurve Q R θ' p.2
          ∂(((Kernel.finSample R n ×ₖ R.map Prod.fst)†Q) (fun i : Fin n ↦ x' i, p.2)))
        atTop (𝓝 (jointRegCurve Q R p.1 p.2)) :=
    (Measure.ae_compProd_iff h_set_meas).1 h_ae_reordered
  refine ⟨h_first, ?_⟩
  let S_compl : Set ((Θ × Ω₁) × (ℕ → Ω₁ × ℝ)) :=
    {q | ¬ Tendsto (fun n ↦ ∫ θ', Y (θ', q.1.2)
        ∂(((Kernel.finSample R n ×ₖ R.map Prod.fst)†Q) (fun i : Fin n ↦ q.2 i, q.1.2)))
      atTop (𝓝 (Y (q.1.1, q.1.2)))}
  have h_set_meas_compl : MeasurableSet S_compl := h_set_meas.compl
  have h_set_meas2 : MeasurableSet {p : Θ × Ω₁ | ∀ᵐ x' ∂(Kernel.iidSample R p.1),
      Tendsto (fun n ↦ ∫ θ', jointRegCurve Q R θ' p.2
          ∂(((Kernel.finSample R n ×ₖ R.map Prod.fst)†Q) (fun i : Fin n ↦ x' i, p.2)))
        atTop (𝓝 (jointRegCurve Q R p.1 p.2))} := by
    have h_eq : {p : Θ × Ω₁ | ∀ᵐ x' ∂(Kernel.iidSample R p.1),
        Tendsto (fun n ↦ ∫ θ', jointRegCurve Q R θ' p.2
            ∂(((Kernel.finSample R n ×ₖ R.map Prod.fst)†Q) (fun i : Fin n ↦ x' i, p.2)))
          atTop (𝓝 (jointRegCurve Q R p.1 p.2))} =
        {p : Θ × Ω₁ | κ_iid p (Prod.mk p ⁻¹' S_compl) = 0} := by
      ext p
      simp only [ae_iff, κ_iid, S_compl, Kernel.comap_apply, Set.mem_ofPred_eq, Y,
        Function.uncurry_apply_pair]
      rfl
    rw [h_eq]
    exact measurableSet_eq_fun
      (Kernel.measurable_kernel_prodMk_left h_set_meas_compl) measurable_const
  filter_upwards [(Measure.ae_compProd_iff h_set_meas2).1 h_first] with θ hθ
  simpa only [Kernel.map_apply R measurable_fst θ] using hθ

end Discrepancy2Consistency

end Papers.arxiv_2207_09573
