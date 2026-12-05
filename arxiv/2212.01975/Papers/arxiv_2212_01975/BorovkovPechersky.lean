module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. A. Pechersky, E. L. Presman, A. A.
   Yambartsev, "Sojourn times of Markov symmetric processes in continuous time",
   arXiv:2212.01975, https://arxiv.org/abs/2212.01975. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01975.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Order.ProjIcc

/-!
# Borovkov--Pechersky Integral-Functional Theorem (`arXiv:2212.01975`)

Formalization of the Borovkov--Pechersky integral-functional convergence theorem (Theorem 4.3,
`\label{BPtheorem}`) in Section 4.2 of Pechersky, Presman, and Yambartsev (`arXiv:2212.01975`,
`1DCase_v20_2nd_revision.tex`).

## Main declarations

* `bp_fdd_integral_eq`: Fubini identity equating the expectation of a product of occupation
  times with the multi-time integral of finite-dimensional exceedance probabilities.
* `borovkovPechersky_integral_tendstoInDistribution`: convergence in distribution of continuous
  integral functionals `∫ t in (0 : ℝ)..T, φ (ζ N t ω)` from convergence of integrated
  finite-dimensional distribution functions.

## Source correspondence

* Section 4.2 (Theorem 4.4):
  `borovkovPechersky_integral_tendstoInDistribution`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Polynomial Topology

namespace Papers.arxiv_2212_01975

/-! ### Borovkov--Pechersky Integral-Functional Theorem (`\label{BPtheorem}`) -/

private lemma bp_poly_eval_eq_sub_integral (p : ℝ[X]) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    p.eval x = p.eval 1 -
      ∫ u in Set.Ioc (0 : ℝ) 1, p.derivative.eval u * (if x < u then 1 else 0) := by
  let g : ℝ → ℝ := fun u ↦ p.derivative.eval u * (if x < u then 1 else 0)
  have h0x_int : IntegrableOn g (Set.Ioc 0 x) :=
    (integrableOn_zero : IntegrableOn (fun _ ↦ (0 : ℝ)) (Set.Ioc 0 x)).congr_fun
      (g := g) (fun u hu ↦ by dsimp only [g]; simp [not_lt.mpr hu.2]) measurableSet_Ioc
  have hx1_int : IntegrableOn g (Set.Ioc x 1) :=
    (p.derivative.continuous.continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).congr_fun
      (g := g) (fun u hu ↦ by dsimp only [g]; simp [hu.1]) measurableSet_Ioc
  have h0x : ∫ u in Set.Ioc (0 : ℝ) x, g u = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
      dsimp only [g]; simp [not_lt.mpr hu.2]
  have hx1 : ∫ u in Set.Ioc x 1, g u = p.eval 1 - p.eval x := by
    rw [setIntegral_congr_fun measurableSet_Ioc (f := g)
        (g := fun u ↦ p.derivative.eval u)
        (fun u hu ↦ by dsimp only [g]; simp [hu.1]),
      ← intervalIntegral.integral_of_le hx.2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ p.hasDerivAt u)
      (p.derivative.continuous.intervalIntegrable x 1)
  rw [← Set.Ioc_union_Ioc_eq_Ioc hx.1 hx.2,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      h0x_int hx1_int,
    h0x, hx1, zero_add]
  ring

/-- Fubini identity equating the expectation of a product of occupation times over `(0, T]` with
the integral over `[0, T]^ℓ` of finite-dimensional exceedance probabilities. -/
theorem bp_fdd_integral_eq {T : ℝ} (_hT : 0 ≤ T) (ℓ : ℕ) (u : Fin ℓ → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : ℝ → Ω → ℝ}
    (hζ : AEStronglyMeasurable (Function.uncurry ζ)
      ((volume.restrict (Set.Ioc 0 T)).prod P)) :
    IntegrableOn (fun t : Fin ℓ → ℝ ↦ P.real {ω | ∀ i, ζ (t i) ω < u i})
        (Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T)) ∧
      ∫ ω, (∏ i : Fin ℓ, ∫ t in Set.Ioc (0 : ℝ) T,
          (if ζ t ω < u i then (1 : ℝ) else 0)) ∂P =
        ∫ t in Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T),
          P.real {ω | ∀ i, ζ (t i) ω < u i} := by
  let μT : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
  let μPi : Measure (Fin ℓ → ℝ) := Measure.pi (fun _ : Fin ℓ ↦ μT)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have hμPi :
      μPi = volume.restrict (Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T)) := by
    dsimp only [μPi, μT]; rw [← Measure.restrict_pi_pi]
    exact Measure.restrict_congr_set <|
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin ℓ ↦ volume)).trans
        (by rw [Set.pi_univ_Icc])
  let ind (i : Fin ℓ) : ℝ × Ω → ℝ := fun p ↦ if ζ p.1 p.2 < u i then 1 else 0
  have hind (i : Fin ℓ) : AEStronglyMeasurable (ind i) (μT.prod P) :=
    ((Measurable.ite measurableSet_Iio measurable_const measurable_const).comp_aemeasurable
      hζ.aemeasurable).aestronglyMeasurable
  let F : (Fin ℓ → ℝ) × Ω → ℝ := fun p ↦ ∏ i : Fin ℓ, ind i (p.1 i, p.2)
  have hF_meas : AEStronglyMeasurable F (μPi.prod P) :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
      (hind i).comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_eval (fun _ ↦ μT) i).prodMap
          (QuasiMeasurePreserving.id (μ := P)))
  have hF_int : Integrable F (μPi.prod P) :=
    Integrable.of_bound hF_meas 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
        dsimp only [ind]; split_ifs <;> norm_num)
  have hprob_ae :
      (fun t ↦ ∫ ω, F (t, ω) ∂P) =ᵐ[μPi] fun t ↦ P.real {ω | ∀ i, ζ (t i) ω < u i} := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (Measure.quasiMeasurePreserving_eval _ i).ae
      hζ.prodMk_left] with t ht
    let S : Set Ω := {ω | ∀ i, ζ (t i) ω < u i}
    have hS : NullMeasurableSet S P := by
      rw [show S = ⋂ i, {ω | Function.uncurry ζ (Function.eval i t, ω) < u i} by
        ext; simp [S]]
      exact NullMeasurableSet.iInter fun i ↦
        nullMeasurableSet_lt (ht i).aemeasurable aemeasurable_const
    have hF_ind : (fun ω ↦ F (t, ω)) = S.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; rw [Set.indicator_apply]; by_cases hω : ω ∈ S
      · rw [ite_eq_left hω]
        exact Finset.prod_eq_one fun i _ ↦ by dsimp only [ind]; simp [hω i]
      · rw [ite_eq_right hω]
        obtain ⟨i, hi⟩ := by simpa only [S, Set.mem_ofPred_eq, not_forall] using hω
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by dsimp only [ind]; simp [hi])
    rw [hF_ind, integral_congr_ae (indicator_ae_eq_of_ae_eq_set hS.toMeasurable_ae_eq.symm),
      integral_indicator (measurableSet_toMeasurable P S), setIntegral_const, smul_eq_mul,
      mul_one]
    simp only [measureReal_def, measure_toMeasurable]; rfl
  exact ⟨by rw [IntegrableOn, ← hμPi]; exact hF_int.integral_prod_left.congr hprob_ae,
    by
      have hLHS : (fun ω ↦ ∏ i : Fin ℓ, ∫ t in Set.Ioc (0 : ℝ) T,
          (if ζ t ω < u i then (1 : ℝ) else 0)) =
          fun ω ↦ ∫ t : Fin ℓ → ℝ, F (t, ω) ∂μPi := by
        ext ω
        exact (MeasureTheory.integral_fintype_prod_eq_prod (fun i t ↦ ind i (t, ω))).symm
      rw [hLHS, ← integral_prod_symm F hF_int, integral_prod F hF_int,
        integral_congr_ae hprob_ae, hμPi]⟩

private def bpFof {Ω₀ : Type*} (T : ℝ) (ξ : ℝ → Ω₀ → ℝ) (ω : Ω₀) (v : ℝ) : ℝ :=
  ∫ t in Set.Ioc (0 : ℝ) T, (if ξ t ω < v then (1 : ℝ) else 0)

private lemma bpFof_abs_le {Ω₀ : Type*} {T : ℝ} (hT : 0 ≤ T) (ξ : ℝ → Ω₀ → ℝ)
    (ω : Ω₀) (v : ℝ) : |bpFof T ξ ω v| ≤ T := by
  rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∫ t in Set.Ioc (0 : ℝ) T, ‖if ξ t ω < v then (1 : ℝ) else 0‖ ≤
      ∫ _ in Set.Ioc (0 : ℝ) T, (1 : ℝ) :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
      (Eventually.of_forall fun t ↦ by
        dsimp only; rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  simpa [Real.volume_real_Ioc_of_le hT] using hle

private lemma bp_pow_integral_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {T : ℝ} (hT : 0 ≤ T) (p : ℝ[X]) (ℓ : ℕ) (Md : ℝ)
    (hMd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖p.derivative.eval x‖ ≤ Md) {ξ : ℝ → Ω₀ → ℝ}
    (hξ_mem : ∀ t ω, ξ t ω ∈ Set.Icc (0 : ℝ) 1)
    (hξ_meas : AEStronglyMeasurable (Function.uncurry ξ)
      ((volume.restrict (Set.Ioc 0 T)).prod P₀)) :
    let μ₁Pi : Measure (Fin ℓ → ℝ) :=
      Measure.pi (fun _ : Fin ℓ ↦ volume.restrict (Set.Ioc 0 1))
    let cS (S : Finset (Fin ℓ)) (u : Fin ℓ → ℝ) : ℝ :=
      (T * p.eval 1) ^ (Finset.univ \ S).card * ∏ i ∈ S, (-p.derivative.eval (u i))
    ∫ ω, (∫ t in (0 : ℝ)..T, p.eval (ξ t ω)) ^ ℓ ∂P₀ =
      ∑ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset,
        ∫ u : Fin ℓ → ℝ, cS S u * ∫ ω, (∏ i ∈ S, bpFof T ξ ω (u i)) ∂P₀ ∂μ₁Pi ∧
      ∀ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset,
        Integrable (fun u ↦ cS S u * ∫ ω, (∏ i ∈ S, bpFof T ξ ω (u i)) ∂P₀) μ₁Pi := by
  let μT : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let μ₁Pi : Measure (Fin ℓ → ℝ) := Measure.pi (fun _ : Fin ℓ ↦ μ₁)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    ⟨by
      dsimp only [μ₁]
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  have : IsProbabilityMeasure μ₁Pi := by dsimp only [μ₁Pi]; infer_instance
  have hIoc_ae : (Set.univ.pi fun _ : Fin ℓ ↦ Set.Ioc (0 : ℝ) 1) ∈ ae μ₁Pi := by
    rw [MeasureTheory.mem_ae_iff]
    rw [measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) (measure_ne_top _ _),
      measure_univ,
      show μ₁Pi (Set.univ.pi fun _ : Fin ℓ ↦ Set.Ioc (0 : ℝ) 1) = 1 by
        dsimp only [μ₁Pi, μ₁]; simp [Measure.pi_pi, Real.volume_Ioc],
      tsub_self]
  let cS (S : Finset (Fin ℓ)) (u : Fin ℓ → ℝ) : ℝ :=
    (T * p.eval 1) ^ (Finset.univ \ S).card * ∏ i ∈ S, (-p.derivative.eval (u i))
  have hFm : AEStronglyMeasurable (Function.uncurry (bpFof T ξ)) (P₀.prod μ₁) := by
    have hqmp : QuasiMeasurePreserving (fun q : (Ω₀ × ℝ) × ℝ ↦ (q.2, q.1.1))
        ((P₀.prod μ₁).prod μT) (μT.prod P₀) :=
      (Measure.measurePreserving_swap (μ := P₀) (ν := μT)).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id (μ := μT)))
    have hdiff : AEMeasurable (fun q : (Ω₀ × ℝ) × ℝ ↦ ξ q.2 q.1.1 - q.1.2)
        ((P₀.prod μ₁).prod μT) :=
      (hξ_meas.comp_quasiMeasurePreserving hqmp).aemeasurable.sub
        (measurable_snd.comp measurable_fst).aemeasurable
    have hind_m : AEStronglyMeasurable
        (fun q : (Ω₀ × ℝ) × ℝ ↦ if ξ q.2 q.1.1 < q.1.2 then (1 : ℝ) else 0)
        ((P₀.prod μ₁).prod μT) := by
      have heq : (fun q : (Ω₀ × ℝ) × ℝ ↦ if ξ q.2 q.1.1 < q.1.2 then (1 : ℝ) else 0) =
          (fun x : ℝ ↦ if x < 0 then (1 : ℝ) else 0) ∘
            (fun q : (Ω₀ × ℝ) × ℝ ↦ ξ q.2 q.1.1 - q.1.2) := by
        ext q; simp [sub_neg]
      rw [heq]
      exact ((Measurable.ite measurableSet_Iio measurable_const
        measurable_const).comp_aemeasurable hdiff).aestronglyMeasurable
    exact hind_m.integral_prod_right'
  have hI_ae : ∀ᵐ ω ∂P₀, (∫ t in (0 : ℝ)..T, p.eval (ξ t ω)) ^ ℓ =
      ∫ u : Fin ℓ → ℝ, ∏ i : Fin ℓ,
        ((-p.derivative.eval (u i)) * bpFof T ξ ω (u i) + T * p.eval 1) ∂μ₁Pi := by
    filter_upwards [hξ_meas.prodMk_right] with ω hω
    have hsnd : ∀ᵐ q : ℝ × ℝ ∂(μT.prod μ₁), q.2 ∈ Set.Ioc (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := μ₁)).ae
        (ae_restrict_mem measurableSet_Ioc)
    have hind_m : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ if ξ q.1 ω < q.2 then (1 : ℝ) else 0) (μT.prod μ₁) := by
      have heq : (fun q : ℝ × ℝ ↦ if ξ q.1 ω < q.2 then (1 : ℝ) else 0) =
          (fun x : ℝ ↦ if x < 0 then (1 : ℝ) else 0) ∘
            (fun q : ℝ × ℝ ↦ ξ q.1 ω - q.2) := by
        ext q; simp [sub_neg]
      rw [heq]
      exact ((Measurable.ite measurableSet_Iio measurable_const
        measurable_const).comp_aemeasurable
        (hω.comp_fst.aemeasurable.sub measurable_snd.aemeasurable)).aestronglyMeasurable
    have hswap_int : Integrable
        (fun q : ℝ × ℝ ↦ p.derivative.eval q.2 * (if ξ q.1 ω < q.2 then 1 else 0))
        (μT.prod μ₁) := Integrable.of_bound
      ((p.derivative.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul hind_m)
      (max Md 0) (by
      filter_upwards [hsnd] with ⟨t, v⟩ hv
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |(if ξ t ω < v then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      exact (mul_le_mul ((hMd v (Set.Ioc_subset_Icc_self hv)).trans (le_max_left _ _)) h1
        (abs_nonneg _) (le_max_right _ _)).trans_eq (mul_one _))
    have hI : ∫ t in (0 : ℝ)..T, p.eval (ξ t ω) =
        ∫ v : ℝ, ((-p.derivative.eval v) * bpFof T ξ ω v + T * p.eval 1) ∂μ₁ := by
      have hprod_right : Integrable
          (fun v : ℝ ↦ (-p.derivative.eval v) * bpFof T ξ ω v) μ₁ := by
        refine hswap_int.integral_prod_right.neg.congr (Eventually.of_forall fun v ↦ ?_)
        dsimp only [Pi.neg_apply, bpFof]
        rw [integral_const_mul, neg_mul]
      rw [intervalIntegral.integral_of_le hT]
      simp_rw [fun t ↦ bp_poly_eval_eq_sub_integral p (hξ_mem t ω)]
      rw [integral_sub (integrable_const _) hswap_int.integral_prod_left, integral_const,
        smul_eq_mul, show μT.real Set.univ = T by
          simp [μT, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hT],
        integral_integral_swap hswap_int,
        integral_add hprod_right (integrable_const _), integral_const, smul_eq_mul,
        MeasureTheory.probReal_univ, one_mul, sub_eq_add_neg]
      simp_rw [neg_mul, integral_neg, integral_const_mul, bpFof]
      rw [add_comm]
    have hpow := (MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin ℓ)
      (fun v ↦ (-p.derivative.eval v) * bpFof T ξ ω v + T * p.eval 1) (μ := μ₁)).symm
    rw [Fintype.card_fin] at hpow
    rw [hI]
    exact hpow
  have hexp_sum (u : Fin ℓ → ℝ) (ω : Ω₀) :
      (∏ i : Fin ℓ, ((-p.derivative.eval (u i)) * bpFof T ξ ω (u i) + T * p.eval 1)) =
        ∑ S ∈ (Finset.univ : Finset (Fin ℓ)).powerset,
          cS S u * ∏ i ∈ S, bpFof T ξ ω (u i) := by
    rw [Finset.prod_add]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]; dsimp only [cS]; ring
  have hS_int (S : Finset (Fin ℓ)) : Integrable (fun q : (Fin ℓ → ℝ) × Ω₀ ↦
      cS S q.1 * ∏ i ∈ S, bpFof T ξ q.2 (q.1 i)) (μ₁Pi.prod P₀) := by
    have hqmp (i : Fin ℓ) : QuasiMeasurePreserving (fun q : (Fin ℓ → ℝ) × Ω₀ ↦ (q.2, q.1 i))
        (μ₁Pi.prod P₀) (P₀.prod μ₁) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.comp
        ((Measure.quasiMeasurePreserving_eval _ i).prodMap
          (QuasiMeasurePreserving.id (μ := P₀)))
    refine Integrable.of_bound ((aestronglyMeasurable_const.mul
      (Finset.aestronglyMeasurable_fun_prod S fun i _ ↦
        (p.derivative.continuous.measurable.neg.comp
          ((measurable_pi_apply i).comp measurable_fst)).aestronglyMeasurable)).mul
      (Finset.aestronglyMeasurable_fun_prod S fun i _ ↦
        hFm.comp_quasiMeasurePreserving (hqmp i)))
      ((|T * p.eval 1| ^ (Finset.univ \ S).card * max Md 0 ^ S.card) * T ^ S.card) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hIoc_ae] with ⟨u, ω⟩ hu
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Finset.abs_prod, Finset.abs_prod]
      gcongr
      · refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_).trans_eq
          (Finset.prod_const _)
        rw [abs_neg]
        exact (hMd (u i) (Set.Ioc_subset_Icc_self (hu i (Set.mem_univ i)))).trans
          (le_max_left _ _)
      · exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          fun i _ ↦ bpFof_abs_le hT ξ ω (u i)).trans_eq (Finset.prod_const _))
  have hprod_int_swap : Integrable (fun q : (Fin ℓ → ℝ) × Ω₀ ↦
      ∏ i : Fin ℓ, ((-p.derivative.eval (q.1 i)) * bpFof T ξ q.2 (q.1 i) + T * p.eval 1))
      (μ₁Pi.prod P₀) := by
    simp_rw [hexp_sum]
    exact integrable_finsetSum _ fun S _ ↦ hS_int S
  have hprod_int : Integrable (fun q : Ω₀ × (Fin ℓ → ℝ) ↦
      ∏ i : Fin ℓ, ((-p.derivative.eval (q.2 i)) * bpFof T ξ q.1 (q.2 i) + T * p.eval 1))
      (P₀.prod μ₁Pi) := hprod_int_swap.swap
  refine ⟨?_, fun S _ ↦ (hS_int S).integral_prod_left.congr (Eventually.of_forall fun u ↦
    integral_const_mul (cS S u) _)⟩
  rw [integral_congr_ae hI_ae, integral_integral_swap hprod_int,
    ← integral_prod (fun q : (Fin ℓ → ℝ) × Ω₀ ↦ ∏ i : Fin ℓ,
      ((-p.derivative.eval (q.1 i)) * bpFof T ξ q.2 (q.1 i) + T * p.eval 1)) hprod_int_swap]
  simp_rw [hexp_sum]; rw [integral_finsetSum _ fun S _ ↦ hS_int S]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [integral_prod _ (hS_int S)]; simp_rw [integral_const_mul]; rfl

private lemma bp_term_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {T : ℝ} (hT : 0 ≤ T) {ℓ : ℕ} (S : Finset (Fin ℓ))
    (e : Fin S.card ≃ S) {ξ : ℝ → Ω₀ → ℝ}
    (hξ : AEStronglyMeasurable (Function.uncurry ξ)
      ((volume.restrict (Set.Ioc 0 T)).prod P₀))
    (u : Fin ℓ → ℝ) :
    ∫ ω, (∏ i ∈ S, bpFof T ξ ω (u i)) ∂P₀ =
      ∫ t in Set.pi Set.univ (fun _ : Fin S.card ↦ Set.Icc (0 : ℝ) T),
        P₀.real {ω | ∀ j, ξ (t j) ω < u (e j).1} := by
  have hp_eq (ω : Ω₀) : (∏ i ∈ S, bpFof T ξ ω (u i)) =
      ∏ j : Fin S.card, bpFof T ξ ω (u (e j).1) := by
    rw [← Finset.prod_coe_sort S fun i ↦ bpFof T ξ ω (u i)]
    exact (Fintype.prod_equiv e (fun j ↦ bpFof T ξ ω (u (e j).1))
      (fun i ↦ bpFof T ξ ω (u i.1)) fun _ ↦ rfl).symm
  simp_rw [hp_eq]; exact (bp_fdd_integral_eq hT S.card (fun j ↦ u (e j).1) hξ).2

private lemma bp_poly_moment_tendsto {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℝ} (hT : 0 ≤ T) {ζ : (N : ℕ) → ℝ → Ω N → ℝ} {ζ' : ℝ → Ω' → ℝ}
    (hζ_mem : ∀ N t ω, ζ N t ω ∈ Set.Icc (0 : ℝ) 1)
    (hζ'_mem : ∀ t ω', ζ' t ω' ∈ Set.Icc (0 : ℝ) 1)
    (hζ_meas : ∀ N, AEStronglyMeasurable (Function.uncurry (ζ N))
      ((volume.restrict (Set.Ioc 0 T)).prod (P N)))
    (hζ'_meas : AEStronglyMeasurable (Function.uncurry ζ')
      ((volume.restrict (Set.Ioc 0 T)).prod P'))
    (hfdd : ∀ (ℓ : ℕ) (u : Fin ℓ → ℝ), (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto (fun N ↦ ∫ t in Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T),
          (P N).real {ω | ∀ i, ζ N (t i) ω < u i})
        atTop (𝓝 (∫ t in Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T),
          P'.real {ω' | ∀ i, ζ' (t i) ω' < u i})))
    (p : ℝ[X]) (ℓ : ℕ) :
    Tendsto (fun N ↦ ∫ ω, (∫ t in (0 : ℝ)..T, p.eval (ζ N t ω)) ^ ℓ ∂(P N)) atTop
      (𝓝 (∫ ω', (∫ t in (0 : ℝ)..T, p.eval (ζ' t ω')) ^ ℓ ∂P')) := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let μ₁Pi : Measure (Fin ℓ → ℝ) := Measure.pi (fun _ : Fin ℓ ↦ μ₁)
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    ⟨by
      dsimp only [μ₁]
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  have : IsProbabilityMeasure μ₁Pi := by dsimp only [μ₁Pi]; infer_instance
  obtain ⟨Md, hMd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.derivative.continuous.continuousOn
  have hIoc_ae : (Set.univ.pi fun _ : Fin ℓ ↦ Set.Ioc (0 : ℝ) 1) ∈ ae μ₁Pi := by
    rw [MeasureTheory.mem_ae_iff]
    rw [measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) (measure_ne_top _ _),
      measure_univ,
      show μ₁Pi (Set.univ.pi fun _ : Fin ℓ ↦ Set.Ioc (0 : ℝ) 1) = 1 by
        dsimp only [μ₁Pi, μ₁]; simp [Measure.pi_pi, Real.volume_Ioc],
      tsub_self]
  have hLHS (N : ℕ) := bp_pow_integral_eq hT p ℓ Md hMd (hζ_mem N) (hζ_meas N)
  have hRHS := bp_pow_integral_eq hT p ℓ Md hMd hζ'_mem hζ'_meas
  simp_rw [fun N ↦ (hLHS N).1, hRHS.1]
  refine tendsto_finsetSum _ fun S hS ↦ ?_
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine tendsto_integral_of_dominated_convergence (fun _ ↦
      (|T * p.eval 1| ^ (Finset.univ \ S).card * max Md 0 ^ S.card) * T ^ S.card)
    (fun N ↦ ((hLHS N).2 S hS).aestronglyMeasurable) (integrable_const _) (fun N ↦ ?_) ?_
  · filter_upwards [hIoc_ae] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Finset.abs_prod]
    have hprod_d : ∏ i ∈ S, |-p.derivative.eval (u i)| ≤ max Md 0 ^ S.card := by
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_).trans_eq
        (Finset.prod_const _)
      rw [abs_neg]
      exact (hMd (u i) (Set.Ioc_subset_Icc_self (hu i (Set.mem_univ i)))).trans
        (le_max_left _ _)
    have hprod_b : |∫ ω, (∏ i ∈ S, bpFof T (ζ N) ω (u i)) ∂(P N)| ≤ T ^ S.card := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := T ^ S.card)
        (Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        fun i _ ↦ bpFof_abs_le hT (ζ N) ω (u i)).trans_eq (Finset.prod_const _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hprod_d (by positivity)) hprod_b (abs_nonneg _)
      (by positivity)
  · filter_upwards [hIoc_ae] with u hu
    simp_rw [bp_term_eq hT S e (hζ_meas _) u, bp_term_eq hT S e hζ'_meas u]
    exact tendsto_const_nhds.mul (hfdd S.card (fun j ↦ u (e j).1) fun j ↦
      Set.Ioc_subset_Icc_self (hu (e j).1 (Set.mem_univ _)))

private lemma bp_integral_aemeasurable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {T : ℝ} (hT : 0 ≤ T) (φ : C(Set.Icc (0 : ℝ) 1, ℝ))
    {φExt : ℝ → ℝ} (hφ_eq : φExt = fun x ↦ φ (Set.projIcc 0 1 zero_le_one x))
    (hφ_cont : Continuous φExt) (M₀ : ℝ) (hM₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖φExt x‖ ≤ M₀)
    {ξ : ℝ → Ω₀ → ℝ} (hξ_mem : ∀ t ω, ξ t ω ∈ Set.Icc (0 : ℝ) 1)
    (hξ_meas : AEStronglyMeasurable (Function.uncurry ξ)
      ((volume.restrict (Set.Ioc 0 T)).prod P₀)) :
    AEMeasurable (fun ω ↦ ∫ t in (0 : ℝ)..T, φ ⟨ξ t ω, hξ_mem t ω⟩) P₀ := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨by simp⟩
  have hint : Integrable (fun q : ℝ × Ω₀ ↦ φExt (ξ q.1 q.2))
      ((volume.restrict (Set.Ioc 0 T)).prod P₀) :=
    Integrable.of_bound (hφ_cont.measurable.comp_aemeasurable
      hξ_meas.aemeasurable).aestronglyMeasurable (max M₀ 0) (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs]; exact (hM₀ (ξ q.1 q.2) (hξ_mem q.1 q.2)).trans (le_max_left _ _))
  exact hint.integral_prod_right.aestronglyMeasurable.aemeasurable.congr
    (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [intervalIntegral.integral_of_le hT]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        simp [hφ_eq, Set.projIcc_of_mem zero_le_one (hξ_mem t ω)]))

private lemma bp_poly_approx_bound {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {T : ℝ} (hT : 0 ≤ T) (φ : C(Set.Icc (0 : ℝ) 1, ℝ))
    (φExt : ℝ → ℝ) (hφ_eq : φExt = fun x ↦ φ (Set.projIcc 0 1 zero_le_one x))
    (hφ_cont : Continuous φExt) (M₀ M δ η ε : ℝ)
    (hη_le1 : η * T ≤ 1) (hη_ltδ : η * T < δ)
    (hM_eq : M = T * max M₀ 0 + 1) (hM₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖φExt x‖ ≤ M₀)
    (f : BoundedContinuousFunction ℝ ℝ) (Q p : ℝ[X])
    (hQ : ∀ x ∈ Set.Icc (-M) M, |f x - Q.eval x| < ε / 6)
    (hQu : ∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M,
      dist x y < δ → dist (Q.eval x) (Q.eval y) < ε / 6)
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x - φExt x| < η)
    {ξ : ℝ → Ω₀ → ℝ} (hξ_mem : ∀ t ω, ξ t ω ∈ Set.Icc (0 : ℝ) 1)
    (hξ_meas : AEStronglyMeasurable (Function.uncurry ξ)
      ((volume.restrict (Set.Ioc 0 T)).prod P₀)) :
    |∫ ω, f (∫ t in (0 : ℝ)..T, φ ⟨ξ t ω, hξ_mem t ω⟩) ∂P₀ -
      ∫ ω, Q.eval (∫ t in (0 : ℝ)..T, p.eval (ξ t ω)) ∂P₀| ≤ ε / 3 ∧
    ∫ ω, Q.eval (∫ t in (0 : ℝ)..T, p.eval (ξ t ω)) ∂P₀ =
      ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * ∫ ω, (∫ t in (0 : ℝ)..T, p.eval (ξ t ω)) ^ k ∂P₀ := by
  let Iφ (ω : Ω₀) : ℝ := ∫ t in (0 : ℝ)..T, φ ⟨ξ t ω, hξ_mem t ω⟩
  let Ip (ω : Ω₀) : ℝ := ∫ t in (0 : ℝ)..T, p.eval (ξ t ω)
  have hIφ_meas := bp_integral_aemeasurable hT φ hφ_eq hφ_cont M₀ hM₀ hξ_mem hξ_meas
  have hIp_meas : AEMeasurable Ip P₀ := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) := ⟨by simp⟩
    obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      p.continuous.continuousOn
    have hint : Integrable (fun q : ℝ × Ω₀ ↦ p.eval (ξ q.1 q.2))
        ((volume.restrict (Set.Ioc 0 T)).prod P₀) :=
      Integrable.of_bound (p.continuous.measurable.comp_aemeasurable
        hξ_meas.aemeasurable).aestronglyMeasurable (max Mp 0) (Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs]; exact (hMp _ (hξ_mem q.1 q.2)).trans (le_max_left _ _))
    exact hint.integral_prod_right.aestronglyMeasurable.aemeasurable.congr
      (Eventually.of_forall fun ω ↦ by dsimp only [Ip]; rw [intervalIntegral.integral_of_le hT])
  have hae_close :
      ∀ᵐ ω ∂P₀, |Iφ ω| ≤ M ∧ |Ip ω| ≤ M ∧ |f (Iφ ω) - Q.eval (Ip ω)| ≤ ε / 3 := by
    filter_upwards [hξ_meas.prodMk_right] with ω hω
    have hφ_eq' : (fun t ↦ φ ⟨ξ t ω, hξ_mem t ω⟩) = fun t ↦ φExt (ξ t ω) := funext fun t ↦ by
      simp [hφ_eq, Set.projIcc_of_mem zero_le_one (hξ_mem t ω)]
    have hφ_int : IntervalIntegrable (fun t ↦ φExt (ξ t ω)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr <|
        Integrable.of_bound (hφ_cont.measurable.comp_aemeasurable
          hω.aemeasurable).aestronglyMeasurable (max M₀ 0) (Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs]; exact (hM₀ _ (hξ_mem t ω)).trans (le_max_left _ _))
    have hp_int : IntervalIntegrable (fun t ↦ p.eval (ξ t ω)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr <|
        Integrable.of_bound (p.continuous.measurable.comp_aemeasurable
          hω.aemeasurable).aestronglyMeasurable (max M₀ 0 + max η 0)
          (Eventually.of_forall fun t ↦ by
            have h1 := (hp (ξ t ω) (hξ_mem t ω)).le.trans (le_max_left η 0)
            have h3 := (hM₀ _ (hξ_mem t ω)).trans (le_max_left M₀ 0)
            rw [Real.norm_eq_abs] at h3 ⊢
            have htri := abs_sub_le (p.eval (ξ t ω)) (φExt (ξ t ω)) 0
            rw [sub_zero, sub_zero] at htri; linarith)
    have hIφM : |Iφ ω| ≤ T * max M₀ 0 := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
        (f := fun t ↦ φExt (ξ t ω)) (C := max M₀ 0) fun t _ ↦ by
          rw [Real.norm_eq_abs]; exact (hM₀ _ (hξ_mem t ω)).trans (le_max_left _ _)
      rw [← hφ_eq'] at hb; change |Iφ ω| ≤ max M₀ 0 * |T - 0| at hb
      rw [sub_zero, abs_of_nonneg hT] at hb; linarith
    have hdiff : |Ip ω - Iφ ω| ≤ η * T := by
      have hsub : Ip ω - Iφ ω = ∫ t in (0 : ℝ)..T, (p.eval (ξ t ω) - φExt (ξ t ω)) := by
        dsimp only [Ip, Iφ]; rw [hφ_eq', ← intervalIntegral.integral_sub hp_int hφ_int]
      rw [hsub]
      simpa [sub_zero, abs_of_nonneg hT] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
          (f := fun t ↦ p.eval (ξ t ω) - φExt (ξ t ω)) (C := η) fun t _ ↦ by
            rw [Real.norm_eq_abs]; exact (hp (ξ t ω) (hξ_mem t ω)).le
    have hIpM : |Ip ω| ≤ M := by
      have htri := abs_add_le (Ip ω - Iφ ω) (Iφ ω); rw [sub_add_cancel] at htri; linarith
    have hIφM' : |Iφ ω| ≤ M := by linarith
    have hQ1 := hQ (Iφ ω) (abs_le.mp hIφM')
    have hQ2 := hQu (Ip ω) (abs_le.mp hIpM) (Iφ ω) (abs_le.mp hIφM')
      (by rw [Real.dist_eq]; exact hdiff.trans_lt hη_ltδ)
    rw [Real.dist_eq, abs_sub_comm] at hQ2
    exact ⟨hIφM', hIpM, by linarith [abs_sub_le (f (Iφ ω)) (Q.eval (Iφ ω)) (Q.eval (Ip ω))]⟩
  have hf_int : Integrable (fun ω ↦ f (Iφ ω)) P₀ := Integrable.of_bound
    (f.continuous.measurable.comp_aemeasurable hIφ_meas).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _)
  obtain ⟨MQ, hMQ⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    Q.continuous.continuousOn
  have hQ_int : Integrable (fun ω ↦ Q.eval (Ip ω)) P₀ :=
    Integrable.of_bound (Q.continuous.measurable.comp_aemeasurable hIp_meas).aestronglyMeasurable
      (max MQ 0) (hae_close.mono fun ω ⟨_, hIpM, _⟩ ↦
        (hMQ _ (abs_le.mp hIpM)).trans (le_max_left _ _))
  have hk_int (k : ℕ) : Integrable (fun ω ↦ Q.coeff k * Ip ω ^ k) P₀ :=
    Integrable.of_bound ((continuous_const.mul (continuous_pow k)).measurable.comp_aemeasurable
      hIp_meas).aestronglyMeasurable (|Q.coeff k| * M ^ k)
      (hae_close.mono fun ω ⟨_, hIpM, _⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hIpM k) (abs_nonneg _))
  refine ⟨?_, ?_⟩
  · rw [← integral_sub hf_int hQ_int]
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae (hf_int.sub hQ_int).norm (integrable_const (ε / 3))
        (hae_close.mono fun ω h ↦ h.2.2)).trans_eq (by simp)
  · simp_rw [Q.eval_eq_sum_range]
    rw [integral_finsetSum (Finset.range (Q.natDegree + 1)) fun k _ ↦ hk_int k]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

/-- Borovkov--Pechersky integral-functional convergence theorem (`\label{BPtheorem}`):
if the time-integrated finite-dimensional exceedance probabilities of `[0, 1]`-valued processes
`ζ N` converge to those of `ζ'`, then for any continuous `φ : C([0, 1], ℝ)` the integral
functionals `∫ t in (0 : ℝ)..T, φ (ζ N t ·)` converge in distribution to
`∫ t in (0 : ℝ)..T, φ (ζ' t ·)`. -/
theorem borovkovPechersky_integral_tendstoInDistribution
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℝ} (hT : 0 ≤ T) {ζ : (N : ℕ) → ℝ → Ω N → ℝ} {ζ' : ℝ → Ω' → ℝ}
    (hζ_mem : ∀ N t ω, ζ N t ω ∈ Set.Icc (0 : ℝ) 1)
    (hζ'_mem : ∀ t ω', ζ' t ω' ∈ Set.Icc (0 : ℝ) 1)
    (hζ_meas : ∀ N, AEStronglyMeasurable (Function.uncurry (ζ N))
      ((volume.restrict (Set.Ioc 0 T)).prod (P N)))
    (hζ'_meas : AEStronglyMeasurable (Function.uncurry ζ')
      ((volume.restrict (Set.Ioc 0 T)).prod P'))
    (hfdd : ∀ (ℓ : ℕ) (u : Fin ℓ → ℝ), (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto (fun N ↦ ∫ t in Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T),
          (P N).real {ω | ∀ i, ζ N (t i) ω < u i})
        atTop (𝓝 (∫ t in Set.pi Set.univ (fun _ : Fin ℓ ↦ Set.Icc (0 : ℝ) T),
          P'.real {ω' | ∀ i, ζ' (t i) ω' < u i})))
    (φ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    TendstoInDistribution (fun N ω ↦ ∫ t in (0 : ℝ)..T, φ ⟨ζ N t ω, hζ_mem N t ω⟩) atTop
      (fun ω' ↦ ∫ t in (0 : ℝ)..T, φ ⟨ζ' t ω', hζ'_mem t ω'⟩) P P' := by
  let φExt : ℝ → ℝ := fun x ↦ φ (Set.projIcc 0 1 zero_le_one x)
  have hφ_cont : Continuous φExt := φ.continuous.comp continuous_projIcc
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ_cont.continuousOn
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun N ↦ bp_integral_aemeasurable hT φ rfl hφ_cont M₀ hM₀ (hζ_mem N) (hζ_meas N))
    (bp_integral_aemeasurable hT φ rfl hφ_cont M₀ hM₀ hζ'_mem hζ'_meas)).mpr fun f ↦ ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := T * max M₀ 0 + 1
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn (-M) M f f.continuous.continuousOn
    (ε / 6) (by positivity)
  obtain ⟨δ, hδ, hQu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -M) (b := M)).uniformContinuousOn_of_continuous
      Q.continuous.continuousOn) (ε / 6) (by positivity)
  let η : ℝ := min (δ / (T + 1)) (1 / (T + 1))
  have hη : 0 < η := lt_min (div_pos hδ (by positivity)) (div_pos one_pos (by positivity))
  have hη1 : η * T ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right (δ / (T + 1)) (1 / (T + 1))) hT).trans <| by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have hηδ : η * T < δ := (mul_le_mul_of_nonneg_right (min_le_left _ _) hT).trans_lt <| by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).mpr (by linarith))
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φExt hφ_cont.continuousOn η hη
  have hS : Tendsto (fun N ↦ ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * ∫ ω, (∫ t in (0 : ℝ)..T, p.eval (ζ N t ω)) ^ k ∂(P N))
      atTop (𝓝 (∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * ∫ ω', (∫ t in (0 : ℝ)..T, p.eval (ζ' t ω')) ^ k ∂P')) :=
    tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.mul
      (bp_poly_moment_tendsto hT hζ_mem hζ'_mem hζ_meas hζ'_meas hfdd p k)
  filter_upwards [Metric.tendsto_nhds.mp hS (ε / 3) (by positivity)] with N hN
  have hL := bp_poly_approx_bound hT φ φExt rfl hφ_cont M₀ M δ η ε hη1 hηδ rfl hM₀
    f Q p (fun x hx ↦ (abs_sub_comm _ _).trans_lt (hQ x hx)) hQu hp (hζ_mem N) (hζ_meas N)
  have hR := bp_poly_approx_bound hT φ φExt rfl hφ_cont M₀ M δ η ε hη1 hηδ rfl hM₀
    f Q p (fun x hx ↦ (abs_sub_comm _ _).trans_lt (hQ x hx)) hQu hp hζ'_mem hζ'_meas
  rw [Real.dist_eq] at hN ⊢; rw [hL.2] at hL; rw [hR.2] at hR
  have d1 := abs_sub_le (∫ ω, f (∫ t in (0 : ℝ)..T, φ ⟨ζ N t ω, hζ_mem N t ω⟩) ∂(P N))
    (∑ k ∈ Finset.range (Q.natDegree + 1),
      Q.coeff k * ∫ ω, (∫ t in (0 : ℝ)..T, p.eval (ζ N t ω)) ^ k ∂(P N))
    (∫ ω', f (∫ t in (0 : ℝ)..T, φ ⟨ζ' t ω', hζ'_mem t ω'⟩) ∂P')
  have d2 := abs_sub_le (∑ k ∈ Finset.range (Q.natDegree + 1),
      Q.coeff k * ∫ ω, (∫ t in (0 : ℝ)..T, p.eval (ζ N t ω)) ^ k ∂(P N))
    (∑ k ∈ Finset.range (Q.natDegree + 1),
      Q.coeff k * ∫ ω', (∫ t in (0 : ℝ)..T, p.eval (ζ' t ω')) ^ k ∂P')
    (∫ ω', f (∫ t in (0 : ℝ)..T, φ ⟨ζ' t ω', hζ'_mem t ω'⟩) ∂P')
  have hL1 := hL.1
  have hR1 : |∑ k ∈ Finset.range (Q.natDegree + 1),
      Q.coeff k * ∫ ω', (∫ t in (0 : ℝ)..T, p.eval (ζ' t ω')) ^ k ∂P' -
      ∫ ω', f (∫ t in (0 : ℝ)..T, φ ⟨ζ' t ω', hζ'_mem t ω'⟩) ∂P'| ≤ ε / 3 :=
    (abs_sub_comm _ _).trans_le hR.1
  linarith

end Papers.arxiv_2212_01975

end
