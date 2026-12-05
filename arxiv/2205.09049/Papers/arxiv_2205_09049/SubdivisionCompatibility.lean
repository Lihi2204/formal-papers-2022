module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Cantarella, Tetsuo Deguchi, Clayton
   Shonkwiler, Erica Uehara, "Random graph embeddings with general edge potentials",
   arXiv:2205.09049 (v1), https://arxiv.org/abs/2205.09049. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09049.Subdivisions

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Subdivision Product Equivalence and Pushforward Compatibility

Formalizes `\label{prop:subdivisions and compatibility}` and its density-support bridge from
Section 7 of Cantarella, Deguchi, Shonkwiler, and Uehara, *Random graph embeddings with general
edge potentials* (`arXiv:2205.09049v1`), on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.

## Main declarations

- `\label{prop:subdivisions and compatibility}`: `edSubdivideEquiv`, `ftc`,
  `homPullbackEuclidean_subdivideF1_comp_edSubdivideEquiv`,
  `subdivisions_and_compatibility_pushforward`, `subdivisions_and_compatibility`,
  `subdivisions_and_compatibility_univ`
- Density-support concentration bridge: `exists_ball_condDist_subset_of_jointDensity`

## Source correspondence

Source file: `general-potentials.tex` (`arXiv:2205.09049v1`),
Section 7 (`\label{prop:subdivisions and compatibility}`, L1813–1859).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09049

open Filter Function InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal RealInnerProductSpace Topology

/-! ### Subdivision Product Equivalence and Pushforward Compatibility -/

section SubdivisionEquivAndPushforward

private noncomputable def edSubdivideEquivLinear (E : Type*) (n d : ℕ) :
    ED (E × Fin n) d ≃ₗ[ℝ] (E → Fin n → EuclideanSpace ℝ (Fin d)) where
  toFun Z e k := edgeDisp Z (e, k); map_add' _ _ := by ext e k i; simp
  map_smul' _ _ := by ext e k i; simp
  invFun f := WithLp.toLp 2 fun kek : Fin d × (E × Fin n) ↦ f kek.2.1 kek.2.2 kek.1
  left_inv _ := by ext ⟨i, ek⟩; simp
  right_inv _ := by ext e k i; simp

/-- Canonical continuous linear equivalence identifying `ED (E × Fin n) d` with
`E → (Fin n → EuclideanSpace ℝ (Fin d))` via `(Z, e, k) ↦ edgeDisp Z (e, k)`. -/
noncomputable def edSubdivideEquiv (E : Type*) [Fintype E] (n d : ℕ) :
    ED (E × Fin n) d ≃L[ℝ] (E → Fin n → EuclideanSpace ℝ (Fin d)) :=
  { edSubdivideEquivLinear E n d with
    continuous_toFun := (edSubdivideEquivLinear E n d).toLinearMap.continuous_of_finiteDimensional
    continuous_invFun :=
      (edSubdivideEquivLinear E n d).symm.toLinearMap.continuous_of_finiteDimensional }

/-- Definitional expansion of `edSubdivideEquiv`. -/
theorem edSubdivideEquiv_def (E : Type*) [Fintype E] (n d : ℕ) (Z : ED (E × Fin n) d) :
    edSubdivideEquiv E n d Z = fun e k ↦ edgeDisp Z (e, k) := by rfl

@[simp] theorem edSubdivideEquiv_apply (E : Type*) [Fintype E] (n d : ℕ) (Z : ED (E × Fin n) d)
    (e : E) (k : Fin n) : edSubdivideEquiv E n d Z e k = edgeDisp Z (e, k) := by rfl

@[simp] theorem edSubdivideEquiv_symm_apply (E : Type*) [Fintype E] (n d : ℕ)
    (f : E → Fin n → EuclideanSpace ℝ (Fin d)) (kek : Fin d × (E × Fin n)) :
    (edSubdivideEquiv E n d).symm f kek = f kek.2.1 kek.2.2 kek.1 := by rfl

/-- Fundamental theorem of calculus summation map `(x₁, ..., x_n) ↦ ∑ k, x_k` sending
subdivided edge segments to the net displacement of the parent edge. -/
noncomputable def ftc (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := ∑ k : Fin n, x k

/-- Definitional expansion of `ftc`. -/
theorem ftc_def (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ftc n d x = ∑ k : Fin n, x k := by rfl

/-- `ftc n d` is continuous. -/
theorem continuous_ftc (n d : ℕ) : Continuous (ftc n d) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := ftc n d, map_add' := fun _ _ ↦ by simp [ftc, Finset.sum_add_distrib],
       map_smul' := fun _ _ ↦ by dsimp only [ftc]; simp [Pi.smul_apply, Finset.smul_sum] } :
      (Fin n → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

/-- `ftc n d` is Borel measurable. -/
theorem measurable_ftc (n d : ℕ) : Measurable (ftc n d) := (continuous_ftc n d).measurable

/-- On each parent edge `e`, the pullback displacement `edgeDisp (f1* Z) e` equals
`ftc n d (edSubdivideEquiv E n d Z e)`. -/
theorem homPullbackEuclidean_subdivideF1_comp_edSubdivideEquiv (E : Type*)
    [Fintype E] [DecidableEq E] (n d : ℕ) (Z : ED (E × Fin n) d) (e : E) :
    edgeDisp (homPullbackEuclidean (Fin d) (subdivideF1 E n) Z) e =
      ftc n d (edSubdivideEquiv E n d Z e) := by
  ext i; rw [edgeDisp_apply, homPullbackEuclidean_apply, ftc_def]; simp_rw [edSubdivideEquiv_apply]
  have hsum : ∀ s : Finset (Fin n), (∑ k ∈ s, edgeDisp Z (e, k)) i = ∑ k ∈ s, edgeDisp Z (e, k) i :=
    fun s ↦ by induction s using Finset.induction_on with
    | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]
  have hsingle : ∀ (e' : E) (k : Fin n),
      (subdivideF1 E n (EuclideanSpace.single e (1 : ℝ))) (e', k) = if e' = e then 1 else 0 :=
    fun e' k ↦ by rw [subdivideF1_apply]; simp [EuclideanSpace.single]
  rw [hsum Finset.univ, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ∑ e' : E, Z.ofLp (i, (e', k)) *
    (subdivideF1 E n (EuclideanSpace.single e (1 : ℝ))) (e', k) = edgeDisp Z (e, k) i
  simp_rw [hsingle]; simp [edgeDisp_apply]

private lemma norm_le_sum_norm_edgeDisp {E : Type*} [Fintype E] {d : ℕ} (Z : ED E d) :
    ‖Z‖ ≤ ∑ e : E, ‖edgeDisp Z e‖ := by
  have hsq_eq : ‖Z‖ ^ 2 = ∑ e : E, ‖edgeDisp Z e‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [PiLp.norm_sq_eq_of_L2]; simp_rw [edgeDisp_apply]
  have hsq_le : ‖Z‖ ^ 2 ≤ (∑ e : E, ‖edgeDisp Z e‖) ^ 2 := by
    rw [hsq_eq, sq, Finset.sum_mul]; refine Finset.sum_le_sum fun e _ ↦ ?_; rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun e' _ ↦ norm_nonneg _) (Finset.mem_univ e)) (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg Z) (Finset.sum_nonneg fun e _ ↦ norm_nonneg _)).mp hsq_le

/-- **Subdivision measure pushforward and admissibility**
(`\label{prop:subdivisions and compatibility}`, first half). -/
theorem subdivisions_and_compatibility_pushforward {E : Type*} [Fintype E] [DecidableEq E]
    (n d : ℕ) {ρSub : E → Fin n → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ e k, IsProbabilityMeasure (ρSub e k)]
    (hρ_orth : ∀ e k (Q : Matrix.orthogonalGroup (Fin d) ℝ),
      (ρSub e k).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)) = ρSub e k)
    (hρ_int : ∀ e k, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) (ρSub e k)) :
    let ρ : E → Measure (Fin n → EuclideanSpace ℝ (Fin d)) := fun e ↦ Measure.pi (ρSub e)
    let μn : Measure (ED (E × Fin n) d) := jointEdgeMeasure (fun ek : E × Fin n ↦ ρSub ek.1 ek.2)
    μn = (Measure.pi ρ).map (edSubdivideEquiv E n d).symm ∧
      IsAdmissibleMeasure (E × Fin n) d μn ∧
      μn.map (homPullbackEuclidean (Fin d) (subdivideF1 E n)) =
        jointEdgeMeasure (fun e ↦ (ρ e).map (ftc n d)) := by
  intro ρ μn
  have hpi_eq : Measure.pi ρ =
      (Measure.pi fun ek : E × Fin n ↦ ρSub ek.1 ek.2).map (fun x e k ↦ x (e, k)) := by
    have h1 := MeasureTheory.measurePreserving_piCongrLeft
      (fun p : (e : E) × Fin n ↦ ρSub p.1 p.2) (Equiv.sigmaEquivProd E (Fin n)).symm
    rw [← ((TauCeti.measurePreserving_piCurry ρSub).comp h1).map_eq]; congr 1
  have hcomm_sub : (edSubdivideEquiv E n d).symm ∘
      (fun (x : E × Fin n → EuclideanSpace ℝ (Fin d)) e k ↦ x (e, k)) =
      (edEquivPi (E × Fin n) d).symm := by ext x ⟨i, ⟨e, k⟩⟩; simp
  have hμn_eq : μn = (Measure.pi ρ).map (edSubdivideEquiv E n d).symm := by
    dsimp only [μn]; rw [hpi_eq, Measure.map_map (edSubdivideEquiv E n d).symm.continuous.measurable
      (measurable_pi_iff.mpr fun e ↦ measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e, k)),
      hcomm_sub, jointEdgeMeasure_def]
  have hadm : IsAdmissibleMeasure (E × Fin n) d μn := by
    have _ : IsProbabilityMeasure μn := isProbabilityMeasure_jointEdgeMeasure _
    rw [isAdmissibleMeasure_iff]
    refine ⟨inferInstance, by simp, ?_,
      isOrthInvariantED_jointEdgeMeasure fun ek Q ↦ hρ_orth ek.1 ek.2 Q⟩
    have hint_comp : ∀ ek : E × Fin n,
        Integrable (fun Z : ED (E × Fin n) d ↦ ‖edgeDisp Z ek‖) μn := fun ek ↦ by
      have hmeas : AEStronglyMeasurable
          (fun Z : ED (E × Fin n) d ↦ ‖(edEquivPi (E × Fin n) d) Z ek‖) μn :=
        (continuous_norm.comp ((continuous_apply ek).comp
          (edEquivPi (E × Fin n) d).continuous)).aestronglyMeasurable
      have hcomp_eq : (fun Z : ED (E × Fin n) d ↦ ‖(edEquivPi (E × Fin n) d) Z ek‖) ∘
          (edEquivPi (E × Fin n) d).symm = fun f ↦ ‖f ek‖ :=
        funext fun f ↦ congrArg norm (by ext i; simp)
      rw [show (fun Z : ED (E × Fin n) d ↦ ‖edgeDisp Z ek‖) =
          fun Z ↦ ‖(edEquivPi (E × Fin n) d) Z ek‖ from funext fun Z ↦ by rw [edEquivPi_apply]]
      dsimp only [μn] at hmeas ⊢; rw [jointEdgeMeasure_def] at hmeas ⊢
      rw [integrable_map_measure hmeas (edEquivPi (E × Fin n) d).symm.continuous.aemeasurable,
        hcomp_eq]
      exact (MeasureTheory.measurePreserving_eval
        (fun ek' : E × Fin n ↦ ρSub ek'.1 ek'.2) ek).integrable_comp_of_integrable
        (hρ_int ek.1 ek.2)
    have hsum_int : ∀ s : Finset (E × Fin n),
        Integrable (fun Z : ED (E × Fin n) d ↦ ∑ ek ∈ s, ‖edgeDisp Z ek‖) μn := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hint_comp a).add ih
    exact (hsum_int Finset.univ).mono' continuous_norm.aestronglyMeasurable (.of_forall fun Z ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg Z)]; exact norm_le_sum_norm_edgeDisp Z)
  have hpush_eq : μn.map (homPullbackEuclidean (Fin d) (subdivideF1 E n)) =
      jointEdgeMeasure (fun e ↦ (ρ e).map (ftc n d)) := by
    let T₁ := homPullbackEuclidean (Fin d) (subdivideF1 E n)
    have hpi_ftc_meas :
        Measurable (fun (f : E → Fin n → EuclideanSpace ℝ (Fin d)) e ↦ ftc n d (f e)) :=
      measurable_pi_iff.mpr fun e ↦ (measurable_ftc n d).comp (measurable_pi_apply e)
    have hcomm_ftc : T₁ ∘ (edSubdivideEquiv E n d).symm =
        (edEquivPi E d).symm ∘ (fun f e ↦ ftc n d (f e)) := by
      funext f; apply (edEquivPi E d).injective; ext e i
      simpa [T₁, ContinuousLinearEquiv.apply_symm_apply] using congrArg (fun g ↦ g i)
        (homPullbackEuclidean_subdivideF1_comp_edSubdivideEquiv E n d
          ((edSubdivideEquiv E n d).symm f) e)
    have _ : ∀ e : E, IsProbabilityMeasure ((ρ e).map (ftc n d)) := fun e ↦
      (Measure.isProbabilityMeasure_map_iff (measurable_ftc n d).aemeasurable).mpr inferInstance
    rw [hμn_eq, Measure.map_map (LinearMap.continuous_of_finiteDimensional T₁).measurable
        (edSubdivideEquiv E n d).symm.continuous.measurable, hcomm_ftc,
      ← Measure.map_map (edEquivPi E d).symm.continuous.measurable hpi_ftc_meas,
      Measure.pi_map_pi fun _ ↦ (measurable_ftc n d).aemeasurable, jointEdgeMeasure_def]
  exact ⟨hμn_eq, hadm, hpush_eq⟩

end SubdivisionEquivAndPushforward

/-! ### Subdivisions and Compatibility -/

section SubdivisionsAndCompatibility

private lemma isTjurDecomposition_congr_fam {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure X} {t : X → Y}
    {U : Set Y} (hU : IsOpen U) {fam fam' : Y → Measure X} {ν : Measure Y}
    (heq : EqOn fam fam' U) (h : IsTjurDecomposition μ t U fam ν) :
    IsTjurDecomposition μ t U fam' ν := by
  rw [isTjurDecomposition_iff]
  refine ⟨fun y hy ↦ heq hy ▸ h.isProbabilityMeasure hy,
    fun f ↦ (h.continuousOn_integral f).congr fun y hy ↦ by dsimp only; rw [heq hy],
    fun y hy ↦ heq hy ▸ h.measure_compl_fiber_eq_zero hy, fun f ↦ ?_⟩
  rw [h.setIntegral_preimage_open_eq f]
  exact setIntegral_congr_fun hU.measurableSet fun y hy ↦ by rw [heq hy]

private def sliceCC {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [T2Space X₂]
    (f : C_c(X₁ × X₂, ℝ)) (x₁ : X₁) : C_c(X₂, ℝ) :=
  ⟨⟨fun x₂ ↦ f (x₁, x₂), (map_continuous f).comp (continuous_const.prodMk continuous_id)⟩,
    HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.image continuous_snd)
      fun x₂ hx ↦ ⟨(x₁, x₂), subset_tsupport f hx, rfl⟩⟩

@[simp] private lemma sliceCC_apply {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [T2Space X₂] (f : C_c(X₁ × X₂, ℝ)) (x₁ : X₁) (x₂ : X₂) : sliceCC f x₁ x₂ = f (x₁, x₂) := rfl

private lemma continuousOn_prod_slice_integral {X₁ X₂ Y₂ : Type*}
    [MetricSpace X₁] [LocallyCompactSpace X₁] [MetricSpace X₂] [LocallyCompactSpace X₂]
    [SecondCountableTopology X₂] [MeasurableSpace X₂] [BorelSpace X₂] [TopologicalSpace Y₂]
    [MeasurableSpace Y₂] {μ₂ : Measure X₂} {t₂ : X₂ → Y₂} {U₂ : Set Y₂} {fam₂ : Y₂ → Measure X₂}
    (h₂ : IsTjurDecomposition μ₂ t₂ U₂ fam₂ (μ₂.map t₂)) (f : C_c(X₁ × X₂, ℝ)) :
    let K₁ := Prod.fst '' tsupport f; let K₂ := Prod.snd '' tsupport f
    let F : X₁ → Y₂ → ℝ := fun x₁ y₂ ↦ ∫ x₂, f (x₁, x₂) ∂fam₂ y₂
    (∀ {x₁ : X₁}, x₁ ∉ K₁ → ∀ y₂ : Y₂, F x₁ y₂ = 0) ∧
      (∀ {a b : X₁} {y₂ : Y₂} {η : ℝ}, 0 ≤ η → y₂ ∈ U₂ →
        (∀ x₂ ∈ K₂, |f (a, x₂) - f (b, x₂)| ≤ η) → |F a y₂ - F b y₂| ≤ η) ∧
      ContinuousOn (Function.uncurry F) (Set.univ ×ˢ U₂) := by
  intro K₁ K₂ F; have hK₁ := f.hasCompactSupport.image continuous_fst
  have hK₂ := f.hasCompactSupport.image continuous_snd
  have hF_zero : ∀ {x₁ : X₁}, x₁ ∉ K₁ → ∀ y₂ : Y₂, F x₁ y₂ = 0 := fun {x₁} hx₁ _ ↦
    integral_eq_zero_of_ae (.of_forall fun x₂ ↦ by
      by_contra hfx; exact hx₁ ⟨(x₁, x₂), subset_tsupport f (Function.mem_support.mpr hfx), rfl⟩)
  have hF_bound : ∀ {a b : X₁} {y₂ : Y₂} {η : ℝ}, 0 ≤ η → y₂ ∈ U₂ →
      (∀ x₂ ∈ K₂, |f (a, x₂) - f (b, x₂)| ≤ η) → |F a y₂ - F b y₂| ≤ η :=
    fun {a b y₂ η} hη hy₂ hdiff ↦ by
      have _ := h₂.isProbabilityMeasure hy₂
      have hint (c : X₁) : Integrable (sliceCC f c) (fam₂ y₂) :=
        (sliceCC f c).continuous.integrable_of_hasCompactSupport (sliceCC f c).hasCompactSupport
      rw [show F a y₂ - F b y₂ = ∫ x₂, (f (a, x₂) - f (b, x₂)) ∂fam₂ y₂ from
        (integral_sub (hint a) (hint b)).symm, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := η) (.of_forall fun x₂ ↦ ?_)).trans_eq
        (by simp)
      rw [Real.norm_eq_abs]; by_cases hx₂ : x₂ ∈ K₂
      · exact hdiff x₂ hx₂
      · have h0 : ∀ c : X₁, f (c, x₂) = 0 := fun c ↦ by
          by_contra hc; exact hx₂ ⟨(c, x₂), subset_tsupport f (Function.mem_support.mpr hc), rfl⟩
        simpa [h0 a, h0 b] using hη
  refine ⟨hF_zero, hF_bound, fun ⟨x₁₀, y₂₀⟩ ⟨_, hy₂₀⟩ ↦ ?_⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  by_cases hx₁₀ : x₁₀ ∈ K₁
  · obtain ⟨L₁, hL₁, hKL₁, _⟩ := exists_compact_between hK₁ isOpen_univ (subset_univ K₁)
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_interior x₁₀ (hKL₁ hx₁₀)
    obtain ⟨δ₂, hδ₂, huc⟩ := Metric.uniformContinuousOn_iff.mp
      ((hL₁.prod hK₂).uniformContinuousOn_of_continuous (map_continuous f).continuousOn)
      (ε / 3) (by positivity)
    have hV₂ := Metric.tendsto_nhds.mp (h₂.continuousOn_integral (sliceCC f x₁₀) y₂₀ hy₂₀)
      (ε / 3) (by positivity)
    rw [nhdsWithin_prod_eq]
    filter_upwards [Filter.prod_mem_prod (nhdsWithin_le_nhds (Metric.ball_mem_nhds x₁₀
        (lt_min hδ₁ hδ₂))) (Filter.inter_mem self_mem_nhdsWithin hV₂)] with ⟨x₁, y₂⟩ ⟨hx₁, hy₂, hd⟩
    have h1 := hF_bound (by positivity : 0 ≤ ε / 3) hy₂ fun x₂ hx₂ ↦ by
      have hdist : dist (x₁, x₂) (x₁₀, x₂) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact (Metric.mem_ball.mp hx₁).trans_le (min_le_right _ _)
      have hx₁L : x₁ ∈ L₁ := interior_subset
        (hball₁ (Metric.mem_ball.mpr ((Metric.mem_ball.mp hx₁).trans_le (min_le_left _ _))))
      exact (Real.dist_eq _ _ ▸
        huc (x₁, x₂) ⟨hx₁L, hx₂⟩ (x₁₀, x₂) ⟨interior_subset (hKL₁ hx₁₀), hx₂⟩ hdist).le
    have h2 : |F x₁₀ y₂ - F x₁₀ y₂₀| < ε / 3 := by simpa [Real.dist_eq] using hd
    change dist (F x₁ y₂) (F x₁₀ y₂₀) < ε; rw [Real.dist_eq]
    exact (abs_sub_le (F x₁ y₂) (F x₁₀ y₂) (F x₁₀ y₂₀)).trans_lt (by linarith)
  · rw [nhdsWithin_prod_eq]
    filter_upwards [Filter.prod_mem_prod
      (nhdsWithin_le_nhds (hK₁.isClosed.isOpen_compl.mem_nhds hx₁₀)) Filter.univ_mem]
      with ⟨x₁, y₂⟩ ⟨hx₁, _⟩
    change dist (F x₁ y₂) (F x₁₀ y₂₀) < ε; rw [hF_zero hx₁, hF_zero hx₁₀, dist_self]; exact hε

private lemma isTjurDecomposition_prod {X₁ X₂ Y₁ Y₂ : Type*}
    [MetricSpace X₁] [LocallyCompactSpace X₁] [SecondCountableTopology X₁] [MeasurableSpace X₁]
    [BorelSpace X₁] [MetricSpace X₂] [LocallyCompactSpace X₂] [SecondCountableTopology X₂]
    [MeasurableSpace X₂] [BorelSpace X₂] [TopologicalSpace Y₁]
    [MeasurableSpace Y₁] [BorelSpace Y₁] [TopologicalSpace Y₂]
    [SecondCountableTopology Y₂] [MeasurableSpace Y₂] [BorelSpace Y₂]
    {μ₁ : Measure X₁} [IsFiniteMeasure μ₁] {t₁ : X₁ → Y₁} (ht₁ : Continuous t₁) {U₁ : Set Y₁}
    (hU₁ : IsOpen U₁) {fam₁ : Y₁ → Measure X₁} (h₁ : IsTjurDecomposition μ₁ t₁ U₁ fam₁ (μ₁.map t₁))
    {μ₂ : Measure X₂} [IsFiniteMeasure μ₂] {t₂ : X₂ → Y₂} (ht₂ : Continuous t₂) {U₂ : Set Y₂}
    (hU₂ : IsOpen U₂) {fam₂ : Y₂ → Measure X₂}
    (h₂ : IsTjurDecomposition μ₂ t₂ U₂ fam₂ (μ₂.map t₂)) :
    IsTjurDecomposition (μ₁.prod μ₂) (Prod.map t₁ t₂) (U₁ ×ˢ U₂)
      (fun q ↦ (fam₁ q.1).prod (fam₂ q.2)) ((μ₁.prod μ₂).map (Prod.map t₁ t₂)) := by
  let sliceF := fun (f : C_c(X₁ × X₂, ℝ)) (y₂ : Y₂) (hy₂ : y₂ ∈ U₂) ↦
    let ⟨hF_zero, _, hF_cont⟩ := continuousOn_prod_slice_integral h₂ f
    (⟨⟨fun x₁ ↦ ∫ x₂, f (x₁, x₂) ∂fam₂ y₂, continuousOn_univ.mp (hF_cont.comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ ⟨trivial, hy₂⟩)⟩,
      HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.image continuous_fst)
        fun x₁ hx ↦ by by_contra hxK₁; exact hx (hF_zero hxK₁ y₂)⟩ : C_c(X₁, ℝ))
  have hint_f : ∀ (m : Measure (X₁ × X₂)), IsFiniteMeasure m → ∀ f : C_c(X₁ × X₂, ℝ),
      Integrable f m := fun _ _ f ↦
    (map_continuous f).integrable_of_hasCompactSupport f.hasCompactSupport
  have hcont_f : ∀ f : C_c(X₁ × X₂, ℝ),
      ContinuousOn (fun q ↦ ∫ p, f p ∂((fam₁ q.1).prod (fam₂ q.2))) (U₁ ×ˢ U₂) := by
    intro f; let K₁ := Prod.fst '' tsupport f
    have hK₁ : IsCompact K₁ := f.hasCompactSupport.image continuous_fst
    let F : X₁ → Y₂ → ℝ := fun x₁ y₂ ↦ ∫ x₂, f (x₁, x₂) ∂fam₂ y₂
    obtain ⟨hF_zero, hF_bound, _⟩ := continuousOn_prod_slice_integral h₂ f
    rintro ⟨y₁₀, y₂₀⟩ ⟨hy₁₀, hy₂₀⟩; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      ((hK₁.prod (f.hasCompactSupport.image continuous_snd)).uniformContinuousOn_of_continuous
        (map_continuous f).continuousOn) (ε / 7) (by positivity)
    obtain ⟨s, hs_cov⟩ := hK₁.elim_finite_subcover (fun p : K₁ ↦ Metric.ball p.1 δ)
      (fun _ ↦ Metric.isOpen_ball) fun x₁ hx₁ ↦
        Set.mem_iUnion.mpr ⟨⟨x₁, hx₁⟩, Metric.mem_ball_self hδ⟩
    have hV₁ := Metric.tendsto_nhds.mp
      (h₁.continuousOn_integral (sliceF f y₂₀ hy₂₀) y₁₀ hy₁₀) (ε / 2) (by positivity)
    have hV₂ : ∀ᶠ y₂ in 𝓝[U₂] y₂₀, ∀ p ∈ s, |F p.1 y₂ - F p.1 y₂₀| < ε / 7 := by
      rw [Finset.eventually_all]
      intro p _
      have ht := Metric.tendsto_nhds.mp
        (h₂.continuousOn_integral (sliceCC f p.1) y₂₀ hy₂₀) (ε / 7) (by positivity)
      exact ht.mono fun y₂ hy₂ ↦ by simpa only [Real.dist_eq, sliceCC_apply] using hy₂
    rw [nhdsWithin_prod_eq]
    filter_upwards [Filter.prod_mem_prod (Filter.inter_mem self_mem_nhdsWithin hV₁)
      (Filter.inter_mem self_mem_nhdsWithin hV₂)] with ⟨y₁, y₂⟩ ⟨⟨hy₁, hy₁_d⟩, ⟨hy₂, hy₂_d⟩⟩
    have _ := h₁.isProbabilityMeasure hy₁; have _ := h₂.isProbabilityMeasure hy₂
    have _ := h₁.isProbabilityMeasure hy₁₀; have _ := h₂.isProbabilityMeasure hy₂₀
    have hf12 := hint_f ((fam₁ y₁).prod (fam₂ y₂)) inferInstance f
    have hf10 := hint_f ((fam₁ y₁).prod (fam₂ y₂₀)) inferInstance f
    have hf00 := hint_f ((fam₁ y₁₀).prod (fam₂ y₂₀)) inferInstance f
    have h_unif : ∀ x₁ : X₁, |F x₁ y₂ - F x₁ y₂₀| ≤ 3 * (ε / 7) := fun x₁ ↦ by
      by_cases hx₁ : x₁ ∈ K₁
      · obtain ⟨p, hps, hx₁p⟩ := Set.mem_iUnion₂.mp (hs_cov hx₁)
        have h_pt : ∀ y ∈ U₂, |F x₁ y - F p.1 y| ≤ ε / 7 := fun y hy ↦
          hF_bound (by positivity : 0 ≤ ε / 7) hy fun x₂ hx₂ ↦ by
            have hdist : dist (x₁, x₂) (p.1, x₂) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hx₁p
            exact (Real.dist_eq _ _ ▸ huc (x₁, x₂) ⟨hx₁, hx₂⟩ (p.1, x₂) ⟨p.2, hx₂⟩ hdist).le
        have h1 := h_pt y₂ hy₂; have h2 : |F p.1 y₂ - F p.1 y₂₀| ≤ ε / 7 := (hy₂_d p hps).le
        have h3 : |F p.1 y₂₀ - F x₁ y₂₀| ≤ ε / 7 := by rw [abs_sub_comm]; exact h_pt y₂₀ hy₂₀
        linarith [abs_sub_le (F x₁ y₂) (F p.1 y₂) (F x₁ y₂₀),
          abs_sub_le (F p.1 y₂) (F p.1 y₂₀) (F x₁ y₂₀)]
      · dsimp only [F]; dsimp only at hF_zero
        rw [hF_zero hx₁ y₂, hF_zero hx₁ y₂₀, sub_self, abs_zero]; positivity
    have h_part1 : |∫ p, f p ∂((fam₁ y₁).prod (fam₂ y₂)) -
        ∫ p, f p ∂((fam₁ y₁).prod (fam₂ y₂₀))| ≤ 3 * (ε / 7) := by
      rw [integral_prod f hf12, integral_prod f hf10, ← Real.norm_eq_abs,
        ← integral_sub hf12.integral_prod_left hf10.integral_prod_left]
      exact (norm_integral_le_of_norm_le_const (.of_forall fun x₁ ↦
        (Real.norm_eq_abs _).trans_le (h_unif x₁))).trans_eq (by simp)
    have h_part2 : |∫ p, f p ∂((fam₁ y₁).prod (fam₂ y₂₀)) -
        ∫ p, f p ∂((fam₁ y₁₀).prod (fam₂ y₂₀))| < ε / 2 := by
      rw [integral_prod f hf10, integral_prod f hf00]; exact Real.dist_eq _ _ ▸ hy₁_d
    rw [Real.dist_eq]
    exact (abs_sub_le _ (∫ p, f p ∂((fam₁ y₁).prod (fam₂ y₂₀))) _).trans_lt (by linarith)
  rw [isTjurDecomposition_iff]; refine ⟨fun q hq ↦ ?_, hcont_f, fun q hq ↦ ?_, fun f ↦ ?_⟩
  · have _ := h₁.isProbabilityMeasure hq.1; have _ := h₂.isProbabilityMeasure hq.2; infer_instance
  · have _ := h₁.isProbabilityMeasure hq.1; have _ := h₂.isProbabilityMeasure hq.2
    have hsub : (Prod.map t₁ t₂ ⁻¹' {(q.1, q.2)})ᶜ ⊆
        (t₁ ⁻¹' {q.1})ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (t₂ ⁻¹' {q.2})ᶜ := fun ⟨x₁, x₂⟩ hx ↦ by
      by_contra hmem
      simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_univ, and_true, true_and, not_or, not_not] at hmem
      exact hx (Prod.ext hmem.1 hmem.2)
    exact measure_mono_null hsub <| measure_union_null
      (by rw [Measure.prod_prod, h₁.measure_compl_fiber_eq_zero hq.1, zero_mul])
      (by rw [Measure.prod_prod, h₂.measure_compl_fiber_eq_zero hq.2, mul_zero])
  · let F : X₁ → Y₂ → ℝ := fun x₁ y₂ ↦ ∫ x₂, f (x₁, x₂) ∂fam₂ y₂
    obtain ⟨_, _, hF_cont⟩ := continuousOn_prod_slice_integral h₂ f
    have h_inner : ∀ x₁ : X₁, ∫ x₂ in t₂ ⁻¹' U₂, f (x₁, x₂) ∂μ₂ =
        ∫ y₂ in U₂, F x₁ y₂ ∂(μ₂.map t₂) := fun x₁ ↦ h₂.setIntegral_preimage_open_eq (sliceCC f x₁)
    rw [show Prod.map t₁ t₂ ⁻¹' (U₁ ×ˢ U₂) = (t₁ ⁻¹' U₁) ×ˢ (t₂ ⁻¹' U₂) from rfl,
      ← Measure.prod_restrict, integral_prod _ (hint_f _ inferInstance f)]; simp_rw [h_inner]
    have hF_int : Integrable (Function.uncurry F)
        ((μ₁.restrict (t₁ ⁻¹' U₁)).prod ((μ₂.map t₂).restrict U₂)) := by
      refine (integrable_const ‖f.toBoundedContinuousFunction‖).mono' (by
        rw [← Measure.restrict_univ (μ := μ₁.restrict (t₁ ⁻¹' U₁)), Measure.prod_restrict]
        exact hF_cont.aestronglyMeasurable (isOpen_univ.prod hU₂).measurableSet) ?_
      rw [← Measure.restrict_univ (μ := μ₁.restrict (t₁ ⁻¹' U₁)), Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (isOpen_univ.prod hU₂).measurableSet] with ⟨x₁, y₂⟩ ⟨_, hy₂⟩
      have _ := h₂.isProbabilityMeasure hy₂
      exact (norm_integral_le_of_norm_le_const (.of_forall fun x₂ ↦
        f.toBoundedContinuousFunction.norm_coe_le_norm (x₁, x₂))).trans_eq (by simp)
    rw [integral_integral_swap hF_int, setIntegral_congr_fun hU₂.measurableSet fun y₂ hy₂ ↦
      by simpa [F, sliceF] using h₁.setIntegral_preimage_open_eq (sliceF f y₂ hy₂)]
    let G : Y₁ × Y₂ → ℝ := fun q ↦ ∫ p, f p ∂((fam₁ q.1).prod (fam₂ q.2))
    have hG_int : Integrable G (((μ₁.map t₁).restrict U₁).prod ((μ₂.map t₂).restrict U₂)) := by
      refine (integrable_const ‖f.toBoundedContinuousFunction‖).mono' (by
        rw [Measure.prod_restrict]
        exact (hcont_f f).aestronglyMeasurable (hU₁.prod hU₂).measurableSet)
        ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (hU₁.prod hU₂).measurableSet] with ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
      have _ := h₁.isProbabilityMeasure hy₁; have _ := h₂.isProbabilityMeasure hy₂
      exact (norm_integral_le_of_norm_le_const (.of_forall fun p ↦
        f.toBoundedContinuousFunction.norm_coe_le_norm p)).trans_eq (by simp)
    rw [← Measure.map_prod_map μ₁ μ₂ ht₁.measurable ht₂.measurable, ← Measure.prod_restrict,
      integral_prod_symm G hG_int]
    refine setIntegral_congr_fun hU₂.measurableSet fun y₂ hy₂ ↦
      setIntegral_congr_fun hU₁.measurableSet fun y₁ hy₁ ↦ ?_
    have _ := h₁.isProbabilityMeasure hy₁; have _ := h₂.isProbabilityMeasure hy₂
    exact (integral_prod f (hint_f _ inferInstance f)).symm

private def finSuccAboveHomeomorph (X : Type*) [TopologicalSpace X] (k : ℕ) :
    (Fin (k + 1) → X) ≃ₜ X × (Fin k → X) where
  toFun x := (x 0, fun j ↦ x j.succ); invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x; right_inv _ := Prod.ext rfl rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun j ↦ continuous_apply j.succ)
  continuous_invFun := continuous_pi fun i ↦
    Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i

private lemma pi_eq_map_finSuccAbove_symm {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {k : ℕ} (m : Fin (k + 1) → Measure X) [∀ i, IsProbabilityMeasure (m i)] :
    Measure.pi m =
      ((m 0).prod (Measure.pi fun j ↦ m j.succ)).map (finSuccAboveHomeomorph X k).symm := by
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove m 0
  have h1 : ((finSuccAboveHomeomorph X k).symm : X × (Fin k → X) → Fin (k + 1) → X) =
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ X) 0).symm := by
    funext ⟨a, w⟩; exact (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons a w).symm
  have h2 : (m 0).prod (Measure.pi fun j ↦ m j.succ) =
      (m 0).prod (Measure.pi fun j ↦ m (Fin.succAbove 0 j)) := by congr 2
  exact (show MeasurePreserving (finSuccAboveHomeomorph X k).symm
      ((m 0).prod (Measure.pi fun j ↦ m j.succ)) (Measure.pi m) by
    rw [h1, h2]; exact hmp.symm).map_eq.symm

private lemma isTjurDecomposition_finPi {X Y : Type*}
    [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (k : ℕ) (ρ : Fin k → Measure X)
    [∀ i, IsProbabilityMeasure (ρ i)] {t : X → Y} (ht : Continuous t) {U : Fin k → Set Y}
    (hU : ∀ i, IsOpen (U i)) {fam : Fin k → Y → Measure X}
    (hdec : ∀ i, IsTjurDecomposition (ρ i) t (U i) (fam i) ((ρ i).map t)) :
    IsTjurDecomposition (Measure.pi ρ) (fun f i ↦ t (f i)) (Set.univ.pi U)
      (fun z ↦ Measure.pi fun i ↦ fam i (z i)) ((Measure.pi ρ).map fun f i ↦ t (f i)) := by
  induction k with
  | zero =>
    have _ : ∀ (z : Fin 0 → Y) (i : Fin 0), IsProbabilityMeasure (fam i (z i)) := fun _ i ↦ i.elim0
    have h_eq : ∀ (m : Measure (Fin 0 → X)), IsProbabilityMeasure m → ∀ f : C_c(Fin 0 → X, ℝ),
        ∫ x, f x ∂m = f default := fun m _ f ↦ by
      simp [fun x : Fin 0 → X ↦ congrArg f (Subsingleton.elim x default)]
    have _ : IsProbabilityMeasure ((Measure.pi ρ).map fun f i ↦ t (f i)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_iff.mpr fun i ↦ i.elim0).aemeasurable).mpr inferInstance
    rw [isTjurDecomposition_iff]
    refine ⟨fun _ _ ↦ inferInstance, fun f ↦ continuousOn_const.congr fun y _ ↦ by
        simp only [Subsingleton.elim y default]; rfl,
      fun z _ ↦ by simp [show ((fun (f : Fin 0 → X) i ↦ t (f i)) ⁻¹' {z})ᶜ = ∅ by
        ext x; simp [Subsingleton.elim (fun i ↦ t (x i)) z]], fun f ↦ ?_⟩
    rw [show Set.univ.pi U = Set.univ by ext y; simp, Set.preimage_univ,
      Measure.restrict_univ, Measure.restrict_univ, h_eq _ inferInstance]
    simp_rw [fun y : Fin 0 → Y ↦ h_eq (Measure.pi fun i ↦ fam i (y i)) inferInstance f]; simp
  | succ k ih =>
    let eX := finSuccAboveHomeomorph X k; let eY := finSuccAboveHomeomorph Y k
    let ρ' : Fin k → Measure X := fun j ↦ ρ j.succ; let U' : Fin k → Set Y := fun j ↦ U j.succ
    have hht : Continuous (fun (f : Fin (k + 1) → X) i ↦ t (f i)) :=
      continuous_pi fun i ↦ ht.comp (continuous_apply i)
    have hcomm : (fun (f : Fin (k + 1) → X) i ↦ t (f i)) ∘ eX.symm =
        eY.symm ∘ Prod.map t (fun (f : Fin k → X) j ↦ t (f j)) := by
      ext ⟨x₀, g⟩ i; refine Fin.cases rfl (fun _ ↦ rfl) i
    have htr := isTjurDecomposition_map_homeomorph hht.measurable
      ((hU 0).prod (isOpen_set_pi Set.finite_univ fun j _ ↦ hU j.succ)) eX.symm eY.symm hcomm
      (isTjurDecomposition_prod ht (hU 0) (hdec 0)
        (continuous_pi fun j ↦ ht.comp (continuous_apply j))
        (isOpen_set_pi Set.finite_univ fun j _ ↦ hU j.succ)
        (ih ρ' (fun j ↦ hU j.succ) (fun j ↦ hdec j.succ)))
    have h_mp := pi_eq_map_finSuccAbove_symm ρ
    have h_img : eY.symm '' (U 0 ×ˢ Set.univ.pi U') = Set.univ.pi U := by
      ext z; simp only [Set.mem_image, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun ⟨⟨_, _⟩, ⟨hy₀, hy'⟩, hy_eq⟩ i ↦ hy_eq ▸ Fin.cases hy₀ hy' i,
        fun hz ↦ ⟨(z 0, fun j ↦ z j.succ), ⟨hz 0, fun j ↦ hz j.succ⟩, Fin.cons_self_tail z⟩⟩
    have h_map_t : (((ρ 0).prod (Measure.pi ρ')).map
        (Prod.map t fun a j ↦ (t ∘ fun p ↦ p j) a)).map eY.symm =
        (Measure.pi ρ).map fun f i ↦ t (f i) := by
      rw [Measure.map_map eY.symm.continuous.measurable
        (ht.prodMap (continuous_pi fun j ↦ ht.comp (continuous_apply j))).measurable]
      change ((ρ 0).prod (Measure.pi ρ')).map (eY.symm ∘ Prod.map t fun f j ↦ t (f j)) = _
      rw [← hcomm, ← Measure.map_map hht.measurable eX.symm.continuous.measurable, ← h_mp]
    rw [← h_mp, h_img, h_map_t] at htr
    refine isTjurDecomposition_congr_fam (isOpen_set_pi Set.finite_univ fun i _ ↦ hU i)
      (fun z hz ↦ ?_) htr
    have _ : ∀ i, IsProbabilityMeasure (fam i (z i)) := fun i ↦
      (hdec i).isProbabilityMeasure (hz i (Set.mem_univ i))
    exact (pi_eq_map_finSuccAbove_symm fun i ↦ fam i (z i)).symm

private def piHomeomorphOfEquiv {α β Z : Type*} [TopologicalSpace Z] (e : α ≃ β) :
    (α → Z) ≃ₜ (β → Z) where
  toFun f b := f (e.symm b); invFun g a := g (e a)
  left_inv f := funext fun a ↦ congrArg f (e.symm_apply_apply a)
  right_inv g := funext fun b ↦ congrArg g (e.apply_symm_apply b)
  continuous_toFun := continuous_pi fun b ↦ continuous_apply (e.symm b)
  continuous_invFun := continuous_pi fun a ↦ continuous_apply (e a)

private lemma isTjurDecomposition_pi {E X Y : Type*} [Fintype E] [MetricSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] (ρ : E → Measure X) [∀ e, IsProbabilityMeasure (ρ e)] {t : X → Y}
    (ht : Continuous t) {U : E → Set Y} (hU : ∀ e, IsOpen (U e)) {fam : E → Y → Measure X}
    (hdec : ∀ e, IsTjurDecomposition (ρ e) t (U e) (fam e) ((ρ e).map t)) :
    IsTjurDecomposition (Measure.pi ρ) (fun f e ↦ t (f e)) (Set.univ.pi U)
      (fun z ↦ Measure.pi fun e ↦ fam e (z e)) ((Measure.pi ρ).map fun f e ↦ t (f e)) := by
  let eE := Fintype.equivFin E
  let φ : (Fin (Fintype.card E) → X) ≃ₜ (E → X) := piHomeomorphOfEquiv eE.symm
  let ψ : (Fin (Fintype.card E) → Y) ≃ₜ (E → Y) := piHomeomorphOfEquiv eE.symm
  let tFin : (Fin (Fintype.card E) → X) → (Fin (Fintype.card E) → Y) := fun f i ↦ t (f i)
  let tE : (E → X) → (E → Y) := fun f e ↦ t (f e)
  have htFin : Continuous tFin := continuous_pi fun i ↦ ht.comp (continuous_apply i)
  have htE : Continuous tE := continuous_pi fun e ↦ ht.comp (continuous_apply e)
  have htr := isTjurDecomposition_map_homeomorph htE.measurable
    (isOpen_set_pi Set.finite_univ fun i _ ↦ hU (eE.symm i)) φ ψ rfl
    (isTjurDecomposition_finPi (Fintype.card E) (fun i ↦ ρ (eE.symm i)) ht
      (fun i ↦ hU (eE.symm i)) (fun i ↦ hdec (eE.symm i)))
  have hmp_eq : ∀ (m : E → Measure X) [∀ e, IsProbabilityMeasure (m e)],
      (Measure.pi fun i ↦ m (eE.symm i)).map φ = Measure.pi m := fun m _ ↦ by
    have hmp := (MeasureTheory.measurePreserving_piCongrLeft m eE.symm).symm
    have hsymm : (φ.symm : (E → X) → Fin (Fintype.card E) → X) =
        (MeasurableEquiv.piCongrLeft (fun _ ↦ X) eE.symm).symm := by
      ext g i
      simp [φ, piHomeomorphOfEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
    have hpi_symm : (Measure.pi m).map φ.symm = Measure.pi fun i ↦ m (eE.symm i) := by
      rw [hsymm]; exact hmp.map_eq
    rw [← hpi_symm, Measure.map_map φ.continuous.measurable φ.symm.continuous.measurable]; simp
  have h_img : ψ '' Set.univ.pi (fun i ↦ U (eE.symm i)) = Set.univ.pi U := by
    ext z; simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨?_, fun hz ↦ ⟨ψ.symm z, fun i ↦ hz (eE.symm i), ψ.apply_symm_apply z⟩⟩
    rintro ⟨w, hw, rfl⟩ e
    change w (eE e) ∈ U e; have h := hw (eE e); rwa [eE.symm_apply_apply] at h
  have h_map_t : ((Measure.pi fun i ↦ ρ (eE.symm i)).map tFin).map ψ = (Measure.pi ρ).map tE := by
    rw [Measure.map_map ψ.continuous.measurable htFin.measurable, show ψ ∘ tFin = tE ∘ φ from rfl,
      ← Measure.map_map htE.measurable φ.continuous.measurable, hmp_eq ρ]
  rw [hmp_eq ρ, h_img, h_map_t] at htr
  refine isTjurDecomposition_congr_fam (isOpen_set_pi Set.finite_univ fun e _ ↦ hU e)
    (fun z hz ↦ ?_) htr
  have _ : ∀ e, IsProbabilityMeasure (fam e (z e)) := fun e ↦
    (hdec e).isProbabilityMeasure (hz e (Set.mem_univ e))
  exact hmp_eq fun e ↦ fam e (z e)

private lemma tsupport_max_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    (f g : C_c(X, ℝ)) : tsupport (fun x ↦ max (f x) (g x)) ⊆ tsupport f ∪ tsupport g :=
  closure_minimal (fun x hx ↦ by
    by_contra h; simp only [mem_union, not_or] at h
    exact hx (by simp [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2]))
    (f.hasCompactSupport.isClosed.union g.hasCompactSupport.isClosed)

private def maxCC {X : Type*} [TopologicalSpace X] [T2Space X] (f g : C_c(X, ℝ)) : C_c(X, ℝ) :=
  ⟨⟨fun x ↦ max (f x) (g x), f.continuous.max g.continuous⟩,
    (f.hasCompactSupport.union g.hasCompactSupport).of_isClosed_subset isClosed_closure
      (tsupport_max_subset f g)⟩

private lemma exists_monotone_cc_exhaustion_isOpen {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {O : Set X} (hO : IsOpen O) :
    ∃ ψ : ℕ → C_c(X, ℝ), (∀ m x, 0 ≤ ψ m x) ∧ (∀ m x, ψ m x ≤ 1) ∧
      (∀ m, tsupport (ψ m) ⊆ O) ∧ Monotone (fun m x ↦ ψ m x) ∧
      ∀ x, Tendsto (fun m ↦ ψ m x) atTop (𝓝 (O.indicator (1 : X → ℝ) x)) := by
  have _ : LocallyCompactSpace O := hO.locallyCompactSpace
  let K : CompactExhaustion O := CompactExhaustion.choice O
  have hstep : ∀ m : ℕ, ∃ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∀ x ∈ Subtype.val '' K m, f x = 1) ∧ tsupport f ⊆ O := fun m ↦ by
    have hKm : IsCompact (Subtype.val '' K m) := (K.isCompact m).image continuous_subtype_val
    obtain ⟨L, hL_comp, hKL, hLO⟩ := exists_compact_between hKm hO (Subtype.coe_image_subset O _)
    obtain ⟨g, hg0, hg1, hg_mem⟩ := exists_continuous_zero_one_of_isCompact'
      hKm isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKL)
    have hsupp : tsupport g ⊆ L := closure_minimal (fun x hx ↦ by
      by_contra hxL; exact hx (hg0 fun hint ↦ hxL (interior_subset hint))) hL_comp.isClosed
    exact ⟨⟨g, HasCompactSupport.of_support_subset_isCompact hL_comp
        ((subset_tsupport g).trans hsupp)⟩,
      fun x ↦ (hg_mem x).1, fun x ↦ (hg_mem x).2, fun x hx ↦ hg1 hx, hsupp.trans hLO⟩
  choose χ hχ0 hχ1 hχ_one hχ_supp using hstep
  let ψ : ℕ → C_c(X, ℝ) := Nat.rec (χ 0) fun m prev ↦ maxCC prev (χ (m + 1))
  have hψ0 : ∀ m x, 0 ≤ ψ m x := fun m ↦ by
    induction m with | zero => exact hχ0 0 | succ m ih => exact fun x ↦ le_max_of_le_left (ih x)
  have hψ1 : ∀ m x, ψ m x ≤ 1 := fun m ↦ by
    induction m with | zero => exact hχ1 0 | succ m ih => exact fun x ↦ max_le (ih x) (hχ1 _ x)
  have hψ_supp : ∀ m, tsupport (ψ m) ⊆ O := fun m ↦ by
    induction m with
    | zero => exact hχ_supp 0
    | succ m ih => exact (tsupport_max_subset _ _).trans (union_subset ih (hχ_supp _))
  have hχ_le : ∀ m x, χ m x ≤ ψ m x := fun m x ↦ by
    cases m with | zero => exact le_rfl | succ m => exact le_max_right _ _
  refine ⟨ψ, hψ0, hψ1, hψ_supp, monotone_nat_of_le_succ fun m x ↦ le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ O
  · rw [indicator_of_mem hx, Pi.one_apply]; obtain ⟨N, hN⟩ := K.exists_mem ⟨x, hx⟩
    exact tendsto_atTop_of_eventually_const fun m hm ↦ le_antisymm (hψ1 m x)
      ((hχ_one m x ⟨⟨x, hx⟩, K.subset hm hN, rfl⟩).symm.trans_le (hχ_le m x))
  · rw [indicator_of_notMem hx]
    exact tendsto_const_nhds.congr' (.of_forall fun m ↦
      (image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ_supp m h)).symm)

private lemma measurable_indicator_of_continuousOn_isOpen {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {U : Set Y} (hU : IsOpen U) {g : Y → ℝ}
    (hg : ContinuousOn g U) : Measurable (U.indicator g) := by
  have hext : U.indicator g = Function.extend (Subtype.val : U → Y) (U.domRestrict g) 0 := by
    ext y; by_cases hy : y ∈ U
    · simpa [hy] using (Subtype.val_injective.extend_apply (U.domRestrict g) 0 ⟨y, hy⟩).symm
    · simp [hy]
  exact hext ▸ (MeasurableEmbedding.subtype_coe hU.measurableSet).measurable_extend
    (continuousOn_iff_continuous_domRestrict.mp hg).measurable measurable_const

private lemma measurable_indicator_isOpen_of_isTjurDecomposition {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure X} {t : X → Y} {U : Set Y} (hU : IsOpen U)
    {fam : Y → Measure X} {ν : Measure Y} (h : IsTjurDecomposition μ t U fam ν) :
    Measurable (U.indicator fam) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  refine MeasurableSpace.induction_on_inter (C := fun s _ ↦ Measurable fun y ↦ U.indicator fam y s)
    BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_ s hs
  · simp [measurable_const]
  · intro O hO
    obtain ⟨ψ, hψ0, _, hψ_supp, hψ_mono, hψ_lim⟩ := exists_monotone_cc_exhaustion_isOpen hO
    have hsup : ∀ x : X, (⨆ m : ℕ, ENNReal.ofReal (ψ m x)) =
        O.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
      by_cases hx : x ∈ O
      · have hlim := (ENNReal.continuous_ofReal.tendsto (O.indicator (1 : X → ℝ) x)).comp (hψ_lim x)
        rw [indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_one] at hlim
        rw [indicator_of_mem hx]
        exact tendsto_nhds_unique
          (tendsto_atTop_iSup fun m k hmk ↦ ENNReal.ofReal_le_ofReal (hψ_mono hmk x)) hlim
      · have hz : ∀ m, ψ m x = 0 := fun m ↦
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ_supp m h)
        simp [hx, hz]
    have heq : (fun y ↦ U.indicator fam y O) =
        fun y ↦ ⨆ m : ℕ, ENNReal.ofReal (U.indicator (fun z ↦ ∫ x, ψ m x ∂fam z) y) := by
      ext y; by_cases hy : y ∈ U
      · have _ := h.isProbabilityMeasure hy; simp only [indicator_of_mem hy]
        rw [← setLIntegral_one, ← lintegral_indicator hO.measurableSet]; simp_rw [← hsup]
        rw [lintegral_iSup (f := fun m x ↦ ENNReal.ofReal (ψ m x))
          (fun m ↦ (map_continuous (ψ m)).measurable.ennreal_ofReal)
          (fun m k hmk x ↦ ENNReal.ofReal_le_ofReal (hψ_mono hmk x))]
        exact iSup_congr fun m ↦ (ofReal_integral_eq_lintegral_ofReal
          ((ψ m).continuous.integrable_of_hasCompactSupport (ψ m).hasCompactSupport)
          (.of_forall (hψ0 m))).symm
      · simp [hy]
    rw [heq]; exact Measurable.iSup fun m ↦
      (measurable_indicator_of_continuousOn_isOpen hU
        (h.continuousOn_integral (ψ m))).ennreal_ofReal
  · intro s hs ih
    have heq : (fun y ↦ U.indicator fam y sᶜ) = U.indicator (fun y ↦ 1 - U.indicator fam y s) := by
      ext y; by_cases hy : y ∈ U
      · have _ := h.isProbabilityMeasure hy; simp [hy, prob_compl_eq_one_sub hs]
      · simp [hy]
    exact heq ▸ (measurable_const.sub ih).indicator hU.measurableSet
  · intro f hdisj hf ih
    have heq : (fun y ↦ U.indicator fam y (⋃ i, f i)) =
        fun y ↦ ∑' i, U.indicator fam y (f i) := by
      ext y; by_cases hy : y ∈ U <;> simp [hy, measure_iUnion hdisj hf]
    exact heq ▸ Measurable.tsum ih

private lemma isTjurDecomposition_comp_bind {X₁ X₂ Y₂ : Type*}
    [TopologicalSpace X₁] [T2Space X₁] [LocallyCompactSpace X₁] [SecondCountableTopology X₁]
    [MeasurableSpace X₁] [BorelSpace X₁] [TopologicalSpace X₂] [T2Space X₂]
    [LocallyCompactSpace X₂] [SecondCountableTopology X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [TopologicalSpace Y₂] [T2Space Y₂] [MeasurableSpace Y₂]
    [BorelSpace Y₂] {μ₁ : Measure X₁} [IsFiniteMeasure μ₁] {t₁ : X₁ → X₂} (ht₁ : Continuous t₁)
    {t₂ : X₂ → Y₂} (ht₂ : Continuous t₂) {U₁ : Set X₂} (hU₁ : IsOpen U₁) {fam₁ : X₂ → Measure X₁}
    (h₁ : IsTjurDecomposition μ₁ t₁ U₁ fam₁ (μ₁.map t₁)) {U₂ : Set Y₂} (hU₂ : IsOpen U₂)
    {fam₂ : Y₂ → Measure X₂} (h₂ : IsTjurDecomposition (μ₁.map t₁) t₂ U₂ fam₂ ((μ₁.map t₁).map t₂))
    (hconc : ∀ y₂ ∈ U₂, fam₂ y₂ U₁ᶜ = 0) :
    IsTjurDecomposition μ₁ (t₂ ∘ t₁) U₂ (fun y₂ ↦ (fam₂ y₂).bind (U₁.indicator fam₁))
      (μ₁.map (t₂ ∘ t₁)) := by
  let K : X₂ → Measure X₁ := U₁.indicator fam₁
  have hK_meas : Measurable K := measurable_indicator_isOpen_of_isTjurDecomposition hU₁ h₁
  let fam : Y₂ → Measure X₁ := fun y₂ ↦ (fam₂ y₂).bind K
  have hprob : ∀ y₂ ∈ U₂, IsProbabilityMeasure (fam y₂) := fun y₂ hy₂ ↦ ⟨by
    have _ := h₂.isProbabilityMeasure hy₂; rw [Measure.bind_apply .univ hK_meas.aemeasurable]
    have hae : (fun x₂ ↦ K x₂ Set.univ) =ᵐ[fam₂ y₂] fun _ ↦ (1 : ℝ≥0∞) :=
      (ae_iff.mpr (hconc y₂ hy₂)).mono fun x₂ hx₂ ↦ by
        have _ := h₁.isProbabilityMeasure hx₂; simp [K, hx₂]
    rw [lintegral_congr_ae hae]; simp⟩
  obtain ⟨ψ, hψ0, hψ1, hψ_supp, _, hψ_lim⟩ := exists_monotone_cc_exhaustion_isOpen hU₁
  let cutoffCC (f : C_c(X₁, ℝ)) (m : ℕ) : C_c(X₂, ℝ) :=
    ⟨⟨U₁.indicator (fun x₂ ↦ ψ m x₂ * ∫ x₁, f x₁ ∂fam₁ x₂), by
      rw [continuous_iff_continuousAt]; intro x₂₀; by_cases hx₂₀ : x₂₀ ∈ U₁
      · exact (((ψ m).continuous.continuousOn.mul (h₁.continuousOn_integral f)).continuousAt
          (hU₁.mem_nhds hx₂₀)).congr (Filter.eventually_of_mem (hU₁.mem_nhds hx₂₀) fun x₂ hx₂ ↦ by
            simp [indicator_of_mem hx₂])
      · have hW : (tsupport (ψ m))ᶜ ∈ 𝓝 x₂₀ :=
          isClosed_closure.isOpen_compl.mem_nhds fun h ↦ hx₂₀ (hψ_supp m h)
        exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem hW fun x₂ hx₂ ↦ by
          have h0 := image_eq_zero_of_notMem_tsupport hx₂
          by_cases hx₁ : x₂ ∈ U₁ <;> simp [hx₁, h0])⟩,
      HasCompactSupport.of_support_subset_isCompact (ψ m).hasCompactSupport fun x₂ hx ↦ by
        by_contra hmem; have h0 := image_eq_zero_of_notMem_tsupport hmem
        exact hx (by by_cases hx₁ : x₂ ∈ U₁ <;> simp [hx₁, h0])⟩
  have hψ_tendsto : ∀ y₂ ∈ U₂, Tendsto (fun m ↦ ∫ x₂, ψ m x₂ ∂fam₂ y₂) atTop (𝓝 1) :=
    fun y₂ hy₂ ↦ by
      have _ := h₂.isProbabilityMeasure hy₂
      have hlim := tendsto_integral_of_dominated_convergence (μ := fam₂ y₂) (fun _ : X₂ ↦ (1 : ℝ))
        (fun m ↦ (ψ m).continuous.aestronglyMeasurable) (integrable_const _)
        (fun m ↦ .of_forall fun x₂ ↦ (Real.norm_of_nonneg (hψ0 m x₂)).trans_le (hψ1 m x₂))
        ((ae_iff.mpr (hconc y₂ hy₂)).mono fun x₂ hx₂ ↦ by simpa [hx₂] using hψ_lim x₂)
      simpa using hlim
  have hnf : ∀ (f : C_c(X₁, ℝ)) {x₂ : X₂}, x₂ ∈ U₁ →
      ‖∫ x₁, f x₁ ∂fam₁ x₂‖ ≤ ‖f.toBoundedContinuousFunction‖ := fun f {x₂} hx₂ ↦ by
    have _ := h₁.isProbabilityMeasure hx₂
    exact (norm_integral_le_of_norm_le_const (.of_forall fun x₁ ↦
      f.toBoundedContinuousFunction.norm_coe_le_norm x₁)).trans_eq (by simp)
  have hc_bound : ∀ (f : C_c(X₁, ℝ)) (m : ℕ) (x₂ : X₂),
      ‖cutoffCC f m x₂‖ ≤ ‖f.toBoundedContinuousFunction‖ := fun f m x₂ ↦ by
    by_cases hx₁ : x₂ ∈ U₁
    · change ‖U₁.indicator (fun x₂ ↦ ψ m x₂ * ∫ x₁, f x₁ ∂fam₁ x₂) x₂‖ ≤ _
      rw [indicator_of_mem hx₁, norm_mul, Real.norm_of_nonneg (hψ0 m x₂)]
      exact (mul_le_mul (hψ1 m x₂) (hnf f hx₁) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simp [cutoffCC, hx₁]
  have hcont : ∀ f : C_c(X₁, ℝ), ContinuousOn (fun y₂ ↦ ∫ x₁, f x₁ ∂fam y₂) U₂ := by
    intro f y₂₀ hy₂₀; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
    have _ := h₂.isProbabilityMeasure hy₂₀
    let M : ℝ := max ‖f.toBoundedContinuousFunction‖ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (hψ_tendsto y₂₀ hy₂₀) (ε / (4 * M)) (by positivity)
    have hψ_lt₀ : 1 - ∫ x₂, ψ m x₂ ∂fam₂ y₂₀ < ε / (4 * M) := by
      have hd := hm m le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hd; exact (le_abs_self _).trans_lt hd
    have h_err : ∀ y₂ ∈ U₂, |∫ x₁, f x₁ ∂fam y₂ - ∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂| ≤
        M * (1 - ∫ x₂, ψ m x₂ ∂fam₂ y₂) := fun y₂ hy₂ ↦ by
      have _ := hprob y₂ hy₂; have _ := h₂.isProbabilityMeasure hy₂
      have hf_int : Integrable f (fam y₂) :=
        f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      have hc_int : Integrable (cutoffCC f m) (fam₂ y₂) :=
        (cutoffCC f m).continuous.integrable_of_hasCompactSupport (cutoffCC f m).hasCompactSupport
      have hψ_int : Integrable (ψ m) (fam₂ y₂) :=
        (ψ m).continuous.integrable_of_hasCompactSupport (ψ m).hasCompactSupport
      rw [Measure.integral_bind hK_meas.aemeasurable hf_int, ← Real.norm_eq_abs,
        ← integral_sub (Measure.integrable_integral_bind hK_meas hf_int) hc_int]
      refine (norm_integral_le_of_norm_le (((integrable_const 1).sub hψ_int).const_mul M)
        ((ae_iff.mpr (hconc y₂ hy₂)).mono fun x₂ hx₂ ↦ ?_)).trans_eq ?_
      · have _ := h₁.isProbabilityMeasure hx₂
        have hK_eq : K x₂ = fam₁ x₂ := by dsimp only [K]; exact indicator_of_mem hx₂ fam₁
        have hcut_eq : cutoffCC f m x₂ = ψ m x₂ * ∫ x₁, f x₁ ∂fam₁ x₂ := by
          dsimp only [cutoffCC]; change U₁.indicator (fun x₂ ↦ ψ m x₂ * ∫ x₁, f x₁ ∂fam₁ x₂) x₂ = _
          exact indicator_of_mem hx₂ _
        rw [hK_eq, hcut_eq, show (∫ x₁, f x₁ ∂fam₁ x₂) - ψ m x₂ * ∫ x₁, f x₁ ∂fam₁ x₂ =
            (1 - ψ m x₂) * ∫ x₁, f x₁ ∂fam₁ x₂ by ring, norm_mul,
          Real.norm_of_nonneg (sub_nonneg.mpr (hψ1 m x₂))]
        exact (mul_le_mul_of_nonneg_left ((hnf f hx₂).trans (le_max_left _ _))
          (sub_nonneg.mpr (hψ1 m x₂))).trans_eq (mul_comm _ _)
      · simp_rw [Pi.sub_apply]; rw [integral_const_mul, integral_sub (integrable_const _) hψ_int,
          integral_const, probReal_univ, smul_eq_mul, mul_one]
    have hVψ := Metric.tendsto_nhds.mp (h₂.continuousOn_integral (ψ m) y₂₀ hy₂₀)
      (ε / (4 * M)) (by positivity)
    have hVc := Metric.tendsto_nhds.mp (h₂.continuousOn_integral (cutoffCC f m) y₂₀ hy₂₀)
      (ε / 4) (by positivity)
    filter_upwards [self_mem_nhdsWithin, hVψ, hVc] with y₂ hy₂ hyψ hyc
    have h0 : |∫ x₁, f x₁ ∂fam y₂₀ - ∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂₀| < ε / 4 :=
      (h_err y₂₀ hy₂₀).trans_lt <|
        (mul_lt_mul_of_pos_left hψ_lt₀ hM_pos).trans_eq (by field_simp [hM_pos.ne'])
    have hyψ_lt : 1 - ∫ x₂, ψ m x₂ ∂fam₂ y₂ < ε / (2 * M) := by
      have hhalf : ε / (4 * M) + ε / (4 * M) = ε / (2 * M) := by ring
      rw [Real.dist_eq, abs_sub_comm] at hyψ; linarith [(le_abs_self _).trans_lt hyψ]
    have hy : |∫ x₁, f x₁ ∂fam y₂ - ∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂| < ε / 2 :=
      (h_err y₂ hy₂).trans_lt <|
        (mul_lt_mul_of_pos_left hyψ_lt hM_pos).trans_eq (by field_simp [hM_pos.ne'])
    rw [Real.dist_eq] at hyc ⊢
    have h3 := abs_add_three (∫ x₁, f x₁ ∂fam y₂ - ∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂)
      (∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂ - ∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂₀)
      (∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂₀ - ∫ x₁, f x₁ ∂fam y₂₀)
    rw [show (∫ x₁, f x₁ ∂fam y₂ - ∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂) +
        (∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂ - ∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂₀) +
        (∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂₀ - ∫ x₁, f x₁ ∂fam y₂₀) =
        ∫ x₁, f x₁ ∂fam y₂ - ∫ x₁, f x₁ ∂fam y₂₀ by ring] at h3
    have hcomm_abs := abs_sub_comm (∫ x₁, f x₁ ∂fam y₂₀) (∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂₀)
    exact h3.trans_lt (by linarith)
  rw [isTjurDecomposition_iff]; refine ⟨hprob, hcont, fun y₂ hy₂ ↦ ?_, fun f ↦ ?_⟩
  · have _ := h₂.isProbabilityMeasure hy₂
    rw [Measure.bind_apply (isClosed_singleton.preimage (ht₂.comp ht₁)).isOpen_compl.measurableSet
      hK_meas.aemeasurable]
    have hae : (fun x₂ ↦ K x₂ ((t₂ ∘ t₁) ⁻¹' {y₂})ᶜ) =ᵐ[fam₂ y₂] fun _ ↦ 0 := by
      filter_upwards [ae_iff.mpr (hconc y₂ hy₂),
        ae_iff.mpr (h₂.measure_compl_fiber_eq_zero hy₂)] with x₂ hx₁ hx₂
      have hsub : ((t₂ ∘ t₁) ⁻¹' {y₂})ᶜ ⊆ (t₁ ⁻¹' {x₂})ᶜ := fun x₁ hne heq ↦
        hne (show t₂ (t₁ x₁) = y₂ by rw [heq]; exact hx₂)
      have hK : K x₂ = fam₁ x₂ := by dsimp only [K]; exact indicator_of_mem hx₁ fam₁
      rw [← le_zero_iff, hK]
      exact (measure_mono hsub).trans_eq (h₁.measure_compl_fiber_eq_zero hx₁)
    rw [lintegral_congr_ae hae]; simp
  · let μ₂ := μ₁.map t₁; have _ : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map μ₁ t₁
    have hmap_comp : μ₂.map t₂ = μ₁.map (t₂ ∘ t₁) := Measure.map_map ht₂.measurable ht₁.measurable
    have hdiff_null : μ₂ (t₂ ⁻¹' U₂ \ U₁) = 0 := by
      have hlhs : Tendsto (fun m ↦ ∫ x₂ in t₂ ⁻¹' U₂, ψ m x₂ ∂μ₂) atTop
          (𝓝 (μ₂.real (t₂ ⁻¹' U₂ ∩ U₁))) := by
        have hlim := tendsto_integral_of_dominated_convergence (μ := μ₂.restrict (t₂ ⁻¹' U₂))
          (fun _ : X₂ ↦ (1 : ℝ)) (fun m ↦ (ψ m).continuous.aestronglyMeasurable)
          (integrable_const _) (fun m ↦ .of_forall fun x₂ ↦
            (Real.norm_of_nonneg (hψ0 m x₂)).trans_le (hψ1 m x₂)) (.of_forall fun x₂ ↦ hψ_lim x₂)
        simpa [setIntegral_indicator hU₁.measurableSet, Measure.restrict_restrict hU₁.measurableSet]
          using hlim
      have hrhs : Tendsto (fun m ↦ ∫ y₂ in U₂, (∫ x₂, ψ m x₂ ∂fam₂ y₂) ∂(μ₂.map t₂)) atTop
          (𝓝 (μ₂.real (t₂ ⁻¹' U₂))) := by
        have hlim := tendsto_integral_of_dominated_convergence (μ := (μ₂.map t₂).restrict U₂)
          (fun _ : Y₂ ↦ (1 : ℝ)) (fun m ↦ (h₂.continuousOn_integral (ψ m)).aestronglyMeasurable
            hU₂.measurableSet) (integrable_const _)
          (fun m ↦ (ae_restrict_mem hU₂.measurableSet).mono fun y₂ hy₂ ↦ by
            have _ := h₂.isProbabilityMeasure hy₂
            exact (norm_integral_le_of_norm_le_const (.of_forall fun x₂ ↦
              (Real.norm_of_nonneg (hψ0 m x₂)).trans_le (hψ1 m x₂))).trans_eq (by simp))
          ((ae_restrict_mem hU₂.measurableSet).mono hψ_tendsto)
        simpa [Measure.real_def, Measure.map_apply ht₂.measurable hU₂.measurableSet] using hlim
      rw [funext fun m ↦ h₂.setIntegral_preimage_open_eq (ψ m)] at hlhs
      have hreal := tendsto_nhds_unique hlhs hrhs
      have hsdiff : t₂ ⁻¹' U₂ \ U₁ = t₂ ⁻¹' U₂ \ (t₂ ⁻¹' U₂ ∩ U₁) := by ext x; simp
      rw [← measureReal_eq_zero_iff (measure_ne_top _ _), hsdiff,
        measureReal_sdiff inter_subset_left
          ((hU₂.preimage ht₂).measurableSet.inter hU₁.measurableSet) (measure_ne_top _ _),
        hreal, sub_self]
    let B := U₁ ∩ t₂ ⁻¹' U₂; have hB_open : IsOpen B := hU₁.inter (hU₂.preimage ht₂)
    have hae_set : (t₁ ⁻¹' B : Set X₁) =ᵐ[μ₁] (t₂ ∘ t₁) ⁻¹' U₂ := by
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · rw [show t₁ ⁻¹' B \ (t₂ ∘ t₁) ⁻¹' U₂ = ∅ from Set.sdiff_eq_empty.mpr fun _ hx ↦ hx.2,
          measure_empty]
      · rw [show ((t₂ ∘ t₁) ⁻¹' U₂ \ t₁ ⁻¹' B) = t₁ ⁻¹' (t₂ ⁻¹' U₂ \ U₁) by
            ext x; simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_inter_iff,
              Function.comp_apply, B]; tauto,
          ← Measure.map_apply ht₁.measurable ((hU₂.preimage ht₂).measurableSet.diff
            hU₁.measurableSet)]; exact hdiff_null
    have hstep : ∀ m : ℕ, ∫ x₁ in t₁ ⁻¹' B, ψ m (t₁ x₁) * f x₁ ∂μ₁ =
        ∫ y₂ in U₂, (∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂) ∂(μ₁.map (t₂ ∘ t₁)) := fun m ↦ by
      let gm : C_c(X₁, ℝ) := ⟨⟨fun x₁ ↦ ψ m (t₁ x₁) * f x₁,
        ((ψ m).continuous.comp ht₁).mul f.continuous⟩,
        f.hasCompactSupport.mono fun _ hx ↦ right_ne_zero_of_mul hx⟩
      have h1 := h₁.setIntegral_fiber_eq hU₁ ht₁ gm hB_open.measurableSet inter_subset_left
      have hB_eq : ∫ x₂ in B, (∫ x₁, gm x₁ ∂fam₁ x₂) ∂μ₂ =
          ∫ x₂ in t₂ ⁻¹' U₂, cutoffCC f m x₂ ∂μ₂ := by
        rw [← integral_indicator hB_open.measurableSet, ← integral_indicator
          (hU₂.preimage ht₂).measurableSet]; refine integral_congr_ae (.of_forall fun x₂ ↦ ?_)
        by_cases hx₂ : x₂ ∈ B
        · have hx₁ := hx₂.1; have _ := h₁.isProbabilityMeasure hx₁
          have hae := (ae_iff.mpr (h₁.measure_compl_fiber_eq_zero hx₁)).mono fun x₁ hx ↦
            show ψ m (t₁ x₁) * f x₁ = ψ m x₂ * f x₁ by rw [hx]
          have hgm : ∫ x₁, gm x₁ ∂fam₁ x₂ = ψ m x₂ * ∫ x₁, f x₁ ∂fam₁ x₂ := by
            change ∫ x₁, ψ m (t₁ x₁) * f x₁ ∂fam₁ x₂ = _
            rw [integral_congr_ae hae, integral_const_mul]
          simp [B, hx₂, hx₂.2, hx₁, cutoffCC, hgm]
        · have hc0 : ¬ (x₂ ∈ t₂ ⁻¹' U₂ ∧ x₂ ∈ U₁) := fun ⟨h2, h1⟩ ↦ hx₂ ⟨h1, h2⟩
          by_cases h2 : x₂ ∈ t₂ ⁻¹' U₂
          · simp [B, hx₂, h2, cutoffCC, (not_and.mp hc0 h2)]
          · simp [B, hx₂, h2, cutoffCC]
      change ∫ x₁ in t₁ ⁻¹' B, gm x₁ ∂μ₁ = _
      rw [h1, hB_eq, h₂.setIntegral_preimage_open_eq (cutoffCC f m), hmap_comp]
    have hlhs : Tendsto (fun m ↦ ∫ x₁ in t₁ ⁻¹' B, ψ m (t₁ x₁) * f x₁ ∂μ₁) atTop
        (𝓝 (∫ x₁ in (t₂ ∘ t₁) ⁻¹' U₂, f x₁ ∂μ₁)) := by
      rw [Measure.restrict_congr_set hae_set.symm]
      refine tendsto_integral_of_dominated_convergence
        (fun _ : X₁ ↦ ‖f.toBoundedContinuousFunction‖)
        (fun m ↦ (((ψ m).continuous.comp ht₁).mul f.continuous).aestronglyMeasurable)
        (integrable_const _) (fun m ↦ .of_forall fun x₁ ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hψ0 m _)]
          exact (mul_le_mul (hψ1 m _) (f.toBoundedContinuousFunction.norm_coe_le_norm x₁)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        ((ae_restrict_mem (hB_open.measurableSet.preimage ht₁.measurable)).mono fun x₁ hx₁ ↦ by
          simpa [hx₁.1] using (hψ_lim (t₁ x₁)).mul_const (f x₁))
    have hrhs : Tendsto (fun m ↦ ∫ y₂ in U₂, (∫ x₂, cutoffCC f m x₂ ∂fam₂ y₂) ∂(μ₁.map (t₂ ∘ t₁)))
        atTop (𝓝 (∫ y₂ in U₂, (∫ x₁, f x₁ ∂fam y₂) ∂(μ₁.map (t₂ ∘ t₁)))) :=
      tendsto_integral_of_dominated_convergence (fun _ : Y₂ ↦ ‖f.toBoundedContinuousFunction‖)
        (fun m ↦ (h₂.continuousOn_integral (cutoffCC f m)).aestronglyMeasurable hU₂.measurableSet)
        (integrable_const _) (fun m ↦ (ae_restrict_mem hU₂.measurableSet).mono fun y₂ hy₂ ↦ by
          have _ := h₂.isProbabilityMeasure hy₂
          exact (norm_integral_le_of_norm_le_const (.of_forall (hc_bound f m))).trans_eq (by simp))
        ((ae_restrict_mem hU₂.measurableSet).mono fun y₂ hy₂ ↦ by
          have _ := hprob y₂ hy₂; have _ := h₂.isProbabilityMeasure hy₂
          have hf_int : Integrable f (fam y₂) :=
            f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
          have hae_K : (fun x₂ ↦ ∫ x₁, f x₁ ∂K x₂) =ᵐ[fam₂ y₂] fun x₂ ↦ ∫ x₁, f x₁ ∂fam₁ x₂ :=
            (ae_iff.mpr (hconc y₂ hy₂)).mono fun x₂ hx₂ ↦ by
              dsimp only [K]; rw [indicator_of_mem hx₂ fam₁]
          rw [Measure.integral_bind hK_meas.aemeasurable hf_int, integral_congr_ae hae_K]
          exact tendsto_integral_of_dominated_convergence
            (fun _ : X₂ ↦ ‖f.toBoundedContinuousFunction‖)
            (fun m ↦ (cutoffCC f m).continuous.aestronglyMeasurable) (integrable_const _)
            (fun m ↦ .of_forall (hc_bound f m)) ((ae_iff.mpr (hconc y₂ hy₂)).mono fun x₂ hx₂ ↦ by
              simpa [cutoffCC, hx₂] using (hψ_lim x₂).mul_const (∫ x₁, f x₁ ∂fam₁ x₂)))
    rw [funext hstep] at hlhs; exact tendsto_nhds_unique hlhs hrhs

private lemma mem_support_map_homeomorph {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure X} (φ : X ≃ₜ Y) {y : Y} (hy : φ.symm y ∈ ν.support) : y ∈ (ν.map φ).support := by
  rw [Measure.mem_support_iff_forall]; intro V hV
  obtain ⟨V₀, hV₀V, hV₀_open, hyV₀⟩ := mem_nhds_iff.mp hV
  refine lt_of_lt_of_le ?_ (measure_mono hV₀V)
  rw [Measure.map_apply φ.continuous.measurable hV₀_open.measurableSet]
  exact (Measure.mem_support_iff_forall (φ.symm y)).mp hy _
    ((hV₀_open.preimage φ.continuous).mem_nhds (by simpa using hyV₀))

private lemma integrable_norm_of_orth_and_sum {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {ρSub : E → Fin n → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ e k, IsProbabilityMeasure (ρSub e k)]
    (hρ_orth : ∀ e k (Q : Matrix.orthogonalGroup (Fin d) ℝ),
      (ρSub e k).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)) =
        ρSub e k)
    (hadm : IsAdmissibleMeasure E d
      (jointEdgeMeasure fun e ↦ (Measure.pi (ρSub e)).map (ftc n d))) :
    ∀ e k, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) (ρSub e k) := by
  intro e k
  let ν : E → Measure (EuclideanSpace ℝ (Fin d)) := fun e' ↦ (Measure.pi (ρSub e')).map (ftc n d)
  have _ : ∀ e' : E, IsProbabilityMeasure (ν e') := fun e' ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_ftc n d).aemeasurable).mpr inferInstance
  obtain ⟨_, _, hint_μ, _⟩ := isAdmissibleMeasure_iff.mp hadm
  have hnorm_le : ∀ Z : ED E d, ‖edgeDisp Z e‖ ≤ ‖Z‖ := fun Z ↦ by
    have hsq : ‖Z‖ ^ 2 = ∑ e' : E, ‖edgeDisp Z e'‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun e' _ ↦ by
        rw [PiLp.norm_sq_eq_of_L2]; simp_rw [edgeDisp_apply]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (hsq ▸ Finset.single_le_sum (f := fun e' ↦ ‖edgeDisp Z e'‖ ^ 2)
        (fun e' _ ↦ sq_nonneg _) (Finset.mem_univ e))
  have hmeas_e : AEStronglyMeasurable (fun Z : ED E d ↦ ‖edEquivPi E d Z e‖)
      (jointEdgeMeasure ν) :=
    (continuous_norm.comp
      ((continuous_apply e).comp (edEquivPi E d).continuous)).aestronglyMeasurable
  have hint_e : Integrable (fun Z : ED E d ↦ ‖edEquivPi E d Z e‖) (jointEdgeMeasure ν) :=
    hint_μ.mono' hmeas_e (.of_forall fun Z ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), edEquivPi_apply]; exact hnorm_le Z)
  rw [jointEdgeMeasure_def] at hmeas_e hint_e
  rw [integrable_map_measure hmeas_e (edEquivPi E d).symm.continuous.aemeasurable] at hint_e
  have hint_eval : Integrable (fun f : E → EuclideanSpace ℝ (Fin d) ↦ ‖f e‖) (Measure.pi ν) := by
    have hcomp : (fun Z : ED E d ↦ ‖edEquivPi E d Z e‖) ∘ (edEquivPi E d).symm =
        fun f ↦ ‖f e‖ := funext fun f ↦ congrArg norm (by ext i; simp)
    rwa [hcomp] at hint_e
  have hint_ftc : Integrable (fun v : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖ftc n d v‖)
      (Measure.pi (ρSub e)) := by
    have hνe : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) (ν e) := by
      rw [← (MeasureTheory.measurePreserving_eval ν e).map_eq]
      exact (integrable_map_measure continuous_norm.aestronglyMeasurable
        (measurable_pi_apply e).aemeasurable).mpr hint_eval
    exact (integrable_map_measure continuous_norm.aestronglyMeasurable
      (measurable_ftc n d).aemeasurable).mp hνe
  let flipj : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun j x ↦ if j = k then x else -x
  let flip : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun v j ↦ flipj j (v j)
  have hflipj_meas : ∀ j, Measurable (flipj j) := fun j ↦ by
    by_cases hjk : j = k
    · rw [show flipj j = id from funext fun x ↦ by simp [flipj, hjk]]; exact measurable_id
    · rw [show flipj j = Neg.neg from funext fun x ↦ by simp [flipj, hjk]]
      exact continuous_neg.measurable
  have hflipj_map : ∀ j, (ρSub e j).map (flipj j) = ρSub e j := fun j ↦ by
    by_cases hjk : j = k
    · simp [flipj, hjk]
    · let Qneg : Matrix.orthogonalGroup (Fin d) ℝ :=
        ⟨-(1 : Matrix (Fin d) (Fin d) ℝ), by simp [Matrix.mem_unitaryGroup_iff]⟩
      have hQ : ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) (Qneg : Matrix (Fin d) (Fin d) ℝ)) = flipj j :=
        funext fun x ↦ by simp [Qneg, flipj, hjk]
      rw [← hQ]; exact hρ_orth e j Qneg
  have hflip_meas : Measurable flip :=
    measurable_pi_iff.mpr fun j ↦ (hflipj_meas j).comp (measurable_pi_apply j)
  have hflip_map : (Measure.pi (ρSub e)).map flip = Measure.pi (ρSub e) := by
    rw [Measure.pi_map_pi fun j ↦ (hflipj_meas j).aemeasurable]; simp only [hflipj_map]
  have hint_flip : Integrable (fun v : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖ftc n d (flip v)‖)
      (Measure.pi (ρSub e)) := by
    have h : Integrable (fun v : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖ftc n d v‖)
        ((Measure.pi (ρSub e)).map flip) := hflip_map.symm ▸ hint_ftc
    exact (integrable_map_measure (continuous_norm.comp (continuous_ftc n d)).aestronglyMeasurable
      hflip_meas.aemeasurable).mp h
  have hsum_eq : ∀ v : Fin n → EuclideanSpace ℝ (Fin d),
      ftc n d v + ftc n d (flip v) = (2 : ℝ) • v k := fun v ↦ by
    simp only [ftc_def, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single k]
    · simp [flip, flipj, two_smul]
    · intro j _ hjk; simp [flip, flipj, hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hint_vk : Integrable (fun v : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖v k‖)
      (Measure.pi (ρSub e)) :=
    (hint_ftc.add hint_flip).mono'
      (continuous_norm.comp (continuous_apply k)).aestronglyMeasurable
      (.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; dsimp only [Pi.add_apply]
        have h1 : 2 * ‖v k‖ = ‖ftc n d v + ftc n d (flip v)‖ := by
          rw [hsum_eq v, norm_smul, Real.norm_of_nonneg (by positivity)]
        linarith [norm_add_le (ftc n d v) (ftc n d (flip v)), norm_nonneg (v k)])
  rw [← (MeasureTheory.measurePreserving_eval (ρSub e) k).map_eq]
  exact (integrable_map_measure continuous_norm.aestronglyMeasurable
    (measurable_pi_apply k).aemeasurable).mpr hint_vk

/-- **Subdivisions and compatibility**.
Given connected `G`, `n ≥ 1`, independent `O(d)`-invariant probability distributions `ρSub e k` on
`ℝ^d`, `ρ e := Measure.pi (ρSub e)`, `μn := jointEdgeMeasure ρSub`, and
`μ := jointEdgeMeasure (fun e ↦ (ρ e).map (ftc n d))`: if each `ρ e` admits a continuous Tjur
decomposition along `ftc n d` over an open set `U e`, `μ` is `G`-compatible, and on an open ball
around `0 : ID G d` in `(idMeasure G d μ).support` the conditional distributions `condDist G d μ W`
concentrate on `{Z | ∀ e, edgeDisp Z e ∈ U e}`, then `μn` is compatible with `subdivideGraph G n`
and the conclusions of `subdivisions_and_expectations` hold. -/
theorem subdivisions_and_compatibility {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {n : ℕ} [NeZero n] {d : ℕ}
    {ρSub : E → Fin n → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ e k, IsProbabilityMeasure (ρSub e k)]
    (hρ_orth : ∀ e k (Q : Matrix.orthogonalGroup (Fin d) ℝ),
      (ρSub e k).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)) =
        ρSub e k)
    {U : E → Set (EuclideanSpace ℝ (Fin d))} (hU_open : ∀ e, IsOpen (U e))
    {ρFam : E → EuclideanSpace ℝ (Fin d) → Measure (Fin n → EuclideanSpace ℝ (Fin d))}
    (hρ_decomp : ∀ e, IsTjurDecomposition (Measure.pi (ρSub e)) (ftc n d) (U e) (ρFam e)
      ((Measure.pi (ρSub e)).map (ftc n d)))
    (hcompat : IsGraphCompatible G d
      (jointEdgeMeasure fun e ↦ (Measure.pi (ρSub e)).map (ftc n d)))
    (hconc : ∃ r > 0, Metric.ball (0 : ID G d) r ⊆
        (idMeasure G d (jointEdgeMeasure fun e ↦ (Measure.pi (ρSub e)).map (ftc n d))).support ∧
      ∀ W ∈ Metric.ball (0 : ID G d) r,
        condDist G d (jointEdgeMeasure fun e ↦ (Measure.pi (ρSub e)).map (ftc n d)) W
          ({Z : ED E d | ∀ e, edgeDisp Z e ∈ U e}ᶜ) = 0) :
    let Gn := subdivideGraph G n
    let ρ : E → Measure (Fin n → EuclideanSpace ℝ (Fin d)) := fun e ↦ Measure.pi (ρSub e)
    let μn : Measure (ED (E × Fin n) d) := jointEdgeMeasure (fun ek : E × Fin n ↦ ρSub ek.1 ek.2)
    let μ : Measure (ED E d) := jointEdgeMeasure (fun e ↦ (ρ e).map (ftc n d))
    let νGn := (condDistZero Gn d μn).map (bdyStar Gn d).moorePenroseInverse
    let νG := (condDistZero G d μ).map (bdyStar G d).moorePenroseInverse
    IsGraphCompatible Gn d μn ∧
      μn.map (homPullbackEuclidean (Fin d) (subdivideF1 E n)) = μ ∧
      νGn.map ((bdyStar G d).moorePenroseInverse ∘ₗ bdyStar G d ∘ₗ
        homPullbackEuclidean (Fin d) (subdivideF0 V E n)) = νG ∧
      ∀ {gn : VP (V ⊕ (E × Fin (n - 1))) d → ℝ} {g : VP V d → ℝ},
        gn = g ∘ homPullbackEuclidean (Fin d) (subdivideF0 V E n) →
        Measurable gn →
        (∀ (Q : Matrix.orthogonalGroup (Fin d) ℝ)
          (X : VP (V ⊕ (E × Fin (n - 1))) d),
          gn (orthAct (V ⊕ (E × Fin (n - 1))) Q X) = gn X) →
        (∀ Y ∈ LinearMap.ker (bdyStar Gn d),
          ∀ X : VP (V ⊕ (E × Fin (n - 1))) d, gn (X + Y) = gn X) →
        Measurable g ∧ (Integrable gn νGn ↔ Integrable g νG) ∧
          ∫ X, gn X ∂νGn = ∫ X', g X' ∂νG := by
  intro Gn ρ μn μ νGn νG
  have hρ_int := integrable_norm_of_orth_and_sum hρ_orth hcompat.isAdmissibleMeasure
  obtain ⟨hμn_eq, hadm_n, hpush_eq⟩ := subdivisions_and_compatibility_pushforward n d hρ_orth hρ_int
  have _ : IsFiniteMeasure μn := hadm_n.isFiniteMeasure
  let T₁ := homPullbackEuclidean (Fin d) (subdivideF1 E n)
  have hT₁_cont : Continuous T₁ := LinearMap.continuous_of_finiteDimensional T₁
  let φ := edSubdivideEquiv E n d; let ψ := edEquivPi E d
  let tE : (E → Fin n → EuclideanSpace ℝ (Fin d)) → (E → EuclideanSpace ℝ (Fin d)) :=
    fun f e ↦ ftc n d (f e)
  have htE_cont : Continuous tE :=
    continuous_pi fun e ↦ (continuous_ftc n d).comp (continuous_apply e)
  have hcomm_ftc : T₁ ∘ φ.symm = ψ.symm ∘ tE := by
    funext f; apply ψ.injective; ext e i
    simpa [T₁, tE, φ, ψ, ContinuousLinearEquiv.apply_symm_apply] using congrArg (fun g ↦ g i)
      (homPullbackEuclidean_subdivideF1_comp_edSubdivideEquiv E n d (φ.symm f) e)
  have hdec₁ := isTjurDecomposition_map_homeomorph hT₁_cont.measurable
    (isOpen_set_pi Set.finite_univ fun e _ ↦ hU_open e) φ.symm.toHomeomorph ψ.symm.toHomeomorph
    hcomm_ftc (isTjurDecomposition_pi ρ (continuous_ftc n d) hU_open hρ_decomp)
  let U_ED : Set (ED E d) := {Z : ED E d | ∀ e, edgeDisp Z e ∈ U e}
  have hU_ED_img : (ψ.symm : (E → EuclideanSpace ℝ (Fin d)) → ED E d) '' Set.univ.pi U = U_ED := by
    ext Z; simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, U_ED,
      Set.mem_ofPred_eq]
    refine ⟨?_, fun hZ ↦ ⟨ψ Z, by simpa [ψ] using hZ, ψ.symm_apply_apply Z⟩⟩
    rintro ⟨y, hy, rfl⟩ e; rw [← edEquivPi_apply E d (ψ.symm y) e]
    change ψ (ψ.symm y) e ∈ U e; rw [ψ.apply_symm_apply]; exact hy e
  have hU_ED_open : IsOpen U_ED := by
    rw [show U_ED = ψ ⁻¹' Set.univ.pi U by ext Z; simp [U_ED, ψ]]
    exact (isOpen_set_pi Set.finite_univ fun e _ ↦ hU_open e).preimage ψ.continuous
  have hmap_T₁_eq : ((Measure.pi ρ).map tE).map ψ.symm = μn.map T₁ := by
    rw [Measure.map_map ψ.symm.continuous.measurable htE_cont.measurable, ← hcomm_ftc,
      ← Measure.map_map hT₁_cont.measurable φ.symm.continuous.measurable, ← hμn_eq]
  change IsTjurDecomposition (Measure.map φ.symm (Measure.pi ρ)) T₁
    (ψ.symm '' Set.univ.pi U) _ (Measure.map ψ.symm ((Measure.pi ρ).map tE)) at hdec₁
  rw [← hμn_eq, hU_ED_img, hmap_T₁_eq] at hdec₁
  obtain ⟨-, r₀, hr₀, hsupp₀, hcond₀⟩ := isGraphCompatible_iff.mp hcompat
  obtain ⟨r₁, hr₁, hsupp₁, hconc₁⟩ := hconc
  let r := min r₀ r₁; have hr : 0 < r := lt_min hr₀ hr₁
  have hball_sub₀ : Metric.ball (0 : ID G d) r ⊆ Metric.ball (0 : ID G d) r₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hball_sub₁ : Metric.ball (0 : ID G d) r ⊆ Metric.ball (0 : ID G d) r₁ :=
    Metric.ball_subset_ball (min_le_right _ _)
  have _ : IsFiniteMeasure μ := hcompat.isAdmissibleMeasure.isFiniteMeasure
  have hdec₂ := isTjurDecomposition_condDist Metric.isOpen_ball (hball_sub₀.trans hsupp₀)
    (fun W hW ↦ hcond₀ W (hball_sub₀ hW))
  rw [← hpush_eq, idMeasure_def] at hdec₂
  have hdec_comp := isTjurDecomposition_comp_bind hT₁_cont (projIDSub G d).continuous hU_ED_open
    hdec₁ Metric.isOpen_ball hdec₂ fun W hW ↦ by rw [hpush_eq]; exact hconc₁ W (hball_sub₁ hW)
  have hchain := isChainMap_subdivide G n; have hcyc := cyclomaticNumber_subdivideGraph hconn n
  have hf0 := injective_subdivideF0 V E n; have hf1 := injective_subdivideF1 E n
  let φID := chainMapIDEquiv Gn G (subdivideF0 V E n) (subdivideF1 E n) hchain hcyc hf0 hf1 d
  have hcomm_ID : (projIDSub Gn d : ED (E × Fin n) d → ID Gn d) ∘ Homeomorph.refl _ =
      φID.symm.toHomeomorph ∘ (projIDSub G d ∘ T₁) := funext fun Z ↦
    φID.eq_symm_apply.mpr (hchain.projIDSub_comp_pullback hcyc hf0 hf1 d Z).symm
  have hdec_Gn := isTjurDecomposition_map_homeomorph (projIDSub Gn d).continuous.measurable
    Metric.isOpen_ball (Homeomorph.refl _) φID.symm.toHomeomorph hcomm_ID hdec_comp
  have hmap_Gn : (μn.map (projIDSub G d ∘ T₁)).map φID.symm = μn.map (projIDSub Gn d) := by
    rw [Measure.map_map φID.symm.continuous.measurable
      ((projIDSub G d).continuous.comp hT₁_cont).measurable]
    change μn.map (φID.symm.toHomeomorph ∘ (projIDSub G d ∘ T₁)) = _; rw [← hcomm_ID]; rfl
  rw [show (⇑(Homeomorph.refl (ED (E × Fin n) d))) = id from rfl, Measure.map_id,
    show (φID.symm.toHomeomorph : ID G d → ID Gn d) = φID.symm from rfl, hmap_Gn] at hdec_Gn
  have hU_Gn_open : IsOpen (φID.symm '' Metric.ball (0 : ID G d) r) :=
    φID.symm.toHomeomorph.isOpenMap _ Metric.isOpen_ball
  obtain ⟨rn, hrn, hrn_ball⟩ := Metric.isOpen_iff.mp hU_Gn_open 0
    ⟨0, Metric.mem_ball_self hr, map_zero _⟩
  have hid_eq : idMeasure Gn d μn = (idMeasure G d μ).map φID.symm := by
    rw [idMeasure_def, ← hmap_Gn,
      ← Measure.map_map (projIDSub G d).continuous.measurable hT₁_cont.measurable,
      hpush_eq, idMeasure_def]
  have hsupp_Gn : Metric.ball (0 : ID Gn d) rn ⊆ (idMeasure Gn d μn).support := fun Wn hWn ↦ by
    obtain ⟨W, hW, rfl⟩ := hrn_ball hWn; rw [hid_eq]
    exact mem_support_map_homeomorph φID.symm.toHomeomorph (by simpa using hsupp₀ (hball_sub₀ hW))
  have hcompat_n : IsGraphCompatible Gn d μn := isGraphCompatible_iff.mpr
    ⟨hadm_n, rn, hrn, hsupp_Gn, fun Wn hWn ↦ ⟨_, hdec_Gn.isTjurCondProb
      (projIDSub Gn d).continuous hU_Gn_open (hrn_ball hWn)⟩⟩
  obtain ⟨-, hmap, hobs⟩ := subdivisions_and_expectations hconn hcompat_n
  have hμ_eq : μn.map (homPullbackEuclidean (Fin d) (subdivideF1 E n)) = μ := hpush_eq
  refine ⟨hcompat_n, hμ_eq, ?_, fun hg hm ho ht ↦ ?_⟩
  · dsimp only [νGn, νG]; rw [← hμ_eq]; exact hmap
  · dsimp only [νGn, νG] at *; rw [← hμ_eq]; exact hobs hg hm ho ht

/-- **Subdivisions and compatibility** (full-space `U e = Set.univ` specialization). -/
theorem subdivisions_and_compatibility_univ {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {n : ℕ} [NeZero n] {d : ℕ}
    {ρSub : E → Fin n → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ e k, IsProbabilityMeasure (ρSub e k)]
    (hρ_orth : ∀ e k (Q : Matrix.orthogonalGroup (Fin d) ℝ),
      (ρSub e k).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)) =
        ρSub e k)
    {ρFam : E → EuclideanSpace ℝ (Fin d) → Measure (Fin n → EuclideanSpace ℝ (Fin d))}
    (hρ_decomp : ∀ e, IsTjurDecomposition (Measure.pi (ρSub e)) (ftc n d) Set.univ (ρFam e)
      ((Measure.pi (ρSub e)).map (ftc n d)))
    (hcompat : IsGraphCompatible G d
      (jointEdgeMeasure fun e ↦ (Measure.pi (ρSub e)).map (ftc n d))) :
    let Gn := subdivideGraph G n
    let ρ : E → Measure (Fin n → EuclideanSpace ℝ (Fin d)) := fun e ↦ Measure.pi (ρSub e)
    let μn : Measure (ED (E × Fin n) d) := jointEdgeMeasure (fun ek : E × Fin n ↦ ρSub ek.1 ek.2)
    let μ : Measure (ED E d) := jointEdgeMeasure (fun e ↦ (ρ e).map (ftc n d))
    let νGn := (condDistZero Gn d μn).map (bdyStar Gn d).moorePenroseInverse
    let νG := (condDistZero G d μ).map (bdyStar G d).moorePenroseInverse
    IsGraphCompatible Gn d μn ∧
      μn.map (homPullbackEuclidean (Fin d) (subdivideF1 E n)) = μ ∧
      νGn.map ((bdyStar G d).moorePenroseInverse ∘ₗ bdyStar G d ∘ₗ
        homPullbackEuclidean (Fin d) (subdivideF0 V E n)) = νG ∧
      ∀ {gn : VP (V ⊕ (E × Fin (n - 1))) d → ℝ} {g : VP V d → ℝ},
        gn = g ∘ homPullbackEuclidean (Fin d) (subdivideF0 V E n) →
        Measurable gn →
        (∀ (Q : Matrix.orthogonalGroup (Fin d) ℝ)
          (X : VP (V ⊕ (E × Fin (n - 1))) d),
          gn (orthAct (V ⊕ (E × Fin (n - 1))) Q X) = gn X) →
        (∀ Y ∈ LinearMap.ker (bdyStar Gn d),
          ∀ X : VP (V ⊕ (E × Fin (n - 1))) d, gn (X + Y) = gn X) →
        Measurable g ∧ (Integrable gn νGn ↔ Integrable g νG) ∧
          ∫ X, gn X ∂νGn = ∫ X', g X' ∂νG := by
  obtain ⟨-, r, hr, hsupp, -⟩ := isGraphCompatible_iff.mp hcompat
  exact subdivisions_and_compatibility hconn hρ_orth (fun _ ↦ isOpen_univ) hρ_decomp
    hcompat ⟨r, hr, hsupp, fun W _ ↦ by simp⟩

/-- When each edge law `ρ e` has radial Lebesgue density `p e ‖x‖` satisfying the hypotheses of
`compatibility_for_joint_distributions` and vanishing outside `U e`, `condDist G d μ W` is
concentrated on `{Z | ∀ e, edgeDisp Z e ∈ U e}` for every `W` in an open ball around `0` in
`(idMeasure G d μ).support`. -/
theorem exists_ball_condDist_subset_of_jointDensity {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ}
    {p : E → ℝ → ℝ} {ρ : E → Measure (EuclideanSpace ℝ (Fin d))}
    [∀ e, IsProbabilityMeasure (ρ e)]
    (hρ : ∀ e, ρ e = volume.withDensity fun x ↦ ENNReal.ofReal (p e ‖x‖))
    (hp_cont : ∀ e, ContinuousOn (p e) (Set.Ici 0))
    (hp_nonneg : ∀ e r, 0 ≤ r → 0 ≤ p e r)
    (hp_bdd : ∀ e, ∃ B, ∀ r, 0 ≤ r → p e r ≤ B)
    (hp_pos : ∀ e, ∃ δ > 0, ∀ r, 0 ≤ r → r < δ → 0 < p e r)
    (hp_decay : ∀ e (n : ℤ), Asymptotics.IsLittleO Filter.atTop (p e) (fun r : ℝ ↦ r ^ n))
    {U : E → Set (EuclideanSpace ℝ (Fin d))} (hp_vanish : ∀ e x, x ∉ U e → p e ‖x‖ = 0) :
    let μ : Measure (ED E d) := jointEdgeMeasure ρ
    ∃ r > 0, Metric.ball (0 : ID G d) r ⊆ (idMeasure G d μ).support ∧
      ∀ W ∈ Metric.ball (0 : ID G d) r,
        condDist G d μ W ({Z : ED E d | ∀ e, edgeDisp Z e ∈ U e}ᶜ) = 0 := by
  intro μ; let pJoint : ED E d → ℝ := fun Z ↦ ∏ e : E, p e ‖edgeDisp Z e‖
  have hterm : ∀ e : E, Continuous fun Z : ED E d ↦ p e ‖edgeDisp Z e‖ := fun e ↦ by
    simp_rw [← edEquivPi_apply E d]
    exact (hp_cont e).comp_continuous (continuous_norm.comp
      ((continuous_apply e).comp (edEquivPi E d).continuous)) fun _ ↦ norm_nonneg _
  have hpJoint_cont : Continuous pJoint := by
    have h : ∀ s : Finset E, Continuous fun Z : ED E d ↦ ∏ e ∈ s, p e ‖edgeDisp Z e‖ := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s _ ih => simp_rw [Finset.prod_cons]; exact (hterm a).mul ih
    exact h Finset.univ
  have hcomp :=
    compatibility_for_joint_distributions hconn hρ hp_cont hp_nonneg hp_bdd hp_pos hp_decay
  obtain ⟨-, r₀, hr₀, hsupp₀, -⟩ := isGraphCompatible_iff.mp hcomp.2.2.1
  obtain ⟨δ, hδ, -, -, hcond_W⟩ := hcomp.2.2.2
  refine ⟨min r₀ δ, lt_min hr₀ hδ, (Metric.ball_subset_ball (min_le_left _ _)).trans hsupp₀,
    fun W hW ↦ ?_⟩
  have hWδ : W ∈ Metric.ball (0 : ID G d) δ := Metric.ball_subset_ball (min_le_right _ _) hW
  have hsub : {Z : ED E d | ∀ e, edgeDisp Z e ∈ U e}ᶜ ⊆ {Z : ED E d | pJoint Z = 0} := by
    intro Z hZ; simp only [mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hZ ⊢
    obtain ⟨e, he⟩ := hZ; exact Finset.prod_eq_zero (Finset.mem_univ e) (hp_vanish e _ he)
  have hzero_meas : MeasurableSet {Z : ED E d | pJoint Z = 0} :=
    ((isClosed_singleton (x := (0 : ℝ))).preimage hpJoint_cont).measurableSet
  rw [← le_zero_iff]; refine (measure_mono hsub).trans ?_
  rw [(hcond_W W hWδ).2.1, withDensity_apply _ hzero_meas]
  have h0 : ∀ Z ∈ {Z : ED E d | pJoint Z = 0},
      ENNReal.ofReal ((fiberHausdorffDensity G d pJoint W)⁻¹ * pJoint Z) = 0 := fun Z hZ ↦ by
    simp [Set.mem_ofPred_eq.mp hZ]
  rw [setLIntegral_congr_fun hzero_meas h0]; simp

end SubdivisionsAndCompatibility

end Papers.arxiv_2205_09049
