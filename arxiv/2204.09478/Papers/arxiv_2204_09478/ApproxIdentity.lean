module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. N. N. Namboodiri, "Regularity Of The
   Semi-group Of Regular Probability Measures On Compact Hausdorff Topological Groups",
   arXiv:2204.09478 (v1), https://arxiv.org/abs/2204.09478v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Papers.arxiv_2204_09478.LoNgCriterion

import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.CompactApprox
import PaperLib.RepresentationTheory.Compact.BurnsideBrauer.Embedding
import PaperLib.RepresentationTheory.Compact.ClassFunction
import Mathlib.Topology.Algebra.Group.Neighborhood
import TauCeti.RepresentationTheory.Compact.ApproximateIdentity
import TauCeti.RepresentationTheory.Continuous.Representative

/-!
# Central Trigonometric Approximate Identities and the Sequential Lo–Ng Criterion

This module completes the sequential formulation of Theorem 5.2 (eq. 5.4) in Section 5 of
M. N. N. Namboodiri, *Regularity Of The Semi-group Of Regular Probability Measures On Compact
Hausdorff Topological Groups* (`arXiv:2204.09478v1`), constructing central trigonometric
approximate identities on second-countable compact Hausdorff groups (including compact Lie and
metrizable compact groups), proving the necessity of second-countability, and establishing the
self-contained sequential Lo–Ng criterion with concrete witnesses on `Circle` and
`Equiv.Perm (Fin 3)`.

## Main declarations

* `Papers.arxiv_2204_09478.exists_isCentralTrigApproxId`: monotone exhaustive central
  trigonometric approximate identity containing `trivialIrrepClass G` under
  `[SecondCountableTopology G]`.
* `Papers.arxiv_2204_09478.secondCountableTopology_of_isCentralTrigApproxId` and
  `Papers.arxiv_2204_09478.not_isCentralTrigApproxId_of_not_secondCountableTopology`:
  second-countability necessity for central trigonometric approximate identities.
* `Papers.arxiv_2204_09478.fourierTransform_seq_nonneg_of_isCentralTrigApproxId` and
  `Papers.arxiv_2204_09478.exists_fourierTransform_eq_of_forall_nonneg_trigApproxId`:
  necessity and existence halves of the sequential criterion.
* `Papers.arxiv_2204_09478.exists_seq_loNg_criterion` and
  `Papers.arxiv_2204_09478.exists_seq_loNg_criterion_unique`: self-contained sequential Lo–Ng
  criterion under `[SecondCountableTopology G]`.
* `Papers.arxiv_2204_09478.exists_isCentralTrigApproxId_circle`,
  `Papers.arxiv_2204_09478.exists_seq_loNg_criterion_circle`,
  `Papers.arxiv_2204_09478.exists_isCentralTrigApproxId_permFinThree`, and
  `Papers.arxiv_2204_09478.exists_seq_loNg_criterion_permFinThree`: intended-domain witnesses.

## Source correspondence

* `Regularity.tex`, Section 5, Theorem 5.2, eq. (5.4)
  (`Regularity.tex:736–743`): `exists_isCentralTrigApproxId`,
  `fourierTransform_seq_nonneg_of_isCentralTrigApproxId`,
  `exists_fourierTransform_eq_of_forall_nonneg_trigApproxId`, `exists_seq_loNg_criterion`, and
  `exists_seq_loNg_criterion_unique`.

## Formalization Notes

* Erratum 4 (`README.md#formalization-notes`): Literal Theorem 5.2 (`Regularity.tex:736–743`) omits
  the normalization
  `γ(π₀) = 1` and the approximate-identity condition on `(Sₙ, zₙ)`. Under
  `[SecondCountableTopology G]`, `exists_seq_loNg_criterion` constructs `(S, z)` explicitly and
  proves the repaired equivalence without assuming an approximate identity as an external input.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ComplexOrder ENNReal InnerProductSpace Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2204_09478

section CentralApproxIdentity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma trace_repMatrix_eq_character (π : TauCeti.IrrepClass ℂ G) (g : G) :
    (repMatrix π g).trace =
      ContRepresentation.character (TauCeti.IrrepClass.model π).rep
        (TauCeti.IrrepClass.model π).continuous_rep g := by
  have hdef : repMatrix π g = matrixOfCLM ((TauCeti.IrrepClass.model π).rep g) := by
    ext j k; rw [repMatrix_apply, matrixOfCLM_apply]
  rw [hdef, trace_matrixOfCLM, ContRepresentation.coe_character]; rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma centralTrigKernel_eq_fourierSynthesisMatrix
    (S : ℕ → Finset (TauCeti.IrrepClass ℂ G))
    (z : ℕ → TauCeti.IrrepClass ℂ G → ℂ) (n : ℕ) :
    centralTrigKernel S z n =
      fourierSynthesisMatrix (S n) (fun π ↦ z n π • (1 : Matrix _ _ ℂ)) :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma centralTrigKernel_apply_eq_sum
    (S : ℕ → Finset (TauCeti.IrrepClass ℂ G)) (z : ℕ → TauCeti.IrrepClass ℂ G → ℂ)
    (n : ℕ) (g : G) :
    centralTrigKernel S z n g =
      ∑ σ ∈ S n, z n σ * ((TauCeti.IrrepClass.model σ).dim : ℂ) *
        (repMatrix σ g * (1 : DeltaSemigroup G) σ).trace := by
  rw [centralTrigKernel_eq_fourierSynthesisMatrix, fourierSynthesisMatrix_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Pi.one_apply, mul_one, Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul]; ring

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
private lemma integral_re_eq (μ : Measure G) [IsFiniteMeasure μ] (f : C(G, ℂ)) :
    (∫ g : G, f g ∂μ).re = ∫ g : G, (f g).re ∂μ :=
  (Complex.reCLM.integral_comp_comm
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
private lemma integral_im_eq (μ : Measure G) [IsFiniteMeasure μ] (f : C(G, ℂ)) :
    (∫ g : G, f g ∂μ).im = ∫ g : G, (f g).im ∂μ :=
  (Complex.imCLM.integral_comp_comm
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
private lemma integral_nonneg_of_pointwise (μ : Measure G) [IsFiniteMeasure μ]
    {f : C(G, ℂ)} (hf : ∀ g : G, (f g).im = 0 ∧ 0 ≤ (f g).re) :
    (∫ g : G, f g ∂μ).im = 0 ∧ 0 ≤ (∫ g : G, f g ∂μ).re := by
  rw [integral_im_eq, integral_re_eq,
    show (fun g : G ↦ (f g).im) = fun _ ↦ 0 from funext fun g ↦ (hf g).1, integral_zero]
  exact ⟨rfl, integral_nonneg fun g ↦ (hf g).2⟩

omit [Group G] [IsTopologicalGroup G] [T2Space G] in
private lemma integrable_re (μ : Measure G) [IsFiniteMeasure μ] (f : C(G, ℂ)) :
    Integrable (fun g : G ↦ (f g).re) μ :=
  (Complex.continuous_re.comp f.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [T2Space G] in
private lemma integral_conjAverage_haarProb (f : C(G, ℂ)) :
    ∫ g : G, TauCeti.conjAverage G (𝕜 := ℂ) f g ∂TauCeti.haarProb G =
      ∫ g : G, f g ∂TauCeti.haarProb G := by
  let Φ : C(G, C(G, ℂ)) := ContinuousMap.curry
    ⟨fun p : G × G ↦ f (p.2 * p.1 * p.2⁻¹),
      f.continuous.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)⟩
  let H : C(G, ℂ) →L[ℂ] ℂ := TauCeti.haarAverage G (𝕜 := ℂ) (V := ℂ)
  have hΦ_avg : TauCeti.haarAverage G (𝕜 := ℂ) Φ =
      ContinuousMap.const G (TauCeti.haarAverage G (𝕜 := ℂ) f) := by
    ext h
    let E : C(G, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ h
    change E (TauCeti.haarAverage G (𝕜 := ℂ) Φ) = TauCeti.haarAverage G (𝕜 := ℂ) f
    rw [← E.haarAverage_comp_comm (𝕜 := ℂ) G Φ,
      show (E : C(C(G, ℂ), ℂ)).comp Φ =
        (f.comp (ContinuousMap.mulLeft h)).comp (ContinuousMap.mulRight h⁻¹) from
        ContinuousMap.ext fun g ↦ by simp [E, Φ, mul_assoc],
      TauCeti.haarAverage_comp_mulRight, TauCeti.haarAverage_comp_mulLeft]
  rw [← TauCeti.haarAverage_apply (𝕜 := ℂ) G, ← TauCeti.haarAverage_apply (𝕜 := ℂ) G f,
    show TauCeti.conjAverage G (𝕜 := ℂ) f = (H : C(C(G, ℂ), ℂ)).comp Φ from
      ContinuousMap.ext fun g ↦ by rw [TauCeti.conjAverage_apply_eq_haarAverage]; rfl,
    H.haarAverage_comp_comm G Φ, hΦ_avg, TauCeti.haarAverage_const (𝕜 := ℂ) G]

omit [T2Space G] in
private lemma conjAverage_star (f : C(G, ℂ)) :
    TauCeti.conjAverage G (𝕜 := ℂ) (star f) = star (TauCeti.conjAverage G (𝕜 := ℂ) f) := by
  ext g
  simp only [TauCeti.conjAverage_apply_apply, ContinuousMap.star_apply, RCLike.star_def,
    ← integral_conj]

omit [T2Space G] in
private lemma exists_centralTrigSum_eq_of_isClassFunction_mem_rep
    {K : C(G, ℂ)} (hK_class : TauCeti.IsClassFunction K)
    (hK_rep : K ∈ TauCeti.representativeSubmodule ℂ G) :
    ∃ (Ω : Finset (TauCeti.IrrepClass ℂ G)) (w : TauCeti.IrrepClass ℂ G → ℂ),
      K = ∑ π ∈ Ω, w π • ContRepresentation.character (TauCeti.IrrepClass.model π).rep
        (TauCeti.IrrepClass.model π).continuous_rep := by
  classical
  obtain ⟨Ω, B, hKB⟩ := exists_fourierSynthesisMatrix_eq_of_mem_representativeSubmodule hK_rep
  refine ⟨Ω, fun π ↦ (B π).trace, ?_⟩
  let M : ∀ π : TauCeti.IrrepClass ℂ G,
      Fin (TauCeti.IrrepClass.model π).dim → Fin (TauCeti.IrrepClass.model π).dim →
        C(G, ℂ) := fun π j k ↦
    let m := TauCeti.IrrepClass.model π
    let e := EuclideanSpace.basisFun (Fin m.dim) ℂ
    star (ContRepresentation.matrixCoeff m.rep m.continuous_rep (e k) (e j))
  have hM_eq : ∀ (π : TauCeti.IrrepClass ℂ G) (j k : Fin (TauCeti.IrrepClass.model π).dim)
      (g : G), M π j k g = repMatrix π g j k := fun π j k g ↦ by
    simp only [M, ContinuousMap.star_apply, ContRepresentation.matrixCoeff_apply, repMatrix_apply,
      RCLike.star_def]
    exact inner_conj_symm _ _
  have havg : ∀ (π : TauCeti.IrrepClass ℂ G) (j k : Fin (TauCeti.IrrepClass.model π).dim),
      TauCeti.conjAverage G (𝕜 := ℂ) (M π j k) =
        (((TauCeti.IrrepClass.model π).dim : ℂ)⁻¹ * if j = k then 1 else 0) •
          ContRepresentation.character (TauCeti.IrrepClass.model π).rep
            (TauCeti.IrrepClass.model π).continuous_rep := fun π j k ↦ by
    let m := TauCeti.IrrepClass.model π
    let e := EuclideanSpace.basisFun (Fin m.dim) ℂ
    rw [show M π j k = star (ContRepresentation.matrixCoeff m.rep m.continuous_rep (e k) (e j))
      from rfl, conjAverage_star, ContRepresentation.conjAverage_matrixCoeff m.rep m.continuous_rep
      m.isUnitary m.isIrreducible (e k) (e j), star_smul, star_star, RCLike.star_def, map_mul,
      inner_conj_symm, finrank_euclideanSpace_fin,
      show (starRingEnd ℂ) ((m.dim : ℂ)⁻¹) = (m.dim : ℂ)⁻¹ by simp]
    by_cases hjk : j = k
    · subst hjk; simp [e.orthonormal.1 j]; rfl
    · simp [hjk, e.orthonormal.2 hjk]
  have hsyn : fourierSynthesisMatrix Ω B =
      ∑ π ∈ Ω, ((TauCeti.IrrepClass.model π).dim : ℂ) •
        ∑ j : Fin (TauCeti.IrrepClass.model π).dim,
        ∑ k : Fin (TauCeti.IrrepClass.model π).dim, B π k j • M π j k := by
    ext g
    simp only [fourierSynthesisMatrix_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, hM_eq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hK_class.conjAverage_eq (𝕜 := ℂ), hKB, hsyn, map_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  let m := TauCeti.IrrepClass.model π
  have hd0 : (m.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.dim_pos.ne'
  rw [map_smul, map_sum]; simp_rw [map_sum, map_smul, havg]
  have hsum : (∑ j : Fin m.dim, ∑ k : Fin m.dim, B π k j •
      (((m.dim : ℂ)⁻¹ * if j = k then 1 else 0) •
        ContRepresentation.character m.rep m.continuous_rep)) =
      ((m.dim : ℂ)⁻¹ * (B π).trace) • ContRepresentation.character m.rep m.continuous_rep := by
    have hinner : ∀ j : Fin m.dim,
        (∑ k : Fin m.dim, B π k j • (((m.dim : ℂ)⁻¹ * if j = k then 1 else 0) •
          ContRepresentation.character m.rep m.continuous_rep)) =
        ((m.dim : ℂ)⁻¹ * B π j j) • ContRepresentation.character m.rep m.continuous_rep :=
      fun j ↦ by
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp [smul_smul, mul_comm]
    simp_rw [hinner, ← Finset.sum_smul, ← Finset.mul_sum]; rfl
  rw [hsum, smul_smul, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma centralTrigSum_eq_centralTrigKernel_at_zero
    (Ω S₀ : Finset (TauCeti.IrrepClass ℂ G)) (hΩS : Ω ⊆ S₀)
    (w : TauCeti.IrrepClass ℂ G → ℂ) :
    let _ := Classical.decEq (TauCeti.IrrepClass ℂ G)
    (∑ π ∈ Ω, w π • ContRepresentation.character (TauCeti.IrrepClass.model π).rep
      (TauCeti.IrrepClass.model π).continuous_rep) =
      centralTrigKernel (fun _ ↦ S₀) (fun _ π ↦
        if π ∈ Ω then w π / ((TauCeti.IrrepClass.model π).dim : ℂ) else 0) 0 := by
  let _ := Classical.decEq (TauCeti.IrrepClass ℂ G)
  ext g
  rw [centralTrigKernel_eq_fourierSynthesisMatrix, fourierSynthesisMatrix_apply,
    ContinuousMap.sum_apply]
  symm
  rw [← Finset.sum_subset hΩS (fun _ _ hπ ↦ by simp [hπ])]
  refine Finset.sum_congr rfl fun π hπ ↦ ?_
  have hd0 : ((TauCeti.IrrepClass.model π).dim : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.IrrepClass.model π).dim_pos.ne'
  simp only [hπ, ↓reduceIte, Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul,
    trace_repMatrix_eq_character, ContinuousMap.smul_apply]
  rw [← mul_assoc, mul_div_cancel₀ _ hd0]

omit [T2Space G] in
private lemma exists_centralTrigSum_near_one
    {V : Set G} (hVo : IsOpen V) (h1V : (1 : G) ∈ V)
    (hVconj : ∀ h : G, ∀ g ∈ V, h * g * h⁻¹ ∈ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Finset (TauCeti.IrrepClass ℂ G)) (w : TauCeti.IrrepClass ℂ G → ℂ),
      let K := ∑ π ∈ Ω, w π • ContRepresentation.character (TauCeti.IrrepClass.model π).rep
        (TauCeti.IrrepClass.model π).continuous_rep
      (∀ g : G, (K g).im = 0 ∧ 0 ≤ (K g).re) ∧
      (∫ g : G, K g ∂Measure.haarProbMeasure G = 1) ∧ (∀ g ∉ V, (K g).re ≤ ε) := by
  classical
  have hhaar : TauCeti.haarProb G = Measure.haarProbMeasure G :=
    Measure.eq_haarProbMeasure_of_isMulLeftInvariant (TauCeti.haarProb G)
  obtain ⟨k₀, hk₀⟩ := TauCeti.exists_isMollifier ℂ (hVo.mem_nhds h1V)
  let k : C(G, ℂ) := TauCeti.conjAverage G (𝕜 := ℂ) k₀
  have hk_nonneg : ∀ g : G, (k g).im = 0 ∧ 0 ≤ (k g).re := fun g ↦ by
    let ψ : C(G, ℂ) := ⟨fun h ↦ k₀ (h * g * h⁻¹),
      k₀.continuous.comp ((continuous_id.mul continuous_const).mul continuous_id.inv)⟩
    rw [show k g = ∫ h : G, ψ h ∂TauCeti.haarProb G from
      TauCeti.conjAverage_apply_apply (G := G) (𝕜 := ℂ) k₀ g]
    exact integral_nonneg_of_pointwise (TauCeti.haarProb G) fun h ↦
      ⟨(Complex.nonneg_iff.mp (hk₀.nonneg _)).2.symm, (Complex.nonneg_iff.mp (hk₀.nonneg _)).1⟩
  have hk_int : ∫ g : G, k g ∂Measure.haarProbMeasure G = 1 :=
    hhaar ▸ (integral_conjAverage_haarProb k₀).trans hk₀.integral_eq_one
  have hk_zero : ∀ g ∉ V, k g = 0 := fun g hgV ↦ by
    rw [TauCeti.conjAverage_apply_apply,
      show (fun h : G ↦ k₀ (h * g * h⁻¹)) = fun _ ↦ 0 from funext fun h ↦
        hk₀.eq_zero_of_notMem _ fun hm ↦
          hgV (by simpa [mul_assoc] using hVconj h⁻¹ (h * g * h⁻¹) hm),
      integral_zero]
  let f : C(G, ℂ) := ⟨fun g ↦ (Real.sqrt (k g).re : ℂ),
    Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (Complex.continuous_re.comp k.continuous))⟩
  have hf_sq : ∀ g : G, f g * star (f g) = k g := fun g ↦ by
    rw [show f g * star (f g) = ((Real.sqrt (k g).re * Real.sqrt (k g).re : ℝ) : ℂ) by
      simp [f, RCLike.star_def, Complex.ofReal_mul], Real.mul_self_sqrt (hk_nonneg g).2]
    exact Complex.ext rfl (hk_nonneg g).1.symm
  let η : ℝ := min (1 / 2) (ε / 2)
  let M : ℝ := 2 * ‖f‖ + 1
  let δ : ℝ := min 1 (η / (2 * M))
  have hη : 0 < η := lt_min (by norm_num) (half_pos hε)
  have hM : 0 < M := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨Q, hQ_span, hQf⟩ :=
    (TauCeti.isIrrepSkeleton_model ℂ G).exists_mem_span_character_norm_sub_lt f
      ((TauCeti.isClassFunction_conjAverage k₀).comp (fun z : ℂ ↦ (Real.sqrt z.re : ℂ))) hδ
  let R : C(G, ℂ) := Q * star Q
  have hRk : ‖R - k‖ ≤ η / 2 := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun g ↦ ?_
    have hdiff : R g - k g = (Q g - f g) * star (Q g) + f g * star (Q g - f g) := by
      simp only [R, ContinuousMap.mul_apply, ContinuousMap.star_apply, ← hf_sq g, star_sub]; ring
    have hQg : ‖Q g‖ ≤ ‖f‖ + 1 := by
      have h1 := norm_add_le (Q g - f g) (f g)
      rw [sub_add_cancel] at h1
      exact h1.trans ((add_le_add (((Q - f).norm_coe_le_norm g).trans
        (hQf.le.trans (min_le_left _ _))) (f.norm_coe_le_norm g)).trans_eq (add_comm _ _))
    calc ‖(R - k) g‖ = ‖(Q g - f g) * star (Q g) + f g * star (Q g - f g)‖ := by rw [← hdiff]; rfl
      _ ≤ ‖Q g - f g‖ * ‖star (Q g)‖ + ‖f g‖ * ‖star (Q g - f g)‖ := by
          simpa [norm_mul] using norm_add_le ((Q g - f g) * star (Q g)) (f g * star (Q g - f g))
      _ = ‖Q g - f g‖ * (‖Q g‖ + ‖f g‖) := by rw [norm_star, norm_star]; ring
      _ ≤ δ * M := mul_le_mul (((Q - f).norm_coe_le_norm g).trans hQf.le)
          (by have := f.norm_coe_le_norm g; linarith) (by positivity) hδ.le
      _ ≤ (η / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = η / 2 := by field_simp [hM.ne']
  have hR_nn : ∀ g : G, (R g).im = 0 ∧ 0 ≤ (R g).re := fun g ↦ by
    rw [show R g = (Complex.normSq (Q g) : ℂ) from
      by simpa [R, RCLike.star_def] using Complex.mul_conj (Q g)]
    exact ⟨rfl, Complex.normSq_nonneg _⟩
  let μ := Measure.haarProbMeasure G
  let c : ℝ := ∫ g : G, (R g).re ∂μ
  have hc_ge : (1 / 2 : ℝ) ≤ c := by
    have hmono : ∫ g : G, (k g).re - 1 / 2 ∂μ ≤ c :=
      integral_mono ((integrable_re μ k).sub (integrable_const (1 / 2 : ℝ))) (integrable_re μ R)
        fun g ↦ by
          have hle : |(k g).re - (R g).re| ≤ η / 2 := (Complex.abs_re_le_norm ((k - R) g)).trans
            (((k - R).norm_coe_le_norm g).trans ((norm_sub_rev k R).symm ▸ hRk))
          have hη1 : η / 2 ≤ 1 / 2 := by have := min_le_left (1 / 2 : ℝ) (ε / 2); linarith
          linarith [(abs_le.mp hle).2]
    rw [integral_sub (integrable_re μ k) (integrable_const _), ← integral_re_eq μ k, hk_int,
      Complex.one_re, integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
    linarith
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) hc_ge
  let K : C(G, ℂ) := (c⁻¹ : ℂ) • R
  have hK_class : TauCeti.IsClassFunction K := by
    rw [← TauCeti.characterSpan_def] at hQ_span
    have hQ_cl := TauCeti.mem_classFunctionSubmodule_iff.mp
      (TauCeti.characterSpan_le_classFunctionSubmodule _ hQ_span)
    exact (hQ_cl.mul hQ_cl.star).smul _
  have hK_rep : K ∈ TauCeti.representativeSubmodule ℂ G :=
    (TauCeti.representativeSubmodule ℂ G).smul_mem _ (TauCeti.mul_mem_representativeSubmodule
      (Submodule.span_induction
        (fun _ ⟨_, h⟩ ↦ h ▸ ContRepresentation.character_mem_representativeSubmodule _ _)
        (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
        (fun a _ _ ↦ Submodule.smul_mem _ a) hQ_span)
      (TauCeti.star_mem_representativeSubmodule (Submodule.span_induction
        (fun _ ⟨_, h⟩ ↦ h ▸ ContRepresentation.character_mem_representativeSubmodule _ _)
        (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
        (fun a _ _ ↦ Submodule.smul_mem _ a) hQ_span)))
  obtain ⟨Ω, w, hKw⟩ := exists_centralTrigSum_eq_of_isClassFunction_mem_rep hK_class hK_rep
  have hKg_eq : ∀ g : G, K g = ((c⁻¹ * (R g).re : ℝ) : ℂ) := fun g ↦ by
    simp only [K, ContinuousMap.smul_apply, smul_eq_mul]
    rw [show R g = ((R g).re : ℂ) from Complex.ext rfl (hR_nn g).1]; push_cast; rfl
  refine ⟨Ω, w, fun g ↦ ?_, ?_, fun g hgV ↦ ?_⟩
  · rw [← hKw, hKg_eq g]; exact ⟨rfl, mul_nonneg (inv_nonneg.mpr hc_pos.le) (hR_nn g).2⟩
  · have hR_int : ∫ g : G, R g ∂μ = (c : ℂ) := Complex.ext (integral_re_eq μ R) (by
      rw [integral_im_eq μ R, show (fun g : G ↦ (R g).im) = fun _ ↦ 0 from funext fun g ↦
        (hR_nn g).1, integral_zero, Complex.ofReal_im])
    rw [← hKw, show ∫ g : G, K g ∂μ = (c⁻¹ : ℂ) * ∫ g : G, R g ∂μ from
      by simpa [K] using integral_const_mul (c⁻¹ : ℂ) (R : G → ℂ) (μ := μ), hR_int]
    exact_mod_cast inv_mul_cancel₀ hc_pos.ne'
  · have hle : |(R g).re - (k g).re| ≤ η / 2 :=
      (Complex.abs_re_le_norm ((R - k) g)).trans (((R - k).norm_coe_le_norm g).trans hRk)
    rw [hk_zero g hgV, Complex.zero_re, sub_zero] at hle
    have hηε : η / 2 ≤ ε / 4 := by have := min_le_right (1 / 2 : ℝ) (ε / 2); linarith
    have hcinv : c⁻¹ ≤ 2 := by have := inv_anti₀ (by norm_num) hc_ge; linarith
    rw [← hKw, hKg_eq g, Complex.ofReal_re]
    exact (mul_le_mul hcinv ((abs_le.mp hle).2.trans hηε) (hR_nn g).2 (by norm_num)).trans
      (by linarith)

/-- **Existence of a central trigonometric approximate identity**: every second-countable compact
Hausdorff topological group `G` (including all compact Lie groups and all metrizable compact
Hausdorff groups) admits a central trigonometric approximate identity `(S, z)` such that `S` is
monotone, contains `trivialIrrepClass G` for every `n`, and exhausts `TauCeti.IrrepClass ℂ G`. -/
theorem exists_isCentralTrigApproxId [SecondCountableTopology G] :
    ∃ (S : ℕ → Finset (TauCeti.IrrepClass ℂ G)) (z : ℕ → TauCeti.IrrepClass ℂ G → ℂ),
      IsCentralTrigApproxId G S z ∧ Monotone S ∧ (∀ n, trivialIrrepClass G ∈ S n) ∧
      (⋃ n, (S n : Set (TauCeti.IrrepClass ℂ G))) = Set.univ := by
  classical
  have : Countable (TauCeti.IrrepClass ℂ G) :=
    TauCeti.secondCountableTopology_iff_countable_irrepClass.mp ‹_›
  have : Nonempty (TauCeti.IrrepClass ℂ G) := ⟨trivialIrrepClass G⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (TauCeti.IrrepClass ℂ G)
  obtain ⟨B, hB, -⟩ := IsTopologicalGroup.exists_antitone_basis_nhds_one (G := G)
  have hV_ex : ∀ n : ℕ, ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V ⊆ B n ∧
      ∀ h : G, ∀ g ∈ V, h * g * h⁻¹ ∈ V := fun n ↦ by
    obtain ⟨V, hVo, h1V, _, hVB, hVconj⟩ :=
      Group.exists_open_symm_nhds_one_conj_invariant_subset (K := (⊤ : Subgroup G))
        isCompact_univ (hB.mem n)
    exact ⟨V, hVo, h1V, hVB, fun h g hg ↦ hVconj h trivial g hg⟩
  choose V hVo h1V hVB hVconj using hV_ex
  choose Ω w hK_nn hK_int hK_out using fun n : ℕ ↦
    exists_centralTrigSum_near_one (hVo n) (h1V n) (hVconj n) (ε := 1 / ((n : ℝ) + 1))
      (by positivity)
  let S : ℕ → Finset (TauCeti.IrrepClass ℂ G) := Nat.rec
    (insert (trivialIrrepClass G) (insert (enum 0) (Ω 0)))
    (fun n prev ↦ prev ∪ insert (enum (n + 1)) (Ω (n + 1)))
  let z : ℕ → TauCeti.IrrepClass ℂ G → ℂ := fun n π ↦
    if π ∈ Ω n then w n π / ((TauCeti.IrrepClass.model π).dim : ℂ) else 0
  have hS_triv : ∀ n : ℕ, trivialIrrepClass G ∈ S n := fun n ↦ by
    induction n with
    | zero => exact Finset.mem_insert_self _ _
    | succ _ ih => exact Finset.mem_union_left _ ih
  have hS_enum : ∀ n : ℕ, enum n ∈ S n := fun n ↦ by
    cases n <;> [exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _);
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)]
  have hΩ_sub : ∀ n : ℕ, Ω n ⊆ S n := fun n ↦ by
    cases n <;> [exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _);
      exact (Finset.subset_insert _ _).trans Finset.subset_union_right]
  have hker_eq : ∀ n : ℕ, centralTrigKernel S z n =
      ∑ π ∈ Ω n, w n π • ContRepresentation.character (TauCeti.IrrepClass.model π).rep
        (TauCeti.IrrepClass.model π).continuous_rep := fun n ↦
    (centralTrigSum_eq_centralTrigKernel_at_zero (Ω n) (S n) (hΩ_sub n) (w n)).symm
  refine ⟨S, z, ⟨fun n g ↦ hker_eq n ▸ hK_nn n g, fun n ↦ hker_eq n ▸ hK_int n, fun U hU ↦ ?_⟩,
    monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left, hS_triv, ?_⟩
  · obtain ⟨N, hN⟩ := hB.mem_iff.mp hU
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N M, fun n hn ↦ ?_⟩
    let μ := Measure.haarProbMeasure G
    have hk_nn : ∀ g : G, 0 ≤ (centralTrigKernel S z n g).re := fun g ↦ (hker_eq n ▸ hK_nn n g).2
    have hle1 : ∫ g in Uᶜ, (centralTrigKernel S z n g).re ∂μ ≤
        ∫ g in (V n)ᶜ, (centralTrigKernel S z n g).re ∂μ :=
      setIntegral_mono_set (integrable_re μ _).integrableOn (Eventually.of_forall hk_nn)
        (Eventually.of_forall fun _ hg ↦ Set.compl_subset_compl.mpr
          ((hVB n).trans ((hB.antitone (le_trans (le_max_left _ _) hn)).trans hN)) hg)
    have hle2 : ∫ g in (V n)ᶜ, (centralTrigKernel S z n g).re ∂μ ≤ 1 / ((n : ℝ) + 1) := by
      calc ∫ g in (V n)ᶜ, (centralTrigKernel S z n g).re ∂μ
          ≤ ∫ _ in (V n)ᶜ, (1 / ((n : ℝ) + 1)) ∂μ :=
            setIntegral_mono_on (integrable_re μ _).integrableOn integrableOn_const
              (hVo n).isClosed_compl.measurableSet fun g hg ↦ hker_eq n ▸ hK_out n g hg
        _ = μ.real (V n)ᶜ * (1 / ((n : ℝ) + 1)) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_right
            (by simpa [measureReal_def] using measureReal_mono (μ := μ) (Set.subset_univ (V n)ᶜ))
            (by positivity)
        _ = 1 / ((n : ℝ) + 1) := one_mul _
    have hMn : (M : ℝ) < (n : ℝ) + 1 := by
      have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
      linarith
    have hlt_eps : 1 / ((n : ℝ) + 1) < ε :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
        ((div_lt_iff₀ hε).mp (hM.trans hMn) |>.trans_eq (mul_comm _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg hk_nn)]
    exact lt_of_le_of_lt (hle1.trans hle2) hlt_eps
  · ext π; simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    obtain ⟨n, rfl⟩ := henum π; exact ⟨n, hS_enum n⟩

/-- **Necessity of second-countability for central trigonometric approximate identities**:
if a compact Hausdorff topological group `G` admits a central trigonometric approximate identity
`(S, z)`, then every irreducible representation class in `TauCeti.IrrepClass ℂ G` appears in
`⋃ n, S n`, and hence `G` is second-countable (and metrizable). -/
theorem secondCountableTopology_of_isCentralTrigApproxId
    {S : ℕ → Finset (TauCeti.IrrepClass ℂ G)} {z : ℕ → TauCeti.IrrepClass ℂ G → ℂ}
    (happrox : IsCentralTrigApproxId G S z) :
    SecondCountableTopology G := by
  classical
  have hall : ∀ π : TauCeti.IrrepClass ℂ G, ∃ n : ℕ, π ∈ S n := fun π ↦ by
    by_contra hnot
    push Not at hnot
    let m := TauCeti.IrrepClass.model π
    let d : ℝ := (m.dim : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr m.dim_pos
    let B : DeltaSemigroup G := fun σ ↦
      if hσ : σ = π then hσ ▸ (((m.dim : ℂ)⁻¹) • (1 : Matrix _ _ ℂ)) else 0
    have hBπ : B π = ((m.dim : ℂ)⁻¹) • (1 : Matrix _ _ ℂ) := by simp [B]
    let χinv : C(G, ℂ) := ⟨fun g ↦ fourierSynthesisMatrix {π} B g⁻¹,
      (fourierSynthesisMatrix {π} B).continuous.comp continuous_inv⟩
    have hχ_eq : ∀ g : G, χinv g = (repMatrix π g⁻¹).trace := fun g ↦ by
      have hd0 : (m.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.dim_pos.ne'
      simp only [χinv, ContinuousMap.coe_mk, fourierSynthesisMatrix_apply,
        Finset.sum_singleton, hBπ, Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
    have hχ_bound : ∀ g : G, ‖χinv g‖ ≤ d := fun g ↦ by
      rw [hχ_eq]; simp only [Matrix.trace, Matrix.diag_apply]
      let e := EuclideanSpace.basisFun (Fin m.dim) ℂ
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ ?_).trans
        (by simp [d, m]))
      rw [repMatrix_apply]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [m.isUnitary.norm_map]; simp)
    let U : Set G := {g : G | d / 2 < (χinv g).re}
    have hUo : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp χinv.continuous)
    have h1U : (1 : G) ∈ U := by
      change d / 2 < (χinv 1).re
      rw [show χinv 1 = (d : ℂ) by
        rw [hχ_eq, inv_one, repMatrix_one, Matrix.trace_one, Fintype.card_fin]; rfl,
        Complex.ofReal_re]
      linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (happrox.2.2 U (hUo.mem_nhds h1U)) (1 / 4)
      (by norm_num)
    let μ := Measure.haarProbMeasure G
    let K_re : G → ℝ := fun g ↦ (centralTrigKernel S z N g).re
    have hUc_lt : ∫ g in Uᶜ, K_re g ∂μ < 1 / 4 := by
      have h0 := hN N le_rfl
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun g ↦ (happrox.1 N g).2)] at h0
    have hint_zero : ∫ g : G, χinv g * centralTrigKernel S z N g ∂μ = 0 := by
      simp_rw [centralTrigKernel_apply_eq_sum]
      change ∫ g : G, fourierSynthesisMatrix {π} B g⁻¹ * _ ∂μ = 0
      rw [integral_fourierSynthesisMatrix_inv_mul_trigSum (1 : DeltaSemigroup G) {π} B (S N) (z N),
        Finset.filter_false_of_mem (by simpa using hnot N), Finset.sum_empty]
    have hK_re_i : Integrable K_re μ := integrable_re μ (centralTrigKernel S z N)
    have hpi_re_i : Integrable (fun g : G ↦ (χinv g).re * K_re g) μ :=
      ((Complex.continuous_re.comp χinv.continuous).mul
        (Complex.continuous_re.comp
          (centralTrigKernel S z N).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hprod_re : ∫ g : G, (χinv g).re * K_re g ∂μ = 0 := by
      have hcomm := (integral_re_eq μ (χinv * centralTrigKernel S z N)).symm
      rw [show (fun g : G ↦ ((χinv * centralTrigKernel S z N) g).re) =
        fun g : G ↦ (χinv g).re * K_re g from funext fun g ↦ by
          simp [K_re, Complex.mul_re, (happrox.1 N g).1]] at hcomm
      exact hcomm.trans (by simp [hint_zero])
    have hsplit : (∫ g in U, (χinv g).re * K_re g ∂μ) +
        (∫ g in Uᶜ, (χinv g).re * K_re g ∂μ) = 0 := by
      rw [integral_add_compl hUo.measurableSet hpi_re_i, hprod_re]
    have hU_lb : (d / 2) * ∫ g in U, K_re g ∂μ ≤ ∫ g in U, (χinv g).re * K_re g ∂μ := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hK_re_i.const_mul _).integrableOn hpi_re_i.integrableOn
        hUo.measurableSet fun g hg ↦ mul_le_mul_of_nonneg_right (le_of_lt hg) (happrox.1 N g).2
    have hUc_lb : (-d) * ∫ g in Uᶜ, K_re g ∂μ ≤ ∫ g in Uᶜ, (χinv g).re * K_re g ∂μ := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hK_re_i.const_mul _).integrableOn hpi_re_i.integrableOn
        hUo.measurableSet.compl fun g _ ↦ mul_le_mul_of_nonneg_right
          (abs_le.mp ((Complex.abs_re_le_norm _).trans (hχ_bound g))).1 (happrox.1 N g).2
    have hU_mass : ∫ g in U, K_re g ∂μ = 1 - ∫ g in Uᶜ, K_re g ∂μ := by
      have hsp := integral_add_compl hUo.measurableSet hK_re_i
      rw [← integral_re_eq μ (centralTrigKernel S z N), happrox.2.1 N, Complex.one_re] at hsp
      linarith
    rw [hU_mass] at hU_lb
    have hcontra : 0 < (d / 2) * (1 - ∫ g in Uᶜ, K_re g ∂μ) + (-d) * ∫ g in Uᶜ, K_re g ∂μ := by
      nlinarith
    linarith
  have hsub : (Set.univ : Set (TauCeti.IrrepClass ℂ G)) ⊆
      ⋃ n : ℕ, (S n : Set (TauCeti.IrrepClass ℂ G)) := fun π _ ↦ by
    obtain ⟨n, hn⟩ := hall π; exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hcnt : Countable (↥(Set.univ : Set (TauCeti.IrrepClass ℂ G))) :=
    ((Set.countable_iUnion fun n ↦ (S n).countable_toSet).mono hsub).to_subtype
  have : Countable (TauCeti.IrrepClass ℂ G) := (Equiv.Set.univ _).countable_iff.mp hcnt
  exact TauCeti.secondCountableTopology_iff_countable_irrepClass.mpr inferInstance

/-- A non-second-countable compact Hausdorff topological group admits no central trigonometric
approximate identity. -/
theorem not_isCentralTrigApproxId_of_not_secondCountableTopology
    (hns : ¬ SecondCountableTopology G) (S : ℕ → Finset (TauCeti.IrrepClass ℂ G))
    (z : ℕ → TauCeti.IrrepClass ℂ G → ℂ) :
    ¬ IsCentralTrigApproxId G S z := fun h ↦
  hns (secondCountableTopology_of_isCentralTrigApproxId h)

end CentralApproxIdentity

section SequentialLoNg

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- **Necessity of sequential Lo–Ng positivity**: for every regular probability measure `μ` and
every central trigonometric approximate identity `(S, z)`, the partial Fourier synthesis sums
`h_n(g) = ∑ π ∈ S_n, z^{(n)}_π * d_π * tr(π(g) * μ^(π))` are real and nonnegative everywhere. -/
theorem fourierTransform_seq_nonneg_of_isCentralTrigApproxId
    {S : ℕ → Finset (TauCeti.IrrepClass ℂ G)} {z : ℕ → TauCeti.IrrepClass ℂ G → ℂ}
    (happrox : IsCentralTrigApproxId G S z) (μ : RegularProbabilityMeasure G) (n : ℕ) (g : G) :
    (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
      (repMatrix π g * fourierTransform μ π).trace).im = 0 ∧
    0 ≤ (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
      (repMatrix π g * fourierTransform μ π).trace).re := by
  let B : DeltaSemigroup G := fun π ↦ z n π • (1 : Matrix _ _ ℂ)
  have hsum :
      (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g * fourierTransform μ π).trace) =
      ∑ π ∈ S n, ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g * fourierTransform μ π * B π).trace :=
    Finset.sum_congr rfl fun π _ ↦ by
      simp only [B, Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul]; ring
  rw [hsum, sum_trace_repMatrix_mul_fourierTransform]
  let f : C(G, ℂ) := ⟨fun x ↦ centralTrigKernel S z n (g * x⁻¹),
    (centralTrigKernel S z n).continuous.comp (continuous_const.mul continuous_inv)⟩
  change (∫ x : G, f x ∂μ.toMeasure).im = 0 ∧ 0 ≤ (∫ x : G, f x ∂μ.toMeasure).re
  exact integral_nonneg_of_pointwise μ.toMeasure fun x ↦ happrox.1 n (g * x⁻¹)

/-- **Sequential approximate-identity Lo–Ng Criterion (existence companion)**: if `(S, z)` is a
central trigonometric approximate identity on `G`, `γ (trivialIrrepClass G) = 1`, and all partial
synthesis sums `h_n(g)` are real and nonnegative, then `γ = fourierTransform μ` for some
regular probability measure `μ`. -/
theorem exists_fourierTransform_eq_of_forall_nonneg_trigApproxId
    {S : ℕ → Finset (TauCeti.IrrepClass ℂ G)} {z : ℕ → TauCeti.IrrepClass ℂ G → ℂ}
    (happrox : IsCentralTrigApproxId G S z)
    {γ : DeltaSemigroup G} (hγ₁ : γ (trivialIrrepClass G) = 1)
    (hseq : ∀ (n : ℕ) (g : G),
      (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g * γ π).trace).im = 0 ∧
      0 ≤ (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
        (repMatrix π g * γ π).trace).re) :
    ∃ μ : RegularProbabilityMeasure G, fourierTransform μ = γ :=
  (existsUnique_fourierTransform_eq_of_forall_nonneg_trigApproxId happrox hγ₁ hseq).exists

/-- **Self-contained Sequential Lo–Ng Criterion on second-countable compact Hausdorff groups**
(covering all compact Lie groups and all metrizable compact Hausdorff groups): there exist a
monotone sequence of finite subsets `S : ℕ → Finset (TauCeti.IrrepClass ℂ G)` containing
`trivialIrrepClass G` and scalar weights `z` characterizing the Fourier transforms of regular
probability measures on `G`. -/
theorem exists_seq_loNg_criterion [SecondCountableTopology G] :
    ∃ (S : ℕ → Finset (TauCeti.IrrepClass ℂ G)) (z : ℕ → TauCeti.IrrepClass ℂ G → ℂ),
      Monotone S ∧ (∀ n, trivialIrrepClass G ∈ S n) ∧
      ∀ γ : DeltaSemigroup G,
        (∃ μ : RegularProbabilityMeasure G, fourierTransform μ = γ) ↔
          γ (trivialIrrepClass G) = 1 ∧
          ∀ (n : ℕ) (g : G),
            (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
              (repMatrix π g * γ π).trace).im = 0 ∧
            0 ≤ (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
              (repMatrix π g * γ π).trace).re := by
  obtain ⟨S, z, happrox, hmono, htriv, _⟩ := exists_isCentralTrigApproxId (G := G)
  refine ⟨S, z, hmono, htriv, fun γ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨μ, rfl⟩
    exact ⟨fourierTransform_trivialIrrepClass μ,
      fourierTransform_seq_nonneg_of_isCentralTrigApproxId happrox μ⟩
  · rintro ⟨hγ₁, hseq⟩
    exact exists_fourierTransform_eq_of_forall_nonneg_trigApproxId happrox hγ₁ hseq

/-- **Self-contained Sequential Lo–Ng Criterion (uniqueness form)** on second-countable compact
Hausdorff topological groups. -/
theorem exists_seq_loNg_criterion_unique [SecondCountableTopology G] :
    ∃ (S : ℕ → Finset (TauCeti.IrrepClass ℂ G)) (z : ℕ → TauCeti.IrrepClass ℂ G → ℂ),
      Monotone S ∧ (∀ n, trivialIrrepClass G ∈ S n) ∧
      ∀ γ : DeltaSemigroup G,
        (∃! μ : RegularProbabilityMeasure G, fourierTransform μ = γ) ↔
          γ (trivialIrrepClass G) = 1 ∧
          ∀ (n : ℕ) (g : G),
            (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
              (repMatrix π g * γ π).trace).im = 0 ∧
            0 ≤ (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
              (repMatrix π g * γ π).trace).re := by
  obtain ⟨S, z, happrox, hmono, htriv, _⟩ := exists_isCentralTrigApproxId (G := G)
  refine ⟨S, z, hmono, htriv, fun γ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨μ, hμ, _⟩
    subst hμ
    exact ⟨fourierTransform_trivialIrrepClass μ,
      fourierTransform_seq_nonneg_of_isCentralTrigApproxId happrox μ⟩
  · rintro ⟨hγ₁, hseq⟩
    exact existsUnique_fourierTransform_eq_of_forall_nonneg_trigApproxId happrox hγ₁ hseq

end SequentialLoNg

section Witnesses

/-- Borel measurable space on `Circle` for compact-Lie witness instantiation. -/
noncomputable local instance instMeasurableSpaceCircleApprox : MeasurableSpace Circle :=
  borel Circle

/-- Borel space witness on `Circle`. -/
local instance instBorelSpaceCircleApprox : BorelSpace Circle := ⟨rfl⟩

/-- **Connected compact Lie group witness**: the unit circle `Circle` admits a central
trigonometric approximate identity. -/
theorem exists_isCentralTrigApproxId_circle :
    ∃ (S : ℕ → Finset (TauCeti.IrrepClass ℂ Circle))
      (z : ℕ → TauCeti.IrrepClass ℂ Circle → ℂ),
      IsCentralTrigApproxId Circle S z ∧ Monotone S ∧
      (∀ n, trivialIrrepClass Circle ∈ S n) ∧
      (⋃ n, (S n : Set (TauCeti.IrrepClass ℂ Circle))) = Set.univ :=
  exists_isCentralTrigApproxId

/-- **Connected compact Lie group witness**: the unit circle `Circle` satisfies the
self-contained sequential Lo–Ng criterion. -/
theorem exists_seq_loNg_criterion_circle :
    ∃ (S : ℕ → Finset (TauCeti.IrrepClass ℂ Circle))
      (z : ℕ → TauCeti.IrrepClass ℂ Circle → ℂ),
      Monotone S ∧ (∀ n, trivialIrrepClass Circle ∈ S n) ∧
      ∀ γ : DeltaSemigroup Circle,
        (∃ μ : RegularProbabilityMeasure Circle, fourierTransform μ = γ) ↔
          γ (trivialIrrepClass Circle) = 1 ∧
          ∀ (n : ℕ) (g : Circle),
            (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
              (repMatrix π g * γ π).trace).im = 0 ∧
            0 ≤ (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
              (repMatrix π g * γ π).trace).re :=
  exists_seq_loNg_criterion

/-- Discrete topology on `Equiv.Perm (Fin 3)` for non-abelian compact-group witnesses. -/
local instance instTopologicalSpacePermFinThreeApprox :
    TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥

/-- Discrete-topology witness on `Equiv.Perm (Fin 3)`. -/
local instance instDiscreteTopologyPermFinThreeApprox :
    DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- Borel measurable space on `Equiv.Perm (Fin 3)`. -/
local instance instMeasurableSpacePermFinThreeApprox :
    MeasurableSpace (Equiv.Perm (Fin 3)) := borel (Equiv.Perm (Fin 3))

/-- Borel space witness on `Equiv.Perm (Fin 3)`. -/
local instance instBorelSpacePermFinThreeApprox :
    BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- **Non-abelian compact group witness**: `Equiv.Perm (Fin 3)` admits a central trigonometric
approximate identity. -/
theorem exists_isCentralTrigApproxId_permFinThree :
    ∃ (S : ℕ → Finset (TauCeti.IrrepClass ℂ (Equiv.Perm (Fin 3))))
      (z : ℕ → TauCeti.IrrepClass ℂ (Equiv.Perm (Fin 3)) → ℂ),
      IsCentralTrigApproxId (Equiv.Perm (Fin 3)) S z ∧ Monotone S ∧
      (∀ n, trivialIrrepClass (Equiv.Perm (Fin 3)) ∈ S n) ∧
      (⋃ n, (S n : Set (TauCeti.IrrepClass ℂ (Equiv.Perm (Fin 3))))) = Set.univ :=
  exists_isCentralTrigApproxId

/-- **Non-abelian compact group witness**: `Equiv.Perm (Fin 3)` satisfies the self-contained
sequential Lo–Ng criterion. -/
theorem exists_seq_loNg_criterion_permFinThree :
    ∃ (S : ℕ → Finset (TauCeti.IrrepClass ℂ (Equiv.Perm (Fin 3))))
      (z : ℕ → TauCeti.IrrepClass ℂ (Equiv.Perm (Fin 3)) → ℂ),
      Monotone S ∧ (∀ n, trivialIrrepClass (Equiv.Perm (Fin 3)) ∈ S n) ∧
      ∀ γ : DeltaSemigroup (Equiv.Perm (Fin 3)),
        (∃ μ : RegularProbabilityMeasure (Equiv.Perm (Fin 3)), fourierTransform μ = γ) ↔
          γ (trivialIrrepClass (Equiv.Perm (Fin 3))) = 1 ∧
          ∀ (n : ℕ) (g : Equiv.Perm (Fin 3)),
            (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
              (repMatrix π g * γ π).trace).im = 0 ∧
            0 ≤ (∑ π ∈ S n, z n π * ((TauCeti.IrrepClass.model π).dim : ℂ) *
              (repMatrix π g * γ π).trace).re :=
  exists_seq_loNg_criterion

end Witnesses

end Papers.arxiv_2204_09478
