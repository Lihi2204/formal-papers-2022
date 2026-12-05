module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Dai, "A Remark on the Rigidity of
   Delaunay Triangulated Plane", arXiv:2208.04304 (v1), https://arxiv.org/abs/2208.04304. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04304.EuclideanPreliminaries
public import Papers.arxiv_2208_04304.LiouvilleParabolic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Bounded Conformal Factor Implies Rigidity for Delaunay Triangulated Planes

This module formalizes, in Lean with standard axioms, small-norm conformal perturbation stability
of uniformly nondegenerate and uniformly Delaunay piecewise-linear metrics, the finite-subset
maximum and minimum principles for flat Delaunay PL metrics, and the rigidity theorem showing that
any bounded discrete conformal factor between a uniformly nondegenerate, uniformly Delaunay planar
geodesic homeomorphism and a Delaunay planar geodesic embedding is constant, for Song Dai,
*A Remark on the Rigidity of Delaunay Triangulated Plane*
(`Delaunay.tex`, `arXiv:2208.04304v1`).

## Main declarations

- Small-norm perturbation stability (`namespace Papers.«arxiv-2208.04304»`):
  `exists_uniformlyDelaunay_of_norm_lt`.
- Finite-subset flat-Delaunay maximum and minimum principles:
  `plMetric_compact_max_principle_boundary`, `plMetric_compact_le_of_notMem`,
  `plMetric_compact_ge_of_notMem`, `plMetric_compact_max_principle`.
- Rigidity under bounded conformal factor or bounded oscillation:
  `constant_of_bounded_conformal_factor`, `exists_const_of_bounded_conformal_factor`,
  `constant_of_oscillation_bounded`.

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 3, lines 205--209 (`\label{mpg}`): `plMetric_compact_max_principle_boundary`,
  `plMetric_compact_le_of_notMem`, `plMetric_compact_ge_of_notMem`,
  `plMetric_compact_max_principle`.
- Section 4, lines 233--240 (`\label{bounded to rigid}`):
  `exists_uniformlyDelaunay_of_norm_lt`, `constant_of_bounded_conformal_factor`,
  `exists_const_of_bounded_conformal_factor`, `constant_of_oscillation_bounded`.
-/

@[expose] public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex Filter MeasureTheory
open scoped BoundedContinuousFunction NNReal Real Topology

/-! ### 1. Small-Norm Perturbation Stability of Uniform Nondegeneracy and Uniform Delaunay -/

section PerturbationStability

private noncomputable def normEdge0 (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := Real.exp (p.2.1 / 2)
private noncomputable def normEdge1 (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := Real.exp (p.2.2 / 2) * p.1.1
private noncomputable def normEdge2 (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Real.exp ((p.2.1 + p.2.2) / 2) * p.1.2

private noncomputable def normAng0 (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Real.arccos ((normEdge0 p ^ 2 + normEdge1 p ^ 2 - normEdge2 p ^ 2) /
    (2 * normEdge0 p * normEdge1 p))

private noncomputable def normAng1 (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Real.arccos ((normEdge0 p ^ 2 + normEdge2 p ^ 2 - normEdge1 p ^ 2) /
    (2 * normEdge0 p * normEdge2 p))

private noncomputable def normAng2 (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Real.arccos ((normEdge1 p ^ 2 + normEdge2 p ^ 2 - normEdge0 p ^ 2) /
    (2 * normEdge1 p * normEdge2 p))

private lemma continuousOn_normEdges_and_angles :
    let U₀ : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | 0 < p.1.1 ∧ 0 < p.1.2}
    ContinuousOn normEdge0 U₀ ∧ ContinuousOn normEdge1 U₀ ∧ ContinuousOn normEdge2 U₀ ∧
      ContinuousOn normAng0 U₀ ∧ ContinuousOn normAng1 U₀ ∧ ContinuousOn normAng2 U₀ := by
  intro U₀
  have h11 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.1) :=
    continuous_fst.comp continuous_fst
  have h12 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2) :=
    continuous_snd.comp continuous_fst
  have h21 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have h22 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  have hc0 : Continuous normEdge0 := Real.continuous_exp.comp (h21.div_const 2)
  have hc1 : Continuous normEdge1 := (Real.continuous_exp.comp (h22.div_const 2)).mul h11
  have hc2 : Continuous normEdge2 :=
    (Real.continuous_exp.comp ((h21.add h22).div_const 2)).mul h12
  have hp0 : ∀ p ∈ U₀, 0 < normEdge0 p := fun _ _ ↦ Real.exp_pos _
  have hp1 : ∀ p ∈ U₀, 0 < normEdge1 p := fun p hp ↦ mul_pos (Real.exp_pos _) hp.1
  have hp2 : ∀ p ∈ U₀, 0 < normEdge2 p := fun p hp ↦ mul_pos (Real.exp_pos _) hp.2
  refine ⟨hc0.continuousOn, hc1.continuousOn, hc2.continuousOn, ?_, ?_, ?_⟩
  · refine Real.continuous_arccos.comp_continuousOn ?_
    exact (((hc0.pow 2).add (hc1.pow 2)).sub (hc2.pow 2)).continuousOn.div
      ((continuous_const.mul hc0).mul hc1).continuousOn
      fun p hp ↦ (mul_pos (mul_pos two_pos (hp0 p hp)) (hp1 p hp)).ne'
  · refine Real.continuous_arccos.comp_continuousOn ?_
    exact (((hc0.pow 2).add (hc2.pow 2)).sub (hc1.pow 2)).continuousOn.div
      ((continuous_const.mul hc0).mul hc2).continuousOn
      fun p hp ↦ (mul_pos (mul_pos two_pos (hp0 p hp)) (hp2 p hp)).ne'
  · refine Real.continuous_arccos.comp_continuousOn ?_
    exact (((hc1.pow 2).add (hc2.pow 2)).sub (hc0.pow 2)).continuousOn.div
      ((continuous_const.mul hc1).mul hc2).continuousOn
      fun p hp ↦ (mul_pos (mul_pos two_pos (hp1 p hp)) (hp2 p hp)).ne'

private lemma normEdge_conformalScale {V : Type*} {l : V → V → ℝ}
    {i j k : V} (hij : 0 < l i j) (w : V → ℝ) :
    let p : (ℝ × ℝ) × (ℝ × ℝ) := ((l i k / l i j, l j k / l i j), (w j - w i, w k - w i))
    let s : ℝ := Real.exp (w i) * l i j
    conformalScale w l i j = s * normEdge0 p ∧
      conformalScale w l i k = s * normEdge1 p ∧
      conformalScale w l j k = s * normEdge2 p := by
  intro p s
  have hij_ne : l i j ≠ 0 := hij.ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [conformalScale_apply, normEdge0, s, p]
    rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
  · calc conformalScale w l i k
        = Real.exp ((w i + w k) / 2) * l i k := conformalScale_apply _ _ _ _
      _ = (Real.exp (w i) * Real.exp ((w k - w i) / 2)) * (l i j * (l i k / l i j)) := by
          rw [← Real.exp_add, mul_div_cancel₀ _ hij_ne]; congr 2; ring
      _ = s * normEdge1 p := by dsimp only [s, normEdge1, p]; ring
  · calc conformalScale w l j k
        = Real.exp ((w j + w k) / 2) * l j k := conformalScale_apply _ _ _ _
      _ = (Real.exp (w i) * Real.exp (((w j - w i) + (w k - w i)) / 2)) *
            (l i j * (l j k / l i j)) := by
          rw [← Real.exp_add, mul_div_cancel₀ _ hij_ne]; congr 2; ring
      _ = s * normEdge2 p := by dsimp only [s, normEdge2, p]; ring

private lemma triAngle_conformalScale_eq_normAng {V : Type*} {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i j k : V} (hij : 0 < l i j) (w : V → ℝ) :
    let p : (ℝ × ℝ) × (ℝ × ℝ) := ((l i k / l i j, l j k / l i j), (w j - w i, w k - w i))
    triAngle (conformalScale w l) i j k = normAng0 p ∧
      triAngle (conformalScale w l) j k i = normAng1 p ∧
      triAngle (conformalScale w l) k i j = normAng2 p := by
  intro p
  obtain ⟨h0, h1, h2⟩ := normEdge_conformalScale hij w
  dsimp only [p] at h0 h1 h2 ⊢
  have hsym := conformalScale_symm hl_symm w
  refine ⟨?_, ?_, ?_⟩
  · rw [triAngle_def, normAng0, triCosAngle_def, h0, h1, h2]
    congr 1; field_simp
  · rw [triAngle_def, normAng1, triCosAngle_def, ← hsym i j, ← hsym i k, h0, h1, h2]
    congr 1; field_simp; ring
  · rw [triAngle_def, normAng2, triCosAngle_def, ← hsym i k, ← hsym j k, h0, h1, h2]
    congr 1; field_simp

/-- Small-norm conformal perturbation stability: for any `ε`-uniformly nondegenerate and
`δ₁`-uniformly Delaunay PL metric `l` on `T`, there exists `δ₀ > 0` such that whenever
`∀ v : V, |w v| ≤ 2 * δ₀`, the conformally scaled edge-length function `conformalScale w l` is a
PL metric on `T` that is `(ε / 2)`-uniformly nondegenerate and `(δ₁ / 2)`-uniformly Delaunay. -/
theorem exists_uniformlyDelaunay_of_norm_lt {V : Type*} {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl : IsPLMetric T l) {ε δ₁ : ℝ}
    (hnd : IsUniformlyNondegenerate T l ε) (hudel : IsUniformlyDelaunay T l δ₁) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ w : V → ℝ, (∀ v : V, |w v| ≤ 2 * δ₀) →
      IsPLMetric T (conformalScale w l) ∧
      IsUniformlyNondegenerate T (conformalScale w l) (ε / 2) ∧
      IsUniformlyDelaunay T (conformalScale w l) (δ₁ / 2) := by
  by_cases htri_ex : ∃ i j k : V, IsTriangle T i j k
  · obtain ⟨i₀, j₀, k₀, htri₀⟩ := htri_ex
    have hε : 0 < ε := hnd.1
    have hδ : 0 < δ₁ := hudel.1
    have hε_le : ε ≤ Real.pi / 3 := by
      have hsum := triAngle_sum_eq_pi hl htri₀
      linarith [hnd.2 i₀ j₀ k₀ htri₀, hnd.2 j₀ k₀ i₀ htri₀.rot, hnd.2 k₀ i₀ j₀ htri₀.rot']
    have hsin_pos : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi hε (by linarith [Real.pi_pos])
    let s : ℝ := Real.sin ε
    let B : Set (ℝ × ℝ) := Set.Icc s s⁻¹ ×ˢ Set.Icc s s⁻¹
    have hB_cpct : IsCompact B := isCompact_Icc.prod isCompact_Icc
    have hB_closed : IsClosed B := isClosed_Icc.prod isClosed_Icc
    let U₀ : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | 0 < p.1.1 ∧ 0 < p.1.2}
    have hU₀_open : IsOpen U₀ :=
      (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
        (isOpen_lt continuous_const (continuous_snd.comp continuous_fst))
    obtain ⟨hc0, hc1, hc2, hca0, hca1, hca2⟩ := continuousOn_normEdges_and_angles
    have hzero_in : ∀ q ∈ B, (q, (0, 0)) ∈ U₀ := fun q hq ↦
      ⟨lt_of_lt_of_le hsin_pos hq.1.1, lt_of_lt_of_le hsin_pos hq.2.1⟩
    have hcont_zero : ContinuousOn (fun q : ℝ × ℝ ↦ (q, ((0 : ℝ), (0 : ℝ)))) B :=
      continuousOn_id.prodMk continuousOn_const
    have ha0_B : ContinuousOn (fun q : ℝ × ℝ ↦ normAng0 (q, (0, 0))) B :=
      hca0.comp hcont_zero hzero_in
    have ha1_B : ContinuousOn (fun q : ℝ × ℝ ↦ normAng1 (q, (0, 0))) B :=
      hca1.comp hcont_zero hzero_in
    have ha2_B : ContinuousOn (fun q : ℝ × ℝ ↦ normAng2 (q, (0, 0))) B :=
      hca2.comp hcont_zero hzero_in
    let K_tri : Set (ℝ × ℝ) :=
      {q ∈ B | 1 ≤ q.1 + q.2 ∧ q.1 ≤ 1 + q.2 ∧ q.2 ≤ 1 + q.1 ∧
        ε ≤ normAng0 (q, (0, 0)) ∧ ε ≤ normAng1 (q, (0, 0)) ∧ ε ≤ normAng2 (q, (0, 0))}
    have hK_tri_closed : IsClosed K_tri := by
      have h1 : IsClosed (B ∩ {q : ℝ × ℝ | 1 ≤ q.1 + q.2}) :=
        hB_closed.inter (isClosed_le continuous_const (continuous_fst.add continuous_snd))
      have h2 : IsClosed (B ∩ {q : ℝ × ℝ | q.1 ≤ 1 + q.2}) :=
        hB_closed.inter (isClosed_le continuous_fst (continuous_const.add continuous_snd))
      have h3 : IsClosed (B ∩ {q : ℝ × ℝ | q.2 ≤ 1 + q.1}) :=
        hB_closed.inter (isClosed_le continuous_snd (continuous_const.add continuous_fst))
      have h4 : IsClosed (B ∩ {q : ℝ × ℝ | ε ≤ normAng0 (q, (0, 0))}) :=
        ha0_B.preimage_isClosed_of_isClosed hB_closed isClosed_Ici
      have h5 : IsClosed (B ∩ {q : ℝ × ℝ | ε ≤ normAng1 (q, (0, 0))}) :=
        ha1_B.preimage_isClosed_of_isClosed hB_closed isClosed_Ici
      have h6 : IsClosed (B ∩ {q : ℝ × ℝ | ε ≤ normAng2 (q, (0, 0))}) :=
        ha2_B.preimage_isClosed_of_isClosed hB_closed isClosed_Ici
      have heq : K_tri = (B ∩ {q | 1 ≤ q.1 + q.2}) ∩ (B ∩ {q | q.1 ≤ 1 + q.2}) ∩
          (B ∩ {q | q.2 ≤ 1 + q.1}) ∩ (B ∩ {q | ε ≤ normAng0 (q, (0, 0))}) ∩
          (B ∩ {q | ε ≤ normAng1 (q, (0, 0))}) ∩ (B ∩ {q | ε ≤ normAng2 (q, (0, 0))}) := by
        ext q; simp only [K_tri, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [heq]
      exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6
    have hK_tri_cpct : IsCompact K_tri := hB_cpct.of_isClosed_subset hK_tri_closed fun _ h ↦ h.1
    let K : Set ((ℝ × ℝ) × (ℝ × ℝ)) := K_tri ×ˢ {((0 : ℝ), (0 : ℝ))}
    have hK_cpct : IsCompact K := hK_tri_cpct.prod isCompact_singleton
    let proj0 : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) := fun p ↦ (p.1, (0, 0))
    have hproj0_in : Set.MapsTo proj0 U₀ U₀ := fun _ hp ↦ hp
    have hproj0_cont : Continuous proj0 := continuous_fst.prodMk continuous_const
    have hca0_0 : ContinuousOn (fun p ↦ normAng0 (proj0 p)) U₀ :=
      hca0.comp hproj0_cont.continuousOn hproj0_in
    have hca1_0 : ContinuousOn (fun p ↦ normAng1 (proj0 p)) U₀ :=
      hca1.comp hproj0_cont.continuousOn hproj0_in
    have hca2_0 : ContinuousOn (fun p ↦ normAng2 (proj0 p)) U₀ :=
      hca2.comp hproj0_cont.continuousOn hproj0_in
    let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      {p ∈ U₀ | normEdge0 p < normEdge1 p + normEdge2 p ∧
        normEdge1 p < normEdge0 p + normEdge2 p ∧
        normEdge2 p < normEdge0 p + normEdge1 p ∧
        ε / 2 < normAng0 p ∧ ε / 2 < normAng1 p ∧ ε / 2 < normAng2 p ∧
        |normAng0 p - normAng0 (proj0 p)| < δ₁ / 4 ∧
        |normAng1 p - normAng1 (proj0 p)| < δ₁ / 4 ∧
        |normAng2 p - normAng2 (proj0 p)| < δ₁ / 4}
    have hopen_lt {f g : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ} (hf : ContinuousOn f U₀)
        (hg : ContinuousOn g U₀) : IsOpen (U₀ ∩ {p | f p < g p}) := by
      have hsub := (hg.sub hf).isOpen_inter_preimage hU₀_open (isOpen_Ioi (a := (0 : ℝ)))
      convert hsub using 1; ext p; simp [sub_pos]
    have hU_open : IsOpen U := by
      have ho1 := hopen_lt hc0 (hc1.add hc2)
      have ho2 := hopen_lt hc1 (hc0.add hc2)
      have ho3 := hopen_lt hc2 (hc0.add hc1)
      have ho4 := hopen_lt (continuousOn_const (c := ε / 2)) hca0
      have ho5 := hopen_lt (continuousOn_const (c := ε / 2)) hca1
      have ho6 := hopen_lt (continuousOn_const (c := ε / 2)) hca2
      have ho7 := hopen_lt (hca0.sub hca0_0).abs (continuousOn_const (c := δ₁ / 4))
      have ho8 := hopen_lt (hca1.sub hca1_0).abs (continuousOn_const (c := δ₁ / 4))
      have ho9 := hopen_lt (hca2.sub hca2_0).abs (continuousOn_const (c := δ₁ / 4))
      have heq : U = (U₀ ∩ {p | normEdge0 p < normEdge1 p + normEdge2 p}) ∩
          (U₀ ∩ {p | normEdge1 p < normEdge0 p + normEdge2 p}) ∩
          (U₀ ∩ {p | normEdge2 p < normEdge0 p + normEdge1 p}) ∩
          (U₀ ∩ {p | ε / 2 < normAng0 p}) ∩ (U₀ ∩ {p | ε / 2 < normAng1 p}) ∩
          (U₀ ∩ {p | ε / 2 < normAng2 p}) ∩
          (U₀ ∩ {p | |normAng0 p - normAng0 (proj0 p)| < δ₁ / 4}) ∩
          (U₀ ∩ {p | |normAng1 p - normAng1 (proj0 p)| < δ₁ / 4}) ∩
          (U₀ ∩ {p | |normAng2 p - normAng2 (proj0 p)| < δ₁ / 4}) := by
        ext p; simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [heq]
      exact (((((((ho1.inter ho2).inter ho3).inter ho4).inter ho5).inter ho6).inter ho7).inter
        ho8).inter ho9
    have hKU : K ⊆ U := by
      rintro ⟨q, z⟩ ⟨hq, hz⟩
      rw [Set.mem_singleton_iff] at hz; subst hz
      obtain ⟨hq_B, hq1, hq2, hq3, ha0_ge, ha1_ge, ha2_ge⟩ := hq
      have hq_pos : 0 < q.1 ∧ 0 < q.2 := hzero_in q hq_B
      have h12 : 1 < q.1 + q.2 := hq1.lt_of_ne fun h ↦ by
        have harg : (normEdge0 (q, (0, 0)) ^ 2 + normEdge1 (q, (0, 0)) ^ 2 -
            normEdge2 (q, (0, 0)) ^ 2) /
            (2 * normEdge0 (q, (0, 0)) * normEdge1 (q, (0, 0))) = 1 := by
          simp only [normEdge0, normEdge1, normEdge2, zero_div, add_zero, Real.exp_zero, one_mul]
          exact (div_eq_one_iff_eq (by linarith [hq_pos.1])).mpr (by dsimp at h; nlinarith)
        dsimp only at ha0_ge; rw [normAng0, harg, Real.arccos_one] at ha0_ge; linarith
      have h13 : q.1 < 1 + q.2 := hq2.lt_of_ne fun h ↦ by
        have harg : (normEdge0 (q, (0, 0)) ^ 2 + normEdge1 (q, (0, 0)) ^ 2 -
            normEdge2 (q, (0, 0)) ^ 2) /
            (2 * normEdge0 (q, (0, 0)) * normEdge1 (q, (0, 0))) = 1 := by
          simp only [normEdge0, normEdge1, normEdge2, zero_div, add_zero, Real.exp_zero, one_mul]
          exact (div_eq_one_iff_eq (by linarith [hq_pos.1])).mpr (by dsimp at h; nlinarith)
        dsimp only at ha0_ge; rw [normAng0, harg, Real.arccos_one] at ha0_ge; linarith
      have h23 : q.2 < 1 + q.1 := hq3.lt_of_ne fun h ↦ by
        have harg : (normEdge0 (q, (0, 0)) ^ 2 + normEdge2 (q, (0, 0)) ^ 2 -
            normEdge1 (q, (0, 0)) ^ 2) /
            (2 * normEdge0 (q, (0, 0)) * normEdge2 (q, (0, 0))) = 1 := by
          simp only [normEdge0, normEdge1, normEdge2, zero_div, add_zero, Real.exp_zero, one_mul]
          exact (div_eq_one_iff_eq (by linarith [hq_pos.2])).mpr (by dsimp at h; nlinarith)
        dsimp only at ha1_ge; rw [normAng1, harg, Real.arccos_one] at ha1_ge; linarith
      refine ⟨hq_pos, by simpa [normEdge0, normEdge1, normEdge2] using h12,
        by simpa [normEdge0, normEdge1, normEdge2] using h13,
        by simpa [normEdge0, normEdge1, normEdge2] using h23,
        by simp [normAng0, normEdge0, normEdge1, normEdge2] at ha0_ge ⊢; linarith,
        by simp [normAng1, normEdge0, normEdge1, normEdge2] at ha1_ge ⊢; linarith,
        by simp [normAng2, normEdge0, normEdge1, normEdge2] at ha2_ge ⊢; linarith,
        by dsimp only [proj0]; rw [sub_self, abs_zero]; positivity,
        by dsimp only [proj0]; rw [sub_self, abs_zero]; positivity,
        by dsimp only [proj0]; rw [sub_self, abs_zero]; positivity⟩
    obtain ⟨r, hr_pos, hthick⟩ := hK_cpct.exists_thickening_subset_open hU_open hKU
    refine ⟨r / 8, by positivity, fun w hw ↦ ?_⟩
    have htri_in {i j k : V} (htri : IsTriangle T i j k) :
        ((l i k / l i j, l j k / l i j), (w j - w i, w k - w i)) ∈ U := by
      let q : ℝ × ℝ := (l i k / l i j, l j k / l i j)
      have hq_mem : q ∈ K_tri := by
        have hij := hl.pos_12 htri
        have hrat1 := sin_le_div_and_div_le_inv_sin_of_angles_ge hl htri.swap_23 hε
          (by rw [← triAngle_swap (hl.symm j k)]; exact hnd.2 _ _ _ htri)
          (by rw [← triAngle_swap (hl.symm i j)]; exact hnd.2 _ _ _ htri.rot')
          (by rw [← triAngle_swap (hl.symm k i)]; exact hnd.2 _ _ _ htri.rot)
        have hrat2 := sin_le_div_and_div_le_inv_sin_of_angles_ge hl htri.rot hε
          (hnd.2 _ _ _ htri.rot) (hnd.2 _ _ _ htri.rot') (hnd.2 _ _ _ htri)
        rw [hl.symm j i] at hrat2
        have htri_ang := triAngle_conformalScale_eq_normAng (k := k) hl.symm hij (0 : V → ℝ)
        simp only [conformalScale_zero, Pi.zero_apply, sub_zero] at htri_ang
        refine ⟨⟨hrat1, hrat2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [q]; rw [← add_div, le_div_iff₀ hij, one_mul]
          have h := hl.triangle_ineq htri.rot'; rw [hl.symm k i, hl.symm k j] at h; exact h.le
        · dsimp only [q]; rw [div_le_iff₀ hij, add_mul, one_mul, div_mul_cancel₀ _ hij.ne']
          have h := hl.triangle_ineq htri.rot
          rw [hl.symm k i, hl.symm j i, add_comm] at h; exact h.le
        · dsimp only [q]; rw [div_le_iff₀ hij, add_mul, one_mul, div_mul_cancel₀ _ hij.ne']
          exact (hl.triangle_ineq htri).le
        · rw [← htri_ang.1]; exact hnd.2 _ _ _ htri
        · rw [← htri_ang.2.1]; exact hnd.2 _ _ _ htri.rot
        · rw [← htri_ang.2.2]; exact hnd.2 _ _ _ htri.rot'
      refine hthick (Metric.mem_thickening_iff.mpr ⟨(q, (0, 0)), ⟨hq_mem, rfl⟩, ?_⟩)
      have h1 : |w j - w i| ≤ r / 2 := (abs_sub (w j) (w i)).trans (by linarith [hw j, hw i])
      have h2 : |w k - w i| ≤ r / 2 := (abs_sub (w k) (w i)).trans (by linarith [hw k, hw i])
      rw [Prod.dist_eq, dist_self, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt hr_pos (max_lt (by linarith) (by linarith))
    have hpl : IsPLMetric T (conformalScale w l) := by
      refine ⟨conformalScale_symm hl.symm w, fun a b hab ↦
        conformalScale_pos_iff.mpr (hl.pos_of_adj hab), fun i j k htri ↦ ?_⟩
      obtain ⟨h0, h1, h2⟩ := normEdge_conformalScale (hl.pos_12 htri) w
      have hs : 0 < Real.exp (w i) * l i j := mul_pos (Real.exp_pos _) (hl.pos_12 htri)
      rw [h0, h1, h2, ← mul_add]
      exact mul_lt_mul_of_pos_left (htri_in htri).2.2.2.1 hs
    refine ⟨hpl, ⟨by linarith, fun i j k htri ↦ ?_⟩, ⟨by linarith, fun i j k₁ k₂ hne h1 h2 ↦ ?_⟩⟩
    · have ha := (triAngle_conformalScale_eq_normAng (k := k) hl.symm (hl.pos_12 htri) w).1
      rw [ha]; exact (htri_in htri).2.2.2.2.1.le
    · have ha1 := (triAngle_conformalScale_eq_normAng (k := j) hl.symm (hl.pos_12 h1.rot') w).1
      have ha2 := (triAngle_conformalScale_eq_normAng (k := j) hl.symm (hl.pos_12 h2.rot') w).1
      have h0_1 := (triAngle_conformalScale_eq_normAng (k := j) hl.symm (hl.pos_12 h1.rot') 0).1
      have h0_2 := (triAngle_conformalScale_eq_normAng (k := j) hl.symm (hl.pos_12 h2.rot') 0).1
      simp only [conformalScale_zero, Pi.zero_apply, sub_zero] at h0_1 h0_2
      have hd1 := (abs_sub_lt_iff.mp (htri_in h1.rot').2.2.2.2.2.2.2.1).1
      have hd2 := (abs_sub_lt_iff.mp (htri_in h2.rot').2.2.2.2.2.2.2.1).1
      rw [← ha1, ← h0_1] at hd1; rw [← ha2, ← h0_2] at hd2
      linarith [hudel.2 i j k₁ k₂ hne h1 h2]
  · refine ⟨1, zero_lt_one, fun w _ ↦ ?_⟩
    have hpl : IsPLMetric T (conformalScale w l) :=
      ⟨conformalScale_symm hl.symm w, fun a b hab ↦
        conformalScale_pos_iff.mpr (hl.pos_of_adj hab),
        fun i j k htri ↦ absurd ⟨i, j, k, htri⟩ htri_ex⟩
    exact ⟨hpl, ⟨by linarith [hnd.1], fun i j k htri ↦ absurd ⟨i, j, k, htri⟩ htri_ex⟩,
      ⟨by linarith [hudel.1], fun i j k₁ _ _ htri _ ↦ absurd ⟨i, j, k₁, htri⟩ htri_ex⟩⟩

end PerturbationStability

/-! ### 2. Finite-Subset Maximum and Minimum Principles for Flat Delaunay PL Metrics -/

section PLCompactMaxPrinciple

variable {V : Type*}

private lemma pl_walk_exists_outer_boundary_eq {G : SimpleGraph V} {V₀ : Finset V} {v : V → ℝ}
    {M : ℝ} (hprop : ∀ a ∈ V₀, ∀ w : V, G.Adj a w → v a = M → v w = M)
    {x y : V} (p : G.Walk x y) (hx : x ∈ V₀) (hy : y ∉ V₀) (hv : v x = M) :
    ∃ j : V, j ∉ V₀ ∧ (∃ k ∈ V₀, G.Adj k j) ∧ v j = M := by
  induction p with
  | nil => exact absurd hx hy
  | @cons a b _ hab _ ih =>
    have hvb : v b = M := hprop a hx b hab hv
    by_cases hb : b ∈ V₀
    · exact ih hb hy hvb
    · exact ⟨b, hb, ⟨a, hx, hab⟩, hvb⟩

private lemma plMetric_max_boundary_aux {T : AbstractSimplicialComplex V}
    {l₁ l₂ : V → V → ℝ} (hl₁ : IsPLMetric T l₁) (hl₂ : IsPLMetric T l₂)
    (hdel₁ : IsDelaunay T l₁) (hdel₂ : IsDelaunay T l₂)
    {V₀ : Finset V} (hlink : ∀ i ∈ V₀, (T.vertexLink i).IsLinkCycle)
    (hcurv₁ : ∀ i ∈ V₀, discreteCurvature T l₁ i = 0)
    (hcurv₂ : ∀ i ∈ V₀, discreteCurvature T l₂ i = 0)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, T.oneSkeleton.Reachable i j) {v : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b → l₂ a b = conformalScale v l₁ a b) :
    ∀ i ∈ V₀, ∃ j : V, j ∉ V₀ ∧ (∃ k ∈ V₀, T.oneSkeleton.Adj k j) ∧ v i ≤ v j := by
  classical
  have hfin : ∀ i ∈ V₀, (T.oneSkeleton.neighborSet i).Finite := fun i hi ↦ by
    obtain ⟨_, _, c, _, hverts, _, _, _⟩ := exists_cyclic_enum_triangles (hlink i hi)
    exact (Set.finite_range c).subset fun j hj ↦
      hverts ▸ T.mem_vertices_vertexLink_iff.mpr hj
  intro i₀ hi₀
  let B : Finset V := (V₀.attach.biUnion fun i ↦ (hfin i.1 i.2).toFinset) \ V₀
  let S : Finset V := V₀ ∪ B
  obtain ⟨x, hxS, hx_max⟩ := Finset.exists_max_image S v ⟨i₀, Finset.mem_union_left B hi₀⟩
  have hnb_mem : ∀ a ∈ V₀, ∀ w : V, T.oneSkeleton.Adj a w → w ∈ S := fun a ha w haw ↦ by
    by_cases hw : w ∈ V₀
    · exact Finset.mem_union_left B hw
    · exact Finset.mem_union_right V₀ <| Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
        ⟨⟨a, ha⟩, Finset.mem_attach V₀ ⟨a, ha⟩, (hfin a ha).mem_toFinset.mpr haw⟩, hw⟩
  have hi₀_le : v i₀ ≤ v x := hx_max i₀ (Finset.mem_union_left B hi₀)
  by_cases hxV₀ : x ∈ V₀
  · obtain ⟨y, hy, ⟨p⟩⟩ := hreach x hxV₀
    have hprop : ∀ a ∈ V₀, ∀ w : V, T.oneSkeleton.Adj a w → v a = v x → v w = v x :=
      fun a ha w haw hva ↦
        (isLinkCycle_max_principle (hlink a ha) hl₁ hl₂ hdel₁ hdel₂ (hcurv₁ a ha) (hcurv₂ a ha)
          hconf (fun z haz ↦ hva.symm ▸ hx_max z (hnb_mem a ha z haz)) w haw).trans hva
    obtain ⟨j, hj, hadj, hvj⟩ := pl_walk_exists_outer_boundary_eq hprop p hxV₀ hy rfl
    exact ⟨j, hj, hadj, hvj ▸ hi₀_le⟩
  · obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp
      (Finset.mem_sdiff.mp ((Finset.mem_union.mp hxS).resolve_left hxV₀)).1
    exact ⟨x, hxV₀, ⟨k.1, k.2, (hfin k.1 k.2).mem_toFinset.mp hxk⟩, hi₀_le⟩

/-- Outer-boundary maximum and minimum principle on a finite vertex subset `V₀` for two Delaunay
PL metrics `l₁, l₂` on `T` that are flat (`discreteCurvature = 0`) at all `i ∈ V₀`, have cyclic
vertex links on `V₀`, can reach `V₀ᶜ` in `T.oneSkeleton`, and satisfy `l₂ = conformalScale v l₁`
on $1$-skeleton edges: every value `v i` (`i ∈ V₀`) is bounded above and below by values attained
at outer boundary vertices `j ∉ V₀` adjacent to `V₀`. -/
theorem plMetric_compact_max_principle_boundary {T : AbstractSimplicialComplex V}
    {l₁ l₂ : V → V → ℝ} (hl₁ : IsPLMetric T l₁) (hl₂ : IsPLMetric T l₂)
    (hdel₁ : IsDelaunay T l₁) (hdel₂ : IsDelaunay T l₂)
    {V₀ : Finset V} (hlink : ∀ i ∈ V₀, (T.vertexLink i).IsLinkCycle)
    (hcurv₁ : ∀ i ∈ V₀, discreteCurvature T l₁ i = 0)
    (hcurv₂ : ∀ i ∈ V₀, discreteCurvature T l₂ i = 0)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, T.oneSkeleton.Reachable i j) {v : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b → l₂ a b = conformalScale v l₁ a b) :
    (∀ i ∈ V₀, ∃ j : V, j ∉ V₀ ∧ (∃ k ∈ V₀, T.oneSkeleton.Adj k j) ∧ v i ≤ v j) ∧
      (∀ i ∈ V₀, ∃ j : V, j ∉ V₀ ∧ (∃ k ∈ V₀, T.oneSkeleton.Adj k j) ∧ v j ≤ v i) := by
  refine ⟨plMetric_max_boundary_aux hl₁ hl₂ hdel₁ hdel₂ hlink hcurv₁ hcurv₂ hreach hconf,
    fun i hi ↦ ?_⟩
  obtain ⟨j, hj, hadj, hle⟩ := plMetric_max_boundary_aux hl₂ hl₁ hdel₂ hdel₁ hlink hcurv₂ hcurv₁
    hreach (v := -v) (fun a b hab ↦ conformalScale_neg_eq (hconf a b hab)) i hi
  exact ⟨j, hj, hadj, by simpa only [Pi.neg_apply, neg_le_neg_iff] using hle⟩

/-- Upper-bound maximum principle on a finite vertex subset `V₀` for flat Delaunay PL metrics: if
`v j ≤ B` outside `V₀`, then `v i ≤ B` for every `i ∈ V₀`. -/
theorem plMetric_compact_le_of_notMem {T : AbstractSimplicialComplex V}
    {l₁ l₂ : V → V → ℝ} (hl₁ : IsPLMetric T l₁) (hl₂ : IsPLMetric T l₂)
    (hdel₁ : IsDelaunay T l₁) (hdel₂ : IsDelaunay T l₂)
    {V₀ : Finset V} (hlink : ∀ i ∈ V₀, (T.vertexLink i).IsLinkCycle)
    (hcurv₁ : ∀ i ∈ V₀, discreteCurvature T l₁ i = 0)
    (hcurv₂ : ∀ i ∈ V₀, discreteCurvature T l₂ i = 0)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, T.oneSkeleton.Reachable i j) {v : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b → l₂ a b = conformalScale v l₁ a b)
    {B : ℝ} (hle : ∀ j ∉ V₀, v j ≤ B) :
    ∀ i ∈ V₀, v i ≤ B := fun i hi ↦ by
  obtain ⟨j, hj, _, hvj⟩ := (plMetric_compact_max_principle_boundary hl₁ hl₂ hdel₁ hdel₂ hlink
    hcurv₁ hcurv₂ hreach hconf).1 i hi
  exact hvj.trans (hle j hj)

/-- Lower-bound minimum principle on a finite vertex subset `V₀` for flat Delaunay PL metrics: if
`B ≤ v j` outside `V₀`, then `B ≤ v i` for every `i ∈ V₀`. -/
theorem plMetric_compact_ge_of_notMem {T : AbstractSimplicialComplex V}
    {l₁ l₂ : V → V → ℝ} (hl₁ : IsPLMetric T l₁) (hl₂ : IsPLMetric T l₂)
    (hdel₁ : IsDelaunay T l₁) (hdel₂ : IsDelaunay T l₂)
    {V₀ : Finset V} (hlink : ∀ i ∈ V₀, (T.vertexLink i).IsLinkCycle)
    (hcurv₁ : ∀ i ∈ V₀, discreteCurvature T l₁ i = 0)
    (hcurv₂ : ∀ i ∈ V₀, discreteCurvature T l₂ i = 0)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, T.oneSkeleton.Reachable i j) {v : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b → l₂ a b = conformalScale v l₁ a b)
    {B : ℝ} (hge : ∀ j ∉ V₀, B ≤ v j) :
    ∀ i ∈ V₀, B ≤ v i := fun i hi ↦ by
  obtain ⟨j, hj, _, hvj⟩ := (plMetric_compact_max_principle_boundary hl₁ hl₂ hdel₁ hdel₂ hlink
    hcurv₁ hcurv₂ hreach hconf).2 i hi
  exact (hge j hj).trans hvj

/-- Supremum-norm maximum principle on a finite vertex subset `V₀` for flat Delaunay PL metrics: if
`l₁, l₂` are Delaunay PL metrics on `T` with `l₂ = conformalScale v l₁` on $1$-skeleton edges,
every `i ∈ V₀` has a cyclic vertex link, vanishing discrete curvature under both `l₁` and `l₂`, and
reaches `V₀ᶜ` in `T.oneSkeleton`, and `|v j| ≤ B` for all `j ∉ V₀`, then `|v i| ≤ B` for all
`i ∈ V₀`. -/
theorem plMetric_compact_max_principle {T : AbstractSimplicialComplex V}
    {l₁ l₂ : V → V → ℝ} (hl₁ : IsPLMetric T l₁) (hl₂ : IsPLMetric T l₂)
    (hdel₁ : IsDelaunay T l₁) (hdel₂ : IsDelaunay T l₂)
    {V₀ : Finset V} (hlink : ∀ i ∈ V₀, (T.vertexLink i).IsLinkCycle)
    (hcurv₁ : ∀ i ∈ V₀, discreteCurvature T l₁ i = 0)
    (hcurv₂ : ∀ i ∈ V₀, discreteCurvature T l₂ i = 0)
    (hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, T.oneSkeleton.Reachable i j) {v : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b → l₂ a b = conformalScale v l₁ a b)
    {B : ℝ} (hbdd : ∀ j ∉ V₀, |v j| ≤ B) :
    ∀ i ∈ V₀, |v i| ≤ B := fun i hi ↦
  abs_le.mpr
    ⟨plMetric_compact_ge_of_notMem hl₁ hl₂ hdel₁ hdel₂ hlink hcurv₁ hcurv₂ hreach hconf
        (fun j hj ↦ (abs_le.mp (hbdd j hj)).1) i hi,
     plMetric_compact_le_of_notMem hl₁ hl₂ hdel₁ hdel₂ hlink hcurv₁ hcurv₂ hreach hconf
        (fun j hj ↦ (abs_le.mp (hbdd j hj)).2) i hi⟩

end PLCompactMaxPrinciple

/-! ### 3. Cotangent Dirichlet Flow, Diagonal Extraction, and Bounded-to-Rigid Theorem -/

section BoundedToRigid

private lemma exists_subseq_convergent_bcf {δ : ℝ}
    (f : ℕ → Set.Icc (0 : ℝ) δ →ᵇ ℝ)
    (hbdd : ∀ n (t : Set.Icc (0 : ℝ) δ), f n t ∈ Set.Icc (-δ) δ)
    (hlip : ∀ n, LipschitzWith 1 (f n)) (seq : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (g : Set.Icc (0 : ℝ) δ →ᵇ ℝ),
      StrictMono ψ ∧ Tendsto (fun k ↦ f (seq (ψ k))) atTop (𝓝 g) := by
  let A : Set (Set.Icc (0 : ℝ) δ →ᵇ ℝ) := Set.range f
  have hcpct : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-δ) δ) isCompact_Icc A ?_ ?_
    · rintro g t ⟨n, rfl⟩; exact hbdd n t
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun y hxy ⟨g, hg⟩ ↦ ?_⟩
      obtain ⟨n, rfl⟩ := hg
      rw [dist_comm] at hxy
      exact ((hlip n).dist_le_mul x y).trans_lt (by simpa using hxy)
  have hseq : IsSeqCompact (closure A) := isCompact_iff_isSeqCompact.mp hcpct
  obtain ⟨g, _, ψ, hψ_mono, hψ_lim⟩ := hseq (fun n ↦ subset_closure ⟨seq n, rfl⟩)
  exact ⟨ψ, g, hψ_mono, hψ_lim⟩

private lemma exists_diagonal_subseq_bcf {V : Type*} [Countable V] [Nonempty V] {δ : ℝ}
    (f : ℕ → V → Set.Icc (0 : ℝ) δ →ᵇ ℝ)
    (hbdd : ∀ n v (t : Set.Icc (0 : ℝ) δ), f n v t ∈ Set.Icc (-δ) δ)
    (hlip : ∀ n v, LipschitzWith 1 (f n v)) :
    ∃ (diag : ℕ → ℕ) (u_star : V → Set.Icc (0 : ℝ) δ →ᵇ ℝ),
      StrictMono diag ∧ ∀ v : V, Tendsto (fun k ↦ f (diag k) v) atTop (𝓝 (u_star v)) := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat V
  let stepFn : ℕ → (ℕ → ℕ) → (ℕ → ℕ) := fun m s ↦
    (exists_subseq_convergent_bcf (fun n ↦ f n (enum m))
      (fun n t ↦ hbdd n (enum m) t) (fun n ↦ hlip n (enum m)) s).choose
  have hstep_mono : ∀ (m : ℕ) (s : ℕ → ℕ), StrictMono (stepFn m s) := fun m s ↦
    (exists_subseq_convergent_bcf (fun n ↦ f n (enum m))
      (fun n t ↦ hbdd n (enum m) t) (fun n ↦ hlip n (enum m)) s).choose_spec.choose_spec.1
  have hstep_lim : ∀ (m : ℕ) (s : ℕ → ℕ), ∃ g,
      Tendsto (fun k ↦ f (s (stepFn m s k)) (enum m)) atTop (𝓝 g) := fun m s ↦
    ⟨_, (exists_subseq_convergent_bcf (fun n ↦ f n (enum m))
      (fun n t ↦ hbdd n (enum m) t) (fun n ↦ hlip n (enum m)) s).choose_spec.choose_spec.2⟩
  let seq : ℕ → ℕ → ℕ := Nat.rec id fun m prev ↦ prev ∘ stepFn m prev
  have hseq_mono : ∀ m, StrictMono (seq m) := fun m ↦ by
    induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hstep_mono m (seq m))
  let diag : ℕ → ℕ := fun k ↦ seq k k
  have hdiag_mono : StrictMono diag := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    change seq k k < seq k (stepFn k (seq k) (k + 1))
    exact hseq_mono k (lt_of_lt_of_le (Nat.lt_succ_self k) ((hstep_mono k (seq k)).id_le (k + 1)))
  let shift : ℕ → ℕ → ℕ → ℕ := fun m d ↦
    Nat.rec id (fun j prev ↦ prev ∘ stepFn (m + j) (seq (m + j))) d
  have hshift_mono : ∀ m d, StrictMono (shift m d) := fun m d ↦ by
    induction d with
    | zero => exact strictMono_id
    | succ d ih => exact ih.comp (hstep_mono (m + d) (seq (m + d)))
  have hseq_shift : ∀ m d, seq (m + d) = seq m ∘ shift m d := fun m d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      ext k
      change seq (m + d) (stepFn (m + d) (seq (m + d)) k) =
        seq m (shift m d (stepFn (m + d) (seq (m + d)) k))
      rw [ih]; rfl
  have hm_conv : ∀ m : ℕ, ∃ g : Set.Icc (0 : ℝ) δ →ᵇ ℝ,
      Tendsto (fun k ↦ f (diag k) (enum m)) atTop (𝓝 g) := by
    intro m
    obtain ⟨g, hg⟩ := hstep_lim m (seq m)
    refine ⟨g, (tendsto_add_atTop_iff_nat (m + 1)).mp ?_⟩
    let idx : ℕ → ℕ := fun r ↦ shift (m + 1) r (r + (m + 1))
    have hidx_mono : StrictMono idx := by
      refine strictMono_nat_of_lt_succ fun r ↦ ?_
      change shift (m + 1) r (r + (m + 1)) <
        shift (m + 1) r (stepFn (m + 1 + r) (seq (m + 1 + r)) (r + 1 + (m + 1)))
      have hlt : r + (m + 1) < stepFn (m + 1 + r) (seq (m + 1 + r)) (r + 1 + (m + 1)) := by
        have h1 : r + (m + 1) < r + 1 + (m + 1) := by omega
        exact lt_of_lt_of_le h1 ((hstep_mono (m + 1 + r) (seq (m + 1 + r))).id_le _)
      exact hshift_mono (m + 1) r hlt
    have hdiag_eq : ∀ r : ℕ, diag (r + (m + 1)) = seq (m + 1) (idx r) := fun r ↦ by
      change seq (r + (m + 1)) (r + (m + 1)) = seq (m + 1) (shift (m + 1) r (r + (m + 1)))
      rw [add_comm r (m + 1), hseq_shift (m + 1) r]; rfl
    have hg' : Tendsto (fun k ↦ f (seq (m + 1) k) (enum m)) atTop (𝓝 g) := hg
    exact (hg'.comp hidx_mono.tendsto_atTop).congr fun r ↦ by dsimp; rw [hdiag_eq]
  refine ⟨diag, fun v ↦ (hm_conv (henum v).choose).choose, hdiag_mono, fun v ↦ ?_⟩
  have heq := (henum v).choose_spec
  simpa only [heq] using (hm_conv (henum v).choose).choose_spec

private lemma flow_on_finset {V : Type*} {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ} (hφ : IsGeodesicHomeomorphism T φ)
    {ε δ₁ δ₀ : ℝ}
    (hstab : ∀ w : V → ℝ, (∀ v : V, |w v| ≤ 2 * δ₀) →
      IsPLMetric T (conformalScale w (inducedMetric T φ)) ∧
      IsUniformlyNondegenerate T (conformalScale w (inducedMetric T φ)) (ε / 2) ∧
      IsUniformlyDelaunay T (conformalScale w (inducedMetric T φ)) (δ₁ / 2))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ δ₀) (V_n : Finset V)
    (g : V → ℝ) (hg : ∀ v : V, |g v| ≤ 1) :
    ∃ u : ℝ → V → ℝ,
      (∀ v : V, u 0 v = 0) ∧
      (∀ v : V, LipschitzWith 1 (fun t ↦ u t v)) ∧
      (∀ t ∈ Set.Icc 0 δ, ∀ v : V, |u t v| ≤ δ) ∧
      (∀ j : V, (j ∈ V_n → ∃ k : V, T.oneSkeleton.Adj j k ∧ k ∉ V_n) → u δ j = δ * g j) ∧
      (∀ t ∈ Set.Icc 0 δ, ∀ i ∈ V_n, (∀ k : V, T.oneSkeleton.Adj i k → k ∈ V_n) →
        discreteCurvature T (conformalScale (u t) (inducedMetric T φ)) i = 0) := by
  classical
  let l := inducedMetric T φ
  have hl : IsPLMetric T l := hφ.isGeodesicEmbedding.isPLMetric_inducedMetric
  have hlink : ∀ i : V, (T.vertexLink i).IsLinkCycle := fun i ↦
    hφ.isLinkCycle_of_isLocallyFiniteSurface Complex.finrank_real_complex hsurf i
  let V₀ : Finset V := V_n.filter fun i ↦ ∀ j : V, T.oneSkeleton.Adj i j → j ∈ V_n
  have hsub : V₀ ⊆ V_n := Finset.filter_subset _ _
  have hnb : ∀ i ∈ V₀, ∀ j : V, T.oneSkeleton.Adj i j → j ∈ V_n := fun i hi j hij ↦
    (Finset.mem_filter.mp hi).2 j hij
  have hfin : ∀ i ∈ V₀, (T.oneSkeleton.neighborSet i).Finite := fun i hi ↦
    V_n.finite_toSet.subset (hnb i hi)
  have hreach : ∀ i ∈ V₀, ∃ j ∉ V₀, T.oneSkeleton.Reachable i j := by
    have : Infinite V := hφ.infinite_vertices
    obtain ⟨j, hj⟩ := V₀.finite_toSet.infinite_compl.nonempty
    exact fun i _ ↦ ⟨j, hj, hφ.connected_oneSkeleton i j⟩
  let F_n : (V_n → ℝ) → (V_n → ℝ) := fun w x ↦
    dirichletSolution T.oneSkeleton V₀
      (cotanWeight T (conformalScale (Function.extend Subtype.val w (0 : V → ℝ)) l)) g x.1
  have hw_stab {w : V_n → ℝ} (hw : ‖w‖ ≤ 2 * δ) :
      IsPLMetric T (conformalScale (Function.extend Subtype.val w (0 : V → ℝ)) l) ∧
      IsUniformlyNondegenerate T
        (conformalScale (Function.extend Subtype.val w (0 : V → ℝ)) l) (ε / 2) ∧
      IsUniformlyDelaunay T
        (conformalScale (Function.extend Subtype.val w (0 : V → ℝ)) l) (δ₁ / 2) := by
    refine hstab _ fun v ↦ ?_
    by_cases hv : v ∈ V_n
    · rw [Subtype.val_injective.extend_apply w (0 : V → ℝ) ⟨v, hv⟩]
      exact (norm_le_pi_norm w ⟨v, hv⟩).trans (hw.trans (by linarith))
    · have hnot : Function.extend Subtype.val w (0 : V → ℝ) v = 0 :=
        Function.extend_apply' w (0 : V → ℝ) v fun ⟨a, ha⟩ ↦ hv (ha ▸ a.2)
      rw [hnot, abs_zero]; linarith
  have hcd : ContDiffOn ℝ 1 F_n (Metric.ball 0 (2 * δ)) := by
    refine contDiffOn_dirichletSolution_cotanWeight hl.symm g hsub hnb hreach ?_ ?_
    · intro w hw i _
      have hmem : ‖w‖ ≤ 2 * δ := by
        simpa only [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hw).le
      exact isStarAdmissible_of_isPLMetric hl (hw_stab hmem).1 i
    · intro w hw i _ j hij
      have hmem : ‖w‖ ≤ 2 * δ := by
        simpa only [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hw).le
      exact cotanWeight_pos_of_isUniformlyDelaunay (hw_stab hmem).1 (hw_stab hmem).2.2
        (hlink i) hij
  have hr_pos : 0 ≤ 3 / 2 * δ := by positivity
  have hsub_ball : Metric.closedBall (0 : V_n → ℝ) (3 / 2 * δ) ⊆ Metric.ball 0 (2 * δ) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨K, hLip_F⟩ := (hcd.mono hsub_ball).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  let X_n : (V_n → ℝ) → (V_n → ℝ) := F_n ∘ TauCeti.radialRetraction (3 / 2 * δ)
  have hLip_X : LipschitzWith (K * 2) X_n := hLip_F.comp_radialRetraction hr_pos
  have hX_bound : ∀ w : V_n → ℝ, ‖X_n w‖ ≤ 1 := fun w ↦ by
    let w' := TauCeti.radialRetraction (3 / 2 * δ) w
    have hw'_norm : ‖w'‖ ≤ 2 * δ :=
      (mem_closedBall_zero_iff.mp (TauCeti.radialRetraction_mem_closedBall hr_pos w)).trans
        (by linarith)
    let μ := cotanWeight T (conformalScale (Function.extend Subtype.val w' (0 : V → ℝ)) l)
    have hμ : ∀ i ∈ V₀, ∀ j : V, T.oneSkeleton.Adj i j → 0 < μ i j :=
      fun i _ j hij ↦ cotanWeight_pos_of_isUniformlyDelaunay (hw_stab hw'_norm).1
        (hw_stab hw'_norm).2.2 (hlink i) hij
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    obtain ⟨⟨j₁, hj₁, hle₁⟩, ⟨j₂, hj₂, hle₂⟩⟩ := discreteLaplacian_max_principle hfin hμ hreach
      (isWeightedHarmonicAt_dirichletSolution g hfin hμ hreach) x.1
    rw [dirichletSolution_of_notMem _ _ _ hj₁] at hle₁
    rw [dirichletSolution_of_notMem _ _ _ hj₂] at hle₂
    exact Real.norm_eq_abs _ ▸ abs_le.mpr
      ⟨(abs_le.mp (hg j₂)).1.trans hle₂, hle₁.trans (abs_le.mp (hg j₁)).2⟩
  let u_n : ℝ → (V_n → ℝ) := ODE.globalSolution X_n hLip_X 0
  have hLip_u : LipschitzWith 1 u_n := by
    refine lipschitzOnWith_univ.mp <|
      convex_univ.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t _ ↦ (ODE.hasDerivAt_globalSolution X_n hLip_X 0 t).hasDerivWithinAt)
        fun t _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    exact hX_bound (u_n t)
  have hu_norm : ∀ t : ℝ, ‖u_n t‖ ≤ |t| := fun t ↦ by
    have h0 : u_n 0 = 0 := ODE.globalSolution_zero X_n hLip_X 0
    have hd := hLip_u.dist_le_mul t 0
    simpa only [h0, dist_zero_right, NNReal.coe_one, one_mul, Real.norm_eq_abs] using hd
  have hu_deriv : ∀ t ∈ Set.Icc 0 δ, HasDerivAt u_n (F_n (u_n t)) t := fun t ht ↦ by
    have hn : ‖u_n t‖ ≤ 3 / 2 * δ := (hu_norm t).trans (by
      rw [abs_of_nonneg ht.1]; linarith [ht.2])
    have hX_eq : X_n (u_n t) = F_n (u_n t) := by
      simp only [X_n, Function.comp_apply, TauCeti.radialRetraction_of_norm_le hn]
    rw [← hX_eq]
    exact ODE.hasDerivAt_globalSolution X_n hLip_X 0 t
  let u_zero : ℝ → V → ℝ := fun t ↦ Function.extend Subtype.val (u_n t) (0 : V → ℝ)
  have hu_zero_mem (t : ℝ) (v : V) (hv : v ∈ V_n) : u_zero t v = u_n t ⟨v, hv⟩ :=
    Subtype.val_injective.extend_apply (u_n t) (0 : V → ℝ) ⟨v, hv⟩
  have hu_zero_notMem (t : ℝ) (v : V) (hv : v ∉ V_n) : u_zero t v = 0 :=
    Function.extend_apply' (u_n t) (0 : V → ℝ) v fun ⟨a, ha⟩ ↦ hv (ha ▸ a.2)
  have hu_coord_deriv {v : V} (hv : v ∈ V_n) {t : ℝ} (ht : t ∈ Set.Icc 0 δ) :
      HasDerivAt (fun s ↦ u_zero s v) (F_n (u_n t) ⟨v, hv⟩) t := by
    have hev : (fun s ↦ u_zero s v) = fun s ↦ (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : V_n ↦ ℝ) ⟨v, hv⟩) (u_n s) := funext fun s ↦ hu_zero_mem s v hv
    rw [hev]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V_n ↦ ℝ)
      ⟨v, hv⟩).hasFDerivAt.comp_hasDerivAt t (hu_deriv t ht)
  let u_ext : ℝ → V → ℝ := fun t v ↦ if hv : v ∈ V_n then u_n t ⟨v, hv⟩ else t * g v
  refine ⟨u_ext, fun v ↦ ?_, fun v ↦ ?_, fun t ht v ↦ ?_, fun j hj_out ↦ ?_,
      fun t ht i hiV hi_nb ↦ ?_⟩
  · by_cases hv : v ∈ V_n
    · simp only [u_ext, hv, ↓reduceDIte, show u_n 0 = 0 from ODE.globalSolution_zero X_n hLip_X 0,
        Pi.zero_apply]
    · simp only [u_ext, hv, ↓reduceDIte, zero_mul]
  · refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    by_cases hv : v ∈ V_n
    · simp only [u_ext, hv, ↓reduceDIte]
      exact (norm_le_pi_norm (u_n t₁ - u_n t₂) ⟨v, hv⟩).trans
        (by simpa [dist_eq_norm, Real.dist_eq] using hLip_u.dist_le_mul t₁ t₂)
    · simp only [u_ext, hv, ↓reduceDIte, ← sub_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg v)
  · by_cases hv : v ∈ V_n
    · simp only [u_ext, hv, ↓reduceDIte]
      exact (norm_le_pi_norm (u_n t) ⟨v, hv⟩).trans
        ((hu_norm t).trans (by rw [abs_of_nonneg ht.1]; exact ht.2))
    · simp only [u_ext, hv, ↓reduceDIte, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_right ht.1 (hg v)).trans ht.2
  · by_cases hjV : j ∈ V_n
    · obtain ⟨k, hjk, hk⟩ := hj_out hjV
      have hj0 : j ∉ V₀ := fun hmem ↦ hk ((Finset.mem_filter.mp hmem).2 k hjk)
      let f_j : ℝ → ℝ := fun s ↦ u_zero s j - s * g j
      have hf_deriv : ∀ t ∈ Set.Icc 0 δ, HasDerivWithinAt f_j 0 (Set.Icc 0 δ) t := fun t ht ↦ by
        have h1 := (hu_coord_deriv hjV ht).hasDerivWithinAt (s := Set.Icc 0 δ)
        have h2 := ((hasDerivAt_id t).mul_const (g j)).hasDerivWithinAt (s := Set.Icc 0 δ)
        have hFn : F_n (u_n t) ⟨j, hjV⟩ = g j := by
          dsimp only [F_n]; exact dirichletSolution_of_notMem _ _ _ hj0
        have hsub := h1.sub h2
        rw [hFn, one_mul, sub_self] at hsub
        exact hsub
      have hdiff := (convex_Icc 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf_deriv
        (fun _ _ ↦ norm_zero.le) ⟨le_rfl, hδ_pos.le⟩ ⟨hδ_pos.le, le_rfl⟩
      have hf0 : f_j 0 = 0 := by
        simp [f_j, hu_zero_mem 0 j hjV, show u_n 0 = 0 from ODE.globalSolution_zero X_n hLip_X 0]
      rw [hf0, sub_zero, zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hdiff
      simpa only [u_ext, hjV, ↓reduceDIte, hu_zero_mem δ j hjV] using hdiff
    · simp only [u_ext, hjV, ↓reduceDIte]
  · have hi : i ∈ V₀ := Finset.mem_filter.mpr ⟨hiV, hi_nb⟩
    let K_i : ℝ → ℝ := fun s ↦ discreteCurvature T (conformalScale (u_zero s) l) i
    have hK_deriv : ∀ s ∈ Set.Icc 0 δ, HasDerivWithinAt K_i 0 (Set.Icc 0 δ) s := fun s hs ↦ by
      have hs_norm : ‖u_n s‖ ≤ 2 * δ :=
        (hu_norm s).trans (by rw [abs_of_nonneg hs.1]; linarith [hs.2])
      have hadm : IsStarAdmissible T l i (u_zero s) :=
        isStarAdmissible_of_isPLMetric hl (hw_stab hs_norm).1 i
      let u' := Function.extend Subtype.val (F_n (u_n s)) (0 : V → ℝ)
      have hu' (v : V) (hv : v ∈ V_n) : u' v = F_n (u_n s) ⟨v, hv⟩ :=
        Subtype.val_injective.extend_apply _ (0 : V → ℝ) ⟨v, hv⟩
      have hcd := hasDerivAt_discreteCurvature_eq_neg_weightedLaplacian hl.symm (hlink i)
        hadm (u' := u') (by rw [hu' i (hsub hi)]; exact hu_coord_deriv (hsub hi) hs)
        (fun j hij ↦ by rw [hu' j (hnb i hi j hij)]; exact hu_coord_deriv (hnb i hi j hij) hs)
      let μ := cotanWeight T (conformalScale (u_zero s) l)
      have hμ : ∀ a ∈ V₀, ∀ j : V, T.oneSkeleton.Adj a j → 0 < μ a j :=
        fun a _ j haj ↦ cotanWeight_pos_of_isUniformlyDelaunay (hw_stab hs_norm).1
          (hw_stab hs_norm).2.2 (hlink a) haj
      have hharm : weightedLaplacian T.oneSkeleton μ
          (dirichletSolution T.oneSkeleton V₀ μ g) i = 0 :=
        isWeightedHarmonicAt_iff.mp (isWeightedHarmonicAt_dirichletSolution g hfin hμ hreach i hi)
      have hcongr : weightedLaplacian T.oneSkeleton μ
          (Function.extend Subtype.val (F_n (u_n s)) (0 : V → ℝ)) i =
          weightedLaplacian T.oneSkeleton μ (dirichletSolution T.oneSkeleton V₀ μ g) i := by
        refine weightedLaplacian_congr ?_ (fun _ _ ↦ rfl) ?_
        · rw [Subtype.val_injective.extend_apply _ (0 : V → ℝ) ⟨i, hsub hi⟩]
        · intro j hij
          rw [Subtype.val_injective.extend_apply _ (0 : V → ℝ) ⟨j, hnb i hi j hij⟩]
      rw [hcongr, hharm, neg_zero] at hcd
      exact hcd.hasDerivWithinAt
    have hdiff := (convex_Icc 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hK_deriv
      (fun _ _ ↦ norm_zero.le) ⟨le_rfl, hδ_pos.le⟩ ht
    have hK0 : K_i 0 = 0 := by
      have h0 : u_zero 0 = 0 := funext fun v ↦ by
        by_cases hv : v ∈ V_n
        · rw [hu_zero_mem 0 v hv, show u_n 0 = 0 from ODE.globalSolution_zero X_n hLip_X 0]; rfl
        · exact hu_zero_notMem 0 v hv
      simp only [K_i, h0, conformalScale_zero]
      exact hφ.isGeodesicEmbedding.discreteCurvature_eq_zero Complex.finrank_real_complex (hlink i)
    rw [hK0, sub_zero, zero_mul, Real.norm_eq_abs, abs_nonpos_iff] at hdiff
    have hcurv_eq : discreteCurvature T (conformalScale (u_ext t) l) i = K_i t := by
      dsimp only [K_i]; rw [discreteCurvature_def, discreteCurvature_def]
      congr 2; refine finsum_congr fun p ↦ ?_
      have hjV : p.1.1 ∈ V_n := hi_nb p.1.1 p.2.adj_12
      have hkV : p.1.2 ∈ V_n := hi_nb p.1.2 p.2.adj_13
      have heq_v (v : V) (hv : v ∈ V_n) : u_ext t v = u_zero t v := by
        simp only [u_ext, hv, ↓reduceDIte, hu_zero_mem t v hv]
      simp only [triAngle_def, triCosAngle_def, conformalScale_apply, heq_v i hiV, heq_v p.1.1 hjV,
        heq_v p.1.2 hkV]
    exact hcurv_eq.trans hdiff

private lemma tendsto_triAngle_conformalScale {V : Type*} {l : V → V → ℝ}
    (hl_symm : ∀ a b, l a b = l b a) {i j k : V} (hij : 0 < l i j) (hik : 0 < l i k)
    (hjk : 0 < l j k) {w : ℕ → V → ℝ} {w_lim : V → ℝ}
    (hwi : Tendsto (fun n ↦ w n i) atTop (𝓝 (w_lim i)))
    (hwj : Tendsto (fun n ↦ w n j) atTop (𝓝 (w_lim j)))
    (hwk : Tendsto (fun n ↦ w n k) atTop (𝓝 (w_lim k))) :
    Tendsto (fun n ↦ triAngle (conformalScale (w n) l) i j k) atTop
      (𝓝 (triAngle (conformalScale w_lim l) i j k)) := by
  have hlim := (triAngle_conformalScale_eq_normAng (k := k) hl_symm hij w_lim).1
  have hn : ∀ n, triAngle (conformalScale (w n) l) i j k =
      normAng0 ((l i k / l i j, l j k / l i j), (w n j - w n i, w n k - w n i)) :=
    fun n ↦ (triAngle_conformalScale_eq_normAng (k := k) hl_symm hij (w n)).1
  simp_rw [hn, hlim]
  have hcont := continuousOn_normEdges_and_angles.2.2.2.1
  have hmem : ((l i k / l i j, l j k / l i j), (w_lim j - w_lim i, w_lim k - w_lim i)) ∈
      {p : (ℝ × ℝ) × (ℝ × ℝ) | 0 < p.1.1 ∧ 0 < p.1.2} :=
    ⟨div_pos hik hij, div_pos hjk hij⟩
  have hU₀ : IsOpen {p : (ℝ × ℝ) × (ℝ × ℝ) | 0 < p.1.1 ∧ 0 < p.1.2} :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_snd.comp continuous_fst))
  have hp : Tendsto (fun _ : ℕ ↦ (l i k / l i j, l j k / l i j)) atTop
      (𝓝 (l i k / l i j, l j k / l i j)) := tendsto_const_nhds
  have hq : Tendsto (fun n ↦ (w n j - w n i, w n k - w n i)) atTop
      (𝓝 (w_lim j - w_lim i, w_lim k - w_lim i)) := by
    rw [nhds_prod_eq]
    exact (hwj.sub hwi).prodMk (hwk.sub hwi)
  refine (hcont.continuousAt (hU₀.mem_nhds hmem)).tendsto.comp ?_
  rw [nhds_prod_eq]
  exact hp.prodMk hq

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Boundedness-to-rigidity for Delaunay triangulated planes: if `T` is a locally finite
triangulated surface, `φ : T.Realization → ℂ` is a planar geodesic homeomorphism whose induced PL
metric `l` is `ε`-uniformly nondegenerate and `δ₁`-uniformly Delaunay, `φ' : T.Realization → ℂ` is
a planar geodesic embedding whose induced PL metric `l'` is Delaunay, and `l' = conformalScale u l`
on $1$-skeleton edges for a bounded discrete conformal factor `u : V → ℝ`, then `u` is constant on
`V`. -/
theorem constant_of_bounded_conformal_factor {V : Type*} {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ')
    {ε δ₁ : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (hudel : IsUniformlyDelaunay T (inducedMetric T φ) δ₁)
    (hdel' : IsDelaunay T (inducedMetric T φ')) {u : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ' a b = conformalScale u (inducedMetric T φ) a b)
    (hbdd : ∃ B : ℝ, ∀ v : V, |u v| ≤ B) :
    ∀ a b : V, u a = u b := by
  classical
  have : Nonempty V := hφ.nonempty_vertices
  have : Countable V := hφ.countable_vertices
  let l := inducedMetric T φ
  have hl : IsPLMetric T l := hφ.isGeodesicEmbedding.isPLMetric_inducedMetric
  have hlφ' : IsPLMetric T (inducedMetric T φ') := hφ'.isPLMetric_inducedMetric
  have hlink : ∀ i : V, (T.vertexLink i).IsLinkCycle := fun i ↦
    hφ.isLinkCycle_of_isLocallyFiniteSurface Complex.finrank_real_complex hsurf i
  by_contra hnot_const
  push Not at hnot_const
  obtain ⟨a₀, b₀, hab₀⟩ := hnot_const
  obtain ⟨B, hB⟩ := hbdd
  have hBddAbove : BddAbove (Set.range u) := ⟨B, by rintro _ ⟨v, rfl⟩; exact (abs_le.mp (hB v)).2⟩
  have hBddBelow : BddBelow (Set.range u) := ⟨-B, by rintro _ ⟨v, rfl⟩; exact (abs_le.mp (hB v)).1⟩
  let s : ℝ := sSup (Set.range u)
  let t : ℝ := sInf (Set.range u)
  have hts : t < s := by
    have ha_le : u a₀ ≤ s := le_csSup hBddAbove ⟨a₀, rfl⟩
    have hb_le : u b₀ ≤ s := le_csSup hBddAbove ⟨b₀, rfl⟩
    have hta : t ≤ u a₀ := csInf_le hBddBelow ⟨a₀, rfl⟩
    have htb : t ≤ u b₀ := csInf_le hBddBelow ⟨b₀, rfl⟩
    rcases lt_or_ge t s with h | h
    · exact h
    · exfalso; exact hab₀ (by linarith)
  let c₀ : ℝ := (s + t) / 2
  let M : ℝ := (s - t) / 2
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  let ubar : V → ℝ := fun v ↦ u v - c₀
  have hubar_le : ∀ v : V, |ubar v| ≤ M := fun v ↦ by
    have h1 : t ≤ u v := csInf_le hBddBelow ⟨v, rfl⟩
    have h2 : u v ≤ s := le_csSup hBddAbove ⟨v, rfl⟩
    exact abs_le.mpr ⟨by dsimp only [ubar, c₀, M]; linarith, by dsimp only [ubar, c₀, M]; linarith⟩
  have hl'_eq : ∀ a b : V, T.oneSkeleton.Adj a b →
      conformalScale ubar l a b = Real.exp (-c₀) * inducedMetric T φ' a b := fun a b hab ↦ by
    rw [hconf a b hab, conformalScale_apply, conformalScale_apply]
    simp only [ubar, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  let l' : V → V → ℝ := conformalScale ubar l
  have hl' : IsPLMetric T l' := by
    refine ⟨conformalScale_symm hl.symm ubar,
      fun a b hab ↦ conformalScale_pos_iff.mpr (hl.pos_of_adj hab), fun i j k htri ↦ ?_⟩
    dsimp only [l']
    rw [hl'_eq j k htri.adj_23, hl'_eq i j htri.adj_12, hl'_eq i k htri.adj_13, ← mul_add]
    exact mul_lt_mul_of_pos_left (hlφ'.triangle_ineq htri) (Real.exp_pos _)
  have htri_l' : ∀ {i j k : V}, IsTriangle T i j k →
      triAngle l' i j k = triAngle (inducedMetric T φ') i j k := fun {i j k} htri ↦ by
    rw [triAngle_def, triAngle_def, triCosAngle_def, triCosAngle_def]
    dsimp only [l']
    rw [hl'_eq i j htri.adj_12, hl'_eq i k htri.adj_13, hl'_eq j k htri.adj_23]
    congr 1; field_simp
  have hdel_l' : IsDelaunay T l' := fun i j k₁ k₂ hne h1 h2 ↦ by
    rw [htri_l' h1.rot', htri_l' h2.rot']; exact hdel' i j k₁ k₂ hne h1 h2
  have hcurv_l' : ∀ i : V, discreteCurvature T l' i = 0 := fun i ↦ by
    obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, _, htri_c⟩ := exists_cyclic_enum_triangles (hlink i)
    have hsum1 := discreteCurvature_eq_two_pi_sub_sum_cyclic hl'.symm hm c hc_inj hverts hadj_cyc
    have hsum2 := discreteCurvature_eq_two_pi_sub_sum_cyclic hlφ'.symm hm c hc_inj hverts hadj_cyc
    have hcurv0 := hφ'.discreteCurvature_eq_zero Complex.finrank_real_complex (hlink i)
    have heq_sum : (∑ r : Fin m, triAngle l' i (c r) (c (cycNext (by omega) r))) =
        ∑ r : Fin m, triAngle (inducedMetric T φ') i (c r) (c (cycNext (by omega) r)) :=
      Finset.sum_congr rfl fun r _ ↦ htri_l' (htri_c r)
    linarith
  obtain ⟨δ₀, hδ₀_pos, hstab⟩ := exists_uniformlyDelaunay_of_norm_lt hl hnd hudel
  let δ : ℝ := min δ₀ M
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hM_pos
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_M : δ ≤ M := min_le_right _ _
  let g : V → ℝ := fun v ↦ ubar v / M
  have hg_le : ∀ v : V, |g v| ≤ 1 := fun v ↦ by
    dsimp only [g]
    rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
    exact hubar_le v
  let V_n : ℕ → Finset V := fun n ↦ (hφ.finite_vertices_mem_closedBall 0 (n + 1 : ℝ)).toFinset
  have hV_n_mem : ∀ v : V, ∃ N : ℕ, ∀ n ≥ N, v ∈ V_n n := fun v ↦
    ⟨Nat.ceil ‖φ (T.vertex v)‖, fun n hn ↦ by
      rw [Set.Finite.mem_toFinset]
      change φ (T.vertex v) ∈ Metric.closedBall (0 : ℂ) (n + 1 : ℝ)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ_of_le hn)⟩
  let V₀ : ℕ → Finset V := fun n ↦
    (V_n n).filter fun i ↦ ∀ j : V, T.oneSkeleton.Adj i j → j ∈ V_n n
  have hflow := fun n ↦ flow_on_finset hsurf hφ hstab hδ_pos hδ_le_δ₀ (V_n n) g hg_le
  let u_ext : ℕ → ℝ → V → ℝ := fun n ↦ (hflow n).choose
  have hu0 : ∀ n v, u_ext n 0 v = 0 := fun n ↦ (hflow n).choose_spec.1
  have hulip : ∀ n v, LipschitzWith 1 (fun t ↦ u_ext n t v) := fun n ↦ (hflow n).choose_spec.2.1
  have hubdd : ∀ n, ∀ t ∈ Set.Icc 0 δ, ∀ v, |u_ext n t v| ≤ δ :=
    fun n ↦ (hflow n).choose_spec.2.2.1
  have hubdy : ∀ n, ∀ j ∉ V₀ n, u_ext n δ j = δ * g j := fun n j hj0 ↦ by
    refine (hflow n).choose_spec.2.2.2.1 j fun hjV ↦ ?_
    by_contra hno; push Not at hno
    exact hj0 (Finset.mem_filter.mpr ⟨hjV, hno⟩)
  have hucurv : ∀ n, ∀ t ∈ Set.Icc 0 δ, ∀ i ∈ V₀ n,
      discreteCurvature T (conformalScale (u_ext n t) l) i = 0 := fun n t ht i hi ↦
    (hflow n).choose_spec.2.2.2.2 t ht i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have hdiff_bound : ∀ n, ∀ i : V, |ubar i - u_ext n δ i| ≤ M - δ := by
    intro n i
    have hbdy_le : ∀ j ∉ V₀ n, |ubar j - u_ext n δ j| ≤ M - δ := fun j hj0 ↦ by
      rw [hubdy n j hj0]
      dsimp only [g]
      have hfac : ubar j - δ * (ubar j / M) = (1 - δ / M) * ubar j := by ring
      rw [hfac, abs_mul, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hM_pos).mpr hδ_le_M))]
      calc (1 - δ / M) * |ubar j| ≤ (1 - δ / M) * M :=
            mul_le_mul_of_nonneg_left (hubar_le j)
              (sub_nonneg.mpr ((div_le_one hM_pos).mpr hδ_le_M))
        _ = M - δ := by field_simp
    by_cases hi : i ∈ V₀ n
    · have hδ_mem : δ ∈ Set.Icc 0 δ := ⟨hδ_pos.le, le_rfl⟩
      have hst := hstab (u_ext n δ) fun v ↦ (hubdd n δ hδ_mem v).trans (by linarith)
      have hreach_n : ∀ x ∈ V₀ n, ∃ j ∉ V₀ n, T.oneSkeleton.Reachable x j := by
        have : Infinite V := hφ.infinite_vertices
        obtain ⟨j, hj⟩ := (V₀ n).finite_toSet.infinite_compl.nonempty
        exact fun x _ ↦ ⟨j, hj, hφ.connected_oneSkeleton x j⟩
      have hconf₁₂ : ∀ a b : V, T.oneSkeleton.Adj a b →
          l' a b = conformalScale (fun v ↦ ubar v - u_ext n δ v)
            (conformalScale (u_ext n δ) l) a b := fun a b _ ↦ by
        dsimp only [l']
        rw [conformalScale_conformalScale]
        congr 1; ext v; simp [sub_add_cancel]
      exact plMetric_compact_max_principle hst.1 hl' hst.2.2.isDelaunay hdel_l'
        (fun x _ ↦ hlink x) (fun x hx ↦ hucurv n δ hδ_mem x hx) (fun x _ ↦ hcurv_l' x)
        hreach_n hconf₁₂ hbdy_le i hi
    · exact hbdy_le i hi
  let F_bcf : ℕ → V → Set.Icc (0 : ℝ) δ →ᵇ ℝ := fun n v ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ u_ext n t.1 v, (hulip n v).continuous.comp continuous_subtype_val⟩
  have hF_bdd : ∀ n v (t : Set.Icc (0 : ℝ) δ), F_bcf n v t ∈ Set.Icc (-δ) δ :=
    fun n v t ↦ abs_le.mp (hubdd n t.1 t.2 v)
  have hF_lip : ∀ n v, LipschitzWith 1 (F_bcf n v) := fun n v ↦
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ (hulip n v).dist_le_mul t₁.1 t₂.1
  obtain ⟨diag, u_star_bcf, hdiag_mono, hdiag_lim⟩ :=
    exists_diagonal_subseq_bcf F_bcf hF_bdd hF_lip
  let u_star : ℝ → V → ℝ := fun s v ↦ u_star_bcf v (Set.projIcc 0 δ hδ_pos.le s)
  have hu_star_tendsto : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 δ) (v : V),
      Tendsto (fun k ↦ u_ext (diag k) t v) atTop (𝓝 (u_star t v)) := fun t ht v ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hdiag_lim v) ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    have h1 := (BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht⟩ : Set.Icc 0 δ)).trans_lt
      (hK k hk)
    simpa only [u_star, Set.projIcc_of_mem hδ_pos.le ht, F_bcf,
      BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using h1
  have hu_star_0 : ∀ v : V, u_star 0 v = 0 := fun v ↦
    tendsto_nhds_unique (hu_star_tendsto 0 ⟨le_rfl, hδ_pos.le⟩ v) (by simp [hu0])
  have hu_star_bdd : ∀ t ∈ Set.Icc 0 δ, ∀ v : V, |u_star t v| ≤ δ := fun t ht v ↦
    le_of_tendsto (hu_star_tendsto t ht v).abs
      (Eventually.of_forall fun k ↦ hubdd (diag k) t ht v)
  have hu_star_lip : ∀ v : V, LipschitzOnWith 1 (fun t ↦ u_star t v) (Set.Icc 0 δ) :=
    fun v ↦ LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ by
      refine le_of_tendsto_of_tendsto (hu_star_tendsto t₁ ht₁ v |>.dist (hu_star_tendsto t₂ ht₂ v))
        tendsto_const_nhds (Eventually.of_forall fun k ↦ ?_)
      simpa using (hulip (diag k) v).dist_le_mul t₁ t₂
  have hu_star_curv : ∀ t ∈ Set.Icc 0 δ, ∀ i : V,
      discreteCurvature T (conformalScale (u_star t) l) i = 0 := by
    intro t ht i
    obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, _, htri_c⟩ := exists_cyclic_enum_triangles (hlink i)
    have hm0 : 0 < m := by omega
    let N_i : Finset V := insert i (Finset.univ.image c)
    have hN_large : ∃ K : ℕ, ∀ k ≥ K, ∀ v ∈ N_i, v ∈ V_n (diag k) := by
      have hV_all : ∀ v ∈ N_i, ∃ N : ℕ, ∀ n ≥ N, v ∈ V_n n := fun v _ ↦ hV_n_mem v
      choose N_fn hN_fn using hV_all
      refine ⟨N_i.attach.sup (fun x ↦ N_fn x.1 x.2), fun k hk v hv ↦ ?_⟩
      exact hN_fn v hv (diag k) ((Finset.le_sup (f := fun x : N_i ↦ N_fn x.1 x.2)
        (Finset.mem_attach N_i ⟨v, hv⟩)).trans (hk.trans (hdiag_mono.id_le k)))
    obtain ⟨K_i, hK_i⟩ := hN_large
    have hi_V₀ : ∀ k ≥ K_i, i ∈ V₀ (diag k) := fun k hk ↦ by
      refine Finset.mem_filter.mpr ⟨hK_i k hk i (Finset.mem_insert_self i _), fun j hij ↦ ?_⟩
      obtain ⟨r, rfl⟩ := hverts ▸ T.mem_vertices_vertexLink_iff.mpr hij
      exact hK_i k hk (c r)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ r)))
    have hcurv_eq : ∀ n, discreteCurvature T (conformalScale (u_ext n t) l) i =
        2 * Real.pi - ∑ r : Fin m,
          triAngle (conformalScale (u_ext n t) l) i (c r) (c (cycNext hm0 r)) := fun n ↦
      discreteCurvature_eq_two_pi_sub_sum_cyclic (conformalScale_symm hl.symm _) hm c hc_inj
        hverts hadj_cyc
    have hcurv_lim_eq : discreteCurvature T (conformalScale (u_star t) l) i =
        2 * Real.pi - ∑ r : Fin m,
          triAngle (conformalScale (u_star t) l) i (c r) (c (cycNext hm0 r)) :=
      discreteCurvature_eq_two_pi_sub_sum_cyclic (conformalScale_symm hl.symm _) hm c hc_inj
        hverts hadj_cyc
    have hlim_sum : Tendsto (fun k ↦ discreteCurvature T (conformalScale (u_ext (diag k) t) l) i)
        atTop (𝓝 (discreteCurvature T (conformalScale (u_star t) l) i)) := by
      simp_rw [hcurv_eq, hcurv_lim_eq]
      refine tendsto_const_nhds.sub (tendsto_sum_finset Finset.univ _ _ fun r _ ↦ ?_)
      have htr := htri_c r
      exact tendsto_triAngle_conformalScale hl.symm (hl.pos_12 htr) (hl.pos_13 htr)
        (hl.pos_23 htr) (hu_star_tendsto t ht i) (hu_star_tendsto t ht (c r))
        (hu_star_tendsto t ht (c (cycNext hm0 r)))
    have hev_zero : ∀ᶠ k in atTop,
        discreteCurvature T (conformalScale (u_ext (diag k) t) l) i = 0 :=
      eventually_atTop.mpr ⟨K_i, fun k hk ↦ hucurv (diag k) t ht i (hi_V₀ k hk)⟩
    exact tendsto_nhds_unique hlim_sum (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
  have hu_star_ac : ∀ v : V, AbsolutelyContinuousOnInterval (fun t ↦ u_star t v) 0 δ := fun v ↦
    (Set.uIcc_of_le hδ_pos.le ▸ hu_star_lip v).absolutelyContinuousOnInterval
  have hae_diff_all : ∀ᵐ t : ℝ, t ∈ Set.Icc 0 δ →
      (t ∈ Set.Ioo 0 δ ∧ ∀ v : V, DifferentiableAt ℝ (fun s ↦ u_star s v) t) := by
    have hdiff_v : ∀ v : V, ∀ᵐ t : ℝ, t ∈ Set.Icc 0 δ →
        DifferentiableAt ℝ (fun s ↦ u_star s v) t :=
      fun v ↦ by simpa only [Set.uIcc_of_le hδ_pos.le] using (hu_star_ac v).ae_differentiableAt
    have hdiff_all : ∀ᵐ t : ℝ, ∀ v : V, t ∈ Set.Icc 0 δ →
        DifferentiableAt ℝ (fun s ↦ u_star s v) t :=
      ae_all_iff.mpr hdiff_v
    have hne_end : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ δ := by
      rw [ae_iff]
      have h0 : volume ({0} : Set ℝ) = 0 := measure_singleton 0
      have hδ' : volume ({δ} : Set ℝ) = 0 := measure_singleton δ
      have hset : ({t : ℝ | ¬ (t ≠ 0 ∧ t ≠ δ)} : Set ℝ) = {0} ∪ {δ} := by
        ext t; simp only [not_and, not_not, Set.mem_ofPred_eq, Set.mem_union,
          Set.mem_singleton_iff]; tauto
      rw [hset]
      exact measure_union_null h0 hδ'
    filter_upwards [hdiff_all, hne_end] with t hdt ⟨ht0, htδ⟩ htIcc
    exact ⟨⟨lt_of_le_of_ne htIcc.1 (Ne.symm ht0), lt_of_le_of_ne htIcc.2 htδ⟩,
      fun v ↦ hdt v htIcc⟩
  have hae_deriv_const : ∀ᵐ t : ℝ, t ∈ Set.Icc 0 δ →
      ∃ c_t : ℝ, ∀ v : V, HasDerivAt (fun s ↦ u_star s v) c_t t := by
    filter_upwards [hae_diff_all] with t ht_in htIcc
    obtain ⟨htIoo, hdiff⟩ := ht_in htIcc
    let d_t : V → ℝ := fun v ↦ deriv (fun s ↦ u_star s v) t
    have hstab_t := hstab (u_star t) fun v ↦ (hu_star_bdd t htIcc v).trans (by linarith)
    have hharm_t : ∀ i : V, IsWeightedHarmonicAt T.oneSkeleton
        (cotanWeight T (conformalScale (u_star t) l)) d_t i := fun i ↦ by
      rw [isWeightedHarmonicAt_iff]
      have hadm : IsStarAdmissible T l i (u_star t) :=
        isStarAdmissible_of_isPLMetric hl hstab_t.1 i
      have hcd := hasDerivAt_discreteCurvature_eq_neg_weightedLaplacian hl.symm (hlink i)
        hadm (hdiff i).hasDerivAt (fun j _ ↦ (hdiff j).hasDerivAt)
      have hev0 : (fun s ↦ discreteCurvature T (conformalScale (u_star s) l) i) =ᶠ[𝓝 t]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds htIoo] with s hs
        exact hu_star_curv s (Set.Ioo_subset_Icc_self hs) i
      have hd0 : HasDerivAt (fun s ↦ discreteCurvature T (conformalScale (u_star s) l) i) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev0
      linarith [hcd.unique hd0]
    have hd_bdd : ∃ B : ℝ, ∀ v : V, |d_t v| ≤ B := by
      refine ⟨1, fun v ↦ ?_⟩
      have hd := (hdiff v).hasDerivAt
      have h_ev : ∀ᶠ s in 𝓝 t, |u_star s v - u_star t v| ≤ |s - t| := by
        filter_upwards [isOpen_Ioo.mem_nhds htIoo] with s hs
        simpa [Real.dist_eq] using
          (hu_star_lip v).dist_le_mul s (Set.Ioo_subset_Icc_self hs) t htIcc
      have hslope : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h⁻¹ * (u_star (t + h) v - u_star t v)| ≤ 1 := by
        have h_nhds : ∀ᶠ h : ℝ in 𝓝 0, |u_star (t + h) v - u_star t v| ≤ |(t + h) - t| := by
          have hc : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
          rw [ContinuousAt, add_zero] at hc
          exact hc.eventually h_ev
        filter_upwards [nhdsWithin_le_nhds h_nhds, self_mem_nhdsWithin] with h hh hne
        rw [show (t + h) - t = h by ring] at hh
        rw [abs_mul, abs_inv]
        calc |h|⁻¹ * |u_star (t + h) v - u_star t v| ≤ |h|⁻¹ * |h| := by gcongr
          _ = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr hne)
      have htend : Tendsto (fun h : ℝ ↦ h⁻¹ * (u_star (t + h) v - u_star t v))
          (𝓝[≠] 0) (𝓝 (d_t v)) := by
        simpa [smul_eq_mul, d_t] using hasDerivAt_iff_tendsto_slope_zero.mp hd
      exact le_of_tendsto htend.abs hslope
    have hconst_dt := discrete_liouville_of_uniformlyDelaunay hsurf hφ hnd hstab_t.1 hstab_t.2.1
      hstab_t.2.2 hd_bdd hharm_t
    obtain v₀ := Classical.arbitrary V
    exact ⟨d_t v₀, fun v ↦ hconst_dt v v₀ ▸ (hdiff v).hasDerivAt⟩
  have hu_star_δ_const : ∀ i j : V, u_star δ i = u_star δ j := fun i j ↦ by
    have hac_sub : AbsolutelyContinuousOnInterval (fun t ↦ u_star t i - u_star t j) 0 δ :=
      (hu_star_ac i).sub (hu_star_ac j)
    have hae0 : ∀ᵐ t : ℝ, t ∈ Set.uIcc 0 δ →
        HasDerivAt (fun s ↦ u_star s i - u_star s j) 0 t := by
      rw [Set.uIcc_of_le hδ_pos.le]
      filter_upwards [hae_deriv_const] with t ht htIcc
      obtain ⟨c_t, hc_t⟩ := ht htIcc
      have hsub := (hc_t i).sub (hc_t j)
      rw [sub_self] at hsub
      exact hsub
    obtain ⟨C, hC⟩ := hac_sub.const_of_ae_hasDerivAt_zero hae0
    have h0 := hC 0 Set.left_mem_uIcc
    have hδ' := hC δ Set.right_mem_uIcc
    rw [hu_star_0 i, hu_star_0 j, sub_zero] at h0
    linarith
  obtain v₀ := Classical.arbitrary V
  let c : ℝ := u_star δ v₀
  have hc_bound : ∀ i : V, |ubar i - c| ≤ M - δ := fun i ↦ by
    have hlim : Tendsto (fun k ↦ |ubar i - u_ext (diag k) δ i|) atTop (𝓝 |ubar i - c|) := by
      have h1 := ((tendsto_const_nhds (x := ubar i)).sub
        (hu_star_tendsto δ ⟨hδ_pos.le, le_rfl⟩ i)).abs
      simpa only [c, hu_star_δ_const i v₀] using h1
    exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ hdiff_bound (diag k) i)
  have hex1 : ∃ v₁ : V, M - δ / 2 < ubar v₁ := by
    have hlt : s - δ / 2 < s := by linarith
    obtain ⟨y, ⟨v₁, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty u) hlt
    exact ⟨v₁, by dsimp only [ubar, c₀, M] at hy ⊢; linarith⟩
  have hex2 : ∃ v₂ : V, ubar v₂ < -M + δ / 2 := by
    have hlt : t < t + δ / 2 := by linarith
    obtain ⟨y, ⟨v₂, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty u) hlt
    exact ⟨v₂, by dsimp only [ubar, c₀, M] at hy ⊢; linarith⟩
  obtain ⟨v₁, hv₁⟩ := hex1
  obtain ⟨v₂, hv₂⟩ := hex2
  have hb1 := (abs_le.mp (hc_bound v₁)).2
  have hb2 := (abs_le.mp (hc_bound v₂)).1
  linarith

/-- Existential formulation of boundedness-to-rigidity: under the hypotheses of
`constant_of_bounded_conformal_factor`, there exists a constant `c : ℝ` such that `u v = c` for
every vertex `v : V`. -/
theorem exists_const_of_bounded_conformal_factor {V : Type*} {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ')
    {ε δ₁ : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (hudel : IsUniformlyDelaunay T (inducedMetric T φ) δ₁)
    (hdel' : IsDelaunay T (inducedMetric T φ')) {u : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ' a b = conformalScale u (inducedMetric T φ) a b)
    (hbdd : ∃ B : ℝ, ∀ v : V, |u v| ≤ B) :
    ∃ c : ℝ, ∀ v : V, u v = c := by
  have : Nonempty V := hφ.nonempty_vertices
  obtain v₀ := Classical.arbitrary V
  exact ⟨u v₀, fun v ↦
    constant_of_bounded_conformal_factor hsurf hφ hφ' hnd hudel hdel' hconf hbdd v v₀⟩

/-- Oscillation-bounded formulation of boundedness-to-rigidity: if `|u a - u b|` is uniformly
bounded over all vertex pairs `a, b : V`, then `u` is constant on `V`. -/
theorem constant_of_oscillation_bounded {V : Type*} {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ φ' : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) (hφ' : IsGeodesicEmbedding T φ')
    {ε δ₁ : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    (hudel : IsUniformlyDelaunay T (inducedMetric T φ) δ₁)
    (hdel' : IsDelaunay T (inducedMetric T φ')) {u : V → ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ' a b = conformalScale u (inducedMetric T φ) a b)
    (hosc : ∃ B : ℝ, ∀ a b : V, |u a - u b| ≤ B) :
    ∀ a b : V, u a = u b := by
  have : Nonempty V := hφ.nonempty_vertices
  obtain v₀ := Classical.arbitrary V
  obtain ⟨B, hB⟩ := hosc
  let φ'' : T.Realization → ℂ := fun x ↦ Real.exp (-u v₀) • φ' x
  have h_pos : (0 : ℝ) < Real.exp (-u v₀) := Real.exp_pos _
  let hhom : Homeomorph ℂ ℂ :=
    { toFun := fun z ↦ Real.exp (-u v₀) • z
      invFun := fun z ↦ Real.exp (u v₀) • z
      left_inv := fun z ↦ by
        dsimp only; rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
      right_inv := fun z ↦ by
        dsimp only; rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hφ'' : IsGeodesicEmbedding T φ'' := by
    refine ⟨hhom.isEmbedding.comp hφ'.isEmbedding, fun i j σ hij hσ hσ_eq ↦ ?_⟩
    rw [show φ'' '' closedSimplex T σ =
        (fun z : ℂ ↦ Real.exp (-u v₀) • z) '' (φ' '' closedSimplex T σ) from
      Set.image_comp (fun z : ℂ ↦ Real.exp (-u v₀) • z) φ' (closedSimplex T σ),
      hφ'.image_closedSimplex_edge hij hσ hσ_eq]
    ext z; constructor
    · rintro ⟨w, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
      refine ⟨a, b, ha, hb, hab, ?_⟩
      simp only [φ'', smul_add, smul_comm (Real.exp (-u v₀))]
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨a • φ' (T.vertex i) + b • φ' (T.vertex j), ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
      simp only [φ'', smul_add, smul_comm (Real.exp (-u v₀))]
  have hind'' : ∀ a b : V,
      inducedMetric T φ'' a b = Real.exp (-u v₀) * inducedMetric T φ' a b :=
    fun a b ↦ by
      simp only [inducedMetric_apply, φ'', ← smul_sub, norm_smul, Real.norm_of_nonneg h_pos.le]
  have hdel'' : IsDelaunay T (inducedMetric T φ'') := fun i j k₁ k₂ hne h1 h2 ↦ by
    have hang {p q r : V} : triAngle (inducedMetric T φ'') p q r =
        triAngle (inducedMetric T φ') p q r := by
      rw [triAngle_def, triAngle_def, triCosAngle_def, triCosAngle_def,
        hind'' p q, hind'' p r, hind'' q r]
      congr 1; field_simp
    rw [hang, hang]; exact hdel' i j k₁ k₂ hne h1 h2
  have hconf'' : ∀ a b : V, T.oneSkeleton.Adj a b →
      inducedMetric T φ'' a b = conformalScale (fun v ↦ u v - u v₀) (inducedMetric T φ) a b :=
    fun a b hab ↦ by
      rw [hind'', hconf a b hab, conformalScale_apply, conformalScale_apply,
        ← mul_assoc, ← Real.exp_add]
      congr 2; ring
  have hconst := constant_of_bounded_conformal_factor hsurf hφ hφ'' hnd hudel hdel'' hconf''
    ⟨B, fun v ↦ hB v v₀⟩
  exact fun a b ↦ sub_left_inj.mp (hconst a b)

end BoundedToRigid

end Papers.arxiv_2208_04304
