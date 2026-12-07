module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, Leonardo Colombo,
   "Variational problems on Riemannian manifolds with constrained accelerations",
   arXiv:2202.11600, https://arxiv.org/abs/2202.11600. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.CurveBienergy

import Papers.arxiv_2202_11600.Defs
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Continuity and Regularity Helpers for Sections Along Curves

Internal shared lemmas for `Papers.«arxiv-2202.11600»` establishing continuity and `C^k`
regularity of linear combinations, finite sums, and covariant derivatives of tangent vector fields
along curves `γ : ℝ → Q`.
-/

public section

open Bundle CovariantDerivative Filter Manifold Module Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2202_11600

section SectionAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]
  [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)]

omit [FiniteDimensional ℝ E] [T2Space Q] [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)] in
theorem contMDiffAt_curveVelocity_of_contMDiffAt {m : ℕ} (hm : 1 ≤ m)
    {γ : ℝ → Q} {r : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ((m : ℕ∞) + 1) γ r) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent m
      (fun q ↦ TotalSpace.mk' E (γ q) (curveVelocity I γ q)) r := by
  have hsurf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ((m : ℕ∞) + 1) (fun z : ℝ × ℝ ↦ γ z.2) (0, r) :=
    hγ.comp (0, r)
      (contMDiff_iff_contDiff.mpr (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))).contMDiffAt
  exact (contMDiffAt_curveVelocity_snd I (F := fun _ q ↦ γ q) hm hsurf).comp r
    (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := m) (0 : ℝ))).contMDiffAt

omit [FiniteDimensional ℝ E] [T2Space Q] [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)] in
theorem continuousOn_add_sectionAlong {γ : ℝ → Q}
    {W₁ W₂ : ∀ t : ℝ, TangentSpace I (γ t)} {s : Set ℝ}
    (hW₁ : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (W₁ t)) s)
    (hW₂ : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (W₂ t)) s) :
    ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (W₁ t + W₂ t)) s := by
  intro t₀ ht₀
  have h1 : ContinuousWithinAt (fun t ↦ TotalSpace.mk' E (γ t) (W₁ t)) s t₀ := hW₁ t₀ ht₀
  have h2 : ContinuousWithinAt (fun t ↦ TotalSpace.mk' E (γ t) (W₂ t)) s t₀ := hW₂ t₀ ht₀
  have hγ : ContinuousWithinAt γ s t₀ :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp_continuousWithinAt h1
  let e := trivializationAt E (TangentSpace I) (γ t₀)
  have hbase : γ t₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ t₀)
  have hsrc : TotalSpace.mk' E (γ t₀) (W₁ t₀) ∈ e.source := by
    rw [e.mem_source]; exact hbase
  have hsrc2 : TotalSpace.mk' E (γ t₀) (W₂ t₀) ∈ e.source := by
    rw [e.mem_source]; exact hbase
  have he1 : ContinuousWithinAt (fun t ↦ e (TotalSpace.mk' E (γ t) (W₁ t))) s t₀ :=
    ContinuousAt.comp_continuousWithinAt (g := e) (f := fun t ↦ TotalSpace.mk' E (γ t) (W₁ t))
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hsrc)) h1
  have he2 : ContinuousWithinAt (fun t ↦ e (TotalSpace.mk' E (γ t) (W₂ t))) s t₀ :=
    ContinuousAt.comp_continuousWithinAt (g := e) (f := fun t ↦ TotalSpace.mk' E (γ t) (W₂ t))
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hsrc2)) h2
  have hc1 := continuous_snd.continuousAt.comp_continuousWithinAt he1
  have hc2 := continuous_snd.continuousAt.comp_continuousWithinAt he2
  have hback :
      (fun t ↦ TotalSpace.mk' E (γ t) (e.symm (γ t) ((e (TotalSpace.mk' E (γ t) (W₁ t))).2 +
        (e (TotalSpace.mk' E (γ t) (W₂ t))).2)))
      =ᶠ[𝓝[s] t₀]
      fun t ↦ TotalSpace.mk' E (γ t) (W₁ t + W₂ t) := by
    filter_upwards [hγ.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hbase)] with t ht
    rw [← e.symmL_apply (R := ℝ) ht, map_add, e.symmL_apply (R := ℝ) ht,
      e.symmL_apply (R := ℝ) ht, e.symm_apply_apply_mk ht, e.symm_apply_apply_mk ht]
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hback.symm (hback.self_of_nhdsWithin ht₀).symm
  exact (e.continuousOn_symm.continuousAt
    ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hbase, trivial⟩)).comp_continuousWithinAt
    (hγ.prodMk (hc1.add hc2))

omit [FiniteDimensional ℝ E] [T2Space Q] [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)] in
theorem continuousOn_smul_sectionAlong {γ : ℝ → Q}
    {φ : ℝ → ℝ} {W : ∀ t : ℝ, TangentSpace I (γ t)} {s : Set ℝ}
    (hφ : ContinuousOn φ s)
    (hW : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (W t)) s) :
    ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (φ t • W t)) s := by
  intro t₀ ht₀
  have h1 : ContinuousWithinAt (fun t ↦ TotalSpace.mk' E (γ t) (W t)) s t₀ := hW t₀ ht₀
  have hγ : ContinuousWithinAt γ s t₀ :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp_continuousWithinAt h1
  let e := trivializationAt E (TangentSpace I) (γ t₀)
  have hbase : γ t₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ t₀)
  have hsrc : TotalSpace.mk' E (γ t₀) (W t₀) ∈ e.source := by
    rw [e.mem_source]; exact hbase
  have he1 : ContinuousWithinAt (fun t ↦ e (TotalSpace.mk' E (γ t) (W t))) s t₀ :=
    ContinuousAt.comp_continuousWithinAt (g := e) (f := fun t ↦ TotalSpace.mk' E (γ t) (W t))
      (e.continuousOn.continuousAt (e.open_source.mem_nhds hsrc)) h1
  have hc1 := continuous_snd.continuousAt.comp_continuousWithinAt he1
  have hback :
      (fun t ↦ TotalSpace.mk' E (γ t) (e.symm (γ t) (φ t • (e (TotalSpace.mk' E (γ t) (W t))).2)))
      =ᶠ[𝓝[s] t₀]
      fun t ↦ TotalSpace.mk' E (γ t) (φ t • W t) := by
    filter_upwards [hγ.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hbase)] with t ht
    rw [← e.symmL_apply (R := ℝ) ht, map_smul, e.symmL_apply (R := ℝ) ht,
      e.symm_apply_apply_mk ht]
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hback.symm (hback.self_of_nhdsWithin ht₀).symm
  exact (e.continuousOn_symm.continuousAt
    ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hbase, trivial⟩)).comp_continuousWithinAt
    (hγ.prodMk ((hφ t₀ ht₀).smul hc1))

omit [FiniteDimensional ℝ E] [T2Space Q] [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)] in
theorem continuousOn_sub_sectionAlong {γ : ℝ → Q}
    {W₁ W₂ : ∀ t : ℝ, TangentSpace I (γ t)} {s : Set ℝ}
    (hW₁ : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (W₁ t)) s)
    (hW₂ : ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (W₂ t)) s) :
    ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (W₁ t - W₂ t)) s :=
  (continuousOn_add_sectionAlong I hW₁
    (continuousOn_smul_sectionAlong I (φ := fun _ : ℝ ↦ (-1 : ℝ))
      (fun _ _ ↦ continuousWithinAt_const) hW₂)).congr
    fun t _ ↦ congrArg (TotalSpace.mk' E (γ t)) (by rw [sub_eq_add_neg, neg_one_smul])

omit [FiniteDimensional ℝ E] [T2Space Q] [RiemannianBundle (fun q : Q ↦ TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : Q ↦ TangentSpace I q)] in
theorem continuousOn_finset_sum_sectionAlong {ι : Type*} [Fintype ι] {γ : ℝ → Q}
    {W : ι → ∀ t : ℝ, TangentSpace I (γ t)} {s : Set ℝ}
    (hγ : ContinuousOn γ s)
    (hW : ∀ i : ι, ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (W i t)) s) :
    ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (∑ i : ι, W i t)) s := by
  classical
  have hset : ∀ A : Finset ι,
      ContinuousOn (fun t ↦ TotalSpace.mk' E (γ t) (∑ i ∈ A, W i t)) s := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro t₀ ht₀
      let e := trivializationAt E (TangentSpace I) (γ t₀)
      have hbase : γ t₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ t₀)
      have hback : (fun t ↦ TotalSpace.mk' E (γ t) (e.symm (γ t) (0 : E)))
          =ᶠ[𝓝[s] t₀] fun t ↦ TotalSpace.mk' E (γ t) (∑ i ∈ (∅ : Finset ι), W i t) := by
        filter_upwards [(hγ t₀ ht₀).preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hbase)]
          with t ht
        rw [← e.symmL_apply (R := ℝ) ht, map_zero, Finset.sum_empty]
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hback.symm
        (hback.self_of_nhdsWithin ht₀).symm
      exact (e.continuousOn_symm.continuousAt
        ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hbase, trivial⟩)).comp_continuousWithinAt
        ((hγ t₀ ht₀).prodMk (continuousWithinAt_const (b := (0 : E))))
    | @insert a A ha ih =>
      exact (continuousOn_add_sectionAlong I (hW a) ih).congr fun t _ ↦
        congrArg (TotalSpace.mk' E (γ t)) (Finset.sum_insert (f := fun i ↦ W i t) ha)
  exact hset Finset.univ

omit [T2Space Q] in
theorem contMDiffOn_alongCurveWithin_lc (n : ℕ∞)
    {γ : ℝ → Q} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (n + 1) (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent n
      (fun r ↦ TotalSpace.mk' E (γ r)
        (alongCurveWithin (leviCivitaConnection I Q) γ V s r)) s := by
  let _ : IsManifold I (n + 1) Q := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (n + 1 + 1) Q := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle (n + 1) E (TangentSpace I : Q → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact CovariantDerivative.contMDiffOn_alongCurveWithin (n := n) (leviCivitaConnection I Q) γ V
    (fun x ↦ contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
      (trivializationAt E (TangentSpace I) x).open_baseSet (by simp) (by simp)) hs hV

theorem contMDiffOn_open_bienergy_el_lift {γ : ℝ → Q} {W : Set ℝ} (hWo : IsOpen W)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 4 γ W) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (γ r) (acceleration (leviCivitaConnection I Q) γ r)) W ∧
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r)
        (alongCurve (leviCivitaConnection I Q) γ (acceleration (leviCivitaConnection I Q) γ) r)) W ∧
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurve (leviCivitaConnection I Q) γ
        (alongCurve (leviCivitaConnection I Q) γ
          (acceleration (leviCivitaConnection I Q) γ)) r)) W ∧
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (γ r) (curveBitension I (leviCivitaConnection I Q) γ r)) W := by
  let cov := leviCivitaConnection I Q
  have hvel : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocity I γ r)) W := fun r hr ↦
    (contMDiffAt_curveVelocity_of_contMDiffAt I (m := 3) (by norm_num)
      ((hγ r hr).contMDiffAt (hWo.mem_nhds hr))).contMDiffWithinAt
  have hA : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (γ r) (acceleration cov γ r)) W :=
    (contMDiffOn_alongCurveWithin_lc I 2 hWo.uniqueDiffOn hvel).congr fun r hr ↦ by
      rw [alongCurveWithin_of_mem_nhds _ _ _ (hWo.mem_nhds hr), acceleration_def]
  have hDA : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurve cov γ (acceleration cov γ) r)) W :=
    (contMDiffOn_alongCurveWithin_lc I 1 hWo.uniqueDiffOn hA).congr fun r hr ↦ by
      rw [alongCurveWithin_of_mem_nhds _ _ _ (hWo.mem_nhds hr)]
  have hD2A : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (γ r)
        (alongCurve cov γ (alongCurve cov γ (acceleration cov γ)) r)) W :=
    (contMDiffOn_alongCurveWithin_lc I 0 hWo.uniqueDiffOn hDA).congr fun r hr ↦ by
      rw [alongCurveWithin_of_mem_nhds _ _ _ (hWo.mem_nhds hr)]
  have hR := contMDiffOn_curvatureTensor_sectionAlong cov (hA.of_le zero_le_two)
    (hvel.of_le (by norm_num)) (hvel.of_le (by norm_num))
  have hsum : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (γ r)
        (alongCurve cov γ (alongCurve cov γ (acceleration cov γ)) r +
          cov.curvatureTensor (γ r) (acceleration cov γ r)
            (curveVelocity I γ r) (curveVelocity I γ r))) W :=
    contMDiffOn_zero_iff.mpr (continuousOn_add_sectionAlong I hD2A.continuousOn hR.continuousOn)
  exact ⟨hA, hDA, hD2A, hsum.congr fun _ _ ↦ by
    rw [curveBitension_eq_iterated_alongCurve_add_curvature cov]⟩

end SectionAlong

end Papers.arxiv_2202_11600
