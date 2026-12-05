module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esra Erkan, Kazuhiko Takano, Mehmet
   Gülbahar, "Locally Product-like Statistical Manifolds and Their Hypersurfaces",
   arXiv:2212.02862v1, https://arxiv.org/abs/2212.02862v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.PullbackConnection
public import Papers.arxiv_2212_02862.SubmanifoldDefs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Statistical Submanifolds: Induced Connection and Heredity

Pullback metric Leibniz rule, induced affine connection `∇` on an immersed submanifold,
smoothness, torsion-free heredity, conjugate-connection heredity `(∇*) = (∇)^*`, and
statistical submanifold heredity.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

section InducedConnection

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {J : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E_M] [FiniteDimensional ℝ E_N] in
/-- Differentiability of `y ↦ dι_y(Y y)` as a section of `ι *ᵖ TN`. -/
theorem mdifferentiableAt_mfderiv_comp (ι : C^∞⟮I, M; J, N⟯)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y : M ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (mfderiv I J ι y (Y y))) x := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let e_N := trivializationAt E_N (TangentSpace J) (ι x)
  have hmem_chart : ι x ∈ (chartAt H_N (ι x)).source := mem_chart_source H_N (ι x)
  have hmem_base : ι x ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace J) (ι x)
  let ψ : M → E_N := extChartAt J (ι x) ∘ ι
  have hι2 : ContMDiffAt I J 2 ι x := ι.contMDiff.contMDiffAt.of_le (by simp)
  have hψ : ContMDiffAt I 𝓘(ℝ, E_N) 2 ψ x :=
    (contMDiffAt_extChartAt' (I := J) (n := 2) hmem_chart).comp x hι2
  have hψY : MDifferentiableAt I 𝓘(ℝ, E_N) (fun y ↦ mvfderiv I ψ y (Y y)) x :=
    TauCeti.mdifferentiableAt_mvfderiv_apply hψ (by simp) hY
  have hev : (fun y : M ↦ (e_N ⟨ι y, mfderiv I J ι y (Y y)⟩).2) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I ψ y (Y y) := by
    filter_upwards [(ι.contMDiff.continuous.continuousAt).preimage_mem_nhds
        ((chartAt H_N (ι x)).open_source.mem_nhds hmem_chart),
      (ι.contMDiff.continuous.continuousAt).preimage_mem_nhds (e_N.open_baseSet.mem_nhds hmem_base)]
      with y hy_chart hy_base
    rw [← e_N.continuousLinearMapAt_apply_of_mem ℝ hy_base,
      TangentBundle.continuousLinearMapAt_trivializationAt hy_chart]
    exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hy_chart)
      (ι.contMDiff.mdifferentiable (by simp) y) (Y y)).symm
  let s : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (Y y)
  change MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
    (fun y ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s y)) x
  rw [mdifferentiableAt_section (IB := I) (F := E_N)
    (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) (s := s)]
  exact hψY.congr_of_eventuallyEq hev

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] in
/-- Pullback Leibniz rule for `gN` on differentiable sections of `ι *ᵖ TN`:
`v(gN(σ, τ)) = gN((ι^* ∇~)_v σ, τ) + gN(σ, (ι^* ∇~*)_v τ)`. -/
theorem mvfderiv_inner_pullback
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯)
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    {σ τ : Π x : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x}
    {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (σ y)) x)
    (hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (τ y)) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ gN.inner (ι y) (σ y) (τ y)) x v =
      gN.inner (ι x) (covN.pullback I ι σ x v) (τ x) +
        gN.inner (ι x) (σ x) ((gN.toNondegenerateMetric.conjugateConnection covN).pullback I ι
          τ x v) := by
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E_N (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E_N (TangentSpace J) (ι x)
  let b := Module.finBasis ℝ E_N
  let pb := covN.pullback I ι
  let covN' := gN.toNondegenerateMetric.conjugateConnection covN
  let pb' := covN'.pullback I ι
  have hxN : ι x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace J) (ι x)
  have hι_diff : MDiffAt ι x := ι.contMDiff.mdifferentiable (by simp) x
  have hconj := (gN.toNondegenerateMetric.areConjugateConnections_iff covN covN').mp
    (gN.toNondegenerateMetric.areConjugateConnections_conjugateConnection covN)
  let fr (i : Fin (Module.finrank ℝ E_N)) : Π z : N, TangentSpace J z := e.localFrame b i
  have hfr (i : Fin (Module.finrank ℝ E_N)) : MDiffAt (T% (fr i)) (ι x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hxN)
  let fr_pb (i : Fin (Module.finrank ℝ E_N)) :
      Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := fun y ↦ fr i (ι y)
  have hfr_pb (i : Fin (Module.finrank ℝ E_N)) :
      MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
        (fun y ↦ TotalSpace.mk' E_N
          (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (fr_pb i y)) x := by
    rw [mdifferentiableAt_section (IB := I) (F := E_N)
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) (s := fr_pb i)]
    exact (((mdifferentiableAt_section (IB := J) (F := E_N) (s := fr i)).mp (hfr i)).comp x
      hι_diff)
  let c (i : Fin (Module.finrank ℝ E_N)) (y : M) : ℝ :=
    b.coord i (e.continuousLinearMapAt ℝ (ι y) (σ y))
  let d (j : Fin (Module.finrank ℝ E_N)) (y : M) : ℝ :=
    b.coord j (e.continuousLinearMapAt ℝ (ι y) (τ y))
  have hc (i : Fin (Module.finrank ℝ E_N)) : MDiffAt (c i) x := by
    have hclm : MDiffAt (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (σ y)) x := by
      refine (((mdifferentiableAt_section (IB := I) (F := E_N)
          (s := σ)).mp hσ).congr_of_eventuallyEq ?_)
      filter_upwards [ι.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds hxN)] with y hy
      exact e.continuousLinearMapAt_apply_of_mem ℝ hy (σ y)
    exact (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x hclm
  have hd (j : Fin (Module.finrank ℝ E_N)) : MDiffAt (d j) x := by
    have hclm : MDiffAt (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (τ y)) x := by
      refine (((mdifferentiableAt_section (IB := I) (F := E_N)
          (s := τ)).mp hτ).congr_of_eventuallyEq ?_)
      filter_upwards [ι.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds hxN)] with y hy
      exact e.continuousLinearMapAt_apply_of_mem ℝ hy (τ y)
    exact (LinearMap.toContinuousLinearMap (b.coord j)).mdifferentiableAt.comp x hclm
  have hσ_ev : ∀ᶠ y in 𝓝 x, σ y = (∑ i, c i • fr_pb i) y := by
    filter_upwards [ι.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hxN)] with y hy
    simp only [Finset.sum_apply]
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (σ y)
  have hτ_ev : ∀ᶠ y in 𝓝 x, τ y = (∑ j, d j • fr_pb j) y := by
    filter_upwards [ι.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hxN)] with y hy
    simp only [Finset.sum_apply]
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (τ y)
  have hpbσ : (pb σ x v : TangentSpace J (ι x)) =
      ∑ i, (c i x • covN (fr i) (ι x) (mfderiv I J ι x v) +
        mvfderiv I (c i) x v • fr i (ι x)) := by
    have hterm (i) := (hc i).smul_section (hfr_pb i)
    have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
        (fun y ↦ TotalSpace.mk' E_N
          (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y
          ((∑ i, c i • fr_pb i) y)) x := by
      simpa [Finset.sum_apply] using MDifferentiableAt.sum_section (s := Finset.univ)
        fun i _ ↦ hterm i
    have h0 := congrArg (fun L : TangentSpace I x →L[ℝ]
        ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x ↦ (L v : TangentSpace J (ι x)))
      (pb.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hsum Filter.univ_mem hσ_ev)
    rw [TauCeti.Manifold.covariantDerivative_sum pb.isCovariantDerivativeOnUniv (Set.mem_univ x)
        fun i _ ↦ hterm i] at h0
    have hsumv : ((∑ i, pb (c i • fr_pb i) x) v : TangentSpace J (ι x)) =
        ∑ i, (pb (c i • fr_pb i) x v : TangentSpace J (ι x)) := by
      rw [FunLike.coe_sum, Finset.sum_apply]
    change (pb σ x v : TangentSpace J (ι x)) =
      ((∑ i, pb (c i • fr_pb i) x) v : TangentSpace J (ι x)) at h0
    rw [h0, hsumv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hleb := congrArg (fun L : TangentSpace I x →L[ℝ]
        ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x ↦ L v)
      (pb.isCovariantDerivativeOnUniv.leibniz (hfr_pb i) (hc i) (Set.mem_univ x))
    rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hleb
    let u1 : TangentSpace J (ι x) := pb (fr_pb i) x v
    change (pb (c i • fr_pb i) x v : TangentSpace J (ι x)) =
      c i x • u1 + mvfderiv I (c i) x v • fr i (ι x) at hleb
    have hu1 : u1 = covN (fr i) (ι x) (mfderiv I J ι x v) :=
      pullback_comp_apply covN ι hι_diff (hfr i) v
    rw [hleb, hu1]
  have hpbτ : (pb' τ x v : TangentSpace J (ι x)) =
      ∑ j, (d j x • covN' (fr j) (ι x) (mfderiv I J ι x v) +
        mvfderiv I (d j) x v • fr j (ι x)) := by
    have hterm (j) := (hd j).smul_section (hfr_pb j)
    have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
        (fun y ↦ TotalSpace.mk' E_N
          (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y
          ((∑ j, d j • fr_pb j) y)) x := by
      simpa [Finset.sum_apply] using MDifferentiableAt.sum_section (s := Finset.univ)
        fun j _ ↦ hterm j
    have h0 := congrArg (fun L : TangentSpace I x →L[ℝ]
        ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x ↦ (L v : TangentSpace J (ι x)))
      (pb'.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hτ hsum Filter.univ_mem hτ_ev)
    rw [TauCeti.Manifold.covariantDerivative_sum pb'.isCovariantDerivativeOnUniv (Set.mem_univ x)
        fun j _ ↦ hterm j] at h0
    have hsumv : ((∑ j, pb' (d j • fr_pb j) x) v : TangentSpace J (ι x)) =
        ∑ j, (pb' (d j • fr_pb j) x v : TangentSpace J (ι x)) := by
      rw [FunLike.coe_sum, Finset.sum_apply]
    change (pb' τ x v : TangentSpace J (ι x)) =
      ((∑ j, pb' (d j • fr_pb j) x) v : TangentSpace J (ι x)) at h0
    rw [h0, hsumv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hleb := congrArg (fun L : TangentSpace I x →L[ℝ]
        ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x ↦ L v)
      (pb'.isCovariantDerivativeOnUniv.leibniz (hfr_pb j) (hd j) (Set.mem_univ x))
    rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hleb
    let u1 : TangentSpace J (ι x) := pb' (fr_pb j) x v
    change (pb' (d j • fr_pb j) x v : TangentSpace J (ι x)) =
      d j x • u1 + mvfderiv I (d j) x v • fr j (ι x) at hleb
    have hu1 : u1 = covN' (fr j) (ι x) (mfderiv I J ι x v) :=
      pullback_comp_apply covN' ι hι_diff (hfr j) v
    rw [hleb, hu1]
  have hinner_fr (i j : Fin (Module.finrank ℝ E_N)) :
      MDiffAt (fun z ↦ gN.inner z (fr i z) (fr j z)) (ι x) := by
    have hg := ((gN.contMDiff (ι x)).mdifferentiableAt (by simp)).clm_bundle_apply₂
      (hfr i) (hfr j)
    exact ((mdifferentiableAt_totalSpace J _).mp hg).2
  have hfun_ev : (fun y ↦ gN.inner (ι y) (σ y) (τ y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, ∑ j, (c i y * d j y) * gN.inner (ι y) (fr i (ι y)) (fr j (ι y)) := by
    filter_upwards [hσ_ev, hτ_ev] with y hyσ hyτ
    have hyσ' : (σ y : TangentSpace J (ι y)) = ∑ i, c i y • fr i (ι y) := by
      rw [hyσ, Finset.sum_apply]; rfl
    have hyτ' : (τ y : TangentSpace J (ι y)) = ∑ j, d j y • fr j (ι y) := by
      rw [hyτ, Finset.sum_apply]; rfl
    conv_lhs => rw [hyσ', hyτ']
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun_ev.mvfderiv_eq]
  have hterm_diff (i j : Fin (Module.finrank ℝ E_N)) :
      MDiffAt (fun y ↦ (c i y * d j y) * gN.inner (ι y) (fr i (ι y)) (fr j (ι y))) x :=
    ((hc i).mul (hd j)).mul ((hinner_fr i j).comp x hι_diff)
  have hrow_diff (i : Fin (Module.finrank ℝ E_N)) :
      MDiffAt (fun y ↦ ∑ j, (c i y * d j y) * gN.inner (ι y) (fr i (ι y)) (fr j (ι y))) x := by
    have hs := HasMFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ (hterm_diff i j).hasMFDerivAt
    have hfun : (fun y ↦ ∑ j, (c i y * d j y) * gN.inner (ι y) (fr i (ι y)) (fr j (ι y))) =
        ∑ j, fun y ↦ (c i y * d j y) * gN.inner (ι y) (fr i (ι y)) (fr j (ι y)) := by
      ext y; simp only [Finset.sum_apply]
    rw [hfun]; exact hs.mdifferentiableAt
  have hsum1 : mvfderiv I
      (fun y ↦ ∑ i, ∑ j, (c i y * d j y) * gN.inner (ι y) (fr i (ι y)) (fr j (ι y))) x =
      ∑ i, mvfderiv I
        (fun y ↦ ∑ j, (c i y * d j y) * gN.inner (ι y) (fr i (ι y)) (fr j (ι y))) x :=
    TauCeti.mvfderiv_fun_sum fun i _ ↦ hrow_diff i
  rw [hsum1, FunLike.coe_sum, Finset.sum_apply]
  have hsum_ij (i : Fin (Module.finrank ℝ E_N)) :
      mvfderiv I (fun y ↦ ∑ j, (c i y * d j y) * gN.inner (ι y) (fr i (ι y)) (fr j (ι y))) x v =
        ∑ j, ((mvfderiv I (c i) x v * d j x + c i x * mvfderiv I (d j) x v) *
            gN.inner (ι x) (fr i (ι x)) (fr j (ι x)) +
          (c i x * d j x) * (gN.inner (ι x) (covN (fr i) (ι x) (mfderiv I J ι x v)) (fr j (ι x)) +
            gN.inner (ι x) (fr i (ι x)) (covN' (fr j) (ι x) (mfderiv I J ι x v)))) := by
    have h2 : mvfderiv I
        (fun y ↦ ∑ j, (c i y * d j y) * gN.inner (ι y) (fr i (ι y)) (fr j (ι y))) x =
        ∑ j, mvfderiv I (fun y ↦ (c i y * d j y) * gN.inner (ι y) (fr i (ι y)) (fr j (ι y))) x :=
      TauCeti.mvfderiv_fun_sum fun j _ ↦ hterm_diff i j
    rw [h2, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change mvfderiv I (fun y ↦ (c i * d j) y * ((fun z ↦ gN.inner z (fr i z) (fr j z)) ∘ ι) y)
        x v = _
    rw [mvfderiv_fun_mul ((hc i).mul (hd j)) ((hinner_fr i j).comp x hι_diff), add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      show mvfderiv I (c i * d j) x = c i x • mvfderiv I (d j) x + d j x • mvfderiv I (c i) x from
        mvfderiv_fun_mul (hc i) (hd j),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      mvfderiv_comp_apply x (hinner_fr i j) hι_diff v]
    have hcj := hconj (hfr i) (hfr j) (mfderiv I J ι x v)
    simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at hcj
    change ((c i x * d j x) * _ + gN.inner (ι x) (fr i (ι x)) (fr j (ι x)) * _) = _
    rw [hcj]; ring
  simp_rw [hsum_ij]
  have hσx : (σ x : TangentSpace J (ι x)) = ∑ i, c i x • fr i (ι x) := by
    rw [hσ_ev.self_of_nhds, Finset.sum_apply]; rfl
  have hτx : (τ x : TangentSpace J (ι x)) = ∑ j, d j x • fr j (ι x) := by
    rw [hτ_ev.self_of_nhds, Finset.sum_apply]; rfl
  have hpbσ' : (pb σ x v : TangentSpace J (ι x)) =
      ∑ i, (c i x • covN (fr i) (ι x) (mfderiv I J ι x v) +
        mvfderiv I (c i) x v • fr i (ι x)) := hpbσ
  have hpbτ' : (pb' τ x v : TangentSpace J (ι x)) =
      ∑ j, (d j x • covN' (fr j) (ι x) (mfderiv I J ι x v) +
        mvfderiv I (d j) x v • fr j (ι x)) := hpbτ
  conv_rhs =>
    rw [hpbσ', hpbτ', hσx, hτx]
    simp only [map_sum, sum_apply, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have hlin (i j : Fin (Module.finrank ℝ E_N)) :
      (mvfderiv I (c i) x v * d j x + c i x * mvfderiv I (d j) x v) *
          gN.inner (ι x) (fr i (ι x)) (fr j (ι x)) +
        c i x * d j x *
          (gN.inner (ι x) (covN (fr i) (ι x) (mfderiv I J ι x v)) (fr j (ι x)) +
            gN.inner (ι x) (fr i (ι x)) (covN' (fr j) (ι x) (mfderiv I J ι x v))) =
        (d j x * (c i x * gN.inner (ι x) (covN (fr i) (ι x) (mfderiv I J ι x v)) (fr j (ι x))) +
          d j x * (mvfderiv I (c i) x v * gN.inner (ι x) (fr i (ι x)) (fr j (ι x)))) +
        (d j x * (c i x * gN.inner (ι x) (fr i (ι x)) (covN' (fr j) (ι x) (mfderiv I J ι x v))) +
          mvfderiv I (d j) x v * (c i x * gN.inner (ι x) (fr i (ι x)) (fr j (ι x)))) := by ring
  simp_rw [hlin, Finset.sum_add_distrib]
  have hsw : (∑ i, ∑ j, d j x * (c i x * gN.inner (ι x) (fr i (ι x))
        (covN' (fr j) (ι x) (mfderiv I J ι x v)))) =
      ∑ j, ∑ i, d j x * (c i x * gN.inner (ι x) (fr i (ι x))
        (covN' (fr j) (ι x) (mfderiv I J ι x v))) := Finset.sum_comm
  have h1 : (∑ i, ∑ j, d j x * (c i x *
        gN.inner (ι x) (covN (fr i) (ι x) (mfderiv I J ι x v)) (fr j (ι x)))) =
      ∑ j, ∑ i, d j x * (c i x *
        gN.inner (ι x) (covN (fr i) (ι x) (mfderiv I J ι x v)) (fr j (ι x))) := Finset.sum_comm
  have h2 : (∑ i, ∑ j, d j x * (mvfderiv I (c i) x v *
        gN.inner (ι x) (fr i (ι x)) (fr j (ι x)))) =
      ∑ j, ∑ i, d j x * (mvfderiv I (c i) x v *
        gN.inner (ι x) (fr i (ι x)) (fr j (ι x))) := Finset.sum_comm
  have h4 : (∑ i, ∑ j, mvfderiv I (d j) x v * (c i x *
        gN.inner (ι x) (fr i (ι x)) (fr j (ι x)))) =
      ∑ j, ∑ i, mvfderiv I (d j) x v * (c i x *
        gN.inner (ι x) (fr i (ι x)) (fr j (ι x))) := Finset.sum_comm
  rw [h1, h2, hsw, h4]

/-- Induced affine connection `∇` on `M` from `covN`: `∇_X Y = (∇~_X (dι(Y)))^⊤`. -/
def inducedCov (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) :
    CovariantDerivative I E_M (fun x : M ↦ TangentSpace I x) where
  toFun Y x := (tanProj gN ι hinj x).comp
    ((covN.pullback I ι)
      (fun y : M ↦ (mfderiv I J ι y (Y y) :
        ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x)
  isCovariantDerivativeOnUniv :=
    let pb := covN.pullback I ι
    { add := fun {Y Z x} hY hZ _ ↦ by
        let dY : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
          fun y ↦ mfderiv I J ι y (Y y)
        let dZ : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
          fun y ↦ mfderiv I J ι y (Z y)
        let dYZ : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
          fun y ↦ mfderiv I J ι y ((Y + Z) y)
        have hY' : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
            (fun y ↦ TotalSpace.mk' E_N
              (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (dY y)) x :=
          mdifferentiableAt_mfderiv_comp ι hY
        have hZ' : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
            (fun y ↦ TotalSpace.mk' E_N
              (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (dZ y)) x :=
          mdifferentiableAt_mfderiv_comp ι hZ
        have hsum : dYZ = dY + dZ := funext fun y ↦ map_add (mfderiv I J ι y) (Y y) (Z y)
        ext u
        simp only [add_apply]
        let a : TangentSpace J (ι x) := pb dY x u
        let b : TangentSpace J (ι x) := pb dZ x u
        have hab : (pb (dY + dZ) x u : TangentSpace J (ι x)) = a + b := by
          rw [pb.isCovariantDerivativeOnUniv.add hY' hZ' (Set.mem_univ x)]
          rfl
        change tanProj gN ι hinj x (pb dYZ x u) =
          tanProj gN ι hinj x a + tanProj gN ι hinj x b
        rw [hsum, hab, map_add]
      leibniz := fun {Y f x} hY hf _ ↦ by
        let dY : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
          fun y ↦ mfderiv I J ι y (Y y)
        let dfY : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
          fun y ↦ mfderiv I J ι y ((f • Y) y)
        have hY' : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
            (fun y ↦ TotalSpace.mk' E_N
              (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (dY y)) x :=
          mdifferentiableAt_mfderiv_comp ι hY
        have hsmul : dfY = f • dY := funext fun y ↦ map_smul (mfderiv I J ι y) (f y) (Y y)
        ext u
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
        let a : TangentSpace J (ι x) := pb dY x u
        let b : TangentSpace J (ι x) := mfderiv I J ι x (Y x)
        have hab : (pb (f • dY) x u : TangentSpace J (ι x)) =
            f x • a + mvfderiv I f x u • b := by
          rw [pb.isCovariantDerivativeOnUniv.leibniz hY' hf (Set.mem_univ x)]
          rfl
        change tanProj gN ι hinj x (pb dfY x u) =
          f x • tanProj gN ι hinj x a + mvfderiv I f x u • Y x
        rw [hsmul, hab, map_add, map_smul, map_smul, tanProj_mfderiv] }

/-- Pointwise evaluation of `inducedCov`. -/
theorem inducedCov_apply
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (Y : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    inducedCov gN ι hinj covN Y x u =
      tanProj gN ι hinj x ((covN.pullback I ι)
        (fun y : M ↦ (mfderiv I J ι y (Y y) :
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x u) := by
  rw [inducedCov]; rfl

/-- Smoothness of `inducedCov` when `covN` is `C^∞`. -/
instance instContMDiffCovariantDerivativeInducedCov
    [T2Space M] [T2Space N]
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative covN ∞] :
    ContMDiffCovariantDerivative (inducedCov gN ι hinj covN) ∞ where
  contMDiff.contMDiff {Y} hY := by
    let pb := covN.pullback I ι
    rw [contMDiffOn_univ] at hY ⊢
    have hY' : CMDiff ∞ (T% Y) := by simpa using hY
    have hdY := contMDiff_mfderiv_comp_section ι hY'
    have hpb : ContMDiff I (I.prod 𝓘(ℝ, E_M →L[ℝ] E_N)) ∞
        (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] E_N)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ]
            ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x
          (pb (fun y ↦ mfderiv I J ι y (Y y)) x)) :=
      contMDiffOn_univ.mp <|
        (ContMDiffCovariantDerivative.contMDiff (k := ∞)).contMDiff
          (contMDiffOn_univ.mpr hdY)
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E_M) (V := TangentSpace I)
      (G := E_M) (W := TangentSpace I) (fun x ↦ inducedCov gN ι hinj covN Y x)).2
      fun _ hX ↦ ?_
    exact (contMDiff_tanProj_apply gN ι hinj (hpb.clm_bundle_apply hX)).congr fun x ↦
      congrArg (TotalSpace.mk' E_M x) (inducedCov_apply gN ι hinj covN Y x _).symm

/-- Pullback connection torsion-freeness identity on pushed-forward tangent vector fields:
`(ι^* ∇~)_X (dι(Y)) - (ι^* ∇~)_Y (dι(X)) = dι([X, Y])`. -/
theorem pullback_mfderiv_sub_comm (ι : C^∞⟮I, M; J, N⟯)
    {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    (htor : covN.IsTorsionFree)
    {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (covN.pullback I ι)
        (fun y : M ↦ (mfderiv I J ι y (Y y) :
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x (X x) -
      (covN.pullback I ι)
        (fun y : M ↦ (mfderiv I J ι y (X y) :
          ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x (Y x) =
      mfderiv I J ι x (mlieBracket I X Y x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E_N (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let e_N := trivializationAt E_N (TangentSpace J) (ι x)
  have hmem_chart : ι x ∈ (chartAt H_N (ι x)).source := mem_chart_source H_N (ι x)
  have hmem_base : ι x ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace J) (ι x)
  have hmem_ext : ι x ∈ (extChartAt J (ι x)).source := by rwa [extChartAt_source]
  let ψ : M → E_N := extChartAt J (ι x) ∘ ι
  have hψ : ContMDiffAt I 𝓘(ℝ, E_N) ∞ ψ x :=
    (contMDiffAt_extChartAt' (I := J) (n := ∞) hmem_chart).comp x ι.contMDiff.contMDiffAt
  have hlie := mvfderiv_mlieBracket hψ (by simp : minSmoothness ℝ 2 ≤ ∞) hX hY
  have hcomm := christoffelMap_comm htor (Module.finBasis ℝ E_N) (ι x) hmem_ext
    (mvfderiv I ψ x (Y x)) (mvfderiv I ψ x (X x))
  have hι_diff : MDiffAt ι x := ι.contMDiff.mdifferentiable (by simp) x
  have heq_f {Z : Π y : M, TangentSpace I y} :
      (fun y ↦ e_N.continuousLinearMapAt ℝ (ι y) (mfderiv I J ι y (Z y))) =ᶠ[𝓝 x]
        fun y ↦ mvfderiv I ψ y (Z y) := by
    filter_upwards [ι.contMDiff.continuous.continuousAt.preimage_mem_nhds
        ((chartAt H_N (ι x)).open_source.mem_nhds hmem_chart)] with
        y hy_chart
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hy_chart]
    exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hy_chart)
      (ι.contMDiff.mdifferentiable (by simp) y) (Z y)).symm
  have hclm {Z : Π y : M, TangentSpace I y} (hZ : MDiffAt (T% Z) x) (u : TangentSpace I x) :
      e_N.continuousLinearMapAt ℝ (ι x)
          ((covN.pullback I ι)
            (fun y : M ↦ (mfderiv I J ι y (Z y) :
              ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) x u) =
        mvfderiv I (fun y ↦ mvfderiv I ψ y (Z y)) x u +
          christoffelMap (Module.finBasis ℝ E_N)
            (covN.isCovariantDerivativeOn (s := e_N.baseSet)) (ι x)
            (mvfderiv I ψ x (Z x)) (mvfderiv I ψ x u) := by
    let dZ : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
      fun y ↦ mfderiv I J ι y (Z y)
    have hdZ : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N))
        (fun y ↦ TotalSpace.mk' E_N
          (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (dZ y)) x :=
      mdifferentiableAt_mfderiv_comp ι hZ
    have hc := continuousLinearMapAt_pullback_tangentSpace_apply covN ι e_N hmem_base hι_diff hdZ u
    have hev : (fun y ↦ e_N.continuousLinearMapAt ℝ (ι y) (dZ y)) =ᶠ[𝓝 x]
        fun y ↦ mvfderiv I ψ y (Z y) := heq_f (Z := Z)
    have hevx : e_N.continuousLinearMapAt ℝ (ι x) (dZ x) = mvfderiv I ψ x (Z x) :=
      hev.self_of_nhds
    change e_N.continuousLinearMapAt ℝ (ι x) ((covN.pullback I ι) dZ x u) =
      mvfderiv I (fun y ↦ e_N.continuousLinearMapAt ℝ (ι y) (dZ y)) x u +
        christoffelMap (Module.finBasis ℝ E_N)
          (covN.isCovariantDerivativeOn (s := e_N.baseSet)) (ι x)
          (e_N.continuousLinearMapAt ℝ (ι x) (dZ x))
          (e_N.continuousLinearMapAt ℝ (ι x) (mfderiv I J ι x u)) at hc
    rw [hev.mvfderiv_eq, hevx] at hc
    have hmf : e_N.continuousLinearMapAt ℝ (ι x) (mfderiv I J ι x u) = mvfderiv I ψ x u := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt hmem_chart]
      exact (mfderiv_comp_apply x (mdifferentiableAt_extChartAt hmem_chart) hι_diff u).symm
    change e_N.continuousLinearMapAt ℝ (ι x) ((covN.pullback I ι) dZ x u) = _
    rw [hc, hmf]
  have hcomp_lie : e_N.continuousLinearMapAt ℝ (ι x)
      (mfderiv I J ι x (mlieBracket I X Y x)) = mvfderiv I ψ x (mlieBracket I X Y x) := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hmem_chart]
    exact (mfderiv_comp_apply x (mdifferentiableAt_extChartAt hmem_chart) hι_diff
      (mlieBracket I X Y x)).symm
  let dX : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (X y)
  let dY : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (Y y)
  let a : TangentSpace J (ι x) := (covN.pullback I ι) dY x (X x)
  let b : TangentSpace J (ι x) := (covN.pullback I ι) dX x (Y x)
  apply (e_N.continuousLinearEquivAt ℝ (ι x) hmem_base).injective
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem_base]
  change e_N.continuousLinearMapAt ℝ (ι x) (a - b) =
    e_N.continuousLinearMapAt ℝ (ι x) (mfderiv I J ι x (mlieBracket I X Y x))
  rw [map_sub]
  dsimp only [a, b, dX, dY]
  rw [hclm hY (X x), hclm hX (Y x), hcomm, hcomp_lie, hlie]
  abel

/-- If `covN` is torsion-free, then `inducedCov` is torsion-free. -/
theorem isTorsionFree_inducedCov
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    (htor : covN.IsTorsionFree) :
    (inducedCov gN ι hinj covN).IsTorsionFree := by
  rw [CovariantDerivative.isTorsionFree_iff]
  intro X Y x hX hY
  let dX : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (X y)
  let dY : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (Y y)
  let a : TangentSpace J (ι x) := (covN.pullback I ι) dY x (X x)
  let b : TangentSpace J (ι x) := (covN.pullback I ι) dX x (Y x)
  change tanProj gN ι hinj x a - tanProj gN ι hinj x b = mlieBracket I X Y x
  have hsub : a - b = mfderiv I J ι x (mlieBracket I X Y x) :=
    pullback_mfderiv_sub_comm ι htor hX hY
  rw [← map_sub, hsub, tanProj_mfderiv]

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] in
/-- Pullback of `covN.addOneForm B` shifts `covN.pullback I ι` by `B (ι x) (s x) (dι_x u)`. -/
theorem pullback_addOneForm_apply (ι : C^∞⟮I, M; J, N⟯)
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    (B : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] TangentSpace J y)
    (s : Π x : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x)
    (x : M) (u : TangentSpace I x) :
    ((covN.addOneForm B).pullback I ι) s x u =
      show ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x from
        (@id (TangentSpace J (ι x)) (covN.pullback I ι s x u) +
          B (ι x) (s x) (mfderiv I J ι x u)) := by
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E_N (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E_N (TangentSpace J) (ι x)
  let b := Module.finBasis ℝ E_N
  have hxN : ι x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace J) (ι x)
  rw [CovariantDerivative.pullback_def, CovariantDerivative.pullback_def]
  let base : TangentSpace J (ι x) := (e.symmL ℝ (ι x))
    (mvfderiv I (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (s y)) x u)
  let lhs : TangentSpace J (ι x) := TauCeti.Manifold.christoffelForm b
    ((covN.addOneForm B).isCovariantDerivativeOn (s := e.baseSet)) (ι x) (s x) (mfderiv I J ι x u)
  let rhs₁ : TangentSpace J (ι x) := TauCeti.Manifold.christoffelForm b
    (covN.isCovariantDerivativeOn (s := e.baseSet)) (ι x) (s x) (mfderiv I J ι x u)
  let rhs₂ : TangentSpace J (ι x) := B (ι x) (s x) (mfderiv I J ι x u)
  change base + lhs = (base + rhs₁) + rhs₂
  rw [add_assoc]
  congr 1
  dsimp only [lhs, rhs₁, rhs₂]
  rw [TauCeti.Manifold.christoffelForm_apply b
      ((covN.addOneForm B).isCovariantDerivativeOn (s := e.baseSet)) hxN (s x),
    TauCeti.Manifold.christoffelForm_apply b
      (covN.isCovariantDerivativeOn (s := e.baseSet)) hxN (s x)]
  simp only [CovariantDerivative.addOneForm_apply, add_apply, smul_add, Finset.sum_add_distrib,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  congr 1
  have hsum : ∑ i, e.localFrameCoeff J b i (ι x) (s x) • e.localFrame b i (ι x) = s x := by
    let sx : TangentSpace J (ι x) := s x
    change ∑ i, e.localFrameCoeff J b i (ι x) sx • e.localFrame b i (ι x) = sx
    have h := e.eq_sum_localFrameCoeff_smul (I := J) (b := b)
      (s := FiberBundle.extend (E := TangentSpace J) E_N sx) hxN
    have hext : FiberBundle.extend (E := TangentSpace J) E_N sx (ι x) = sx :=
      FiberBundle.extend_apply_self E_N sx
    simp only [hext] at h
    exact h.symm
  conv_rhs => rw [← hsum, map_sum]
  simp only [map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]

/-- The induced connection of `covN*` is the `gM`-conjugate of the induced connection of `covN`. -/
theorem inducedCov_conjugateConnection
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)) :
    inducedCov gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) =
      (inducedMetric gN ι hinj).toNondegenerateMetric.conjugateConnection
        (inducedCov gN ι hinj covN) := by
  let gM := inducedMetric gN ι hinj
  let covM := inducedCov gN ι hinj covN
  let B := gN.toNondegenerateMetric.conjugateDiffOneForm covN
  let BM := gM.toNondegenerateMetric.conjugateDiffOneForm covM
  have hB (x : M) (w v : TangentSpace I x) :
      tanProj gN ι hinj x (B (ι x) (mfderiv I J ι x w) (mfderiv I J ι x v)) = BM x w v := by
    rw [← sub_eq_zero]
    refine (gM.toNondegenerateMetric.nondegenerate x).2 _ fun u ↦ ?_
    change (gM.toNondegenerateMetric x) u
      (tanProj gN ι hinj x (B (ι x) (mfderiv I J ι x w) (mfderiv I J ι x v)) - BM x w v) = 0
    rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_sub,
      inner_inducedMetric_tanProj_right]
    have hBM : gM.inner x u (BM x w v) =
        covM.derivBilinearTensor gM.toNondegenerateMetric x u w v := by
      have h := gM.toNondegenerateMetric.apply_conjugateDiffOneForm covM x u w v
      simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at h
      exact h
    let U : Π y : M, TangentSpace I y := FiberBundle.extend E_M u
    let W : Π y : M, TangentSpace I y := FiberBundle.extend E_M w
    have hU : MDiffAt (T% U) x := FiberBundle.mdifferentiableAt_extend I E_M u
    have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E_M w
    have hmv : mvfderiv I (fun y ↦ gM.inner y (U y) (W y)) x v =
        gM.inner x (covM U x v) w + gM.inner x u (covM W x v) +
          gN.inner (ι x) (mfderiv I J ι x u)
            (B (ι x) (mfderiv I J ι x w) (mfderiv I J ι x v)) := by
      have hfun : (fun y ↦ gM.inner y (U y) (W y)) =
          fun y ↦ gN.inner (ι y) (mfderiv I J ι y (U y)) (mfderiv I J ι y (W y)) :=
        funext fun y ↦ inducedMetric_inner gN ι hinj y (U y) (W y)
      rw [hfun]
      let dU : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
        fun y ↦ mfderiv I J ι y (U y)
      let dW : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
        fun y ↦ mfderiv I J ι y (W y)
      have hm := mvfderiv_inner_pullback gN ι covN (σ := dU) (τ := dW)
        (mdifferentiableAt_mfderiv_comp ι hU) (mdifferentiableAt_mfderiv_comp ι hW) v
      let pU : TangentSpace J (ι x) := (covN.pullback I ι) dU x v
      let pW : TangentSpace J (ι x) := (covN.pullback I ι) dW x v
      let du : TangentSpace J (ι x) := dU x
      let dw : TangentSpace J (ι x) := dW x
      have hdu : du = mfderiv I J ι x u := by
        dsimp only [du, dU, U]; rw [FiberBundle.extend_apply_self]
      have hdw : dw = mfderiv I J ι x w := by
        dsimp only [dw, dW, W]; rw [FiberBundle.extend_apply_self]
      rw [hm, ContMDiffNondegenerateMetric.conjugateConnection_def,
        pullback_addOneForm_apply ι covN B dW x v, map_add]
      change gN.inner (ι x) pU dw +
          (gN.inner (ι x) du pW + gN.inner (ι x) du (B (ι x) dw (mfderiv I J ι x v))) = _
      rw [hdu, hdw, ← inner_inducedMetric_tanProj_left gN ι hinj,
        ← inner_inducedMetric_tanProj_right gN ι hinj]
      change gM.inner x (covM U x v) w + (gM.inner x u (covM W x v) + _) = _
      ring
    have hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        MDiffAt (fun y ↦ gM.toNondegenerateMetric y (σ y) (τ y)) x :=
      fun _ _ ↦ gM.toNondegenerateMetric.mdifferentiableAt_apply
    rw [hBM, covM.derivBilinearTensor_apply_eq_extend hb]
    simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    change gN.inner (ι x) (mfderiv I J ι x u) (B (ι x) (mfderiv I J ι x w) (mfderiv I J ι x v)) -
      (mvfderiv I (fun y ↦ gM.inner y (U y) (W y)) x v -
        gM.inner x (covM U x v) w - gM.inner x u (covM W x v)) = 0
    linarith
  ext Z x v
  let dZ : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (Z y)
  let pZ : TangentSpace J (ι x) := (covN.pullback I ι) dZ x v
  let dz : TangentSpace J (ι x) := dZ x
  rw [inducedCov_apply, ContMDiffNondegenerateMetric.conjugateConnection_def]
  change tanProj gN ι hinj x (((covN.addOneForm B).pullback I ι) dZ x v) = _
  rw [pullback_addOneForm_apply ι covN B dZ x v, map_add]
  change tanProj gN ι hinj x pZ + tanProj gN ι hinj x (B (ι x) dz (mfderiv I J ι x v)) = _
  rw [show dz = mfderiv I J ι x (Z x) from rfl, hB, ← inducedCov_apply,
    gM.toNondegenerateMetric.conjugateConnection_apply]

/-- Heredity of statistical structure: if `(N, gN, covN)` is statistical, then `(M, gM, ∇)` is a
statistical submanifold. -/
theorem isStatisticalConnection_inducedCov
    (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
    {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    (hstat : gN.toNondegenerateMetric.IsStatisticalConnection covN) :
    (inducedMetric gN ι hinj).toNondegenerateMetric.IsStatisticalConnection
      (inducedCov gN ι hinj covN) := by
  have htor : (inducedCov gN ι hinj covN).IsTorsionFree :=
    isTorsionFree_inducedCov gN ι hinj hstat.isTorsionFree
  have hDualStat := (gN.toNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff
    covN).mpr hstat
  have htorDual : ((inducedMetric gN ι hinj).toNondegenerateMetric.conjugateConnection
      (inducedCov gN ι hinj covN)).IsTorsionFree := by
    rw [← inducedCov_conjugateConnection gN ι hinj covN]
    exact isTorsionFree_inducedCov gN ι hinj hDualStat.isTorsionFree
  rw [ContMDiffNondegenerateMetric.isStatisticalConnection_iff]
  have hcod := ((inducedMetric gN ι hinj).toNondegenerateMetric
    |>.isTorsionFree_conjugateConnection_iff_isCodazziPair htor).mp htorDual
  exact ⟨htor, hcod⟩

end InducedConnection

end Papers.arxiv_2212_02862

end
