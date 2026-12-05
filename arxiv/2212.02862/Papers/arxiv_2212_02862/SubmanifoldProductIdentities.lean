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

public import Papers.arxiv_2212_02862.SubmanifoldDecomp

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Statistical Submanifolds: `Takano:thm:1`, `Takano:lemma:6`, `Takano:lemma:7`, `Takano:cor:2`

Section 3 of Erkan--Takano--Gülbahar (`main.tex:315–437`): `pullback_F_apply`; `Takano:thm:1`
(`thm_1_forward`, `submF_almostProductLikeStructure`, `thm_1_counterexample`,
`standing_submanifold_witness`, `thm_1_literal_disproof`, and sharp repairs
`isAlmostProductLike_submF_iff_submT_submH_eq_zero`,
`isAlmostProductLike_submF_iff_of_FStar_eq_F`, `submH_eq_zero_or_submT_normal_eq_zero_of_codimOne`);
`Takano:lemma:6` (`main.tex:389–391`); and `Takano:lemma:7` / `Takano:cor:2` (`main.tex:393–437`,
noting `main.tex:414` proof sign typo).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02862

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold Topology

/-! ### 1. Pullback Parallelism Helper -/

section PullbackParallelism

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {J : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] in
private theorem pullback_frame_expand (ι : C^∞⟮I, M; J, N⟯)
    (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
    {x : M} {fr : Fin (Module.finrank ℝ E_N) → Π z : N, TangentSpace J z}
    (hfr : ∀ i, MDiffAt (T% (fr i)) (ι x))
    {c : Fin (Module.finrank ℝ E_N) → M → ℝ} (hc : ∀ i, MDiffAt (c i) x)
    {Z : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y}
    (hZ : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (Z y)) x)
    (hZ_ev : ∀ᶠ y in 𝓝 x, Z y = (∑ i, c i • (fun y : M ↦
      (fr i (ι y) : ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y))) y)
    (u : TangentSpace I x) :
    ((covN.pullback I ι) Z x u : TangentSpace J (ι x)) =
      ∑ i, (c i x • covN (fr i) (ι x) (mfderiv I J ι x u) + mvfderiv I (c i) x u • fr i (ι x)) := by
  let pb := covN.pullback I ι
  have hι_diff : MDiffAt ι x := ι.contMDiff.mdifferentiable (by simp) x
  let fr_pb (i) (y : M) : ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := fr i (ι y)
  have hfr_pb (i) : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (fr_pb i y)) x :=
    (mdifferentiableAt_section (IB := I) (F := E_N) (E := (ι : M → N) *ᵖ
      (TangentSpace J : N → Type _)) (s := fr_pb i)).2 (((mdifferentiableAt_section
        (IB := J) (F := E_N) (s := fr i)).mp (hfr i)).comp x hι_diff)
  have hterm (i) := (hc i).smul_section (hfr_pb i)
  have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y ((∑ i, c i • fr_pb i) y)) x := by
    simpa [Finset.sum_apply] using
      MDifferentiableAt.sum_section (s := Finset.univ) fun i _ ↦ hterm i
  have h0 := congrArg (fun L : TangentSpace I x →L[ℝ]
      ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x ↦ (L u : TangentSpace J (ι x)))
    (pb.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hZ hsum Filter.univ_mem hZ_ev)
  rw [TauCeti.Manifold.covariantDerivative_sum pb.isCovariantDerivativeOnUniv (Set.mem_univ x)
    fun i _ ↦ hterm i] at h0
  rw [h0]; simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hleb := congrArg (fun L : TangentSpace I x →L[ℝ]
      ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) x ↦ L u)
    (pb.isCovariantDerivativeOnUniv.leibniz (hfr_pb i) (hc i) (Set.mem_univ x))
  rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hleb
  let u1 : TangentSpace J (ι x) := pb (fr_pb i) x u
  change (pb (c i • fr_pb i) x u : TangentSpace J (ι x)) =
    c i x • u1 + mvfderiv I (c i) x u • fr i (ι x) at hleb
  rw [hleb, show u1 = covN (fr i) (ι x) (mfderiv I J ι x u) from
    pullback_comp_apply covN ι hι_diff (hfr i) u]

omit [FiniteDimensional ℝ E_M] [IsManifold I ∞ M] in
/-- When `(N, gN, covN, S)` is locally product-like (`∇~ F = 0`), `covN.pullback I ι` commutes
with `x ↦ S.F (ι x)` on differentiable pullback sections. -/
theorem pullback_F_apply (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
    (ι : C^∞⟮I, M; J, N⟯) (S : AlmostProductLikeStructure J N gN)
    {covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y)}
    (hloc : IsLocallyProductLike S covN) {W : Π y : M, TangentSpace J (ι y)} {x : M}
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (W y)) x) (u : TangentSpace I x) :
    ((covN.pullback I ι) (fun y ↦ S.F (ι y) (W y)) x u : TangentSpace J (ι x)) =
      S.F (ι x) ((covN.pullback I ι) (fun y ↦ W y) x u) := by
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E_N (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let e := trivializationAt E_N (TangentSpace J) (ι x); let b := Module.finBasis ℝ E_N
  have hxN := FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace J) (ι x)
  have hnbhd : ι ⁻¹' e.baseSet ∈ 𝓝 x :=
    ι.contMDiff.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hxN)
  have hcov := ((isLocallyProductLike_iff S covN).mp hloc).2
  let fr (i : Fin (Module.finrank ℝ E_N)) : Π z : N, TangentSpace J z := e.localFrame b i
  have hfr (i) : MDiffAt (T% (fr i)) (ι x) := ((e.contMDiffOn_localFrame_baseSet 1 b
    i).mdifferentiableOn one_ne_zero).mdifferentiableAt (e.open_baseSet.mem_nhds hxN)
  let W' : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y := W
  let c (i) (y : M) : ℝ := b.coord i (e.continuousLinearMapAt ℝ (ι y) (W y))
  have hc (i) : MDiffAt (c i) x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x
      (((mdifferentiableAt_section (IB := I) (F := E_N) (E := (ι : M → N) *ᵖ
        (TangentSpace J : N → Type _)) (s := W')).mp hW).congr_of_eventuallyEq (by
          filter_upwards [hnbhd] with y hy; exact e.continuousLinearMapAt_apply_of_mem ℝ hy (W y)))
  have hW_ev : ∀ᶠ y in 𝓝 x, W' y = (∑ i, c i • (fun y : M ↦
      (fr i (ι y) : ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y))) y := by
    filter_upwards [hnbhd] with y hy; simp only [Finset.sum_apply]
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (W y)
  have hFW_ev : ∀ᶠ y in 𝓝 x, (S.F (ι y) (W y) : ((ι : M → N) *ᵖ
      (TangentSpace J : N → Type _)) y) = (∑ i, c i • (fun y : M ↦ (S.F (ι y) (fr i (ι y)) :
        ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y))) y := by
    filter_upwards [hnbhd] with y hy
    rw [b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (W y),
      map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
  rw [pullback_frame_expand ι covN (fun i ↦ S.mdifferentiableAt_F_apply (hfr i)) hc
      (mdifferentiableAt_pullback_F_apply gN ι S hW) hFW_ev u,
    pullback_frame_expand ι covN hfr hc hW hW_ev u, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_add, map_smul, map_smul, hcov (fr i) (ι x) (mfderiv I J ι x u) (hfr i)]

end PullbackParallelism

/-! ### 2. `Takano:thm:1` Forward Direction and Sharp Repairs -/

section SubmanifoldIdentities

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [IsManifold I ∞ M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {J : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold J ∞ N]

section Theorem1

variable (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
  (S : AlmostProductLikeStructure J N gN)

/-- Exact characterization of when `(M, g, f, f*)` is almost product-like (`t ∘ h = 0`). -/
theorem isAlmostProductLike_submF_iff_submT_submH_eq_zero :
    IsAlmostProductLike (inducedMetric gN ι hinj)
        (submF gN ι hinj S) (submF gN ι hinj S.dual) ↔
      ∀ (p : M) (u : TangentSpace I p), submT gN ι hinj S p (submH gN ι hinj S p u) = 0 := by
  rw [isAlmostProductLike_def]
  refine ⟨fun ⟨_, _, hsq, _⟩ p u ↦ ?_, fun hTH ↦
    ⟨contMDiff_submF gN ι hinj S, contMDiff_submF gN ι hinj S.dual,
      fun p u ↦ by rw [submF_sq_apply gN ι hinj S p u, hTH p u, sub_zero],
      fun p u w ↦ inner_submF_left gN ι hinj S p u w⟩⟩
  have h := submF_sq_apply gN ι hinj S p u; rw [hsq p u] at h; exact sub_eq_self.mp h.symm

/-- Forward implication of `Takano:thm:1` (`main.tex:321–324`): if `M` is `F`-invariant or
`F*`-invariant, then `(M, g, f, f*)` is an almost product-like Riemannian manifold. -/
theorem thm_1_forward (hinv : IsFInvariant gN ι S ∨ IsFInvariant gN ι S.dual) :
    IsAlmostProductLike (inducedMetric gN ι hinj)
      (submF gN ι hinj S) (submF gN ι hinj S.dual) := by
  rw [isAlmostProductLike_submF_iff_submT_submH_eq_zero]; intro p u
  rcases hinv with hF | hFStar
  · rw [isFInvariant_iff_submH_eq_zero gN ι hinj] at hF; rw [hF p, zero_apply, map_zero]
  · rw [isFInvariant_iff_submT_dual_eq_zero gN ι hinj, submT_dual_dual] at hFStar
    exact hFStar p _ (isNormalVector_submH gN ι hinj S p u)

/-- Induced `AlmostProductLikeStructure` on `M` whenever `t ∘ h = 0` everywhere. -/
def submF_almostProductLikeStructure_of_submT_submH
    (hTH : ∀ (p : M) (u : TangentSpace I p), submT gN ι hinj S p (submH gN ι hinj S p u) = 0) :
    AlmostProductLikeStructure I M (inducedMetric gN ι hinj) where
  F := submF gN ι hinj S; FStar := submF gN ι hinj S.dual
  contMDiff_F := contMDiff_submF gN ι hinj S
  contMDiff_FStar := contMDiff_submF gN ι hinj S.dual
  F_sq p u := by rw [submF_sq_apply gN ι hinj S p u, hTH p u, sub_zero]
  inner_F_eq := inner_submF_left gN ι hinj S

/-- Induced `AlmostProductLikeStructure` on `M` when `M` is `F`-invariant or `F*`-invariant
(`Takano:thm:1`, `main.tex:317–324`). -/
def submF_almostProductLikeStructure (hinv : IsFInvariant gN ι S ∨ IsFInvariant gN ι S.dual) :
    AlmostProductLikeStructure I M (inducedMetric gN ι hinj) :=
  submF_almostProductLikeStructure_of_submT_submH gN ι hinj S
    ((isAlmostProductLike_submF_iff_submT_submH_eq_zero gN ι hinj S).mp
      (thm_1_forward gN ι hinj S hinv))

@[simp] theorem submF_almostProductLikeStructure_F
    (hinv : IsFInvariant gN ι S ∨ IsFInvariant gN ι S.dual) :
    (submF_almostProductLikeStructure gN ι hinj S hinv).F = submF gN ι hinj S := by
  rw [submF_almostProductLikeStructure, submF_almostProductLikeStructure_of_submT_submH]

@[simp] theorem submF_almostProductLikeStructure_FStar
    (hinv : IsFInvariant gN ι S ∨ IsFInvariant gN ι S.dual) :
    (submF_almostProductLikeStructure gN ι hinj S hinv).FStar = submF gN ι hinj S.dual := by
  rw [submF_almostProductLikeStructure, submF_almostProductLikeStructure_of_submT_submH]

/-- Sharp repair of `Takano:thm:1` in the self-adjoint case `F* = F`: `(M, g, f)` is almost
product-like if and only if `M` is `F`-invariant. -/
theorem isAlmostProductLike_submF_iff_of_FStar_eq_F (hF : S.FStar = S.F) :
    IsAlmostProductLike (inducedMetric gN ι hinj)
        (submF gN ι hinj S) (submF gN ι hinj S.dual) ↔ IsFInvariant gN ι S := by
  refine ⟨fun hapl ↦ ?_, fun hinv ↦ thm_1_forward gN ι hinj S (Or.inl hinv)⟩
  rw [isAlmostProductLike_submF_iff_submT_submH_eq_zero] at hapl
  rw [isFInvariant_iff_submH_eq_zero gN ι hinj]; intro p; ext u; rw [zero_apply]; by_contra hne
  have hpos := gN.pos (ι p) _ hne
  have hip := inner_submH_dual_left gN ι hinj S u (isNormalVector_submH gN ι hinj S p u)
  rw [show submH gN ι hinj S.dual p u = submH gN ι hinj S p u by simp [submH_apply, hF],
    hapl p u, map_zero] at hip; linarith

/-- Pointwise codimension-`≤ 1` repair of `Takano:thm:1`: if `(M, g, f, f*)` is almost
product-like and `codim(M) ≤ 1`, then at every `p : M`, either `h_p = 0` or
`t_p|_{(T_p M)^⊥} = 0`. -/
theorem submH_eq_zero_or_submT_normal_eq_zero_of_codimOne
    (hapl : IsAlmostProductLike (inducedMetric gN ι hinj)
      (submF gN ι hinj S) (submF gN ι hinj S.dual))
    (hcodim : Module.finrank ℝ E_N ≤ Module.finrank ℝ E_M + 1) (p : M) :
    submH gN ι hinj S p = 0 ∨
      ∀ v : TangentSpace J (ι p), IsNormalVector gN ι p v → submT gN ι hinj S p v = 0 := by
  rw [isAlmostProductLike_submF_iff_submT_submH_eq_zero] at hapl
  by_cases hH : submH gN ι hinj S p = 0; · exact Or.inl hH
  · right
    obtain ⟨u, hu_ne⟩ : ∃ u : TangentSpace I p, submH gN ι hinj S p u ≠ 0 := by
      by_contra h0; push Not at h0; exact hH (ContinuousLinearMap.ext h0)
    let T : TangentSpace J (ι p) →ₗ[ℝ] TangentSpace I p := (tanProj gN ι hinj p).toLinearMap
    have hrange : LinearMap.range T = ⊤ :=
      eq_top_iff.mpr fun w _ ↦ ⟨mfderiv I J ι p w, tanProj_mfderiv gN ι hinj p w⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker T; rw [hrange, finrank_top] at hrk
    change Module.finrank ℝ E_M + _ = Module.finrank ℝ E_N at hrk
    let v₀ : LinearMap.ker T := ⟨submH gN ι hinj S p u,
      (isNormalVector_iff_tanProj_eq_zero gN ι hinj p _).mp (isNormalVector_submH gN ι hinj S p u)⟩
    have hspan_top : Submodule.span ℝ ({v₀} : Set (LinearMap.ker T)) = ⊤ := by
      have h1 := finrank_span_singleton (K := ℝ) (v := v₀) fun h ↦ hu_ne (congrArg Subtype.val h)
      have hle := Submodule.finrank_le (Submodule.span ℝ ({v₀} : Set (LinearMap.ker T)))
      exact Submodule.eq_top_of_finrank_eq (by omega)
    intro v hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show
      (⟨v, (isNormalVector_iff_tanProj_eq_zero gN ι hinj p v).mp hv⟩ : LinearMap.ker T) ∈
        Submodule.span ℝ ({v₀} : Set (LinearMap.ker T)) by rw [hspan_top]; trivial)
    rw [show v = c • submH gN ι hinj S p u from (congrArg Subtype.val hc).symm,
      map_smul, hapl p u, smul_zero]

end Theorem1

/-! ### 3. Counterexample and Literal Disproof of `Takano:thm:1` -/

section Counterexample

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private def p4 (i : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
private def s4 (i : Fin 4) : E4 := EuclideanSpace.single i 1

private def F₀Ex : E4 →L[ℝ] E4 :=
  (p4 0).smulRight (s4 0) + (p4 3 - p4 1).smulRight (s4 1) +
    (p4 0 - p4 2).smulRight (s4 2) + (p4 3).smulRight (s4 3)

private def F₀StarEx : E4 →L[ℝ] E4 :=
  (p4 0 + p4 2).smulRight (s4 0) + (-p4 1).smulRight (s4 1) +
    (-p4 2).smulRight (s4 2) + (p4 1 + p4 3).smulRight (s4 3)

private def ιLinEx : E2 →L[ℝ] E4 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (s4 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (s4 1)

private def projEx : E4 →L[ℝ] E2 :=
  (p4 0).smulRight (EuclideanSpace.single 0 1) + (p4 1).smulRight (EuclideanSpace.single 1 1)

@[simp] private theorem F₀Ex_coord (u : E4) : F₀Ex u 0 = u 0 ∧ F₀Ex u 1 = -u 1 + u 3 ∧
    F₀Ex u 2 = u 0 - u 2 ∧ F₀Ex u 3 = u 3 := by simp [F₀Ex, p4, s4, EuclideanSpace.single]; ring

@[simp] private theorem F₀StarEx_coord (u : E4) : F₀StarEx u 0 = u 0 + u 2 ∧
    F₀StarEx u 1 = -u 1 ∧ F₀StarEx u 2 = -u 2 ∧ F₀StarEx u 3 = u 1 + u 3 := by
  simp [F₀StarEx, p4, s4, EuclideanSpace.single]

@[simp] private theorem ιLinEx_coord (u : E2) : ιLinEx u 0 = u 0 ∧ ιLinEx u 1 = u 1 ∧
    ιLinEx u 2 = 0 ∧ ιLinEx u 3 = 0 := by simp [ιLinEx, s4, EuclideanSpace.single]

@[simp] private theorem projEx_coord (v : E4) : projEx v 0 = v 0 ∧ projEx v 1 = v 1 := by
  simp [projEx, p4, EuclideanSpace.single]

private theorem rb4 :
    IsContMDiffRiemannianBundle (𝓡 4) ∞ E4 (fun y : E4 ↦ TangentSpace (𝓡 4) y) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) le_top

private def gR4Ex : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun y : E4 ↦ TangentSpace (𝓡 4) y) :=
  have := rb4; ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle

private theorem gR4Ex_inner (x : E4) (u v : TangentSpace (𝓡 4) x) :
    gR4Ex.inner x u v =
      inner ℝ (tangentSpaceCastModel (𝓡 4) x u) (tangentSpaceCastModel (𝓡 4) x v) := by
  have := rb4; rw [gR4Ex, ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl

private def conj4 (L : E4 →L[ℝ] E4) (x : E4) : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x :=
  (tangentSpaceCastModel (𝓡 4) x).symm.toContinuousLinearMap.comp
    (L.comp (tangentSpaceCastModel (𝓡 4) x).toContinuousLinearMap)

private theorem contMDiff_constCLM4 (L : E4 →L[ℝ] E4) :
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, E4 →L[ℝ] E4)) ∞ (fun x ↦ TotalSpace.mk' (E4 →L[ℝ] E4)
      (E := fun y : E4 ↦ TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y) x (conj4 L x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓡 4) (F := E4) (V := TangentSpace (𝓡 4))
    (G := E4) (W := TangentSpace (𝓡 4)) _).2 fun X hX ↦ ?_
  rw [contMDiff_vectorSpace_iff_contDiff] at hX ⊢; exact L.contDiff.comp hX

private def SEx : AlmostProductLikeStructure (𝓡 4) E4 gR4Ex :=
  { F := conj4 F₀Ex, FStar := conj4 F₀StarEx,
    contMDiff_F := contMDiff_constCLM4 F₀Ex, contMDiff_FStar := contMDiff_constCLM4 F₀StarEx,
    F_sq x v := by
      apply (tangentSpaceCastModel (𝓡 4) x).injective
      simp only [conj4, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]; ext i; fin_cases i <;> simp
    inner_F_eq x u v := by
      simp only [gR4Ex_inner, conj4, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_four, F₀Ex_coord, F₀StarEx_coord]; ring }

private theorem SEx_isLocallyProductLike :
    IsLocallyProductLike SEx (CovariantDerivative.leviCivitaConnection (𝓡 4) E4) := by
  have := rb4; rw [isLocallyProductLike_iff]; refine ⟨?_, fun Y x v hY ↦ ?_⟩
  · have hlc :=
      ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
        (I := 𝓡 4) (M := E4)
    have hg_eq : gR4Ex.toNondegenerateMetric =
        ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 4) E4 := by
      ext y a b; simp only [ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
        ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, gR4Ex_inner]; rfl
    rw [hg_eq, ContMDiffNondegenerateMetric.isStatisticalConnection_iff,
      ContMDiffNondegenerateMetric.isCodazziPair_iff]
    refine ⟨(CovariantDerivative.leviCivitaConnection (𝓡 4) E4
        |>.isTorsionFree_iff_torsion_eq_zero).mpr hlc.torsion, fun y a b d ↦ ?_⟩
    change ((CovariantDerivative.leviCivitaConnection (𝓡 4) E4).derivBilinearTensor
      (ContMDiffNondegenerateMetric.ofRiemannianBundle (𝓡 4) E4) y b d a) = _
    rw [hlc.derivBilinearTensor_eq_zero y]; rfl
  · have hYd := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp hY
    have hFYd : DifferentiableAt ℝ (fun y ↦ SEx.F y (Y y)) x := F₀Ex.differentiableAt.comp x hYd
    let v' := tangentSpaceCastModel (𝓡 4) x v
    rw [show v = (tangentSpaceCastModel (𝓡 4) x).symm v' by simp [v']]
    apply (tangentSpaceCastModel (𝓡 4) x).injective
    rw [TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space hFYd v',
      show fderiv ℝ (fun y ↦ SEx.F y (Y y)) x = F₀Ex.comp (fderiv ℝ Y x) from
        (F₀Ex.hasFDerivAt.comp x hYd.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
      ← TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space hYd v']; rfl

private theorem SEx_isPointwiseNontrivial : SEx.IsPointwiseNontrivial := by
  rw [AlmostProductLikeStructure.isPointwiseNontrivial_iff]
  intro x; let e₀ : TangentSpace (𝓡 4) x := (tangentSpaceCastModel (𝓡 4) x).symm (s4 0)
  constructor <;> intro h
  · have h2 := congrArg (fun w ↦ tangentSpaceCastModel (𝓡 4) x w 2) (congr($h e₀))
    simp [SEx, conj4, e₀, s4, EuclideanSpace.single] at h2
  · have h0 := congrArg (fun w ↦ tangentSpaceCastModel (𝓡 4) x w 0) (congr($h e₀))
    simp [SEx, conj4, e₀, s4, EuclideanSpace.single] at h0; linarith

private def ιEx : C^∞⟮𝓡 2, E2; 𝓡 4, E4⟯ := ⟨ιLinEx, ιLinEx.contDiff.contMDiff⟩

private theorem mfderiv_ιEx (x : E2) (u : TangentSpace (𝓡 2) x) :
    tangentSpaceCastModel (𝓡 4) (ιEx x) (mfderiv (𝓡 2) (𝓡 4) ιEx x u) =
      ιLinEx (tangentSpaceCastModel (𝓡 2) x u) := by
  change tangentSpaceCastModel (𝓡 4) (ιLinEx x) (mfderiv (𝓡 2) (𝓡 4) ιLinEx x u) = _
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl

private theorem ιEx_inj (x : E2) : Function.Injective (mfderiv (𝓡 2) (𝓡 4) ιEx x) := by
  intro u v huv; have hc := congrArg (tangentSpaceCastModel (𝓡 4) (ιEx x)) huv
  rw [mfderiv_ιEx, mfderiv_ιEx] at hc; apply (tangentSpaceCastModel (𝓡 2) x).injective
  ext i; fin_cases i
  · exact (ιLinEx_coord _).1.symm.trans ((congrArg (fun z ↦ z 0) hc).trans (ιLinEx_coord _).1)
  · exact (ιLinEx_coord _).2.1.symm.trans ((congrArg (fun z ↦ z 1) hc).trans (ιLinEx_coord _).2.1)

private theorem tanProj_ιEx (x : E2) (v : TangentSpace (𝓡 4) (ιEx x)) :
    tangentSpaceCastModel (𝓡 2) x (tanProj gR4Ex ιEx ιEx_inj x v) =
      projEx (tangentSpaceCastModel (𝓡 4) (ιEx x) v) := by
  let rhs : TangentSpace (𝓡 2) x :=
    (tangentSpaceCastModel (𝓡 2) x).symm (projEx (tangentSpaceCastModel (𝓡 4) (ιEx x) v))
  have hsub : tanProj gR4Ex ιEx ιEx_inj x v - rhs = 0 := by
    refine ((inducedMetric gR4Ex ιEx ιEx_inj).toNondegenerateMetric.nondegenerate x).2 _ fun u ↦ ?_
    change ((inducedMetric gR4Ex ιEx ιEx_inj).toNondegenerateMetric x) u _ = 0
    rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_sub,
      inner_inducedMetric_tanProj_right, inducedMetric_inner, gR4Ex_inner, gR4Ex_inner,
      mfderiv_ιEx, mfderiv_ιEx]
    simp only [rhs, ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_four, ιLinEx_coord, projEx_coord]; ring
  simpa only [rhs, ContinuousLinearEquiv.apply_symm_apply] using
    congrArg (tangentSpaceCastModel (𝓡 2) x) (sub_eq_zero.mp hsub)

/-- Counterexample to the converse of `Takano:thm:1` on `ℝ² ↪ ℝ⁴`: flat locally product-like `S`
with `S.IsPointwiseNontrivial`, nontrivial `f`, and `IsAlmostProductLike (g, f, f*)`, yet `M` is
neither `F`-invariant nor `F*`-invariant. -/
theorem thm_1_counterexample :
    ∃ (gR4 : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun y : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) y))
      (covR4 : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
        (fun y : EuclideanSpace ℝ (Fin 4) ↦ TangentSpace (𝓡 4) y))
      (_ : ContMDiffCovariantDerivative covR4 ∞)
      (ι : C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); 𝓡 4, EuclideanSpace ℝ (Fin 4)⟯)
      (hinj : ∀ x : EuclideanSpace ℝ (Fin 2), Function.Injective (mfderiv (𝓡 2) (𝓡 4) ι x))
      (S : AlmostProductLikeStructure (𝓡 4) (EuclideanSpace ℝ (Fin 4)) gR4),
      IsLocallyProductLike S covR4 ∧ S.IsNontrivial ∧ S.IsPointwiseNontrivial ∧
      IsAlmostProductLike (inducedMetric gR4 ι hinj)
        (submF gR4 ι hinj S) (submF gR4 ι hinj S.dual) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2),
        submF gR4 ι hinj S p ≠ ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) p) ∧
        submF gR4 ι hinj S p ≠ -ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) p)) ∧
      ¬ IsFInvariant gR4 ι S ∧ ¬ IsFInvariant gR4 ι S.dual := by
  have := rb4
  let e2 (i : Fin 2) (p : E2) : TangentSpace (𝓡 2) p :=
    (tangentSpaceCastModel (𝓡 2) p).symm (EuclideanSpace.single i 1)
  refine ⟨gR4Ex, CovariantDerivative.leviCivitaConnection (𝓡 4) E4, inferInstance, ιEx, ιEx_inj,
    SEx, SEx_isLocallyProductLike,
    (AlmostProductLikeStructure.isNontrivial_iff SEx).mpr
      ⟨⟨0, ((AlmostProductLikeStructure.isPointwiseNontrivial_iff SEx).mp
          SEx_isPointwiseNontrivial 0).1⟩,
        ⟨0, ((AlmostProductLikeStructure.isPointwiseNontrivial_iff SEx).mp
          SEx_isPointwiseNontrivial 0).2⟩⟩,
    SEx_isPointwiseNontrivial, ?_, ?_, ?_, ?_⟩
  · rw [isAlmostProductLike_submF_iff_submT_submH_eq_zero]; intro p u
    apply (tangentSpaceCastModel (𝓡 2) p).injective; rw [submT_apply, tanProj_ιEx, map_zero]
    simp only [SEx, conj4, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, submH_apply, normalProj_apply, map_sub,
      mfderiv_ιEx, tanProj_ιEx]; ext i; fin_cases i <;> simp
  · intro p; constructor <;> intro h
    · have h1 := congrArg (fun w ↦ tangentSpaceCastModel (𝓡 2) p w 1) (congr($h (e2 1 p)))
      simp [tanProj_ιEx, mfderiv_ιEx, SEx, conj4, e2, EuclideanSpace.single] at h1; linarith
    · have h0 := congrArg (fun w ↦ tangentSpaceCastModel (𝓡 2) p w 0) (congr($h (e2 0 p)))
      simp [tanProj_ιEx, mfderiv_ιEx, SEx, conj4, e2, EuclideanSpace.single] at h0; linarith
  · intro hinv; rw [isFInvariant_iff_submH_eq_zero gR4Ex ιEx ιEx_inj] at hinv
    have h0 := congrArg (fun w ↦ tangentSpaceCastModel (𝓡 4) (ιEx 0) w 2)
      (congr($(hinv 0) (e2 0 0)))
    simp [normalProj_apply, tanProj_ιEx, mfderiv_ιEx, SEx, conj4, e2, EuclideanSpace.single] at h0
  · intro hinv; rw [isFInvariant_iff_submH_eq_zero gR4Ex ιEx ιEx_inj] at hinv
    have h1 := congrArg (fun w ↦ tangentSpaceCastModel (𝓡 4) (ιEx 0) w 3)
      (congr($(hinv 0) (e2 1 0)))
    simp [normalProj_apply, tanProj_ιEx, mfderiv_ιEx, SEx, conj4, e2, EuclideanSpace.single] at h1

/-- Non-vacuity witness showing all standing submanifold hypotheses of `Takano:thm:1`
(`2 ≤ dim M`, connected `M` and `N`, `IsLocallyProductLike S covN`, `F ≠ ±I`) hold jointly. -/
theorem standing_submanifold_witness :
    ∃ (E_M : Type) (_ : NormedAddCommGroup E_M) (_ : NormedSpace ℝ E_M)
      (_ : FiniteDimensional ℝ E_M) (H_M : Type) (_ : TopologicalSpace H_M)
      (I : ModelWithCorners ℝ E_M H_M) (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace H_M M)
      (_ : T2Space M) (_ : IsManifold I ∞ M) (_ : ConnectedSpace M) (E_N : Type)
      (_ : NormedAddCommGroup E_N) (_ : NormedSpace ℝ E_N) (_ : FiniteDimensional ℝ E_N)
      (H_N : Type) (_ : TopologicalSpace H_N) (J : ModelWithCorners ℝ E_N H_N) (N : Type)
      (_ : TopologicalSpace N) (_ : ChartedSpace H_N N) (_ : T2Space N) (_ : IsManifold J ∞ N)
      (_ : ConnectedSpace N) (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
      (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
      (_ : ContMDiffCovariantDerivative covN ∞) (ι : C^∞⟮I, M; J, N⟯)
      (_ : ∀ x : M, Function.Injective (mfderiv I J ι x)) (S : AlmostProductLikeStructure J N gN),
      2 ≤ Module.finrank ℝ E_M ∧ IsLocallyProductLike S covN ∧
      S.IsNontrivial ∧ S.IsPointwiseNontrivial := by
  obtain ⟨gR4, covR4, _, ι, hinj, S, hlp, hnt, hpnt, _⟩ := thm_1_counterexample
  exact ⟨E2, inferInstance, inferInstance, inferInstance, E2, inferInstance, 𝓡 2, E2, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, E4, inferInstance, inferInstance,
    inferInstance, E4, inferInstance, 𝓡 4, E4, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, gR4, covR4, inferInstance, ι, hinj, S, by simp, hlp, hnt, hpnt⟩

/-- Literal disproof of `Takano:thm:1` (`main.tex:321–324`): even under all standing and
stronger regularity hypotheses (`2 ≤ dim M`, connected `M`/`N`, `IsLocallyProductLike`,
`F ≠ ±I`), `IsAlmostProductLike (g, f, f*)` does not imply `F`- or `F*`-invariance. -/
theorem thm_1_literal_disproof :
    ¬ (∀ {E_M : Type} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
         {H_M : Type} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M} {M : Type}
         [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [IsManifold I ∞ M] [ConnectedSpace M]
         {E_N : Type} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
         {H_N : Type} [TopologicalSpace H_N] {J : ModelWithCorners ℝ E_N H_N} {N : Type}
         [TopologicalSpace N] [ChartedSpace H_N N] [T2Space N] [IsManifold J ∞ N] [ConnectedSpace N]
         (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
         (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
         [ContMDiffCovariantDerivative covN ∞] (ι : C^∞⟮I, M; J, N⟯)
         (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x)),
         2 ≤ Module.finrank ℝ E_M → ∀ S : AlmostProductLikeStructure J N gN,
         IsLocallyProductLike S covN → S.IsNontrivial → S.IsPointwiseNontrivial →
         (IsAlmostProductLike (inducedMetric gN ι hinj) (submF gN ι hinj S)
           (submF gN ι hinj S.dual) ↔ IsFInvariant gN ι S ∨ IsFInvariant gN ι S.dual)) := by
  intro h
  obtain ⟨gR4, covR4, _, ι, hinj, S, hlp, hnt, hpnt, hapl, _, hnF, hnFStar⟩ := thm_1_counterexample
  rcases (h gR4 covR4 ι hinj (by simp) S hlp hnt hpnt).mp hapl with hF | hFStar
  exacts [hnF hF, hnFStar hFStar]

end Counterexample

/-! ### 4. `Takano:lemma:6` (`main.tex:389–391`) -/

section Lemma6

variable (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
  (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
  (S : AlmostProductLikeStructure J N gN)

/-- Pointwise version of `Takano:lemma:6` for `f`: `(∇ f)_x = 0 ↔ (∇* f*)_x = 0`. -/
theorem lemma_6_covDerivF_eq_zero_at_iff_dual (x : M) :
    covDerivF gN ι hinj covN S x = 0 ↔
      covDerivF gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) S.dual x = 0 := by
  suffices ∀ (cov : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
      (S' : AlmostProductLikeStructure J N gN), covDerivF gN ι hinj cov S' x = 0 →
      covDerivF gN ι hinj (gN.toNondegenerateMetric.conjugateConnection cov) S'.dual x = 0 from
    ⟨this covN S, fun h ↦ by
      simpa only [S.dual_dual, gN.toNondegenerateMetric.conjugateConnection_conjugateConnection]
        using this (gN.toNondegenerateMetric.conjugateConnection covN) S.dual h⟩
  intro cov S' hcov; ext z w; rw [zero_apply, zero_apply, ← sub_eq_zero, sub_zero]
  refine ((inducedMetric gN ι hinj).toNondegenerateMetric.nondegenerate x).2 _ fun u ↦ ?_
  change ((inducedMetric gN ι hinj).toNondegenerateMetric x) u _ = 0
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply, ← inner_covDerivF_left, hcov,
    zero_apply, zero_apply, map_zero, zero_apply]

/-- `Takano:lemma:6` (`main.tex:389–391`) for `f`: `∇ f = 0 ↔ ∇* f* = 0`. -/
theorem lemma_6_covDerivF_eq_zero_iff_dual :
    (∀ x : M, covDerivF gN ι hinj covN S x = 0) ↔
      ∀ x : M,
        covDerivF gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) S.dual x = 0 :=
  forall_congr' fun x ↦ lemma_6_covDerivF_eq_zero_at_iff_dual gN ι hinj covN S x

/-- `Takano:lemma:6` (`main.tex:389–391`) for `s`: `D s = 0` on smooth normal vector fields
if and only if `D* s* = 0` on smooth normal vector fields. -/
theorem lemma_6_covDerivS_eq_zero_iff_dual [T2Space N] :
    (∀ (V : Π y : M, TangentSpace J (ι y)),
        ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y ↦ TotalSpace.mk' E_N
          (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) →
        (∀ y, IsNormalVector gN ι y (V y)) → ∀ x, covDerivS gN ι hinj covN S V x = 0) ↔
      ∀ (V : Π y : M, TangentSpace J (ι y)),
        ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y ↦ TotalSpace.mk' E_N
          (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) →
        (∀ y, IsNormalVector gN ι y (V y)) →
        ∀ x, covDerivS gN ι hinj (gN.toNondegenerateMetric.conjugateConnection covN) S.dual V x =
          0 := by
  let P (cov : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
      (S' : AlmostProductLikeStructure J N gN) : Prop :=
    ∀ (V : Π y : M, TangentSpace J (ι y)), ContMDiff I (I.prod 𝓘(ℝ, E_N)) ∞ (fun y ↦
      TotalSpace.mk' E_N (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) →
      (∀ y, IsNormalVector gN ι y (V y)) → ∀ x, covDerivS gN ι hinj cov S' V x = 0
  suffices ∀ cov S', P cov S' → P (gN.toNondegenerateMetric.conjugateConnection cov) S'.dual from
    ⟨this covN S, fun h ↦ by
      simpa only [P, S.dual_dual, gN.toNondegenerateMetric.conjugateConnection_conjugateConnection]
        using this (gN.toNondegenerateMetric.conjugateConnection covN) S.dual h⟩
  intro cov S' hS' V hV hVn x; ext z; rw [zero_apply]; by_contra hne
  obtain ⟨U, hU, hUn, hUx⟩ := exists_contMDiff_normal_section_eq gN ι hinj
    (isNormalVector_covDerivS gN ι hinj
      (gN.toNondegenerateMetric.conjugateConnection cov) S'.dual V x z)
  have hpos := gN.pos (ι x)
    (covDerivS gN ι hinj (gN.toNondegenerateMetric.conjugateConnection cov) S'.dual V x z) hne
  have hip := inner_covDerivS_left gN ι hinj cov S' (hU.mdifferentiableAt (by simp))
    (hV.mdifferentiableAt (by simp)) (Filter.Eventually.of_forall hUn)
    (Filter.Eventually.of_forall hVn) z
  rw [hUx, hS' U hU hUn x, zero_apply, map_zero, zero_apply] at hip
  exact (hip ▸ hpos).false

end Lemma6

/-! ### 5. `Takano:lemma:7` and `Takano:cor:2` (`main.tex:393–437`) -/

section Lemma7AndCor2

variable (gN : ContMDiffRiemannianMetric J ∞ E_N (fun y : N ↦ TangentSpace J y))
  (ι : C^∞⟮I, M; J, N⟯) (hinj : ∀ x : M, Function.Injective (mfderiv I J ι x))
  (covN : CovariantDerivative J E_N (fun y : N ↦ TangentSpace J y))
  (S : AlmostProductLikeStructure J N gN)

private theorem lemma_7_tangent_decomp_eq_zero (hloc : IsLocallyProductLike S covN)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    mfderiv I J ι x (covDerivF gN ι hinj covN S x u (Y x) -
        shapeOp gN ι hinj covN x (submH gN ι hinj S x (Y x)) u -
        submT gN ι hinj S x (secondFundForm gN ι hinj covN x u (Y x))) +
      (covDerivH gN ι hinj covN S x u (Y x) +
        secondFundForm gN ι hinj covN x u (submF gN ι hinj S x (Y x)) -
        submS gN ι hinj S x (secondFundForm gN ι hinj covN x u (Y x))) = 0 := by
  let pb := covN.pullback I ι
  let dfY : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (submF gN ι hinj S y (Y y))
  let hYsec : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ submH gN ι hinj S y (Y y)
  have hpar := pullback_F_apply gN ι S hloc (mdifferentiableAt_mfderiv_comp ι hY) u
  have hL : (pb (fun y ↦ S.F (ι y) (mfderiv I J ι y (Y y))) x u : TangentSpace J (ι x)) =
      (pb dfY x u : TangentSpace J (ι x)) + (pb hYsec x u : TangentSpace J (ι x)) := by
    rw [show (fun y ↦ (S.F (ι y) (mfderiv I J ι y (Y y)) : ((ι : M → N) *ᵖ
          (TangentSpace J : N → Type _)) y)) = dfY + hYsec from
        funext fun y ↦ F_mfderiv_eq_submF_add_submH gN ι hinj S y (Y y),
      pb.isCovariantDerivativeOnUniv.add
        (mdifferentiableAt_mfderiv_comp ι (mdifferentiableAt_submF_apply gN ι hinj S hY))
        (mdifferentiableAt_submH_apply gN ι hinj S hY) (Set.mem_univ x)]; rfl
  rw [gaussFormula gN ι hinj covN (mdifferentiableAt_submF_apply gN ι hinj S hY) u,
    weingartenFormula gN ι hinj covN (mdifferentiableAt_submH_apply gN ι hinj S hY)
      (Filter.Eventually.of_forall fun y ↦ isNormalVector_submH gN ι hinj S y (Y y)) u] at hL
  have hR := congrArg (S.F (ι x)) (gaussFormula gN ι hinj covN hY u)
  rw [map_add, F_mfderiv_eq_submF_add_submH gN ι hinj S x (inducedCov gN ι hinj covN Y x u),
    F_eq_submT_add_submS gN ι hinj S x (secondFundForm gN ι hinj covN x u (Y x))] at hR
  rw [covDerivF_apply gN ι hinj covN S hY u, covDerivH_apply_eq gN ι hinj covN S hY u]
  simp only [map_sub]
  rw [← add_left_inj (S.F (ι x) (pb (fun y ↦ mfderiv I J ι y (Y y)) x u)), zero_add]
  (conv_lhs => rw [hR]); (conv_rhs => rw [← hpar, hL]); abel

private theorem lemma_7_tangent_norm (x : M) (u v : TangentSpace I x) :
    IsNormalVector gN ι x (covDerivH gN ι hinj covN S x u v +
      secondFundForm gN ι hinj covN x u (submF gN ι hinj S x v) -
      submS gN ι hinj S x (secondFundForm gN ι hinj covN x u v)) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    ((isNormalVector_covDerivH gN ι hinj covN S x u v).add
      (isNormalVector_secondFundForm gN ι hinj covN x u (submF gN ι hinj S x v))).add
      ((isNormalVector_submS gN ι hinj S x (secondFundForm gN ι hinj covN x u v)).smul (-1 : ℝ))

private theorem lemma_7_normal_decomp_eq_zero (hloc : IsLocallyProductLike S covN)
    {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) (u : TangentSpace I x) :
    mfderiv I J ι x (covDerivT gN ι hinj covN S V x u -
        shapeOp gN ι hinj covN x (submS gN ι hinj S x (V x)) u +
        submF gN ι hinj S x (shapeOp gN ι hinj covN x (V x) u)) +
      (covDerivS gN ι hinj covN S V x u +
        secondFundForm gN ι hinj covN x u (submT gN ι hinj S x (V x)) +
        submH gN ι hinj S x (shapeOp gN ι hinj covN x (V x) u)) = 0 := by
  let pb := covN.pullback I ι
  have hpar := pullback_F_apply gN ι S hloc hV u
  let dtV : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J ι y (submT gN ι hinj S y (V y))
  let sV : Π y : M, ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ submS gN ι hinj S y (V y)
  have hL : (pb (fun y ↦ S.F (ι y) (V y)) x u : TangentSpace J (ι x)) =
      (pb dtV x u : TangentSpace J (ι x)) + (pb sV x u : TangentSpace J (ι x)) := by
    rw [show (fun y ↦ (S.F (ι y) (V y) : ((ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) =
          dtV + sV from funext fun y ↦ F_eq_submT_add_submS gN ι hinj S y (V y),
      pb.isCovariantDerivativeOnUniv.add
        (mdifferentiableAt_mfderiv_comp ι (mdifferentiableAt_submT_apply gN ι hinj S hV))
        (mdifferentiableAt_submS_apply gN ι hinj S hV) (Set.mem_univ x)]; rfl
  rw [gaussFormula gN ι hinj covN (mdifferentiableAt_submT_apply gN ι hinj S hV) u,
    weingartenFormula gN ι hinj covN (mdifferentiableAt_submS_apply gN ι hinj S hV)
      (Filter.Eventually.of_forall fun y ↦ isNormalVector_submS gN ι hinj S y (V y)) u] at hL
  have hR := congrArg (S.F (ι x)) (weingartenFormula gN ι hinj covN hV hVn u)
  rw [map_add, map_neg, F_mfderiv_eq_submF_add_submH gN ι hinj S x
      (shapeOp gN ι hinj covN x (V x) u),
    F_eq_submT_add_submS gN ι hinj S x (normalCov gN ι hinj covN V x u)] at hR
  rw [covDerivT_apply, covDerivS_apply]; simp only [map_sub, map_add]
  rw [← add_left_inj (S.F (ι x) (pb (fun y ↦ V y) x u)), zero_add]
  (conv_lhs => rw [hR]); (conv_rhs => rw [← hpar, hL]); abel

omit [T2Space M] in
private theorem lemma_7_normal_norm (V : Π y : M, TangentSpace J (ι y)) (x : M)
    (u : TangentSpace I x) : IsNormalVector gN ι x (covDerivS gN ι hinj covN S V x u +
      secondFundForm gN ι hinj covN x u (submT gN ι hinj S x (V x)) +
      submH gN ι hinj S x (shapeOp gN ι hinj covN x (V x) u)) :=
  ((isNormalVector_covDerivS gN ι hinj covN S V x u).add (isNormalVector_secondFundForm gN ι
    hinj covN x u (submT gN ι hinj S x (V x)))).add (isNormalVector_submH gN ι hinj S x _)

/-- `Takano:lemma:7`, equation 1 (`main.tex:396`): `(∇_X f) Y - A_{h Y} X - t(σ(X, Y)) = 0`. -/
theorem lemma_7_1 (hloc : IsLocallyProductLike S covN) (x : M) (u v : TangentSpace I x) :
    covDerivF gN ι hinj covN S x u v - shapeOp gN ι hinj covN x (submH gN ι hinj S x v) u -
      submT gN ι hinj S x (secondFundForm gN ι hinj covN x u v) = 0 := by
  have h := congrArg (tanProj gN ι hinj x) (lemma_7_tangent_decomp_eq_zero gN ι hinj covN S hloc
    (FiberBundle.mdifferentiableAt_extend I E_M v) u)
  simpa only [map_add, tanProj_mfderiv, map_zero, add_zero, FiberBundle.extend_apply_self,
    (lemma_7_tangent_norm gN ι hinj covN S x u _).tanProj_eq_zero] using h

/-- `Takano:lemma:7`, equation 2 (`main.tex:397`):
`(\overline{D}_X h) Y + σ(X, f Y) - s(σ(X, Y)) = 0`. -/
theorem lemma_7_2 (hloc : IsLocallyProductLike S covN) (x : M) (u v : TangentSpace I x) :
    covDerivH gN ι hinj covN S x u v + secondFundForm gN ι hinj covN x u (submF gN ι hinj S x v) -
      submS gN ι hinj S x (secondFundForm gN ι hinj covN x u v) = 0 := by
  have h := congrArg (normalProj gN ι hinj x) (lemma_7_tangent_decomp_eq_zero gN ι hinj covN S hloc
    (FiberBundle.mdifferentiableAt_extend I E_M v) u)
  simpa only [map_add, normalProj_mfderiv, zero_add, map_zero, FiberBundle.extend_apply_self,
    (lemma_7_tangent_norm gN ι hinj covN S x u _).normalProj_eq_self] using h

/-- `Takano:lemma:7`, equation 3 (`main.tex:398`):
`(\overline{∇}_X t) V - A_{s V} X + f(A_V X) = 0`. -/
theorem lemma_7_3 (hloc : IsLocallyProductLike S covN) {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) (u : TangentSpace I x) :
    covDerivT gN ι hinj covN S V x u - shapeOp gN ι hinj covN x (submS gN ι hinj S x (V x)) u +
      submF gN ι hinj S x (shapeOp gN ι hinj covN x (V x) u) = 0 := by
  simpa only [map_add, tanProj_mfderiv, map_zero, add_zero,
    (lemma_7_normal_norm gN ι hinj covN S V x u).tanProj_eq_zero] using
    congrArg (tanProj gN ι hinj x) (lemma_7_normal_decomp_eq_zero gN ι hinj covN S hloc hV hVn u)

/-- `Takano:lemma:7`, equation 4 (`main.tex:399`): `(D_X s) V + σ(X, t V) + h(A_V X) = 0`. -/
theorem lemma_7_4 (hloc : IsLocallyProductLike S covN) {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) (u : TangentSpace I x) :
    covDerivS gN ι hinj covN S V x u +
      secondFundForm gN ι hinj covN x u (submT gN ι hinj S x (V x)) +
      submH gN ι hinj S x (shapeOp gN ι hinj covN x (V x) u) = 0 := by
  simpa only [map_add, normalProj_mfderiv, zero_add, map_zero, (lemma_7_normal_norm gN ι hinj
    covN S V x u).normalProj_eq_self] using congrArg (normalProj gN ι hinj x)
    (lemma_7_normal_decomp_eq_zero gN ι hinj covN S hloc hV hVn u)

/-- `Takano:cor:2`, eq. 1 (`main.tex:425`): `(∇*_X f*) Y - A*_{h* Y} X - t*(σ*(X, Y)) = 0`. -/
theorem cor_2_1 (hloc : IsLocallyProductLike S covN) (x : M) (u v : TangentSpace I x) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    covDerivF gN ι hinj covN' S.dual x u v -
      shapeOp gN ι hinj covN' x (submH gN ι hinj S.dual x v) u -
      submT gN ι hinj S.dual x (secondFundForm gN ι hinj covN' x u v) = 0 :=
  lemma_7_1 gN ι hinj _ S.dual ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) x u v

/-- `Takano:cor:2`, equation 2 (`main.tex:426`):
`(\overline{D}*_X h*) Y + σ*(X, f* Y) - s*(σ*(X, Y)) = 0`. -/
theorem cor_2_2 (hloc : IsLocallyProductLike S covN) (x : M) (u v : TangentSpace I x) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    covDerivH gN ι hinj covN' S.dual x u v +
      secondFundForm gN ι hinj covN' x u (submF gN ι hinj S.dual x v) -
      submS gN ι hinj S.dual x (secondFundForm gN ι hinj covN' x u v) = 0 :=
  lemma_7_2 gN ι hinj _ S.dual ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) x u v

/-- `Takano:cor:2`, equation 3 (`main.tex:427`):
`(\overline{∇}*_X t*) V - A*_{s* V} X + f*(A*_V X) = 0`. -/
theorem cor_2_3 (hloc : IsLocallyProductLike S covN) {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) (u : TangentSpace I x) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    covDerivT gN ι hinj covN' S.dual V x u -
      shapeOp gN ι hinj covN' x (submS gN ι hinj S.dual x (V x)) u +
      submF gN ι hinj S.dual x (shapeOp gN ι hinj covN' x (V x) u) = 0 :=
  lemma_7_3 gN ι hinj _ S.dual ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) hV hVn u

/-- `Takano:cor:2`, eq. 4 (`main.tex:428`): `(D*_X s*) V + σ*(X, t* V) + h*(A*_V X) = 0`. -/
theorem cor_2_4 (hloc : IsLocallyProductLike S covN) {V : Π y : M, TangentSpace J (ι y)} {x : M}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E_N)) (fun y ↦ TotalSpace.mk' E_N
      (E := (ι : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x)
    (hVn : ∀ᶠ y in 𝓝 x, IsNormalVector gN ι y (V y)) (u : TangentSpace I x) :
    let covN' := gN.toNondegenerateMetric.conjugateConnection covN
    covDerivS gN ι hinj covN' S.dual V x u +
      secondFundForm gN ι hinj covN' x u (submT gN ι hinj S.dual x (V x)) +
      submH gN ι hinj S.dual x (shapeOp gN ι hinj covN' x (V x) u) = 0 :=
  lemma_7_4 gN ι hinj _ S.dual ((lemma_2_locallyProductLike_iff_dual S covN).mp hloc) hV hVn u

end Lemma7AndCor2

end SubmanifoldIdentities

end Papers.arxiv_2212_02862

end
