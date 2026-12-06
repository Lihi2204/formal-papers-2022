module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel A. Hokamp, "Spaces of Bounded
   Measurable Functions Invariant Under a Group Action", arXiv:2206.01303 (v1),
   https://arxiv.org/abs/2206.01303. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01303.PeterWeylPreG

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Reproducing Kernels and `L^1(μ)`/`L^p(μ)` Extensions of Block Projections

This module formalizes Remark 2.12 of Samuel A. Hokamp, *Spaces of Bounded Measurable Functions
Invariant Under a Group Action* (`arXiv:2206.01303v1`, citing Theorem 4.5 of `arXiv:2110.12060`):
every block `H_i` (in fact every finite-dimensional subspace `W ≤ C(X, ℂ)`) admits for each
`x : X` a unique reproducing kernel `K_x ∈ H_i` such that `π_i f = ∫ x, f x • K_x ∂μ` for all
`f ∈ L^2(μ)`, extending `π_i` to a `G`-equivariant bounded linear operator on `L^1(μ)` and hence
on `L^p(μ)` for all `1 ≤ p ≤ ∞`.

## Main declarations

- `Papers.arxiv_2206_01303.LpSpace.reproducingKernel`,
  `Papers.arxiv_2206_01303.LpSpace.blockReproducingKernel`: the reproducing kernel `K_x ∈ H_i` at
  `x : X`.
- `Papers.arxiv_2206_01303.LpSpace.existsUnique_reproducingKernel`: existence and uniqueness of
  `K_x ∈ W` with `∫ y, u y * conj (K_x y) ∂μ = u x` for all `u ∈ W`.
- `Papers.arxiv_2206_01303.LpSpace.toLp_integral_blockReproducingKernel_eq_blockProj`:
  integral representation `π_i f = toLp 2 μ ℂ (∫ x, f x • K_x ∂μ)` for `f ∈ L^2(μ)`.
- `Papers.arxiv_2206_01303.LpSpace.eq_blockReproducingKernel_of_integral_eq`: uniqueness of the
  continuous kernel family `x ↦ K_x` representing `π_i`.
- `Papers.arxiv_2206_01303.LpSpace.lpToL1`,
  `Papers.arxiv_2206_01303.LpSpace.blockProjL1C`,
  `Papers.arxiv_2206_01303.LpSpace.blockProjL1`,
  `Papers.arxiv_2206_01303.LpSpace.blockProjLp`,
  `Papers.arxiv_2206_01303.LpSpace.blockProjLp_precompSMul`: `L^1(μ)` and `L^p(μ)` extensions of
  `π_i` and their `G`-equivariance.

## Source correspondence

- Remark 2.12 (`main.tex:238-240`, citing Theorem 4.5 of Hokamp, `arXiv:2110.12060`):
  `LpSpace.blockReproducingKernel`, `LpSpace.existsUnique_reproducingKernel`,
  `LpSpace.toLp_integral_blockReproducingKernel_eq_blockProj`,
  `LpSpace.eq_blockReproducingKernel_of_integral_eq`, `LpSpace.blockProjL1C`,
  `LpSpace.blockProjL1`, `LpSpace.blockProjLp`, `LpSpace.blockProjLp_precompSMul`.
-/

public section

namespace Papers.arxiv_2206_01303

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

private theorem exists_dual_eq_zero_on_of_notMem_closure' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (S : Submodule ℂ E) {g : E} (hg : g ∉ S.topologicalClosure) :
    ∃ ℓ : StrongDual ℂ E, (∀ y ∈ S.topologicalClosure, ℓ y = 0) ∧ ℓ g = 1 := by
  let K : Submodule ℂ E := S.topologicalClosure
  have : IsClosed (K : Set E) := Submodule.isClosed_topologicalClosure S
  let q : E ⧸ K := Submodule.Quotient.mk g
  have hq_ne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ hg ((Submodule.Quotient.mk_eq_zero K).mp h0)
  obtain ⟨φ, -, hφq⟩ := exists_dual_vector ℂ q hq_ne
  let mkQCLM : E →L[ℂ] E ⧸ K :=
    LinearMap.mkContinuous K.mkQ 1 (fun x ↦ by simpa using Submodule.Quotient.norm_mk_le K x)
  refine ⟨((‖q‖ : ℂ)⁻¹ • φ).comp mkQCLM, fun y hy ↦ ?_, ?_⟩
  · have hy0 : mkQCLM y = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hy; simp [hy0]
  · change (‖q‖ : ℂ)⁻¹ * φ q = 1; rw [hφq]; exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hq_ne)

private theorem integral_mem_of_isClosed_submodule' {α E : Type*} [MeasurableSpace α]
    {ν : Measure α} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Y : Submodule ℂ E} (hY : IsClosed (Y : Set E)) {F : α → E} (hF : Integrable F ν)
    (hmem : ∀ a, F a ∈ Y) : ∫ a, F a ∂ν ∈ Y := by
  rw [← (SetLike.ext' hY.closure_eq : Y.topologicalClosure = Y)]
  by_contra hnot
  obtain ⟨ℓ, hℓ0, hℓ1⟩ := exists_dual_eq_zero_on_of_notMem_closure' Y hnot
  have hcomm : ∫ a, ℓ (F a) ∂ν = ℓ (∫ a, F a ∂ν) := ContinuousLinearMap.integral_comp_comm ℓ hF
  simp_rw [fun a ↦ hℓ0 (F a) (Y.le_topologicalClosure (hmem a))] at hcomm
  rw [integral_zero, hℓ1] at hcomm
  exact zero_ne_one hcomm

namespace LpSpace

section ReproducingKernel

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- Linear isomorphism between a finite-dimensional subspace `W ≤ C(X, ℂ)` and its image in
`Lp ℂ 2 μ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def subspaceL2Equiv (W : Submodule ℂ C(X, ℂ)) :
    W ≃ₗ[ℂ] (W.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap) :=
  LinearEquiv.ofBijective
    (((ContinuousMap.toLp 2 μ ℂ).toLinearMap.domRestrict W).codRestrict
      (W.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap) fun v ↦ ⟨v.1, v.2, rfl⟩)
    ⟨fun _ _ h ↦ Subtype.ext <| (ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := ℂ)) <|
        congrArg Subtype.val h,
     fun ⟨_, u, hu, hEq⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hEq⟩⟩

theorem subspaceL2Equiv_def (W : Submodule ℂ C(X, ℂ)) :
    subspaceL2Equiv μ W =
      LinearEquiv.ofBijective
        (((ContinuousMap.toLp 2 μ ℂ).toLinearMap.domRestrict W).codRestrict
          (W.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap) fun v ↦ ⟨v.1, v.2, rfl⟩)
        ⟨fun _ _ h ↦ Subtype.ext <| (ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := ℂ)) <|
            congrArg Subtype.val h,
         fun ⟨_, u, hu, hEq⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hEq⟩⟩ := rfl

@[simp]
theorem coe_subspaceL2Equiv_apply (W : Submodule ℂ C(X, ℂ)) (v : W) :
    ((subspaceL2Equiv μ W v : W.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap) : Lp ℂ 2 μ) =
      ContinuousMap.toLp 2 μ ℂ v.1 := rfl

/-- Reproducing kernel `K_x ∈ W` for a finite-dimensional subspace `W ≤ C(X, ℂ)` with respect to
the `L^2(μ)` inner product. -/
@[expose, nolint defsWithUnderscore]
noncomputable def reproducingKernel (W : Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ W]
    (x : X) : C(X, ℂ) :=
  let W₂ := W.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
  let b := stdOrthonormalBasis ℂ W₂
  let eW := subspaceL2Equiv μ W
  ∑ k : Fin (Module.finrank ℂ W₂), starRingEnd ℂ ((eW.symm (b k)).1 x) • (eW.symm (b k)).1

/-- Unfolding equation for `reproducingKernel`. -/
theorem reproducingKernel_def (W : Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ W] (x : X) :
    reproducingKernel μ W x =
      let W₂ := W.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
      let b := stdOrthonormalBasis ℂ W₂
      let eW := subspaceL2Equiv μ W
      ∑ k : Fin (Module.finrank ℂ W₂),
        starRingEnd ℂ ((eW.symm (b k)).1 x) • (eW.symm (b k)).1 := rfl

theorem reproducingKernel_mem (W : Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ W] (x : X) :
    reproducingKernel μ W x ∈ W :=
  Submodule.sum_mem W fun _ _ ↦ W.smul_mem _ (subspaceL2Equiv μ W |>.symm _).2

@[fun_prop]
theorem continuous_reproducingKernel (W : Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ W] :
    Continuous (reproducingKernel μ W) := by
  unfold reproducingKernel
  suffices h : ∀ s : Finset (Fin (Module.finrank ℂ
      (W.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap))),
      Continuous (fun x : X ↦ ∑ k ∈ s,
        starRingEnd ℂ (((subspaceL2Equiv μ W).symm (stdOrthonormalBasis ℂ _ k)).1 x) •
          ((subspaceL2Equiv μ W).symm (stdOrthonormalBasis ℂ _ k)).1) from h Finset.univ
  intro s
  refine Finset.induction_on s continuous_const fun a s ha ih ↦ ?_
  simp only [Finset.sum_insert ha]
  exact ((Complex.continuous_conj.comp
    ((subspaceL2Equiv μ W).symm (stdOrthonormalBasis ℂ _ a)).1.continuous).smul
      continuous_const).add ih

theorem reproducingKernel_inner_eq (W : Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ W]
    (x : X) {u : C(X, ℂ)} (hu : u ∈ W) :
    ⟪ContinuousMap.toLp 2 μ ℂ (reproducingKernel μ W x),
      ContinuousMap.toLp 2 μ ℂ u⟫_ℂ = u x := by
  let W₂ := W.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
  let b := stdOrthonormalBasis ℂ W₂
  let eW := subspaceL2Equiv μ W
  let v : W₂ := eW ⟨u, hu⟩
  have hv_sum : v = ∑ k : Fin (Module.finrank ℂ W₂), ⟪b k, v⟫_ℂ • b k := (b.sum_repr' v).symm
  have hu_sum : u = ∑ k : Fin (Module.finrank ℂ W₂), ⟪b k, v⟫_ℂ • (eW.symm (b k)).1 := by
    have h1 := congrArg (fun z : W₂ ↦ (eW.symm z).1) hv_sum
    have h2 : (eW.symm v).1 = u := by
      simp [v]
    rw [h2, map_sum] at h1
    simpa only [map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h1
  have hKx_lp : ContinuousMap.toLp 2 μ ℂ (reproducingKernel μ W x) =
      ∑ k : Fin (Module.finrank ℂ W₂),
        starRingEnd ℂ ((eW.symm (b k)).1 x) • (b k : Lp ℂ 2 μ) := by
    rw [reproducingKernel_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    congr 1
    have hk := congrArg (fun z : W₂ ↦ (z : Lp ℂ 2 μ)) (eW.apply_symm_apply (b k))
    rw [coe_subspaceL2Equiv_apply] at hk
    exact hk
  rw [hKx_lp, sum_inner]
  have heval := ContinuousMap.congr_fun hu_sum x
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hv_val : (v : Lp ℂ 2 μ) = ContinuousMap.toLp 2 μ ℂ u := rfl
  rw [inner_smul_left, Complex.conj_conj, ← hv_val, ← Submodule.coe_inner, mul_comm]

theorem reproducingKernel_integral_eq (W : Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ W]
    (x : X) {u : C(X, ℂ)} (hu : u ∈ W) :
    ∫ y, u y * starRingEnd ℂ (reproducingKernel μ W x y) ∂μ = u x := by
  have h := reproducingKernel_inner_eq μ W x hu
  rw [L2.inner_def] at h
  have hae : (fun y ↦ ⟪(ContinuousMap.toLp 2 μ ℂ (reproducingKernel μ W x) : X → ℂ) y,
      (ContinuousMap.toLp 2 μ ℂ u : X → ℂ) y⟫_ℂ) =ᵐ[μ]
      fun y ↦ u y * starRingEnd ℂ (reproducingKernel μ W x y) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
        (reproducingKernel μ W x),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ u] with y hy₁ hy₂
    rw [hy₁, hy₂, RCLike.inner_apply, mul_comm]
  rwa [integral_congr_ae hae] at h

theorem reproducingKernel_apply_symm (W : Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ W] (x y : X) :
    reproducingKernel μ W x y =
      starRingEnd ℂ (reproducingKernel μ W y x) := by
  have h1 := reproducingKernel_inner_eq μ W y (reproducingKernel_mem μ W x)
  have h2 := reproducingKernel_inner_eq μ W x (reproducingKernel_mem μ W y)
  rw [← h1, ← inner_conj_symm, h2]

/-- **Remark 2.12 (Uniqueness of `K_x ∈ W`)**: for each `x : X`, there is a unique `K_x ∈ W`
reproducing evaluation at `x` against the `L^2(μ)` inner product. -/
theorem existsUnique_reproducingKernel (W : Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ W]
    (x : X) :
    ∃! Kx : C(X, ℂ), Kx ∈ W ∧
      ∀ u ∈ W, ∫ y, u y * starRingEnd ℂ (Kx y) ∂μ = u x := by
  refine ⟨reproducingKernel μ W x,
    ⟨reproducingKernel_mem μ W x, fun u hu ↦ reproducingKernel_integral_eq μ W x hu⟩,
    ?_⟩
  rintro K' ⟨hK'W, hK'rep⟩
  have hsub : K' - reproducingKernel μ W x ∈ W :=
    W.sub_mem hK'W (reproducingKernel_mem μ W x)
  have h0 : ∫ y, (K' - reproducingKernel μ W x) y *
      starRingEnd ℂ ((K' - reproducingKernel μ W x) y) ∂μ = 0 := by
    have hfun : (fun y ↦ (K' - reproducingKernel μ W x) y *
          starRingEnd ℂ ((K' - reproducingKernel μ W x) y)) =
        fun y ↦ (K' - reproducingKernel μ W x) y * starRingEnd ℂ (K' y) -
          (K' - reproducingKernel μ W x) y *
            starRingEnd ℂ (reproducingKernel μ W x y) := by
      ext y
      simp [mul_sub]
    have hi1 : Integrable (fun y ↦ (K' - reproducingKernel μ W x) y *
        starRingEnd ℂ (K' y)) μ :=
      ((K' - reproducingKernel μ W x).continuous.mul
        (Complex.continuous_conj.comp K'.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun y ↦ (K' - reproducingKernel μ W x) y *
        starRingEnd ℂ (reproducingKernel μ W x y)) μ :=
      ((K' - reproducingKernel μ W x).continuous.mul
        (Complex.continuous_conj.comp
          (reproducingKernel μ W x).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hfun, integral_sub hi1 hi2, hK'rep _ hsub, reproducingKernel_integral_eq μ W x hsub,
      sub_self]
  let d : C(X, ℂ) := K' - reproducingKernel μ W x
  have hint_sq : Integrable (fun y : X ↦ ‖d y‖ ^ 2) μ :=
    ((d.continuous.norm).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsq : ∫ y : X, d y * starRingEnd ℂ (d y) ∂μ = ((∫ y : X, ‖d y‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have hof := (Complex.ofRealCLM).integral_comp_comm hint_sq
    change ∫ y : X, ((‖d y‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ y : X, ‖d y‖ ^ 2 ∂μ : ℝ) : ℂ) at hof
    rw [← hof]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change ∫ y : X, d y * starRingEnd ℂ (d y) ∂μ = 0 at h0
  rw [hsq, Complex.ofReal_eq_zero] at h0
  have hd0 : d = 0 := by
    by_contra hne
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : X, d y₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (ContinuousMap.ext hall)
    have hpos : 0 < ∫ y : X, ‖d y‖ ^ 2 ∂μ := by
      rw [integral_pos_iff_support_of_nonneg (fun y ↦ sq_nonneg ‖d y‖) hint_sq]
      exact IsOpen.measure_pos μ ((d.continuous.norm).pow 2).isOpen_support ⟨y₀, by simp [hy₀]⟩
    linarith
  exact sub_eq_zero.mp hd0

theorem integrable_smul_reproducingKernel (W : Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ W]
    (f : Lp ℂ 1 μ) :
    Integrable (fun x : X ↦ (f : X → ℂ) x • reproducingKernel μ W x) μ := by
  let W₂ := W.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
  let b := stdOrthonormalBasis ℂ W₂
  let eW := subspaceL2Equiv μ W
  have hsum : (fun x : X ↦ (f : X → ℂ) x • reproducingKernel μ W x) =
      fun x : X ↦ ∑ k : Fin (Module.finrank ℂ W₂),
        ((f : X → ℂ) x * starRingEnd ℂ ((eW.symm (b k)).1 x)) • (eW.symm (b k)).1 := by
    funext x
    rw [reproducingKernel_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
  rw [hsum]
  suffices h : ∀ s : Finset (Fin (Module.finrank ℂ W₂)),
      Integrable (fun x : X ↦ ∑ k ∈ s,
        ((f : X → ℂ) x * starRingEnd ℂ ((eW.symm (b k)).1 x)) • (eW.symm (b k)).1) μ from
    h Finset.univ
  intro s
  refine Finset.induction_on s (integrable_zero _ _ _) fun k s hk ih ↦ ?_
  simp only [Finset.sum_insert hk]
  refine (Integrable.smul_const ?_ _).add ih
  have hcont : Continuous (fun x : X ↦ starRingEnd ℂ ((eW.symm (b k)).1 x)) :=
    Complex.continuous_conj.comp (eW.symm (b k)).1.continuous
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hcont.continuousOn
  refine Integrable.mono' ((L1.integrable_coeFn f).norm.const_mul (max M 0))
    ((Lp.aestronglyMeasurable f).mul hcont.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM x (mem_univ x)).trans (le_max_left M 0)) (norm_nonneg _)

/-- Bounded linear operator `Lp ℂ 1 μ →L[ℂ] C(X, ℂ)` defined by `f ↦ ∫ x, f x • K_x ∂μ` for a
finite-dimensional subspace `W ≤ C(X, ℂ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def kernelProjL1C (W : Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ W] :
    Lp ℂ 1 μ →L[ℂ] C(X, ℂ) :=
  let M : ℝ := sSup (Set.range fun x : X ↦ ‖reproducingKernel μ W x‖)
  have hXne : Nonempty X := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    exact IsProbabilityMeasure.ne_zero μ (Measure.eq_zero_of_isEmpty μ)
  have hcont : Continuous (fun x : X ↦ ‖reproducingKernel μ W x‖) :=
    (continuous_reproducingKernel μ W).norm
  have hbdd : BddAbove (Set.range fun x : X ↦ ‖reproducingKernel μ W x‖) := by
    simpa only [Set.image_univ] using (isCompact_univ.image hcont).bddAbove
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg _).trans (le_csSup hbdd ⟨Classical.arbitrary X, rfl⟩)
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x : X, (f : X → ℂ) x • reproducingKernel μ W x ∂μ
      map_add' := fun f₁ f₂ ↦ by
        rw [← integral_add (integrable_smul_reproducingKernel μ W f₁)
          (integrable_smul_reproducingKernel μ W f₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
        rw [hx, Pi.add_apply, add_smul]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, smul_smul] }
    M
    (fun f ↦ by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono : ∫ x : X, ‖(f : X → ℂ) x • reproducingKernel μ W x‖ ∂μ ≤
          ∫ x : X, M * ‖(f : X → ℂ) x‖ ∂μ := by
        refine integral_mono
          (integrable_smul_reproducingKernel μ W f).norm
          ((L1.integrable_coeFn f).norm.const_mul M) fun x ↦ ?_
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨x, rfl⟩) (norm_nonneg _)
      refine hmono.trans_eq ?_
      rw [integral_const_mul, ← L1.norm_eq_integral_norm])

/-- Unfolding equation for `kernelProjL1C`. -/
theorem kernelProjL1C_def (W : Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ W] (f : Lp ℂ 1 μ) :
    kernelProjL1C μ W f =
      ∫ x : X, (f : X → ℂ) x • reproducingKernel μ W x ∂μ := rfl

theorem kernelProjL1C_mem (W : Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ W] (f : Lp ℂ 1 μ) :
    kernelProjL1C μ W f ∈ W :=
  integral_mem_of_isClosed_submodule' W.isClosed_of_finiteDimensional
    (integrable_smul_reproducingKernel μ W f) fun x ↦
    W.smul_mem _ (reproducingKernel_mem μ W x)

theorem kernelProjL1C_apply (W : Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ W]
    (f : Lp ℂ 1 μ) (y : X) :
    kernelProjL1C μ W f y =
      ∫ x : X, (f : X → ℂ) x * reproducingKernel μ W x y ∂μ := by
  have heval := (ContinuousMap.evalCLM ℂ y).integral_comp_comm
    (integrable_smul_reproducingKernel μ W f)
  rw [kernelProjL1C_def]
  change (ContinuousMap.evalCLM ℂ y)
    (∫ x : X, (f : X → ℂ) x • reproducingKernel μ W x ∂μ) = _
  rw [← heval]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [ContinuousMap.evalCLM_apply]

end ReproducingKernel

section LpToL1

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Canonical bounded linear embedding `Lp ℂ p μ →L[ℂ] Lp ℂ 1 μ` on a finite measure space for
`1 ≤ p ≤ ∞`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lpToL1 (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℂ p μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ MemLp.toLp (f : X → ℂ) ((Lp.memLp f).mono_exponent (Fact.out : 1 ≤ p))
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_add f g)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c f) }
    1
    (fun f ↦ by
      rw [one_mul]
      have hnorm : ‖MemLp.toLp (f : X → ℂ) ((Lp.memLp f).mono_exponent (Fact.out : 1 ≤ p))‖ =
          (eLpNorm f 1 μ).toReal := by
        rw [Lp.norm_def]
        exact congrArg ENNReal.toReal
          (eLpNorm_congr_ae (MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (Fact.out : 1 ≤ p))))
      have hbound : eLpNorm f 1 μ ≤ eLpNorm f p μ * μ univ ^ (1 - p.toReal⁻¹) := by
        simpa [one_div] using
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := p) (Fact.out : 1 ≤ p)
            (Lp.aestronglyMeasurable f)
      have hmu1 : μ univ = 1 := measure_univ
      rw [hmu1, ENNReal.one_rpow, mul_one] at hbound
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hnorm, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hbound)

/-- Unfolding equation for `lpToL1`. -/
theorem lpToL1_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℂ p μ) :
    lpToL1 μ p f = MemLp.toLp (f : X → ℂ) ((Lp.memLp f).mono_exponent (Fact.out : 1 ≤ p)) := rfl

theorem coeFn_lpToL1 {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℂ p μ) :
    (lpToL1 μ p f : X → ℂ) =ᵐ[μ] (f : X → ℂ) :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (Fact.out : 1 ≤ p))

@[simp]
theorem lpToL1_one : lpToL1 μ 1 = ContinuousLinearMap.id ℂ (Lp ℂ 1 μ) := by
  ext f : 1
  apply Lp.ext
  exact coeFn_lpToL1 μ f

@[simp]
theorem lpToL1_toLp [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : C(X, ℂ)) :
    lpToL1 μ p (ContinuousMap.toLp p μ ℂ u) = ContinuousMap.toLp 1 μ ℂ u := by
  apply Lp.ext
  exact (coeFn_lpToL1 μ _).trans
    ((ContinuousMap.coeFn_toLp (p := p) (𝕜 := ℂ) μ u).trans
      (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ u).symm)

theorem lpToL1_precompSMul {G : Type*} [Group G] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (α : G) (f : Lp ℂ p μ) :
    lpToL1 μ p (precompSMul (𝕜 := ℂ) p μ α f) =
      precompSMul (𝕜 := ℂ) 1 μ α (lpToL1 μ p f) := by
  apply Lp.ext
  have h1 : (lpToL1 μ p (precompSMul (𝕜 := ℂ) p μ α f) : X → ℂ) =ᵐ[μ]
      fun x ↦ f (α • x) :=
    (coeFn_lpToL1 μ _).trans (coeFn_precompSMul (G := G) (𝕜 := ℂ) p μ α f)
  have h2 : (precompSMul (𝕜 := ℂ) 1 μ α (lpToL1 μ p f) : X → ℂ) =ᵐ[μ]
      fun x ↦ f (α • x) := by
    refine (coeFn_precompSMul (G := G) (𝕜 := ℂ) 1 μ α (lpToL1 μ p f)).trans ?_
    exact (measurePreserving_smul α μ).quasiMeasurePreserving.ae_eq_comp (coeFn_lpToL1 μ f)
  exact h1.trans h2.symm

end LpToL1

section BlockReproducingKernel

variable {G X I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] [MulAction.IsPretransitive G X]
  (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] [SMulInvariantMeasure G X μ]
  (H : I → Submodule ℂ C(X, ℂ)) (hH : IsPreGCollection G μ H)

/-- **Remark 2.12**: the unique reproducing kernel `K_x ∈ H i` at `x : X`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blockReproducingKernel (i : I) (x : X) : C(X, ℂ) :=
  have : FiniteDimensional ℂ (H i) :=
    ContinuousFn.finiteDimensional_of_isClosed_isActionMinimal (G := G) μ
      (hH.isClosed i) (hH.isActionMinimal i)
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  reproducingKernel μ (H i) x

/-- Unfolding equation for `blockReproducingKernel`. -/
theorem blockReproducingKernel_def (i : I) (x : X) :
    blockReproducingKernel (G := G) μ H hH i x =
      have : FiniteDimensional ℂ (H i) :=
        ContinuousFn.finiteDimensional_of_isClosed_isActionMinimal (G := G) μ
          (hH.isClosed i) (hH.isActionMinimal i)
      have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
      reproducingKernel μ (H i) x := rfl

theorem blockReproducingKernel_mem (i : I) (x : X) :
    blockReproducingKernel (G := G) μ H hH i x ∈ H i :=
  have : FiniteDimensional ℂ (H i) :=
    ContinuousFn.finiteDimensional_of_isClosed_isActionMinimal (G := G) μ
      (hH.isClosed i) (hH.isActionMinimal i)
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  reproducingKernel_mem μ (H i) x

@[fun_prop]
theorem continuous_blockReproducingKernel (i : I) :
    Continuous (blockReproducingKernel (G := G) μ H hH i) :=
  have : FiniteDimensional ℂ (H i) :=
    ContinuousFn.finiteDimensional_of_isClosed_isActionMinimal (G := G) μ
      (hH.isClosed i) (hH.isActionMinimal i)
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  continuous_reproducingKernel μ (H i)

theorem blockReproducingKernel_inner_eq (i : I) (x : X) {u : C(X, ℂ)} (hu : u ∈ H i) :
    ⟪ContinuousMap.toLp 2 μ ℂ (blockReproducingKernel (G := G) μ H hH i x),
      ContinuousMap.toLp 2 μ ℂ u⟫_ℂ = u x :=
  have : FiniteDimensional ℂ (H i) :=
    ContinuousFn.finiteDimensional_of_isClosed_isActionMinimal (G := G) μ
      (hH.isClosed i) (hH.isActionMinimal i)
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  reproducingKernel_inner_eq μ (H i) x hu

theorem blockReproducingKernel_apply_symm (i : I) (x y : X) :
    blockReproducingKernel (G := G) μ H hH i x y =
      starRingEnd ℂ (blockReproducingKernel (G := G) μ H hH i y x) :=
  have : FiniteDimensional ℂ (H i) :=
    ContinuousFn.finiteDimensional_of_isClosed_isActionMinimal (G := G) μ
      (hH.isClosed i) (hH.isActionMinimal i)
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  reproducingKernel_apply_symm μ (H i) x y

/-- **Remark 2.12 (`L^2(μ)` integral representation of `π_i`)**: for every `f ∈ Lp ℂ 2 μ`,
`π_i f = ∫ x, f(x) • K_x ∂μ`. -/
theorem toLp_integral_blockReproducingKernel_eq_blockProj (i : I) (f : Lp ℂ 2 μ) :
    ContinuousMap.toLp 2 μ ℂ
        (∫ x : X, (f : X → ℂ) x • blockReproducingKernel (G := G) μ H hH i x ∂μ) =
      blockProj μ H i f := by
  have : FiniteDimensional ℂ (H i) :=
    ContinuousFn.finiteDimensional_of_isClosed_isActionMinimal (G := G) μ
      (hH.isClosed i) (hH.isActionMinimal i)
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  let f₁ : Lp ℂ 1 μ := lpToL1 μ 2 f
  have hf_ae : (fun x : X ↦ (f : X → ℂ) x • blockReproducingKernel (G := G) μ H hH i x) =ᵐ[μ]
      fun x : X ↦ (f₁ : X → ℂ) x • blockReproducingKernel (G := G) μ H hH i x := by
    filter_upwards [coeFn_lpToL1 μ (p := 2) f] with x hx
    rw [hx]
  have hint_eq : (∫ x : X, (f : X → ℂ) x • blockReproducingKernel (G := G) μ H hH i x ∂μ) =
      kernelProjL1C μ (H i) f₁ := by
    rw [kernelProjL1C_def]
    exact integral_congr_ae hf_ae
  rw [hint_eq]
  let W₂ : Submodule ℂ (Lp ℂ 2 μ) := (H i).map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
  have hW₂_closed : IsClosed (W₂ : Set (Lp ℂ 2 μ)) := W₂.isClosed_of_finiteDimensional
  have hsub_eq : blockSubspaceL2 μ H i = W₂ := by
    rw [blockSubspaceL2_def]
    exact SetLike.ext' hW₂_closed.closure_eq
  have hproj_mem : blockProj μ H i f ∈ W₂ := hsub_eq ▸ blockProj_mem μ H i f
  rcases hproj_mem with ⟨u, hu, hu_eq⟩
  have hker_mem : kernelProjL1C μ (H i) f₁ ∈ H i := kernelProjL1C_mem μ (H i) f₁
  have hpt : kernelProjL1C μ (H i) f₁ = u := by
    ext y
    rw [kernelProjL1C_apply]
    have hK_symm :
        (fun x : X ↦ (f₁ : X → ℂ) x * reproducingKernel μ (H i) x y) =ᵐ[μ]
        fun x : X ↦ (f : X → ℂ) x *
          starRingEnd ℂ (blockReproducingKernel (G := G) μ H hH i y x) := by
      filter_upwards [coeFn_lpToL1 μ (p := 2) f] with x hx
      rw [hx]
      change (f : X → ℂ) x * blockReproducingKernel (G := G) μ H hH i x y =
        (f : X → ℂ) x * starRingEnd ℂ (blockReproducingKernel (G := G) μ H hH i y x)
      rw [blockReproducingKernel_apply_symm (G := G) μ H hH i x y]
    rw [integral_congr_ae hK_symm]
    have hinner : ∫ x : X, (f : X → ℂ) x *
        starRingEnd ℂ (blockReproducingKernel (G := G) μ H hH i y x) ∂μ =
        ⟪ContinuousMap.toLp 2 μ ℂ (blockReproducingKernel (G := G) μ H hH i y), f⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
          (blockReproducingKernel (G := G) μ H hH i y)] with x hx
      rw [hx, RCLike.inner_apply, mul_comm]
    rw [hinner]
    have hK_in_sub : ContinuousMap.toLp 2 μ ℂ (blockReproducingKernel (G := G) μ H hH i y) ∈
        blockSubspaceL2 μ H i :=
      Submodule.le_topologicalClosure _ ⟨_, blockReproducingKernel_mem (G := G) μ H hH i y, rfl⟩
    calc
      ⟪ContinuousMap.toLp 2 μ ℂ (blockReproducingKernel (G := G) μ H hH i y), f⟫_ℂ
          = ⟪blockProj μ H i
              (ContinuousMap.toLp 2 μ ℂ (blockReproducingKernel (G := G) μ H hH i y)), f⟫_ℂ := by
            rw [(blockProj_eq_self_iff μ H).mpr hK_in_sub]
      _ = ⟪ContinuousMap.toLp 2 μ ℂ (blockReproducingKernel (G := G) μ H hH i y),
              blockProj μ H i f⟫_ℂ := inner_blockProj_left μ H i _ f
      _ = ⟪ContinuousMap.toLp 2 μ ℂ (blockReproducingKernel (G := G) μ H hH i y),
              ContinuousMap.toLp 2 μ ℂ u⟫_ℂ := by exact congrArg (⟪_, ·⟫_ℂ) hu_eq.symm
      _ = u y := blockReproducingKernel_inner_eq (G := G) μ H hH i y hu
  rw [hpt]
  exact hu_eq

/-- **Remark 2.12 (Uniqueness of the reproducing kernel family)**: any continuous family
`K' : X → C(X, ℂ)` satisfying `∀ f ∈ L^2(μ), toLp 2 μ ℂ (∫ x, f x • K' x ∂μ) = π_i f` equals
`blockReproducingKernel μ H hH i`. -/
theorem eq_blockReproducingKernel_of_integral_eq (i : I) {K' : X → C(X, ℂ)}
    (hK'_cont : Continuous K')
    (hK'_rep : ∀ f : Lp ℂ 2 μ,
      ContinuousMap.toLp 2 μ ℂ (∫ x : X, (f : X → ℂ) x • K' x ∂μ) = blockProj μ H i f) :
    K' = blockReproducingKernel (G := G) μ H hH i := by
  ext x₀ y₀
  have hopen : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  let d : C(X, ℂ) := ⟨fun x ↦ K' x y₀ - blockReproducingKernel (G := G) μ H hH i x y₀,
    ((ContinuousMap.evalCLM ℂ y₀).continuous.comp hK'_cont).sub
      ((ContinuousMap.evalCLM ℂ y₀).continuous.comp (continuous_blockReproducingKernel μ H hH i))⟩
  let f : Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ (star d)
  have hint_d : Integrable (fun x : X ↦ (f : X → ℂ) x • K' x) μ := by
    have hcont_smul : Continuous (fun x : X ↦ (star d x) • K' x) :=
      (Complex.continuous_conj.comp d.continuous).smul hK'_cont
    have hint_cont : Integrable (fun x : X ↦ (star d x) • K' x) μ :=
      hcont_smul.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine hint_cont.congr ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (star d)] with x hx
    rw [hx, ContinuousMap.star_apply, RCLike.star_def]
  have hint_K : Integrable
      (fun x : X ↦ (f : X → ℂ) x • blockReproducingKernel (G := G) μ H hH i x) μ := by
    have hcont_smul : Continuous
        (fun x : X ↦ (star d x) • blockReproducingKernel (G := G) μ H hH i x) :=
      (Complex.continuous_conj.comp d.continuous).smul (continuous_blockReproducingKernel μ H hH i)
    have hint_cont : Integrable
        (fun x : X ↦ (star d x) • blockReproducingKernel (G := G) μ H hH i x) μ :=
      hcont_smul.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine hint_cont.congr ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (star d)] with x hx
    rw [hx, ContinuousMap.star_apply, RCLike.star_def]
  have heq_lp : ContinuousMap.toLp 2 μ ℂ (∫ x : X, (f : X → ℂ) x • K' x ∂μ) =
      ContinuousMap.toLp 2 μ ℂ
        (∫ x : X, (f : X → ℂ) x • blockReproducingKernel (G := G) μ H hH i x ∂μ) :=
    (hK'_rep f).trans (toLp_integral_blockReproducingKernel_eq_blockProj μ H hH i f).symm
  have heq_C := (ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := ℂ)) heq_lp
  have heval := ContinuousMap.congr_fun heq_C y₀
  have h1 := (ContinuousMap.evalCLM ℂ y₀).integral_comp_comm hint_d
  have h2 := (ContinuousMap.evalCLM ℂ y₀).integral_comp_comm hint_K
  change (ContinuousMap.evalCLM ℂ y₀) (∫ x : X, (f : X → ℂ) x • K' x ∂μ) =
    (ContinuousMap.evalCLM ℂ y₀)
      (∫ x : X, (f : X → ℂ) x • blockReproducingKernel (G := G) μ H hH i x ∂μ) at heval
  rw [← h1, ← h2] at heval
  have hsub0 : ∫ x : X, ‖d x‖ ^ 2 ∂μ = 0 := by
    have h0 : (∫ x : X, (f : X → ℂ) x • K' x y₀ ∂μ) -
        (∫ x : X, (f : X → ℂ) x • blockReproducingKernel (G := G) μ H hH i x y₀ ∂μ) = 0 :=
      sub_eq_zero.mpr (by simpa [ContinuousMap.evalCLM_apply] using heval)
    have hi1 : Integrable (fun x : X ↦ (f : X → ℂ) x • K' x y₀) μ := by
      simpa [ContinuousMap.evalCLM_apply] using (ContinuousMap.evalCLM ℂ y₀).integrable_comp hint_d
    have hi2 : Integrable
        (fun x : X ↦ (f : X → ℂ) x • blockReproducingKernel (G := G) μ H hH i x y₀) μ := by
      simpa [ContinuousMap.evalCLM_apply] using (ContinuousMap.evalCLM ℂ y₀).integrable_comp hint_K
    rw [← integral_sub hi1 hi2] at h0
    have hint_sq : Integrable (fun x : X ↦ ‖d x‖ ^ 2) μ :=
      ((d.continuous.norm).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hae : (fun x : X ↦ (f : X → ℂ) x • K' x y₀ -
        (f : X → ℂ) x • blockReproducingKernel (G := G) μ H hH i x y₀) =ᵐ[μ]
        fun x : X ↦ ((‖d x‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (star d)] with x hx
      rw [hx, ContinuousMap.star_apply, RCLike.star_def, smul_eq_mul, smul_eq_mul, ← mul_sub]
      change starRingEnd ℂ (d x) * d x = ((‖d x‖ ^ 2 : ℝ) : ℂ)
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hof := (Complex.ofRealCLM).integral_comp_comm hint_sq
    change ∫ x : X, ((‖d x‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ x : X, ‖d x‖ ^ 2 ∂μ : ℝ) : ℂ) at hof
    rw [integral_congr_ae hae, hof, Complex.ofReal_eq_zero] at h0
    exact h0
  have hd0 : d = 0 := by
    by_contra hne
    obtain ⟨x₁, hx₁⟩ : ∃ x₁ : X, d x₁ ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (ContinuousMap.ext hall)
    have hint_sq : Integrable (fun x : X ↦ ‖d x‖ ^ 2) μ :=
      ((d.continuous.norm).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpos : 0 < ∫ x : X, ‖d x‖ ^ 2 ∂μ := by
      rw [integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg ‖d x‖) hint_sq]
      exact IsOpen.measure_pos μ ((d.continuous.norm).pow 2).isOpen_support ⟨x₁, by simp [hx₁]⟩
    linarith
  exact sub_eq_zero.mp (ContinuousMap.congr_fun hd0 x₀)

/-- **Remark 2.12 (`L^1(μ)`-extension of `π_i` into `C(X, ℂ)`)**:
`f ↦ ∫ x, f x • K_x ∂μ` as a bounded linear operator `Lp ℂ 1 μ →L[ℂ] C(X, ℂ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blockProjL1C (i : I) : Lp ℂ 1 μ →L[ℂ] C(X, ℂ) :=
  have : FiniteDimensional ℂ (H i) :=
    ContinuousFn.finiteDimensional_of_isClosed_isActionMinimal (G := G) μ
      (hH.isClosed i) (hH.isActionMinimal i)
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  kernelProjL1C μ (H i)

/-- Unfolding equation for `blockProjL1C`. -/
theorem blockProjL1C_def (i : I) (f : Lp ℂ 1 μ) :
    blockProjL1C (G := G) μ H hH i f =
      have : FiniteDimensional ℂ (H i) :=
        ContinuousFn.finiteDimensional_of_isClosed_isActionMinimal (G := G) μ
          (hH.isClosed i) (hH.isActionMinimal i)
      have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
      kernelProjL1C μ (H i) f := rfl

theorem blockProjL1C_mem (i : I) (f : Lp ℂ 1 μ) :
    blockProjL1C (G := G) μ H hH i f ∈ H i :=
  have : FiniteDimensional ℂ (H i) :=
    ContinuousFn.finiteDimensional_of_isClosed_isActionMinimal (G := G) μ
      (hH.isClosed i) (hH.isActionMinimal i)
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  kernelProjL1C_mem μ (H i) f

/-- **Remark 2.12 (`L^1(μ)`-extension of `π_i`)**:
`blockProjL1 μ H hH i : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blockProjL1 (i : I) : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  (ContinuousMap.toLp 1 μ ℂ).comp (blockProjL1C (G := G) μ H hH i)

/-- Unfolding equation for `blockProjL1`. -/
theorem blockProjL1_def (i : I) (f : Lp ℂ 1 μ) :
    blockProjL1 (G := G) μ H hH i f =
      ContinuousMap.toLp 1 μ ℂ (blockProjL1C (G := G) μ H hH i f) := rfl

/-- **Remark 2.12 (`L^p(μ)` extension of `π_i` for `1 ≤ p ≤ ∞`)**: defined by composing
`lpToL1 μ p`, the reproducing-kernel integral `blockProjL1C`, and `ContinuousMap.toLp p μ ℂ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def blockProjLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : I) :
    Lp ℂ p μ →L[ℂ] Lp ℂ p μ :=
  (ContinuousMap.toLp p μ ℂ).comp
    ((blockProjL1C (G := G) μ H hH i).comp (lpToL1 μ p))

/-- Unfolding equation for `blockProjLp`. -/
theorem blockProjLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : I) (f : Lp ℂ p μ) :
    blockProjLp (G := G) μ H hH p i f =
      ContinuousMap.toLp p μ ℂ (blockProjL1C (G := G) μ H hH i (lpToL1 μ p f)) := rfl

@[simp]
theorem blockProjLp_one (i : I) :
    blockProjLp (G := G) μ H hH 1 i = blockProjL1 (G := G) μ H hH i := by
  ext f : 1; simp [blockProjLp_def, blockProjL1_def]

theorem blockProjLp_two_eq_blockProj (i : I) (f : Lp ℂ 2 μ) :
    blockProjLp (G := G) μ H hH 2 i f = blockProj μ H i f := by
  rw [blockProjLp_def, blockProjL1C_def]
  have hae : (fun x : X ↦ (lpToL1 μ 2 f : X → ℂ) x •
      blockReproducingKernel (G := G) μ H hH i x) =ᵐ[μ]
      fun x : X ↦ (f : X → ℂ) x • blockReproducingKernel (G := G) μ H hH i x := by
    filter_upwards [coeFn_lpToL1 μ (p := 2) f] with x hx; rw [hx]
  change ContinuousMap.toLp 2 μ ℂ
      (∫ x : X, (lpToL1 μ 2 f : X → ℂ) x •
        blockReproducingKernel (G := G) μ H hH i x ∂μ) = blockProj μ H i f
  rw [integral_congr_ae hae]
  exact toLp_integral_blockReproducingKernel_eq_blockProj μ H hH i f

theorem blockProjLp_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : I) (u : C(X, ℂ)) :
    blockProjLp (G := G) μ H hH p i (ContinuousMap.toLp p μ ℂ u) =
      ContinuousMap.toLp p μ ℂ
        (blockProjL1C (G := G) μ H hH i (ContinuousMap.toLp 1 μ ℂ u)) := by
  simp [blockProjLp_def]

theorem blockProjLp_ne_zero_iff_blockProj_toLp_two_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (i : I) (u : C(X, ℂ)) :
    blockProjLp (G := G) μ H hH p i (ContinuousMap.toLp p μ ℂ u) ≠ 0 ↔
      blockProj μ H i (ContinuousMap.toLp 2 μ ℂ u) ≠ 0 := by
  have hopen : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  rw [blockProjLp_toLp, ← blockProjLp_two_eq_blockProj μ H hH i (ContinuousMap.toLp 2 μ ℂ u),
    blockProjLp_toLp]
  simp only [ne_eq, ← map_zero (ContinuousMap.toLp p μ ℂ), ← map_zero (ContinuousMap.toLp 2 μ ℂ),
    (ContinuousMap.toLp_injective (p := p) (μ := μ) (𝕜 := ℂ)).eq_iff,
    (ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := ℂ)).eq_iff]

theorem blockProjL1C_precompSMul (i : I) (α : G) (f : Lp ℂ 1 μ) :
    blockProjL1C (G := G) μ H hH i (precompSMul (𝕜 := ℂ) 1 μ α f) =
      ContinuousFn.precompSMul (𝕜 := ℂ) α (blockProjL1C (G := G) μ H hH i f) := by
  have hdense : DenseRange (ContinuousMap.toLp 1 μ ℂ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
  let L₁ : Lp ℂ 1 μ →L[ℂ] C(X, ℂ) :=
    (blockProjL1C (G := G) μ H hH i).comp
      (precompSMul (𝕜 := ℂ) 1 μ α).toLinearIsometry.toContinuousLinearMap
  let L₂ : Lp ℂ 1 μ →L[ℂ] C(X, ℂ) :=
    (ContinuousFn.precompSMul (G := G) (𝕜 := ℂ) α).toLinearIsometry.toContinuousLinearMap.comp
      (blockProjL1C (G := G) μ H hH i)
  change L₁ f = L₂ f
  refine hdense.induction ?_ (isClosed_eq L₁.continuous L₂.continuous) f
  rintro _ ⟨u, rfl⟩
  have hopen : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  apply (ContinuousMap.toLp_injective (p := 2) (μ := μ) (𝕜 := ℂ))
  have hl1 : ContinuousMap.toLp 2 μ ℂ (L₁ (ContinuousMap.toLp 1 μ ℂ u)) =
      blockProj μ H i (precompSMul (𝕜 := ℂ) 2 μ α (ContinuousMap.toLp 2 μ ℂ u)) := by
    simp only [L₁, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, ← toLp_precompSMul]
    rw [← lpToL1_toLp μ (p := 2) (ContinuousFn.precompSMul (𝕜 := ℂ) α u),
      ← blockProjLp_def, blockProjLp_two_eq_blockProj]
  have hl2 : ContinuousMap.toLp 2 μ ℂ (L₂ (ContinuousMap.toLp 1 μ ℂ u)) =
      precompSMul (𝕜 := ℂ) 2 μ α (blockProj μ H i (ContinuousMap.toLp 2 μ ℂ u)) := by
    simp only [L₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, toLp_precompSMul]
    rw [← lpToL1_toLp μ (p := 2) u, ← blockProjLp_def, blockProjLp_two_eq_blockProj]
  rw [hl1, hl2]
  exact blockProj_precompSMul (G := G) μ H (hH.isActionInvariant i) α (ContinuousMap.toLp 2 μ ℂ u)

/-- **Remark 2.12**: `blockProjL1` commutes with `precompSMul 1 μ α` for all `α : G`. -/
theorem blockProjL1_precompSMul (i : I) (α : G) (f : Lp ℂ 1 μ) :
    blockProjL1 (G := G) μ H hH i (precompSMul (𝕜 := ℂ) 1 μ α f) =
      precompSMul (𝕜 := ℂ) 1 μ α (blockProjL1 (G := G) μ H hH i f) := by
  simp only [blockProjL1_def, blockProjL1C_precompSMul, toLp_precompSMul]

/-- **Remark 2.12**: `blockProjLp p` commutes with `precompSMul p μ α` for all `α : G` and
`1 ≤ p ≤ ∞`. -/
theorem blockProjLp_precompSMul (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : I) (α : G) (f : Lp ℂ p μ) :
    blockProjLp (G := G) μ H hH p i (precompSMul (𝕜 := ℂ) p μ α f) =
      precompSMul (𝕜 := ℂ) p μ α (blockProjLp (G := G) μ H hH p i f) := by
  simp only [blockProjLp_def, lpToL1_precompSMul, blockProjL1C_precompSMul, toLp_precompSMul]

theorem blockProjLp_ne_zero_iff_blockProjL1_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (i : I) (f : Lp ℂ p μ) :
    blockProjLp (G := G) μ H hH p i f ≠ 0 ↔
      blockProjL1 (G := G) μ H hH i (lpToL1 μ p f) ≠ 0 := by
  have hopen : μ.IsOpenPosMeasure := isOpenPosMeasure_of_regular_smulInvariantMeasure G μ
  simp only [blockProjLp_def, blockProjL1_def, ne_eq, ← map_zero (ContinuousMap.toLp p μ ℂ),
    ← map_zero (ContinuousMap.toLp 1 μ ℂ),
    (ContinuousMap.toLp_injective (p := p) (μ := μ) (𝕜 := ℂ)).eq_iff,
    (ContinuousMap.toLp_injective (p := 1) (μ := μ) (𝕜 := ℂ)).eq_iff]

end BlockReproducingKernel

end LpSpace

end Papers.arxiv_2206_01303
