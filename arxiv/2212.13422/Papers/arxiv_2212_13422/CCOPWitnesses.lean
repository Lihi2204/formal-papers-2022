module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Lämmel, Vladimir Shikhman,
   "Global aspects of the continuous reformulation for cardinality-constrained optimization
   problems", arXiv:2212.13422, https://arxiv.org/abs/2212.13422. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13422.CCOP

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Concrete Non-Vacuity Witnesses for Cardinality-Constrained Optimization

Concrete finite-dimensional witnesses verifying non-vacuity and nondegeneracy of the CCOP
definitions (minimizers, sparsity saddles, quadratic saddles, active equality and inequality
constraints, and vanishing of $MI$ at nondegenerate local minimizers) from Sections 1–2 of Lämmel
and Shikhman ("Global aspects of the continuous reformulation for cardinality-constrained
optimization problems", arXiv:2212.13422), all proved in Lean with standard axioms.

## Main declarations

- `exists_ccop_fin2_witnesses`: concrete `Fin 2` CCOP exhibiting both a nondegenerate global
  minimizer with $MI = 0$ and a nondegenerate sparsity saddle with $SI = 1, QI = 0, MI = 1$.
- `exists_ccop_fin3_saddle_witness`: concrete `Fin 3` CCOP (`P = Fin 1`, `Q = Fin 1`) with
  $1$-dimensional tangent space and $QI = 1, SI = 0, MI = 1$.
- `exists_ccop_fin3_active_min_witness`: concrete `Fin 3` CCOP minimizer witness with active
  equality, active inequality, strict complementarity, $\|x\|_0 = s = 2$, and $MI = 0$.

## Source correspondence

- Sections 1–2 (CCOP non-vacuity witnesses): `exists_ccop_fin2_witnesses`,
  `exists_ccop_fin3_saddle_witness`, `exists_ccop_fin3_active_min_witness`.

## Formalization Notes

None.
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2212_13422

/-! ### 1. Concrete Non-Vacuity Witnesses -/

section Witnesses

private lemma contDiff_coord_fin {n : ℕ} (i : Fin n) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma hasFDerivAt_sq_sub {n : ℕ} (i : Fin n) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y i - a) ^ 2)
      ((2 * (x i - a)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i - a)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const a
  rw [show (2 * (x i - a)) • EuclideanSpace.proj (𝕜 := ℝ) i =
      (2 • (x i - a) ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) i by ext v; simp]
  exact h1.pow 2

private lemma hasFDerivAt_lin_proj_sq_sub {n : ℕ} (i : Fin n) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 * (y i - a)) • EuclideanSpace.proj (𝕜 := ℝ) i)
      (((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)) x :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const a).const_mul 2).smul_const _

private lemma l0Norm_le_one_cases {x : EuclideanSpace ℝ (Fin 2)} (hx : x.l0Norm ≤ 1) :
    x 0 = 0 ∨ x 1 = 0 := by
  by_contra h; push Not at h
  have hsub : (Finset.univ : Finset (Fin 2)) ⊆ Finset.univ.filter (fun i : Fin 2 ↦ x i ≠ 0) :=
    fun i _ ↦ by fin_cases i <;> simp [h.1, h.2]
  have hle : (2 : ℕ) ≤ x.l0Norm := by
    classical rw [EuclideanSpace.l0Norm_def]; simpa using Finset.card_le_card hsub
  omega

private lemma grad_eq_of_toDual {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hd : HasFDerivAt f L x)
    (h : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v = L) : ∇ f x = v :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    (by rw [toDual_gradient, hd.fderiv, h])

private lemma grad_coord_sub {n : ℕ} (i : Fin n) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i - a) x = eVec i :=
  grad_eq_of_toDual ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const a) (by ext v; simp)

private lemma fin3_van_110 :
    vanishingSet (WithLp.toLp 2 ![1, 1, 0] : EuclideanSpace ℝ (Fin 3)) = {2} := by
  ext i; fin_cases i <;> simp

private lemma fin3_l0_110 :
    EuclideanSpace.l0Norm (WithLp.toLp 2 ![1, 1, 0] : EuclideanSpace ℝ (Fin 3)) = 2 := by
  have h := card_vanishingSet_add_l0Norm (WithLp.toLp 2 ![1, 1, 0] : EuclideanSpace ℝ (Fin 3))
  rw [fin3_van_110, Finset.card_singleton] at h; omega

/-- Concrete `Fin 2` CCOP witness (`min {(x₀ - 1)² + (x₁ - 1)² | ‖x‖₀ ≤ 1}`) exhibiting both a
nondegenerate global minimizer `(1, 0)` with `mIndex = 0` and a nondegenerate sparsity saddle
`(0, 0)` with `sparsityIndex = 1`, `quadraticIndex = 0`, `mIndex = 1`. -/
theorem exists_ccop_fin2_witnesses :
    ∃ (C : CCOP 2 Empty Empty) (xMin xSad : EuclideanSpace ℝ (Fin 2))
      (mMin mSad : CCOPMultipliers 2 Empty Empty),
      C.s < 2 ∧ C.IsSmooth ∧
      C.IsNondegenerateMStatAt xMin mMin ∧ IsMinOn C.f C.feasibleSet xMin ∧
        xMin.l0Norm = C.s ∧ C.mIndex xMin mMin = 0 ∧
      C.IsNondegenerateMStatAt xSad mSad ∧ ¬ IsLocalMinOn C.f C.feasibleSet xSad ∧
        C.sparsityIndex xSad = 1 ∧ C.quadraticIndex xSad mSad = 0 ∧
        C.mIndex xSad mSad = 1 := by
  let C : CCOP 2 Empty Empty :=
    ⟨fun x ↦ (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2, isEmptyElim, isEmptyElim, 1⟩
  let xMin : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let xSad : EuclideanSpace ℝ (Fin 2) := 0
  let mMin : CCOPMultipliers 2 Empty Empty := ⟨isEmptyElim, isEmptyElim, ![0, -2]⟩
  let mSad : CCOPMultipliers 2 Empty Empty := ⟨isEmptyElim, isEmptyElim, ![-2, -2]⟩
  have hsmooth : C.IsSmooth := ⟨(((contDiff_coord_fin 0).sub contDiff_const).pow 2).add
    (((contDiff_coord_fin 1).sub contDiff_const).pow 2), isEmptyElim, isEmptyElim⟩
  have hxMin0 : xMin 0 = 1 := rfl; have hxMin1 : xMin 1 = 0 := rfl
  have hvan_min : vanishingSet xMin = {1} := by ext i; fin_cases i <;> simp [hxMin0, hxMin1]
  have hxMin_l0 : xMin.l0Norm = 1 := by
    have h := card_vanishingSet_add_l0Norm xMin; rw [hvan_min, Finset.card_singleton] at h; omega
  have hvan_sad : vanishingSet xSad = Finset.univ := by ext i; fin_cases i <;> simp [xSad]
  have hxSad_l0 : xSad.l0Norm = 0 := by simp [xSad]
  have hgrad_f : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∇ C.f x = (2 * (x 0 - 1)) • eVec 0 + (2 * (x 1 - 1)) • eVec 1 := fun x ↦
    grad_eq_of_toDual ((hasFDerivAt_sq_sub 0 1 x).add (hasFDerivAt_sq_sub 1 1 x)) (by ext v; simp)
  have hlicq_min : C.HasCCLICQ xMin := by
    rw [C.hasCCLICQ_iff_forall_sum_eq_zero xMin]; intro lam mu gamma _ hgamma hsum
    rw [Finset.eq_empty_of_isEmpty (C.activeIneq xMin), Finset.sum_empty, Fintype.sum_empty,
      hvan_min, Finset.sum_singleton, zero_add, zero_add] at hsum
    have hg1 : gamma 1 = 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
    refine ⟨funext isEmptyElim, funext isEmptyElim, funext fun i ↦ ?_⟩
    fin_cases i <;> [exact hgamma 0 (by simp [hvan_min]); exact hg1]
  have hmMin_stat : C.IsMStationaryAt xMin mMin := by
    refine ⟨⟨isEmptyElim, isEmptyElim, by simp [C, hxMin_l0]⟩, isEmptyElim,
      fun i hi ↦ by fin_cases i <;> [rfl; exact absurd hxMin1 hi], ?_, isEmptyElim⟩
    rw [hgrad_f xMin, hxMin0, hxMin1, hvan_min, Finset.eq_empty_of_isEmpty (C.activeIneq xMin)]
    simp [mMin]
  have hT_min_sub : ∀ ξ ∈ C.tangentSpace xMin, ξ 1 = 0 := fun ξ hξ ↦
    (C.mem_tangentSpace_iff.1 hξ).2.2 1 hxMin1
  have hhess_min : ∀ u v : C.tangentSpace xMin,
      C.hessianRestricted xMin mMin u v = 2 * u.1 0 * v.1 0 := fun u v ↦ by
    rw [C.hessianRestricted_eq_sub mMin (hsmooth.isSmoothAt xMin),
      Finset.eq_empty_of_isEmpty (C.activeIneq xMin), Finset.sum_empty, Fintype.sum_empty, sub_zero]
    have h2 : HasFDerivAt (fderiv ℝ C.f)
        (((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) +
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1))
        xMin := by
      rw [show fderiv ℝ C.f = fun y ↦ (2 * (y 0 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (2 * (y 1 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1 from
        funext fun y ↦ ((hasFDerivAt_sq_sub 0 1 y).add (hasFDerivAt_sq_sub 1 1 y)).fderiv]
      exact (hasFDerivAt_lin_proj_sq_sub 0 1 xMin).add (hasFDerivAt_lin_proj_sq_sub 1 1 xMin)
    rw [h2.fderiv]; simp only [sub_zero, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, PiLp.proj_apply, hT_min_sub u.1 u.2, hT_min_sub v.1 v.2]; ring
  have hndm_min : C.IsNondegenerateMStatAt xMin mMin := by
    refine ⟨hmMin_stat, hlicq_min, fun q ↦ isEmptyElim q,
      fun hlt ↦ by simp only [C, hxMin_l0] at hlt; omega,
      (C.isSymm_hessianRestricted mMin (hsmooth.isSmoothAt xMin)).isRefl
        |>.nondegenerate_iff_separatingLeft.2 fun u hu ↦ ?_⟩
    have he0 : eVec (0 : Fin 2) ∈ C.tangentSpace xMin := by
      rw [C.mem_tangentSpace_iff]; refine ⟨isEmptyElim, fun q ↦ isEmptyElim q, fun i hi ↦ ?_⟩
      fin_cases i <;> [exact absurd (by simpa using hi : xMin 0 = 0) (by linarith [hxMin0]); simp]
    have huv := hu ⟨eVec 0, he0⟩; rw [hhess_min] at huv
    have hu0 : u.1 0 = 0 := by rw [show (eVec (0 : Fin 2)) 0 = 1 by simp, mul_one] at huv; linarith
    ext i; fin_cases i <;> [exact hu0; exact hT_min_sub u.1 u.2]
  have hgmin : IsMinOn C.f C.feasibleSet xMin := fun y hy ↦ by
    change (xMin 0 - 1) ^ 2 + (xMin 1 - 1) ^ 2 ≤ (y 0 - 1) ^ 2 + (y 1 - 1) ^ 2
    rw [hxMin0, hxMin1]; rcases l0Norm_le_one_cases hy.l0Norm_le with hy0 | hy1 <;>
      [rw [hy0]; rw [hy1]] <;> nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1 - 1)]
  have hlicq_sad : C.HasCCLICQ xSad := by
    rw [C.hasCCLICQ_iff_forall_sum_eq_zero xSad]; intro lam mu gamma _ _ hsum
    rw [Finset.eq_empty_of_isEmpty (C.activeIneq xSad), Finset.sum_empty, Fintype.sum_empty,
      hvan_sad, zero_add, zero_add] at hsum
    exact ⟨funext isEmptyElim, funext isEmptyElim, funext fun i ↦ by
      have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hsum
      fin_cases i <;> simpa [Finset.sum_apply] using hi⟩
  have hmSad_stat : C.IsMStationaryAt xSad mSad := by
    refine ⟨⟨isEmptyElim, isEmptyElim, by simp [C, hxSad_l0]⟩, isEmptyElim,
      fun i hi ↦ absurd rfl hi, ?_, isEmptyElim⟩
    rw [hgrad_f xSad, hvan_sad, Finset.eq_empty_of_isEmpty (C.activeIneq xSad)]
    ext i; fin_cases i <;> simp [xSad, mSad]
  have hT_sad_bot : C.tangentSpace xSad = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro ξ hξ; ext i; exact (C.mem_tangentSpace_iff.1 hξ).2.2 i rfl
  have hndm_sad : C.IsNondegenerateMStatAt xSad mSad :=
    ⟨hmSad_stat, hlicq_sad, fun q ↦ isEmptyElim q, fun _ i _ ↦ by fin_cases i <;> norm_num [mSad],
      (C.isSymm_hessianRestricted mSad (hsmooth.isSmoothAt xSad)).isRefl
        |>.nondegenerate_iff_separatingLeft.2 fun u _ ↦
          Subtype.ext (by simpa [hT_sad_bot] using u.2)⟩
  have hqi_sad : C.quadraticIndex xSad mSad = 0 :=
    (C.isPosSemidef_hessianRestricted_iff_quadraticIndex_eq_zero mSad).1 fun u ↦ by
      rw [show u = 0 from Subtype.ext (by simpa [hT_sad_bot] using u.2)]; simp
  exact ⟨C, xMin, xSad, mMin, mSad, by simp [C], hsmooth, hndm_min, hgmin, by simp [C, hxMin_l0],
    hndm_min.mIndex_eq_zero_of_isLocalMinOn (by simp [C]) (hsmooth.isSmoothAt xMin)
      hgmin.isLocalMinOn, hndm_sad,
    fun hmin ↦ by have hl0 := hndm_sad.l0Norm_eq_s_of_isLocalMinOn (by simp [C])
                    (hsmooth.isSmoothAt xSad) hmin; rw [hxSad_l0] at hl0; simp [C] at hl0,
    by simp [CCOP.sparsityIndex_def, C, hxSad_l0], hqi_sad,
    by simp [CCOP.mIndex_def, CCOP.sparsityIndex_def, C, hxSad_l0, hqi_sad]⟩

/-- Concrete `Fin 3` CCOP witness (`P = Fin 1`, `Q = Fin 1`) with 1-dimensional tangent space,
`quadraticIndex = 1`, `sparsityIndex = 0`, and `mIndex = 1`. -/
theorem exists_ccop_fin3_saddle_witness :
    ∃ (C : CCOP 3 (Fin 1) (Fin 1)) (xBar : EuclideanSpace ℝ (Fin 3))
      (m : CCOPMultipliers 3 (Fin 1) (Fin 1)),
      C.s < 3 ∧ C.IsSmooth ∧
      C.IsNondegenerateMStatAt xBar m ∧ ¬ IsLocalMinOn C.f C.feasibleSet xBar ∧
      Module.finrank ℝ (C.tangentSpace xBar) = 1 ∧
      C.sparsityIndex xBar = 0 ∧ C.quadraticIndex xBar m = 1 ∧ C.mIndex xBar m = 1 := by
  let C : CCOP 3 (Fin 1) (Fin 1) :=
    ⟨fun x ↦ -((x 0 - 1) ^ 2) + x 1 + (x 2 - 1) ^ 2, fun _ x ↦ x 1 - 1, fun _ x ↦ x 0, 2⟩
  let xBar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  let m : CCOPMultipliers 3 (Fin 1) (Fin 1) := ⟨fun _ ↦ 1, fun _ ↦ 0, ![0, 0, -2]⟩
  have hsmooth : C.IsSmooth := ⟨(((contDiff_coord_fin 0).sub contDiff_const).pow 2).neg.add
    (contDiff_coord_fin 1) |>.add (((contDiff_coord_fin 2).sub contDiff_const).pow 2),
    fun _ ↦ (contDiff_coord_fin 1).sub contDiff_const, fun _ ↦ contDiff_coord_fin 0⟩
  have hx0 : xBar 0 = 1 := rfl; have hx1 : xBar 1 = 1 := rfl; have hx2 : xBar 2 = 0 := rfl
  have hvan : vanishingSet xBar = {2} := fin3_van_110; have hx_l0 : xBar.l0Norm = 2 := fin3_l0_110
  have hact : C.activeIneq xBar = ∅ := by ext q; simp [C, hx0]
  have hfderiv_h : ∀ x, fderiv ℝ (C.h 0) x = EuclideanSpace.proj (𝕜 := ℝ) 1 := fun _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.sub_const 1).fderiv
  have hgrad_h : ∇ (C.h 0) xBar = eVec 1 := grad_coord_sub 1 1 xBar
  have hgrad_f : ∇ C.f xBar = eVec 1 + (-2 : ℝ) • eVec 2 :=
    grad_eq_of_toDual ((((hasFDerivAt_sq_sub 0 1 xBar).neg).add
      (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt).add (hasFDerivAt_sq_sub 2 1 xBar))
      (by ext v; simp [hx0, hx2])
  have hlicq : C.HasCCLICQ xBar := by
    rw [C.hasCCLICQ_iff_forall_sum_eq_zero xBar]; intro lam mu gamma hmu hgamma hsum
    rw [hact, Finset.sum_empty, hvan, Finset.sum_singleton, add_zero, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hgrad_h] at hsum
    have hl0 : lam 0 = 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hsum
    have hg2 : gamma 2 = 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hsum
    refine ⟨funext fun p ↦ by fin_cases p; exact hl0, funext fun q ↦ hmu q (by simp [hact]),
      funext fun i ↦ ?_⟩
    fin_cases i <;> [exact hgamma 0 (by simp [hvan]); exact hgamma 1 (by simp [hvan]); exact hg2]
  have hm_stat : C.IsMStationaryAt xBar m := by
    refine ⟨⟨fun _ ↦ by simp [C, hx1], fun _ ↦ by simp [C, hx0], by simp [C, hx_l0]⟩,
      fun _ _ ↦ rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact absurd hx2 hi], ?_,
      fun _ hq ↦ absurd (by simpa [C] using hq : xBar 0 = 0) (by linarith [hx0])⟩
    rw [hgrad_f, hact, Finset.sum_empty, hvan, Finset.sum_singleton,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hgrad_h]; simp [m]
  have hT_eq : C.tangentSpace xBar = Submodule.span ℝ {eVec (0 : Fin 3)} := by
    ext ξ; rw [C.mem_tangentSpace_iff, Submodule.mem_span_singleton]; constructor
    · rintro ⟨hh, _, hx⟩; have hξ1 : ξ 1 = 0 := by simpa [hfderiv_h] using hh 0
      refine ⟨ξ 0, ?_⟩; ext i; fin_cases i <;> simp [hξ1, hx 2 hx2]
    · rintro ⟨c, rfl⟩; refine ⟨fun p ↦ ?_, fun _ hq ↦ absurd (by simpa [C] using hq : xBar 0 = 0)
        (by linarith [hx0]), fun i hi ↦ ?_⟩
      · have hp : p = 0 := Subsingleton.elim p 0; subst hp; rw [hfderiv_h]; simp
      · fin_cases i <;> [exact absurd (by simpa using hi : xBar 0 = 0) (by linarith [hx0]);
          exact absurd (by simpa using hi : xBar 1 = 0) (by linarith [hx1]); simp]
  have hfin_T : Module.finrank ℝ (C.tangentSpace xBar) = 1 := by
    rw [hT_eq]; exact finrank_span_singleton (eVec_ne_zero 0)
  have hT_zero : ∀ ξ ∈ C.tangentSpace xBar, ξ 1 = 0 ∧ ξ 2 = 0 := fun ξ hξ ↦ by
    rw [hT_eq, Submodule.mem_span_singleton] at hξ; obtain ⟨c, rfl⟩ := hξ; simp
  have hhess : ∀ u v : C.tangentSpace xBar,
      C.hessianRestricted xBar m u v = -2 * u.1 0 * v.1 0 := fun u v ↦ by
    rw [C.hessianRestricted_eq_sub m (hsmooth.isSmoothAt xBar), hact, Finset.sum_empty, sub_zero,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      show fderiv ℝ (fderiv ℝ (C.h 0)) xBar = 0 from by
        rw [show fderiv ℝ (C.h 0) = fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) 1 from funext hfderiv_h,
          fderiv_const_apply]]
    have h2 : HasFDerivAt (fderiv ℝ C.f) ((-(((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) 0)) + 0) +
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 2))
        xBar := by
      rw [show fderiv ℝ C.f = fun y ↦ (-((2 * (y 0 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0) +
          EuclideanSpace.proj (𝕜 := ℝ) 1) + (2 * (y 2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 2
        from funext fun y ↦ ((((hasFDerivAt_sq_sub 0 1 y).neg).add
          (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt).add (hasFDerivAt_sq_sub 2 1 y)).fderiv]
      exact (((hasFDerivAt_lin_proj_sq_sub 0 1 xBar).neg).add
        (hasFDerivAt_const _ _)).add (hasFDerivAt_lin_proj_sq_sub 2 1 xBar)
    rw [h2.fderiv]; simp only [zero_apply, mul_zero, sub_zero, add_zero, add_apply, neg_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
    rw [(hT_zero u.1 u.2).2, (hT_zero v.1 v.2).2]; ring
  have hndm : C.IsNondegenerateMStatAt xBar m := by
    refine ⟨hm_stat, hlicq, fun _ hq ↦ absurd (by simpa [C] using hq : xBar 0 = 0)
      (by linarith [hx0]), fun hlt ↦ by simp only [C, hx_l0] at hlt; omega,
      (C.isSymm_hessianRestricted m (hsmooth.isSmoothAt xBar)).isRefl
        |>.nondegenerate_iff_separatingLeft.2 fun u hu ↦ ?_⟩
    have huv := hu ⟨eVec 0, by rw [hT_eq]; exact Submodule.subset_span rfl⟩; rw [hhess] at huv
    have hu0 : u.1 0 = 0 := by rw [show (eVec (0 : Fin 3)) 0 = 1 by simp, mul_one] at huv; linarith
    ext i; fin_cases i <;> [exact hu0; exact (hT_zero u.1 u.2).1; exact (hT_zero u.1 u.2).2]
  have hqi : C.quadraticIndex xBar m = 1 := by
    have hle : C.quadraticIndex xBar m ≤ 1 := by
      simpa [hfin_T] using C.quadraticIndex_le_finrank xBar m
    have hge : 1 ≤ C.quadraticIndex xBar m := by
      have hpos : ((-((C.hessianRestricted xBar m).toQuadraticMap)).restrict
          (⊤ : Submodule ℝ (C.tangentSpace xBar))).PosDef := fun ⟨⟨w, hw⟩, _⟩ hwne ↦ by
        rw [QuadraticMap.restrict_apply, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply, hhess]
        have hw0 : w 0 ≠ 0 := fun h0 ↦ hwne (Subtype.ext (Subtype.ext (by
          ext i; fin_cases i <;> [exact h0; exact (hT_zero w hw).1; exact (hT_zero w hw).2])))
        nlinarith [sq_pos_of_ne_zero hw0]
      simpa [CCOP.quadraticIndex_def, hfin_T] using
        le_sigNeg_of_negDef (Q := (C.hessianRestricted xBar m).toQuadraticMap) hpos
    omega
  exact ⟨C, xBar, m, by simp [C], hsmooth, hndm,
    fun hmin ↦ by have hqi0 := hndm.quadraticIndex_eq_zero_of_isLocalMinOn
                    (hsmooth.isSmoothAt xBar) hmin; omega,
    hfin_T, by simp [CCOP.sparsityIndex_def, C, hx_l0], hqi,
    by simp [CCOP.mIndex_def, CCOP.sparsityIndex_def, C, hx_l0, hqi]⟩

/-- Concrete `Fin 3` CCOP minimizer witness with nonempty equality and active inequality
constraints (`P = Fin 1`, `Q = Fin 1`), strict complementarity, `l0Norm = s = 2`, and
`mIndex = 0`. -/
theorem exists_ccop_fin3_active_min_witness :
    ∃ (C : CCOP 3 (Fin 1) (Fin 1)) (xBar : EuclideanSpace ℝ (Fin 3))
      (m : CCOPMultipliers 3 (Fin 1) (Fin 1)),
      C.s < 3 ∧ C.IsSmooth ∧ (0 : Fin 1) ∈ C.activeIneq xBar ∧ 0 < m.mu 0 ∧
      C.IsNondegenerateMStatAt xBar m ∧ IsMinOn C.f C.feasibleSet xBar ∧
      xBar.l0Norm = C.s ∧ C.mIndex xBar m = 0 := by
  let C : CCOP 3 (Fin 1) (Fin 1) :=
    ⟨fun x ↦ x 0 + 2 * x 1 + (x 2 - 1) ^ 2, fun _ x ↦ x 0 - 1, fun _ x ↦ x 1 - 1, 2⟩
  let xBar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  let m : CCOPMultipliers 3 (Fin 1) (Fin 1) := ⟨fun _ ↦ 1, fun _ ↦ 2, ![0, 0, -2]⟩
  have hsmooth : C.IsSmooth := ⟨((contDiff_coord_fin 0).add
    (contDiff_const.mul (contDiff_coord_fin 1))).add
    (((contDiff_coord_fin 2).sub contDiff_const).pow 2),
    fun _ ↦ (contDiff_coord_fin 0).sub contDiff_const,
    fun _ ↦ (contDiff_coord_fin 1).sub contDiff_const⟩
  have hx0 : xBar 0 = 1 := rfl; have hx1 : xBar 1 = 1 := rfl; have hx2 : xBar 2 = 0 := rfl
  have hvan : vanishingSet xBar = {2} := fin3_van_110; have hx_l0 : xBar.l0Norm = 2 := fin3_l0_110
  have hact : C.activeIneq xBar = Finset.univ := by ext q; fin_cases q; simp [C, hx1]
  have hgrad_h := grad_coord_sub 0 1 xBar; have hgrad_g := grad_coord_sub 1 1 xBar
  have hgrad_f : ∇ C.f xBar = eVec 0 + (2 : ℝ) • eVec 1 + (-2 : ℝ) • eVec 2 :=
    grad_eq_of_toDual (((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.add
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.const_mul 2)).add
      (hasFDerivAt_sq_sub 2 1 xBar)) (by ext v; simp [hx2])
  have hlicq : C.HasCCLICQ xBar := by
    rw [C.hasCCLICQ_iff_forall_sum_eq_zero xBar]; intro lam mu gamma _ hgamma hsum
    rw [hact, hvan, Finset.sum_singleton, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.sum_singleton, hgrad_h, hgrad_g] at hsum
    have hl0 : lam 0 = 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hsum
    have hm0 : mu 0 = 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hsum
    have hg2 : gamma 2 = 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hsum
    refine ⟨funext fun p ↦ by fin_cases p; exact hl0, funext fun q ↦ by fin_cases q; exact hm0,
      funext fun i ↦ ?_⟩
    fin_cases i <;> [exact hgamma 0 (by simp [hvan]); exact hgamma 1 (by simp [hvan]); exact hg2]
  have hm_stat : C.IsMStationaryAt xBar m := by
    refine ⟨⟨fun _ ↦ by simp [C, hx0], fun _ ↦ by simp [C, hx1], by simp [C, hx_l0]⟩,
      fun q hq ↦ absurd (by fin_cases q; simp [C, hx1]) hq,
      fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact absurd hx2 hi], ?_, fun _ _ ↦ by norm_num [m]⟩
    rw [hgrad_f, hact, hvan, Finset.sum_singleton, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Finset.sum_singleton, hgrad_h, hgrad_g]; simp [m]
  have hT_bot : C.tangentSpace xBar = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro ξ hξ; rw [C.mem_tangentSpace_iff] at hξ
    have hf0 : fderiv ℝ (C.h 0) xBar = EuclideanSpace.proj (𝕜 := ℝ) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.sub_const 1).fderiv
    have hf1 : fderiv ℝ (C.g 0) xBar = EuclideanSpace.proj (𝕜 := ℝ) 1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.sub_const 1).fderiv
    ext i; fin_cases i <;>
      [simpa [hf0] using hξ.1 0; simpa [hf1] using hξ.2.1 0 (by simp [C, hx1]); exact hξ.2.2 2 hx2]
  have hndm : C.IsNondegenerateMStatAt xBar m :=
    ⟨hm_stat, hlicq, fun _ _ ↦ by norm_num [m], fun hlt ↦ by simp only [C, hx_l0] at hlt; omega,
      (C.isSymm_hessianRestricted m (hsmooth.isSmoothAt xBar)).isRefl
        |>.nondegenerate_iff_separatingLeft.2 fun u _ ↦
          Subtype.ext (by simpa [hT_bot] using u.2)⟩
  have hgmin : IsMinOn C.f C.feasibleSet xBar := fun y hy ↦ by
    have hy0 : y 0 = 1 := by simpa [C, sub_eq_zero] using hy.h_eq 0
    have hy1 : 1 ≤ y 1 := by simpa [C, sub_nonneg] using hy.g_nonneg 0
    have hy2 : y 2 = 0 := by
      by_contra hne
      have hsub : (Finset.univ : Finset (Fin 3)) ⊆ Finset.univ.filter (fun i : Fin 3 ↦ y i ≠ 0) :=
        fun i _ ↦ by fin_cases i <;> [simp [hy0]; (simp; linarith); simp [hne]]
      have hle : (3 : ℕ) ≤ y.l0Norm := by
        classical rw [EuclideanSpace.l0Norm_def]; simpa using Finset.card_le_card hsub
      have hle2 := hy.l0Norm_le; simp only [C] at hle2; omega
    change xBar 0 + 2 * xBar 1 + (xBar 2 - 1) ^ 2 ≤ y 0 + 2 * y 1 + (y 2 - 1) ^ 2
    rw [hx0, hx1, hx2, hy0, hy2]; linarith
  exact ⟨C, xBar, m, by simp [C], hsmooth, by simp [hact], by norm_num [m], hndm, hgmin,
    by simp [C, hx_l0],
    hndm.mIndex_eq_zero_of_isLocalMinOn (by simp [C]) (hsmooth.isSmoothAt xBar) hgmin.isLocalMinOn⟩

end Witnesses
end Papers.arxiv_2212_13422
