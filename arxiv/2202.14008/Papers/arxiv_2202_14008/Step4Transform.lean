module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, "The Aronsson Equation for Absolute
Minimizers of Supremal Functionals in Carnot-Carathéodory Spaces", arXiv:2202.14008,
https://arxiv.org/abs/2202.14008 (DOI: https://doi.org/10.1112/blms.12773). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2202_14008.CrandallStep
public import Papers.arxiv_2202_14008.WeakChainRule

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!
# Nonlinear Change of Variables and Local Monotonicity in `s`

Formalizes Step 4 of the proof of Theorem 3.1 in Pinamonti, Verzellesi, and Wang
(`arXiv:2202.14008`, Section 3, lines 802–862): given an absolute minimizer `u` of `f` on `U` and a
test function `φ ∈ C²(U)` touching `u` from above at `0 ∈ U` with `A_f[φ](0) > 0`, constructs a
quadratic diffeomorphism `G(s) = s + (β / 2) s²` and spatial affine shift `θ(x) = u(0) + ⟪q, x⟫`
such that the transformed Hamiltonian `g(x, s, p) = f(x, θ(x) + G(s), Xθ(x) + G'(s) p)` satisfies
`(f1)`, `(f2)`, `A_g[φ̄](0) > 0`, and `∂_s g(0, φ̄(0), Xφ̄(0)) > 0`, while `ū = G⁻¹(u - θ)` remains
an absolute minimizer for `g` near `0`. Combining this with `lemma_crandall` and `competitorNbd`
yields the key subsolution comparison inequality `\eqref{disug2}`:
`g(x, ū(x), Xū(x)) ≤ g(x, ū(x), XΨ_ε(x))` almost everywhere on `N_ε`.

## Main declarations

- **Weak horizontal chain rule**: `hasWeakXGradOn_comp_contDiffOn`.
- **Quadratic diffeomorphism `G` and spatial shift `q`**: `step4Poly`, `step4PolyDeriv`,
  `step4Inv`, `step4ShiftVec`, `step4ShiftFun`, `step4Hamiltonian`.
- **Step 4 reduction and `\eqref{disug2}`**: `exists_step4_monotone_hamiltonian`,
  `exists_step4_competitor_ineq`.

## Source correspondence

- Section 3, Step 4 (lines 802–862): change of variables `g`, `ū`, `φ̄`, positivity of `D_s g` at
  `(0, φ̄(0), Xφ̄(0))`, and inequality `\eqref{disug2}` on `N_ε`.

## Formalization notes

- In Section 3, Step 4 (lines 805–813), the preprint writes constant `u(0)` and `C(0)` in `g` and
  `u(0) + q · x + G(ū(x))` in `ū`. Here `step4Hamiltonian` uses `θ(x) = u(0) + ⟪q, x⟫` and
  `Xθ(x) = classicalXGrad X θ x` so `g(x, v̄(x), Xv̄(x)) = f(x, v(x), Xv(x))` holds identically on
  a neighborhood of `0` even when `X` varies spatially.
-/

@[expose] public section

open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology
open MeasureTheory Metric Set Filter

namespace Papers.arxiv_2202_14008

/-! ### 2. Step 4 Quadratic Diffeomorphism and Spatial Shift -/

section Step4Defs

variable {m n : ℕ}

/-- Quadratic diffeomorphism `G(s) = s + (β / 2) * s²` used in Step 4 (`main.tex` line 842). -/
noncomputable def step4Poly (β s : ℝ) : ℝ := s + (β / 2) * s ^ 2

lemma step4Poly_def (β s : ℝ) : step4Poly β s = s + (β / 2) * s ^ 2 := rfl

@[simp, grind =]
lemma step4Poly_apply (β s : ℝ) : step4Poly β s = s + (β / 2) * s ^ 2 := rfl

/-- Derivative `G'(s) = 1 + β * s` of `step4Poly β`. -/
noncomputable def step4PolyDeriv (β s : ℝ) : ℝ := 1 + β * s

lemma step4PolyDeriv_def (β s : ℝ) : step4PolyDeriv β s = 1 + β * s := rfl

@[simp, grind =]
lemma step4PolyDeriv_apply (β s : ℝ) : step4PolyDeriv β s = 1 + β * s := rfl

/-- Local inverse `G⁻¹(y) = (-1 + √(1 + 2 β y)) / β` on `{y | 0 < 1 + 2 β y}` for `β > 0`. -/
noncomputable def step4Inv (β y : ℝ) : ℝ := (-1 + Real.sqrt (1 + 2 * β * y)) / β

lemma step4Inv_def (β y : ℝ) : step4Inv β y = (-1 + Real.sqrt (1 + 2 * β * y)) / β := rfl

@[simp]
lemma step4Inv_zero (β : ℝ) : step4Inv β 0 = 0 := by
  simp [step4Inv_def]

lemma step4Poly_step4Inv {β y : ℝ} (hβ : β ≠ 0) (hy : 0 ≤ 1 + 2 * β * y) :
    step4Poly β (step4Inv β y) = y := by
  have hsq : Real.sqrt (1 + 2 * β * y) ^ 2 = 1 + 2 * β * y := Real.sq_sqrt hy
  simp only [step4Poly_def, step4Inv_def]
  field_simp [hβ]
  nlinarith

lemma step4PolyDeriv_step4Inv {β y : ℝ} (hβ : β ≠ 0) :
    step4PolyDeriv β (step4Inv β y) = Real.sqrt (1 + 2 * β * y) := by
  simp only [step4PolyDeriv_def, step4Inv_def]
  field_simp [hβ]
  ring

lemma step4Inv_mono {β y₁ y₂ : ℝ} (hβ : 0 < β) (hy : y₁ ≤ y₂) :
    step4Inv β y₁ ≤ step4Inv β y₂ := by
  simp only [step4Inv_def]
  gcongr

lemma contDiffOn_step4Inv (β : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (step4Inv β) {y : ℝ | 0 < 1 + 2 * β * y} := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ 1 + 2 * β * y) := by fun_prop
  have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ Real.sqrt (1 + 2 * β * y))
      {y : ℝ | 0 < 1 + 2 * β * y} :=
    fun y hy ↦ (hlin.contDiffAt.sqrt (ne_of_gt hy)).contDiffWithinAt
  exact ((contDiffOn_const.add hsqrt).div_const β)

lemma deriv_step4Inv {β y : ℝ} (hβ : β ≠ 0) (hy : 0 < 1 + 2 * β * y) :
    deriv (step4Inv β) y = (Real.sqrt (1 + 2 * β * y))⁻¹ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 2 * β * t) (2 * β) y := by
    simpa using ((hasDerivAt_id y).const_mul (2 * β)).const_add 1
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + 2 * β * t))
      (2 * β / (2 * Real.sqrt (1 + 2 * β * y))) y :=
    hlin.sqrt hy.ne'
  have hfull : HasDerivAt (step4Inv β) ((Real.sqrt (1 + 2 * β * y))⁻¹) y := by
    have h1 := ((hsqrt.const_add (-1 : ℝ)).div_const β)
    refine h1.congr_deriv ?_
    have hsq_ne : Real.sqrt (1 + 2 * β * y) ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    field_simp [hβ, hsq_ne]
  exact hfull.deriv

/-- Spatial shift vector `q` from Step 4 (`main.tex` line 844). -/
noncomputable def step4ShiftVec
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  let p₀ := classicalXGrad X φ 0
  let q₀ := (0, φ 0, p₀)
  gradient φ 0 + partialX f q₀ + partialS f q₀ • gradient φ 0 +
    ∑ j : Fin m, partialP f q₀ j • gradient (fun y ↦ fderiv ℝ φ y (X j y)) 0

/-- Spatial affine shift `θ(x) = u(0) + ⟪q, x⟫` (`main.tex` lines 810–813). -/
noncomputable def step4ShiftFun
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (q x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  u 0 + ⟪q, x⟫_ℝ

/-- Transformed Hamiltonian `g(x, s, p) = f(x, θ(x) + G(s), Xθ(x) + G'(s) p)`
(`main.tex` line 805, corrected with `x`-dependent `θ(x)` and `Xθ(x)`). -/
noncomputable def step4Hamiltonian
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (q : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) : ℝ :=
  f (w.1, step4ShiftFun u q w.1 + step4Poly β w.2.1,
    classicalXGrad X (step4ShiftFun u q) w.1 + step4PolyDeriv β w.2.1 • w.2.2)

private lemma classicalXGrad_step4ShiftFun
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (q x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    classicalXGrad X (step4ShiftFun u q) x i = ⟪q, X i x⟫_ℝ := by
  have hfd : HasFDerivAt (step4ShiftFun u q) (innerSL ℝ q) x :=
    ((innerSL ℝ q).hasFDerivAt (x := x)).const_add (u 0)
  simp [classicalXGrad_apply, hfd.fderiv]

private lemma inner_partialP_step4ShiftVec
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiffOn ℝ 1 f (U ×ˢ (Set.univ ×ˢ Set.univ)))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U) :
    let p₀ := classicalXGrad X φ 0
    ⟪partialP f (0, φ 0, p₀),
      p₀ - classicalXGrad X (step4ShiftFun φ (step4ShiftVec X f φ)) 0⟫_ℝ =
      aronssonEval X f φ 0 := by
  intro p₀
  let q₀ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) := (0, φ 0, p₀)
  let dp := partialP f q₀
  have hXq_coord : ∀ i : Fin m,
      classicalXGrad X (step4ShiftFun φ (step4ShiftVec X f φ)) 0 i =
        p₀ i + horizGradX f X q₀ i + partialS f q₀ * p₀ i +
          ∑ j : Fin m, dp j * fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) 0 (X i 0) := fun i ↦ by
    rw [classicalXGrad_step4ShiftFun]
    simp only [step4ShiftVec, q₀, p₀, dp, inner_add_left, inner_smul_left, sum_inner,
      conj_trivial]
    have h1 : ⟪gradient φ 0, X i 0⟫_ℝ = classicalXGrad X φ 0 i := by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient, classicalXGrad_apply]
    have h2 : ⟪partialX f q₀, X i 0⟫_ℝ = horizGradX f X q₀ i := by
      have hOpen : IsOpen (U ×ˢ ((Set.univ : Set ℝ) ×ˢ
          (Set.univ : Set (EuclideanSpace ℝ (Fin m))))) := hU.prod (isOpen_univ.prod isOpen_univ)
      have hfq : DifferentiableAt ℝ f q₀ :=
        (hf.differentiableOn one_ne_zero q₀ ⟨h0, mem_univ _, mem_univ _⟩).differentiableAt
          (hOpen.mem_nhds ⟨h0, mem_univ _, mem_univ _⟩)
      have hslice : HasFDerivAt (fun y ↦ f (y, φ 0, p₀))
          ((fderiv ℝ f q₀).comp
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (ℝ × EuclideanSpace ℝ (Fin m))))
          0 :=
        hfq.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_left (𝕜 := ℝ) 0 (φ 0, p₀))
      rw [horizGradX_apply, classicalXGrad_apply, partialX_def,
        ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient, hslice.fderiv]
    have h3 : ∀ j : Fin m,
        ⟪gradient (fun y ↦ fderiv ℝ φ y (X j y)) 0, X i 0⟫_ℝ =
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) 0 (X i 0) := fun j ↦ by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
    have hsum3 : ∑ j : Fin m, dp j * ⟪gradient (fun y ↦ fderiv ℝ φ y (X j y)) 0, X i 0⟫_ℝ =
        ∑ j : Fin m, dp j * fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) 0 (X i 0) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [h3 j]
    rw [h1, h2, hsum3]
  rw [aronssonEval_def, aronssonOp_apply, horizHessian_quadratic]
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [PiLp.sub_apply, hXq_coord, RCLike.inner_apply', conj_trivial]
  change (∑ i : Fin m, dp i * (p₀ i - (p₀ i + horizGradX f X q₀ i + partialS f q₀ * p₀ i +
      ∑ j : Fin m, dp j * fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) 0 (X i 0)))) =
    -(∑ i : Fin m, horizGradX f X q₀ i * dp i +
        partialS f q₀ * ∑ i : Fin m, p₀ i * dp i +
        ∑ i : Fin m, ∑ j : Fin m, dp i * dp j * fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) 0 (X i 0))
  have h_term : ∀ i : Fin m,
      dp i * (p₀ i - (p₀ i + horizGradX f X q₀ i + partialS f q₀ * p₀ i +
        ∑ j : Fin m, dp j * fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) 0 (X i 0))) =
      -(horizGradX f X q₀ i * dp i + partialS f q₀ * (p₀ i * dp i) +
        ∑ j : Fin m, dp i * dp j * fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) 0 (X i 0)) := by
    intro i
    have hsum : dp i * ∑ j : Fin m, dp j * fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) 0 (X i 0) =
        ∑ j : Fin m, dp i * dp j * fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) 0 (X i 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    calc dp i * (p₀ i - (p₀ i + horizGradX f X q₀ i + partialS f q₀ * p₀ i +
          ∑ j : Fin m, dp j * fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) 0 (X i 0)))
      _ = -(dp i * horizGradX f X q₀ i + dp i * (partialS f q₀ * p₀ i) +
          dp i * ∑ j : Fin m, dp j * fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) 0 (X i 0)) := by ring
      _ = -(horizGradX f X q₀ i * dp i + partialS f q₀ * (p₀ i * dp i) +
          ∑ j : Fin m, dp i * dp j * fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) 0 (X i 0)) := by
        rw [hsum]; ring
  simp only [h_term, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.mul_sum]

private lemma step4Hamiltonian_properties
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hX2 : ConditionX2 X U)
    {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf1 : ConditionF1 U f) (hf2 : ConditionF2 U f)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (q : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    let g := step4Hamiltonian X f u q β
    ConditionF1 U g ∧ ConditionF2 U g ∧
      (∀ x ∈ U, ∀ s : ℝ, ∀ p : EuclideanSpace ℝ (Fin m),
        partialS g (x, s, p) =
          step4PolyDeriv β s *
            partialS f (x, step4ShiftFun u q x + step4Poly β s,
              classicalXGrad X (step4ShiftFun u q) x + step4PolyDeriv β s • p) +
          β * ⟪partialP f (x, step4ShiftFun u q x + step4Poly β s,
              classicalXGrad X (step4ShiftFun u q) x + step4PolyDeriv β s • p), p⟫_ℝ) ∧
      (∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 v U → ∀ x ∈ U,
        g (x, v x, classicalXGrad X v x) =
          f (x, step4ShiftFun u q x + step4Poly β (v x),
            classicalXGrad X (fun y ↦ step4ShiftFun u q y + step4Poly β (v y)) x)) ∧
      (∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 v U → ∀ x ∈ U,
        aronssonEval X g v x =
          step4PolyDeriv β (v x) *
            aronssonEval X f (fun y ↦ step4ShiftFun u q y + step4Poly β (v y)) x) := by
  intro g
  have hX1 : ∀ j, ContDiffOn ℝ 1 (X j) U := fun j ↦ (hX2 j).of_le one_le_two
  have hXθ_cd2 : ContDiffOn ℝ 2 (classicalXGrad X (step4ShiftFun u q)) U := by
    have hcoord : ∀ i : Fin m, ContDiffOn ℝ 2
        (fun x ↦ classicalXGrad X (step4ShiftFun u q) x i) U := fun i ↦ by
      have heq : (fun x ↦ classicalXGrad X (step4ShiftFun u q) x i) = fun x ↦ ⟪q, X i x⟫_ℝ :=
        funext fun x ↦ classicalXGrad_step4ShiftFun X u q x i
      rw [heq]; exact (innerSL ℝ q).contDiff.comp_contDiffOn (hX2 i)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr hcoord)
  have hθ_cd : ContDiff ℝ 2 (step4ShiftFun u q) := contDiff_const.add (innerSL ℝ q).contDiff
  have hG_cd : ContDiff ℝ 2 (step4Poly β) := by unfold step4Poly; fun_prop
  have hGd_cd : ContDiff ℝ 2 (step4PolyDeriv β) := by unfold step4PolyDeriv; fun_prop
  have hg_f1 : ConditionF1 U g := by
    refine ⟨?_, fun x hx s p ↦ hf1.2 x hx _ _⟩
    let map3 : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) →
        EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) :=
      fun w ↦ (w.1, step4ShiftFun u q w.1 + step4Poly β w.2.1,
        classicalXGrad X (step4ShiftFun u q) w.1 + step4PolyDeriv β w.2.1 • w.2.2)
    have hmap_cd : ContDiffOn ℝ 2 map3 (U ×ˢ (Set.univ ×ˢ Set.univ)) := by
      dsimp only [map3]
      refine contDiffOn_fst.prodMk ?_
      refine ((hθ_cd.contDiffOn.comp contDiffOn_fst fun w _ ↦ mem_univ w.1).add
        (hG_cd.comp (contDiff_fst.comp contDiff_snd)).contDiffOn).prodMk ?_
      exact (hXθ_cd2.comp contDiffOn_fst
          (fun (w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m))
            (hw : w ∈ U ×ˢ (Set.univ ×ˢ Set.univ)) ↦ hw.1)).add
        ((hGd_cd.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.smul
          (contDiff_snd.comp contDiff_snd).contDiffOn)
    exact hf1.1.comp hmap_cd
      (fun (w : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m))
        (hw : w ∈ U ×ˢ (Set.univ ×ˢ Set.univ)) ↦ ⟨hw.1, mem_univ _, mem_univ _⟩)
  have hg_f2 : ConditionF2 U g := fun x hx s ↦ by
    simpa [g, step4Hamiltonian, add_comm] using
      (hf2 x hx (step4ShiftFun u q x + step4Poly β s)).comp_affine
        (step4PolyDeriv β s) (classicalXGrad X (step4ShiftFun u q) x)
  have h_dS : ∀ x ∈ U, ∀ s : ℝ, ∀ p : EuclideanSpace ℝ (Fin m),
      partialS g (x, s, p) =
        step4PolyDeriv β s *
          partialS f (x, step4ShiftFun u q x + step4Poly β s,
            classicalXGrad X (step4ShiftFun u q) x + step4PolyDeriv β s • p) +
        β * ⟪partialP f (x, step4ShiftFun u q x + step4Poly β s,
            classicalXGrad X (step4ShiftFun u q) x + step4PolyDeriv β s • p), p⟫_ℝ := by
    intro x hx s p
    have hOpen : IsOpen (U ×ˢ ((Set.univ : Set ℝ) ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin m))))) := hU.prod (isOpen_univ.prod isOpen_univ)
    let w0 := (x, step4ShiftFun u q x + step4Poly β s,
      classicalXGrad X (step4ShiftFun u q) x + step4PolyDeriv β s • p)
    have hfw : DifferentiableAt ℝ f w0 :=
      (hf1.contDiffOn_one.differentiableOn one_ne_zero w0
        ⟨hx, mem_univ _, mem_univ _⟩).differentiableAt
        (hOpen.mem_nhds ⟨hx, mem_univ _, mem_univ _⟩)
    have h1 : HasDerivAt (fun t : ℝ ↦ step4ShiftFun u q x + step4Poly β t)
        (step4PolyDeriv β s) s := by
      have hG' : HasDerivAt (step4Poly β) (1 + β * s) s := by
        have hp : HasDerivAt (fun t : ℝ ↦ t + (β / 2) * t ^ 2)
            (1 + (β / 2) * (2 * s ^ 1)) s :=
          (hasDerivAt_id s).add ((hasDerivAt_pow 2 s).const_mul (β / 2))
        refine hp.congr_deriv ?_; ring
      exact hG'.const_add _
    have h2 : HasDerivAt
        (fun t : ℝ ↦ classicalXGrad X (step4ShiftFun u q) x + step4PolyDeriv β t • p)
        (β • p) s := by
      have hGd' : HasDerivAt (step4PolyDeriv β) β s := by
        have hp : HasDerivAt (fun t : ℝ ↦ 1 + β * t) (0 + β * 1) s :=
          (hasDerivAt_const s 1).add ((hasDerivAt_id s).const_mul β)
        exact hp.congr_deriv (by ring)
      exact (hGd'.smul_const p).const_add _
    have hcurve : HasDerivAt (fun t : ℝ ↦ (x, step4ShiftFun u q x + step4Poly β t,
        classicalXGrad X (step4ShiftFun u q) x + step4PolyDeriv β t • p))
        (0, step4PolyDeriv β s, β • p) s :=
      (hasDerivAt_const s x).prodMk (h1.prodMk h2)
    have hcomp := hfw.hasFDerivAt.comp_hasDerivAt s hcurve
    rw [partialS_apply]
    change deriv (f ∘ fun t : ℝ ↦ (x, step4ShiftFun u q x + step4Poly β t,
        classicalXGrad X (step4ShiftFun u q) x + step4PolyDeriv β t • p)) s = _
    rw [hcomp.deriv]
    have hlin : fderiv ℝ f w0 (0, step4PolyDeriv β s, β • p) =
        step4PolyDeriv β s * fderiv ℝ f w0 (0, 1, 0) +
          β * fderiv ℝ f w0 (0, 0, p) := by
      have hvec : (0, step4PolyDeriv β s, β • p) =
          step4PolyDeriv β s • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ),
            (0 : EuclideanSpace ℝ (Fin m))) +
          β • ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), p) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hlin]
    have hs_eq : fderiv ℝ f w0 (0, 1, 0) = partialS f w0 := by
      have hc : HasDerivAt (fun t ↦ f (w0.1, t, w0.2.2)) (fderiv ℝ f w0 (0, 1, 0)) w0.2.1 :=
        hfw.hasFDerivAt.comp_hasDerivAt w0.2.1
          ((hasDerivAt_const w0.2.1 w0.1).prodMk
            ((hasDerivAt_id w0.2.1).prodMk (hasDerivAt_const w0.2.1 w0.2.2)))
      rw [partialS_def, hc.deriv]
    have hp_eq : fderiv ℝ f w0 (0, 0, p) = ⟪partialP f w0, p⟫_ℝ := by
      let ι : EuclideanSpace ℝ (Fin m) →L[ℝ]
          EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) :=
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
          (ℝ × EuclideanSpace ℝ (Fin m))).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin m)))
      have hmap : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin m) ↦ (w0.1, w0.2.1, r)) ι w0.2.2 :=
        ((hasFDerivAt_const (𝕜 := ℝ) w0.1 w0.2.2).prodMk
          ((hasFDerivAt_const (𝕜 := ℝ) w0.2.1 w0.2.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) w0.2.2))
          ).congr_fderiv (by ext v <;> simp [ι])
      have hc := hfw.hasFDerivAt.comp w0.2.2 hmap
      rw [partialP_def, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
      change (fderiv ℝ f w0) (0, 0, p) = (fderiv ℝ (f ∘ fun r ↦ (w0.1, w0.2.1, r)) w0.2.2) p
      rw [hc.fderiv, ContinuousLinearMap.comp_apply]
      simp [ι]
    rw [hs_eq, hp_eq]
  have h_comp_xgrad : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 v U → ∀ x ∈ U,
      g (x, v x, classicalXGrad X v x) =
        f (x, step4ShiftFun u q x + step4Poly β (v x),
          classicalXGrad X (fun y ↦ step4ShiftFun u q y + step4Poly β (v y)) x) := by
    intro v hv x hx
    have hv_at : DifferentiableAt ℝ v x :=
      ((hv.of_le one_le_two).differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
    have hθ_at : DifferentiableAt ℝ (step4ShiftFun u q) x :=
      (hθ_cd.differentiable (by simp)) x
    have hG_at : HasDerivAt (step4Poly β) (step4PolyDeriv β (v x)) (v x) := by
      have hp : HasDerivAt (fun t : ℝ ↦ t + (β / 2) * t ^ 2)
          (1 + (β / 2) * (2 * (v x) ^ 1)) (v x) :=
        (hasDerivAt_id (v x)).add ((hasDerivAt_pow 2 (v x)).const_mul (β / 2))
      refine hp.congr_deriv ?_; simp [step4PolyDeriv]; ring
    have hGv_at : DifferentiableAt ℝ (fun y ↦ step4Poly β (v y)) x :=
      hG_at.differentiableAt.comp x hv_at
    have hX_sum : classicalXGrad X (fun y ↦ step4ShiftFun u q y + step4Poly β (v y)) x =
        classicalXGrad X (step4ShiftFun u q) x +
          step4PolyDeriv β (v x) • classicalXGrad X v x := by
      ext j
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, classicalXGrad_apply, classicalXGrad_apply,
        classicalXGrad_apply, fderiv_fun_add hθ_at hGv_at, add_apply]
      have hcomp_fd := (hG_at.hasFDerivAt.comp x hv_at.hasFDerivAt).fderiv
      change fderiv ℝ (step4ShiftFun u q) x (X j x) +
        fderiv ℝ (step4Poly β ∘ v) x (X j x) = _
      rw [hcomp_fd]; simp [mul_comm]
    simp only [g, step4Hamiltonian, hX_sum]
  have h_aronsson : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 v U → ∀ x ∈ U,
      aronssonEval X g v x =
        step4PolyDeriv β (v x) *
          aronssonEval X f (fun y ↦ step4ShiftFun u q y + step4Poly β (v y)) x := by
    intro v hv x hx
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ step4ShiftFun u q y + step4Poly β (v y)
    have hφ_cd : ContDiffOn ℝ 2 φ U :=
      hθ_cd.contDiffOn.add (hG_cd.comp_contDiffOn hv)
    have h_eq_fn : EqOn (fun y ↦ g (y, v y, classicalXGrad X v y))
        (fun y ↦ f (y, φ y, classicalXGrad X φ y)) U :=
      fun y hy ↦ h_comp_xgrad v hv y hy
    have h_xgrad_eq : classicalXGrad X (fun y ↦ g (y, v y, classicalXGrad X v y)) x =
        classicalXGrad X (fun y ↦ f (y, φ y, classicalXGrad X φ y)) x := by
      have hev : (fun y ↦ g (y, v y, classicalXGrad X v y)) =ᶠ[𝓝 x]
          fun y ↦ f (y, φ y, classicalXGrad X φ y) :=
        eventuallyEq_of_mem (hU.mem_nhds hx) h_eq_fn
      ext j; simp [classicalXGrad_apply, hev.fderiv_eq]
    have h_pP : partialP g (x, v x, classicalXGrad X v x) =
        step4PolyDeriv β (v x) • partialP f (x, φ x, classicalXGrad X φ x) := by
      have hOpen : IsOpen (U ×ˢ ((Set.univ : Set ℝ) ×ˢ
          (Set.univ : Set (EuclideanSpace ℝ (Fin m))))) := hU.prod (isOpen_univ.prod isOpen_univ)
      let p_f := classicalXGrad X φ x
      have hp_f_eq : classicalXGrad X (step4ShiftFun u q) x +
          step4PolyDeriv β (v x) • classicalXGrad X v x = p_f := by
        ext j
        have hv_at : DifferentiableAt ℝ v x :=
          ((hv.of_le one_le_two).differentiableOn one_ne_zero x hx).differentiableAt
            (hU.mem_nhds hx)
        have hθ_at : DifferentiableAt ℝ (step4ShiftFun u q) x :=
          (hθ_cd.differentiable (by simp)) x
        have hG_at : HasDerivAt (step4Poly β) (step4PolyDeriv β (v x)) (v x) := by
          have hp : HasDerivAt (fun t : ℝ ↦ t + (β / 2) * t ^ 2)
              (1 + (β / 2) * (2 * (v x) ^ 1)) (v x) :=
            (hasDerivAt_id (v x)).add ((hasDerivAt_pow 2 (v x)).const_mul (β / 2))
          refine hp.congr_deriv ?_; simp [step4PolyDeriv]; ring
        have hGv_at := hG_at.differentiableAt.comp x hv_at
        have hfd_φ : fderiv ℝ φ x =
            fderiv ℝ (step4ShiftFun u q) x + fderiv ℝ (step4Poly β ∘ v) x :=
          fderiv_fun_add hθ_at hGv_at
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, classicalXGrad_apply,
          classicalXGrad_apply, classicalXGrad_apply, hfd_φ, add_apply]
        have hcomp_fd := (hG_at.hasFDerivAt.comp x hv_at.hasFDerivAt).fderiv
        rw [hcomp_fd]; simp [mul_comm]
      have hfw : DifferentiableAt ℝ f (x, φ x, p_f) :=
        (hf1.contDiffOn_one.differentiableOn one_ne_zero (x, φ x, p_f)
          ⟨hx, mem_univ _, mem_univ _⟩).differentiableAt
          (hOpen.mem_nhds ⟨hx, mem_univ _, mem_univ _⟩)
      let L : EuclideanSpace ℝ (Fin m) →L[ℝ]
          EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) :=
        ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
          (ℝ × EuclideanSpace ℝ (Fin m))).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin m)))).comp
          (step4PolyDeriv β (v x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
      have hmap : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin m) ↦
          (x, step4ShiftFun u q x + step4Poly β (v x),
            classicalXGrad X (step4ShiftFun u q) x + step4PolyDeriv β (v x) • r))
          L (classicalXGrad X v x) := by
        have h_aff : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin m) ↦
            classicalXGrad X (step4ShiftFun u q) x + step4PolyDeriv β (v x) • r)
            (step4PolyDeriv β (v x) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
            (classicalXGrad X v x) :=
          ((hasFDerivAt_id (classicalXGrad X v x)).const_smul (step4PolyDeriv β (v x))).const_add _
        exact ((hasFDerivAt_const (𝕜 := ℝ) x (classicalXGrad X v x)).prodMk
          ((hasFDerivAt_const (𝕜 := ℝ) _ (classicalXGrad X v x)).prodMk h_aff)).congr_fderiv
          (by ext r <;> simp [L])
      have hcomp : HasFDerivAt (fun r ↦ g (x, v x, r))
          ((fderiv ℝ f (x, φ x, p_f)).comp L) (classicalXGrad X v x) := by
        have hpt : (x, step4ShiftFun u q x + step4Poly β (v x),
            classicalXGrad X (step4ShiftFun u q) x +
              step4PolyDeriv β (v x) • classicalXGrad X v x) = (x, φ x, p_f) := by
          rw [hp_f_eq]
        have hfw_pt : HasFDerivAt f (fderiv ℝ f (x, φ x, p_f))
            (x, step4ShiftFun u q x + step4Poly β (v x),
              classicalXGrad X (step4ShiftFun u q) x +
                step4PolyDeriv β (v x) • classicalXGrad X v x) := by
          rw [hpt]; exact hfw.hasFDerivAt
        exact hfw_pt.comp (classicalXGrad X v x) hmap
      ext j
      rw [partialP_apply, PiLp.smul_apply, smul_eq_mul, partialP_apply]
      have h1 : ⟪gradient (fun r ↦ g (x, v x, r)) (classicalXGrad X v x),
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
          fderiv ℝ (fun r ↦ g (x, v x, r)) (classicalXGrad X v x)
            (EuclideanSpace.single j 1) := by
        rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
      have h2 : ⟪gradient (fun r ↦ f (x, φ x, r)) p_f,
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
          fderiv ℝ (fun r ↦ f (x, φ x, r)) p_f (EuclideanSpace.single j 1) := by
        rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
      have hcoord_l : gradient (fun r ↦ g (x, v x, r)) (classicalXGrad X v x) j =
          ⟪gradient (fun r ↦ g (x, v x, r)) (classicalXGrad X v x),
            EuclideanSpace.single j 1⟫_ℝ := by
        rw [PiLp.inner_apply]; simp
      have hcoord_r : gradient (fun r ↦ f (x, φ x, r)) p_f j =
          ⟪gradient (fun r ↦ f (x, φ x, r)) p_f, EuclideanSpace.single j 1⟫_ℝ := by
        rw [PiLp.inner_apply]; simp
      rw [hcoord_l, hcoord_r, h1, h2, hcomp.fderiv, ContinuousLinearMap.comp_apply]
      have hL_val : L (EuclideanSpace.single j (1 : ℝ)) =
          step4PolyDeriv β (v x) • (0, 0, EuclideanSpace.single j (1 : ℝ)) := by
        ext <;> simp [L]
      rw [hL_val, map_smul, smul_eq_mul]
      have hslice : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin m) ↦ f (x, φ x, r))
          ((fderiv ℝ f (x, φ x, p_f)).comp
            ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
              (ℝ × EuclideanSpace ℝ (Fin m))).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin m))))) p_f :=
        hfw.hasFDerivAt.comp p_f
          (((hasFDerivAt_const (𝕜 := ℝ) x p_f).prodMk
            ((hasFDerivAt_const (𝕜 := ℝ) (φ x) p_f).prodMk
              (hasFDerivAt_id (𝕜 := ℝ) p_f))).congr_fderiv (by ext r <;> simp))
      rw [hslice.fderiv]; rfl
    rw [aronssonEval_eq_neg_inner_classicalXGrad hU hX1 hg_f1.contDiffOn_one hv hx,
      aronssonEval_eq_neg_inner_classicalXGrad hU hX1 hf1.contDiffOn_one hφ_cd hx,
      h_xgrad_eq, h_pP, inner_smul_right]
    ring
  exact ⟨hg_f1, hg_f2, h_dS, h_comp_xgrad, h_aronsson⟩

private lemma supremalFunctional_eq_of_ae_eq
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {f g : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {gu gv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hgu : HasWeakXGradOn X V u gu) (hgv : HasWeakXGradOn X V v gv)
    (hae : ∀ᵐ x ∂volume.restrict V, g (x, u x, gu x) = f (x, v x, gv x)) :
    supremalFunctional X g u V = supremalFunctional X f v V := by
  have hwith : supremalFunctionalWith g u gu V = supremalFunctionalWith f v gv V := by
    rw [supremalFunctionalWith_def, supremalFunctionalWith_def]
    refine eLpNormEssSup_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  calc supremalFunctional X g u V
    _ = supremalFunctionalWith g u gu V :=
        supremalFunctional_eq_of_unique_ae hgu (fun g' hg' ↦ hasWeakXGradOn_unique_ae hV hg' hgu)
    _ = supremalFunctionalWith f v gv V := hwith
    _ = supremalFunctional X f v V :=
        (supremalFunctional_eq_of_unique_ae hgv
          (fun g' hg' ↦ hasWeakXGradOn_unique_ae hV hg' hgv)).symm

/-! ### 3. Step 4 Main Reduction and Subsolution Competitor Inequality `\eqref{disug2}` -/

/-- **Step 4 reduction (`main.tex` lines 802–858)**: reduces a viscosity subsolution test at `0 ∈ U`
to a transformed Hamiltonian `g`, absolute minimizer `ū`, and `C²` test function `φ̄` satisfying
`ū(0) = φ̄(0) = 0`, `A_g[φ̄](0) > 0`, and local monotonicity `s ↦ g(x, s, p)` on `[-η₁, η₁]`. -/
theorem exists_step4_monotone_hamiltonian
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U)
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX2 : ConditionX2 X U)
    {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf1 : ConditionF1 U f) (hf2 : ConditionF2 U f)
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsAbsoluteMinimizer X U f u)
    (hφ : ContDiffOn ℝ 2 φ U) (htouch : TouchesFromAboveAt U u φ 0)
    (hA : 0 < aronssonEval X f φ 0) :
    ∃ (r₀ r₁ η₁ : ℝ) (g : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
      (uBar φBar : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < r₀ ∧ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ ⊆ U ∧
      0 < r₁ ∧ r₁ ≤ r₀ ∧ 0 < η₁ ∧
      ConditionF1 (ball 0 r₀) g ∧ ConditionF2 (ball 0 r₀) g ∧
      IsAbsoluteMinimizer X (ball 0 r₀) g uBar ∧
      ContDiffOn ℝ 2 φBar (ball 0 r₀) ∧
      uBar 0 = 0 ∧ φBar 0 = 0 ∧
      TouchesFromAboveAt (ball 0 r₀) uBar φBar 0 ∧
      0 < aronssonEval X g φBar 0 ∧
      ∀ x ∈ ball 0 r₁, ∀ s₁ ∈ Icc (-η₁) η₁, ∀ s₂ ∈ Icc (-η₁) η₁, s₁ ≤ s₂ →
        ∀ p ∈ closedBall (classicalXGrad X φBar 0) η₁, g (x, s₁, p) ≤ g (x, s₂, p) := by
  have hX1 : ∀ j, ContDiffOn ℝ 1 (X j) U := fun j ↦ (hX2 j).of_le one_le_two
  let p₀ := classicalXGrad X φ 0
  let ds₀ := partialS f (0, φ 0, p₀)
  let β : ℝ := (|ds₀| + 1) / aronssonEval X f φ 0
  have hβ_pos : 0 < β := div_pos (by positivity) hA
  have hds_pos : 0 < ds₀ + β * aronssonEval X f φ 0 := by
    have hmul : β * aronssonEval X f φ 0 = |ds₀| + 1 := div_mul_cancel₀ _ hA.ne'
    linarith [neg_abs_le ds₀]
  let q := step4ShiftVec X f φ
  let θ := step4ShiftFun u q
  let g := step4Hamiltonian X f u q β
  have hθ_eq_φ : θ = step4ShiftFun φ q := by
    ext x; simp [θ, step4ShiftFun, htouch.1]
  have hθ_cd : ContDiff ℝ 2 θ := contDiff_const.add (innerSL ℝ q).contDiff
  have h_pos_nbd : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      u x ≤ φ x ∧ 0 < 1 + 2 * β * (u x - θ x) ∧ 0 < 1 + 2 * β * (φ x - θ x) := by
    refine htouch.2.and (Filter.Eventually.and ?_ ?_)
    · have hc : ContinuousAt (fun x ↦ 1 + 2 * β * (u x - θ x)) 0 :=
        continuousAt_const.add (continuousAt_const.mul
          ((hu.1.continuousAt (hU.mem_nhds h0)).sub hθ_cd.continuous.continuousAt))
      have hv0 : 1 + 2 * β * (u 0 - θ 0) = 1 := by simp [θ, step4ShiftFun]
      exact hc.eventually (lt_mem_nhds (by dsimp only; rw [hv0]; exact zero_lt_one))
    · have hc : ContinuousAt (fun x ↦ 1 + 2 * β * (φ x - θ x)) 0 :=
        continuousAt_const.add (continuousAt_const.mul
          (((hφ.of_le one_le_two).continuousOn.continuousAt (hU.mem_nhds h0)).sub
            hθ_cd.continuous.continuousAt))
      have hv0 : 1 + 2 * β * (φ 0 - θ 0) = 1 := by simp [θ, step4ShiftFun, htouch.1]
      exact hc.eventually (lt_mem_nhds (by dsimp only; rw [hv0]; exact zero_lt_one))
  obtain ⟨r_nbd, hr_nbd, h_nbd_sub⟩ := Metric.mem_nhds_iff.mp h_pos_nbd
  obtain ⟨r_U, hr_U, h_U_sub⟩ := Metric.isOpen_iff.mp hU 0 h0
  let r₀ : ℝ := min r_nbd r_U / 2
  have hr₀ : 0 < r₀ := half_pos (lt_min hr_nbd hr_U)
  have hcl_U : closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ ⊆ U :=
    (closedBall_subset_ball ((half_lt_self (lt_min hr_nbd hr_U)).trans_le
      (min_le_right _ _))).trans h_U_sub
  have hcl_nbd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀,
      u x ≤ φ x ∧ 0 < 1 + 2 * β * (u x - θ x) ∧ 0 < 1 + 2 * β * (φ x - θ x) := fun x hx ↦
    h_nbd_sub ((closedBall_subset_ball ((half_lt_self (lt_min hr_nbd hr_U)).trans_le
      (min_le_left _ _))) hx)
  let U₀ := ball (0 : EuclideanSpace ℝ (Fin n)) r₀
  have hU₀_U : U₀ ⊆ U := ball_subset_closedBall.trans hcl_U
  obtain ⟨hg_f1, hg_f2, h_dS, _, h_aronsson⟩ := step4Hamiltonian_properties isOpen_ball
    (fun j ↦ (hX2 j).mono hU₀_U) (hf1.mono_domain hU₀_U) (hf2.mono_domain hU₀_U) u q β
  let uBar : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ step4Inv β (u x - θ x)
  let φBar : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ step4Inv β (φ x - θ x)
  have huBar0 : uBar 0 = 0 := by simp [uBar, θ, step4ShiftFun, step4Inv_zero β]
  have hφBar0 : φBar 0 = 0 := by
    simp [φBar, θ, step4ShiftFun, htouch.1, step4Inv_zero β]
  have hI_open : IsOpen {y : ℝ | 0 < 1 + 2 * β * y} :=
    isOpen_lt continuous_const (by fun_prop)
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (step4Inv β) {y : ℝ | 0 < 1 + 2 * β * y} :=
    contDiffOn_step4Inv β
  have hφBar_cd : ContDiffOn ℝ 2 φBar U₀ :=
    (hinv_cd.of_le (by simp)).comp ((hφ.mono hU₀_U).sub hθ_cd.contDiffOn)
      fun x hx ↦ (hcl_nbd x (ball_subset_closedBall hx)).2.2
  have huBar_cont : ContinuousOn uBar U₀ :=
    hinv_cd.continuousOn.comp ((hu.1.mono hU₀_U).sub hθ_cd.continuous.continuousOn)
      fun x hx ↦ (hcl_nbd x (ball_subset_closedBall hx)).2.1
  have htouchBar : TouchesFromAboveAt U₀ uBar φBar 0 := by
    refine ⟨by rw [huBar0, hφBar0], ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀)] with x hx
    exact step4Inv_mono hβ_pos (sub_le_sub_right (hcl_nbd x (ball_subset_closedBall hx)).1 (θ x))
  have hφ_recon : ∀ x ∈ U₀, step4ShiftFun u q x + step4Poly β (φBar x) = φ x := fun x hx ↦ by
    have hpos := (hcl_nbd x (ball_subset_closedBall hx)).2.2
    rw [step4Poly_step4Inv hβ_pos.ne' hpos.le, add_sub_cancel]
  have hA_bar : 0 < aronssonEval X g φBar 0 := by
    have h1 := h_aronsson φBar hφBar_cd 0 (mem_ball_self hr₀)
    have hev : (fun y ↦ step4ShiftFun u q y + step4Poly β (φBar y)) =ᶠ[𝓝 0] φ :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr₀)) hφ_recon
    have haron_eq : aronssonEval X f (fun y ↦ step4ShiftFun u q y + step4Poly β (φBar y)) 0 =
        aronssonEval X f φ 0 := by
      rw [aronssonEval_def, aronssonEval_def, aronssonOp_apply, aronssonOp_apply]
      have h0_eq : step4ShiftFun u q 0 + step4Poly β (φBar 0) = φ 0 :=
        hφ_recon 0 (mem_ball_self hr₀)
      have hx0 : classicalXGrad X (fun y ↦ step4ShiftFun u q y + step4Poly β (φBar y)) 0 =
          classicalXGrad X φ 0 := by
        have hfd0 : fderiv ℝ (fun y ↦ step4ShiftFun u q y + step4Poly β (φBar y)) 0 =
            fderiv ℝ φ 0 := hev.fderiv_eq
        ext j; simp only [classicalXGrad_apply, hfd0]
      have hH0 : horizHessian X (fun y ↦ step4ShiftFun u q y + step4Poly β (φBar y)) 0 =
          horizHessian X φ 0 := by
        ext i j
        have hfd_ev :
            (fun y ↦ fderiv ℝ (fun z ↦ step4ShiftFun u q z + step4Poly β (φBar z)) y) =ᶠ[𝓝 0]
            fderiv ℝ φ := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀)] with y hy
          exact (eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hφ_recon).fderiv_eq
        have hxi :
            (fun y ↦ fderiv ℝ (fun z ↦ step4ShiftFun u q z + step4Poly β (φBar z)) y
              (X i y)) =ᶠ[𝓝 0]
            (fun y ↦ fderiv ℝ φ y (X i y)) :=
          hfd_ev.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy]
        have hxj :
            (fun y ↦ fderiv ℝ (fun z ↦ step4ShiftFun u q z + step4Poly β (φBar z)) y
              (X j y)) =ᶠ[𝓝 0]
            (fun y ↦ fderiv ℝ φ y (X j y)) :=
          hfd_ev.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy]
        have hfdi :
            fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ step4ShiftFun u q z + step4Poly β (φBar z)) y
              (X i y)) 0 = fderiv ℝ (fun y ↦ fderiv ℝ φ y (X i y)) 0 := hxi.fderiv_eq
        have hfdj :
            fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ step4ShiftFun u q z + step4Poly β (φBar z)) y
              (X j y)) 0 = fderiv ℝ (fun y ↦ fderiv ℝ φ y (X j y)) 0 := hxj.fderiv_eq
        simp only [horizHessian_apply, hfdi, hfdj]
      rw [h0_eq, hx0, hH0]
    rw [h1, haron_eq, hφBar0, step4PolyDeriv_apply, mul_zero, add_zero, one_mul]
    exact hA
  have hdS_bar : 0 < partialS g (0, φBar 0, classicalXGrad X φBar 0) := by
    rw [h_dS 0 (mem_ball_self hr₀) (φBar 0) (classicalXGrad X φBar 0), hφBar0,
      step4PolyDeriv_apply, mul_zero, add_zero, one_mul, step4Poly_apply, zero_pow two_ne_zero,
      mul_zero, add_zero, one_smul, add_zero]
    have hXφBar0 : classicalXGrad X φBar 0 =
        classicalXGrad X φ 0 - classicalXGrad X θ 0 := by
      have hφ_at : DifferentiableAt ℝ φ 0 :=
        ((hφ.of_le one_le_two).differentiableOn one_ne_zero 0 h0).differentiableAt (hU.mem_nhds h0)
      have hθ_at : DifferentiableAt ℝ θ 0 := (hθ_cd.differentiable (by simp)) 0
      have hsub_at : DifferentiableAt ℝ (fun y ↦ φ y - θ y) 0 := hφ_at.sub hθ_at
      have hsub0 : φ 0 - θ 0 = 0 := by simp [θ, step4ShiftFun, htouch.1]
      have hinv_at : HasDerivAt (step4Inv β) 1 (φ 0 - θ 0) := by
        rw [hsub0]
        have hd := deriv_step4Inv hβ_pos.ne' (by norm_num : (0 : ℝ) < 1 + 2 * β * 0)
        have hcont_at : DifferentiableAt ℝ (step4Inv β) 0 :=
          (hinv_cd.differentiableOn (by simp) 0 (by norm_num)).differentiableAt
            (hI_open.mem_nhds (by norm_num))
        simpa [hd] using hcont_at.hasDerivAt
      have hcomp := (hinv_at.hasFDerivAt.comp 0 hsub_at.hasFDerivAt).fderiv
      ext j
      change fderiv ℝ (step4Inv β ∘ fun y ↦ φ y - θ y) 0 (X j 0) = _
      rw [hcomp, ContinuousLinearMap.comp_apply, fderiv_fun_sub hφ_at hθ_at]
      simp [classicalXGrad_apply]
    have hθ_val0 : step4ShiftFun u q 0 = φ 0 := by simp [step4ShiftFun, htouch.1]
    have hXθ_sum0 : classicalXGrad X (step4ShiftFun u q) 0 +
        (classicalXGrad X φ 0 - classicalXGrad X θ 0) = p₀ := by
      change classicalXGrad X θ 0 + (p₀ - classicalXGrad X θ 0) = p₀; abel
    rw [hXφBar0, hθ_val0, hXθ_sum0]
    have h_inner := inner_partialP_step4ShiftVec (X := X) (φ := φ) hU hf1.contDiffOn_one h0
    dsimp only at h_inner
    have h_inner' : ⟪partialP f (0, φ 0, p₀), classicalXGrad X φ 0 - classicalXGrad X θ 0⟫_ℝ =
        aronssonEval X f φ 0 := by
      rw [hθ_eq_φ]; exact h_inner
    dsimp only [ds₀] at hds_pos
    rw [h_inner']
    exact hds_pos
  have huBar_min : IsAbsoluteMinimizer X U₀ g uBar := by
    have hu_U₀ : IsAbsoluteMinimizer X U₀ f u := hu.restrict_open hU₀_U
    obtain ⟨_, gu, hwgu, hgu_top⟩ := hu_U₀.2.1
    have hX1_U₀ : ∀ j, ContDiffOn ℝ 1 (X j) U₀ := fun j ↦ (hX1 j).mono hU₀_U
    have hθ_wg : HasWeakXGradOn X U₀ θ (classicalXGrad X θ) :=
      hasWeakXGradOn_of_contDiffOn isOpen_ball hX1_U₀
        (hθ_cd.of_le one_le_two).contDiffOn
    have hXθ_cont : ContinuousOn (classicalXGrad X θ) (closedBall 0 r₀) := by
      have hcoord : ∀ j : Fin m, ContinuousOn (fun x ↦ classicalXGrad X θ x j) (closedBall 0 r₀) :=
        fun j ↦ by
          simpa [classicalXGrad_apply] using
            ((hθ_cd.continuous_fderiv (by simp)).continuousOn.clm_apply
              ((hX1 j).continuousOn.mono hcl_U))
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr hcoord)
    obtain ⟨Bθ, hBθ⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀).exists_bound_of_continuousOn
        hθ_cd.continuous.continuousOn
    obtain ⟨Lθ, hLθ⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀).exists_bound_of_continuousOn
        hXθ_cont
    have hθ_mem : MemWX1p X U₀ ⊤ θ :=
      ⟨memLp_top_of_bound hθ_cd.continuous.aestronglyMeasurable (max Bθ 0)
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
          (hBθ x (ball_subset_closedBall hx)).trans (le_max_left _ _)),
       classicalXGrad X θ, hθ_wg,
       memLp_top_of_bound hθ_wg.2.1.aestronglyMeasurable (max Lθ 0)
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
          (hLθ x (ball_subset_closedBall hx)).trans (le_max_left _ _))⟩
    have hsub_wg : HasWeakXGradOn X U₀ (fun x ↦ u x - θ x)
        (fun x ↦ gu x - classicalXGrad X θ x) :=
      hwgu.add isOpen_ball hX1_U₀ hθ_wg.neg
    have hsub_loc : MemWX1pLoc X U₀ ⊤ (fun x ↦ u x - θ x) :=
      (hu_U₀.2.1.add isOpen_ball hX1_U₀ hθ_mem.neg).memWX1pLoc
    have hwg_uBar := hasWeakXGradOn_comp_contDiffOn isOpen_ball hX1_U₀
      ((hu.1.mono hU₀_U).sub hθ_cd.continuous.continuousOn) hsub_wg hsub_loc
      hI_open (fun x hx ↦ (hcl_nbd x (ball_subset_closedBall hx)).2.1) hinv_cd
    let guBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
      fun x ↦ deriv (step4Inv β) (u x - θ x) • (gu x - classicalXGrad X θ x)
    have hwg_uBar' : HasWeakXGradOn X U₀ uBar guBar := hwg_uBar
    have huBar_mem : MemWX1p X U₀ ⊤ uBar := by
      have huBar_cl : ContinuousOn uBar (closedBall 0 r₀) :=
        hinv_cd.continuousOn.comp ((hu.1.mono hcl_U).sub hθ_cd.continuous.continuousOn)
          fun x hx ↦ (hcl_nbd x hx).2.1
      obtain ⟨BuBar, hBuBar⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀).exists_bound_of_continuousOn
          huBar_cl
      have huBar_top : MemLp uBar ⊤ (volume.restrict U₀) := by
        refine memLp_top_of_bound
          (huBar_cont.aestronglyMeasurable measurableSet_ball) (max BuBar 0) ?_
        rw [ae_restrict_iff' measurableSet_ball]
        exact Eventually.of_forall fun x hx ↦
          (hBuBar x (ball_subset_closedBall hx)).trans (le_max_left _ _)
      refine ⟨huBar_top, guBar, hwg_uBar', ?_⟩
      have h_sqrt_min : ∃ c > 0, ∀ x ∈ U₀, c ≤ Real.sqrt (1 + 2 * β * (u x - θ x)) := by
        have hcont : ContinuousOn (fun x ↦ Real.sqrt (1 + 2 * β * (u x - θ x)))
            (closedBall 0 r₀) :=
          Real.continuous_sqrt.comp_continuousOn
            (continuousOn_const.add (continuousOn_const.mul
              ((hu.1.mono hcl_U).sub hθ_cd.continuous.continuousOn)))
        obtain ⟨x_min, hx_min, hmin⟩ :=
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀).exists_isMinOn
            ⟨0, mem_closedBall_self hr₀.le⟩ hcont
        refine ⟨Real.sqrt (1 + 2 * β * (u x_min - θ x_min)),
          Real.sqrt_pos.mpr (hcl_nbd x_min hx_min).2.1,
          fun x hx ↦ hmin (ball_subset_closedBall hx)⟩
      obtain ⟨c, hc_pos, hc_le⟩ := h_sqrt_min
      have hgu_bdd : ∃ Lg : ℝ, 0 ≤ Lg ∧ ∀ᵐ x ∂volume.restrict U₀, ‖gu x‖ ≤ Lg := by
        have htop : eLpNormEssSup gu (volume.restrict U₀) ≠ ⊤ := by
          rw [← eLpNorm_exponent_top hgu_top.aestronglyMeasurable]; exact hgu_top.eLpNorm_lt_top.ne
        refine ⟨(eLpNormEssSup gu (volume.restrict U₀)).toReal, ENNReal.toReal_nonneg, ?_⟩
        filter_upwards [eNorm_ae_le_eLpNormEssSup gu (volume.restrict U₀)] with x hx
        rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop] at hx
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx
      obtain ⟨Lg, hLg0, hgu_ae⟩ := hgu_bdd
      refine memLp_top_of_bound hwg_uBar'.2.1.aestronglyMeasurable (c⁻¹ * (Lg + max Lθ 0)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball, hgu_ae] with x hx hgx
      have hder : deriv (step4Inv β) (u x - θ x) =
          (Real.sqrt (1 + 2 * β * (u x - θ x)))⁻¹ :=
        deriv_step4Inv hβ_pos.ne' (hcl_nbd x (ball_subset_closedBall hx)).2.1
      dsimp only [guBar]
      rw [norm_smul, hder, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      refine mul_le_mul (inv_anti₀ hc_pos (hc_le x hx)) ?_
        (norm_nonneg _) (inv_nonneg.mpr hc_pos.le)
      exact (norm_sub_le _ _).trans (add_le_add hgx
        ((hLθ x (ball_subset_closedBall hx)).trans (le_max_left _ _)))
    refine ⟨huBar_cont, huBar_mem, fun V hV vBar hvBar_cont hvBar_mem hbd ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ θ x + step4Poly β (vBar x)
    have hv_cont : ContinuousOn v (closure V) :=
      hθ_cd.continuous.continuousOn.add
        ((by unfold step4Poly; fun_prop : Continuous (step4Poly β)).comp_continuousOn hvBar_cont)
    obtain ⟨hvBar_top, gvBar, hwgvBar, hgvBar_top⟩ := hvBar_mem
    have hvBar_loc : MemWX1pLoc X V ⊤ vBar := fun W hW ↦
      ⟨hvBar_top.mono_measure (Measure.restrict_mono hW.subset le_rfl), gvBar,
        hwgvBar.mono hW.subset, hgvBar_top.mono_measure (Measure.restrict_mono hW.subset le_rfl)⟩
    have hX1_V : ∀ j, ContDiffOn ℝ 1 (X j) V := fun j ↦ (hX1 j).mono (hV.subset.trans hU₀_U)
    have hG_cd2 : ContDiffOn ℝ (⊤ : ℕ∞) (step4Poly β) univ := by unfold step4Poly; fun_prop
    have hwg_GvBar := hasWeakXGradOn_comp_contDiffOn hV.isOpen hX1_V
      (hvBar_cont.mono subset_closure) hwgvBar hvBar_loc
      isOpen_univ (fun _ _ ↦ mem_univ _) hG_cd2
    have hθ_wgV := hasWeakXGradOn_of_contDiffOn hV.isOpen hX1_V
      ((hθ_cd.of_le one_le_two).contDiffOn (s := V))
    have hwg_v : HasWeakXGradOn X V v
        (fun x ↦ classicalXGrad X θ x + step4PolyDeriv β (vBar x) • gvBar x) := by
      refine (hθ_wgV.add hV.isOpen hX1_V hwg_GvBar).congr_ae EventuallyEq.rfl ?_
      refine Eventually.of_forall fun x ↦ ?_
      have hder : deriv (step4Poly β) (vBar x) = step4PolyDeriv β (vBar x) := by
        have hp : HasDerivAt (fun t : ℝ ↦ t + (β / 2) * t ^ 2)
            (1 + (β / 2) * (2 * (vBar x) ^ 1)) (vBar x) :=
          (hasDerivAt_id (vBar x)).add ((hasDerivAt_pow 2 (vBar x)).const_mul (β / 2))
        exact (hp.congr_deriv (by simp [step4PolyDeriv]; ring)).deriv
      simp [hder]
    have hv_mem : MemWX1p X V ⊤ v := by
      obtain ⟨Bv_top, hBv_top⟩ := hV.isCompact_closure.exists_bound_of_continuousOn hv_cont
      have hv_top : MemLp v ⊤ (volume.restrict V) := by
        refine memLp_top_of_bound
          ((hv_cont.mono subset_closure).aestronglyMeasurable hV.isOpen.measurableSet)
          (max Bv_top 0) ?_
        rw [ae_restrict_iff' hV.isOpen.measurableSet]
        exact Eventually.of_forall fun x hx ↦
          (hBv_top x (subset_closure hx)).trans (le_max_left _ _)
      refine ⟨hv_top, _, hwg_v, ?_⟩
      obtain ⟨Bv, hBv⟩ := hV.isCompact_closure.exists_bound_of_continuousOn hvBar_cont
      have hXθ_contV : ContinuousOn (classicalXGrad X θ) (closure V) := by
        have hcoord : ∀ j : Fin m, ContinuousOn (fun x ↦ classicalXGrad X θ x j) (closure V) :=
          fun j ↦ by
            simpa [classicalXGrad_apply] using
              ((hθ_cd.continuous_fderiv (by simp)).continuousOn.clm_apply
                ((hX1 j).continuousOn.mono (hV.closure_subset.trans hU₀_U)))
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp_continuousOn
          (continuousOn_pi.mpr hcoord)
      obtain ⟨LθV, hLθV⟩ := hV.isCompact_closure.exists_bound_of_continuousOn hXθ_contV
      have htop : eLpNormEssSup gvBar (volume.restrict V) ≠ ⊤ := by
        rw [← eLpNorm_exponent_top hgvBar_top.aestronglyMeasurable]
        exact hgvBar_top.eLpNorm_lt_top.ne
      let Lgv := (eLpNormEssSup gvBar (volume.restrict V)).toReal
      refine memLp_top_of_bound hwg_v.2.1.aestronglyMeasurable
        (max LθV 0 + (1 + β * max Bv 0) * Lgv) ?_
      filter_upwards [ae_restrict_mem hV.isOpen.measurableSet,
        eNorm_ae_le_eLpNormEssSup gvBar (volume.restrict V)] with x hx hgx
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal htop] at hgx
      have hgv_le : ‖gvBar x‖ ≤ Lgv :=
        (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hgx
      have hGd_le : |step4PolyDeriv β (vBar x)| ≤ 1 + β * max Bv 0 := by
        rw [step4PolyDeriv_apply]
        calc |1 + β * vBar x| ≤ 1 + |β * vBar x| := by simpa using abs_add_le 1 (β * vBar x)
          _ = 1 + β * |vBar x| := by rw [abs_mul, abs_of_pos hβ_pos]
          _ ≤ 1 + β * max Bv 0 := by
            gcongr; exact (hBv x (subset_closure hx)).trans (le_max_left _ _)
      refine (norm_add_le _ _).trans (add_le_add
        ((hLθV x (subset_closure hx)).trans (le_max_left _ _)) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hGd_le hgv_le (norm_nonneg _) (by positivity)
    have hbd_v : Set.EqOn v u (frontier V) := fun x hx ↦ by
      have hx_cl : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ :=
        ball_subset_closedBall (hV.closure_subset hx.1)
      simp only [v, hbd hx, uBar]
      rw [step4Poly_step4Inv hβ_pos.ne' (hcl_nbd x hx_cl).2.1.le, add_sub_cancel]
    have hmin_f := hu_U₀.2.2 V hV v hv_cont hv_mem hbd_v
    have hu_eq_g : supremalFunctional X g uBar V = supremalFunctional X f u V := by
      refine supremalFunctional_eq_of_ae_eq hV.isOpen (hwg_uBar'.mono hV.subset)
        (hwgu.mono hV.subset) ?_
      rw [ae_restrict_iff' hV.isOpen.measurableSet]
      refine Eventually.of_forall fun x hx ↦ ?_
      have hx_cl := ball_subset_closedBall (hV.subset hx)
      simp only [g, step4Hamiltonian, uBar, guBar]
      rw [step4Poly_step4Inv hβ_pos.ne' (hcl_nbd x hx_cl).2.1.le, add_sub_cancel]
      have hmul_one : step4PolyDeriv β (step4Inv β (u x - θ x)) *
          deriv (step4Inv β) (u x - θ x) = 1 := by
        have hy := (hcl_nbd x hx_cl).2.1
        rw [step4PolyDeriv_step4Inv hβ_pos.ne', deriv_step4Inv hβ_pos.ne' hy,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hy).ne']
      have hvec : classicalXGrad X θ x +
          step4PolyDeriv β (step4Inv β (u x - θ x)) •
            (deriv (step4Inv β) (u x - θ x) • (gu x - classicalXGrad X θ x)) = gu x := by
        rw [smul_smul, hmul_one, one_smul, add_sub_cancel]
      rw [hvec]
    have hv_eq_g : supremalFunctional X g vBar V = supremalFunctional X f v V :=
      supremalFunctional_eq_of_ae_eq hV.isOpen hwgvBar hwg_v EventuallyEq.rfl
    rw [hu_eq_g, hv_eq_g]; exact hmin_f
  have hdS_cont : ContinuousOn (partialS g) (U₀ ×ˢ (Set.univ ×ˢ Set.univ)) :=
    (continuousOn_partials isOpen_ball hg_f1.contDiffOn_one).2.1
  have hdS_at : ContinuousAt (partialS g) (0, φBar 0, classicalXGrad X φBar 0) :=
    hdS_cont.continuousAt ((isOpen_ball.prod (isOpen_univ.prod isOpen_univ)).mem_nhds
      ⟨mem_ball_self hr₀, mem_univ _, mem_univ _⟩)
  obtain ⟨δ_s, hδ_s, hδ_s_pos⟩ := Metric.mem_nhds_iff.mp
    (hdS_at.eventually (lt_mem_nhds hdS_bar))
  let r₁ : ℝ := min r₀ (δ_s / 2)
  let η₁ : ℝ := δ_s / 2
  have hr₁ : 0 < r₁ := lt_min hr₀ (half_pos hδ_s)
  have hη₁ : 0 < η₁ := half_pos hδ_s
  have hmono_s : ∀ x ∈ ball 0 r₁, ∀ s₁ ∈ Icc (-η₁) η₁, ∀ s₂ ∈ Icc (-η₁) η₁, s₁ ≤ s₂ →
      ∀ p ∈ closedBall (classicalXGrad X φBar 0) η₁, g (x, s₁, p) ≤ g (x, s₂, p) := by
    intro x hx s₁ hs₁ s₂ hs₂ hs12 p hp
    have hseg : ∀ s ∈ Icc (-η₁) η₁,
        HasDerivAt (fun t : ℝ ↦ g (x, t, p)) (partialS g (x, s, p)) s ∧
        0 ≤ partialS g (x, s, p) := by
      intro s hs
      have hxU₀ : x ∈ U₀ := ball_subset_ball (min_le_left _ _) hx
      have hOpen : IsOpen (U₀ ×ˢ ((Set.univ : Set ℝ) ×ˢ
          (Set.univ : Set (EuclideanSpace ℝ (Fin m))))) :=
        isOpen_ball.prod (isOpen_univ.prod isOpen_univ)
      have hg_at : DifferentiableAt ℝ g (x, s, p) :=
        (hg_f1.contDiffOn_one.differentiableOn one_ne_zero (x, s, p)
          ⟨hxU₀, mem_univ _, mem_univ _⟩).differentiableAt
          (hOpen.mem_nhds ⟨hxU₀, mem_univ _, mem_univ _⟩)
      have hcurve : HasDerivAt (fun t : ℝ ↦ (x, t, p)) (0, 1, 0) s :=
        (hasDerivAt_const s x).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))
      have hc : HasDerivAt (fun t : ℝ ↦ g (x, t, p)) (fderiv ℝ g (x, s, p) (0, 1, 0)) s := by
        have hcomp_fd := hg_at.hasFDerivAt.comp s hcurve.hasFDerivAt
        simpa [Function.comp_def] using hcomp_fd.hasDerivAt
      have hd_eq : fderiv ℝ g (x, s, p) (0, 1, 0) = partialS g (x, s, p) := by
        rw [partialS_apply, hc.deriv]
      refine ⟨hd_eq ▸ hc, ?_⟩
      have hdist : dist (x, s, p) (0, φBar 0, classicalXGrad X φBar 0) < δ_s := by
        rw [Prod.dist_eq, Prod.dist_eq, hφBar0]
        have h1 : dist x 0 < δ_s := (mem_ball.mp hx).trans_le
          ((min_le_right _ _).trans (half_lt_self hδ_s).le)
        have h2 : dist s 0 < δ_s := by
          dsimp only [η₁] at hs
          rw [Real.dist_eq, sub_zero, abs_lt]
          exact ⟨by linarith [hs.1, half_lt_self hδ_s], by linarith [hs.2, half_lt_self hδ_s]⟩
        have h3 : dist p (classicalXGrad X φBar 0) < δ_s :=
          (mem_closedBall.mp hp).trans_lt (half_lt_self hδ_s)
        exact max_lt h1 (max_lt h2 h3)
      exact (hδ_s_pos hdist).le
    exact monotoneOn_of_deriv_nonneg (convex_Icc (-η₁) η₁)
      (fun s hs ↦ (hseg s hs).1.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hseg s (interior_subset hs)).1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hseg s (interior_subset hs)).1.deriv]; exact (hseg s (interior_subset hs)).2)
      hs₁ hs₂ hs12
  exact ⟨r₀, r₁, η₁, g, uBar, φBar, hr₀, hcl_U, hr₁, min_le_left _ _, hη₁,
    hg_f1, hg_f2, huBar_min, hφBar_cd, huBar0, hφBar0, htouchBar, hA_bar, hmono_s⟩

/-- **Step 4 competitor comparison inequality (`\eqref{disug2}`, `main.tex` line 860)**:
combining `exists_step4_monotone_hamiltonian` with `lemma_crandall` and `competitorNbd` yields
`ε₃ > 0` such that `g(x, ū(x), ḡ(x)) ≤ g(x, ū(x), XΨ_ε(x))` a.e. on `N_ε` for all
`ε ∈ (0, ε₃]` and any weak `X`-gradient `ḡ` of `ū`. -/
theorem exists_step4_competitor_ineq
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ U)
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX2 : ConditionX2 X U)
    {f : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf1 : ConditionF1 U f) (hf2 : ConditionF2 U f)
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsAbsoluteMinimizer X U f u)
    (hφ : ContDiffOn ℝ 2 φ U) (htouch : TouchesFromAboveAt U u φ 0)
    (hA : 0 < aronssonEval X f φ 0) :
    ∃ (r₀ R₃ ε₃ μ : ℝ) (g : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
      (uBar φBar : EuclideanSpace ℝ (Fin n) → ℝ)
      (Ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
      0 < r₀ ∧ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ ⊆ U ∧
      0 < R₃ ∧ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₃ ⊆ ball 0 r₀ ∧
      0 < ε₃ ∧ 0 < μ ∧
      ConditionF1 (ball 0 r₀) g ∧ ConditionF2 (ball 0 r₀) g ∧
      IsAbsoluteMinimizer X (ball 0 r₀) g uBar ∧
      ContDiffOn ℝ 2 φBar (ball 0 r₀) ∧
      uBar 0 = 0 ∧ φBar 0 = 0 ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₃, uBar x ≤ φBar x) ∧
      0 < aronssonEval X g φBar 0 ∧
      ContinuousOn (Function.uncurry Ψ) (Icc 0 ε₃ ×ˢ ball 0 R₃) ∧
      (∀ ε ∈ Icc 0 ε₃, ContDiffOn ℝ 2 (Ψ ε) (ball 0 R₃)) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ (Ψ p.1) p.2)
        (Icc 0 ε₃ ×ˢ ball 0 R₃) ∧
      (∀ ε ∈ Icc 0 ε₃, Ψ ε 0 = φBar 0 - ε) ∧
      (∀ ε ∈ Icc 0 ε₃, fderiv ℝ (Ψ ε) 0 = fderiv ℝ φBar 0) ∧
      (∀ ε ∈ Icc 0 ε₃, classicalXGrad X (Ψ ε) 0 = classicalXGrad X φBar 0) ∧
      (∀ ε ∈ Ioc 0 ε₃, competitorNbd uBar Ψ R₃ ε ⊆ ball 0 (Real.sqrt (ε / μ))) ∧
      (∀ ε ∈ Ioc 0 ε₃, ∀ gBar, HasWeakXGradOn X (ball 0 r₀) uBar gBar →
        ∀ᵐ x ∂volume.restrict (competitorNbd uBar Ψ R₃ ε),
          g (x, uBar x, gBar x) ≤ g (x, uBar x, classicalXGrad X (Ψ ε) x)) := by
  obtain ⟨r₀, r₁, η₁, g, uBar, φBar, hr₀, hcl_U, hr₁, hr₁_le, hη₁, hg_f1, hg_f2, huBar_min,
    hφBar_cd, huBar0, hφBar0, htouchBar, hA_bar, hmono_s⟩ :=
    exists_step4_monotone_hamiltonian hU h0 hX2 hf1 hf2 hu hφ htouch hA
  let U₀ := ball (0 : EuclideanSpace ℝ (Fin n)) r₀
  have hU₀_U : U₀ ⊆ U := ball_subset_closedBall.trans hcl_U
  obtain ⟨r_t, hr_t, h_t_sub⟩ := Metric.mem_nhds_iff.mp htouchBar.2
  let R₁ : ℝ := min (min (r₀ / 2) (r₁ / 2)) (r_t / 2)
  have hR₁ : 0 < R₁ := lt_min (lt_min (half_pos hr₀) (half_pos hr₁)) (half_pos hr_t)
  have hBR₁_U₀ : closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁ ⊆ U₀ :=
    closedBall_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₀))
  have hu_le_φ_R₁ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁, uBar x ≤ φBar x :=
    fun x hx ↦ h_t_sub (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr_t)) hx)
  obtain ⟨R₂, ε₁, μ, Ψ, hR₂, hR₂_lt, hε₁, hμ, hΨ_cont, hΨ_C2, hΨ_D1, hΨ_D2,
      hΨ_0, hΨ_D0, hΨ_X0, hΨ_conv, hΨ_pde⟩ :=
    lemma_crandall isOpen_ball (mem_ball_self hr₀) hR₁ hBR₁_U₀
      (fun j ↦ (hX2 j).mono hU₀_U) hg_f1 hφBar_cd hA_bar
  obtain ⟨R₃, hR₃, hR₃_lt, hBR₃_R₂, htaylor⟩ :=
    exists_taylor_lower_bound_crandall isOpen_ball (mem_ball_self hr₀) hR₂ hε₁ hμ
      hφBar_cd hΨ_C2 hΨ_D2 hΨ_0 hΨ_D0 hΨ_conv
  have hBR₃_R₁ : closedBall (0 : EuclideanSpace ℝ (Fin n)) R₃ ⊆ closedBall 0 R₁ :=
    hBR₃_R₂.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall hR₂_lt.le))
  have hBR₃_U₀ : closedBall (0 : EuclideanSpace ℝ (Fin n)) R₃ ⊆ U₀ :=
    hBR₃_R₁.trans hBR₁_U₀
  have hXΨ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      classicalXGrad X (Ψ p.1) p.2) (Icc 0 ε₁ ×ˢ ball 0 R₂) := by
    have hcoord : ∀ j : Fin m, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        classicalXGrad X (Ψ p.1) p.2 j) (Icc 0 ε₁ ×ˢ ball 0 R₂) := fun j ↦ by
      simpa [classicalXGrad_apply] using
        hΨ_D1.clm_apply ((hX2 j).continuousOn.comp continuous_snd.continuousOn
          fun p hp ↦ hU₀_U (hBR₁_U₀ (ball_subset_closedBall (ball_subset_ball hR₂_lt.le hp.2))))
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr hcoord)
  have hXΨ_within : ContinuousWithinAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      classicalXGrad X (Ψ p.1) p.2) (Icc 0 ε₁ ×ˢ ball 0 R₂) (0, 0) :=
    hXΨ_cont.continuousWithinAt ⟨⟨le_rfl, hε₁.le⟩, mem_ball_self hR₂⟩
  have hXΨ_00 : classicalXGrad X (Ψ 0) 0 = classicalXGrad X φBar 0 :=
    hΨ_X0 0 ⟨le_rfl, hε₁.le⟩
  obtain ⟨δ_p, hδ_p, hδ_p_bound⟩ := Metric.mem_nhdsWithin_iff.mp
    (hXΨ_within (Metric.ball_mem_nhds _ hη₁))
  have huBar_at0 : ContinuousAt uBar 0 :=
    huBar_min.1.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₀))
  obtain ⟨δ_u, hδ_u, hδ_u_bound⟩ := Metric.mem_nhds_iff.mp
    (huBar_at0.eventually (Metric.ball_mem_nhds _ (half_pos hη₁)))
  let r_small : ℝ := min (min R₃ δ_p) δ_u
  have hr_small : 0 < r_small := lt_min (lt_min hR₃ hδ_p) hδ_u
  let ε₃ : ℝ := min (min (min ε₁ (η₁ / 2)) (δ_p / 2)) (μ * (r_small / 2) ^ 2)
  have hε₃ : 0 < ε₃ := lt_min
    (lt_min (lt_min hε₁ (half_pos hη₁)) (half_pos hδ_p))
    (mul_pos hμ (sq_pos_of_pos (half_pos hr_small)))
  have hε₃_ε₁ : ε₃ ≤ ε₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε₃_η₁ : ε₃ ≤ η₁ / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε₃_δp : ε₃ ≤ δ_p / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₃_sq : ε₃ ≤ μ * (r_small / 2) ^ 2 := min_le_right _ _
  have hsqrt_lt : ∀ ε ∈ Ioc 0 ε₃, Real.sqrt (ε / μ) < r_small := fun ε hε ↦ by
    have h1 : ε / μ ≤ (r_small / 2) ^ 2 :=
      (div_le_iff₀ hμ).mpr (by linarith [hε.2, hε₃_sq])
    calc Real.sqrt (ε / μ) ≤ Real.sqrt ((r_small / 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = r_small / 2 := Real.sqrt_sq (half_pos hr_small).le
      _ < r_small := half_lt_self hr_small
  refine ⟨r₀, R₃, ε₃, μ, g, uBar, φBar, Ψ, hr₀, hcl_U, hR₃, hBR₃_U₀, hε₃, hμ,
    hg_f1, hg_f2, huBar_min, hφBar_cd, huBar0, hφBar0,
    fun x hx ↦ hu_le_φ_R₁ x (hBR₃_R₁ hx), hA_bar,
    hΨ_cont.mono (prod_mono (Icc_subset_Icc_right hε₃_ε₁) (ball_subset_ball hR₃_lt.le)),
    fun ε hε ↦ (hΨ_C2 ε (Icc_subset_Icc_right hε₃_ε₁ hε)).mono (ball_subset_ball hR₃_lt.le),
    hΨ_D1.mono (prod_mono (Icc_subset_Icc_right hε₃_ε₁) (ball_subset_ball hR₃_lt.le)),
    fun ε hε ↦ hΨ_0 ε (Icc_subset_Icc_right hε₃_ε₁ hε),
    fun ε hε ↦ hΨ_D0 ε (Icc_subset_Icc_right hε₃_ε₁ hε),
    fun ε hε ↦ hΨ_X0 ε (Icc_subset_Icc_right hε₃_ε₁ hε), ?_, ?_⟩
  · intro ε hε
    exact competitorNbd_subset_ball_sqrt hR₃ hBR₃_R₁ hε.1 hμ
      (hΨ_0 ε ⟨hε.1.le, hε.2.trans hε₃_ε₁⟩) (by rw [hφBar0, huBar0])
      hu_le_φ_R₁ (htaylor ε ⟨hε.1.le, hε.2.trans hε₃_ε₁⟩)
  · intro ε hε gBar hwg_uBar
    have hε_Icc : ε ∈ Icc 0 ε₁ := ⟨hε.1.le, hε.2.trans hε₃_ε₁⟩
    let Nε := competitorNbd uBar Ψ R₃ ε
    have hN_sub_R₃ : Nε ⊆ ball 0 R₃ := competitorNbd_subset_ball
    have hN_sub_sqrt : Nε ⊆ ball 0 (Real.sqrt (ε / μ)) :=
      competitorNbd_subset_ball_sqrt hR₃ hBR₃_R₁ hε.1 hμ
        (hΨ_0 ε hε_Icc) (by rw [hφBar0, huBar0]) hu_le_φ_R₁ (htaylor ε hε_Icc)
    have hsqrt_R₃ : Real.sqrt (ε / μ) < R₃ :=
      (hsqrt_lt ε hε).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hcl_N : closure Nε ⊆ ball 0 R₃ :=
      closure_competitorNbd_subset_ball hsqrt_R₃ hN_sub_sqrt
    have hΨ_cont_R₃ : ContinuousOn (Ψ ε) (ball 0 R₃) :=
      (hΨ_C2 ε hε_Icc).of_le one_le_two |>.continuousOn.mono (ball_subset_ball hR₃_lt.le)
    have hu_cont_R₃ : ContinuousOn uBar (ball 0 R₃) :=
      huBar_min.1.mono (ball_subset_closedBall.trans hBR₃_U₀)
    have hN_cc : CompactlyContained Nε U₀ :=
      compactlyContained_competitorNbd hΨ_cont_R₃ hu_cont_R₃
        (ball_subset_closedBall.trans hBR₃_U₀) hcl_N
    have hN_bd : Set.EqOn (Ψ ε) uBar (frontier Nε) :=
      eqOn_psi_u_frontier_competitorNbd hΨ_cont_R₃ hu_cont_R₃ hcl_N
    have hN_cc_R₂ : CompactlyContained Nε (ball 0 R₂) :=
      ⟨hN_cc.isOpen, hN_cc.isCompact_closure, hcl_N.trans (ball_subset_ball hR₃_lt.le)⟩
    have hΨ_mem : MemWX1p X Nε ⊤ (Ψ ε) :=
      memWX1p_of_contDiffOn_of_compactlyContained isOpen_ball
        (fun j ↦ ((hX2 j).of_le one_le_two).mono
          ((ball_subset_ball hR₂_lt.le).trans (ball_subset_closedBall.trans (hBR₁_U₀.trans hU₀_U))))
        hN_cc_R₂ ((hΨ_C2 ε hε_Icc).of_le one_le_two) ⊤
    have hmin_N := huBar_min.2.2 Nε hN_cc (Ψ ε)
      (hΨ_cont_R₃.mono hcl_N) hΨ_mem hN_bd
    have h_val_const : ∀ x ∈ Nε,
        g (x, Ψ ε x, classicalXGrad X (Ψ ε) x) =
          g (0, φBar 0 - ε, classicalXGrad X φBar 0) := fun x hx ↦
      hΨ_pde ε hε_Icc x (ball_subset_ball hR₃_lt.le (competitorNbd_subset_ball hx))
    have h_sup_Ψ : supremalFunctional X g (Ψ ε) Nε ≤
        ENNReal.ofReal (g (0, φBar 0 - ε, classicalXGrad X φBar 0)) := by
      have hwg_Ψ : HasWeakXGradOn X Nε (Ψ ε) (classicalXGrad X (Ψ ε)) :=
        hasWeakXGradOn_of_contDiffOn hN_cc.isOpen
          (fun j ↦ ((hX2 j).of_le one_le_two).mono (hN_cc.subset.trans hU₀_U))
          (((hΨ_C2 ε hε_Icc).of_le one_le_two).mono
            (competitorNbd_subset_ball.trans (ball_subset_ball hR₃_lt.le)))
      refine (supremalFunctional_le_of_hasWeakXGradOn hwg_Ψ).trans ?_
      refine supremalFunctionalWith_le_of_ae_le ?_ ?_
      · rw [ae_restrict_iff' hN_cc.isOpen.measurableSet]
        exact Eventually.of_forall fun x hx ↦
          hg_f1.2 x (hN_cc.subset hx) _ _
      · rw [ae_restrict_iff' hN_cc.isOpen.measurableSet]
        exact Eventually.of_forall fun x hx ↦ (h_val_const x hx).le
    have h_sup_u : supremalFunctionalWith g uBar gBar Nε ≤
        ENNReal.ofReal (g (0, φBar 0 - ε, classicalXGrad X φBar 0)) := by
      have h_eq := supremalFunctional_eq_of_unique_ae (f := g) (hwg_uBar.mono hN_cc.subset)
        (fun g' hg' ↦ hasWeakXGradOn_unique_ae hN_cc.isOpen hg' (hwg_uBar.mono hN_cc.subset))
      rw [← h_eq]
      exact hmin_N.trans h_sup_Ψ
    have hfin : supremalFunctionalWith g uBar gBar Nε ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_sup_u
    have h_ae_le := ae_le_supremalFunctionalWith_toReal hfin
      (by rw [ae_restrict_iff' hN_cc.isOpen.measurableSet]
          exact Eventually.of_forall fun x hx ↦ hg_f1.2 x (hN_cc.subset hx) _ _)
    filter_upwards [h_ae_le, ae_restrict_mem hN_cc.isOpen.measurableSet] with x hx_le hxN
    have hx_small : x ∈ ball 0 r_small :=
      hN_sub_sqrt.trans (ball_subset_ball (hsqrt_lt ε hε).le) hxN
    have hx_r₁ : x ∈ ball 0 r₁ := by
      have hr_le_r₁ : r_small ≤ r₁ :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans
          (hR₃_lt.trans (hR₂_lt.trans
            (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₁)))).le
      exact ball_subset_ball hr_le_r₁ hx_small
    have hu_half : |uBar x| < η₁ / 2 := by
      have hd := hδ_u_bound (ball_subset_ball (min_le_right _ _) hx_small)
      change dist (uBar x) (uBar 0) < η₁ / 2 at hd
      rw [huBar0, Real.dist_eq, sub_zero] at hd
      exact hd
    have hu_in_I : uBar x ∈ Icc (-η₁) η₁ := by
      rw [abs_lt] at hu_half
      exact ⟨by linarith, by linarith⟩
    have hΨ_in_I : Ψ ε x ∈ Icc (-η₁) η₁ := by
      have hlt_u : Ψ ε x < uBar x := psi_lt_u_on_competitorNbd x hxN
      have h_taylor_x : φBar x - ε + μ * ‖x‖ ^ 2 ≤ Ψ ε x := by
        by_cases hx0 : x = 0
        · rw [hx0, hΨ_0 ε hε_Icc]; simp
        · exact (htaylor ε hε_Icc x (ball_subset_closedBall (competitorNbd_subset_ball hxN)) hx0).le
      have h_u_x : uBar x ≤ φBar x :=
        hu_le_φ_R₁ x (hBR₃_R₁ (ball_subset_closedBall (competitorNbd_subset_ball hxN)))
      rw [abs_lt] at hu_half
      have hε_le := hε.2.trans hε₃_η₁
      have hμ_nn : 0 ≤ μ * ‖x‖ ^ 2 := by positivity
      exact ⟨by linarith, by linarith⟩
    have hXΨ_in_ball : classicalXGrad X (Ψ ε) x ∈ closedBall (classicalXGrad X φBar 0) η₁ := by
      have hdist_p : dist (ε, x) (0, 0) < δ_p := by
        rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hε.1, dist_zero_right]
        exact max_lt (hε.2.trans_lt (hε₃_δp.trans_lt (half_lt_self hδ_p)))
          (mem_ball_zero_iff.mp (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
            hx_small))
      have hp_mem : (ε, x) ∈ Icc 0 ε₁ ×ˢ ball 0 R₂ :=
        ⟨hε_Icc, ball_subset_ball hR₃_lt.le (competitorNbd_subset_ball hxN)⟩
      have hb := hδ_p_bound ⟨hdist_p, hp_mem⟩
      dsimp only at hb
      rw [hXΨ_00] at hb
      exact ball_subset_closedBall hb
    have h1 : g (x, uBar x, gBar x) ≤ g (0, φBar 0 - ε, classicalXGrad X φBar 0) :=
      hx_le.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h_sup_u).trans_eq
        (ENNReal.toReal_ofReal (hg_f1.2 0 (mem_ball_self hr₀) _ _)))
    have h2 : g (x, Ψ ε x, classicalXGrad X (Ψ ε) x) ≤
        g (x, uBar x, classicalXGrad X (Ψ ε) x) :=
      hmono_s x hx_r₁ (Ψ ε x) hΨ_in_I (uBar x) hu_in_I
        (psi_lt_u_on_competitorNbd x hxN).le _ hXΨ_in_ball
    linarith [h_val_const x hxN]

end Step4Defs

end Papers.arxiv_2202_14008
