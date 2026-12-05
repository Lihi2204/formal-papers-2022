module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Pal, P. Kumar, "Characterization of
   Einstein Poisson warped product space", arXiv:2201.13134v2, https://arxiv.org/abs/2201.13134v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_13134.ProductPoisson

/-!
# Warped Product Cometric, Pseudo-Riemannian Poisson Condition, and Levi-Civita Connection

This module formalizes Definition 2.2, Theorem 2.3, and Proposition 3.1 of B. Pal and P. Kumar,
*Characterization of Einstein Poisson warped product space* (`arXiv:2201.13134v2`):

1. **Warped product cometric `g^f = g_B^h + (f^h)^{-2} g_F^v` (Subsection 2.1, Definition 2.2)**:
   `warpedCometric` and its evaluation identities (`warpedCometric_eval_liftFormB_liftFormB`,
   `warpedCometric_eval_liftFormB_liftFormF`, `warpedCometric_eval_liftFormF_liftFormB`,
   `warpedCometric_eval_liftFormF_liftFormF`).
2. **Contravariant Levi-Civita connection on `B ×_f F` (Section 3, Proposition 3.1)**:
   `warped_covDeriv_liftFormB_liftFormB`, `warped_covDeriv_liftFormF_liftFormF`,
   `warped_covDeriv_liftFormB_liftFormF`, and `warped_covDeriv_liftFormF_liftFormB`.
3. **Pseudo-Riemannian Poisson warped product criterion (Subsection 2.1, Theorem 2.3)**:
   `isPseudoRiemannianPoisson_warped_iff` showing that when `f` is a Casimir function on `B`,
   `(B ×_f F, g^f, Π)` is pseudo-Riemannian Poisson iff `(B, g_B, Π_B)` and `(F, g_F, Π_F)` are.

## Main declarations

- `Papers.arxiv_2201_13134.warpedCometric`,
  `Papers.arxiv_2201_13134.warpedCometric_eval_liftFormB_liftFormB`,
  `Papers.arxiv_2201_13134.warpedCometric_eval_liftFormB_liftFormF`,
  `Papers.arxiv_2201_13134.warpedCometric_eval_liftFormF_liftFormB`,
  `Papers.arxiv_2201_13134.warpedCometric_eval_liftFormF_liftFormF`.
- `Papers.arxiv_2201_13134.warped_covDeriv_liftFormB_liftFormB`,
  `Papers.arxiv_2201_13134.warped_covDeriv_liftFormF_liftFormF`,
  `Papers.arxiv_2201_13134.warped_covDeriv_liftFormB_liftFormF`,
  `Papers.arxiv_2201_13134.warped_covDeriv_liftFormF_liftFormB`.
- `Papers.arxiv_2201_13134.isPseudoRiemannianPoisson_warped_iff`.

## Source correspondence

- `main.tex` (`arXiv:2201.13134v2`, Subsection 2.1 & Section 3):
  - Equations `(2.9)`–`(2.10)` & Definition 2.2: `warpedCometric` and `warpedCometric_eval_*`.
  - Theorem 2.3: `isPseudoRiemannianPoisson_warped_iff`.
  - Proposition 3.1 `(a)`–`(c)`: `warped_covDeriv_liftFormB_liftFormB`,
    `warped_covDeriv_liftFormF_liftFormF`, `warped_covDeriv_liftFormB_liftFormF`,
    `warped_covDeriv_liftFormF_liftFormB`.
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2201_13134

section WarpedConnection

variable {EB HB B EF HF F : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [BoundarylessManifold IB B]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [T2Space F] [BoundarylessManifold IF F]

/-- Pointwise reciprocal `x ↦ (u x)⁻¹` of a nowhere-vanishing smooth real-valued function `u`. -/
@[expose]
def smoothInv {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    (u : C^∞⟮I, M; ℝ⟯) (hu : ∀ x, u x ≠ 0) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ (u x)⁻¹, fun x ↦ (u.contMDiff x).inv₀ (hu x)⟩

/-- Pointwise evaluation of `smoothInv`. -/
@[simp, grind =]
theorem smoothInv_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    (u : C^∞⟮I, M; ℝ⟯) (hu : ∀ x, u x ≠ 0) (x : M) :
    smoothInv u hu x = (u x)⁻¹ := rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Horizontal lift `(f^h)⁻¹` of the reciprocal of a nowhere-vanishing base function `f`. -/
@[expose]
def liftFunBInv (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0) :
    C^∞⟮IB.prod IF, B × F; ℝ⟯ :=
  liftFunB (smoothInv f hf₀)

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] [IsManifold IF ∞ F] in
/-- Pointwise evaluation of `liftFunBInv`. -/
@[simp, grind =]
theorem liftFunBInv_apply (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0) (p : B × F) :
    liftFunBInv (IF := IF) (F := F) f hf₀ p = (f p.1)⁻¹ := rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] [IsManifold IF ∞ F] in
/-- Definitional unfolding of `liftFunBInv` as a horizontal lift. -/
theorem liftFunBInv_def (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0) :
    liftFunBInv (IF := IF) (F := F) f hf₀ = liftFunB (smoothInv f hf₀) := rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Horizontal lift `(f^h)^{-k}` of the `k`-th reciprocal power of `f`. -/
@[expose]
def liftFunBPowInv (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0) (k : ℕ) :
    C^∞⟮IB.prod IF, B × F; ℝ⟯ :=
  liftFunB (smoothInv (f ^ k) (fun x ↦ pow_ne_zero k (hf₀ x)))

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] [IsManifold IF ∞ F] in
/-- Pointwise evaluation of `liftFunBPowInv`. -/
@[simp, grind =]
theorem liftFunBPowInv_apply (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0) (k : ℕ) (p : B × F) :
    liftFunBPowInv (IF := IF) (F := F) f hf₀ k p = (f p.1 ^ k)⁻¹ := rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] [IsManifold IF ∞ F] in
/-- Definitional unfolding of `liftFunBPowInv` as a horizontal lift. -/
theorem liftFunBPowInv_def (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0) (k : ℕ) :
    liftFunBPowInv (IF := IF) (F := F) f hf₀ k =
      liftFunB (smoothInv (f ^ k) (fun x ↦ pow_ne_zero k (hf₀ x))) := rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Lifting the zero one-form on `B` gives `0` on `B × F`. -/
theorem liftFormB_zero :
    liftFormB (IB := IB) (B := B) (IF := IF) (F := F) (0 : SmoothForm IB B ℝ 1) = 0 :=
  SmoothForm.degreeOneEquiv.injective
    (ContMDiffSection.ext fun p ↦ (cotangentSpaceProdEquiv p).injective (by simp))

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Lifting the zero one-form on `F` gives `0` on `B × F`. -/
theorem liftFormF_zero :
    liftFormF (IB := IB) (B := B) (IF := IF) (F := F) (0 : SmoothForm IF F ℝ 1) = 0 :=
  SmoothForm.degreeOneEquiv.injective
    (ContMDiffSection.ext fun p ↦ (cotangentSpaceProdEquiv p).injective (by simp))

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- **Definition 2.2** (contravariant warped product cometric `g^f = g_B^h + (f^h)^{-2} g_F^v`
on `B × F`, Equations `(2.9)`–`(2.10)`). -/
def warpedCometric (gB : CotangentNondegenerateMetric IB B)
    (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F) :
    CotangentNondegenerateMetric (IB.prod IF) (B × F) :=
  gB.warped f f.contMDiff hf₀ gF

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Pointwise evaluation formula for the warped product cometric `g^f` at `p = (x, y)`. -/
@[simp]
theorem warpedCometric_apply (gB : CotangentNondegenerateMetric IB B)
    (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F) (p : B × F)
    (u v : TangentSpace (IB.prod IF) p →L[ℝ] ℝ) :
    warpedCometric gB f hf₀ gF p u v =
      gB p.1 ((cotangentSpaceProdEquiv p u).1) ((cotangentSpaceProdEquiv p v).1) +
        (f p.1 ^ 2)⁻¹ *
          gF p.2 ((cotangentSpaceProdEquiv p u).2) ((cotangentSpaceProdEquiv p v).2) := by
  simp [warpedCometric, CotangentNondegenerateMetric.warped_apply]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- `g^f(α₁^h, β₁^h) = g_B(α₁, β₁)^h` (Equation `(2.10)`). -/
@[simp]
theorem warpedCometric_eval_liftFormB_liftFormB
    (gB : CotangentNondegenerateMetric IB B) (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F) (α₁ β₁ : SmoothForm IB B ℝ 1) :
    (warpedCometric gB f hf₀ gF).eval (liftFormB α₁) (liftFormB β₁) =
      liftFunB (gB.eval α₁ β₁) := by
  ext p
  simp [warpedCometric, CotangentNondegenerateMetric.warped_apply]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- `g^f(α₁^h, β₂^v) = 0` (Equation `(2.10)`). -/
@[simp]
theorem warpedCometric_eval_liftFormB_liftFormF
    (gB : CotangentNondegenerateMetric IB B) (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F)
    (α₁ : SmoothForm IB B ℝ 1) (β₂ : SmoothForm IF F ℝ 1) :
    (warpedCometric gB f hf₀ gF).eval (liftFormB α₁) (liftFormF β₂) = 0 := by
  ext p
  simp [warpedCometric, CotangentNondegenerateMetric.warped_apply]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- `g^f(α₂^v, β₁^h) = 0` (Equation `(2.10)`). -/
@[simp]
theorem warpedCometric_eval_liftFormF_liftFormB
    (gB : CotangentNondegenerateMetric IB B) (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F)
    (α₂ : SmoothForm IF F ℝ 1) (β₁ : SmoothForm IB B ℝ 1) :
    (warpedCometric gB f hf₀ gF).eval (liftFormF α₂) (liftFormB β₁) = 0 := by
  ext p
  simp [warpedCometric, CotangentNondegenerateMetric.warped_apply]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- `g^f(α₂^v, β₂^v) = (f^h)^{-2} g_F(α₂, β₂)^v` (Equation `(2.10)`). -/
@[simp]
theorem warpedCometric_eval_liftFormF_liftFormF
    (gB : CotangentNondegenerateMetric IB B) (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F) (α₂ β₂ : SmoothForm IF F ℝ 1) :
    (warpedCometric gB f hf₀ gF).eval (liftFormF α₂) (liftFormF β₂) =
      liftFunBPowInv f hf₀ 2 * liftFunF (gF.eval α₂ β₂) := by
  ext p
  simp [warpedCometric, CotangentNondegenerateMetric.warped_apply]

/-- Anchor derivation of `α₁^h + α₂^v` on `liftFunB g₁` is `liftFunB (anchorDeriv hBB α₁ g₁)`. -/
theorem prodPoissonBracket_anchorDeriv_liftFunB
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket)
    (α₁ : SmoothForm IB B ℝ 1) (α₂ : SmoothForm IF F ℝ 1) (g₁ : C^∞⟮IB, B; ℝ⟯) :
    anchorDeriv (isPoissonBracket_prodPoissonBracket hBB hBF)
        (liftFormB α₁ + liftFormF α₂) (liftFunB g₁) =
      liftFunB (anchorDeriv hBB α₁ g₁) := by
  ext p
  rw [anchorDeriv_eq_oneFormPairing, mextDeriv_liftFunB]
  have hg₁ : liftFormB (IF := IF) (F := F) (mextDerivₗ IB 0 (SmoothForm.ofFunction g₁)) =
      liftFormB (mextDerivₗ IB 0 (SmoothForm.ofFunction g₁)) +
        liftFormF (IB := IB) (B := B) 0 := by
    rw [liftFormF_zero, add_zero]
  rw [hg₁, prodPoissonBracket_oneFormPairing]
  simp only [anchorDeriv_eq_oneFormPairing, ContMDiffMap.coe_add, Pi.add_apply,
    liftFunB_apply, liftFunF_apply, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply, add_zero]

/-- Anchor derivation of `α₁^h + α₂^v` on `liftFunF g₂` is `liftFunF (anchorDeriv hBF α₂ g₂)`. -/
theorem prodPoissonBracket_anchorDeriv_liftFunF
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket)
    (α₁ : SmoothForm IB B ℝ 1) (α₂ : SmoothForm IF F ℝ 1) (g₂ : C^∞⟮IF, F; ℝ⟯) :
    anchorDeriv (isPoissonBracket_prodPoissonBracket hBB hBF)
        (liftFormB α₁ + liftFormF α₂) (liftFunF g₂) =
      liftFunF (anchorDeriv hBF α₂ g₂) := by
  ext p
  rw [anchorDeriv_eq_oneFormPairing, mextDeriv_liftFunF]
  have hg₂ : liftFormF (IB := IB) (B := B) (mextDerivₗ IF 0 (SmoothForm.ofFunction g₂)) =
      liftFormB (IF := IF) (F := F) 0 +
        liftFormF (mextDerivₗ IF 0 (SmoothForm.ofFunction g₂)) := by
    rw [liftFormB_zero]
    exact (zero_add _).symm
  rw [hg₂, prodPoissonBracket_oneFormPairing]
  simp only [anchorDeriv_eq_oneFormPairing, ContMDiffMap.coe_add, Pi.add_apply,
    liftFunB_apply, liftFunF_apply, map_zero, ContMDiffMap.coe_zero, Pi.zero_apply, zero_add]

private lemma anchorDeriv_inv_sq {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0) (x : M) :
    anchorDeriv hB α (smoothInv (f ^ 2) (fun y ↦ pow_ne_zero 2 (hf₀ y))) x =
      -2 * (f x ^ 3)⁻¹ * anchorDeriv hB α f x := by
  have h1 : anchorDeriv hB α
      ((f ^ 2) * smoothInv (f ^ 2) (fun y ↦ pow_ne_zero 2 (hf₀ y))) x = 0 := by
    have hone : (f ^ 2) * smoothInv (f ^ 2) (fun y ↦ pow_ne_zero 2 (hf₀ y)) = 1 :=
      ContMDiffMap.ext fun y ↦ mul_inv_cancel₀ (pow_ne_zero 2 (hf₀ y))
    rw [hone]
    have hmul1 := anchorDeriv_mul_right hB α (1 : C^∞⟮I, M; ℝ⟯) 1
    have hmul1x := congrArg (· x) hmul1
    simp only [one_mul, ContMDiffMap.coe_add, Pi.add_apply] at hmul1x
    linarith
  rw [anchorDeriv_mul_right, ContMDiffMap.coe_add, Pi.add_apply,
    ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply] at h1
  have hsq : anchorDeriv hB α (f ^ 2) x = 2 * f x * anchorDeriv hB α f x := by
    rw [sq, anchorDeriv_mul_right, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.coe_mul, Pi.mul_apply]
    ring
  rw [hsq] at h1
  have hfx : f x ≠ 0 := hf₀ x
  have hmul : (f x ^ 2) * anchorDeriv hB α (smoothInv (f ^ 2) (fun y ↦ pow_ne_zero 2 (hf₀ y))) x =
      -2 * f x * smoothInv (f ^ 2) (fun y ↦ pow_ne_zero 2 (hf₀ y)) x * anchorDeriv hB α f x := by
    have hsqval : (f ^ 2) x = f x ^ 2 := rfl
    rw [hsqval] at h1
    linear_combination h1
  have hcancel : anchorDeriv hB α (smoothInv (f ^ 2) (fun y ↦ pow_ne_zero 2 (hf₀ y))) x =
      (f x ^ 2)⁻¹ *
        ((f x ^ 2) * anchorDeriv hB α (smoothInv (f ^ 2) (fun y ↦ pow_ne_zero 2 (hf₀ y))) x) := by
    field_simp [hfx]
  rw [hcancel, hmul, smoothInv_apply]
  simp only [ContMDiffMap.coe_pow, Pi.pow_apply]
  field_simp [hfx]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
private lemma warpedCometric_eval_sub_left
    (gB : CotangentNondegenerateMetric IB B) (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F)
    (ξ₁ ξ₂ η : SmoothForm (IB.prod IF) (B × F) ℝ 1) (p : B × F) :
    (warpedCometric gB f hf₀ gF).eval (ξ₁ - ξ₂) η p =
      (warpedCometric gB f hf₀ gF).eval ξ₁ η p - (warpedCometric gB f hf₀ gF).eval ξ₂ η p := by
  simp [CotangentNondegenerateMetric.eval_apply, map_sub]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
private lemma warpedCometric_eval_smul_left
    (gB : CotangentNondegenerateMetric IB B) (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F)
    (φ : C^∞⟮IB.prod IF, B × F; ℝ⟯) (ξ η : SmoothForm (IB.prod IF) (B × F) ℝ 1) (p : B × F) :
    (warpedCometric gB f hf₀ gF).eval (φ • ξ) η p =
      φ p * (warpedCometric gB f hf₀ gF).eval ξ η p := by
  simp [CotangentNondegenerateMetric.eval_apply, map_smul]

omit [BoundarylessManifold IB B] [BoundarylessManifold IF F] in
private theorem warped_covDeriv_eq_of_eval
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {ξ η : SmoothForm (IB.prod IF) (B × F) ℝ 1}
    (hB_test : ∀ γ₁ : SmoothForm IB B ℝ 1,
      (2 : ℝ) • (warpedCometric gB f hf₀ gF).eval ξ (liftFormB γ₁) =
        (2 : ℝ) • (warpedCometric gB f hf₀ gF).eval η (liftFormB γ₁))
    (hF_test : ∀ γ₂ : SmoothForm IF F ℝ 1,
      (2 : ℝ) • (warpedCometric gB f hf₀ gF).eval ξ (liftFormF γ₂) =
        (2 : ℝ) • (warpedCometric gB f hf₀ gF).eval η (liftFormF γ₂)) :
    ξ = η := by
  let gW := warpedCometric gB f hf₀ gF
  apply SmoothForm.degreeOneEquiv.injective
  refine ContMDiffSection.ext fun p ↦ ?_
  refine sub_eq_zero.mp ((gW.nondegenerate p).1 _ fun v ↦ ?_)
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, sub_eq_zero]
  obtain ⟨γ₁, γ₂, rfl⟩ := exists_liftFormB_add_liftFormF_at p v
  have h1 := congrArg (· p) (hB_test γ₁)
  have h2 := congrArg (· p) (hF_test γ₂)
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    CotangentNondegenerateMetric.eval_apply, map_add, ContMDiffSection.coe_add,
    Pi.add_apply] at h1 h2 ⊢
  linarith

private lemma anchorDeriv_zero_right {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (α : SmoothForm I M ℝ 1) (x : M) :
    anchorDeriv hB α 0 x = 0 := by
  have h := anchorDeriv_mul_right hB α (0 : C^∞⟮I, M; ℝ⟯) 0
  simp only [zero_mul, add_zero] at h
  exact congrArg (· x) h

/-- **Proposition 3.1 (a)** (`\mathcal{D}_{\alpha_1^h}\beta_1^h =
(\mathcal{D}^B_{\alpha_1}\beta_1)^h`):
horizontal covariant derivative of horizontal one-forms lifts from the base. -/
theorem warped_covDeriv_liftFormB_liftFormB
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (α₁ β₁ : SmoothForm IB B ℝ 1) :
    covDeriv conn (liftFormB (IF := IF) α₁) (liftFormB (IF := IF) β₁) =
      liftFormB (covDeriv connB α₁ β₁) := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let gW := warpedCometric gB f hf₀ gF
  refine warped_covDeriv_eq_of_eval (gB := gB) (f := f) (hf₀ := hf₀) (gF := gF)
    (fun γ₁ ↦ ?_) (fun γ₂ ↦ ?_)
  · have hk := hlc.koszul_formula (liftFormB α₁) (liftFormB β₁) (liftFormB γ₁)
    have hkB := hlcB.koszul_formula α₁ β₁ γ₁
    have hα : liftFormB (IF := IF) (F := F) α₁ =
        liftFormB α₁ + liftFormF (IB := IB) (B := B) 0 := by rw [liftFormF_zero, add_zero]
    have hβ : liftFormB (IF := IF) (F := F) β₁ =
        liftFormB β₁ + liftFormF (IB := IB) (B := B) 0 := by rw [liftFormF_zero, add_zero]
    have hγ : liftFormB (IF := IF) (F := F) γ₁ =
        liftFormB γ₁ + liftFormF (IB := IB) (B := B) 0 := by rw [liftFormF_zero, add_zero]
    have h0F : hBF.oneFormKoszulBracket (0 : SmoothForm IF F ℝ 1) 0 = 0 := map_zero _
    rw [hk]
    ext p
    have hkBp := congrArg (· p.1) hkB
    simp only [warpedCometric_eval_liftFormB_liftFormB,
      ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hkBp ⊢
    rw [hα, hβ, hγ, prodPoissonBracket_anchorDeriv_liftFunB,
      prodPoissonBracket_anchorDeriv_liftFunB, prodPoissonBracket_anchorDeriv_liftFunB,
      prodPoissonBracket_oneFormKoszulBracket, prodPoissonBracket_oneFormKoszulBracket,
      prodPoissonBracket_oneFormKoszulBracket, h0F, liftFormF_zero, add_zero]
    simp only [liftFunB_apply, add_zero, warpedCometric_eval_liftFormB_liftFormB]
    exact hkBp.symm
  · have hk := hlc.koszul_formula (liftFormB α₁) (liftFormB β₁) (liftFormF γ₂)
    have hα : liftFormB (IF := IF) (F := F) α₁ =
        liftFormB α₁ + liftFormF (IB := IB) (B := B) 0 := by rw [liftFormF_zero, add_zero]
    have hβ : liftFormB (IF := IF) (F := F) β₁ =
        liftFormB β₁ + liftFormF (IB := IB) (B := B) 0 := by rw [liftFormF_zero, add_zero]
    have hγ : liftFormF (IB := IB) (B := B) γ₂ =
        liftFormB (IF := IF) (F := F) 0 + liftFormF γ₂ := by rw [liftFormB_zero, zero_add]
    rw [hk]
    ext p
    have h0a : anchorDeriv hProd (liftFormB α₁) 0 p = 0 := anchorDeriv_zero_right hProd _ p
    have h0b : anchorDeriv hProd (liftFormB β₁) 0 p = 0 := anchorDeriv_zero_right hProd _ p
    have h0B1 : hBB.oneFormKoszulBracket β₁ 0 = 0 := map_zero _
    have h0B2 : hBB.oneFormKoszulBracket (0 : SmoothForm IB B ℝ 1) α₁ = 0 := by
      rw [hBB.oneFormKoszulBracket_skew, map_zero, neg_zero]
    have h0B0 : hBB.oneFormKoszulBracket (0 : SmoothForm IB B ℝ 1) 0 = 0 := map_zero _
    have h0F1 : hBF.oneFormKoszulBracket (0 : SmoothForm IF F ℝ 1) γ₂ = 0 := by
      rw [hBF.oneFormKoszulBracket_skew, map_zero, neg_zero]
    have h0F2 : hBF.oneFormKoszulBracket γ₂ (0 : SmoothForm IF F ℝ 1) = 0 := map_zero _
    have h0F0 : hBF.oneFormKoszulBracket (0 : SmoothForm IF F ℝ 1) 0 = 0 := map_zero _
    simp only [warpedCometric_eval_liftFormB_liftFormB,
      warpedCometric_eval_liftFormB_liftFormF,
      ContMDiffMap.coe_smul, ContMDiffMap.coe_add,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_zero, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply, smul_eq_mul]
    rw [h0a, h0b, hα, hβ, hγ, prodPoissonBracket_anchorDeriv_liftFunB,
      prodPoissonBracket_oneFormKoszulBracket, prodPoissonBracket_oneFormKoszulBracket,
      prodPoissonBracket_oneFormKoszulBracket, h0B1, h0B2, h0F1, h0F2, h0F0,
      liftFormB_zero, liftFormF_zero, add_zero, zero_add]
    simp [CotangentNondegenerateMetric.eval_apply, anchorDeriv_eq_oneFormPairing]

/-- **Proposition 3.1 (b)** (`\mathcal{D}_{\alpha_2^v}\beta_2^v =
(\mathcal{D}^F_{\alpha_2}\beta_2)^v - (f^h)^{-3} g_F(\alpha_2, \beta_2)^v (J_B df)^h`):
vertical covariant derivative of vertical one-forms on `B ×_f F`. -/
theorem warped_covDeriv_liftFormF_liftFormF
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (α₂ β₂ : SmoothForm IF F ℝ 1) :
    covDeriv conn (liftFormF (IB := IB) α₂) (liftFormF (IB := IB) β₂) =
      liftFormF (covDeriv connF α₂ β₂) -
        (liftFunBPowInv f hf₀ 3 * liftFunF (gF.eval α₂ β₂)) •
          liftFormB (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let gW := warpedCometric gB f hf₀ gF
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  refine warped_covDeriv_eq_of_eval (gB := gB) (f := f) (hf₀ := hf₀) (gF := gF)
    (fun γ₁ ↦ ?_) (fun γ₂ ↦ ?_)
  · have hk := hlc.koszul_formula (liftFormF α₂) (liftFormF β₂) (liftFormB γ₁)
    have hα : liftFormF (IB := IB) (B := B) α₂ =
        liftFormB (IF := IF) (F := F) 0 + liftFormF α₂ := by rw [liftFormB_zero, zero_add]
    have hβ : liftFormF (IB := IB) (B := B) β₂ =
        liftFormB (IF := IF) (F := F) 0 + liftFormF β₂ := by rw [liftFormB_zero, zero_add]
    have hγ : liftFormB (IF := IF) (F := F) γ₁ =
        liftFormB γ₁ + liftFormF (IB := IB) (B := B) 0 := by rw [liftFormF_zero, add_zero]
    rw [hk]
    ext p
    have hanc : anchorDeriv hProd (liftFormB γ₁)
        (liftFunBPowInv f hf₀ 2 * liftFunF (gF.eval α₂ β₂)) p =
        -2 * (f p.1 ^ 3)⁻¹ * anchorDeriv hBB γ₁ f p.1 * gF.eval α₂ β₂ p.2 := by
      rw [anchorDeriv_mul_right, ContMDiffMap.coe_add, Pi.add_apply,
        ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply]
      have h1 : anchorDeriv hProd (liftFormB γ₁) (liftFunBPowInv f hf₀ 2) p =
          -2 * (f p.1 ^ 3)⁻¹ * anchorDeriv hBB γ₁ f p.1 := by
        rw [liftFunBPowInv, hγ, prodPoissonBracket_anchorDeriv_liftFunB, liftFunB_apply,
          anchorDeriv_inv_sq hBB γ₁ f hf₀ p.1]
      have h2 : anchorDeriv hProd (liftFormB γ₁) (liftFunF (gF.eval α₂ β₂)) p = 0 := by
        rw [hγ, prodPoissonBracket_anchorDeriv_liftFunF, liftFunF_apply,
          anchorDeriv_eq_oneFormPairing]
        simp
      rw [h1, h2, liftFunF_apply]
      ring
    have hJBp := congrArg (· p.1) (eval_fieldEndomorphismForm_mextDeriv hBB gB f γ₁)
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at hJBp
    have h0a : anchorDeriv hProd (liftFormF (IB := IB) (B := B) α₂) 0 p = 0 :=
      anchorDeriv_zero_right hProd _ p
    have h0b : anchorDeriv hProd (liftFormF (IB := IB) (B := B) β₂) 0 p = 0 :=
      anchorDeriv_zero_right hProd _ p
    have h0B1 : hBB.oneFormKoszulBracket (0 : SmoothForm IB B ℝ 1) γ₁ = 0 := by
      rw [hBB.oneFormKoszulBracket_skew, map_zero, neg_zero]
    have h0B0 : hBB.oneFormKoszulBracket (0 : SmoothForm IB B ℝ 1) 0 = 0 := map_zero _
    have h0B3 : hBB.oneFormKoszulBracket γ₁ 0 = 0 := map_zero _
    have h0F1 : hBF.oneFormKoszulBracket (0 : SmoothForm IF F ℝ 1) α₂ = 0 := by
      rw [hBF.oneFormKoszulBracket_skew, map_zero, neg_zero]
    have h0F2 : hBF.oneFormKoszulBracket β₂ 0 = 0 := map_zero _
    simp only [warpedCometric_eval_liftFormF_liftFormF,
      warpedCometric_eval_liftFormF_liftFormB,
      ContMDiffMap.coe_smul, ContMDiffMap.coe_add,
      ContMDiffMap.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul]
    rw [h0a, h0b, hanc, warpedCometric_eval_sub_left, warpedCometric_eval_smul_left,
      warpedCometric_eval_liftFormF_liftFormB, warpedCometric_eval_liftFormB_liftFormB,
      hα, hβ, hγ, prodPoissonBracket_oneFormKoszulBracket,
      prodPoissonBracket_oneFormKoszulBracket, prodPoissonBracket_oneFormKoszulBracket,
      h0B1, h0B0, h0B3, h0F1, h0F2, liftFormB_zero, liftFormF_zero, add_zero, zero_add]
    simp only [liftFunB_apply]
    rw [hJBp]
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
      ContMDiffMap.coe_pow, Pi.pow_apply, liftFunBPowInv, liftFunB_apply, liftFunF_apply,
      smoothInv_apply, zero_sub, add_zero, zero_add]
    have hz1 : (warpedCometric gB f hf₀ gF).eval
        (liftFormF (hBF.oneFormKoszulBracket α₂ β₂)) (liftFormB γ₁) p = 0 := by simp
    have hz2 : (warpedCometric gB f hf₀ gF).eval
        (0 : SmoothForm (IB.prod IF) (B × F) ℝ 1) (liftFormF α₂) p = 0 := by
      simp [CotangentNondegenerateMetric.eval_apply]
    have hz3 : (warpedCometric gB f hf₀ gF).eval
        (0 : SmoothForm (IB.prod IF) (B × F) ℝ 1) (liftFormF β₂) p = 0 := by
      simp [CotangentNondegenerateMetric.eval_apply]
    rw [hz1, hz2, hz3]
    ring
  · have hk := hlc.koszul_formula (liftFormF α₂) (liftFormF β₂) (liftFormF γ₂)
    have hkF := hlcF.koszul_formula α₂ β₂ γ₂
    have hα : liftFormF (IB := IB) (B := B) α₂ =
        liftFormB (IF := IF) (F := F) 0 + liftFormF α₂ := by rw [liftFormB_zero, zero_add]
    have hβ : liftFormF (IB := IB) (B := B) β₂ =
        liftFormB (IF := IF) (F := F) 0 + liftFormF β₂ := by rw [liftFormB_zero, zero_add]
    have hγ : liftFormF (IB := IB) (B := B) γ₂ =
        liftFormB (IF := IF) (F := F) 0 + liftFormF γ₂ := by rw [liftFormB_zero, zero_add]
    rw [hk]
    ext p
    have hkFp := congrArg (· p.2) hkF
    rw [warpedCometric_eval_liftFormF_liftFormF,
      warpedCometric_eval_liftFormF_liftFormF,
      warpedCometric_eval_liftFormF_liftFormF,
      anchorDeriv_mul_right, anchorDeriv_mul_right, anchorDeriv_mul_right,
      hα, hβ, hγ]
    dsimp only [liftFunBPowInv]
    rw [prodPoissonBracket_anchorDeriv_liftFunF, prodPoissonBracket_anchorDeriv_liftFunB,
      prodPoissonBracket_anchorDeriv_liftFunF, prodPoissonBracket_anchorDeriv_liftFunB,
      prodPoissonBracket_anchorDeriv_liftFunF, prodPoissonBracket_anchorDeriv_liftFunB,
      prodPoissonBracket_oneFormKoszulBracket,
      prodPoissonBracket_oneFormKoszulBracket, prodPoissonBracket_oneFormKoszulBracket]
    simp only [map_zero, liftFormB_zero, zero_add,
      ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_mul, ContMDiffMap.coe_pow,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      smul_eq_mul, liftFunB_apply, liftFunF_apply, smoothInv_apply,
      anchorDeriv_eq_oneFormPairing, LinearMap.zero_apply,
      ContMDiffMap.coe_zero, Pi.zero_apply] at hkFp ⊢
    rw [warpedCometric_eval_sub_left, warpedCometric_eval_smul_left,
      warpedCometric_eval_liftFormF_liftFormF, warpedCometric_eval_liftFormF_liftFormF,
      warpedCometric_eval_liftFormF_liftFormF, warpedCometric_eval_liftFormF_liftFormF,
      warpedCometric_eval_liftFormB_liftFormF]
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
      ContMDiffMap.coe_pow, Pi.pow_apply,
      mul_zero, sub_zero, liftFunBPowInv, liftFunB_apply, liftFunF_apply, smoothInv_apply]
    have hmul := congrArg ((f p.1 ^ 2)⁻¹ * ·) hkFp
    linarith

/-- **Proposition 3.1 (c)** (`\mathcal{D}_{\alpha_1^h}\beta_2^v =
\mathcal{D}_{\beta_2^v}\alpha_1^h = \frac{1}{f^h} g_B(J_B df, \alpha_1)^h \beta_2^v`):
mixed covariant derivatives on `B ×_f F`. -/
theorem warped_covDeriv_liftFormB_liftFormF
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (α₁ : SmoothForm IB B ℝ 1) (β₂ : SmoothForm IF F ℝ 1) :
    covDeriv conn (liftFormB (IF := IF) α₁) (liftFormF (IB := IB) β₂) =
      (liftFunBInv f hf₀ *
        liftFunB (IF := IF) (F := F) (gB.eval (fieldEndomorphismForm hBB gB
          (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) α₁)) • liftFormF β₂ := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let gW := warpedCometric gB f hf₀ gF
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  refine warped_covDeriv_eq_of_eval (gB := gB) (f := f) (hf₀ := hf₀) (gF := gF)
    (fun γ₁ ↦ ?_) (fun γ₂ ↦ ?_)
  · have hk := hlc.koszul_formula (liftFormB α₁) (liftFormF β₂) (liftFormB γ₁)
    have hα : liftFormB (IF := IF) (F := F) α₁ =
        liftFormB α₁ + liftFormF (IB := IB) (B := B) 0 := by rw [liftFormF_zero, add_zero]
    have hβ : liftFormF (IB := IB) (B := B) β₂ =
        liftFormB (IF := IF) (F := F) 0 + liftFormF β₂ := by rw [liftFormB_zero, zero_add]
    have hγ : liftFormB (IF := IF) (F := F) γ₁ =
        liftFormB γ₁ + liftFormF (IB := IB) (B := B) 0 := by rw [liftFormF_zero, add_zero]
    rw [hk]
    ext p
    have h0a : anchorDeriv hProd (liftFormB α₁) 0 p = 0 := anchorDeriv_zero_right hProd _ p
    have h0b : anchorDeriv hProd (liftFormF β₂) (liftFunB (gB.eval α₁ γ₁)) p = 0 := by
      rw [hβ, prodPoissonBracket_anchorDeriv_liftFunB, liftFunB_apply,
        anchorDeriv_eq_oneFormPairing]
      simp
    have h0c : anchorDeriv hProd (liftFormB γ₁) 0 p = 0 := anchorDeriv_zero_right hProd _ p
    have hk3 : gW.eval (liftFormB (hBB.oneFormKoszulBracket γ₁ α₁)) (liftFormF β₂) = 0 :=
      warpedCometric_eval_liftFormB_liftFormF gB f hf₀ gF _ _
    have h0B1 : hBB.oneFormKoszulBracket α₁ 0 = 0 := map_zero _
    have h0F1 : hBF.oneFormKoszulBracket β₂ 0 = 0 := map_zero _
    have h0F2 : hBF.oneFormKoszulBracket 0 β₂ = 0 := by
      rw [hBF.oneFormKoszulBracket_skew, map_zero, neg_zero]
    have h0F3 : hBF.oneFormKoszulBracket (0 : SmoothForm IF F ℝ 1) 0 = 0 := map_zero _
    simp only [warpedCometric_eval_liftFormB_liftFormF,
      warpedCometric_eval_liftFormB_liftFormB, warpedCometric_eval_liftFormF_liftFormB,
      ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    rw [h0a, h0b, h0c, hα, hβ, hγ, prodPoissonBracket_oneFormKoszulBracket,
      prodPoissonBracket_oneFormKoszulBracket, prodPoissonBracket_oneFormKoszulBracket,
      h0B1, h0F1, h0F2, h0F3]
    simp only [liftFormB_zero, liftFormF_zero, add_zero, zero_add]
    have hk3p := congrArg (· p) hk3
    dsimp only [gW] at hk3p
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply] at hk3p
    rw [hk3p, warpedCometric_eval_smul_left, warpedCometric_eval_liftFormF_liftFormB]
    simp [CotangentNondegenerateMetric.eval_apply]
  · have hk := hlc.koszul_formula (liftFormB α₁) (liftFormF β₂) (liftFormF γ₂)
    have hα : liftFormB (IF := IF) (F := F) α₁ =
        liftFormB α₁ + liftFormF (IB := IB) (B := B) 0 := by rw [liftFormF_zero, add_zero]
    have hβ : liftFormF (IB := IB) (B := B) β₂ =
        liftFormB (IF := IF) (F := F) 0 + liftFormF β₂ := by rw [liftFormB_zero, zero_add]
    have hγ : liftFormF (IB := IB) (B := B) γ₂ =
        liftFormB (IF := IF) (F := F) 0 + liftFormF γ₂ := by rw [liftFormB_zero, zero_add]
    rw [hk]
    ext p
    have hanc : anchorDeriv hProd (liftFormB α₁)
        (liftFunBPowInv f hf₀ 2 * liftFunF (gF.eval β₂ γ₂)) p =
        -2 * (f p.1 ^ 3)⁻¹ * anchorDeriv hBB α₁ f p.1 * gF.eval β₂ γ₂ p.2 := by
      rw [anchorDeriv_mul_right, ContMDiffMap.coe_add, Pi.add_apply,
        ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply]
      have h1 : anchorDeriv hProd (liftFormB α₁) (liftFunBPowInv f hf₀ 2) p =
          -2 * (f p.1 ^ 3)⁻¹ * anchorDeriv hBB α₁ f p.1 := by
        rw [liftFunBPowInv, hα, prodPoissonBracket_anchorDeriv_liftFunB, liftFunB_apply,
          anchorDeriv_inv_sq hBB α₁ f hf₀ p.1]
      have h2 : anchorDeriv hProd (liftFormB α₁) (liftFunF (gF.eval β₂ γ₂)) p = 0 := by
        rw [hα, prodPoissonBracket_anchorDeriv_liftFunF, liftFunF_apply,
          anchorDeriv_eq_oneFormPairing]
        simp
      rw [h1, h2, liftFunF_apply]
      ring
    have h0b : anchorDeriv hProd (liftFormF β₂) 0 p = 0 := anchorDeriv_zero_right hProd _ p
    have h0c : anchorDeriv hProd (liftFormF γ₂) 0 p = 0 := anchorDeriv_zero_right hProd _ p
    have hk2 : gW.eval (liftFormF (hBF.oneFormKoszulBracket β₂ γ₂)) (liftFormB α₁) = 0 :=
      warpedCometric_eval_liftFormF_liftFormB gB f hf₀ gF _ _
    have h0B1 : hBB.oneFormKoszulBracket α₁ 0 = 0 := map_zero _
    have h0B2 : hBB.oneFormKoszulBracket 0 α₁ = 0 := by
      rw [hBB.oneFormKoszulBracket_skew, map_zero, neg_zero]
    have h0B0 : hBB.oneFormKoszulBracket (0 : SmoothForm IB B ℝ 1) 0 = 0 := map_zero _
    have h0F1 : hBF.oneFormKoszulBracket (0 : SmoothForm IF F ℝ 1) β₂ = 0 := by
      rw [hBF.oneFormKoszulBracket_skew, map_zero, neg_zero]
    have h0F2 : hBF.oneFormKoszulBracket γ₂ (0 : SmoothForm IF F ℝ 1) = 0 := map_zero _
    have hJBp := congrArg (· p.1) (eval_fieldEndomorphismForm_mextDeriv hBB gB f α₁)
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at hJBp
    simp only [warpedCometric_eval_liftFormB_liftFormF,
      warpedCometric_eval_liftFormF_liftFormF,
      ContMDiffMap.coe_smul, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    rw [hanc, h0b, h0c, hα, hβ, hγ, prodPoissonBracket_oneFormKoszulBracket,
      prodPoissonBracket_oneFormKoszulBracket, prodPoissonBracket_oneFormKoszulBracket,
      h0B1, h0B2, h0B0, h0F1, h0F2]
    simp only [liftFormB_zero, liftFormF_zero, add_zero, zero_add]
    have hk2p := congrArg (· p) hk2
    dsimp only [gW] at hk2p
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply] at hk2p
    rw [hk2p, warpedCometric_eval_smul_left, warpedCometric_eval_liftFormF_liftFormF]
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, liftFunBInv_apply, liftFunB_apply,
      liftFunBPowInv_apply, liftFunF_apply]
    rw [hJBp]
    have hz1 : (warpedCometric gB f hf₀ gF).eval
        (0 : SmoothForm (IB.prod IF) (B × F) ℝ 1) (liftFormF γ₂) p = 0 := by
      simp [CotangentNondegenerateMetric.eval_apply]
    have hz2 : (warpedCometric gB f hf₀ gF).eval
        (0 : SmoothForm (IB.prod IF) (B × F) ℝ 1) (liftFormF β₂) p = 0 := by
      simp [CotangentNondegenerateMetric.eval_apply]
    rw [hz1, hz2]
    have hfx : f p.1 ≠ 0 := hf₀ p.1
    field_simp [hfx]
    ring

/-- Symmetry `\mathcal{D}_{\beta_2^v}\alpha_1^h = \mathcal{D}_{\alpha_1^h}\beta_2^v`
(Proposition 3.1 (c)). -/
theorem warped_covDeriv_liftFormF_liftFormB
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (α₁ : SmoothForm IB B ℝ 1) (β₂ : SmoothForm IF F ℝ 1) :
    covDeriv conn (liftFormF (IB := IB) β₂) (liftFormB (IF := IF) α₁) =
      (liftFunBInv f hf₀ *
        liftFunB (IF := IF) (F := F) (gB.eval (fieldEndomorphismForm hBB gB
          (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) α₁)) • liftFormF β₂ := by
  have hsub := hlc.1.sub_eq_koszul (liftFormB (IF := IF) α₁) (liftFormF (IB := IB) β₂)
  have hα : liftFormB (IF := IF) (F := F) α₁ =
      liftFormB α₁ + liftFormF (IB := IB) (B := B) 0 := by rw [liftFormF_zero, add_zero]
  have hβ : liftFormF (IB := IB) (B := B) β₂ =
      liftFormB (IF := IF) (F := F) 0 + liftFormF β₂ := by rw [liftFormB_zero, zero_add]
  have h0B : hBB.oneFormKoszulBracket α₁ 0 = 0 := map_zero _
  have h0F : hBF.oneFormKoszulBracket 0 β₂ = 0 := by
    rw [hBF.oneFormKoszulBracket_skew, map_zero, neg_zero]
  have hk0 : (isPoissonBracket_prodPoissonBracket hBB hBF).oneFormKoszulBracket
      (liftFormB α₁) (liftFormF β₂) = 0 := by
    rw [hα, hβ, prodPoissonBracket_oneFormKoszulBracket, h0B, h0F,
      liftFormB_zero, liftFormF_zero, add_zero]
  rw [hk0, sub_eq_zero] at hsub
  rw [← hsub, warped_covDeriv_liftFormB_liftFormF hlc α₁ β₂]

private lemma fieldEndomorphismForm_warped_lift
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket)
    (gB : CotangentNondegenerateMetric IB B) (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F)
    (β₁ : SmoothForm IB B ℝ 1) (β₂ : SmoothForm IF F ℝ 1) :
    fieldEndomorphismForm (isPoissonBracket_prodPoissonBracket hBB hBF)
        (warpedCometric gB f hf₀ gF) (liftFormB β₁ + liftFormF β₂) =
      liftFormB (fieldEndomorphismForm hBB gB β₁) +
        (liftFunB (IF := IF) (F := F) f ^ 2) • liftFormF (fieldEndomorphismForm hBF gF β₂) := by
  dsimp only [warpedCometric]
  refine SmoothForm.degreeOneEquiv.injective (ContMDiffSection.ext fun q ↦ ?_)
  refine sub_eq_zero.mp (((gB.warped f f.contMDiff hf₀ gF).nondegenerate q).1 _ fun w ↦ ?_)
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, sub_eq_zero]
  obtain ⟨δ₁, δ₂, rfl⟩ := exists_liftFormB_add_liftFormF_at q w
  have h1 := congrArg (· q) (eval_fieldEndomorphismForm_left
    (isPoissonBracket_prodPoissonBracket hBB hBF) (gB.warped f f.contMDiff hf₀ gF)
    (liftFormB β₁ + liftFormF β₂) (liftFormB δ₁ + liftFormF δ₂))
  rw [prodPoissonBracket_oneFormPairing] at h1
  have hB1 := congrArg (· q.1) (eval_fieldEndomorphismForm_left hBB gB β₁ δ₁)
  have hF1 := congrArg (· q.2) (eval_fieldEndomorphismForm_left hBF gF β₂ δ₂)
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_pow, Pi.add_apply, Pi.pow_apply,
    liftFunB_apply, liftFunF_apply, CotangentNondegenerateMetric.eval_apply,
    map_add, map_zero, map_smul, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.coe_add, ContMDiffSection.smul_apply, smul_apply,
    Pi.add_apply, add_apply, zero_apply,
    mul_zero, add_zero, zero_add, smul_eq_mul,
    CotangentNondegenerateMetric.warped_apply,
    cotangentSpaceProdEquiv_liftFormB, cotangentSpaceProdEquiv_liftFormF] at h1 hB1 hF1 ⊢
  have hfx : f q.1 ≠ 0 := hf₀ q.1
  have hFcancel : (f q.1 ^ 2)⁻¹ *
      (f q.1 ^ 2 * gF q.2 (SmoothForm.degreeOneEquiv (fieldEndomorphismForm hBF gF β₂) q.2)
        (SmoothForm.degreeOneEquiv δ₂ q.2)) =
      hBF.oneFormPairing β₂ δ₂ q.2 := by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hfx), one_mul, hF1]
  linarith

private lemma fieldEndomorphismForm_comm_pointwise
    {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB)
    {α α' β β' : SmoothForm I M ℝ 1} {p : M}
    (hα : SmoothForm.degreeOneEquiv α' p = SmoothForm.degreeOneEquiv α p)
    (hβ : SmoothForm.degreeOneEquiv β' p = SmoothForm.degreeOneEquiv β p) :
    SmoothForm.degreeOneEquiv
      (covDeriv conn α (fieldEndomorphismForm hB g β) -
        fieldEndomorphismForm hB g (covDeriv conn α β)) p =
    SmoothForm.degreeOneEquiv
      (covDeriv conn α' (fieldEndomorphismForm hB g β') -
        fieldEndomorphismForm hB g (covDeriv conn α' β')) p := by
  let L₁ : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 :=
    { toFun := fun ξ ↦ covDeriv conn ξ (fieldEndomorphismForm hB g β) -
        fieldEndomorphismForm hB g (covDeriv conn ξ β)
      map_add' := fun a b ↦ by simp only [covDeriv_add_left, map_add]; abel
      map_smul' := fun r a ↦ by simp only [covDeriv_smul_left, map_smul, RingHom.id_apply,
        smul_sub] }
  let L₂ : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 :=
    { toFun := fun η ↦ covDeriv conn α' (fieldEndomorphismForm hB g η) -
        fieldEndomorphismForm hB g (covDeriv conn α' η)
      map_add' := fun a b ↦ by simp only [map_add, covDeriv_add_right]; abel
      map_smul' := fun r a ↦ by
        simp only [map_add, map_smul, RingHom.id_apply, covDeriv_smul_right, smul_sub]
        abel }
  have hα_sub : SmoothForm.degreeOneEquiv (α - α') p = 0 := by
    rw [map_sub SmoothForm.degreeOneEquiv, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero]
    exact hα.symm
  have hβ_sub : SmoothForm.degreeOneEquiv (β - β') p = 0 := by
    rw [map_sub SmoothForm.degreeOneEquiv, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero]
    exact hβ.symm
  have hz1 := smoothOneForm_cinftyLinear_apply_eq_zero_of_apply_eq_zero L₁
    (α := α - α') (x₀ := p) hα_sub
  have hz2 := smoothOneForm_cinftyLinear_apply_eq_zero_of_apply_eq_zero L₂
    (α := β - β') (x₀ := p) hβ_sub
  have hs1 : L₁ (α - α') = L₁ α - L₁ α' := map_sub L₁ α α'
  have hs2 : L₂ (β - β') = L₂ β - L₂ β' := map_sub L₂ β β'
  rw [hs1, map_sub SmoothForm.degreeOneEquiv, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_eq_zero] at hz1
  rw [hs2, map_sub SmoothForm.degreeOneEquiv, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_eq_zero] at hz2
  exact hz1.trans hz2

private lemma isPseudoRiemannianPoisson_warped_of_casimir
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (hcas : IsCasimir hBB f)
    (hpB : IsPseudoRiemannianPoisson hBB gB connB)
    (hpF : IsPseudoRiemannianPoisson hBF gF connF) :
    IsPseudoRiemannianPoisson (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let gW := warpedCometric gB f hf₀ gF
  have hJ0 : fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)) = 0 :=
    (isCasimir_iff_fieldEndomorphismForm_mextDeriv_eq_zero hBB gB f).mp hcas
  have hFF : ∀ α₂ β₂ : SmoothForm IF F ℝ 1,
      covDeriv conn (liftFormF (IB := IB) α₂) (liftFormF (IB := IB) β₂) =
        liftFormF (covDeriv connF α₂ β₂) := fun α₂ β₂ ↦ by
    rw [warped_covDeriv_liftFormF_liftFormF hlcF hlc α₂ β₂, hJ0,
      liftFormB_zero, smul_zero, sub_zero]
  have hBF_zero : ∀ (α₁ : SmoothForm IB B ℝ 1) (β₂ : SmoothForm IF F ℝ 1),
      covDeriv conn (liftFormB (IF := IF) α₁) (liftFormF (IB := IB) β₂) = 0 := fun α₁ β₂ ↦ by
    rw [warped_covDeriv_liftFormB_liftFormF hlc α₁ β₂, hJ0]
    ext p; simp [CotangentNondegenerateMetric.eval_apply]
  have hFB_zero : ∀ (α₁ : SmoothForm IB B ℝ 1) (β₂ : SmoothForm IF F ℝ 1),
      covDeriv conn (liftFormF (IB := IB) β₂) (liftFormB (IF := IF) α₁) = 0 := fun α₁ β₂ ↦ by
    rw [warped_covDeriv_liftFormF_liftFormB hlc α₁ β₂, hJ0]
    ext p; simp [CotangentNondegenerateMetric.eval_apply]
  intro α β γ
  ext p
  obtain ⟨α₁, α₂, hα⟩ := exists_liftFormB_add_liftFormF_at p (SmoothForm.degreeOneEquiv α p)
  obtain ⟨β₁, β₂, hβ⟩ := exists_liftFormB_add_liftFormF_at p (SmoothForm.degreeOneEquiv β p)
  have h_tensor (ξ η ζ : SmoothForm (IB.prod IF) (B × F) ℝ 1) :
      anchorDeriv hProd ξ (hProd.oneFormPairing η ζ) -
        hProd.oneFormPairing (covDeriv conn ξ η) ζ -
        hProd.oneFormPairing η (covDeriv conn ξ ζ) =
      gW.eval (covDeriv conn ξ (fieldEndomorphismForm hProd gW η) -
        fieldEndomorphismForm hProd gW (covDeriv conn ξ η)) ζ := by
    have hm := hlc.2 ξ (fieldEndomorphismForm hProd gW η) ζ
    have hev1 : gW.eval (fieldEndomorphismForm hProd gW η) ζ = hProd.oneFormPairing η ζ :=
      eval_fieldEndomorphismForm_left hProd gW η ζ
    have hev2 : gW.eval (fieldEndomorphismForm hProd gW (covDeriv conn ξ η)) ζ =
        hProd.oneFormPairing (covDeriv conn ξ η) ζ :=
      eval_fieldEndomorphismForm_left hProd gW (covDeriv conn ξ η) ζ
    have hev3 : gW.eval (fieldEndomorphismForm hProd gW η) (covDeriv conn ξ ζ) =
        hProd.oneFormPairing η (covDeriv conn ξ ζ) :=
      eval_fieldEndomorphismForm_left hProd gW η (covDeriv conn ξ ζ)
    rw [hev1, hev3] at hm
    ext q
    have hmq := congrArg (· q) hm
    have hev2q := congrArg (· q) hev2
    simp only [CotangentNondegenerateMetric.eval_apply, map_sub, ContMDiffSection.coe_sub,
      Pi.sub_apply, sub_apply, ContMDiffMap.coe_sub, ContMDiffMap.coe_add,
      Pi.sub_apply, Pi.add_apply] at hmq hev2q ⊢
    linarith
  rw [h_tensor]
  let α' := liftFormB (IF := IF) α₁ + liftFormF (IB := IB) α₂
  let β' := liftFormB (IF := IF) β₁ + liftFormF (IB := IB) β₂
  have hL1 := fieldEndomorphismForm_comm_pointwise hProd gW conn hα hβ
  have hcommB := (isPseudoRiemannianPoisson_iff_comm hBB gB hlcB.2).mp hpB
  have hcommF := (isPseudoRiemannianPoisson_iff_comm hBF gF hlcF.2).mp hpF
  have hJlift : fieldEndomorphismForm hProd gW β' =
      liftFormB (fieldEndomorphismForm hBB gB β₁) +
        (liftFunB (IF := IF) f ^ 2) • liftFormF (fieldEndomorphismForm hBF gF β₂) :=
    fieldEndomorphismForm_warped_lift hBB hBF gB f hf₀ gF β₁ β₂
  have hanc_f : anchorDeriv hBB α₁ f = 0 := by
    have hev := eval_fieldEndomorphismForm_mextDeriv hBB gB f α₁
    rw [hJ0] at hev
    ext x
    have hevx := congrArg (· x) hev
    simp only [CotangentNondegenerateMetric.eval_apply, map_zero, ContMDiffSection.coe_zero,
      Pi.zero_apply, zero_apply, ContMDiffMap.coe_neg, Pi.neg_apply] at hevx
    rw [ContMDiffMap.coe_zero, Pi.zero_apply]
    linarith
  have hanc_f2 : anchorDeriv hProd α' (liftFunB (IF := IF) (F := F) f ^ 2) = 0 := by
    ext q
    have hf2 : liftFunB (IF := IF) (F := F) f ^ 2 = liftFunB (IF := IF) (F := F) (f ^ 2) :=
      ContMDiffMap.ext fun _ ↦ rfl
    rw [hf2, prodPoissonBracket_anchorDeriv_liftFunB, liftFunB_apply, sq,
      anchorDeriv_mul_right, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
      Pi.add_apply, Pi.mul_apply, hanc_f]
    simp
  have hvan : covDeriv conn α' (fieldEndomorphismForm hProd gW β') -
      fieldEndomorphismForm hProd gW (covDeriv conn α' β') = 0 := by
    rw [hJlift]
    have hcov1 : covDeriv conn α' (liftFormB (fieldEndomorphismForm hBB gB β₁) +
        (liftFunB (IF := IF) (F := F) f ^ 2) • liftFormF (fieldEndomorphismForm hBF gF β₂)) =
        liftFormB (covDeriv connB α₁ (fieldEndomorphismForm hBB gB β₁)) +
          (liftFunB (IF := IF) (F := F) f ^ 2) •
            liftFormF (covDeriv connF α₂ (fieldEndomorphismForm hBF gF β₂)) := by
      rw [covDeriv_add_right, covDeriv_smul_right, hanc_f2, zero_smul, add_zero]
      simp only [α', covDeriv_add_left,
        warped_covDeriv_liftFormB_liftFormB hlcB hlc, hFF, hBF_zero, hFB_zero,
        add_zero, zero_add]
    have hcov2 : covDeriv conn α' β' =
        liftFormB (covDeriv connB α₁ β₁) + liftFormF (covDeriv connF α₂ β₂) := by
      simp only [α', β', covDeriv_add_left, covDeriv_add_right,
        warped_covDeriv_liftFormB_liftFormB hlcB hlc, hFF, hBF_zero, hFB_zero,
        add_zero, zero_add]
    have hJcov2 : fieldEndomorphismForm hProd gW (covDeriv conn α' β') =
        liftFormB (fieldEndomorphismForm hBB gB (covDeriv connB α₁ β₁)) +
          (liftFunB (IF := IF) (F := F) f ^ 2) •
            liftFormF (fieldEndomorphismForm hBF gF (covDeriv connF α₂ β₂)) := by
      rw [hcov2]
      exact fieldEndomorphismForm_warped_lift hBB hBF gB f hf₀ gF
        (covDeriv connB α₁ β₁) (covDeriv connF α₂ β₂)
    rw [hcov1, hJcov2, hcommB α₁ β₁, hcommF α₂ β₂, sub_self]
  dsimp only [α', β'] at hvan
  simp only [CotangentNondegenerateMetric.eval_apply, hL1, hvan, map_zero,
    ContMDiffSection.coe_zero, ContMDiffMap.coe_zero, Pi.zero_apply, zero_apply]

/-- **Theorem 2.3** (Ait Amrane–Nasri–Zeglaoui, Theorem 5.2; Pal–Kumar, Theorem 2.3):
when `f` is a Casimir function on `(B, Π_B)`, the warped product `(B ×_f F, g^f, Π)` is a
pseudo-Riemannian Poisson manifold if and only if both `(B, g_B, Π_B)` and `(F, g_F, Π_F)` are
pseudo-Riemannian Poisson manifolds. -/
theorem isPseudoRiemannianPoisson_warped_iff
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} {hf₀ : ∀ x, f x ≠ 0}
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn)
    (hcas : IsCasimir hBB f) [Nonempty B] [Nonempty F] :
    IsPseudoRiemannianPoisson (isPoissonBracket_prodPoissonBracket hBB hBF)
        (warpedCometric gB f hf₀ gF) conn ↔
      IsPseudoRiemannianPoisson hBB gB connB ∧ IsPseudoRiemannianPoisson hBF gF connF := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  have hJ0 : fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)) = 0 :=
    (isCasimir_iff_fieldEndomorphismForm_mextDeriv_eq_zero hBB gB f).mp hcas
  have hFF : ∀ α₂ β₂ : SmoothForm IF F ℝ 1,
      covDeriv conn (liftFormF (IB := IB) α₂) (liftFormF (IB := IB) β₂) =
        liftFormF (covDeriv connF α₂ β₂) := fun α₂ β₂ ↦ by
    rw [warped_covDeriv_liftFormF_liftFormF hlcF hlc α₂ β₂, hJ0,
      liftFormB_zero, smul_zero, sub_zero]
  have hlf0 : liftFunF (IB := IB) (B := B) (0 : C^∞⟮IF, F; ℝ⟯) = 0 :=
    ContMDiffMap.ext fun _ ↦ rfl
  have hlb0 : liftFunB (IF := IF) (F := F) (0 : C^∞⟮IB, B; ℝ⟯) = 0 :=
    ContMDiffMap.ext fun _ ↦ rfl
  constructor
  · intro hp
    refine ⟨fun α₁ β₁ γ₁ ↦ ?_, fun α₂ β₂ γ₂ ↦ ?_⟩
    · obtain ⟨y₀⟩ := ‹Nonempty F›
      ext x
      have hpx := congrArg (· (x, y₀)) (hp (liftFormB α₁) (liftFormB β₁) (liftFormB γ₁))
      have hα : liftFormB (IF := IF) (F := F) α₁ =
          liftFormB α₁ + liftFormF (IB := IB) (B := B) 0 := by rw [liftFormF_zero, add_zero]
      have hβ : liftFormB (IF := IF) (F := F) β₁ =
          liftFormB β₁ + liftFormF (IB := IB) (B := B) 0 := by rw [liftFormF_zero, add_zero]
      have hγ : liftFormB (IF := IF) (F := F) γ₁ =
          liftFormB γ₁ + liftFormF (IB := IB) (B := B) 0 := by rw [liftFormF_zero, add_zero]
      have hcovβ : liftFormB (IF := IF) (F := F) (covDeriv connB α₁ β₁) =
          liftFormB (covDeriv connB α₁ β₁) + liftFormF (IB := IB) (B := B) 0 := by
        rw [liftFormF_zero, add_zero]
      have hcovγ : liftFormB (IF := IF) (F := F) (covDeriv connB α₁ γ₁) =
          liftFormB (covDeriv connB α₁ γ₁) + liftFormF (IB := IB) (B := B) 0 := by
        rw [liftFormF_zero, add_zero]
      rw [warped_covDeriv_liftFormB_liftFormB hlcB hlc α₁ β₁,
        warped_covDeriv_liftFormB_liftFormB hlcB hlc α₁ γ₁,
        hα, hβ, hγ, hcovβ, hcovγ, prodPoissonBracket_oneFormPairing,
        prodPoissonBracket_oneFormPairing, prodPoissonBracket_oneFormPairing] at hpx
      simp only [map_zero, hlf0, add_zero] at hpx
      rw [prodPoissonBracket_anchorDeriv_liftFunB] at hpx
      simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_zero, Pi.sub_apply, Pi.zero_apply,
        liftFunB_apply] at hpx
      exact hpx
    · obtain ⟨x₀⟩ := ‹Nonempty B›
      ext y
      have hpy := congrArg (· (x₀, y)) (hp (liftFormF α₂) (liftFormF β₂) (liftFormF γ₂))
      have hα : liftFormF (IB := IB) (B := B) α₂ =
          liftFormB (IF := IF) (F := F) 0 + liftFormF α₂ := by rw [liftFormB_zero, zero_add]
      have hβ : liftFormF (IB := IB) (B := B) β₂ =
          liftFormB (IF := IF) (F := F) 0 + liftFormF β₂ := by rw [liftFormB_zero, zero_add]
      have hγ : liftFormF (IB := IB) (B := B) γ₂ =
          liftFormB (IF := IF) (F := F) 0 + liftFormF γ₂ := by rw [liftFormB_zero, zero_add]
      have hcovβ : liftFormF (IB := IB) (B := B) (covDeriv connF α₂ β₂) =
          liftFormB (IF := IF) (F := F) 0 + liftFormF (covDeriv connF α₂ β₂) := by
        rw [liftFormB_zero, zero_add]
      have hcovγ : liftFormF (IB := IB) (B := B) (covDeriv connF α₂ γ₂) =
          liftFormB (IF := IF) (F := F) 0 + liftFormF (covDeriv connF α₂ γ₂) := by
        rw [liftFormB_zero, zero_add]
      rw [hFF α₂ β₂, hFF α₂ γ₂,
        hα, hβ, hγ, hcovβ, hcovγ, prodPoissonBracket_oneFormPairing,
        prodPoissonBracket_oneFormPairing, prodPoissonBracket_oneFormPairing] at hpy
      simp only [map_zero, hlb0, zero_add] at hpy
      rw [prodPoissonBracket_anchorDeriv_liftFunF] at hpy
      simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_zero, Pi.sub_apply, Pi.zero_apply,
        liftFunF_apply] at hpy
      exact hpy
  · rintro ⟨hpB, hpF⟩
    exact isPseudoRiemannianPoisson_warped_of_casimir hlcB hlcF hlc hcas hpB hpF

end WarpedConnection

end Papers.arxiv_2201_13134

end
