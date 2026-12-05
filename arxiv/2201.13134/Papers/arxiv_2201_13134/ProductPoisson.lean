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

public import Papers.arxiv_2201_13134.RicciLaplacian
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Horizontal/Vertical Lifts and Product Poisson Structure `Π = Π_B + Π_F`

This module formalizes the product Poisson geometry from Subsection 2.1 of B. Pal and P. Kumar,
*Characterization of Einstein Poisson warped product space* (`arXiv:2201.13134v2`):

1. **Horizontal and vertical lifts on `B × F`**: `liftFunB`, `liftFunF`, `liftFormB`, `liftFormF`,
   `liftVecB`, `liftVecF`, cotangent splitting `exists_liftFormB_add_liftFormF_at`, and Lie
   derivative compatibility (`lieDeriv_liftVecB_liftFormB`, `lieDeriv_liftVecB_liftFormF`,
   `lieDeriv_liftVecF_liftFormB`, `lieDeriv_liftVecF_liftFormF`).
2. **Product Poisson bracket `Π = Π_B + Π_F` (Subsection 2.1, Proposition 2.1)**:
   `prodPoissonBracket`, `isPoissonBracket_prodPoissonBracket`, and Proposition 2.1 (`(a)` sharp
   map decomposition `prodPoissonBracket_oneFormField`, `(b)` Lie derivative decomposition
   `prodPoissonBracket_lieDeriv`, and `(c)` Koszul bracket decomposition
   `prodPoissonBracket_oneFormKoszulBracket`).

## Main declarations

- `Papers.arxiv_2201_13134.liftFunB`, `Papers.arxiv_2201_13134.liftFunF`,
  `Papers.arxiv_2201_13134.liftFormB`, `Papers.arxiv_2201_13134.liftFormF`,
  `Papers.arxiv_2201_13134.liftVecB`, `Papers.arxiv_2201_13134.liftVecF`,
  `Papers.arxiv_2201_13134.exists_liftFormB_add_liftFormF_at`.
- `Papers.arxiv_2201_13134.prodPoissonBracket`,
  `Papers.arxiv_2201_13134.isPoissonBracket_prodPoissonBracket`,
  `Papers.arxiv_2201_13134.prodPoissonBracket_sharpAt`,
  `Papers.arxiv_2201_13134.prodPoissonBracket_oneFormField`,
  `Papers.arxiv_2201_13134.prodPoissonBracket_lieDeriv`,
  `Papers.arxiv_2201_13134.prodPoissonBracket_oneFormKoszulBracket`.

## Source correspondence

- `main.tex` (`arXiv:2201.13134v2`, Subsection 2.1):
  - Proposition 2.1 `(a)`–`(c)`: `prodPoissonBracket_oneFormField`,
    `prodPoissonBracket_lieDeriv`, `prodPoissonBracket_oneFormKoszulBracket`.
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2201_13134

section Lifts

variable {EB HB B EF HF F : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [BoundarylessManifold IB B]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [T2Space F] [BoundarylessManifold IF F]

/-- Horizontal lift `f^h(x, y) = f(x)` of a smooth function `f` on the base `B`. -/
@[expose]
def liftFunB (f : C^∞⟮IB, B; ℝ⟯) : C^∞⟮IB.prod IF, B × F; ℝ⟯ :=
  f.comp ContMDiffMap.fst

/-- Vertical lift `h^v(x, y) = h(y)` of a smooth function `h` on the fiber `F`. -/
@[expose]
def liftFunF (h : C^∞⟮IF, F; ℝ⟯) : C^∞⟮IB.prod IF, B × F; ℝ⟯ :=
  h.comp ContMDiffMap.snd

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [IsManifold IF ∞ F] [T2Space F] [BoundarylessManifold IF F] in
/-- Pointwise evaluation of `liftFunB`. -/
@[simp, grind =]
theorem liftFunB_apply (f : C^∞⟮IB, B; ℝ⟯) (p : B × F) : liftFunB (IF := IF) f p = f p.1 := rfl

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [IsManifold IF ∞ F] [T2Space F] [BoundarylessManifold IF F] in
/-- Pointwise evaluation of `liftFunF`. -/
@[simp, grind =]
theorem liftFunF_apply (h : C^∞⟮IF, F; ℝ⟯) (p : B × F) : liftFunF (IB := IB) h p = h p.2 := rfl

/-- Horizontal lift `α₁^h = π^* α₁` of a smooth one-form `α₁` on the base `B`. -/
def liftFormB (α₁ : SmoothForm IB B ℝ 1) : SmoothForm (IB.prod IF) (B × F) ℝ 1 :=
  SmoothForm.mpullback Prod.fst contMDiff_fst α₁

/-- Vertical lift `α₂^v = σ^* α₂` of a smooth one-form `α₂` on the fiber `F`. -/
def liftFormF (α₂ : SmoothForm IF F ℝ 1) : SmoothForm (IB.prod IF) (B × F) ℝ 1 :=
  SmoothForm.mpullback Prod.snd contMDiff_snd α₂

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Exterior differential commutes with `liftFunB`: `d(f^h) = (df)^h`. -/
@[simp]
theorem mextDeriv_liftFunB (f : C^∞⟮IB, B; ℝ⟯) :
    mextDerivₗ (IB.prod IF) 0 (SmoothForm.ofFunction (liftFunB (IF := IF) (F := F) f)) =
      liftFormB (IF := IF) (F := F) (mextDerivₗ IB 0 (SmoothForm.ofFunction f)) := by
  rw [liftFormB, ← SmoothForm.mextDerivₗ_mpullback]
  congr 1
  ext p v
  simp [SmoothForm.coe_ofFunction]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Exterior differential commutes with `liftFunF`: `d(h^v) = (dh)^v`. -/
@[simp]
theorem mextDeriv_liftFunF (h : C^∞⟮IF, F; ℝ⟯) :
    mextDerivₗ (IB.prod IF) 0 (SmoothForm.ofFunction (liftFunF (IB := IB) (B := B) h)) =
      liftFormF (IB := IB) (B := B) (mextDerivₗ IF 0 (SmoothForm.ofFunction h)) := by
  rw [liftFormF, ← SmoothForm.mextDerivₗ_mpullback]
  congr 1
  ext p v
  simp [SmoothForm.coe_ofFunction]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- `liftFormB` intertwines `C^∞(B, ℝ)` scalar multiplication with `liftFunB`. -/
@[simp]
theorem liftFormB_smul (f : C^∞⟮IB, B; ℝ⟯) (α₁ : SmoothForm IB B ℝ 1) :
    liftFormB (IF := IF) (F := F) (f • α₁) =
      liftFunB (IF := IF) (F := F) f • liftFormB (IF := IF) (F := F) α₁ := by
  ext p v
  simp [liftFormB]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- `liftFormF` intertwines `C^∞(F, ℝ)` scalar multiplication with `liftFunF`. -/
@[simp]
theorem liftFormF_smul (h : C^∞⟮IF, F; ℝ⟯) (α₂ : SmoothForm IF F ℝ 1) :
    liftFormF (IB := IB) (B := B) (h • α₂) =
      liftFunF (IB := IB) (B := B) h • liftFormF (IB := IB) (B := B) α₂ := by
  ext p v
  simp [liftFormF]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Pointwise evaluation of `liftFormB α₁` at `p = (x, y)` on a tangent vector `v`. -/
theorem liftFormB_apply (α₁ : SmoothForm IB B ℝ 1) (p : B × F)
    (v : TangentSpace (IB.prod IF) p) :
    SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) p v =
      SmoothForm.degreeOneEquiv α₁ p.1 (mfderiv (IB.prod IF) IB Prod.fst p v) := by
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
    liftFormB, SmoothForm.mpullback_apply, mfderiv_fst]
  congr 1
  ext i
  fin_cases i
  rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Pointwise evaluation of `liftFormF α₂` at `p = (x, y)` on a tangent vector `v`. -/
theorem liftFormF_apply (α₂ : SmoothForm IF F ℝ 1) (p : B × F)
    (v : TangentSpace (IB.prod IF) p) :
    SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p v =
      SmoothForm.degreeOneEquiv α₂ p.2 (mfderiv (IB.prod IF) IF Prod.snd p v) := by
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
    liftFormF, SmoothForm.mpullback_apply, mfderiv_snd]
  congr 1
  ext i
  fin_cases i
  rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Under `cotangentSpaceProdEquiv`, `(liftFormB α₁)_p` corresponds to `((α₁)_{p.1}, 0)`. -/
@[simp]
theorem cotangentSpaceProdEquiv_liftFormB (α₁ : SmoothForm IB B ℝ 1) (p : B × F) :
    cotangentSpaceProdEquiv p (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) p) =
      (SmoothForm.degreeOneEquiv α₁ p.1, 0) := by
  refine Prod.ext (ContinuousLinearMap.ext fun v₁ ↦ ?_) (ContinuousLinearMap.ext fun v₂ ↦ ?_)
  · rw [cotangentSpaceProdEquiv_fst_apply, liftFormB_apply, mfderiv_fst]
    have h := (tangentSpaceProdEquiv (I := IB) (J := IF) p).apply_symm_apply (v₁, 0)
    rw [tangentSpaceProdEquiv_apply] at h
    exact congrArg (fun u : TangentSpace IB p.1 × TangentSpace IF p.2 ↦
      SmoothForm.degreeOneEquiv α₁ p.1 u.1) h
  · rw [cotangentSpaceProdEquiv_snd_apply, liftFormB_apply, mfderiv_fst]
    have h := (tangentSpaceProdEquiv (I := IB) (J := IF) p).apply_symm_apply (0, v₂)
    rw [tangentSpaceProdEquiv_apply] at h
    have h1 : ((tangentSpaceProdEquiv (I := IB) (J := IF) p).symm (0, v₂)).1 = 0 :=
      congrArg Prod.fst h
    change SmoothForm.degreeOneEquiv α₁ p.1
      (((tangentSpaceProdEquiv (I := IB) (J := IF) p).symm (0, v₂)).1) = 0
    rw [h1]
    exact map_zero (SmoothForm.degreeOneEquiv α₁ p.1)

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Under `cotangentSpaceProdEquiv`, `(liftFormF α₂)_p` corresponds to `(0, (α₂)_{p.2})`. -/
@[simp]
theorem cotangentSpaceProdEquiv_liftFormF (α₂ : SmoothForm IF F ℝ 1) (p : B × F) :
    cotangentSpaceProdEquiv p (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p) =
      (0, SmoothForm.degreeOneEquiv α₂ p.2) := by
  refine Prod.ext (ContinuousLinearMap.ext fun v₁ ↦ ?_) (ContinuousLinearMap.ext fun v₂ ↦ ?_)
  · rw [cotangentSpaceProdEquiv_fst_apply, liftFormF_apply, mfderiv_snd]
    have h := (tangentSpaceProdEquiv (I := IB) (J := IF) p).apply_symm_apply (v₁, 0)
    rw [tangentSpaceProdEquiv_apply] at h
    have h2 : ((tangentSpaceProdEquiv (I := IB) (J := IF) p).symm (v₁, 0)).2 = 0 :=
      congrArg Prod.snd h
    change SmoothForm.degreeOneEquiv α₂ p.2
      (((tangentSpaceProdEquiv (I := IB) (J := IF) p).symm (v₁, 0)).2) = 0
    rw [h2]
    exact map_zero (SmoothForm.degreeOneEquiv α₂ p.2)
  · rw [cotangentSpaceProdEquiv_snd_apply, liftFormF_apply, mfderiv_snd]
    have h := (tangentSpaceProdEquiv (I := IB) (J := IF) p).apply_symm_apply (0, v₂)
    rw [tangentSpaceProdEquiv_apply] at h
    exact congrArg (fun u : TangentSpace IB p.1 × TangentSpace IF p.2 ↦
      SmoothForm.degreeOneEquiv α₂ p.2 u.2) h

omit [BoundarylessManifold IB B] [BoundarylessManifold IF F] in
/-- Every cotangent vector `v ∈ T^*_p(B × F)` decomposes at `p` as `(α₁^h)_p + (α₂^v)_p` for
smooth one-forms `α₁` on `B` and `α₂` on `F`. -/
theorem exists_liftFormB_add_liftFormF_at (p : B × F)
    (v : TangentSpace (IB.prod IF) p →L[ℝ] ℝ) :
    ∃ (α₁ : SmoothForm IB B ℝ 1) (α₂ : SmoothForm IF F ℝ 1),
      SmoothForm.degreeOneEquiv (liftFormB α₁ + liftFormF α₂) p = v := by
  refine ⟨extendOneForm p.1 (cotangentSpaceProdEquiv p v).1,
    extendOneForm p.2 (cotangentSpaceProdEquiv p v).2, ?_⟩
  apply (cotangentSpaceProdEquiv p).injective
  simp only [map_add, ContMDiffSection.coe_add, Pi.add_apply,
    cotangentSpaceProdEquiv_liftFormB, cotangentSpaceProdEquiv_liftFormF,
    extendOneForm_apply_self, Prod.mk_add_mk, add_zero, zero_add]

/-- Horizontal lift `X^h` of a smooth vector field `X` on `B` to `B × F`. -/
def liftVecB (X : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯) :
    Cₛ^∞⟮IB.prod IF; EB × EF, (TangentSpace (IB.prod IF) : B × F → Type _)⟯ where
  toFun p := (tangentSpaceProdEquiv (I := IB) (J := IF) p).symm (X p.1, 0)
  contMDiff_toFun p₀ := by
    rw [contMDiffAt_section_iff]
    let eT := trivializationAt (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _) p₀
    let eT₁ := trivializationAt EB (TangentSpace IB : B → Type _) p₀.1
    let eT₂ := trivializationAt EF (TangentSpace IF : F → Type _) p₀.2
    have hX := X.contMDiff p₀.1
    rw [contMDiffAt_section_iff] at hX
    have hprod : ContMDiffAt (IB.prod IF) 𝓘(ℝ, EB × EF) ∞
        (fun p : B × F ↦ ((eT₁ ⟨p.1, X p.1⟩).2, (0 : EF))) p₀ :=
      (hX.comp p₀ (contMDiffAt_fst (I := IB) (J := IF))).prodMk_space
        (contMDiffAt_const (I := IB.prod IF) (I' := 𝓘(ℝ, EF)))
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [eT.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (EB × EF)
        (TangentSpace (IB.prod IF) : B × F → Type _) p₀)] with p hp
    have hp' : p ∈ (chartAt (ModelProd HB HF) p₀).source := hp
    have hp₁ : p.1 ∈ eT₁.baseSet := hp.1
    have hts := tangentSpaceProdEquiv_symmL_trivializationAt (I := IB) (J := IF) hp'
      (eT₁.continuousLinearMapAt ℝ p.1 (X p.1), 0)
    have hts' := congrArg
      (eT.continuousLinearMapAt ℝ p ∘
        (tangentSpaceProdEquiv (I := IB) (J := IF) p).symm) hts
    dsimp only [Function.comp_apply] at hts'
    rw [ContinuousLinearEquiv.symm_apply_apply] at hts'
    have hlhs : eT.continuousLinearMapAt ℝ p
        (eT.symmL ℝ p (eT₁.continuousLinearMapAt ℝ p.1 (X p.1), 0)) =
        (eT₁.continuousLinearMapAt ℝ p.1 (X p.1), 0) :=
      eT.continuousLinearMapAt_symmL hp _
    have hrhs1 : eT₁.symmL ℝ p.1 (eT₁.continuousLinearMapAt ℝ p.1 (X p.1)) = X p.1 :=
      eT₁.symmL_continuousLinearMapAt hp₁ (X p.1)
    have hrhs2 : eT₂.symmL ℝ p.2 0 = 0 := map_zero _
    change _ = eT.continuousLinearMapAt ℝ p
      ((tangentSpaceProdEquiv (I := IB) (J := IF) p).symm
        (eT₁.symmL ℝ p.1 (eT₁.continuousLinearMapAt ℝ p.1 (X p.1)), eT₂.symmL ℝ p.2 0)) at hts'
    rw [hlhs, hrhs1, hrhs2] at hts'
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e := eT) hp,
      ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e := eT₁) hp₁]
    exact hts'.symm

/-- Vertical lift `Y^v` of a smooth vector field `Y` on `F` to `B × F`. -/
def liftVecF (Y : Cₛ^∞⟮IF; EF, (TangentSpace IF : F → Type _)⟯) :
    Cₛ^∞⟮IB.prod IF; EB × EF, (TangentSpace (IB.prod IF) : B × F → Type _)⟯ where
  toFun p := (tangentSpaceProdEquiv (I := IB) (J := IF) p).symm (0, Y p.2)
  contMDiff_toFun p₀ := by
    rw [contMDiffAt_section_iff]
    let eT := trivializationAt (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _) p₀
    let eT₁ := trivializationAt EB (TangentSpace IB : B → Type _) p₀.1
    let eT₂ := trivializationAt EF (TangentSpace IF : F → Type _) p₀.2
    have hY := Y.contMDiff p₀.2
    rw [contMDiffAt_section_iff] at hY
    have hprod : ContMDiffAt (IB.prod IF) 𝓘(ℝ, EB × EF) ∞
        (fun p : B × F ↦ ((0 : EB), (eT₂ ⟨p.2, Y p.2⟩).2)) p₀ :=
      (contMDiffAt_const (I := IB.prod IF) (I' := 𝓘(ℝ, EB))).prodMk_space
        (hY.comp p₀ (contMDiffAt_snd (I := IB) (J := IF)))
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [eT.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (EB × EF)
        (TangentSpace (IB.prod IF) : B × F → Type _) p₀)] with p hp
    have hp' : p ∈ (chartAt (ModelProd HB HF) p₀).source := hp
    have hp₂ : p.2 ∈ eT₂.baseSet := hp.2
    have hts := tangentSpaceProdEquiv_symmL_trivializationAt (I := IB) (J := IF) hp'
      (0, eT₂.continuousLinearMapAt ℝ p.2 (Y p.2))
    have hts' := congrArg
      (eT.continuousLinearMapAt ℝ p ∘
        (tangentSpaceProdEquiv (I := IB) (J := IF) p).symm) hts
    dsimp only [Function.comp_apply] at hts'
    rw [ContinuousLinearEquiv.symm_apply_apply] at hts'
    have hlhs : eT.continuousLinearMapAt ℝ p
        (eT.symmL ℝ p (0, eT₂.continuousLinearMapAt ℝ p.2 (Y p.2))) =
        (0, eT₂.continuousLinearMapAt ℝ p.2 (Y p.2)) :=
      eT.continuousLinearMapAt_symmL hp _
    have hrhs1 : eT₁.symmL ℝ p.1 0 = 0 := map_zero _
    have hrhs2 : eT₂.symmL ℝ p.2 (eT₂.continuousLinearMapAt ℝ p.2 (Y p.2)) = Y p.2 :=
      eT₂.symmL_continuousLinearMapAt hp₂ (Y p.2)
    change _ = eT.continuousLinearMapAt ℝ p
      ((tangentSpaceProdEquiv (I := IB) (J := IF) p).symm
        (eT₁.symmL ℝ p.1 0, eT₂.symmL ℝ p.2 (eT₂.continuousLinearMapAt ℝ p.2 (Y p.2)))) at hts'
    rw [hlhs, hrhs1, hrhs2] at hts'
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e := eT) hp,
      ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e := eT₂) hp₂]
    exact hts'.symm

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- `liftVecB X` projects under `Prod.fst` to `X`. -/
theorem mfderiv_fst_liftVecB (X : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯) (p : B × F) :
    mfderiv (IB.prod IF) IB Prod.fst p (liftVecB (IF := IF) X p) = X p.1 := by
  rw [mfderiv_fst]
  have h := congrArg Prod.fst
    ((tangentSpaceProdEquiv (I := IB) (J := IF) p).apply_symm_apply (X p.1, 0))
  rw [tangentSpaceProdEquiv_apply] at h
  exact h

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- `liftVecB X` projects under `Prod.snd` to `0`. -/
theorem mfderiv_snd_liftVecB (X : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯) (p : B × F) :
    mfderiv (IB.prod IF) IF Prod.snd p (liftVecB (IF := IF) X p) = 0 := by
  rw [mfderiv_snd]
  have h := congrArg Prod.snd
    ((tangentSpaceProdEquiv (I := IB) (J := IF) p).apply_symm_apply (X p.1, 0))
  rw [tangentSpaceProdEquiv_apply] at h
  exact h

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- `liftVecF Y` projects under `Prod.fst` to `0`. -/
theorem mfderiv_fst_liftVecF (Y : Cₛ^∞⟮IF; EF, (TangentSpace IF : F → Type _)⟯) (p : B × F) :
    mfderiv (IB.prod IF) IB Prod.fst p (liftVecF (IB := IB) Y p) = 0 := by
  rw [mfderiv_fst]
  have h := congrArg Prod.fst
    ((tangentSpaceProdEquiv (I := IB) (J := IF) p).apply_symm_apply (0, Y p.2))
  rw [tangentSpaceProdEquiv_apply] at h
  exact h

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- `liftVecF Y` projects under `Prod.snd` to `Y`. -/
theorem mfderiv_snd_liftVecF (Y : Cₛ^∞⟮IF; EF, (TangentSpace IF : F → Type _)⟯) (p : B × F) :
    mfderiv (IB.prod IF) IF Prod.snd p (liftVecF (IB := IB) Y p) = Y p.2 := by
  rw [mfderiv_snd]
  have h := congrArg Prod.snd
    ((tangentSpaceProdEquiv (I := IB) (J := IF) p).apply_symm_apply (0, Y p.2))
  rw [tangentSpaceProdEquiv_apply] at h
  exact h

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Lie derivative of a horizontal one-form along a horizontal vector field:
`L_{X^h} β₁^h = (L_X β₁)^h`. -/
@[simp]
theorem lieDeriv_liftVecB_liftFormB
    (X : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯) (β₁ : SmoothForm IB B ℝ 1) :
    SmoothForm.lieDeriv (liftVecB (IF := IF) (F := F) X) (liftFormB (IF := IF) (F := F) β₁) =
      liftFormB (IF := IF) (F := F) (SmoothForm.lieDeriv X β₁) := by
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
    SmoothForm.lieDeriv_eq_interior_mextDeriv_add]
  have hd : mextDerivₗ (IB.prod IF) 1 (liftFormB (IF := IF) (F := F) β₁) =
      SmoothForm.mpullback Prod.fst contMDiff_fst (mextDerivₗ IB 1 β₁) :=
    SmoothForm.mextDerivₗ_mpullback Prod.fst contMDiff_fst 1 β₁
  have h1 : (mextDerivₗ (IB.prod IF) 1 (liftFormB (IF := IF) (F := F) β₁)).interior
      (liftVecB (IF := IF) (F := F) X) =
      SmoothForm.mpullback Prod.fst contMDiff_fst ((mextDerivₗ IB 1 β₁).interior X) := by
    rw [hd]
    ext p v
    simp only [SmoothForm.interior_apply, SmoothForm.mpullback_apply]
    congr 1
    ext i
    fin_cases i
    · exact mfderiv_fst_liftVecB (IF := IF) X p
    · rfl
  have h2 : (liftFormB (IF := IF) (F := F) β₁).interior (liftVecB (IF := IF) (F := F) X) =
      SmoothForm.mpullback Prod.fst contMDiff_fst (β₁.interior X) := by
    ext p v
    simp only [liftFormB, SmoothForm.interior_apply, SmoothForm.mpullback_apply]
    congr 1
    ext i
    fin_cases i
    exact mfderiv_fst_liftVecB (IF := IF) X p
  rw [h1, h2, SmoothForm.mextDerivₗ_mpullback, ← map_add]
  rfl

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Lie derivative of a vertical one-form along a horizontal vector field vanishes:
`L_{X^h} β₂^v = 0`. -/
@[simp]
theorem lieDeriv_liftVecB_liftFormF
    (X : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯) (β₂ : SmoothForm IF F ℝ 1) :
    SmoothForm.lieDeriv (liftVecB (IF := IF) (F := F) X)
      (liftFormF (IB := IB) (B := B) β₂) = 0 := by
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add]
  have hd : mextDerivₗ (IB.prod IF) 1 (liftFormF (IB := IB) (B := B) β₂) =
      SmoothForm.mpullback Prod.snd contMDiff_snd (mextDerivₗ IF 1 β₂) :=
    SmoothForm.mextDerivₗ_mpullback Prod.snd contMDiff_snd 1 β₂
  have h1 : (mextDerivₗ (IB.prod IF) 1 (liftFormF (IB := IB) (B := B) β₂)).interior
      (liftVecB (IF := IF) (F := F) X) = 0 := by
    rw [hd]
    ext p v
    simp only [SmoothForm.interior_apply, SmoothForm.mpullback_apply]
    exact ((mextDerivₗ IF 1 β₂).val p.2).map_coord_zero 0
      (by
        simpa only [mfderiv_snd, Matrix.cons_val_zero] using mfderiv_snd_liftVecB (IF := IF) X p)
  have h2 : (liftFormF (IB := IB) (B := B) β₂).interior (liftVecB (IF := IF) (F := F) X) = 0 := by
    ext p v
    simp only [liftFormF, SmoothForm.interior_apply, SmoothForm.mpullback_apply]
    exact (β₂.val p.2).map_coord_zero 0
      (by simpa only [mfderiv_snd, Matrix.cons_val_zero] using mfderiv_snd_liftVecB (IF := IF) X p)
  rw [h1, h2, map_zero, add_zero]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Lie derivative of a horizontal one-form along a vertical vector field vanishes:
`L_{Y^v} β₁^h = 0`. -/
@[simp]
theorem lieDeriv_liftVecF_liftFormB
    (Y : Cₛ^∞⟮IF; EF, (TangentSpace IF : F → Type _)⟯) (β₁ : SmoothForm IB B ℝ 1) :
    SmoothForm.lieDeriv (liftVecF (IB := IB) (B := B) Y)
      (liftFormB (IF := IF) (F := F) β₁) = 0 := by
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add]
  have hd : mextDerivₗ (IB.prod IF) 1 (liftFormB (IF := IF) (F := F) β₁) =
      SmoothForm.mpullback Prod.fst contMDiff_fst (mextDerivₗ IB 1 β₁) :=
    SmoothForm.mextDerivₗ_mpullback Prod.fst contMDiff_fst 1 β₁
  have h1 : (mextDerivₗ (IB.prod IF) 1 (liftFormB (IF := IF) (F := F) β₁)).interior
      (liftVecF (IB := IB) (B := B) Y) = 0 := by
    rw [hd]
    ext p v
    simp only [SmoothForm.interior_apply, SmoothForm.mpullback_apply]
    exact ((mextDerivₗ IB 1 β₁).val p.1).map_coord_zero 0
      (by
        simpa only [mfderiv_fst, Matrix.cons_val_zero] using mfderiv_fst_liftVecF (IB := IB) Y p)
  have h2 : (liftFormB (IF := IF) (F := F) β₁).interior (liftVecF (IB := IB) (B := B) Y) = 0 := by
    ext p v
    simp only [liftFormB, SmoothForm.interior_apply, SmoothForm.mpullback_apply]
    exact (β₁.val p.1).map_coord_zero 0
      (by simpa only [mfderiv_fst, Matrix.cons_val_zero] using mfderiv_fst_liftVecF (IB := IB) Y p)
  rw [h1, h2, map_zero, add_zero]

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Lie derivative of a vertical one-form along a vertical vector field:
`L_{Y^v} β₂^v = (L_Y β₂)^v`. -/
@[simp]
theorem lieDeriv_liftVecF_liftFormF
    (Y : Cₛ^∞⟮IF; EF, (TangentSpace IF : F → Type _)⟯) (β₂ : SmoothForm IF F ℝ 1) :
    SmoothForm.lieDeriv (liftVecF (IB := IB) (B := B) Y) (liftFormF (IB := IB) (B := B) β₂) =
      liftFormF (IB := IB) (B := B) (SmoothForm.lieDeriv Y β₂) := by
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
    SmoothForm.lieDeriv_eq_interior_mextDeriv_add]
  have hd : mextDerivₗ (IB.prod IF) 1 (liftFormF (IB := IB) (B := B) β₂) =
      SmoothForm.mpullback Prod.snd contMDiff_snd (mextDerivₗ IF 1 β₂) :=
    SmoothForm.mextDerivₗ_mpullback Prod.snd contMDiff_snd 1 β₂
  have h1 : (mextDerivₗ (IB.prod IF) 1 (liftFormF (IB := IB) (B := B) β₂)).interior
      (liftVecF (IB := IB) (B := B) Y) =
      SmoothForm.mpullback Prod.snd contMDiff_snd ((mextDerivₗ IF 1 β₂).interior Y) := by
    rw [hd]
    ext p v
    simp only [SmoothForm.interior_apply, SmoothForm.mpullback_apply]
    congr 1
    ext i
    fin_cases i
    · exact mfderiv_snd_liftVecF (IB := IB) Y p
    · rfl
  have h2 : (liftFormF (IB := IB) (B := B) β₂).interior (liftVecF (IB := IB) (B := B) Y) =
      SmoothForm.mpullback Prod.snd contMDiff_snd (β₂.interior Y) := by
    ext p v
    simp only [liftFormF, SmoothForm.interior_apply, SmoothForm.mpullback_apply]
    congr 1
    ext i
    fin_cases i
    exact mfderiv_snd_liftVecF (IB := IB) Y p
  rw [h1, h2, SmoothForm.mextDerivₗ_mpullback, ← map_add]
  rfl

end Lifts

section ProductPoisson

variable {EB HB B EF HF F : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [BoundarylessManifold IB B]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [T2Space F] [BoundarylessManifold IF F]

/-- Left slice `x' ↦ f(x', y)` of a smooth function `f` on `B × F`. -/
@[expose]
def sliceLeft (f : C^∞⟮IB.prod IF, B × F; ℝ⟯) (y : F) : C^∞⟮IB, B; ℝ⟯ :=
  f.comp ((ContMDiffMap.id (I := IB)).prodMk (ContMDiffMap.const y))

/-- Right slice `y' ↦ f(x, y')` of a smooth function `f` on `B × F`. -/
@[expose]
def sliceRight (f : C^∞⟮IB.prod IF, B × F; ℝ⟯) (x : B) : C^∞⟮IF, F; ℝ⟯ :=
  f.comp ((ContMDiffMap.const x).prodMk (ContMDiffMap.id (I := IF)))

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [IsManifold IF ∞ F] [T2Space F] [BoundarylessManifold IF F] in
/-- Pointwise evaluation of `sliceLeft`. -/
@[simp, grind =]
theorem sliceLeft_apply (f : C^∞⟮IB.prod IF, B × F; ℝ⟯) (y : F) (x : B) :
    sliceLeft f y x = f (x, y) := rfl

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [IsManifold IF ∞ F] [T2Space F] [BoundarylessManifold IF F] in
/-- Pointwise evaluation of `sliceRight`. -/
@[simp, grind =]
theorem sliceRight_apply (f : C^∞⟮IB.prod IF, B × F; ℝ⟯) (x : B) (y : F) :
    sliceRight f x y = f (x, y) := rfl

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [IsManifold IF ∞ F] [T2Space F] [BoundarylessManifold IF F] in
private lemma mvfderiv_sliceLeft (f : C^∞⟮IB.prod IF, B × F; ℝ⟯) (x : B) (y : F) :
    mvfderiv IB (sliceLeft f y) x =
      (cotangentSpaceProdEquiv (I₁ := IB) (I₂ := IF) (x, y)
        (mvfderiv (IB.prod IF) f (x, y))).1 := by
  ext v₁
  rw [cotangentSpaceProdEquiv_fst_apply]
  have h1 : mvfderiv IB (sliceLeft f y) x =
      (mvfderiv (IB.prod IF) f (x, y)).comp
        (mfderiv IB (IB.prod IF) (fun x' : B ↦ (x', y)) x) :=
    mvfderiv_comp x ((f.contMDiff (x, y)).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  rw [h1, ContinuousLinearMap.comp_apply]
  congr 1
  apply (tangentSpaceProdEquiv (I := IB) (J := IF) (x, y)).injective
  rw [(tangentSpaceProdEquiv (I := IB) (J := IF) (x, y)).apply_symm_apply]
  rw [mfderiv_prod_left, tangentSpaceProdEquiv_apply]
  rfl

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [IsManifold IF ∞ F] [T2Space F] [BoundarylessManifold IF F] in
private lemma mvfderiv_sliceRight (f : C^∞⟮IB.prod IF, B × F; ℝ⟯) (x : B) (y : F) :
    mvfderiv IF (sliceRight f x) y =
      (cotangentSpaceProdEquiv (I₁ := IB) (I₂ := IF) (x, y)
        (mvfderiv (IB.prod IF) f (x, y))).2 := by
  ext v₂
  rw [cotangentSpaceProdEquiv_snd_apply]
  have h2 : mvfderiv IF (sliceRight f x) y =
      (mvfderiv (IB.prod IF) f (x, y)).comp
        (mfderiv IF (IB.prod IF) (fun y' : F ↦ (x, y')) y) :=
    mvfderiv_comp y ((f.contMDiff (x, y)).mdifferentiableAt (by simp))
      ((mdifferentiableAt_const (c := x)).prodMk mdifferentiableAt_id)
  rw [h2, ContinuousLinearMap.comp_apply]
  congr 1
  apply (tangentSpaceProdEquiv (I := IB) (J := IF) (x, y)).injective
  rw [(tangentSpaceProdEquiv (I := IB) (J := IF) (x, y)).apply_symm_apply]
  rw [mfderiv_prod_right, tangentSpaceProdEquiv_apply]
  rfl

omit [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
/-- Smoothness of the horizontal Poisson bracket component `(x, y) ↦ {f(·, y), g(·, y)}_B(x)`. -/
theorem contMDiff_prod_bivector_left
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (f g : C^∞⟮IB.prod IF, B × F; ℝ⟯) :
    ContMDiff (IB.prod IF) 𝓘(ℝ) ∞
      (fun p : B × F ↦ BB (sliceLeft f p.2) (sliceLeft g p.2) p.1) := by
  intro p₀
  let eTB := trivializationAt EB (TangentSpace IB : B → Type _) p₀.1
  let eCB := trivializationAt (EB →L[ℝ] ℝ) (fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ) p₀.1
  let eT := trivializationAt (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _) p₀
  let eC := trivializationAt (EB × EF →L[ℝ] ℝ)
    (fun q : B × F ↦ TangentSpace (IB.prod IF) q →L[ℝ] ℝ) p₀
  let eR := trivializationAt ℝ (Bundle.Trivial B ℝ) p₀.1
  have hSB := hBB.contMDiff_sharpAt p₀.1
  have hdf := (SmoothForm.degreeOneEquiv
    (mextDerivₗ (IB.prod IF) 0 (SmoothForm.ofFunction f))).contMDiff p₀
  have hdg := (SmoothForm.degreeOneEquiv
    (mextDerivₗ (IB.prod IF) 0 (SmoothForm.ofFunction g))).contMDiff p₀
  simp_rw [SmoothForm.degreeOneEquiv_mextDeriv_ofFunction] at hdf hdg
  rw [contMDiffAt_section_iff] at hSB hdf hdg
  let proj₁ : (EB × EF →L[ℝ] ℝ) →L[ℝ] (EB →L[ℝ] ℝ) :=
    (ContinuousLinearMap.fst ℝ (EB →L[ℝ] ℝ) (EF →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.coprodEquivL ℝ).symm.toContinuousLinearMap
  have hsharp_comp := (hSB.comp p₀ contMDiffAt_fst).clm_apply
    ((contMDiffAt_const (c := proj₁)).clm_apply hdf)
  have hd_g := (contMDiffAt_const (c := proj₁)).clm_apply hdg
  have heval := hd_g.clm_apply hsharp_comp
  refine heval.congr_of_eventuallyEq ?_
  filter_upwards [eT.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt (EB × EF)
      (TangentSpace (IB.prod IF) : B × F → Type _) p₀)] with p hp
  have hp' : p ∈ (chartAt (ModelProd HB HF) p₀).source := hp
  have hp₁ : p.1 ∈ eTB.baseSet := hp.1
  have hpc₁ : p.1 ∈ eCB.baseSet := ⟨hp₁, Set.mem_univ p.1⟩
  have hpc : p ∈ eC.baseSet := ⟨hp, Set.mem_univ p⟩
  have hcoord :
      ContinuousLinearMap.inCoordinates (EB →L[ℝ] ℝ) (fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)
        EB (TangentSpace IB : B → Type _) p₀.1 p.1 p₀.1 p.1 (hBB.sharpAt p.1)
        (eCB.continuousLinearMapAt ℝ p.1 (mvfderiv IB (sliceLeft f p.2) p.1)) =
      eTB.continuousLinearMapAt ℝ p.1
        (hBB.sharpAt p.1 (mvfderiv IB (sliceLeft f p.2) p.1)) := by
    have hsymm : (eCB.continuousLinearEquivAt ℝ p.1 hpc₁).symm
        (eCB.continuousLinearMapAt ℝ p.1 (mvfderiv IB (sliceLeft f p.2) p.1)) =
        mvfderiv IB (sliceLeft f p.2) p.1 := by
      rw [← eCB.coe_continuousLinearEquivAt_eq' hpc₁]
      exact (eCB.continuousLinearEquivAt ℝ p.1 hpc₁).symm_apply_apply _
    have hstep1 :
        (eTB.continuousLinearEquivAt ℝ p.1 hp₁)
          (hBB.sharpAt p.1
            ((eCB.continuousLinearEquivAt ℝ p.1 hpc₁).symm
              (eCB.continuousLinearMapAt ℝ p.1 (mvfderiv IB (sliceLeft f p.2) p.1)))) =
        (eTB.continuousLinearEquivAt ℝ p.1 hp₁)
          (hBB.sharpAt p.1 (mvfderiv IB (sliceLeft f p.2) p.1)) :=
      congrArg (fun α ↦ (eTB.continuousLinearEquivAt ℝ p.1 hp₁) (hBB.sharpAt p.1 α)) hsymm
    have hstep2 :
        (eTB.continuousLinearEquivAt ℝ p.1 hp₁)
          (hBB.sharpAt p.1 (mvfderiv IB (sliceLeft f p.2) p.1)) =
        eTB.continuousLinearMapAt ℝ p.1
          (hBB.sharpAt p.1 (mvfderiv IB (sliceLeft f p.2) p.1)) :=
      congrArg (fun T : TangentSpace IB p.1 →L[ℝ] EB ↦
        T (hBB.sharpAt p.1 (mvfderiv IB (sliceLeft f p.2) p.1)))
        (eTB.coe_continuousLinearEquivAt_eq' hp₁)
    rw [ContinuousLinearMap.inCoordinates_eq hpc₁ hp₁, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    exact hstep1.trans hstep2
  have hproj (u : C^∞⟮IB.prod IF, B × F; ℝ⟯) :
      proj₁ (eC.continuousLinearMapAt ℝ p (mvfderiv (IB.prod IF) u p)) =
        eCB.continuousLinearMapAt ℝ p.1 (mvfderiv IB (sliceLeft u p.2) p.1) := by
    rw [mvfderiv_sliceLeft]
    ext v₁
    have hrhs_v :
        (eCB.continuousLinearMapAt ℝ p.1
          (cotangentSpaceProdEquiv p (mvfderiv (IB.prod IF) u p)).1) v₁ =
        (cotangentSpaceProdEquiv p (mvfderiv (IB.prod IF) u p)).1 (eTB.symmL ℝ p.1 v₁) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e := eCB) hpc₁]
      have hR_app : eR.continuousLinearMapAt ℝ p.1
          ((cotangentSpaceProdEquiv p (mvfderiv (IB.prod IF) u p)).1 (eTB.symmL ℝ p.1 v₁)) =
          (cotangentSpaceProdEquiv p (mvfderiv (IB.prod IF) u p)).1 (eTB.symmL ℝ p.1 v₁) := by
        simp [eR, Bundle.Trivial.continuousLinearMapAt_trivialization]
      exact hR_app
    rw [hrhs_v, cotangentSpaceProdEquiv_fst_apply]
    simp only [proj₁, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_fst']
    have htan : eT.continuousLinearMapAt ℝ p
        ((tangentSpaceProdEquiv (I := IB) (J := IF) p).symm (eTB.symmL ℝ p.1 v₁, 0)) =
        (v₁, 0) := by
      have hts := tangentSpaceProdEquiv_symmL_trivializationAt (I := IB) (J := IF) hp' (v₁, 0)
      have hts' := congrArg
        (eT.continuousLinearMapAt ℝ p ∘
          (tangentSpaceProdEquiv (I := IB) (J := IF) p).symm) hts
      dsimp only [Function.comp_apply] at hts'
      rw [ContinuousLinearEquiv.symm_apply_apply] at hts'
      have hlhs' : eT.continuousLinearMapAt ℝ p (eT.symmL ℝ p (v₁, 0)) = (v₁, 0) :=
        eT.continuousLinearMapAt_symmL hp _
      let eTF := trivializationAt EF (TangentSpace IF : F → Type _) p₀.2
      have hrhs2 : eTF.symmL ℝ p.2 0 = 0 := map_zero _
      change _ = eT.continuousLinearMapAt ℝ p
        ((tangentSpaceProdEquiv (I := IB) (J := IF) p).symm
          (eTB.symmL ℝ p.1 v₁, eTF.symmL ℝ p.2 0)) at hts'
      rw [hlhs', hrhs2] at hts'
      exact hts'.symm
    have hsymm_ec : eC.symmL ℝ p (eC.continuousLinearMapAt ℝ p (mvfderiv (IB.prod IF) u p)) =
        mvfderiv (IB.prod IF) u p :=
      eC.symmL_continuousLinearMapAt hpc _
    have hsymm_ec' := Bundle.Trivialization.continuousLinearMap_symmL eT
      (trivializationAt ℝ (Bundle.Trivial (B × F) ℝ) p₀) p
      (eC.continuousLinearMapAt ℝ p (mvfderiv (IB.prod IF) u p))
    have heR0 : (trivializationAt ℝ (Bundle.Trivial (B × F) ℝ) p₀).symmL ℝ p =
        ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [Trivial.fiberBundle_trivializationAt']
    rw [heR0, ContinuousLinearMap.id_comp] at hsymm_ec'
    have hval := congrArg
      (fun φ ↦ φ ((tangentSpaceProdEquiv (I := IB) (J := IF) p).symm (eTB.symmL ℝ p.1 v₁, 0)))
      (hsymm_ec'.symm.trans hsymm_ec)
    rw [ContinuousLinearMap.comp_apply, htan] at hval
    have hcop := congrArg (fun φ ↦ φ (v₁, (0 : EF)))
      ((ContinuousLinearMap.coprodEquivL (S := ℝ)).apply_symm_apply
        (eC.continuousLinearMapAt ℝ p (mvfderiv (IB.prod IF) u p)))
    rw [ContinuousLinearMap.coprodEquivL_apply_apply, map_zero, add_zero] at hcop
    exact hcop.trans hval
  have heval_eq :
      (proj₁ (eC ⟨p, mvfderiv (IB.prod IF) g p⟩).2)
        (((fun x ↦ (trivializationAt ((EB →L[ℝ] ℝ) →L[ℝ] EB)
            (fun y : B ↦ (TangentSpace IB y →L[ℝ] ℝ) →L[ℝ] TangentSpace IB y) p₀.1
              ⟨x, hBB.sharpAt x⟩).2) ∘ Prod.fst) p
          (proj₁ (eC ⟨p, mvfderiv (IB.prod IF) f p⟩).2)) =
      (proj₁ (eC.continuousLinearMapAt ℝ p (mvfderiv (IB.prod IF) g p)))
        (ContinuousLinearMap.inCoordinates (EB →L[ℝ] ℝ) (fun x : B ↦ TangentSpace IB x →L[ℝ] ℝ)
          EB (TangentSpace IB : B → Type _) p₀.1 p.1 p₀.1 p.1 (hBB.sharpAt p.1)
          (proj₁ (eC.continuousLinearMapAt ℝ p (mvfderiv (IB.prod IF) f p)))) := by
    simp only [Function.comp_apply,
      ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e := eC) hpc]
    rfl
  rw [heval_eq, hproj f, hproj g, hcoord, ← hBB.bivectorAt_mvfderiv, hBB.bivectorAt_apply]
  have heR : eR.symmL ℝ p.1 = ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [eR, Trivial.fiberBundle_trivializationAt']
  have h1 := Bundle.Trivialization.continuousLinearMap_symmL eTB eR p.1
    (eCB.continuousLinearMapAt ℝ p.1 (mvfderiv IB (sliceLeft g p.2) p.1))
  rw [heR, ContinuousLinearMap.id_comp] at h1
  have h1' : (eCB.continuousLinearMapAt ℝ p.1 (mvfderiv IB (sliceLeft g p.2) p.1)).comp
      (eTB.continuousLinearMapAt ℝ p.1) = mvfderiv IB (sliceLeft g p.2) p.1 :=
    h1.symm.trans (eCB.symmL_continuousLinearMapAt hpc₁ _)
  exact (congrArg (fun φ ↦ φ (hBB.sharpAt p.1 (mvfderiv IB (sliceLeft f p.2) p.1))) h1').symm

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B] in
/-- Smoothness of the vertical Poisson bracket component `(x, y) ↦ {f(x, ·), g(x, ·)}_F(y)`. -/
theorem contMDiff_prod_bivector_right
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBF : BF.IsPoissonBracket) (f g : C^∞⟮IB.prod IF, B × F; ℝ⟯) :
    ContMDiff (IB.prod IF) 𝓘(ℝ) ∞
      (fun p : B × F ↦ BF (sliceRight f p.1) (sliceRight g p.1) p.2) := by
  intro p₀
  let eTF := trivializationAt EF (TangentSpace IF : F → Type _) p₀.2
  let eCF := trivializationAt (EF →L[ℝ] ℝ) (fun y : F ↦ TangentSpace IF y →L[ℝ] ℝ) p₀.2
  let eT := trivializationAt (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _) p₀
  let eC := trivializationAt (EB × EF →L[ℝ] ℝ)
    (fun q : B × F ↦ TangentSpace (IB.prod IF) q →L[ℝ] ℝ) p₀
  let eR := trivializationAt ℝ (Bundle.Trivial F ℝ) p₀.2
  have hSF := hBF.contMDiff_sharpAt p₀.2
  have hdf := (SmoothForm.degreeOneEquiv
    (mextDerivₗ (IB.prod IF) 0 (SmoothForm.ofFunction f))).contMDiff p₀
  have hdg := (SmoothForm.degreeOneEquiv
    (mextDerivₗ (IB.prod IF) 0 (SmoothForm.ofFunction g))).contMDiff p₀
  simp_rw [SmoothForm.degreeOneEquiv_mextDeriv_ofFunction] at hdf hdg
  rw [contMDiffAt_section_iff] at hSF hdf hdg
  let proj₂ : (EB × EF →L[ℝ] ℝ) →L[ℝ] (EF →L[ℝ] ℝ) :=
    (ContinuousLinearMap.snd ℝ (EB →L[ℝ] ℝ) (EF →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.coprodEquivL ℝ).symm.toContinuousLinearMap
  have hsharp_comp := (hSF.comp p₀ contMDiffAt_snd).clm_apply
    ((contMDiffAt_const (c := proj₂)).clm_apply hdf)
  have hd_g := (contMDiffAt_const (c := proj₂)).clm_apply hdg
  have heval := hd_g.clm_apply hsharp_comp
  refine heval.congr_of_eventuallyEq ?_
  filter_upwards [eT.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt (EB × EF)
      (TangentSpace (IB.prod IF) : B × F → Type _) p₀)] with p hp
  have hp' : p ∈ (chartAt (ModelProd HB HF) p₀).source := hp
  have hp₂ : p.2 ∈ eTF.baseSet := hp.2
  have hpc₂ : p.2 ∈ eCF.baseSet := ⟨hp₂, Set.mem_univ p.2⟩
  have hpc : p ∈ eC.baseSet := ⟨hp, Set.mem_univ p⟩
  have hcoord :
      ContinuousLinearMap.inCoordinates (EF →L[ℝ] ℝ) (fun y : F ↦ TangentSpace IF y →L[ℝ] ℝ)
        EF (TangentSpace IF : F → Type _) p₀.2 p.2 p₀.2 p.2 (hBF.sharpAt p.2)
        (eCF.continuousLinearMapAt ℝ p.2 (mvfderiv IF (sliceRight f p.1) p.2)) =
      eTF.continuousLinearMapAt ℝ p.2
        (hBF.sharpAt p.2 (mvfderiv IF (sliceRight f p.1) p.2)) := by
    have hsymm : (eCF.continuousLinearEquivAt ℝ p.2 hpc₂).symm
        (eCF.continuousLinearMapAt ℝ p.2 (mvfderiv IF (sliceRight f p.1) p.2)) =
        mvfderiv IF (sliceRight f p.1) p.2 := by
      rw [← eCF.coe_continuousLinearEquivAt_eq' hpc₂]
      exact (eCF.continuousLinearEquivAt ℝ p.2 hpc₂).symm_apply_apply _
    have hstep1 :
        (eTF.continuousLinearEquivAt ℝ p.2 hp₂)
          (hBF.sharpAt p.2
            ((eCF.continuousLinearEquivAt ℝ p.2 hpc₂).symm
              (eCF.continuousLinearMapAt ℝ p.2 (mvfderiv IF (sliceRight f p.1) p.2)))) =
        (eTF.continuousLinearEquivAt ℝ p.2 hp₂)
          (hBF.sharpAt p.2 (mvfderiv IF (sliceRight f p.1) p.2)) :=
      congrArg (fun α ↦ (eTF.continuousLinearEquivAt ℝ p.2 hp₂) (hBF.sharpAt p.2 α)) hsymm
    have hstep2 :
        (eTF.continuousLinearEquivAt ℝ p.2 hp₂)
          (hBF.sharpAt p.2 (mvfderiv IF (sliceRight f p.1) p.2)) =
        eTF.continuousLinearMapAt ℝ p.2
          (hBF.sharpAt p.2 (mvfderiv IF (sliceRight f p.1) p.2)) :=
      congrArg (fun T : TangentSpace IF p.2 →L[ℝ] EF ↦
        T (hBF.sharpAt p.2 (mvfderiv IF (sliceRight f p.1) p.2)))
        (eTF.coe_continuousLinearEquivAt_eq' hp₂)
    rw [ContinuousLinearMap.inCoordinates_eq hpc₂ hp₂, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    exact hstep1.trans hstep2
  have hproj (u : C^∞⟮IB.prod IF, B × F; ℝ⟯) :
      proj₂ (eC.continuousLinearMapAt ℝ p (mvfderiv (IB.prod IF) u p)) =
        eCF.continuousLinearMapAt ℝ p.2 (mvfderiv IF (sliceRight u p.1) p.2) := by
    rw [mvfderiv_sliceRight]
    ext v₂
    have hrhs_v :
        (eCF.continuousLinearMapAt ℝ p.2
          (cotangentSpaceProdEquiv p (mvfderiv (IB.prod IF) u p)).2) v₂ =
        (cotangentSpaceProdEquiv p (mvfderiv (IB.prod IF) u p)).2 (eTF.symmL ℝ p.2 v₂) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e := eCF) hpc₂]
      have hR_app : eR.continuousLinearMapAt ℝ p.2
          ((cotangentSpaceProdEquiv p (mvfderiv (IB.prod IF) u p)).2 (eTF.symmL ℝ p.2 v₂)) =
          (cotangentSpaceProdEquiv p (mvfderiv (IB.prod IF) u p)).2 (eTF.symmL ℝ p.2 v₂) := by
        simp [eR, Bundle.Trivial.continuousLinearMapAt_trivialization]
      exact hR_app
    rw [hrhs_v, cotangentSpaceProdEquiv_snd_apply]
    simp only [proj₂, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_snd']
    have htan : eT.continuousLinearMapAt ℝ p
        ((tangentSpaceProdEquiv (I := IB) (J := IF) p).symm (0, eTF.symmL ℝ p.2 v₂)) =
        (0, v₂) := by
      have hts := tangentSpaceProdEquiv_symmL_trivializationAt (I := IB) (J := IF) hp' (0, v₂)
      have hts' := congrArg
        (eT.continuousLinearMapAt ℝ p ∘
          (tangentSpaceProdEquiv (I := IB) (J := IF) p).symm) hts
      dsimp only [Function.comp_apply] at hts'
      rw [ContinuousLinearEquiv.symm_apply_apply] at hts'
      have hlhs' : eT.continuousLinearMapAt ℝ p (eT.symmL ℝ p (0, v₂)) = (0, v₂) :=
        eT.continuousLinearMapAt_symmL hp _
      let eTB := trivializationAt EB (TangentSpace IB : B → Type _) p₀.1
      have hrhs1 : eTB.symmL ℝ p.1 0 = 0 := map_zero _
      change _ = eT.continuousLinearMapAt ℝ p
        ((tangentSpaceProdEquiv (I := IB) (J := IF) p).symm
          (eTB.symmL ℝ p.1 0, eTF.symmL ℝ p.2 v₂)) at hts'
      rw [hlhs', hrhs1] at hts'
      exact hts'.symm
    have hsymm_ec : eC.symmL ℝ p (eC.continuousLinearMapAt ℝ p (mvfderiv (IB.prod IF) u p)) =
        mvfderiv (IB.prod IF) u p :=
      eC.symmL_continuousLinearMapAt hpc _
    have hsymm_ec' := Bundle.Trivialization.continuousLinearMap_symmL eT
      (trivializationAt ℝ (Bundle.Trivial (B × F) ℝ) p₀) p
      (eC.continuousLinearMapAt ℝ p (mvfderiv (IB.prod IF) u p))
    have heR0 : (trivializationAt ℝ (Bundle.Trivial (B × F) ℝ) p₀).symmL ℝ p =
        ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [Trivial.fiberBundle_trivializationAt']
    rw [heR0, ContinuousLinearMap.id_comp] at hsymm_ec'
    have hval := congrArg
      (fun φ ↦ φ ((tangentSpaceProdEquiv (I := IB) (J := IF) p).symm (0, eTF.symmL ℝ p.2 v₂)))
      (hsymm_ec'.symm.trans hsymm_ec)
    rw [ContinuousLinearMap.comp_apply, htan] at hval
    have hcop := congrArg (fun φ ↦ φ ((0 : EB), v₂))
      ((ContinuousLinearMap.coprodEquivL (S := ℝ)).apply_symm_apply
        (eC.continuousLinearMapAt ℝ p (mvfderiv (IB.prod IF) u p)))
    rw [ContinuousLinearMap.coprodEquivL_apply_apply, map_zero, zero_add] at hcop
    exact hcop.trans hval
  have heval_eq :
      (proj₂ (eC ⟨p, mvfderiv (IB.prod IF) g p⟩).2)
        (((fun x ↦ (trivializationAt ((EF →L[ℝ] ℝ) →L[ℝ] EF)
            (fun y : F ↦ (TangentSpace IF y →L[ℝ] ℝ) →L[ℝ] TangentSpace IF y) p₀.2
              ⟨x, hBF.sharpAt x⟩).2) ∘ Prod.snd) p
          (proj₂ (eC ⟨p, mvfderiv (IB.prod IF) f p⟩).2)) =
      (proj₂ (eC.continuousLinearMapAt ℝ p (mvfderiv (IB.prod IF) g p)))
        (ContinuousLinearMap.inCoordinates (EF →L[ℝ] ℝ) (fun y : F ↦ TangentSpace IF y →L[ℝ] ℝ)
          EF (TangentSpace IF : F → Type _) p₀.2 p.2 p₀.2 p.2 (hBF.sharpAt p.2)
          (proj₂ (eC.continuousLinearMapAt ℝ p (mvfderiv (IB.prod IF) f p)))) := by
    simp only [Function.comp_apply,
      ← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e := eC) hpc]
    rfl
  rw [heval_eq, hproj f, hproj g, hcoord, ← hBF.bivectorAt_mvfderiv, hBF.bivectorAt_apply]
  have h1 : (eCF.continuousLinearMapAt ℝ p.2 (mvfderiv IF (sliceRight g p.1) p.2))
      (eTF.continuousLinearMapAt ℝ p.2 (hBF.sharpAt p.2 (mvfderiv IF (sliceRight f p.1) p.2))) =
      (mvfderiv IF (sliceRight g p.1) p.2)
        (hBF.sharpAt p.2 (mvfderiv IF (sliceRight f p.1) p.2)) := by
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e := eCF) hpc₂]
    change eR.continuousLinearMapAt ℝ p.2
      ((mvfderiv IF (sliceRight g p.1) p.2)
        (eTF.symmL ℝ p.2 (eTF.continuousLinearMapAt ℝ p.2
          (hBF.sharpAt p.2 (mvfderiv IF (sliceRight f p.1) p.2))))) = _
    rw [eTF.symmL_continuousLinearMapAt hp₂]
    simp [eR, Bundle.Trivial.continuousLinearMapAt_trivialization]
    rfl
  exact h1.symm

/-- Product Poisson bracket `Π = Π_B + Π_F` on `B × F` (Subsection 2.1):
`{f, g}(x, y) = {f(·, y), g(·, y)}_B(x) + {f(x, ·), g(x, ·)}_F(y)`. -/
@[expose]
def prodPoissonBracket
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket) :
    C^∞⟮IB.prod IF, B × F; ℝ⟯ →ₗ[ℝ]
      C^∞⟮IB.prod IF, B × F; ℝ⟯ →ₗ[ℝ] C^∞⟮IB.prod IF, B × F; ℝ⟯ where
  toFun f :=
    { toFun := fun g ↦
        ⟨fun p ↦ BB (sliceLeft f p.2) (sliceLeft g p.2) p.1 +
          BF (sliceRight f p.1) (sliceRight g p.1) p.2,
          (contMDiff_prod_bivector_left hBB f g).add (contMDiff_prod_bivector_right hBF f g)⟩
      map_add' := fun g₁ g₂ ↦ ContMDiffMap.ext fun p ↦ by
        have hsl : sliceLeft (g₁ + g₂) p.2 = sliceLeft g₁ p.2 + sliceLeft g₂ p.2 := by
          ext x; simp
        have hsr : sliceRight (g₁ + g₂) p.1 = sliceRight g₁ p.1 + sliceRight g₂ p.1 := by
          ext y; simp
        change BB (sliceLeft f p.2) (sliceLeft (g₁ + g₂) p.2) p.1 +
            BF (sliceRight f p.1) (sliceRight (g₁ + g₂) p.1) p.2 =
          (BB (sliceLeft f p.2) (sliceLeft g₁ p.2) p.1 +
            BF (sliceRight f p.1) (sliceRight g₁ p.1) p.2) +
          (BB (sliceLeft f p.2) (sliceLeft g₂ p.2) p.1 +
            BF (sliceRight f p.1) (sliceRight g₂ p.1) p.2)
        simp only [hsl, hsr, map_add, ContMDiffMap.coe_add, Pi.add_apply]
        ring
      map_smul' := fun c g ↦ ContMDiffMap.ext fun p ↦ by
        have hsl : sliceLeft (c • g) p.2 = c • sliceLeft g p.2 := by
          ext x; simp
        have hsr : sliceRight (c • g) p.1 = c • sliceRight g p.1 := by
          ext y; simp
        change BB (sliceLeft f p.2) (sliceLeft (c • g) p.2) p.1 +
            BF (sliceRight f p.1) (sliceRight (c • g) p.1) p.2 =
          c • (BB (sliceLeft f p.2) (sliceLeft g p.2) p.1 +
            BF (sliceRight f p.1) (sliceRight g p.1) p.2)
        simp only [hsl, hsr, map_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ ContMDiffMap.ext fun p ↦ by
    have hsl : sliceLeft (f₁ + f₂) p.2 = sliceLeft f₁ p.2 + sliceLeft f₂ p.2 := by
      ext x; simp
    have hsr : sliceRight (f₁ + f₂) p.1 = sliceRight f₁ p.1 + sliceRight f₂ p.1 := by
      ext y; simp
    change BB (sliceLeft (f₁ + f₂) p.2) (sliceLeft g p.2) p.1 +
        BF (sliceRight (f₁ + f₂) p.1) (sliceRight g p.1) p.2 =
      (BB (sliceLeft f₁ p.2) (sliceLeft g p.2) p.1 +
        BF (sliceRight f₁ p.1) (sliceRight g p.1) p.2) +
      (BB (sliceLeft f₂ p.2) (sliceLeft g p.2) p.1 +
        BF (sliceRight f₂ p.1) (sliceRight g p.1) p.2)
    simp [hsl, hsr]
    ring
  map_smul' c f := LinearMap.ext fun g ↦ ContMDiffMap.ext fun p ↦ by
    have hsl : sliceLeft (c • f) p.2 = c • sliceLeft f p.2 := by
      ext x; simp
    have hsr : sliceRight (c • f) p.1 = c • sliceRight f p.1 := by
      ext y; simp
    change BB (sliceLeft (c • f) p.2) (sliceLeft g p.2) p.1 +
        BF (sliceRight (c • f) p.1) (sliceRight g p.1) p.2 =
      c • (BB (sliceLeft f p.2) (sliceLeft g p.2) p.1 +
        BF (sliceRight f p.1) (sliceRight g p.1) p.2)
    simp [hsl, hsr]
    ring

/-- Pointwise evaluation of `prodPoissonBracket`. -/
@[simp]
theorem prodPoissonBracket_apply
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket)
    (f g : C^∞⟮IB.prod IF, B × F; ℝ⟯) (p : B × F) :
    prodPoissonBracket hBB hBF f g p =
      BB (sliceLeft f p.2) (sliceLeft g p.2) p.1 +
        BF (sliceRight f p.1) (sliceRight g p.1) p.2 := rfl

/-- `prodPoissonBracket` on two horizontally lifted functions recovers `liftFunB (BB f₁ g₁)`. -/
@[simp]
theorem prodPoissonBracket_liftFunB_liftFunB
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket)
    (f₁ g₁ : C^∞⟮IB, B; ℝ⟯) :
    prodPoissonBracket hBB hBF (liftFunB f₁) (liftFunB g₁) = liftFunB (BB f₁ g₁) := by
  ext p
  have hsl1 : sliceLeft (liftFunB (IF := IF) f₁) p.2 = f₁ := by
    ext x; simp
  have hsl2 : sliceLeft (liftFunB (IF := IF) g₁) p.2 = g₁ := by
    ext x; simp
  have hsr1 : sliceRight (liftFunB (IF := IF) f₁) p.1 = algebraMap ℝ C^∞⟮IF, F; ℝ⟯ (f₁ p.1) := by
    ext y; simp
  rw [prodPoissonBracket_apply, hsl1, hsl2, hsr1, hBF.apply_algebraMap_left,
    ContMDiffMap.coe_zero, Pi.zero_apply, add_zero, liftFunB_apply]

/-- `prodPoissonBracket` on two vertically lifted functions recovers `liftFunF (BF f₂ g₂)`. -/
@[simp]
theorem prodPoissonBracket_liftFunF_liftFunF
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket)
    (f₂ g₂ : C^∞⟮IF, F; ℝ⟯) :
    prodPoissonBracket hBB hBF (liftFunF f₂) (liftFunF g₂) = liftFunF (BF f₂ g₂) := by
  ext p
  have hsr1 : sliceRight (liftFunF (IB := IB) f₂) p.1 = f₂ := by
    ext y; simp
  have hsr2 : sliceRight (liftFunF (IB := IB) g₂) p.1 = g₂ := by
    ext y; simp
  have hsl1 : sliceLeft (liftFunF (IB := IB) f₂) p.2 = algebraMap ℝ C^∞⟮IB, B; ℝ⟯ (f₂ p.2) := by
    ext x; simp
  rw [prodPoissonBracket_apply, hsl1, hBB.apply_algebraMap_left,
    ContMDiffMap.coe_zero, Pi.zero_apply, zero_add, hsr1, hsr2, liftFunF_apply]

/-- `prodPoissonBracket` of a horizontal function and a vertical function vanishes identically. -/
@[simp]
theorem prodPoissonBracket_liftFunB_liftFunF
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket)
    (f₁ : C^∞⟮IB, B; ℝ⟯) (g₂ : C^∞⟮IF, F; ℝ⟯) :
    prodPoissonBracket hBB hBF (liftFunB f₁) (liftFunF g₂) = 0 := by
  ext p
  have hsl2 : sliceLeft (liftFunF (IB := IB) g₂) p.2 = algebraMap ℝ C^∞⟮IB, B; ℝ⟯ (g₂ p.2) := by
    ext x; simp
  have hsr1 : sliceRight (liftFunB (IF := IF) f₁) p.1 = algebraMap ℝ C^∞⟮IF, F; ℝ⟯ (f₁ p.1) := by
    ext y; simp
  rw [prodPoissonBracket_apply, hsl2, hBB.apply_algebraMap_right, hsr1,
    hBF.apply_algebraMap_left]
  simp

/-- `prodPoissonBracket` of a vertical function and a horizontal function vanishes identically. -/
@[simp]
theorem prodPoissonBracket_liftFunF_liftFunB
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket)
    (f₂ : C^∞⟮IF, F; ℝ⟯) (g₁ : C^∞⟮IB, B; ℝ⟯) :
    prodPoissonBracket hBB hBF (liftFunF f₂) (liftFunB g₁) = 0 := by
  ext p
  have hsl1 : sliceLeft (liftFunF (IB := IB) f₂) p.2 = algebraMap ℝ C^∞⟮IB, B; ℝ⟯ (f₂ p.2) := by
    ext x; simp
  have hsr2 : sliceRight (liftFunB (IF := IF) g₁) p.1 = algebraMap ℝ C^∞⟮IF, F; ℝ⟯ (g₁ p.1) := by
    ext y; simp
  rw [prodPoissonBracket_apply, hsl1, hBB.apply_algebraMap_left, hsr2,
    hBF.apply_algebraMap_right]
  simp

/-- `prodPoissonBracket hBB hBF` is an alternating `ℝ`-biderivation on
`C^∞⟮IB.prod IF, B × F; ℝ⟯`. -/
theorem isAlternatingBiderivation_prodPoissonBracket
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket) :
    (prodPoissonBracket hBB hBF).IsAlternatingBiderivation := by
  rw [LinearMap.isAlternatingBiderivation_iff]
  refine ⟨fun f ↦ ContMDiffMap.ext fun p ↦ ?_, fun f g h ↦ ContMDiffMap.ext fun p ↦ ?_⟩
  · simp [prodPoissonBracket_apply, hBB.apply_self, hBF.apply_self]
  · have hsl : sliceLeft (g * h) p.2 = sliceLeft g p.2 * sliceLeft h p.2 := by
      ext x; simp
    have hsr : sliceRight (g * h) p.1 = sliceRight g p.1 * sliceRight h p.1 := by
      ext y; simp
    rw [prodPoissonBracket_apply, hsl, hsr, hBB.leibniz_right, hBF.leibniz_right]
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
      prodPoissonBracket_apply, sliceLeft_apply, sliceRight_apply]
    ring

/-- The product Poisson bracket `Π = Π_B + Π_F` satisfies the Jacobi identity and defines a
Poisson bracket on `B × F`. -/
theorem isPoissonBracket_prodPoissonBracket
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket) :
    (prodPoissonBracket hBB hBF).IsPoissonBracket := by
  have hAlt := isAlternatingBiderivation_prodPoissonBracket hBB hBF
  refine (LinearMap.isPoissonBracket_iff_isAlternatingBiderivation _).mpr
    ⟨hAlt, fun f g h ↦ ContMDiffMap.ext fun p ↦ ?_⟩
  rw [ContMDiffMap.coe_zero, Pi.zero_apply, ← hAlt.schoutenJacobiator_apply]
  have hdecomp (u : C^∞⟮IB.prod IF, B × F; ℝ⟯) :
      mvfderiv (IB.prod IF) u p =
        mvfderiv (IB.prod IF)
          (liftFunB (IF := IF) (F := F) (sliceLeft u p.2) +
            liftFunF (IB := IB) (B := B) (sliceRight u p.1)) p := by
    apply (cotangentSpaceProdEquiv p).injective
    have hm1 : SmoothForm.degreeOneEquiv
        (mextDerivₗ (IB.prod IF) 0 (SmoothForm.ofFunction u)) p =
        mvfderiv (IB.prod IF) u p :=
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction u p
    have hof : SmoothForm.ofFunction
        (liftFunB (IF := IF) (F := F) (sliceLeft u p.2) +
          liftFunF (IB := IB) (B := B) (sliceRight u p.1)) =
        SmoothForm.ofFunction (liftFunB (IF := IF) (F := F) (sliceLeft u p.2)) +
          SmoothForm.ofFunction (liftFunF (IB := IB) (B := B) (sliceRight u p.1)) := by
      ext q v
      simp [SmoothForm.coe_ofFunction]
    rw [← hm1, ← SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, hof, map_add, mextDeriv_liftFunB,
      mextDeriv_liftFunF, map_add, ContMDiffSection.coe_add, Pi.add_apply, map_add,
      cotangentSpaceProdEquiv_liftFormB, cotangentSpaceProdEquiv_liftFormF]
    simp_rw [SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
    rw [mvfderiv_sliceLeft, mvfderiv_sliceRight]
    ext <;> simp
  let f₁ := sliceLeft f p.2; let f₂ := sliceRight f p.1
  let g₁ := sliceLeft g p.2; let g₂ := sliceRight g p.1
  let h₁ := sliceLeft h p.2; let h₂ := sliceRight h p.1
  have hc : hAlt.schoutenJacobiator f g h p =
      hAlt.schoutenJacobiator (liftFunB f₁ + liftFunF f₂) (liftFunB g₁ + liftFunF g₂)
        (liftFunB h₁ + liftFunF h₂) p :=
    hAlt.schoutenJacobiator_congr_mvfderiv (hdecomp f) (hdecomp g) (hdecomp h)
  rw [hc]
  have hBBB : hAlt.schoutenJacobiator (liftFunB f₁) (liftFunB g₁) (liftFunB h₁) = 0 := by
    ext q
    simp only [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply,
      prodPoissonBracket_liftFunB_liftFunB, ContMDiffMap.coe_zero, Pi.zero_apply]
    exact congrArg (fun u : C^∞⟮IB, B; ℝ⟯ ↦ u q.1)
      (((LinearMap.isPoissonBracket_iff_isAlternatingBiderivation BB).mp hBB).2 f₁ g₁ h₁)
  have hFFF : hAlt.schoutenJacobiator (liftFunF f₂) (liftFunF g₂) (liftFunF h₂) = 0 := by
    ext q
    simp only [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply,
      prodPoissonBracket_liftFunF_liftFunF, ContMDiffMap.coe_zero, Pi.zero_apply]
    exact congrArg (fun u : C^∞⟮IF, F; ℝ⟯ ↦ u q.2)
      (((LinearMap.isPoissonBracket_iff_isAlternatingBiderivation BF).mp hBF).2 f₂ g₂ h₂)
  have hBBF : hAlt.schoutenJacobiator (liftFunB f₁) (liftFunB g₁) (liftFunF h₂) = 0 := by
    ext q
    simp [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply,
      prodPoissonBracket_liftFunB_liftFunB, prodPoissonBracket_liftFunB_liftFunF,
      prodPoissonBracket_liftFunF_liftFunB]
  have hBFB : hAlt.schoutenJacobiator (liftFunB f₁) (liftFunF g₂) (liftFunB h₁) = 0 := by
    ext q
    simp [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply,
      prodPoissonBracket_liftFunB_liftFunB, prodPoissonBracket_liftFunB_liftFunF,
      prodPoissonBracket_liftFunF_liftFunB]
  have hFBB : hAlt.schoutenJacobiator (liftFunF f₂) (liftFunB g₁) (liftFunB h₁) = 0 := by
    ext q
    simp [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply,
      prodPoissonBracket_liftFunB_liftFunB, prodPoissonBracket_liftFunB_liftFunF,
      prodPoissonBracket_liftFunF_liftFunB]
  have hBFF : hAlt.schoutenJacobiator (liftFunB f₁) (liftFunF g₂) (liftFunF h₂) = 0 := by
    ext q
    simp [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply,
      prodPoissonBracket_liftFunF_liftFunF, prodPoissonBracket_liftFunB_liftFunF,
      prodPoissonBracket_liftFunF_liftFunB]
  have hFBF : hAlt.schoutenJacobiator (liftFunF f₂) (liftFunB g₁) (liftFunF h₂) = 0 := by
    ext q
    simp [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply,
      prodPoissonBracket_liftFunF_liftFunF, prodPoissonBracket_liftFunB_liftFunF,
      prodPoissonBracket_liftFunF_liftFunB]
  have hFFB : hAlt.schoutenJacobiator (liftFunF f₂) (liftFunF g₂) (liftFunB h₁) = 0 := by
    ext q
    simp [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply,
      prodPoissonBracket_liftFunF_liftFunF, prodPoissonBracket_liftFunB_liftFunF,
      prodPoissonBracket_liftFunF_liftFunB]
  have hlin : hAlt.schoutenJacobiator (liftFunB f₁ + liftFunF f₂) (liftFunB g₁ + liftFunF g₂)
      (liftFunB h₁ + liftFunF h₂) =
      hAlt.schoutenJacobiator (liftFunB f₁) (liftFunB g₁) (liftFunB h₁) +
      hAlt.schoutenJacobiator (liftFunB f₁) (liftFunB g₁) (liftFunF h₂) +
      hAlt.schoutenJacobiator (liftFunB f₁) (liftFunF g₂) (liftFunB h₁) +
      hAlt.schoutenJacobiator (liftFunB f₁) (liftFunF g₂) (liftFunF h₂) +
      hAlt.schoutenJacobiator (liftFunF f₂) (liftFunB g₁) (liftFunB h₁) +
      hAlt.schoutenJacobiator (liftFunF f₂) (liftFunB g₁) (liftFunF h₂) +
      hAlt.schoutenJacobiator (liftFunF f₂) (liftFunF g₂) (liftFunB h₁) +
      hAlt.schoutenJacobiator (liftFunF f₂) (liftFunF g₂) (liftFunF h₂) := by
    ext q
    simp only [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply, map_add,
      LinearMap.add_apply, ContMDiffMap.coe_add, Pi.add_apply]
    ring
  rw [hlin, hBBB, hBBF, hBFB, hBFF, hFBB, hFBF, hFFB, hFFF]
  simp

/-- Pointwise sharp map decomposition on `B × F`:
`♯_Π(α) = (♯_{Π_B}(α_1), ♯_{Π_F}(α_2))`. -/
theorem prodPoissonBracket_sharpAt
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket)
    (p : B × F) (α : TangentSpace (IB.prod IF) p →L[ℝ] ℝ) :
    (isPoissonBracket_prodPoissonBracket hBB hBF).sharpAt p α =
      (tangentSpaceProdEquiv (I := IB) (J := IF) p).symm
        (hBB.sharpAt p.1 (cotangentSpaceProdEquiv p α).1,
          hBF.sharpAt p.2 (cotangentSpaceProdEquiv p α).2) := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  let S : (TangentSpace (IB.prod IF) p →L[ℝ] ℝ) →L[ℝ] TangentSpace (IB.prod IF) p :=
    (tangentSpaceProdEquiv (I := IB) (J := IF) p).symm.toContinuousLinearMap.comp
      (((hBB.sharpAt p.1).prodMap (hBF.sharpAt p.2)).comp
        (cotangentSpaceProdEquiv p).toContinuousLinearMap)
  have hS : S = hProd.sharpAt p := by
    refine hProd.eq_sharpAt_of_mvfderiv p S fun f ↦ ?_
    apply tangentToPointDerivation_injective p
    ext (g : C^∞⟮IB.prod IF, B × F; ℝ⟯)
    rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
      hProd.mvfderiv_hamiltonianVectorField, prodPoissonBracket_apply,
      ← hBB.mvfderiv_hamiltonianVectorField (sliceLeft f p.2) (sliceLeft g p.2) p.1,
      ← hBF.mvfderiv_hamiltonianVectorField (sliceRight f p.1) (sliceRight g p.1) p.2,
      ← hBB.sharpAt_mvfderiv, ← hBF.sharpAt_mvfderiv, mvfderiv_sliceLeft, mvfderiv_sliceRight]
    have hdg : mvfderiv (IB.prod IF) g p =
        (cotangentSpaceProdEquiv p).symm
          (mvfderiv IB (sliceLeft g p.2) p.1, mvfderiv IF (sliceRight g p.1) p.2) := by
      apply (cotangentSpaceProdEquiv p).injective
      rw [(cotangentSpaceProdEquiv p).apply_symm_apply, mvfderiv_sliceLeft, mvfderiv_sliceRight]
    have hdf : cotangentSpaceProdEquiv p (mvfderiv (IB.prod IF) f p) =
        (mvfderiv IB (sliceLeft f p.2) p.1, mvfderiv IF (sliceRight f p.1) p.2) := by
      rw [mvfderiv_sliceLeft, mvfderiv_sliceRight]
    rw [hdg, cotangentSpaceProdEquiv_symm_apply]
    have hS_app : (tangentSpaceProdEquiv p) (S (mvfderiv (IB.prod IF) f p)) =
        (hBB.sharpAt p.1 (cotangentSpaceProdEquiv p (mvfderiv (IB.prod IF) f p)).1,
          hBF.sharpAt p.2 (cotangentSpaceProdEquiv p (mvfderiv (IB.prod IF) f p)).2) :=
      (tangentSpaceProdEquiv p).apply_symm_apply _
    rw [hS_app, (cotangentSpaceProdEquiv p).apply_symm_apply, hdf]
  exact (congrArg (fun T ↦ T α) hS).symm

/-- **Proposition 2.1 (a)** (`\sharp_\Pi(\alpha_1^h + \alpha_2^v) =
[\sharp_{\Pi_B}(\alpha_1)]^h + [\sharp_{\Pi_F}(\alpha_2)]^v`):
the sharp vector field of `α₁^h + α₂^v` under `Π = Π_B + Π_F` splits into horizontal and vertical
lifts. -/
theorem prodPoissonBracket_oneFormField
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket)
    (α₁ : SmoothForm IB B ℝ 1) (α₂ : SmoothForm IF F ℝ 1) :
    (isPoissonBracket_prodPoissonBracket hBB hBF).oneFormField
        (liftFormB (IF := IF) α₁ + liftFormF (IB := IB) α₂) =
      liftVecB (IF := IF) (hBB.oneFormField α₁) +
        liftVecF (IB := IB) (hBF.oneFormField α₂) := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  refine ContMDiffSection.ext fun p ↦ ?_
  rw [hProd.oneFormField_apply, prodPoissonBracket_sharpAt]
  simp only [ContMDiffSection.coe_add, Pi.add_apply, map_add,
    cotangentSpaceProdEquiv_liftFormB, cotangentSpaceProdEquiv_liftFormF,
    Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  apply (tangentSpaceProdEquiv (I := IB) (J := IF) p).injective
  have hB : tangentSpaceProdEquiv (I := IB) (J := IF) p
      (liftVecB (IF := IF) (hBB.oneFormField α₁) p) = (hBB.oneFormField α₁ p.1, 0) :=
    (tangentSpaceProdEquiv (I := IB) (J := IF) p).apply_symm_apply _
  have hF : tangentSpaceProdEquiv (I := IB) (J := IF) p
      (liftVecF (IB := IB) (hBF.oneFormField α₂) p) = (0, hBF.oneFormField α₂ p.2) :=
    (tangentSpaceProdEquiv (I := IB) (J := IF) p).apply_symm_apply _
  rw [(tangentSpaceProdEquiv (I := IB) (J := IF) p).apply_symm_apply, map_add, hB, hF,
    Prod.mk_add_mk, add_zero, zero_add, hBB.oneFormField_apply, hBF.oneFormField_apply]

/-- **Proposition 2.1 (b)** (`\mathcal{L}_{\sharp_\Pi(\alpha)}(\beta) =
[\mathcal{L}_{\sharp_{\Pi_B}(\alpha_1)}\beta_1]^h +
[\mathcal{L}_{\sharp_{\Pi_F}(\alpha_2)}\beta_2]^v`). -/
theorem prodPoissonBracket_lieDeriv
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket)
    (α₁ β₁ : SmoothForm IB B ℝ 1) (α₂ β₂ : SmoothForm IF F ℝ 1) :
    SmoothForm.lieDeriv
        ((isPoissonBracket_prodPoissonBracket hBB hBF).oneFormField
          (liftFormB (IF := IF) α₁ + liftFormF (IB := IB) α₂))
        (liftFormB (IF := IF) β₁ + liftFormF (IB := IB) β₂) =
      liftFormB (IF := IF) (SmoothForm.lieDeriv (hBB.oneFormField α₁) β₁) +
        liftFormF (IB := IB) (SmoothForm.lieDeriv (hBF.oneFormField α₂) β₂) := by
  rw [prodPoissonBracket_oneFormField]
  simp only [SmoothForm.lieDeriv_add_field, map_add,
    lieDeriv_liftVecB_liftFormB, lieDeriv_liftVecB_liftFormF,
    lieDeriv_liftVecF_liftFormB, lieDeriv_liftVecF_liftFormF, add_zero, zero_add]

/-- Pairing `Π(α₁^h + α₂^v, β₁^h + β₂^v) = Π_B(α₁, β₁)^h + Π_F(α₂, β₂)^v` on `B × F`. -/
theorem prodPoissonBracket_oneFormPairing
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket)
    (α₁ β₁ : SmoothForm IB B ℝ 1) (α₂ β₂ : SmoothForm IF F ℝ 1) :
    (isPoissonBracket_prodPoissonBracket hBB hBF).oneFormPairing
        (liftFormB (IF := IF) α₁ + liftFormF (IB := IB) α₂)
        (liftFormB (IF := IF) β₁ + liftFormF (IB := IB) β₂) =
      liftFunB (IF := IF) (hBB.oneFormPairing α₁ β₁) +
        liftFunF (IB := IB) (hBF.oneFormPairing α₂ β₂) := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  ext p
  rw [ContMDiffMap.coe_add, Pi.add_apply, hProd.oneFormPairing_apply,
    prodPoissonBracket_oneFormField, liftFunB_apply, liftFunF_apply,
    hBB.oneFormPairing_apply, hBF.oneFormPairing_apply]
  simp only [map_add, ContMDiffSection.coe_add, Pi.add_apply, add_apply,
    liftFormB_apply, liftFormF_apply,
    mfderiv_fst_liftVecB, mfderiv_fst_liftVecF, mfderiv_snd_liftVecB, mfderiv_snd_liftVecF,
    map_zero, add_zero, zero_add]

/-- **Proposition 2.1 (c)** (`[\alpha_1^h + \alpha_2^v, \beta_1^h + \beta_2^v]_\Pi =
[\alpha_1, \beta_1]_{\Pi_B}^h + [\alpha_2, \beta_2]_{\Pi_F}^v`). -/
theorem prodPoissonBracket_oneFormKoszulBracket
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (hBF : BF.IsPoissonBracket)
    (α₁ β₁ : SmoothForm IB B ℝ 1) (α₂ β₂ : SmoothForm IF F ℝ 1) :
    (isPoissonBracket_prodPoissonBracket hBB hBF).oneFormKoszulBracket
        (liftFormB α₁ + liftFormF α₂) (liftFormB β₁ + liftFormF β₂) =
      liftFormB (hBB.oneFormKoszulBracket α₁ β₁) +
        liftFormF (hBF.oneFormKoszulBracket α₂ β₂) := by
  let hProd := isPoissonBracket_prodPoissonBracket hBB hBF
  apply Subtype.ext
  have hB : (liftFormB (IF := IF) (F := F) (hBB.oneFormKoszulBracket α₁ β₁)).1 =
      (liftFormB (IF := IF) (F := F) (SmoothForm.lieDeriv (hBB.oneFormField α₁) β₁)).1 -
        (liftFormB (IF := IF) (F := F) (SmoothForm.lieDeriv (hBB.oneFormField β₁) α₁)).1 -
        (liftFormB (IF := IF) (F := F)
          (mextDerivₗ IB 0 (SmoothForm.ofFunction (hBB.oneFormPairing α₁ β₁)))).1 := by
    ext p v
    simp [liftFormB, hBB.oneFormKoszulBracket_def,
      SmoothForm.coe_lieDeriv, mextDerivₗ_apply, SmoothForm.coe_ofFunction]
  have hF : (liftFormF (IB := IB) (B := B) (hBF.oneFormKoszulBracket α₂ β₂)).1 =
      (liftFormF (IB := IB) (B := B) (SmoothForm.lieDeriv (hBF.oneFormField α₂) β₂)).1 -
        (liftFormF (IB := IB) (B := B) (SmoothForm.lieDeriv (hBF.oneFormField β₂) α₂)).1 -
        (liftFormF (IB := IB) (B := B)
          (mextDerivₗ IF 0 (SmoothForm.ofFunction (hBF.oneFormPairing α₂ β₂)))).1 := by
    ext p v
    simp [liftFormF, hBF.oneFormKoszulBracket_def,
      SmoothForm.coe_lieDeriv, mextDerivₗ_apply, SmoothForm.coe_ofFunction]
  have hof : RoughForm.ofFunction (IB.prod IF)
      (liftFunB (IF := IF) (F := F) (hBB.oneFormPairing α₁ β₁) +
        liftFunF (IB := IB) (B := B) (hBF.oneFormPairing α₂ β₂)) =
      (SmoothForm.ofFunction (liftFunB (IF := IF) (F := F) (hBB.oneFormPairing α₁ β₁)) +
        SmoothForm.ofFunction (liftFunF (IB := IB) (B := B) (hBF.oneFormPairing α₂ β₂))).1 := by
    ext q v
    simp [SmoothForm.coe_ofFunction]
  rw [hProd.oneFormKoszulBracket_def, ← SmoothForm.coe_lieDeriv, ← SmoothForm.coe_lieDeriv,
    prodPoissonBracket_lieDeriv, prodPoissonBracket_lieDeriv,
    prodPoissonBracket_oneFormPairing, Submodule.coe_add, Submodule.coe_add,
    Submodule.coe_add, hB, hF, hof, ← mextDerivₗ_apply, map_add,
    mextDeriv_liftFunB, mextDeriv_liftFunF, Submodule.coe_add]
  abel

end ProductPoisson

end Papers.arxiv_2201_13134

end
