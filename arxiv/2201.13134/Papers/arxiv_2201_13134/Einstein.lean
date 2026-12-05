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

public import Papers.arxiv_2201_13134.RicciScalar

/-!
# Einstein Poisson Warped Product Spaces

This module formalizes Section 4, Subsection 4.1, and Subsection 4.2 of B. Pal and P. Kumar,
*Characterization of Einstein Poisson warped product space* (`arXiv:2201.13134v2`):

1. **Contravariant Einstein spaces and Theorem 4.1**: `IsContravariantEinstein` and
   `contravariantEinstein_warped_iff`, characterizing when `(B ×_f F, g^f, Π)` satisfies
   `Ric = λ g^f`.
2. **Einstein Poisson warped products (Theorem 4.3, Example 4.5)**:
   `einsteinPoisson_warped_iff` (showing `Ric = λ g^f` iff `Ric_B = λ g_B` and
   `Ric_F = (λ / f^2) g_F` when `f` is a Casimir function on `B` and `dim F > 0`),
   `ricciFlat_warped_iff` (`λ = 0`), and `grw_ricciFlat_iff` (generalized Robertson–Walker
   spacetimes `I ×_f F` with `g_I(dt, dt) = -1` are Einstein iff they are Ricci-flat iff `I`
   and `F` are Ricci-flat).
3. **Trace equations and dimensional classification (Equations `(4.8)`–`(4.10)`, Subsections 4.1
   and 4.2, Theorems 4.6–4.9)**:
   - `einsteinPoisson_warped_trace_eq` and `einsteinPoisson_warped_scalar_eq` (`(4.8)`).
   - `oneDim_ricciTensor_eq_zero`, `oneDim_scalarCurvature_eq_zero`,
     `oneDim_einsteinPoisson_warped_lambda_eq_zero`,
     `einsteinPoisson_warped_oneDim_pos_nonexistence` (Theorem 4.6 `(a)`–`(b)`),
     `einsteinPoisson_warped_oneDim_neg_nonexistence` (Theorem 4.7 `(a)`–`(b)`), and
     `einsteinPoisson_warped_oneDim_sharp` (sharp `dim B = 1` characterization).
   - `einsteinPoisson_warped_dimGe2_eq` (`(4.10)`),
     `einsteinPoisson_warped_dimGe2_pos` (Theorem 4.8 `(a)`–`(b)`), and
     `einsteinPoisson_warped_dimGe2_neg` (Theorem 4.9 `(a)`–`(b)`).

## Main declarations

- `Papers.arxiv_2201_13134.IsContravariantEinstein`,
  `Papers.arxiv_2201_13134.IsContravariantEinstein.scalarCurvature_eq`.
- `Papers.arxiv_2201_13134.contravariantEinstein_warped_iff`,
  `Papers.arxiv_2201_13134.einsteinPoisson_warped_iff`,
  `Papers.arxiv_2201_13134.ricciFlat_warped_iff`,
  `Papers.arxiv_2201_13134.grw_ricciFlat_iff`.
- `Papers.arxiv_2201_13134.einsteinPoisson_warped_trace_eq`,
  `Papers.arxiv_2201_13134.einsteinPoisson_warped_scalar_eq`,
  `Papers.arxiv_2201_13134.oneDim_ricciTensor_eq_zero`,
  `Papers.arxiv_2201_13134.oneDim_einsteinPoisson_warped_lambda_eq_zero`,
  `Papers.arxiv_2201_13134.einsteinPoisson_warped_oneDim_pos_nonexistence`,
  `Papers.arxiv_2201_13134.einsteinPoisson_warped_oneDim_neg_nonexistence`,
  `Papers.arxiv_2201_13134.einsteinPoisson_warped_oneDim_sharp`,
  `Papers.arxiv_2201_13134.einsteinPoisson_warped_dimGe2_eq`,
  `Papers.arxiv_2201_13134.einsteinPoisson_warped_dimGe2_pos`,
  `Papers.arxiv_2201_13134.einsteinPoisson_warped_dimGe2_neg`.

## Source correspondence

- `main.tex` (`arXiv:2201.13134v2`, Section 4):
  - Theorem 4.1 `(a)`–`(c)`: `contravariantEinstein_warped_iff`.
  - Theorem 4.3: `einsteinPoisson_warped_iff`.
  - Theorem 4.3 (`\lambda = 0`) & Example 4.5 (Equations `(4.1)`–`(4.6)`): `ricciFlat_warped_iff`,
    `grw_ricciFlat_iff`.
  - Equations `(4.7)`–`(4.8)`: `einsteinPoisson_warped_trace_eq`,
    `einsteinPoisson_warped_scalar_eq`.
  - Subsection 4.1, Theorems 4.6–4.7 (Equation `(4.9)`):
    `oneDim_einsteinPoisson_warped_lambda_eq_zero`,
    `einsteinPoisson_warped_oneDim_pos_nonexistence`,
    `einsteinPoisson_warped_oneDim_neg_nonexistence`, `einsteinPoisson_warped_oneDim_sharp`.
  - Subsection 4.2, Theorems 4.8–4.9 (Equation `(4.10)`):
    `einsteinPoisson_warped_dimGe2_eq`, `einsteinPoisson_warped_dimGe2_pos`,
    `einsteinPoisson_warped_dimGe2_neg`.
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2201_13134

section ContravariantEinsteinDef

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- A contravariant connection `conn` on `(M, Π, g)` is **Einstein** with Einstein constant `lam`
if `Ric_x(u, v) = lam * g_x(u, v)` at every point `x : M` and covectors `u, v`. -/
@[expose]
def IsContravariantEinstein (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) (lam : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x →L[ℝ] ℝ),
    ricciTensor hB g conn x u v = lam * g x u v

/-- Global smooth-form characterization of `IsContravariantEinstein`. -/
theorem isContravariantEinstein_iff_smoothForm (hB : B.IsPoissonBracket)
    (g : CotangentNondegenerateMetric I M) (conn : ContravariantConnection hB) (lam : ℝ) :
    IsContravariantEinstein hB g conn lam ↔
      ∀ (α β : SmoothForm I M ℝ 1) (x : M),
        ricciTensor hB g conn x (SmoothForm.degreeOneEquiv α x)
          (SmoothForm.degreeOneEquiv β x) = lam * g.eval α β x := by
  constructor
  · intro he α β x
    simpa [CotangentNondegenerateMetric.eval_apply] using
      he x (SmoothForm.degreeOneEquiv α x) (SmoothForm.degreeOneEquiv β x)
  · intro h x u v
    have hx := h (extendOneForm x u) (extendOneForm x v) x
    simpa [CotangentNondegenerateMetric.eval_apply, extendOneForm_apply_self] using hx

omit [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma finrank_cotangentSpace (x : M) :
    Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = Module.finrank ℝ E := by
  rw [LinearEquiv.finrank_eq
      (LinearMap.toContinuousLinearMap.symm :
        (TangentSpace I x →L[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x →ₗ[ℝ] ℝ)),
    Subspace.dual_finrank_eq]
  rfl

/-- On an Einstein contravariant manifold `(M, Π, g)` of dimension `s`, the scalar curvature
satisfies `S(x) = s * lam` everywhere. -/
theorem IsContravariantEinstein.scalarCurvature_eq {hB : B.IsPoissonBracket}
    {g : CotangentNondegenerateMetric I M} {conn : ContravariantConnection hB} {lam : ℝ}
    (he : IsContravariantEinstein hB g conn lam) (x : M) :
    scalarCurvature hB g conn x = (Module.finrank ℝ E : ℝ) * lam := by
  have hbilin : ricciTensor hB g conn x = lam • (g x).toBilinForm := by
    ext u v
    exact he x u v
  rw [scalarCurvature_apply, hbilin, g.metricTrace_smul, g.metricTrace_self, mul_comm]

omit [T2Space M] [BoundarylessManifold I M] in
/-- A nondegenerate symmetric bilinear form on a positive-dimensional space admits an anisotropic
vector `u` with `g(u, u) ≠ 0`. -/
private lemma exists_anisotropic_of_finrank_pos (g : CotangentNondegenerateMetric I M)
    (hdim : 0 < Module.finrank ℝ E) (x : M) :
    ∃ u : TangentSpace I x →L[ℝ] ℝ, g x u u ≠ 0 := by
  by_contra hall
  push Not at hall
  have hfin : 0 < Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) := by
    rw [finrank_cotangentSpace x]
    exact hdim
  have hnt : Nontrivial (TangentSpace I x →L[ℝ] ℝ) := Module.nontrivial_of_finrank_pos hfin
  obtain ⟨u, hu⟩ := exists_ne (0 : TangentSpace I x →L[ℝ] ℝ)
  apply hu
  refine (g.nondegenerate x).1 u fun v ↦ ?_
  have h1 := hall (u + v)
  have h2 := hall u
  have h3 := hall v
  simp only [map_add, add_apply] at h1
  have hcomm : g x v u = g x u v := g.apply_comm x v u
  change g x u v = 0
  linarith

end ContravariantEinsteinDef

section WarpedEinstein

variable {EB HB B EF HF F : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [BoundarylessManifold IB B]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [T2Space F] [BoundarylessManifold IF F]

private theorem contravariantEinstein_warped_mp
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
    [Nonempty B] [Nonempty F] (hdimF : 0 < Module.finrank ℝ EF) (lam : ℝ)
    (he : IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn lam) :
    ∃ lamTilde : ℝ,
      (∀ (α₁ β₁ : SmoothForm IB B ℝ 1) (x : B),
        ricciTensor hBB gB connB x (SmoothForm.degreeOneEquiv α₁ x)
            (SmoothForm.degreeOneEquiv β₁ x) =
          lam * gB.eval α₁ β₁ x +
            (Module.finrank ℝ EF : ℝ) / (f x ^ 2) *
              ((2 : ℝ) *
                gB.eval
                  (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)))
                  α₁ x *
                gB.eval
                  (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)))
                  β₁ x +
              f x * gB.eval
                (covDeriv connB α₁
                  (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))))
                β₁ x)) ∧
      IsContravariantEinstein hBF gF connF lamTilde ∧
      (∀ x : B, lamTilde = (1 / (f x ^ 4)) *
        (lam * f x ^ 2 +
          ((Module.finrank ℝ EF : ℝ) + 1) *
            gB.normSq
              (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) x +
          f x * contravariantLaplacian hBB gB connB f x)) := by
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  obtain ⟨x₀⟩ := ‹Nonempty B›
  obtain ⟨y₀⟩ := ‹Nonempty F›
  let lamTilde : ℝ := (1 / (f x₀ ^ 4)) *
    (lam * f x₀ ^ 2 + ((Module.finrank ℝ EF : ℝ) + 1) * gB.normSq JBdf x₀ +
      f x₀ * contravariantLaplacian hBB gB connB f x₀)
  have hvert : ∀ (x : B) (y : F) (α₂ β₂ : SmoothForm IF F ℝ 1),
      ricciTensor hBF gF connF y (SmoothForm.degreeOneEquiv α₂ y)
          (SmoothForm.degreeOneEquiv β₂ y) =
        ((1 / (f x ^ 4)) *
          (lam * f x ^ 2 + ((Module.finrank ℝ EF : ℝ) + 1) * gB.normSq JBdf x +
            f x * contravariantLaplacian hBB gB connB f x)) *
          gF.eval α₂ β₂ y := by
    intro x y α₂ β₂
    have hp := he (x, y)
      (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) (x, y))
      (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) (x, y))
    rw [warped_ricciTensor_c hlcB hlcF hlc α₂ β₂ (x, y)] at hp
    have hgW : warpedCometric gB f hf₀ gF (x, y)
        (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) (x, y))
        (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) (x, y)) =
        (f x ^ 2)⁻¹ * gF.eval α₂ β₂ y := by
      rw [warpedCometric_apply, cotangentSpaceProdEquiv_liftFormF,
        cotangentSpaceProdEquiv_liftFormF, CotangentNondegenerateMetric.eval_apply,
        map_zero, zero_add]
    rw [hgW] at hp
    have hfx : f x ≠ 0 := hf₀ x
    calc ricciTensor hBF gF connF y (SmoothForm.degreeOneEquiv α₂ y)
            (SmoothForm.degreeOneEquiv β₂ y)
        = lam * ((f x ^ 2)⁻¹ * gF.eval α₂ β₂ y) +
            (((Module.finrank ℝ EF : ℝ) + 1) * gB.normSq JBdf x / (f x ^ 4) +
              contravariantLaplacian hBB gB connB f x / (f x ^ 3)) *
              gF.eval α₂ β₂ y := by linarith
      _ = ((1 / (f x ^ 4)) *
            (lam * f x ^ 2 + ((Module.finrank ℝ EF : ℝ) + 1) * gB.normSq JBdf x +
              f x * contravariantLaplacian hBB gB connB f x)) *
            gF.eval α₂ β₂ y := by
          field_simp [hfx]
          ring
  have hc : ∀ x : B, lamTilde = (1 / (f x ^ 4)) *
      (lam * f x ^ 2 + ((Module.finrank ℝ EF : ℝ) + 1) * gB.normSq JBdf x +
        f x * contravariantLaplacian hBB gB connB f x) := by
    intro x
    obtain ⟨u₂, hu₂⟩ := exists_anisotropic_of_finrank_pos gF hdimF y₀
    have h1 := hvert x₀ y₀ (extendOneForm y₀ u₂) (extendOneForm y₀ u₂)
    have h2 := hvert x y₀ (extendOneForm y₀ u₂) (extendOneForm y₀ u₂)
    simp only [CotangentNondegenerateMetric.eval_apply, extendOneForm_apply_self] at h1 h2
    have hmul : (lamTilde - (1 / (f x ^ 4)) *
        (lam * f x ^ 2 + ((Module.finrank ℝ EF : ℝ) + 1) * gB.normSq JBdf x +
          f x * contravariantLaplacian hBB gB connB f x)) * gF y₀ u₂ u₂ = 0 := by
      dsimp [lamTilde]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hu₂)
  refine ⟨lamTilde, ?_, ?_, hc⟩
  · intro α₁ β₁ x
    have hp := he (x, y₀)
      (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) (x, y₀))
      (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) β₁) (x, y₀))
    rw [warped_ricciTensor_a hlcB hlcF hlc α₁ β₁ (x, y₀)] at hp
    have hgW : warpedCometric gB f hf₀ gF (x, y₀)
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) (x, y₀))
        (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) β₁) (x, y₀)) =
        gB.eval α₁ β₁ x := by
      rw [warpedCometric_apply, cotangentSpaceProdEquiv_liftFormB,
        cotangentSpaceProdEquiv_liftFormB, CotangentNondegenerateMetric.eval_apply,
        map_zero, mul_zero, add_zero]
    rw [hgW] at hp
    dsimp [JBdf]
    linarith
  · rw [isContravariantEinstein_iff_smoothForm]
    intro α₂ β₂ y
    rw [hc x₀]
    exact hvert x₀ y α₂ β₂

omit [FiniteDimensional ℝ EB] [T2Space B] [BoundarylessManifold IB B]
  [FiniteDimensional ℝ EF] [T2Space F] [BoundarylessManifold IF F] in
private lemma warpedCometric_eval_liftForm_add
    (gB : CotangentNondegenerateMetric IB B) (f : C^∞⟮IB, B; ℝ⟯) (hf₀ : ∀ x, f x ≠ 0)
    (gF : CotangentNondegenerateMetric IF F)
    (α₁ β₁ : SmoothForm IB B ℝ 1) (α₂ β₂ : SmoothForm IF F ℝ 1) (p : B × F) :
    warpedCometric gB f hf₀ gF p
        (SmoothForm.degreeOneEquiv (liftFormB α₁ + liftFormF α₂) p)
        (SmoothForm.degreeOneEquiv (liftFormB β₁ + liftFormF β₂) p) =
      gB.eval α₁ β₁ p.1 + (f p.1 ^ 2)⁻¹ * gF.eval α₂ β₂ p.2 := by
  rw [warpedCometric_apply]
  simp only [map_add, ContMDiffSection.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add,
    cotangentSpaceProdEquiv_liftFormB, cotangentSpaceProdEquiv_liftFormF,
    CotangentNondegenerateMetric.eval_apply, add_zero, zero_add]

private lemma warped_ricciTensor_liftForm_add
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
    (α₁ β₁ : SmoothForm IB B ℝ 1) (α₂ β₂ : SmoothForm IF F ℝ 1) (p : B × F) :
    ricciTensor (isPoissonBracket_prodPoissonBracket hBB hBF)
        (warpedCometric gB f hf₀ gF) conn p
        (SmoothForm.degreeOneEquiv (liftFormB α₁ + liftFormF α₂) p)
        (SmoothForm.degreeOneEquiv (liftFormB β₁ + liftFormF β₂) p) =
      ricciTensor (isPoissonBracket_prodPoissonBracket hBB hBF)
          (warpedCometric gB f hf₀ gF) conn p
          (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) α₁) p)
          (SmoothForm.degreeOneEquiv (liftFormB (IF := IF) β₁) p) +
        ricciTensor (isPoissonBracket_prodPoissonBracket hBB hBF)
          (warpedCometric gB f hf₀ gF) conn p
          (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) α₂) p)
          (SmoothForm.degreeOneEquiv (liftFormF (IB := IB) β₂) p) := by
  simp only [map_add, ContMDiffSection.coe_add, Pi.add_apply, LinearMap.add_apply]
  have h12 := warped_ricciTensor_b hlcB hlcF hlc α₁ β₂ p
  have h21 := warped_ricciTensor_b_symm hlcB hlcF hlc α₂ β₁ p
  rw [h12, zero_add]
  refine congrArg (· + _) (Eq.trans ?_ (add_zero _))
  refine congrArg (_ + ·) ?_
  refine Eq.trans ?_ h21
  congr 1

private theorem contravariantEinstein_warped_mpr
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
    (lam : ℝ)
    (h : ∃ lamTilde : ℝ,
      (∀ (α₁ β₁ : SmoothForm IB B ℝ 1) (x : B),
        ricciTensor hBB gB connB x (SmoothForm.degreeOneEquiv α₁ x)
            (SmoothForm.degreeOneEquiv β₁ x) =
          lam * gB.eval α₁ β₁ x +
            (Module.finrank ℝ EF : ℝ) / (f x ^ 2) *
              ((2 : ℝ) *
                gB.eval
                  (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)))
                  α₁ x *
                gB.eval
                  (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)))
                  β₁ x +
              f x * gB.eval
                (covDeriv connB α₁
                  (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))))
                β₁ x)) ∧
      IsContravariantEinstein hBF gF connF lamTilde ∧
      (∀ x : B, lamTilde = (1 / (f x ^ 4)) *
        (lam * f x ^ 2 +
          ((Module.finrank ℝ EF : ℝ) + 1) *
            gB.normSq
              (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) x +
          f x * contravariantLaplacian hBB gB connB f x))) :
    IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn lam := by
  let JBdf := fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))
  rcases h with ⟨lamTilde, ha, hb, hc⟩
  intro p u v
  obtain ⟨α₁, α₂, hu⟩ := exists_liftFormB_add_liftFormF_at p u
  obtain ⟨β₁, β₂, hv⟩ := exists_liftFormB_add_liftFormF_at p v
  rw [← hu, ← hv, warped_ricciTensor_liftForm_add hlcB hlcF hlc,
    warpedCometric_eval_liftForm_add,
    warped_ricciTensor_a hlcB hlcF hlc α₁ β₁ p,
    warped_ricciTensor_c hlcB hlcF hlc α₂ β₂ p,
    ha α₁ β₁ p.1,
    hb p.2 (SmoothForm.degreeOneEquiv α₂ p.2) (SmoothForm.degreeOneEquiv β₂ p.2),
    ← CotangentNondegenerateMetric.eval_apply, hc p.1]
  have hfx : f p.1 ≠ 0 := hf₀ p.1
  dsimp [JBdf]
  field_simp [hfx]
  ring

/-- **Theorem 4.1**: a contravariant warped product space `(B ×_f F, g^f, Π)` with `dim F > 0` is
Einstein with `Ric = lam * g^f` if and only if there exists `lamTilde : ℝ` such that:
- `(a)` `Ric_B = lam * g_B + (s₂ / f^2) * [2 A - f H_{Π_B}^f]`,
- `(b)` `(F, g_F, Π_F)` is Einstein with `Ric_F = lamTilde * g_F`,
- `(c)` `lamTilde = (1 / f^4) * [lam * f^2 + (s₂ + 1) * ‖J_B df‖_B^2 + f * Δ^{D^B}(f)]`. -/
theorem contravariantEinstein_warped_iff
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
    [Nonempty B] [Nonempty F] (hdimF : 0 < Module.finrank ℝ EF) (lam : ℝ) :
    IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
        (warpedCometric gB f hf₀ gF) conn lam ↔
      ∃ lamTilde : ℝ,
        (∀ (α₁ β₁ : SmoothForm IB B ℝ 1) (x : B),
          ricciTensor hBB gB connB x (SmoothForm.degreeOneEquiv α₁ x)
              (SmoothForm.degreeOneEquiv β₁ x) =
            lam * gB.eval α₁ β₁ x +
              (Module.finrank ℝ EF : ℝ) / (f x ^ 2) *
                ((2 : ℝ) *
                  gB.eval
                    (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)))
                    α₁ x *
                  gB.eval
                    (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)))
                    β₁ x +
                f x * gB.eval
                  (covDeriv connB α₁
                    (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))))
                  β₁ x)) ∧
        IsContravariantEinstein hBF gF connF lamTilde ∧
        (∀ x : B, lamTilde = (1 / (f x ^ 4)) *
          (lam * f x ^ 2 +
            ((Module.finrank ℝ EF : ℝ) + 1) *
              gB.normSq
                (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) x +
            f x * contravariantLaplacian hBB gB connB f x)) :=
  ⟨contravariantEinstein_warped_mp hlcB hlcF hlc hdimF lam,
   contravariantEinstein_warped_mpr hlcB hlcF hlc lam⟩

/-- **Theorem 4.3**: when `f` is a Casimir function on `B` and `dim F > 0`, the pseudo-Riemannian
Poisson warped product `(B ×_f F, g^f, Π)` is Einstein with `Ric = lam * g^f` if and only if
`B` is Einstein with `Ric_B = lam * g_B` and `F` is Einstein with `Ric_F = lamTilde * g_F`
where `lamTilde = lam / f^2`. -/
theorem einsteinPoisson_warped_iff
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
    (hcas : IsCasimir hBB f) [Nonempty B] [Nonempty F] (hdimF : 0 < Module.finrank ℝ EF)
    (lam : ℝ) :
    IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
        (warpedCometric gB f hf₀ gF) conn lam ↔
      IsContravariantEinstein hBB gB connB lam ∧
        ∃ lamTilde : ℝ,
          IsContravariantEinstein hBF gF connF lamTilde ∧
            ∀ x : B, lamTilde = lam / (f x ^ 2) := by
  have hJ0 : fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f)) = 0 :=
    (isCasimir_iff_fieldEndomorphismForm_mextDeriv_eq_zero hBB gB f).mp hcas
  have hlap : ∀ x : B, contravariantLaplacian hBB gB connB f x = 0 :=
    fun x ↦ hcas.contravariantLaplacian_eq_zero gB connB x
  have hnorm0 : ∀ x : B,
      gB.normSq
        (fieldEndomorphismForm hBB gB (mextDerivₗ IB 0 (SmoothForm.ofFunction f))) x = 0 := by
    intro x
    rw [hJ0, CotangentNondegenerateMetric.normSq_apply]
    simp
  rw [contravariantEinstein_warped_iff hlcB hlcF hlc hdimF lam,
    isContravariantEinstein_iff_smoothForm]
  constructor
  · rintro ⟨lamTilde, ha, hb, hc⟩
    refine ⟨fun α₁ β₁ x ↦ ?_, lamTilde, hb, fun x ↦ ?_⟩
    · have hax := ha α₁ β₁ x
      rw [hJ0, covDeriv_zero_right] at hax
      simpa [CotangentNondegenerateMetric.eval_apply] using hax
    · have hcx := hc x
      rw [hnorm0 x, hlap x] at hcx
      simp only [add_zero, mul_zero] at hcx
      have hfx : f x ≠ 0 := hf₀ x
      rw [hcx]
      field_simp [hfx]
  · rintro ⟨hB_ein, lamTilde, hb, hc⟩
    refine ⟨lamTilde, fun α₁ β₁ x ↦ ?_, hb, fun x ↦ ?_⟩
    · rw [hJ0, covDeriv_zero_right]
      simpa [CotangentNondegenerateMetric.eval_apply] using hB_ein α₁ β₁ x
    · rw [hnorm0 x, hlap x, hc x]
      simp only [add_zero, mul_zero]
      have hfx : f x ≠ 0 := hf₀ x
      field_simp [hfx]

/-- **Ricci-flat case of Theorem 4.3 (`lam = 0`)**: a pseudo-Riemannian Poisson warped product
`(B ×_f F, g^f, Π)` with Casimir warping function `f` and `dim F > 0` is Ricci-flat (`Ric = 0`)
if and only if `(B, g_B, Π_B)` and `(F, g_F, Π_F)` are both Ricci-flat. -/
theorem ricciFlat_warped_iff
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
    (hcas : IsCasimir hBB f) [Nonempty B] [Nonempty F] (hdimF : 0 < Module.finrank ℝ EF) :
    IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
        (warpedCometric gB f hf₀ gF) conn 0 ↔
      IsContravariantEinstein hBB gB connB 0 ∧
        IsContravariantEinstein hBF gF connF 0 := by
  rw [einsteinPoisson_warped_iff hlcB hlcF hlc hcas hdimF 0]
  constructor
  · rintro ⟨hB0, lamTilde, hF0, hc⟩
    obtain ⟨x₀⟩ := ‹Nonempty B›
    have hlt0 : lamTilde = 0 := by simpa using hc x₀
    exact ⟨hB0, by rwa [hlt0] at hF0⟩
  · rintro ⟨hB0, hF0⟩
    exact ⟨hB0, 0, hF0, fun _ ↦ by simp⟩

/-- **Equation `(4.8)` (tensor form)**: for an Einstein Poisson warped product `(B ×_f F, g^f, Π)`
with Casimir `f` and `dim F > 0`,
`Ric_B = (1 / 2) [S_B + s₂ f^2 lamTilde - (s₁ + s₂ - 2) lam] g_B`. -/
theorem einsteinPoisson_warped_trace_eq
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
    (hcas : IsCasimir hBB f) [Nonempty B] [Nonempty F] (hdimF : 0 < Module.finrank ℝ EF)
    {lam lamTilde : ℝ}
    (he : IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn lam)
    (heF : IsContravariantEinstein hBF gF connF lamTilde)
    (x : B) (u v : TangentSpace IB x →L[ℝ] ℝ) :
    ricciTensor hBB gB connB x u v =
      (1 / 2 : ℝ) *
        (scalarCurvature hBB gB connB x +
          (Module.finrank ℝ EF : ℝ) * f x ^ 2 * lamTilde -
          ((Module.finrank ℝ EB : ℝ) + (Module.finrank ℝ EF : ℝ) - 2) * lam) *
        gB x u v := by
  obtain ⟨hB_ein, lamTilde', hF_ein', hc⟩ :=
    (einsteinPoisson_warped_iff hlcB hlcF hlc hcas hdimF lam).mp he
  obtain ⟨y₀⟩ := ‹Nonempty F›
  obtain ⟨u₂, hu₂⟩ := exists_anisotropic_of_finrank_pos gF hdimF y₀
  have hlt : lamTilde' = lamTilde := by
    have h1 := hF_ein' y₀ u₂ u₂
    have h2 := heF y₀ u₂ u₂
    have hsub : (lamTilde' - lamTilde) * gF y₀ u₂ u₂ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hu₂)
  have hflam : f x ^ 2 * lamTilde = lam := by
    rw [← hlt, hc x]
    field_simp [hf₀ x]
  rw [hB_ein x u v, hB_ein.scalarCurvature_eq x, ← hflam]
  ring

/-- **Equation `(4.8)` (scalar trace form)**: taking the `g_B`-trace of
`einsteinPoisson_warped_trace_eq` gives
`S_B(x) = (s₁ / 2) [S_B(x) + s₂ f(x)^2 lamTilde - (s₁ + s₂ - 2) lam]`. -/
theorem einsteinPoisson_warped_scalar_eq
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
    (hcas : IsCasimir hBB f) [Nonempty B] [Nonempty F] (hdimF : 0 < Module.finrank ℝ EF)
    {lam lamTilde : ℝ}
    (he : IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn lam)
    (heF : IsContravariantEinstein hBF gF connF lamTilde)
    (x : B) :
    scalarCurvature hBB gB connB x =
      ((Module.finrank ℝ EB : ℝ) / 2) *
        (scalarCurvature hBB gB connB x +
          (Module.finrank ℝ EF : ℝ) * f x ^ 2 * lamTilde -
          ((Module.finrank ℝ EB : ℝ) + (Module.finrank ℝ EF : ℝ) - 2) * lam) := by
  have hbilin : ricciTensor hBB gB connB x =
      ((1 / 2 : ℝ) *
        (scalarCurvature hBB gB connB x +
          (Module.finrank ℝ EF : ℝ) * f x ^ 2 * lamTilde -
          ((Module.finrank ℝ EB : ℝ) + (Module.finrank ℝ EF : ℝ) - 2) * lam)) •
        (gB x).toBilinForm := by
    ext u v
    exact einsteinPoisson_warped_trace_eq hlcB hlcF hlc hcas hdimF he heF x u v
  have htr := congrArg (gB.metricTrace x) hbilin
  rw [← scalarCurvature_apply, gB.metricTrace_smul, gB.metricTrace_self] at htr
  linarith

end WarpedEinstein

section OneDimBase

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [BoundarylessManifold IB B]

/-- On a 1-dimensional Poisson manifold (`finrank ℝ EB = 1`), any two covectors at `x` are linearly
dependent, so the contravariant curvature tensor vanishes identically. -/
theorem oneDim_curvatureAt_eq_zero
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (connB : ContravariantConnection hBB)
    (hdim1 : Module.finrank ℝ EB = 1) (x : B)
    (u v w : TangentSpace IB x →L[ℝ] ℝ) :
    curvatureAt hBB connB x u v w = 0 := by
  have hfin : Module.finrank ℝ (TangentSpace IB x →L[ℝ] ℝ) = 1 := by
    rw [finrank_cotangentSpace x, hdim1]
  by_cases hv : v = 0
  · have h0 : (0 : TangentSpace IB x →L[ℝ] ℝ) =
        (0 : ℝ) • (0 : TangentSpace IB x →L[ℝ] ℝ) := (zero_smul ℝ _).symm
    rw [hv]
    nth_rw 1 [h0]
    rw [curvatureAt_smul_right, zero_smul]
  · have hspan : Submodule.span ℝ ({v} : Set (TangentSpace IB x →L[ℝ] ℝ)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_singleton hv).trans hfin.symm)
    have hu : u ∈ Submodule.span ℝ ({v} : Set (TangentSpace IB x →L[ℝ] ℝ)) := by
      rw [hspan]; trivial
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [curvatureAt_smul_left, curvatureAt_self, smul_zero]

/-- On a 1-dimensional Poisson manifold (`finrank ℝ EB = 1`), the contravariant Ricci tensor
vanishes identically. -/
theorem oneDim_ricciTensor_eq_zero
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (gB : CotangentNondegenerateMetric IB B)
    (connB : ContravariantConnection hBB) (hdim1 : Module.finrank ℝ EB = 1)
    (x : B) (u v : TangentSpace IB x →L[ℝ] ℝ) :
    ricciTensor hBB gB connB x u v = 0 := by
  have hint : ricciIntegrand hBB gB connB x u v = 0 := by
    ext w₁ w₂
    simp [ricciIntegrand_apply, oneDim_curvatureAt_eq_zero hBB connB hdim1 x u w₁ w₂]
  rw [ricciTensor_apply, hint, gB.metricTrace_zero]

/-- On a 1-dimensional Poisson manifold (`finrank ℝ EB = 1`), the scalar curvature vanishes
identically. -/
theorem oneDim_scalarCurvature_eq_zero
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    (hBB : BB.IsPoissonBracket) (gB : CotangentNondegenerateMetric IB B)
    (connB : ContravariantConnection hBB) (hdim1 : Module.finrank ℝ EB = 1) (x : B) :
    scalarCurvature hBB gB connB x = 0 := by
  have hbilin : ricciTensor hBB gB connB x = 0 := by
    ext u v
    exact oneDim_ricciTensor_eq_zero hBB gB connB hdim1 x u v
  rw [scalarCurvature_apply, hbilin, gB.metricTrace_zero]

end OneDimBase

section DimensionalClassification

variable {EB HB B EF HF F : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [BoundarylessManifold IB B]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [T2Space F] [BoundarylessManifold IF F]

/-- **1-dimensional base rigidity**: when `dim B = 1`, `dim F > 0`, and `f` is a Casimir function
on `B`, any Einstein Poisson warped product `(B ×_f F, g^f, Π)` must have `lam = 0` and
`lamTilde = 0` (both `B ×_f F` and `F` are Ricci-flat). -/
theorem oneDim_einsteinPoisson_warped_lambda_eq_zero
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
    (hcas : IsCasimir hBB f) [Nonempty B] [Nonempty F]
    (hdim1 : Module.finrank ℝ EB = 1) (hdimF : 0 < Module.finrank ℝ EF)
    {lam lamTilde : ℝ}
    (he : IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn lam)
    (heF : IsContravariantEinstein hBF gF connF lamTilde) :
    lam = 0 ∧ lamTilde = 0 := by
  obtain ⟨hB_ein, lamTilde', hF_ein', hc⟩ :=
    (einsteinPoisson_warped_iff hlcB hlcF hlc hcas hdimF lam).mp he
  obtain ⟨x₀⟩ := ‹Nonempty B›
  obtain ⟨y₀⟩ := ‹Nonempty F›
  obtain ⟨u₁, hu₁⟩ := exists_anisotropic_of_finrank_pos gB (by omega) x₀
  have hlam0 : lam = 0 := by
    have h1 := hB_ein x₀ u₁ u₁
    rw [oneDim_ricciTensor_eq_zero hBB gB connB hdim1 x₀ u₁ u₁] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hu₁
  obtain ⟨u₂, hu₂⟩ := exists_anisotropic_of_finrank_pos gF hdimF y₀
  have hlt0 : lamTilde = 0 := by
    have hlt' : lamTilde' = 0 := by
      rw [hc x₀, hlam0, zero_div]
    rw [hlt'] at hF_ein'
    have h2 := hF_ein' y₀ u₂ u₂
    have h3 := heF y₀ u₂ u₂
    have hsub : lamTilde * gF y₀ u₂ u₂ = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_right hu₂
  exact ⟨hlam0, hlt0⟩

/-- **Example 4.5** (Generalized Robertson–Walker spacetimes): on `I ×_f F` where `dim I = 1`,
`g_I(dt, dt) = -1`, `dim F > 0`, and `f` is a Casimir function on `I`, `I ×_f F` is Einstein
with constant `lam` if and only if `lam = 0` and `I` and `F` are both Ricci-flat. -/
theorem grw_ricciFlat_iff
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
    (hcas : IsCasimir hBB f) [Nonempty B] [Nonempty F]
    (hdim1 : Module.finrank ℝ EB = 1) (hdimF : 0 < Module.finrank ℝ EF)
    (x₀ : B) (dt : TangentSpace IB x₀ →L[ℝ] ℝ) (hdt : gB x₀ dt dt = -1)
    (lam : ℝ) :
    IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
        (warpedCometric gB f hf₀ gF) conn lam ↔
      lam = 0 ∧
        IsContravariantEinstein hBB gB connB 0 ∧
        IsContravariantEinstein hBF gF connF 0 := by
  constructor
  · intro he
    obtain ⟨hB_ein, _, _, _⟩ :=
      (einsteinPoisson_warped_iff hlcB hlcF hlc hcas hdimF lam).mp he
    have h1 := hB_ein x₀ dt dt
    rw [oneDim_ricciTensor_eq_zero hBB gB connB hdim1 x₀ dt dt, hdt] at h1
    have hlam0 : lam = 0 := by linarith
    subst hlam0
    exact ⟨rfl, (ricciFlat_warped_iff hlcB hlcF hlc hcas hdimF).mp he⟩
  · rintro ⟨rfl, hB0, hF0⟩
    exact (ricciFlat_warped_iff hlcB hlcF hlc hcas hdimF).mpr ⟨hB0, hF0⟩

/-- **Theorem 4.6 `(a)`–`(b)` (`dim B = 1`, `lamTilde > 0`)**: when `dim B = 1`, `dim F > 0`, `f` is
Casimir, and `lamTilde > 0`, no Einstein Poisson warped product `(B ×_f F, g^f, Π)` exists with
either `lam > 0` or `lam < 0` (in particular, `(a)` holds vacuously because `lam = 0` is forced in
1D). -/
theorem einsteinPoisson_warped_oneDim_pos_nonexistence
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
    (hcas : IsCasimir hBB f) [Nonempty B] [Nonempty F]
    (hdim1 : Module.finrank ℝ EB = 1) (hdimF : 0 < Module.finrank ℝ EF)
    {lam lamTilde : ℝ} (hlt : 0 < lamTilde)
    (he : IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn lam)
    (heF : IsContravariantEinstein hBF gF connF lamTilde) :
    False := by
  obtain ⟨_, hlt0⟩ :=
    oneDim_einsteinPoisson_warped_lambda_eq_zero hlcB hlcF hlc hcas hdim1 hdimF he heF
  linarith

/-- **Theorem 4.7 `(a)`–`(b)` (`dim B = 1`, `lamTilde < 0`)**: when `dim B = 1`, `dim F > 0`, `f` is
Casimir, and `lamTilde < 0`, no Einstein Poisson warped product `(B ×_f F, g^f, Π)` exists with
either `lam > 0` or `lam < 0` (in particular, `(b)` holds vacuously because `lam = 0` is forced in
1D). -/
theorem einsteinPoisson_warped_oneDim_neg_nonexistence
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
    (hcas : IsCasimir hBB f) [Nonempty B] [Nonempty F]
    (hdim1 : Module.finrank ℝ EB = 1) (hdimF : 0 < Module.finrank ℝ EF)
    {lam lamTilde : ℝ} (hlt : lamTilde < 0)
    (he : IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn lam)
    (heF : IsContravariantEinstein hBF gF connF lamTilde) :
    False := by
  obtain ⟨_, hlt0⟩ :=
    oneDim_einsteinPoisson_warped_lambda_eq_zero hlcB hlcF hlc hcas hdim1 hdimF he heF
  linarith

/-- **Sharp 1-dimensional base characterization**: when `dim B = 1`, `dim F > 0`, and `f` is a
nowhere-vanishing Casimir function on `B`, `(B ×_f F, g^f, Π)` is Einstein with constant `lam`
if and only if `lam = 0` and `(F, g_F, Π_F)` is Ricci-flat (`Ric_F = 0`), without constraining
the profile of `f` beyond being nowhere-vanishing Casimir. -/
theorem einsteinPoisson_warped_oneDim_sharp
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
    (hcas : IsCasimir hBB f) [Nonempty B] [Nonempty F]
    (hdim1 : Module.finrank ℝ EB = 1) (hdimF : 0 < Module.finrank ℝ EF)
    (lam : ℝ) :
    IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
        (warpedCometric gB f hf₀ gF) conn lam ↔
      lam = 0 ∧ IsContravariantEinstein hBF gF connF 0 := by
  have hB0 : IsContravariantEinstein hBB gB connB 0 := by
    intro x u v
    rw [oneDim_ricciTensor_eq_zero hBB gB connB hdim1 x u v, zero_mul]
  constructor
  · intro he
    obtain ⟨hB_ein, lamTilde', hF_ein', hc⟩ :=
      (einsteinPoisson_warped_iff hlcB hlcF hlc hcas hdimF lam).mp he
    obtain ⟨x₀⟩ := ‹Nonempty B›
    obtain ⟨u₁, hu₁⟩ := exists_anisotropic_of_finrank_pos gB (by omega) x₀
    have hlam0 : lam = 0 := by
      have h1 := hB_ein x₀ u₁ u₁
      rw [oneDim_ricciTensor_eq_zero hBB gB connB hdim1 x₀ u₁ u₁] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right hu₁
    have hlt0 : lamTilde' = 0 := by
      rw [hc x₀, hlam0, zero_div]
    exact ⟨hlam0, by rwa [hlt0] at hF_ein'⟩
  · rintro ⟨rfl, hF0⟩
    exact (ricciFlat_warped_iff hlcB hlcF hlc hcas hdimF).mpr ⟨hB0, hF0⟩

/-- **Equation `(4.10)` (`dim B ≥ 2`)**: for an Einstein Poisson warped product `(B ×_f F, g^f, Π)`
with `dim B ≥ 2`, `dim F > 0`, and Casimir `f`, the Einstein constants satisfy
`lamTilde * f(x)^2 = lam` for every `x : B`. -/
theorem einsteinPoisson_warped_dimGe2_eq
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
    (hcas : IsCasimir hBB f) [Nonempty B] [Nonempty F]
    (hdimB : 2 ≤ Module.finrank ℝ EB) (hdimF : 0 < Module.finrank ℝ EF)
    {lam lamTilde : ℝ}
    (he : IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f hf₀ gF) conn lam)
    (heF : IsContravariantEinstein hBF gF connF lamTilde)
    (x : B) :
    lamTilde * f x ^ 2 = lam := by
  have hscal := einsteinPoisson_warped_scalar_eq hlcB hlcF hlc hcas hdimF he heF x
  obtain ⟨hB_ein, _, _, _⟩ :=
    (einsteinPoisson_warped_iff hlcB hlcF hlc hcas hdimF lam).mp he
  rw [hB_ein.scalarCurvature_eq x] at hscal
  have hs₁ : (Module.finrank ℝ EB : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by omega)
  have hs₂ : (Module.finrank ℝ EF : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by omega)
  have hmul : (Module.finrank ℝ EB : ℝ) * (Module.finrank ℝ EF : ℝ) *
      (lamTilde * f x ^ 2 - lam) = 0 := by
    linarith
  have hdiff : lamTilde * f x ^ 2 - lam = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hs₁ hs₂)
  linarith

/-- **Theorem 4.8 `(a)`–`(b)` (`dim B ≥ 2`, `lamTilde > 0`)**: on an Einstein Poisson warped
product `(B ×_f F, g^f, Π)` with `dim B ≥ 2`, `dim F > 0`, Casimir `f > 0`, and `lamTilde > 0`:
- `(a)` if `lam > 0`, then `f(x) = √(lam / lamTilde)` for all `x : B`;
- `(b)` if `lam < 0`, no such warping function exists. -/
theorem einsteinPoisson_warped_dimGe2_pos
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} (hf_pos : ∀ x, 0 < f x)
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f (fun x ↦ (hf_pos x).ne') gF) conn)
    (hcas : IsCasimir hBB f) [Nonempty B] [Nonempty F]
    (hdimB : 2 ≤ Module.finrank ℝ EB) (hdimF : 0 < Module.finrank ℝ EF)
    {lam lamTilde : ℝ} (hlt : 0 < lamTilde)
    (he : IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f (fun x ↦ (hf_pos x).ne') gF) conn lam)
    (heF : IsContravariantEinstein hBF gF connF lamTilde) :
    (0 < lam → ∀ x : B, f x = Real.sqrt (lam / lamTilde)) ∧
      (lam < 0 → False) := by
  have heq := einsteinPoisson_warped_dimGe2_eq hlcB hlcF hlc hcas hdimB hdimF he heF
  refine ⟨fun _ x ↦ ?_, fun hlam ↦ ?_⟩
  · have hsq : lam / lamTilde = f x ^ 2 := by
      rw [div_eq_iff hlt.ne']
      linarith [heq x]
    rw [hsq, Real.sqrt_sq (hf_pos x).le]
  · obtain ⟨x₀⟩ := ‹Nonempty B›
    have hpos : 0 < lamTilde * f x₀ ^ 2 := mul_pos hlt (sq_pos_of_pos (hf_pos x₀))
    linarith [heq x₀]

/-- **Theorem 4.9 `(a)`–`(b)` (`dim B ≥ 2`, `lamTilde < 0`)**: on an Einstein Poisson warped
product `(B ×_f F, g^f, Π)` with `dim B ≥ 2`, `dim F > 0`, Casimir `f > 0`, and `lamTilde < 0`:
- `(a)` if `lam > 0`, no such warping function exists;
- `(b)` if `lam < 0`, then `f(x) = √(lam / lamTilde)` for all `x : B`. -/
theorem einsteinPoisson_warped_dimGe2_neg
    {BB : C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯ →ₗ[ℝ] C^∞⟮IB, B; ℝ⟯}
    {BF : C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯ →ₗ[ℝ] C^∞⟮IF, F; ℝ⟯}
    {hBB : BB.IsPoissonBracket} {hBF : BF.IsPoissonBracket}
    {gB : CotangentNondegenerateMetric IB B} {f : C^∞⟮IB, B; ℝ⟯} (hf_pos : ∀ x, 0 < f x)
    {gF : CotangentNondegenerateMetric IF F}
    {connB : ContravariantConnection hBB} {connF : ContravariantConnection hBF}
    {conn : ContravariantConnection (isPoissonBracket_prodPoissonBracket hBB hBF)}
    (hlcB : IsLeviCivita hBB gB connB) (hlcF : IsLeviCivita hBF gF connF)
    (hlc : IsLeviCivita (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f (fun x ↦ (hf_pos x).ne') gF) conn)
    (hcas : IsCasimir hBB f) [Nonempty B] [Nonempty F]
    (hdimB : 2 ≤ Module.finrank ℝ EB) (hdimF : 0 < Module.finrank ℝ EF)
    {lam lamTilde : ℝ} (hlt : lamTilde < 0)
    (he : IsContravariantEinstein (isPoissonBracket_prodPoissonBracket hBB hBF)
      (warpedCometric gB f (fun x ↦ (hf_pos x).ne') gF) conn lam)
    (heF : IsContravariantEinstein hBF gF connF lamTilde) :
    (0 < lam → False) ∧
      (lam < 0 → ∀ x : B, f x = Real.sqrt (lam / lamTilde)) := by
  have heq := einsteinPoisson_warped_dimGe2_eq hlcB hlcF hlc hcas hdimB hdimF he heF
  refine ⟨fun hlam ↦ ?_, fun _ x ↦ ?_⟩
  · obtain ⟨x₀⟩ := ‹Nonempty B›
    have hneg : lamTilde * f x₀ ^ 2 < 0 := mul_neg_of_neg_of_pos hlt (sq_pos_of_pos (hf_pos x₀))
    linarith [heq x₀]
  · have hsq : lam / lamTilde = f x ^ 2 := by
      rw [div_eq_iff hlt.ne]
      linarith [heq x]
    rw [hsq, Real.sqrt_sq (hf_pos x).le]

end DimensionalClassification

end Papers.arxiv_2201_13134

end
