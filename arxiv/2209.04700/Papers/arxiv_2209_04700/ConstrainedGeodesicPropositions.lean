module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Quadratic first integrals of constrained autonomous conservative dynamical systems with
   fixed energy", arXiv:2209.04700 (v1), https://arxiv.org/abs/2209.04700, DOI:
   https://doi.org/10.3390/sym14091870. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.ConformalKillingTensor
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2209_04700.ConstrainedGeodesics
public import Papers.arxiv_2209_04700.ConstrainedQFIDecomposition
public import Papers.arxiv_2209_04700.ConstrainedQFIExponential
public import Papers.arxiv_2209_04700.Defs
public import Papers.arxiv_2209_04700.OffDiagConformalMetric
public import Papers.arxiv_2209_04700.OffDiagConstantCurvature

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Completeness, Independence, and Non-KT Witnesses for Constrained Geodesic QFIs

Completeness wrappers, linear independence on the constrained velocity shells, and concrete proper
conformal Killing tensor (non-Killing-tensor) witnesses for Propositions 3 and 4 of Mitsopoulos and
Tsamparlis (2022), `arXiv:2209.04700v1` (`Symmetry` 14(9), 1870), under standard Lean axioms.

## Main declarations
- `isLocallyConstant_nullGeodesicQfiTwo`, `proposition3_polynomial_completeness`,
  `proposition3_exponential_completeness`, `proposition3_mixed_polyC_expL_completeness`,
  `proposition3_mixed_expC_polyL_completeness`: completeness of Proposition 3 (`E₀ = 0`) across
  all polynomial, exponential, and mixed ansätze.
- `proposition4_polynomial_completeness`, `proposition4_exponential_completeness`,
  `proposition4_mixed_polyC_expL_completeness`, `proposition4_mixed_expC_polyL_completeness`:
  completeness of Proposition 4 (`E₀ ≠ 0`) across all polynomial, exponential, and mixed ansätze.
- `linearIndependent_nullGeodesicQfi`, `geodesicQfiTypeOne_neg_neg`, `geodesicQfiTypeTwo_neg_neg`,
  `linearIndependent_nonNullGeodesicQfi`: linear independence (`LinearIndependent ℝ`) of the
  Proposition 3 and Proposition 4 QFI families on their constrained shells.
- `minkBeta`, `minkPropOneForm`, `symmCovDerivOneForm_minkPropOneForm`,
  `nullGeodesic_properCKT_linearIndependent_witness`, `nonNullTypeOne_properCKT_degTwo_witness`,
  `nonNullTypeTwo_properCKT_degOne_witness`, `Upos`, `expTestOneForm`,
  `symmCovDerivOneForm_expTestOneForm`,
  `nonNullExponential_properCKT_and_linearIndependent_witness`: concrete 4D Minkowski and 2D
  constant-curvature proper-CKT and simultaneous linear-independence witnesses.

## Source correspondence
`main.tex` (`arXiv:2209.04700v1`, Section 5
):  (lines 552--568, --
) and  (lines 574--607, --
).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set TauCeti.Manifold
open TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

/-! ### 1. Proposition 3 (`pro.E.zero`,
  `eq.congeo7`--`eq.congeo9`) Completeness Wrappers (`E₀ = 0`) -/

section PropositionThreeCompleteness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem isLocallyConstant_mvfderiv_zero {G : M → ℝ} (hG : IsLocallyConstant G) :
    mvfderiv I G = 0 := by
  funext x
  have hev : G =ᶠ[𝓝 x] fun _ ↦ G x := (IsLocallyConstant.iff_eventually_eq G).mp hG x
  rw [hev.mvfderiv_eq, mvfderiv_const]; rfl

/-- A locally constant function `G : M → ℝ` is smooth, has vanishing differential and Hessian CKT,
and satisfies `nullGeodesicQfiTwo g G t x v = G x`. -/
theorem isLocallyConstant_nullGeodesicQfiTwo {G : M → ℝ} (hG : IsLocallyConstant G) :
    ContMDiff I 𝓘(ℝ) ∞ G ∧
      mvfderiv I G = 0 ∧
      g.IsConformalKillingTensor2 (g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y)) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), nullGeodesicQfiTwo g G t x v = G x := by
  have hG_smooth : ContMDiff I 𝓘(ℝ) ∞ G := hG.contMDiff
  have hdG : mvfderiv I G = 0 := isLocallyConstant_mvfderiv_zero hG
  have hsymm : g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y) = 0 := by
    funext x
    rw [show (fun y ↦ mvfderiv I G y) = 0 from hdG, g.symmCovDerivOneForm_zero x]; rfl
  refine ⟨hG_smooth, hdG, ?_, fun t x v ↦ ?_⟩
  · rw [hsymm]
    exact ⟨0, g.isConformalKillingTensor2With_zero⟩
  · rw [nullGeodesicQfiTwo_eq_symmCovDerivOneForm hG_smooth, hsymm, hdG]
    simp

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo7`--`eq.congeo9`) Polynomial Completeness**:
every finite-degree polynomial `IsDirectQFISolution` at `V = 0`, `E₀ = 0` decomposes on the null
shell `g(v, v) = 0` into `I₁ + I₂ + I₃` (`nullGeodesicQfiOne`, `nullGeodesicQfiTwo`,
`nullGeodesicQfiThree`) with `C₀`, `G_{;ab}`, and `L_{(0)(a;b)}` second-order CKTs. -/
theorem proposition3_polynomial_completeness (m₁ m₂ : ℕ)
    {C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g (0 : M → ℝ) 0 (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L)
      K₀ ψ X) (hn : 0 < Module.finrank ℝ E) :
    ∃ (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ)
      (L₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ),
      g.IsConformalKillingTensor2 C₀ ∧
      ContMDiff I 𝓘(ℝ) ∞ G ∧
      g.IsConformalKillingTensor2 (g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y)) ∧
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L₀ x)) ∧
      g.IsConformalKillingTensor2 (g.symmCovDerivOneForm L₀) ∧
      IsConstrainedQFI g (0 : M → ℝ) 0 (fun _ ↦ nullGeodesicQfiOne (I := I) C₀) ∧
      IsConstrainedQFI g (0 : M → ℝ) 0 (nullGeodesicQfiTwo g G) ∧
      IsConstrainedQFI g (0 : M → ℝ) 0 (nullGeodesicQfiThree g L₀) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), g x v v = 0 →
        evalQuadraticForm (I := I) (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ t x v =
          nullGeodesicQfiOne (I := I) C₀ x v + nullGeodesicQfiTwo g G t x v +
            nullGeodesicQfiThree g L₀ t x v := by
  obtain ⟨ℓ₁, ℓ₂, C₀, _, L₁, _, G, L₂, _, hG1, hG2, _, _, heq⟩ :=
    theorem2_polynomial_completeness m₁ m₂ h hn
  obtain ⟨hC₀, hcktG, _, hcol1⟩ := hG1.collapse_zero
  obtain ⟨hcktL₀, _, hcol2⟩ := hG2.collapse_zero
  refine ⟨C₀, G, L₂ 0, hC₀, hG1.smoothG, hcktG, hG2.smoothL 0, hcktL₀,
    isConstrainedQFI_nullGeodesicQfiOne hC₀,
    isConstrainedQFI_nullGeodesicQfiTwo hG1.smoothG hcktG,
    isConstrainedQFI_nullGeodesicQfiThree (hG2.smoothL 0) hcktL₀, fun t x v hgv ↦ ?_⟩
  have he := heq t x v (by simpa using hgv)
  rw [hcol1, hcol2] at he
  exact he

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo7`--`eq.congeo9`) Exponential Completeness**:
for `λ, μ ≠ 0`, every exponential `IsDirectQFISolution` at `V = 0`, `E₀ = 0` collapses on the null
shell to the locally constant residual `G = expResidualG g 0 0 μ C L K₀` in `nullGeodesicQfiTwo`. -/
theorem proposition3_exponential_completeness {lam mu : ℝ}
    {C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g (0 : M → ℝ) 0 (expK₂ (I := I) lam C) (expK₁ (I := I) mu L)
      K₀ ψ X) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 0 < Module.finrank ℝ E) :
    let G : M → ℝ := expResidualG g (0 : M → ℝ) 0 mu C L K₀
    IsLocallyConstant G ∧
      ContMDiff I 𝓘(ℝ) ∞ G ∧
      g.IsConformalKillingTensor2 (g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y)) ∧
      IsConstrainedQFI g (0 : M → ℝ) 0 (nullGeodesicQfiTwo g G) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), g x v v = 0 →
        evalQuadraticForm (I := I) (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ t x v =
          nullGeodesicQfiTwo g G t x v := by
  intro G
  obtain ⟨_, hG_loc, hGE, _, heq⟩ := theorem2_exponential_completeness h hlam hmu hn
  obtain ⟨_, hexp0⟩ := hGE.collapse_zero
  obtain ⟨hG_sm, _, hG_ckt, hqfi2⟩ := isLocallyConstant_nullGeodesicQfiTwo (g := g) hG_loc
  refine ⟨hG_loc, hG_sm, hG_ckt, isConstrainedQFI_nullGeodesicQfiTwo hG_sm hG_ckt,
    fun t x v hgv ↦ ?_⟩
  have he := heq t x v (by simpa using hgv)
  rw [hexp0] at he
  simp only [Pi.zero_apply, mul_zero, zero_add] at he
  rw [he, hqfi2 t x v]

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo7`--`eq.congeo9`) Mixed Polynomial-Exponential
Completeness**: for `m₁` finite and `K₁ = expK₁ μ L` (`μ ≠ 0`) at `V = 0`, `E₀ = 0`, the system
reduces on the null shell to `nullGeodesicQfiOne (C 0) + nullGeodesicQfiTwo g G` with locally
constant `G`. -/
theorem proposition3_mixed_polyC_expL_completeness {mu : ℝ} {m₁ : ℕ}
    {C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g (0 : M → ℝ) 0 (polyK₂ (I := I) m₁ C) (expK₁ (I := I) mu L)
      K₀ ψ X) (hmu : mu ≠ 0) (hn : 0 < Module.finrank ℝ E) :
    let G : M → ℝ := expResidualG g (0 : M → ℝ) 0 mu 0 L K₀
    g.IsConformalKillingTensor2 (C 0) ∧
      IsLocallyConstant G ∧
      ContMDiff I 𝓘(ℝ) ∞ G ∧
      g.IsConformalKillingTensor2 (g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y)) ∧
      IsConstrainedQFI g (0 : M → ℝ) 0 (fun _ ↦ nullGeodesicQfiOne (I := I) (C 0)) ∧
      IsConstrainedQFI g (0 : M → ℝ) 0 (nullGeodesicQfiTwo g G) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), g x v v = 0 →
        evalQuadraticForm (I := I) (polyK₂ (I := I) m₁ C) (expK₁ (I := I) mu L) K₀ t x v =
          nullGeodesicQfiOne (I := I) (C 0) x v + nullGeodesicQfiTwo g G t x v := by
  intro G
  obtain ⟨hG1, hGE, _, _, heq⟩ := theorem2_mixed_polyC_expL_completeness h hmu hn
  obtain ⟨hC₀, hcktG, _, hcol1⟩ := hG1.collapse_zero
  obtain ⟨_, hexp0⟩ := hGE.collapse_zero
  have hG_loc : IsLocallyConstant G :=
    (hG1.smoothG.mdifferentiable (by simp)).isLocallyConstant_of_mfderiv_eq_zero fun x ↦
      TauCeti.mvfderiv_eq_zero_iff.mp (ContinuousLinearMap.ext fun u ↦ by
        simpa using hG1.cond_G x u)
  refine ⟨hC₀, hG_loc, hG1.smoothG, hcktG, isConstrainedQFI_nullGeodesicQfiOne hC₀,
    isConstrainedQFI_nullGeodesicQfiTwo hG1.smoothG hcktG, fun t x v hgv ↦ ?_⟩
  have he := heq t x v (by simpa using hgv)
  rw [hcol1, hexp0] at he
  change _ = nullGeodesicQfiOne (I := I) (C 0) x v + nullGeodesicQfiTwo g G t x v +
    (1 / mu) * 0 at he
  linarith

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo7`--`eq.congeo9`) Mixed Exponential-Polynomial
Completeness**: for `K₂ = expK₂ λ C` (`λ ≠ 0`) and `m₂` finite at `V = 0`, `E₀ = 0`, the system
decomposes on the null shell into `I₁ + I₂ + I₃`. -/
theorem proposition3_mixed_expC_polyL_completeness {lam : ℝ} {m₂ : ℕ}
    {C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g (0 : M → ℝ) 0 (expK₂ (I := I) lam C) (polyK₁ (I := I) m₂ L)
      K₀ ψ X) (hlam : lam ≠ 0) (hn : 0 < Module.finrank ℝ E) :
    ∃ (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ)
      (L₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ),
      g.IsConformalKillingTensor2 C₀ ∧
      ContMDiff I 𝓘(ℝ) ∞ G ∧
      g.IsConformalKillingTensor2 (g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y)) ∧
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (L₀ x)) ∧
      g.IsConformalKillingTensor2 (g.symmCovDerivOneForm L₀) ∧
      IsConstrainedQFI g (0 : M → ℝ) 0 (fun _ ↦ nullGeodesicQfiOne (I := I) C₀) ∧
      IsConstrainedQFI g (0 : M → ℝ) 0 (nullGeodesicQfiTwo g G) ∧
      IsConstrainedQFI g (0 : M → ℝ) 0 (nullGeodesicQfiThree g L₀) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), g x v v = 0 →
        evalQuadraticForm (I := I) (expK₂ (I := I) lam C) (polyK₁ (I := I) m₂ L) K₀ t x v =
          nullGeodesicQfiOne (I := I) C₀ x v + nullGeodesicQfiTwo g G t x v +
            nullGeodesicQfiThree g L₀ t x v := by
  obtain ⟨_, _, ℓ₁, ℓ₂, C₀, _, L₁, _, G, L₂, _, hG1, hG2, _, _, heq⟩ :=
    theorem2_mixed_expC_polyL_completeness h hlam hn
  obtain ⟨hC₀, hcktG, _, hcol1⟩ := hG1.collapse_zero
  obtain ⟨hcktL₀, _, hcol2⟩ := hG2.collapse_zero
  refine ⟨C₀, G, L₂ 0, hC₀, hG1.smoothG, hcktG, hG2.smoothL 0, hcktL₀,
    isConstrainedQFI_nullGeodesicQfiOne hC₀,
    isConstrainedQFI_nullGeodesicQfiTwo hG1.smoothG hcktG,
    isConstrainedQFI_nullGeodesicQfiThree (hG2.smoothL 0) hcktL₀, fun t x v hgv ↦ ?_⟩
  have he := heq t x v (by simpa using hgv)
  rw [hcol1, hcol2] at he
  exact he

end PropositionThreeCompleteness

/-! ### 2. Proposition 4 (`pro.E.nonzero`,
  `eq.congeo10.1`--`eq.congeo13`) Completeness Wrappers (`E₀ ≠ 0`) -/

section PropositionFourCompleteness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo10.1`--`eq.congeo12`) Polynomial Completeness**:
for `E₀ ≠ 0`, every finite-degree polynomial `IsDirectQFISolution` at `V = 0` decomposes on
`g(v, v) = 2 E₀` as `geodesicQfiTypeOne + geodesicQfiTypeTwo` satisfying
`IsNonNullTypeOneCondition` and `IsNonNullTypeTwoCondition`. -/
theorem proposition4_polynomial_completeness {E₀ : ℝ} (hE₀ : E₀ ≠ 0) (m₁ m₂ : ℕ)
    {C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g (0 : M → ℝ) E₀ (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L)
      K₀ ψ X) (hn : 0 < Module.finrank ℝ E) :
    ∃ (ℓ₁ ℓ₂ : ℕ)
      (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
      (L₁ : Fin ℓ₁ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ)
      (L₂ : Fin (ℓ₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ),
      IsNonNullTypeOneCondition g E₀ ℓ₁ C₀ X₀ L₁ G ∧
      IsNonNullTypeTwoCondition g E₀ ℓ₂ L₂ ∧
      IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeOne g ℓ₁ C₀ L₁ G) ∧
      IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeTwo g ℓ₂ L₂) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), g x v v = 2 * E₀ →
        evalQuadraticForm (I := I) (polyK₂ (I := I) m₁ C) (polyK₁ (I := I) m₂ L) K₀ t x v =
          geodesicQfiTypeOne g ℓ₁ C₀ L₁ G t x v + geodesicQfiTypeTwo g ℓ₂ L₂ t x v := by
  obtain ⟨ℓ₁, ℓ₂, C₀, X₀, L₁, _, G, L₂, _, hG1, hG2, hq1, hq2, heq⟩ :=
    theorem2_polynomial_completeness m₁ m₂ h hn
  exact ⟨ℓ₁, ℓ₂, C₀, X₀, L₁, G, L₂,
    ((isGeodesicTypeOneCondition_iff_isNonNullTypeOneCondition hE₀).1 hG1).1,
    ((isGeodesicTypeTwoCondition_iff_isNonNullTypeTwoCondition hE₀).1 hG2).1,
    hq1, hq2, heq⟩

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo10.1`--`eq.congeo10.2`, `eq.congeo13`) Exponential
Completeness**: for `E₀ ≠ 0` and `λ, μ ≠ 0`, every exponential `IsDirectQFISolution` at `V = 0`
reduces on `g(v, v) = 2 E₀` (modulo locally constant `G`) to `(1 / μ) geodesicQfiExponential`
satisfying `IsNonNullExponentialCondition`. -/
theorem proposition4_exponential_completeness {E₀ lam mu : ℝ} (hE₀ : E₀ ≠ 0)
    {C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g (0 : M → ℝ) E₀ (expK₂ (I := I) lam C) (expK₁ (I := I) mu L)
      K₀ ψ X) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 0 < Module.finrank ℝ E) :
    IsLocallyConstant (expResidualG g (0 : M → ℝ) E₀ mu C L K₀) ∧
      IsNonNullExponentialCondition g E₀ mu L ∧
      IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiExponential g mu L) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), g x v v = 2 * E₀ →
        evalQuadraticForm (I := I) (expK₂ (I := I) lam C) (expK₁ (I := I) mu L) K₀ t x v =
          (1 / mu) * geodesicQfiExponential g mu L t x v +
            expResidualG g (0 : M → ℝ) E₀ mu C L K₀ x := by
  obtain ⟨_, hG_loc, hGE, hq, heq⟩ := theorem2_exponential_completeness h hlam hmu hn
  exact ⟨hG_loc, ((isGeodesicExponentialCondition_iff_isNonNullExponentialCondition hE₀).1 hGE).1,
    hq, heq⟩

/-- **Proposition 4 (`pro.E.nonzero`) Mixed Polynomial-Exponential Completeness**: for `E₀ ≠ 0`,
`m₁` finite, and `K₁ = expK₁ μ L` (`μ ≠ 0`) at `V = 0`, decomposes on `g(v, v) = 2 E₀` into
`IsNonNullTypeOneCondition` (`ℓ = 0`) and `IsNonNullExponentialCondition`. -/
theorem proposition4_mixed_polyC_expL_completeness {E₀ mu : ℝ} (hE₀ : E₀ ≠ 0) {m₁ : ℕ}
    {C : Fin (m₁ + 1) → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g (0 : M → ℝ) E₀ (polyK₂ (I := I) m₁ C) (expK₁ (I := I) mu L)
      K₀ ψ X) (hmu : mu ≠ 0) (hn : 0 < Module.finrank ℝ E) :
    let G : M → ℝ := expResidualG g (0 : M → ℝ) E₀ mu 0 L K₀
    IsNonNullTypeOneCondition g E₀ 0 (C 0) (g.cktAssociatedOneForm (C 0)) Fin.elim0 G ∧
      IsNonNullExponentialCondition g E₀ mu L ∧
      IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeOne g 0 (C 0) Fin.elim0 G) ∧
      IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiExponential g mu L) ∧
      ∀ (t : ℝ) (x : M) (v : TangentSpace I x), g x v v = 2 * E₀ →
        evalQuadraticForm (I := I) (polyK₂ (I := I) m₁ C) (expK₁ (I := I) mu L) K₀ t x v =
          geodesicQfiTypeOne g 0 (C 0) Fin.elim0 G t x v +
            (1 / mu) * geodesicQfiExponential g mu L t x v := by
  intro G
  obtain ⟨hG1, hGE, hq1, hq2, heq⟩ := theorem2_mixed_polyC_expL_completeness h hmu hn
  exact ⟨((isGeodesicTypeOneCondition_iff_isNonNullTypeOneCondition hE₀).1 hG1).1,
    ((isGeodesicExponentialCondition_iff_isNonNullExponentialCondition hE₀).1 hGE).1,
    hq1, hq2, heq⟩

/-- **Proposition 4 (`pro.E.nonzero`) Mixed Exponential-Polynomial Completeness**: for `E₀ ≠ 0`,
`K₂ = expK₂ λ C` (`λ ≠ 0`), and `m₂` finite at `V = 0`, decomposes on `g(v, v) = 2 E₀` into
`IsNonNullTypeOneCondition` and `IsNonNullTypeTwoCondition`. -/
theorem proposition4_mixed_expC_polyL_completeness {E₀ lam : ℝ} (hE₀ : E₀ ≠ 0) {m₂ : ℕ}
    {C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L : Fin (m₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {K₀ ψ : ℝ → M → ℝ} {X : ℝ → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h : IsDirectQFISolution g (0 : M → ℝ) E₀ (expK₂ (I := I) lam C) (polyK₁ (I := I) m₂ L)
      K₀ ψ X) (hlam : lam ≠ 0) (hn : 0 < Module.finrank ℝ E) :
    let f : M → ℝ := fun x ↦ (1 / (Module.finrank ℝ E : ℝ)) * g.traceBilin C x
    (∀ x, C x = f x • g x) ∧
      g.IsGradientConformalKillingTensor2With f C ∧
      ∃ (ℓ₁ ℓ₂ : ℕ)
        (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (X₀ : (x : M) → TangentSpace I x →L[ℝ] ℝ)
        (L₁ : Fin ℓ₁ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ)
        (L₂ : Fin (ℓ₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ),
        IsNonNullTypeOneCondition g E₀ ℓ₁ C₀ X₀ L₁ G ∧
        IsNonNullTypeTwoCondition g E₀ ℓ₂ L₂ ∧
        IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeOne g ℓ₁ C₀ L₁ G) ∧
        IsConstrainedQFI g (0 : M → ℝ) E₀ (geodesicQfiTypeTwo g ℓ₂ L₂) ∧
        ∀ (t : ℝ) (x : M) (v : TangentSpace I x), g x v v = 2 * E₀ →
          evalQuadraticForm (I := I) (expK₂ (I := I) lam C) (polyK₁ (I := I) m₂ L) K₀ t x v =
            geodesicQfiTypeOne g ℓ₁ C₀ L₁ G t x v + geodesicQfiTypeTwo g ℓ₂ L₂ t x v := by
  intro f
  obtain ⟨hC, hgrad, ℓ₁, ℓ₂, C₀, X₀, L₁, _, G, L₂, _, hG1, hG2, hq1, hq2, heq⟩ :=
    theorem2_mixed_expC_polyL_completeness h hlam hn
  exact ⟨hC, hgrad, ℓ₁, ℓ₂, C₀, X₀, L₁, G, L₂,
    ((isGeodesicTypeOneCondition_iff_isNonNullTypeOneCondition hE₀).1 hG1).1,
    ((isGeodesicTypeTwoCondition_iff_isNonNullTypeTwoCondition hE₀).1 hG2).1,
    hq1, hq2, heq⟩

end PropositionFourCompleteness

/-! ### 3. Independence (`LinearIndependent ℝ`) for Propositions 3 & 4 (`pro.E.zero`,
  `pro.E.nonzero`) -/

section LinearIndependence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo9`) Linear Independence**: whenever each of the three
null-geodesic QFI families is nontrivial on the null shell `g(v, v) = 0` (`C` nonzero at some null
vector, `G` nonzero at some point, and `I₃` nonzero at some `(t, x, v)` with `g(v, v) = 0`), they
are `ℝ`-linearly independent on the null shell. -/
theorem linearIndependent_nullGeodesicQfi
    {C : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {G : M → ℝ} {L : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h₁ : ∃ (x : M) (v : TangentSpace I x), g x v v = 0 ∧ C x v v ≠ 0)
    (h₂ : ∃ x : M, G x ≠ 0)
    (h₃ : ∃ (t : ℝ) (x : M) (v : TangentSpace I x),
      g x v v = 0 ∧ nullGeodesicQfiThree g L t x v ≠ 0) :
    LinearIndependent ℝ
      ![fun p : {p : ℝ × Σ x : M, TangentSpace I x // g p.2.1 p.2.2 p.2.2 = 0} ↦
          nullGeodesicQfiOne (I := I) C p.1.2.1 p.1.2.2,
        fun p ↦ nullGeodesicQfiTwo g G p.1.1 p.1.2.1 p.1.2.2,
        fun p ↦ nullGeodesicQfiThree g L p.1.1 p.1.2.1 p.1.2.2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have heval (t : ℝ) (x : M) (v : TangentSpace I x) (hv : g x v v = 0) :
      c 0 * nullGeodesicQfiOne (I := I) C x v + c 1 * nullGeodesicQfiTwo g G t x v +
        c 2 * nullGeodesicQfiThree g L t x v = 0 := by
    have hp := congrFun hc ⟨(t, ⟨x, v⟩), hv⟩
    simpa only [Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hp
  obtain ⟨x₂, hx₂⟩ := h₂
  have hzero_null : g x₂ (0 : TangentSpace I x₂) (0 : TangentSpace I x₂) = 0 := by simp
  have h_at_zero := heval 0 x₂ 0 hzero_null
  simp only [nullGeodesicQfiOne_apply, nullGeodesicQfiTwo_apply, nullGeodesicQfiThree_apply,
    map_zero, mul_zero, sub_zero, zero_add, add_zero] at h_at_zero
  have hc₁ : c 1 = 0 := (mul_eq_zero.mp h_at_zero).resolve_right hx₂
  obtain ⟨t₃, x₃, v₃, hv₃, hne₃⟩ := h₃
  have hv₃_neg : g x₃ (-v₃) (-v₃) = 0 := by simpa using hv₃
  have hpos := heval t₃ x₃ v₃ hv₃
  have hneg := heval (-t₃) x₃ (-v₃) hv₃_neg
  simp only [hc₁, zero_mul, add_zero] at hpos hneg
  have h1_neg : nullGeodesicQfiOne (I := I) C x₃ (-v₃) =
      nullGeodesicQfiOne (I := I) C x₃ v₃ := by simp
  have h3_neg : nullGeodesicQfiThree g L (-t₃) x₃ (-v₃) =
      -nullGeodesicQfiThree g L t₃ x₃ v₃ := by
    simp only [nullGeodesicQfiThree_apply, map_neg, neg_apply]; ring
  rw [h1_neg, h3_neg] at hneg
  have hc₂_mul : 2 * c 2 * nullGeodesicQfiThree g L t₃ x₃ v₃ = 0 := by linarith
  have hc₂ : c 2 = 0 := by
    have h2c : 2 * c 2 = 0 := (mul_eq_zero.mp hc₂_mul).resolve_right hne₃
    linarith
  obtain ⟨x₁, v₁, hv₁, hne₁⟩ := h₁
  have h_first := heval 0 x₁ v₁ hv₁
  simp only [hc₁, hc₂, zero_mul, add_zero, nullGeodesicQfiOne_apply] at h_first
  have hc₀ : c 0 = 0 := (mul_eq_zero.mp h_first).resolve_right hne₁
  intro i
  fin_cases i
  · exact hc₀
  · exact hc₁
  · exact hc₂

/-- Time-and-velocity parity of `geodesicQfiTypeOne`: `I₁(-t, x, -v) = I₁(t, x, v)`. -/
theorem geodesicQfiTypeOne_neg_neg (ℓ : ℕ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    geodesicQfiTypeOne g ℓ C₀ L G (-t) x (-v) = geodesicQfiTypeOne g ℓ C₀ L G t x v := by
  simp only [geodesicQfiTypeOne_apply, map_neg, neg_apply, neg_neg]
  have hs1 : ∑ k : Fin ℓ, ((-t) ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
        g.symmCovDerivOneForm (L k) x v v =
      ∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
        g.symmCovDerivOneForm (L k) x v v :=
    Finset.sum_congr rfl fun k _ ↦ by rw [(even_two_mul (k.1 + 1)).neg_pow]
  have hs2 : ∑ k : Fin ℓ, (-t) ^ (2 * k.1 + 1) * (-L k x v) =
      ∑ k : Fin ℓ, t ^ (2 * k.1 + 1) * L k x v :=
    Finset.sum_congr rfl fun k _ ↦ by rw [(odd_two_mul_add_one k.1).neg_pow]; ring
  rw [hs1, hs2]

/-- Time-and-velocity parity of `geodesicQfiTypeTwo`: `I₂(-t, x, -v) = -I₂(t, x, v)`. -/
theorem geodesicQfiTypeTwo_neg_neg (ℓ : ℕ)
    (L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    geodesicQfiTypeTwo g ℓ L (-t) x (-v) = -geodesicQfiTypeTwo g ℓ L t x v := by
  simp only [geodesicQfiTypeTwo_apply, map_neg, neg_apply, neg_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(odd_two_mul_add_one k.1).neg_pow, (even_two_mul k.1).neg_pow]; ring

private lemma iteratedDeriv_const_mul_pow_at_zero {N m : ℕ} (hm : m < N) (a : ℝ) :
    iteratedDeriv N (fun τ : ℝ ↦ τ ^ m * a) 0 = 0 := by
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  have hne : N ≠ m := hm.ne'
  simp [hne]

private lemma contDiff_geodesicQfiTypeOne (ℓ : ℕ)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ geodesicQfiTypeOne g ℓ C₀ L G t x v) := by
  simp only [geodesicQfiTypeOne_def]
  fun_prop

private lemma contDiff_geodesicQfiTypeTwo (ℓ : ℕ)
    (L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (v : TangentSpace I x) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ geodesicQfiTypeTwo g ℓ L t x v) := by
  simp only [geodesicQfiTypeTwo_def]
  fun_prop

private lemma iteratedDeriv_geodesicQfiTypeOne_eq_zero {ℓ N : ℕ} (hN : 2 * ℓ < N)
    (C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (L : Fin ℓ → (x : M) → TangentSpace I x →L[ℝ] ℝ) (G : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    iteratedDeriv N (fun t : ℝ ↦ geodesicQfiTypeOne g ℓ C₀ L G t x v) 0 = 0 := by
  have hN0 : N ≠ 0 := by omega
  let f₁ : ℝ → ℝ := fun t ↦ ∑ k : Fin ℓ, t ^ (2 * (k.1 + 1)) *
    (g.symmCovDerivOneForm (L k) x v v / (2 * (k.1 + 1) : ℝ))
  let g₁ : ℝ → ℝ := -f₁
  let f₂ : ℝ → ℝ := fun _ ↦ C₀ x v v
  let f₃ : ℝ → ℝ := fun t ↦ ∑ k : Fin ℓ, t ^ (2 * k.1 + 1) * L k x v
  let f₄ : ℝ → ℝ := fun _ ↦ G x
  have hfun : (fun t : ℝ ↦ geodesicQfiTypeOne g ℓ C₀ L G t x v) = ((g₁ + f₂) + f₃) + f₄ := by
    funext t
    simp only [geodesicQfiTypeOne_apply, Pi.add_apply, Pi.neg_apply, g₁, f₁, f₂, f₃, f₄]
    have hs : ∑ k : Fin ℓ, (t ^ (2 * (k.1 + 1)) / (2 * (k.1 + 1) : ℝ)) *
          g.symmCovDerivOneForm (L k) x v v =
        ∑ k : Fin ℓ, t ^ (2 * (k.1 + 1)) *
          (g.symmCovDerivOneForm (L k) x v v / (2 * (k.1 + 1) : ℝ)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]
  have hs1 : ContDiffAt ℝ N f₁ 0 := by dsimp [f₁]; fun_prop
  have hs1n : ContDiffAt ℝ N g₁ 0 := hs1.neg
  have hs2 : ContDiffAt ℝ N f₂ 0 := contDiffAt_const
  have hs3 : ContDiffAt ℝ N f₃ 0 := by dsimp [f₃]; fun_prop
  have hs4 : ContDiffAt ℝ N f₄ 0 := contDiffAt_const
  have hs12 : ContDiffAt ℝ N (g₁ + f₂) 0 := hs1n.add hs2
  have hs123 : ContDiffAt ℝ N (g₁ + f₂ + f₃) 0 := hs12.add hs3
  rw [hfun, iteratedDeriv_add hs123 hs4, iteratedDeriv_add hs12 hs3,
    iteratedDeriv_add hs1n hs2]
  have hf1 : iteratedDeriv N f₁ 0 = 0 := by
    dsimp [f₁]
    rw [iteratedDeriv_fun_sum fun k _ ↦ ((contDiff_id.pow _).mul contDiff_const).contDiffAt]
    exact Finset.sum_eq_zero fun k _ ↦
      iteratedDeriv_const_mul_pow_at_zero (by have := k.isLt; omega) _
  have hg1 : iteratedDeriv N g₁ 0 = 0 := by
    dsimp [g₁]
    rw [iteratedDeriv_neg, hf1, neg_zero]
  have hf3 : iteratedDeriv N f₃ 0 = 0 := by
    dsimp [f₃]
    rw [iteratedDeriv_fun_sum fun k _ ↦ ((contDiff_id.pow _).mul contDiff_const).contDiffAt]
    exact Finset.sum_eq_zero fun k _ ↦
      iteratedDeriv_const_mul_pow_at_zero (by have := k.isLt; omega) _
  rw [hg1, hf3]
  simp only [f₂, f₄, iteratedDeriv_const, show N ≠ 0 from hN0, ↓reduceIte, add_zero]

private lemma iteratedDeriv_geodesicQfiTypeTwo_eq_zero {ℓ N : ℕ} (hN : 2 * ℓ + 1 < N)
    (L : Fin (ℓ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (v : TangentSpace I x) :
    iteratedDeriv N (fun t : ℝ ↦ geodesicQfiTypeTwo g ℓ L t x v) 0 = 0 := by
  let f₁ : ℝ → ℝ := fun t ↦ ∑ k : Fin (ℓ + 1), t ^ (2 * k.1 + 1) *
    (g.symmCovDerivOneForm (L k) x v v / (2 * k.1 + 1 : ℝ))
  let g₁ : ℝ → ℝ := -f₁
  let f₂ : ℝ → ℝ := fun t ↦ ∑ k : Fin (ℓ + 1), t ^ (2 * k.1) * L k x v
  have hfun : (fun t : ℝ ↦ geodesicQfiTypeTwo g ℓ L t x v) = g₁ + f₂ := by
    funext t
    simp only [geodesicQfiTypeTwo_apply, Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib,
      neg_mul, Finset.sum_neg_distrib, g₁, f₁, f₂]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs1 : ContDiffAt ℝ N f₁ 0 := by dsimp [f₁]; fun_prop
  have hs1n : ContDiffAt ℝ N g₁ 0 := hs1.neg
  have hs2 : ContDiffAt ℝ N f₂ 0 := by dsimp [f₂]; fun_prop
  rw [hfun, iteratedDeriv_add hs1n hs2]
  have hf1 : iteratedDeriv N f₁ 0 = 0 := by
    dsimp [f₁]
    rw [iteratedDeriv_fun_sum fun k _ ↦ ((contDiff_id.pow _).mul contDiff_const).contDiffAt]
    exact Finset.sum_eq_zero fun k _ ↦
      iteratedDeriv_const_mul_pow_at_zero (by have := k.isLt; omega) _
  have hg1 : iteratedDeriv N g₁ 0 = 0 := by
    dsimp [g₁]
    rw [iteratedDeriv_neg, hf1, neg_zero]
  have hf2 : iteratedDeriv N f₂ 0 = 0 := by
    dsimp [f₂]
    rw [iteratedDeriv_fun_sum fun k _ ↦ ((contDiff_id.pow _).mul contDiff_const).contDiffAt]
    exact Finset.sum_eq_zero fun k _ ↦
      iteratedDeriv_const_mul_pow_at_zero (by have := k.isLt; omega) _
  rw [hg1, hf2, add_zero]

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo11.1`--`eq.congeo13`) Linear Independence**:
for `λ ≠ 0`, whenever each of `geodesicQfiTypeOne`, `geodesicQfiTypeTwo`, and
`geodesicQfiExponential` is nonzero at some point of the energy shell `g(v, v) = 2 E₀`, they are
`ℝ`-linearly independent on that shell. -/
theorem linearIndependent_nonNullGeodesicQfi {E₀ lam : ℝ} (hlam : lam ≠ 0) {ℓ₁ ℓ₂ : ℕ}
    {C₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {L₁ : Fin ℓ₁ → (x : M) → TangentSpace I x →L[ℝ] ℝ} {G : M → ℝ}
    {L₂ : Fin (ℓ₂ + 1) → (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {L₃ : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (h₁ : ∃ (t : ℝ) (x : M) (v : TangentSpace I x),
      g x v v = 2 * E₀ ∧ geodesicQfiTypeOne g ℓ₁ C₀ L₁ G t x v ≠ 0)
    (h₂ : ∃ (t : ℝ) (x : M) (v : TangentSpace I x),
      g x v v = 2 * E₀ ∧ geodesicQfiTypeTwo g ℓ₂ L₂ t x v ≠ 0)
    (h₃ : ∃ (t : ℝ) (x : M) (v : TangentSpace I x),
      g x v v = 2 * E₀ ∧ geodesicQfiExponential g lam L₃ t x v ≠ 0) :
    LinearIndependent ℝ
      ![fun p : {p : ℝ × Σ x : M, TangentSpace I x // g p.2.1 p.2.2 p.2.2 = 2 * E₀} ↦
          geodesicQfiTypeOne g ℓ₁ C₀ L₁ G p.1.1 p.1.2.1 p.1.2.2,
        fun p ↦ geodesicQfiTypeTwo g ℓ₂ L₂ p.1.1 p.1.2.1 p.1.2.2,
        fun p ↦ geodesicQfiExponential g lam L₃ p.1.1 p.1.2.1 p.1.2.2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have heval (t : ℝ) (x : M) (v : TangentSpace I x) (hv : g x v v = 2 * E₀) :
      c 0 * geodesicQfiTypeOne g ℓ₁ C₀ L₁ G t x v +
        c 1 * geodesicQfiTypeTwo g ℓ₂ L₂ t x v +
        c 2 * geodesicQfiExponential g lam L₃ t x v = 0 := by
    have hp := congrFun hc ⟨(t, ⟨x, v⟩), hv⟩
    simpa only [Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hp
  obtain ⟨t₃, x₃, v₃, hv₃, hne₃⟩ := h₃
  let a₃ : ℝ := -g.symmCovDerivOneForm L₃ x₃ v₃ v₃ + lam * L₃ x₃ v₃
  have ha₃ : a₃ ≠ 0 := by
    intro h0
    apply hne₃
    rw [geodesicQfiExponential_apply]
    change Real.exp (lam * t₃) * a₃ = 0
    rw [h0, mul_zero]
  let N : ℕ := max (2 * ℓ₁) (2 * ℓ₂ + 1) + 1
  let f₁ : ℝ → ℝ := fun t ↦ c 0 * geodesicQfiTypeOne g ℓ₁ C₀ L₁ G t x₃ v₃
  let f₂ : ℝ → ℝ := fun t ↦ c 1 * geodesicQfiTypeTwo g ℓ₂ L₂ t x₃ v₃
  let f₃ : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * (c 2 * a₃)
  have hf_eq : (f₁ + f₂) + f₃ = fun _ ↦ 0 := funext fun t ↦ by
    have h := heval t x₃ v₃ hv₃
    rw [geodesicQfiExponential_apply] at h
    change (c 0 * geodesicQfiTypeOne g ℓ₁ C₀ L₁ G t x₃ v₃ +
      c 1 * geodesicQfiTypeTwo g ℓ₂ L₂ t x₃ v₃) + Real.exp (lam * t) * (c 2 * a₃) = 0
    linear_combination h
  have ht1 : ContDiffAt ℝ N f₁ 0 :=
    ((contDiff_const.mul (contDiff_geodesicQfiTypeOne g ℓ₁ C₀ L₁ G x₃ v₃)).contDiffAt).of_le
      (by simp)
  have ht2 : ContDiffAt ℝ N f₂ 0 :=
    ((contDiff_const.mul (contDiff_geodesicQfiTypeTwo g ℓ₂ L₂ x₃ v₃)).contDiffAt).of_le
      (by simp)
  have ht12 : ContDiffAt ℝ N (f₁ + f₂) 0 := ht1.add ht2
  have hf2 : ContDiffAt ℝ N f₃ 0 := by dsimp [f₃]; fun_prop
  have hderiv := congrArg (fun f : ℝ → ℝ ↦ iteratedDeriv N f 0) hf_eq
  rw [iteratedDeriv_add ht12 hf2, iteratedDeriv_add ht1 ht2] at hderiv
  have hf1_eq : iteratedDeriv N f₁ 0 = 0 := by
    dsimp [f₁]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_geodesicQfiTypeOne_eq_zero g (by omega),
      mul_zero]
  have hf2_eq : iteratedDeriv N f₂ 0 = 0 := by
    dsimp [f₂]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_geodesicQfiTypeTwo_eq_zero g (by omega),
      mul_zero]
  have hf3_eq : iteratedDeriv N f₃ 0 = lam ^ N * (c 2 * a₃) := by
    dsimp [f₃]
    rw [iteratedDeriv_mul_const_field, iteratedDeriv_exp_const_mul]
    simp
  simp only [hf1_eq, hf2_eq, hf3_eq, iteratedDeriv_const, show N ≠ 0 by omega, ↓reduceIte,
    add_zero, zero_add] at hderiv
  have hc₂a : c 2 * a₃ = 0 := (mul_eq_zero.mp hderiv).resolve_left (pow_ne_zero N hlam)
  have hc₂ : c 2 = 0 := (mul_eq_zero.mp hc₂a).resolve_right ha₃
  obtain ⟨t₁, x₁, v₁, hv₁, hne₁⟩ := h₁
  have hv₁_neg : g x₁ (-v₁) (-v₁) = 2 * E₀ := by simpa using hv₁
  have hpos := heval t₁ x₁ v₁ hv₁
  have hneg := heval (-t₁) x₁ (-v₁) hv₁_neg
  simp only [hc₂, zero_mul, add_zero] at hpos hneg
  rw [geodesicQfiTypeOne_neg_neg, geodesicQfiTypeTwo_neg_neg] at hneg
  have hc₀_mul : 2 * c 0 * geodesicQfiTypeOne g ℓ₁ C₀ L₁ G t₁ x₁ v₁ = 0 := by linarith
  have hc₀ : c 0 = 0 := by
    have h2c : 2 * c 0 = 0 := (mul_eq_zero.mp hc₀_mul).resolve_right hne₁
    linarith
  obtain ⟨t₂, x₂, v₂, hv₂, hne₂⟩ := h₂
  have h_sec := heval t₂ x₂ v₂ hv₂
  simp only [hc₀, hc₂, zero_mul, zero_add, add_zero] at h_sec
  have hc₁ : c 1 = 0 := (mul_eq_zero.mp h_sec).resolve_right hne₂
  intro i
  fin_cases i
  · exact hc₀
  · exact hc₁
  · exact hc₂

end LinearIndependence

/-! ### 4. Concrete Non-KT and Independence Witnesses for Propositions 3 & 4 -/

section MinkowskiWitnesses

/-- The timelike unit covector `β_a = η_{ab} e₀^b` on 4D Minkowski spacetime. -/
def minkBeta (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ :=
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  minkowskiMetric4 x ((NormedSpace.fromTangentSpace x).symm e0)

theorem minkBeta_def (x : EuclideanSpace ℝ (Fin 4)) :
    minkBeta x =
      let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
      minkowskiMetric4 x ((NormedSpace.fromTangentSpace x).symm e0) := (rfl)

@[simp, grind =] theorem minkBeta_apply (x : EuclideanSpace ℝ (Fin 4))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    minkBeta x v =
      let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
      minkowskiBilin4CLM e0 (NormedSpace.fromTangentSpace x v) := by
  rw [minkBeta_def, minkowskiMetric4_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Test 1-form `L_a(x) = η(e₀, x) η_{ab} x^b + (1/2) η(x, x) η_{ab} e₀^b` on 4D Minkowski
spacetime, whose symmetrized covariant derivative `L_{(a;b)}` is a proper second-order CKT. -/
def minkPropOneForm (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ :=
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  minkowskiBilin4CLM e0 x • minkowskiMetric4 x ((NormedSpace.fromTangentSpace x).symm x) +
    ((1 / 2 : ℝ) * minkowskiBilin4CLM x x) • minkowskiMetric4 x
      ((NormedSpace.fromTangentSpace x).symm e0)

theorem minkPropOneForm_def (x : EuclideanSpace ℝ (Fin 4)) :
    minkPropOneForm x =
      let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
      minkowskiBilin4CLM e0 x •
          minkowskiMetric4 x ((NormedSpace.fromTangentSpace x).symm x) +
        ((1 / 2 : ℝ) * minkowskiBilin4CLM x x) • minkowskiMetric4 x
          ((NormedSpace.fromTangentSpace x).symm e0) := (rfl)

@[simp, grind =] theorem minkPropOneForm_apply (x : EuclideanSpace ℝ (Fin 4))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    minkPropOneForm x v =
      let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
      minkowskiBilin4CLM e0 x * minkowskiBilin4CLM x (NormedSpace.fromTangentSpace x v) +
        (1 / 2 : ℝ) * minkowskiBilin4CLM x x *
          minkowskiBilin4CLM e0 (NormedSpace.fromTangentSpace x v) := by
  rw [minkPropOneForm_def]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, minkowskiMetric4_apply,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem contMDiff_minkBeta :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x (minkBeta x)) :=
  minkowskiMetric4.contMDiff.clm_bundle_apply
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const)

private theorem contMDiff_minkPropOneForm :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x (minkPropOneForm x)) := by
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  have hf1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ (fun x ↦ minkowskiBilin4CLM e0 x) :=
    (minkowskiBilin4CLM e0).contDiff.contMDiff
  have hf2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun x ↦ (1 / 2 : ℝ) * minkowskiBilin4CLM x x) :=
    (contDiff_const.mul (minkowskiBilin4CLM.isBoundedBilinearMap.contDiff.comp
      (contDiff_id.prodMk contDiff_id))).contMDiff
  have hmx : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x
        (minkowskiMetric4 x (x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x))) :=
    minkowskiMetric4.contMDiff.clm_bundle_apply
      (contMDiff_vectorSpace_iff_contDiff.2 contDiff_id)
  exact (hf1.smul_section hmx).add_section (hf2.smul_section contMDiff_minkBeta)

private theorem minkowskiMetric4_leviCivitaConnection_eq_fderiv
    {W₀ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {x : EuclideanSpace ℝ (Fin 4)}
    (hW : DifferentiableAt ℝ W₀ x) (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    minkowskiMetric4.leviCivitaConnection (fun y ↦ (NormedSpace.fromTangentSpace y).symm (W₀ y))
        x u =
      (NormedSpace.fromTangentSpace x).symm (fderiv ℝ W₀ x (NormedSpace.fromTangentSpace x u)) := by
  let W : (y : EuclideanSpace ℝ (Fin 4)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm (W₀ y)
  have hW' : DifferentiableAt ℝ (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x := hW
  have hmdiff : MDiffAt (T% W) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hW'
  rw [minkowskiMetric4_def, leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hmdiff u]
  exact leviCivitaConnection_eq_fderiv_model_space (x := x) hW' (NormedSpace.fromTangentSpace x u)

private lemma minkowskiBilin4CLM_self_hasFDerivAt (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y ↦ minkowskiBilin4CLM y y) ((2 : ℝ) • minkowskiBilin4CLM x) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ minkowskiBilin4CLM y)
      minkowskiBilin4CLM x := minkowskiBilin4CLM.hasFDerivAt
  have hb := h1.clm_apply (hasFDerivAt_id x)
  refine hb.congr_fderiv ?_
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul,
    add_apply]
  have hsym := minkowskiBilin4CLM_isSymm.eq u x
  simp only [ContinuousLinearMap.toBilinForm_apply] at hsym
  change minkowskiBilin4CLM x u + minkowskiBilin4CLM u x = 2 * minkowskiBilin4CLM x u
  rw [hsym]; ring

/-- Symmetrized covariant derivative of `minkPropOneForm`:
`L_{(a;b)} = 2 * (x_{(a} β_{b)}) + η(e₀, x) η_{ab}`. -/
theorem symmCovDerivOneForm_minkPropOneForm :
    minkowskiMetric4.symmCovDerivOneForm minkPropOneForm =
      (2 : ℝ) • ContMDiffNondegenerateMetric.symmProductOneForm
        (fun y ↦ minkowskiMetric4 y (y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y))
        minkBeta +
      (fun y ↦ minkowskiBilin4CLM (EuclideanSpace.basisFun (Fin 4) ℝ 0) y) •
        (minkowskiMetric4 : (x : EuclideanSpace ℝ (Fin 4)) →
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ) := by
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  let W₀ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun y ↦ minkowskiBilin4CLM e0 y • y + ((1 / 2 : ℝ) * minkowskiBilin4CLM y y) • e0
  let W : (y : EuclideanSpace ℝ (Fin 4)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm (W₀ y)
  have hsharp (y : EuclideanSpace ℝ (Fin 4)) : minkowskiMetric4.sharp y (minkPropOneForm y) =
    W y := by
    symm
    rw [minkowskiMetric4.eq_sharp_iff]
    intro v
    rw [minkowskiMetric4_apply, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe,
      minkPropOneForm_apply]
    simp only [W₀, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rfl
  have hW_deriv (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 4)) :
      fderiv ℝ W₀ x u = minkowskiBilin4CLM e0 u • x + minkowskiBilin4CLM e0 x • u +
        minkowskiBilin4CLM x u • e0 := by
    have h1 := (minkowskiBilin4CLM e0).hasFDerivAt.smul (hasFDerivAt_id x)
    have h2 := ((minkowskiBilin4CLM_self_hasFDerivAt x).const_mul (1 / 2 : ℝ)).smul
      (hasFDerivAt_const e0 x)
    have hsum : HasFDerivAt W₀ _ x := h1.add h2
    rw [hsum.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, id_eq, smul_zero, zero_add]
    rw [show ((1 / 2 : ℝ) * (2 * minkowskiBilin4CLM x u)) = minkowskiBilin4CLM x u by ring,
      add_comm (minkowskiBilin4CLM e0 x • u) (minkowskiBilin4CLM e0 u • x)]
  funext x
  ext u v
  have hL : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) y (minkPropOneForm y)) x :=
    (contMDiff_minkPropOneForm x).mdifferentiableAt (by simp)
  have hW_diff : DifferentiableAt ℝ W₀ x :=
    ((((minkowskiBilin4CLM e0).differentiableAt).smul differentiableAt_id).add
      (((differentiableAt_const _).mul
        (minkowskiBilin4CLM_self_hasFDerivAt x).differentiableAt).smul
        (differentiableAt_const _)))
  rw [minkowskiMetric4.symmCovDerivOneForm_eq_half_lieDerivMetric hL u v,
    minkowskiMetric4.lieDerivMetric_apply]
  have hsharp_fun : (fun y ↦ minkowskiMetric4.sharp y (minkPropOneForm y)) = W := funext hsharp
  rw [hsharp_fun, minkowskiMetric4_leviCivitaConnection_eq_fderiv hW_diff u,
    minkowskiMetric4_leviCivitaConnection_eq_fderiv hW_diff v,
    minkowskiMetric4_apply, minkowskiMetric4_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    hW_deriv x (NormedSpace.fromTangentSpace x u), hW_deriv x (NormedSpace.fromTangentSpace x v)]
  have hsymm_u : minkowskiBilin4CLM (NormedSpace.fromTangentSpace x u) x =
      minkowskiBilin4CLM x (NormedSpace.fromTangentSpace x u) := minkowskiBilin4CLM_isSymm.eq _ _
  have hsymm_uv : minkowskiBilin4CLM (NormedSpace.fromTangentSpace x u) e0 =
      minkowskiBilin4CLM e0 (NormedSpace.fromTangentSpace x u) := minkowskiBilin4CLM_isSymm.eq _ _
  have hmapL : minkowskiBilin4CLM (minkowskiBilin4CLM e0 (NormedSpace.fromTangentSpace x u) • x +
        minkowskiBilin4CLM e0 x • NormedSpace.fromTangentSpace x u +
        minkowskiBilin4CLM x (NormedSpace.fromTangentSpace x u) • e0)
      (NormedSpace.fromTangentSpace x v) =
      minkowskiBilin4CLM e0 (NormedSpace.fromTangentSpace x u) *
        minkowskiBilin4CLM x (NormedSpace.fromTangentSpace x v) +
      minkowskiBilin4CLM e0 x *
        minkowskiBilin4CLM (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v) +
      minkowskiBilin4CLM x (NormedSpace.fromTangentSpace x u) *
        minkowskiBilin4CLM e0 (NormedSpace.fromTangentSpace x v) := by
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have hmapR : minkowskiBilin4CLM (NormedSpace.fromTangentSpace x u)
      (minkowskiBilin4CLM e0 (NormedSpace.fromTangentSpace x v) • x +
        minkowskiBilin4CLM e0 x • NormedSpace.fromTangentSpace x v +
        minkowskiBilin4CLM x (NormedSpace.fromTangentSpace x v) • e0) =
      minkowskiBilin4CLM e0 (NormedSpace.fromTangentSpace x v) *
        minkowskiBilin4CLM (NormedSpace.fromTangentSpace x u) x +
      minkowskiBilin4CLM e0 x *
        minkowskiBilin4CLM (NormedSpace.fromTangentSpace x u) (NormedSpace.fromTangentSpace x v) +
      minkowskiBilin4CLM x (NormedSpace.fromTangentSpace x v) *
        minkowskiBilin4CLM (NormedSpace.fromTangentSpace x u) e0 := by
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hmapL, hmapR, hsymm_u, hsymm_uv]
  change (1 / 2 : ℝ) * (_ + _) =
    (2 : ℝ) * ContMDiffNondegenerateMetric.symmProductOneForm
        (fun y ↦ minkowskiMetric4 y ((NormedSpace.fromTangentSpace y).symm y))
        minkBeta x u v +
      minkowskiBilin4CLM e0 x * minkowskiMetric4 x u v
  rw [ContMDiffNondegenerateMetric.symmProductOneForm_apply, minkBeta_apply, minkBeta_apply,
    minkowskiMetric4_apply, minkowskiMetric4_apply, minkowskiMetric4_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  dsimp only [e0]; ring

/-- `minkowskiMetric4.symmCovDerivOneForm minkPropOneForm` is a second-order CKT with associated
1-form `3 • minkBeta`. -/
theorem isConformalKillingTensor2With_symmCovDerivOneForm_minkPropOneForm :
    minkowskiMetric4.IsConformalKillingTensor2With ((3 : ℝ) • minkBeta)
      (minkowskiMetric4.symmCovDerivOneForm minkPropOneForm) := by
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  have hid :=
    ContMDiffNondegenerateMetric.isHomotheticFieldWith_minkowskiMetric4_id
      |>.isConformalKillingFieldWith
  have h1 := minkowskiMetric4.isConformalKillingTensor2With_symmProductOneForm hid
    (ContMDiffNondegenerateMetric.isConformalKillingFieldWith_minkowskiMetric4_const e0)
  have h1' : minkowskiMetric4.IsConformalKillingTensor2With minkBeta
      (ContMDiffNondegenerateMetric.symmProductOneForm
        (fun y ↦ minkowskiMetric4 y (y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y))
        minkBeta) := by
    refine (h1.congr fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [one_smul, Pi.zero_apply, zero_smul, add_zero, minkBeta_apply]; rfl
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun y ↦ minkowskiBilin4CLM e0 y) := (minkowskiBilin4CLM e0).contDiff.contMDiff
  have h2 := minkowskiMetric4.isConformalKillingTensor2With_smul_metric hf
  have hsum := (h1'.const_smul 2).add h2
  have heq_tens :
      (2 : ℝ) • ContMDiffNondegenerateMetric.symmProductOneForm
          (fun y ↦ minkowskiMetric4 y (y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y))
          minkBeta +
        (fun x ↦ minkowskiBilin4CLM e0 x • minkowskiMetric4 x) =
        minkowskiMetric4.symmCovDerivOneForm minkPropOneForm := by
    rw [symmCovDerivOneForm_minkPropOneForm]; rfl
  rw [heq_tens] at hsum
  refine hsum.congr fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y ↦ minkowskiBilin4CLM e0 y) x v =
      minkowskiBilin4CLM e0 (NormedSpace.fromTangentSpace x v) := by
    rw [mvfderiv_eq_fderiv, (minkowskiBilin4CLM e0).hasFDerivAt.fderiv]; rfl
  simp only [Pi.add_apply, Pi.smul_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    minkBeta_apply, hmv]
  dsimp only [e0]; ring

/-- `minkowskiMetric4.symmCovDerivOneForm minkPropOneForm` is a proper second-order CKT (not a
Killing tensor). -/
theorem isProperConformalKillingTensor2_symmCovDerivOneForm_minkPropOneForm :
    minkowskiMetric4.IsProperConformalKillingTensor2
      (minkowskiMetric4.symmCovDerivOneForm minkPropOneForm) := by
  refine ⟨(3 : ℝ) • minkBeta, isConformalKillingTensor2With_symmCovDerivOneForm_minkPropOneForm,
    fun h0 ↦ ?_⟩
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  let v0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (0 : EuclideanSpace ℝ (Fin 4)) :=
    (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 4))).symm e0
  have hv' : ((3 : ℝ) • minkBeta) 0 v0 = 0 := by
    have he := congrArg (fun f : (x : EuclideanSpace ℝ (Fin 4)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ ↦ f 0 v0) h0
    simpa using he
  simp only [Pi.smul_apply, _root_.smul_apply, smul_eq_mul, minkBeta_apply, v0,
    ContinuousLinearEquiv.apply_symm_apply, minkowskiBilin4CLM_apply] at hv'
  simp [e0] at hv'

private lemma minkowskiMetric4_symmCovDerivOneForm_sq :
    minkowskiMetric4.symmCovDerivOneForm (fun y ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun z ↦ minkowskiMetric4 z z z) y) =
      fun x ↦ (2 : ℝ) • minkowskiMetric4 x := by
  let G : EuclideanSpace ℝ (Fin 4) → ℝ := fun z ↦ minkowskiMetric4 z z z
  have hG_eq : G = fun z ↦ minkowskiBilin4CLM z z := rfl
  have hdG (y : EuclideanSpace ℝ (Fin 4)) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) G y =
        (2 : ℝ) • minkowskiMetric4 y ((NormedSpace.fromTangentSpace y).symm y) := by
    ext v
    rw [mvfderiv_eq_fderiv, hG_eq, (minkowskiBilin4CLM_self_hasFDerivAt y).fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, minkowskiMetric4_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hG_sm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ G :=
    (minkowskiBilin4CLM.isBoundedBilinearMap.contDiff.comp
      (contDiff_id.prodMk contDiff_id)).contMDiff
  let W₀ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y ↦ (2 : ℝ) • y
  let W : (y : EuclideanSpace ℝ (Fin 4)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm (W₀ y)
  have hX : (fun y : EuclideanSpace ℝ (Fin 4) ↦
      minkowskiMetric4.sharp y (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) G y)) = W := by
    funext y; symm; rw [minkowskiMetric4.eq_sharp_iff]
    intro v
    rw [minkowskiMetric4_apply, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_coe,
      hdG y, _root_.smul_apply, smul_eq_mul, minkowskiMetric4_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    simp only [W₀, map_smul, smul_apply, smul_eq_mul]
  funext x; ext u v
  rw [minkowskiMetric4.symmCovDerivOneForm_eq_half_lieDerivMetric
      ((hG_sm.contMDiff_totalSpaceMk_mvfderiv (n := ∞) x).mdifferentiableAt (by simp)) u v,
    minkowskiMetric4.lieDerivMetric_apply, hX]
  have hdiff : DifferentiableAt ℝ W₀ x := (differentiableAt_id).const_smul (2 : ℝ)
  have hcov (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
      minkowskiMetric4.leviCivitaConnection W x w = (2 : ℝ) • w := by
    rw [minkowskiMetric4_leviCivitaConnection_eq_fderiv hdiff w]
    have hd : HasFDerivAt W₀ ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) x :=
      (hasFDerivAt_id x).const_smul (2 : ℝ)
    rw [hd.fderiv]
    apply (NormedSpace.fromTangentSpace x).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, smul_apply,
      ContinuousLinearMap.id_apply]
  rw [hcov u, hcov v, map_smul, _root_.smul_apply, smul_eq_mul, map_smul, smul_eq_mul]
  simp only [_root_.smul_apply, smul_eq_mul]; ring

private lemma minkowskiMetric4_symmCovDerivOneForm_minkBeta :
    minkowskiMetric4.symmCovDerivOneForm minkBeta = 0 := by
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  have hckv := ContMDiffNondegenerateMetric.isConformalKillingFieldWith_minkowskiMetric4_const e0
  have heq : (fun y : EuclideanSpace ℝ (Fin 4) ↦
      minkowskiMetric4 y (e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y)) = minkBeta := rfl
  have hsym := ((minkowskiMetric4.isConformalKillingFieldWith_iff_symmCovDerivOneForm 0 _).1
    hckv).2
  funext x; ext u v
  have h1 := congr($(hsym x) u v)
  simpa [heq] using h1

/-- **Proposition 3 (`pro.E.zero`, `eq.congeo8`--`eq.congeo9`) Concrete Witness on 4D Minkowski
Spacetime**: `C = properCKTMinkowski4`, `G(x) = η(x, x)`, and `L = minkPropOneForm` yield three
conserved null-geodesic QFIs with both `C` and `L_{(a;b)}` proper CKTs (not Killing tensors),
which are `ℝ`-linearly independent on the null shell `η(v, v) = 0`. -/
theorem nullGeodesic_properCKT_linearIndependent_witness :
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    let g := minkowskiMetric4
    let C := properCKTMinkowski4
    let G : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ g x x x
    let L := minkPropOneForm
    IsConstrainedQFI g (0 : EuclideanSpace ℝ (Fin 4) → ℝ) 0
        (fun _ ↦ nullGeodesicQfiOne (I := I) C) ∧
      IsConstrainedQFI g (0 : EuclideanSpace ℝ (Fin 4) → ℝ) 0 (nullGeodesicQfiTwo g G) ∧
      IsConstrainedQFI g (0 : EuclideanSpace ℝ (Fin 4) → ℝ) 0 (nullGeodesicQfiThree g L) ∧
      g.IsProperConformalKillingTensor2 C ∧
      g.IsProperConformalKillingTensor2 (g.symmCovDerivOneForm L) ∧
      LinearIndependent ℝ
        ![fun p : {p : ℝ × Σ x : EuclideanSpace ℝ (Fin 4), TangentSpace I x //
              g p.2.1 p.2.2 p.2.2 = 0} ↦
            nullGeodesicQfiOne (I := I) C p.1.2.1 p.1.2.2,
          fun p ↦ nullGeodesicQfiTwo g G p.1.1 p.1.2.1 p.1.2.2,
          fun p ↦ nullGeodesicQfiThree g L p.1.1 p.1.2.1 p.1.2.2] := by
  intro I g C G L
  have hG_sm : ContMDiff I 𝓘(ℝ) ∞ G :=
    (minkowskiBilin4CLM.isBoundedBilinearMap.contDiff.comp
      (contDiff_id.prodMk contDiff_id)).contMDiff
  have hG_ckt : g.IsConformalKillingTensor2 (g.symmCovDerivOneForm (fun y ↦ mvfderiv I G y)) := by
    rw [minkowskiMetric4_symmCovDerivOneForm_sq]
    exact ⟨0, (g.isKillingTensor2_iff _).1 (g.isKillingTensor2_const_smul_metric 2)⟩
  have hL_ckt : g.IsConformalKillingTensor2 (g.symmCovDerivOneForm L) :=
    ⟨(3 : ℝ) • minkBeta, isConformalKillingTensor2With_symmCovDerivOneForm_minkPropOneForm⟩
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 1
  let v₁ : TangentSpace I e1 := (NormedSpace.fromTangentSpace e1).symm (e0 + e1)
  let v₃ : TangentSpace I e0 := (NormedSpace.fromTangentSpace e0).symm (e0 + e1)
  have h1 : g e1 v₁ v₁ = 0 ∧ C e1 v₁ v₁ ≠ 0 := by
    let u₁ : TangentSpace I e1 := (NormedSpace.fromTangentSpace e1).symm e1
    let w₁ : TangentSpace I e1 := (NormedSpace.fromTangentSpace e1).symm e0
    rw [properCKTMinkowski4_apply]
    change g e1 v₁ v₁ = 0 ∧
      (1 / 2 : ℝ) * (minkowskiMetric4 e1 u₁ v₁ * minkowskiMetric4 e1 w₁ v₁ +
        minkowskiMetric4 e1 u₁ v₁ * minkowskiMetric4 e1 w₁ v₁) ≠ 0
    simp only [g, minkowskiMetric4_apply, u₁, w₁, v₁, ContinuousLinearEquiv.apply_symm_apply,
      minkowskiBilin4CLM_apply]
    simp [e0, e1]
  have h2 : G e0 ≠ 0 := by
    change minkowskiBilin4CLM e0 e0 ≠ 0
    rw [minkowskiBilin4CLM_apply]; simp [e0]
  have h3 : g e0 v₃ v₃ = 0 ∧ nullGeodesicQfiThree g L 0 e0 v₃ ≠ 0 := by
    simp only [g, L, nullGeodesicQfiThree_apply, neg_zero, zero_mul, zero_add,
      minkPropOneForm_apply,
      minkowskiMetric4_apply, v₃, ContinuousLinearEquiv.apply_symm_apply, minkowskiBilin4CLM_apply]
    simp [e0, e1]; norm_num
  refine ⟨isConstrainedQFI_nullGeodesicQfiOne_properCKTMinkowski4,
    isConstrainedQFI_nullGeodesicQfiTwo hG_sm hG_ckt,
    isConstrainedQFI_nullGeodesicQfiThree contMDiff_minkPropOneForm hL_ckt,
    isProperConformalKillingTensor2_properCKTMinkowski4,
    isProperConformalKillingTensor2_symmCovDerivOneForm_minkPropOneForm,
    linearIndependent_nullGeodesicQfi g ⟨e1, v₁, h1⟩ ⟨e0, h2⟩ ⟨0, e0, v₃, h3⟩⟩

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo11.1`--`eq.congeo11.2`) `ℓ = 2 > 0` Non-KT Type 1
Witness on 4D Minkowski Spacetime**: exhibits a nontrivial conserved `geodesicQfiTypeOne` at
`E₀ = 1`, `ℓ = 2` in which both `C₀` and `L_{(1)(a;b)}` are proper CKTs (not Killing tensors). -/
theorem nonNullTypeOne_properCKT_degTwo_witness :
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    let g := minkowskiMetric4
    let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
    let C₀ := properCKTMinkowski4
    let X₀ := minkBeta
    let L₁ : Fin 2 → (x : EuclideanSpace ℝ (Fin 4)) → TangentSpace I x →L[ℝ] ℝ :=
      ![minkPropOneForm, minkBeta]
    let G : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦
      -2 * minkowskiBilin4CLM e0 x - (1 / 2 : ℝ) * minkowskiBilin4CLM e0 x * minkowskiBilin4CLM x x
    IsNonNullTypeOneCondition g 1 2 C₀ X₀ L₁ G ∧
      g.IsProperConformalKillingTensor2 C₀ ∧
      g.IsProperConformalKillingTensor2 (g.symmCovDerivOneForm (L₁ 0)) ∧
      IsConstrainedQFI g (0 : EuclideanSpace ℝ (Fin 4) → ℝ) 1 (geodesicQfiTypeOne g 2 C₀ L₁ G) ∧
      ∃ (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (v : TangentSpace I x),
        g x v v = 2 ∧ geodesicQfiTypeOne g 2 C₀ L₁ G t x v ≠ 0 := by
  intro I g e0 C₀ X₀ L₁ G
  have hckt₀ : g.IsConformalKillingTensor2With X₀ C₀ := by
    have hid :=
      ContMDiffNondegenerateMetric.isHomotheticFieldWith_minkowskiMetric4_id
        |>.isConformalKillingFieldWith
    have h1 := g.isConformalKillingTensor2With_symmProductOneForm hid
      (ContMDiffNondegenerateMetric.isConformalKillingFieldWith_minkowskiMetric4_const e0)
    have hC₀_eq : C₀ = ContMDiffNondegenerateMetric.symmProductOneForm
        (fun y ↦ minkowskiMetric4 y (y : TangentSpace I y))
        (fun y ↦ minkowskiMetric4 y (e0 : TangentSpace I y)) := properCKTMinkowski4_def
    rw [hC₀_eq]
    refine h1.congr fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
    simp only [one_smul, Pi.zero_apply, zero_smul, add_zero, X₀, minkBeta_apply]; rfl
  have hsmoothG : ContMDiff I 𝓘(ℝ) ∞ G :=
    ((contDiff_const.mul (minkowskiBilin4CLM e0).contDiff).sub
      ((contDiff_const.mul (minkowskiBilin4CLM e0).contDiff).mul
        (minkowskiBilin4CLM.isBoundedBilinearMap.contDiff.comp
          (contDiff_id.prodMk contDiff_id)))).contMDiff
  have hcond : IsNonNullTypeOneCondition g 1 2 C₀ X₀ L₁ G :=
    { E₀_ne := one_ne_zero
      smoothL := fun k ↦ by fin_cases k; exacts [contMDiff_minkPropOneForm, contMDiff_minkBeta]
      smoothG := hsmoothG
      ckt₀ := hckt₀
      kt_top := fun _ ↦ by
        change g.IsKillingTensor2 (g.symmCovDerivOneForm minkBeta)
        rw [minkowskiMetric4_symmCovDerivOneForm_minkBeta]
        exact g.isKillingTensor2_zero
      ckt_rec := fun k hk ↦ by
        fin_cases k
        · have hL0 : L₁ ⟨0, by omega⟩ = minkPropOneForm := rfl
          have hL1 : L₁ ⟨0 + 1, hk⟩ = minkBeta := rfl
          dsimp only
          rw [hL0, hL1,
            show (((0 : ℕ) : ℝ) + 1) * (2 * (((0 : ℕ) : ℝ) + 1) + 1) / 1 = 3 by norm_num]
          exact isConformalKillingTensor2With_symmCovDerivOneForm_minkPropOneForm
        · exact False.elim (Nat.not_lt.mpr (le_refl 2) hk)
      cond_G := fun x u ↦ by
        let G₁ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ -2 * minkowskiBilin4CLM e0 y
        let G₂₁ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ (1 / 2 : ℝ) * minkowskiBilin4CLM e0 y
        let G₂₂ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ minkowskiBilin4CLM y y
        have hG1 : HasFDerivAt G₁ ((-2 : ℝ) • minkowskiBilin4CLM e0) x :=
          (minkowskiBilin4CLM e0).hasFDerivAt.const_mul (-2 : ℝ)
        have hG2 := ((minkowskiBilin4CLM e0).hasFDerivAt.const_mul (1 / 2 : ℝ)).mul
          (minkowskiBilin4CLM_self_hasFDerivAt x)
        have hG_fderiv : HasFDerivAt (G₁ - G₂₁ * G₂₂) _ x := hG1.sub hG2
        have hGe : G = G₁ - G₂₁ * G₂₂ := funext fun y ↦ by dsimp [G, G₁, G₂₁, G₂₂]
        rw [mvfderiv_eq_fderiv, hGe, hG_fderiv.fderiv]
        simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply, smul_eq_mul,
          Nat.zero_lt_succ, ↓reduceDIte]
        change -2 * minkowskiBilin4CLM e0 (NormedSpace.fromTangentSpace x u) -
            (1 / 2 * minkowskiBilin4CLM e0 x *
                (2 * minkowskiBilin4CLM x (NormedSpace.fromTangentSpace x u)) +
              minkowskiBilin4CLM x x *
                (1 / 2 * minkowskiBilin4CLM e0 (NormedSpace.fromTangentSpace x u))) =
          -2 * 1 * minkBeta x u - minkPropOneForm x u
        simp only [minkBeta_apply, minkPropOneForm_apply]; ring }
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 1
  let e2 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 2
  let e3 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 3
  let v₀ : TangentSpace I e0 := (NormedSpace.fromTangentSpace e0).symm (e0 + e1 + e2 + e3)
  have hv₀ : g e0 v₀ v₀ = 2 := by
    simp only [g, minkowskiMetric4_apply, v₀, ContinuousLinearEquiv.apply_symm_apply,
      minkowskiBilin4CLM_apply]
    simp [e0, e1, e2, e3]; norm_num
  have hne : geodesicQfiTypeOne g 2 C₀ L₁ G 0 e0 v₀ ≠ 0 := by
    let xT : TangentSpace I e0 := (NormedSpace.fromTangentSpace e0).symm e0
    rw [geodesicQfiTypeOne_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, zero_add, mul_one, mul_zero, pow_one,
      C₀, G, properCKTMinkowski4_apply]
    rw [show (0 : ℝ) ^ (2 * (0 + 1)) = 0 by norm_num,
      show (0 : ℝ) ^ (2 * (1 + 1)) = 0 by norm_num,
      show (0 : ℝ) ^ (2 + 1) = 0 by norm_num]
    simp only [zero_div, zero_mul]
    change -(0 + 0 : ℝ) +
        (1 / 2 : ℝ) * (minkowskiMetric4 e0 xT v₀ * minkowskiMetric4 e0 xT v₀ +
          minkowskiMetric4 e0 xT v₀ * minkowskiMetric4 e0 xT v₀) + (0 + 0) +
        (-2 * minkowskiBilin4CLM e0 e0 -
          1 / 2 * minkowskiBilin4CLM e0 e0 * minkowskiBilin4CLM e0 e0) ≠
      0
    simp only [minkowskiMetric4_apply, xT, v₀, ContinuousLinearEquiv.apply_symm_apply,
      minkowskiBilin4CLM_apply]
    simp [e0, e1, e2, e3]; norm_num
  exact ⟨hcond, isProperConformalKillingTensor2_properCKTMinkowski4,
    isProperConformalKillingTensor2_symmCovDerivOneForm_minkPropOneForm,
    hcond.isConstrainedQFI, ⟨0, e0, v₀, hv₀, hne⟩⟩

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo12`) `ℓ = 1 > 0` Non-KT Type 2 Witness on 4D
Minkowski Spacetime**: exhibits a nontrivial conserved `geodesicQfiTypeTwo` at `E₀ = 1`, `ℓ = 1`
in which `L_{(0)(a;b)}` is a proper CKT (not a Killing tensor). -/
theorem nonNullTypeTwo_properCKT_degOne_witness :
    let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    let g := minkowskiMetric4
    let L₂ : Fin 2 → (x : EuclideanSpace ℝ (Fin 4)) → TangentSpace I x →L[ℝ] ℝ :=
      ![minkPropOneForm, (3 : ℝ) • minkBeta]
    IsNonNullTypeTwoCondition g 1 1 L₂ ∧
      g.IsProperConformalKillingTensor2 (g.symmCovDerivOneForm (L₂ 0)) ∧
      IsConstrainedQFI g (0 : EuclideanSpace ℝ (Fin 4) → ℝ) 1 (geodesicQfiTypeTwo g 1 L₂) ∧
      ∃ (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (v : TangentSpace I x),
        g x v v = 2 ∧ geodesicQfiTypeTwo g 1 L₂ t x v ≠ 0 := by
  intro I g L₂
  have hcond : IsNonNullTypeTwoCondition g 1 1 L₂ :=
    { E₀_ne := one_ne_zero
      smoothL := fun k ↦ by
        fin_cases k
        · exact contMDiff_minkPropOneForm
        · exact (contMDiff_const (c := (3 : ℝ))).smul_section contMDiff_minkBeta
      kt_top := by
        have h0 : g.symmCovDerivOneForm ((3 : ℝ) • minkBeta) = 0 := funext fun x ↦ by
          ext u v
          rw [g.symmCovDerivOneForm_const_smul, minkowskiMetric4_symmCovDerivOneForm_minkBeta]
          simp
        change g.IsKillingTensor2 (g.symmCovDerivOneForm ((3 : ℝ) • minkBeta))
        rw [h0]
        exact g.isKillingTensor2_zero
      ckt_rec := fun k hk ↦ by
        fin_cases k
        · have hL0 : L₂ ⟨0, by omega⟩ = minkPropOneForm := rfl
          have hL1 : L₂ ⟨0 + 1, Nat.succ_lt_succ hk⟩ = (3 : ℝ) • minkBeta := rfl
          dsimp only
          rw [hL0, hL1,
            show (((0 : ℕ) : ℝ) + 1) * (2 * ((0 : ℕ) : ℝ) + 1) / 1 = 1 by norm_num, one_smul]
          exact isConformalKillingTensor2With_symmCovDerivOneForm_minkPropOneForm
        · exact False.elim (Nat.not_lt.mpr (le_refl 1) hk) }
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 1
  let e2 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 2
  let e3 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 3
  let v₀ : TangentSpace I e0 := (NormedSpace.fromTangentSpace e0).symm (e0 + e1 + e2 + e3)
  have hv₀ : g e0 v₀ v₀ = 2 := by
    simp only [g, minkowskiMetric4_apply, v₀, ContinuousLinearEquiv.apply_symm_apply,
      minkowskiBilin4CLM_apply]
    simp [e0, e1, e2, e3]; norm_num
  have hne : geodesicQfiTypeTwo g 1 L₂ 0 e0 v₀ ≠ 0 := by
    rw [geodesicQfiTypeTwo_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, mul_zero, zero_add, pow_zero, pow_one, one_mul, Nat.cast_zero,
      div_one, zero_mul, neg_zero, add_zero, Fin.val_one, mul_one, zero_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, L₂, Matrix.cons_val_zero, minkPropOneForm_apply,
      v₀, ContinuousLinearEquiv.apply_symm_apply]
    rw [minkowskiBilin4CLM_apply, minkowskiBilin4CLM_apply]
    simp [e0, e1, e2, e3]; norm_num
  exact ⟨hcond, isProperConformalKillingTensor2_symmCovDerivOneForm_minkPropOneForm,
    hcond.isConstrainedQFI, ⟨0, e0, v₀, hv₀, hne⟩⟩

end MinkowskiWitnesses

section ConstantCurvatureExpWitness

/-- The open half-plane `{(x, y) : ℝ × ℝ | 0 < x + y}` inside `constCurvDomain`. -/
def Upos : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | 0 < p.1 + p.2}, isOpen_lt continuous_const (continuous_fst.add continuous_snd)⟩

theorem Upos_def :
    Upos = ⟨{p : ℝ × ℝ | 0 < p.1 + p.2},
      isOpen_lt continuous_const (continuous_fst.add continuous_snd)⟩ := (rfl)

@[simp, grind =] theorem mem_Upos_iff (p : ℝ × ℝ) : p ∈ Upos ↔ 0 < p.1 + p.2 := Iff.rfl

/-- Test 1-form `L_a = (1 / 2) ∂_a (1 / (x + y)) = (-1 / (2 (x + y)²)) (dx + dy)` on `Upos`. -/
def expTestOneForm (p : Upos) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ :=
  (-1 / (2 * (p.1.1 + p.1.2) ^ 2)) •
    ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (offDiagCoord p).toContinuousLinearMap)

theorem expTestOneForm_def (p : Upos) :
    expTestOneForm p = (-1 / (2 * (p.1.1 + p.1.2) ^ 2)) •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (offDiagCoord p).toContinuousLinearMap) := (rfl)

@[simp, grind =] theorem expTestOneForm_apply (p : Upos) (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    expTestOneForm p u =
      (-1 / (2 * (p.1.1 + p.1.2) ^ 2)) * ((offDiagCoord p u).1 + (offDiagCoord p u).2) := by
  simp [expTestOneForm_def, smul_eq_mul]; ring

private lemma expTestOneForm_eq_metric_vec (p : Upos) (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    expTestOneForm p u =
      constCurvMetric 1 one_ne_zero Upos (fun q ↦ ((mem_Upos_iff q.1).1 q.2).ne') p
        (offDiagVecField Upos (fun _ ↦ ((-1 / 2 : ℝ), (-1 / 2 : ℝ))) p) u := by
  rw [expTestOneForm_apply, constCurvMetric_apply, offDiagCoord_offDiagVecField]
  have hne : p.1.1 + p.1.2 ≠ 0 := ((mem_Upos_iff p.1).1 p.2).ne'
  field_simp [hne]; ring

private lemma contMDiff_expTestOneForm :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ)) ∞
      (fun p : Upos ↦ TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) p (expTestOneForm p)) := by
  let g := constCurvMetric 1 one_ne_zero Upos (fun p ↦ ((mem_Upos_iff p.1).1 p.2).ne')
  let X := offDiagVecField Upos (fun _ ↦ ((-1 / 2 : ℝ), (-1 / 2 : ℝ)))
  have hX : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (T% X) :=
    contMDiff_offDiagVecField_iff.2 contMDiff_const
  have hgX := g.contMDiff.clm_bundle_apply hX
  have heq : (fun p : Upos ↦ TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ)
      (E := fun q : Upos ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ] ℝ) p (g p (X p))) =
      fun p : Upos ↦ TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) p (expTestOneForm p) := by
    funext p
    congr 1
    ext u
    exact (expTestOneForm_eq_metric_vec p u).symm
  rwa [heq] at hgX

/-- For `g = constCurvMetric 1` on `Upos`, `L_{(a;b)} = (1 / (x + y)) g_{ab}` for
`L = expTestOneForm`. -/
theorem symmCovDerivOneForm_expTestOneForm (p : Upos)
    (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (constCurvMetric 1 one_ne_zero Upos
          (fun q ↦ ((mem_Upos_iff q.1).1 q.2).ne')).symmCovDerivOneForm
        expTestOneForm p u v =
      (1 / (p.1.1 + p.1.2)) *
        constCurvMetric 1 one_ne_zero Upos (fun q ↦ ((mem_Upos_iff q.1).1 q.2).ne') p u v := by
  let hU : ∀ q : Upos, q.1.1 + q.1.2 ≠ 0 := fun q ↦ ((mem_Upos_iff q.1).1 q.2).ne'
  let g := constCurvMetric 1 one_ne_zero Upos hU
  let X := offDiagVecField Upos (fun _ ↦ ((-1 / 2 : ℝ), (-1 / 2 : ℝ)))
  have hL : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ))
      (fun q : Upos ↦ TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) q (expTestOneForm q)) p :=
    (contMDiff_expTestOneForm p).mdifferentiableAt (by simp)
  have hsharp : (fun q : Upos ↦ g.sharp q (expTestOneForm q)) = X := by
    funext q; symm; rw [g.eq_sharp_iff]
    intro w; exact (expTestOneForm_eq_metric_vec q w).symm
  have hX_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent (T% X) p :=
    ((contMDiff_offDiagVecField_iff.2 contMDiff_const) p).mdifferentiableAt (by simp)
  have hcov (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
      g.leviCivitaConnection X p w = (1 / (p.1.1 + p.1.2)) • w := by
    apply (offDiagCoord p).injective
    dsimp only [g]
    rw [constCurvMetric_def, offDiagCoord_leviCivitaConnection_offDiagConformalMetric hX_md w,
      partialXOn_constCurvF 1 hU, partialYOn_constCurvF 1 hU, constCurvF_def]
    have hconst : (fun q : Upos ↦ (offDiagCoord q (X q)).1) = fun _ ↦ (-1 / 2 : ℝ) := by
      funext q; simp [X]
    have hconst2 : (fun q : Upos ↦ (offDiagCoord q (X q)).2) = fun _ ↦ (-1 / 2 : ℝ) := by
      funext q; simp [X]
    rw [hconst, hconst2, mvfderiv_const,
      show offDiagCoord p (X p) = (-1 / 2, -1 / 2) from offDiagCoord_offDiagVecField Upos _ p]
    simp only [zero_apply, zero_add]
    have hne : p.1.1 + p.1.2 ≠ 0 := hU p
    rw [map_smul]
    apply Prod.ext
    · change -2 * 1 / (p.1.1 + p.1.2) ^ 3 / (1 / (p.1.1 + p.1.2) ^ 2) *
          (offDiagCoord p w).1 * (-1 / 2) =
        (1 / (p.1.1 + p.1.2)) * (offDiagCoord p w).1
      field_simp [hne]
    · change -2 * 1 / (p.1.1 + p.1.2) ^ 3 / (1 / (p.1.1 + p.1.2) ^ 2) *
          (offDiagCoord p w).2 * (-1 / 2) =
        (1 / (p.1.1 + p.1.2)) * (offDiagCoord p w).2
      field_simp [hne]
  rw [g.symmCovDerivOneForm_eq_half_lieDerivMetric hL u v, g.lieDerivMetric_apply, hsharp,
    hcov u, hcov v, map_smul, _root_.smul_apply, smul_eq_mul, map_smul, smul_eq_mul]
  ring

/-- `g.symmCovDerivOneForm expTestOneForm` is a second-order CKT of `constCurvMetric 1` on
`Upos` with associated 1-form `2 • expTestOneForm`. -/
theorem isConformalKillingTensor2With_symmCovDerivOneForm_expTestOneForm :
    let g := constCurvMetric 1 one_ne_zero Upos (fun q ↦ ((mem_Upos_iff q.1).1 q.2).ne')
    g.IsConformalKillingTensor2With ((2 : ℝ) • expTestOneForm)
      (g.symmCovDerivOneForm expTestOneForm) := by
  intro g
  let φ : Upos → ℝ := fun p ↦ 1 / (p.1.1 + p.1.2)
  have hφ_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ φ := fun p ↦ by
    have hc : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ 1 / (z.1 + z.2)) p.1 :=
      contDiffAt_const.div (contDiffAt_fst.add contDiffAt_snd) ((mem_Upos_iff p.1).1 p.2).ne'
    exact hc.contMDiffAt.comp p (contMDiff_subtype_val p)
  have hckt := g.isConformalKillingTensor2With_smul_metric hφ_sm
  have heq : (fun p : Upos ↦ φ p • g p) = g.symmCovDerivOneForm expTestOneForm := by
    funext p; ext u v
    simp only [_root_.smul_apply, smul_eq_mul, φ]
    exact (symmCovDerivOneForm_expTestOneForm p u v).symm
  rw [heq] at hckt
  refine hckt.congr fun p ↦ ContinuousLinearMap.ext fun u ↦ ?_
  have hne : p.1.1 + p.1.2 ≠ 0 := ((mem_Upos_iff p.1).1 p.2).ne'
  have hsum : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 + z.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) p.1 :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt p.1 hsum
  have hφ_eq : φ = ((fun r : ℝ ↦ r⁻¹) ∘ fun z : ℝ × ℝ ↦ z.1 + z.2) ∘ Subtype.val :=
    funext fun q ↦ one_div _
  rw [hφ_eq, mvfderiv_comp_val_of_hasFDerivAt hinv u]
  simp only [smul_apply, add_apply, smul_eq_mul, Pi.smul_apply, _root_.smul_apply,
    expTestOneForm_apply]
  change -((p.1.1 + p.1.2) ^ 2)⁻¹ * ((offDiagCoord p u).1 + (offDiagCoord p u).2) =
    2 * (-1 / (2 * (p.1.1 + p.1.2) ^ 2) * ((offDiagCoord p u).1 + (offDiagCoord p u).2))
  field_simp [hne]

/-- **Proposition 4 (`pro.E.nonzero`, `eq.congeo11.1`--`eq.congeo13`) Non-KT Exponential and
Simultaneous Linear-Independence Witness on Constant-Curvature 2D Lorentzian Spacetime**:
for `k = 1`, `E₀ = 1`, `λ = 2` on `Upos`, `expTestOneForm` satisfies `IsNonNullExponentialCondition`
with `L_{(a;b)}` a proper CKT (not a Killing tensor), yields a conserved `geodesicQfiExponential`,
and together with Type 1 (`ℓ = 0`, `C₀ = g`) and Type 2 (`ℓ = 0`, `L₂ = ![g(constCurvKV₃)]`) is
`ℝ`-linearly independent on the energy shell `g(v, v) = 2`. -/
theorem nonNullExponential_properCKT_and_linearIndependent_witness :
    let g := constCurvMetric 1 one_ne_zero Upos (fun p ↦ ((mem_Upos_iff p.1).1 p.2).ne')
    let L₁ : Fin 0 → (p : Upos) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ := Fin.elim0
    let L₂ : Fin 1 → (p : Upos) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ :=
      ![fun p ↦ g p (constCurvKV₃ Upos p)]
    IsNonNullTypeOneCondition g 1 0 g 0 L₁ 0 ∧
      IsNonNullTypeTwoCondition g 1 0 L₂ ∧
      IsNonNullExponentialCondition g 1 2 expTestOneForm ∧
      g.IsProperConformalKillingTensor2 (g.symmCovDerivOneForm expTestOneForm) ∧
      IsConstrainedQFI g (0 : Upos → ℝ) 1 (geodesicQfiTypeOne g 0 g L₁ 0) ∧
      IsConstrainedQFI g (0 : Upos → ℝ) 1 (geodesicQfiTypeTwo g 0 L₂) ∧
      IsConstrainedQFI g (0 : Upos → ℝ) 1 (geodesicQfiExponential g 2 expTestOneForm) ∧
      LinearIndependent ℝ
        ![fun p : {p : ℝ × Σ x : Upos, TangentSpace 𝓘(ℝ, ℝ × ℝ) x // g p.2.1 p.2.2 p.2.2 = 2} ↦
            geodesicQfiTypeOne g 0 g L₁ 0 p.1.1 p.1.2.1 p.1.2.2,
          fun p ↦ geodesicQfiTypeTwo g 0 L₂ p.1.1 p.1.2.1 p.1.2.2,
          fun p ↦ geodesicQfiExponential g 2 expTestOneForm p.1.1 p.1.2.1 p.1.2.2] := by
  intro g L₁ L₂
  have hT1 : IsNonNullTypeOneCondition g 1 0 g 0 L₁ 0 :=
    { E₀_ne := one_ne_zero
      smoothL := fun k ↦ Fin.elim0 k
      smoothG := contMDiff_const
      ckt₀ := (g.isKillingTensor2_iff g).1 g.isKillingTensor2_metric
      kt_top := fun h0 ↦ (Nat.not_lt_zero 0 h0).elim
      ckt_rec := fun k ↦ Fin.elim0 k
      cond_G := fun x u ↦ by simp }
  have hKV₃_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (T% (constCurvKV₃ Upos)) := by
    rw [show constCurvKV₃ Upos = offDiagVecField Upos (fun _ ↦ ((-1 : ℝ), (1 : ℝ))) from
      funext fun p ↦ (constCurvKV₃_def Upos p).trans (offDiagCKVField_def Upos _ _ p)]
    exact contMDiff_offDiagVecField_iff.2 contMDiff_const
  have hL₂_0_sm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] ℝ)) ∞
      (fun p : Upos ↦ TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) p (L₂ 0 p)) :=
    g.contMDiff.clm_bundle_apply hKV₃_sm
  have hL₂_0_symm : g.symmCovDerivOneForm (L₂ 0) = 0 := by
    have hkill := isKillingField_constCurvKV₃ one_ne_zero
      (fun p : Upos ↦ ((mem_Upos_iff p.1).1 p.2).ne')
    have hckv := (g.isConformalKillingFieldWith_zero_iff (constCurvKV₃ Upos)).2 ⟨hKV₃_sm, hkill⟩
    have hsym := ((g.isConformalKillingFieldWith_iff_symmCovDerivOneForm 0 (constCurvKV₃ Upos)).1
      hckv).2
    funext p; ext u v
    have h1 := congr($(hsym p) u v)
    simpa [L₂] using h1
  have hT2 : IsNonNullTypeTwoCondition g 1 0 L₂ :=
    { E₀_ne := one_ne_zero
      smoothL := fun k ↦ by rw [Fin.eq_zero k]; exact hL₂_0_sm
      kt_top := by
        rw [show Fin.last 0 = (0 : Fin 1) from rfl, hL₂_0_symm]
        exact g.isKillingTensor2_zero
      ckt_rec := fun k hk ↦ (Nat.not_lt_zero k.1 hk).elim }
  have hExp : IsNonNullExponentialCondition g 1 2 expTestOneForm :=
    { E₀_ne := one_ne_zero
      lam_ne := two_ne_zero
      smoothL := contMDiff_expTestOneForm
      ckt_L := by
        rw [show ((2 : ℝ) ^ 2 / (2 * 1)) = (2 : ℝ) by norm_num]
        exact isConformalKillingTensor2With_symmCovDerivOneForm_expTestOneForm }
  let p₀ : Upos := ⟨(1, 0), by norm_num⟩
  let u₀ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p₀ := offDiagPartialX Upos p₀
  have hprop : g.IsProperConformalKillingTensor2 (g.symmCovDerivOneForm expTestOneForm) := by
    refine ⟨(2 : ℝ) • expTestOneForm,
      isConformalKillingTensor2With_symmCovDerivOneForm_expTestOneForm, fun h0 ↦ ?_⟩
    have hv := congrArg (fun f : (p : Upos) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ ↦
      f p₀ u₀) h0
    simp only [Pi.smul_apply, _root_.smul_apply, smul_eq_mul, expTestOneForm_apply,
      Pi.zero_apply, zero_apply, u₀, offDiagCoord_offDiagPartialX] at hv
    norm_num [p₀] at hv
  let v₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p₀ := (offDiagCoord p₀).symm (1, 1)
  let v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p₀ := (offDiagCoord p₀).symm (2, 1 / 2)
  have hv₁ : g p₀ v₁ v₁ = 2 * 1 := by
    simp only [g, constCurvMetric_apply, v₁, offDiagCoord_symm_apply]; norm_num [p₀]
  have hv₂ : g p₀ v₂ v₂ = 2 * 1 := by
    simp only [g, constCurvMetric_apply, v₂, offDiagCoord_symm_apply]; norm_num [p₀]
  have h1 : geodesicQfiTypeOne g 0 g L₁ 0 0 p₀ v₁ ≠ 0 := by
    simp [geodesicQfiTypeOne_apply, hv₁]
  have h2 : geodesicQfiTypeTwo g 0 L₂ 0 p₀ v₂ ≠ 0 := by
    rw [geodesicQfiTypeTwo_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, mul_zero, zero_add, pow_zero, pow_one, one_mul, Nat.cast_zero,
      div_one, zero_mul, neg_zero, L₂, Matrix.cons_val_zero, g, constCurvMetric_apply,
      offDiagCoord_constCurvKV₃, v₂, offDiagCoord_symm_apply]
    norm_num [p₀]
  have h3 : geodesicQfiExponential g 2 expTestOneForm 0 p₀ v₁ ≠ 0 := by
    rw [geodesicQfiExponential_apply, symmCovDerivOneForm_expTestOneForm, hv₁]
    simp only [mul_zero, Real.exp_zero, one_mul, expTestOneForm_apply, v₁,
      offDiagCoord_symm_apply]
    norm_num [p₀]
  have hli := linearIndependent_nonNullGeodesicQfi g (E₀ := 1) two_ne_zero
    ⟨0, p₀, v₁, hv₁, h1⟩ ⟨0, p₀, v₂, hv₂, h2⟩ ⟨0, p₀, v₁, hv₁, h3⟩
  refine ⟨hT1, hT2, hExp, hprop, hT1.isConstrainedQFI, hT2.isConstrainedQFI,
    hExp.isConstrainedQFI, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply Fintype.linearIndependent_iff.1 hli c
  ext ⟨⟨t, ⟨x, v⟩⟩, hv⟩
  have hv' : g x v v = 2 := by simpa only [mul_one] using hv
  simpa only [Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
    congrFun hc ⟨(t, ⟨x, v⟩), hv'⟩

end ConstantCurvatureExpWitness

end Papers.arxiv_2209_04700
