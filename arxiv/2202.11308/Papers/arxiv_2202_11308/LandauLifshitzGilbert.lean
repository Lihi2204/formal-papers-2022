module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Guo Liu, Zibu Liu, "Convergence of
   Oja's online principal component flow", arXiv:2202.11308, https://arxiv.org/abs/2202.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Landau–Lifshitz–Gilbert Equations and the Bárta–Chill–Fašangová Metric

Formalization of Sections 3.1, 3.2 (Proposition 3.1), and 4.2 (Definition 4.1 and Proposition 4.2)
of Jian-Guo Liu and Zibu Liu, *Convergence of Oja's online principal component flow*
(`arXiv:2202.11308`).

## Main declarations

- `llgR3Field`, `dotProduct_cross_right`, `dotProduct_cross_cross_eq_neg_normSq`,
  `dotProduct_cross_cross_eq_sub`: the Landau–Lifshitz–Gilbert (LLG) vector field in `ℝ³`,
  `-γ • (m ⨯₃ h) - lam • (m ⨯₃ (m ⨯₃ h))`, and perpendicularity/triple-product identities.
- `llgR3_energy_hasDerivAt`, `llgR3_energy_deriv_nonpos`,
  `llgR3_energy_conserved_of_zero_damping`, `llgR3_norm_sq_hasDerivAt`,
  `llgR3_norm_eq_of_hasDerivAt`, `llgR3_mem_sphere_of_hasDerivAt`: energy dissipation,
  Hamiltonian energy conservation at `lam = 0`, and `S²`/sphere invariance in `ℝ³`.
- `llgHamiltonian`, `llgManifoldField`: the Hamiltonian tangent vector field
  `\widehat{\dot{m}_1} = ‖∇_g ℰ‖² v - ⟨∇_g ℰ, v⟩_g ∇_g ℰ` and generalized manifold LLG vector
  field `\widehat{\dot{m}_1} - ∇_g ℰ`.
- `inner_mgradient_llgHamiltonian`, `llgManifold_energy_hasDerivAt`,
  `llgManifold_energy_deriv_nonpos`, `llgManifold_globalFlow_invariance_and_dissipation`:
  orthogonality of the Hamiltonian term, energy dissipation along arbitrary LLG curves, and
  global flow invariance on compact Riemannian manifolds (Proposition 3.1).
- `IsStrictLyapunovField`, `nonEquilibriaSet`, `nonEquilibriaOpens`: strict Lyapunov condition
  (Definition 4.1) and the open non-equilibrium locus `{Q | F Q ≠ 0}`.
- `bartaProjKer`, `bartaProjField`: kernel-plus-field direct-sum projections on
  `nonEquilibriaOpens`.
- `bartaMetric`, `bartaMetric_inner_field`, `bartaMetric_mgradient`, `exists_bartaMetric`:
  explicit `ContMDiffRiemannianMetric` construction of Bárta–Chill–Fašangová making
  `F = -∇_{\tilde g} ℰ` on `{Q | F Q ≠ 0}` (Proposition 4.2).

## Source correspondence

- Equations `\eqref{eq:LLG}` and `\eqref{369-373}`–`\eqref{377-380}` (Section 3.1):
  `llgR3Field`, `dotProduct_cross_right`, `dotProduct_cross_cross_eq_neg_normSq`,
  `dotProduct_cross_cross_eq_sub`, `llgR3_energy_hasDerivAt`, `llgR3_energy_deriv_nonpos`,
  `llgR3_energy_conserved_of_zero_damping`, `llgR3_norm_sq_hasDerivAt`,
  `llgR3_mem_sphere_of_hasDerivAt`.
- Equations `\eqref{def:Hamiltonian}`, `\eqref{eq:0}`, `\eqref{eq:LLGonM}`, and Proposition 3.1
  (, `\eqref{eq:energydissipation}`, Section 3.2):
  `llgHamiltonian`, `inner_mgradient_llgHamiltonian`, `llgManifoldField`,
  `llgManifold_energy_hasDerivAt`, `llgManifold_globalFlow_invariance_and_dissipation`.
- Definition 4.1, decomposition `\eqref{eq:decomp}`, and
  Proposition 4.2 (, `\eqref{def:gtilde}`, Section 4.2):
  `IsStrictLyapunovField`, `nonEquilibriaOpens`, `bartaProjKer`, `bartaProjField`,
  `bartaMetric`, `bartaMetric_inner_field`, `bartaMetric_mgradient`, `exists_bartaMetric`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter Set Topology
open scoped Bundle ContDiff InnerProductSpace Manifold Matrix

namespace Papers.arxiv_2202_11308

section LLGR3

/-- The Landau–Lifshitz–Gilbert vector field in `ℝ³` (`\eqref{eq:LLG}`):
`-γ • (m ⨯₃ h) - lam • (m ⨯₃ (m ⨯₃ h))`. -/
def llgR3Field (γ lam : ℝ) (h m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -γ • (m ⨯₃ h) - lam • (m ⨯₃ (m ⨯₃ h))

theorem llgR3Field_def (γ lam : ℝ) (h m : Fin 3 → ℝ) :
    llgR3Field γ lam h m = -γ • (m ⨯₃ h) - lam • (m ⨯₃ (m ⨯₃ h)) := by rw [llgR3Field]

@[simp]
theorem llgR3Field_zero_damping (γ : ℝ) (h m : Fin 3 → ℝ) :
    llgR3Field γ 0 h m = -γ • (m ⨯₃ h) := by simp [llgR3Field]

@[simp]
theorem llgR3Field_zero_field (γ lam : ℝ) (m : Fin 3 → ℝ) :
    llgR3Field γ lam 0 m = 0 := by simp [llgR3Field]

/-- The cross product `m ⨯₃ h` is orthogonal to `h`. -/
theorem dotProduct_cross_right (m h : Fin 3 → ℝ) : (m ⨯₃ h) ⬝ᵥ h = 0 := by
  rw [dotProduct_comm, dot_cross_self]

/-- The vector triple-product inner product `h ⬝ᵥ (m ⨯₃ (m ⨯₃ h)) = -((m ⨯₃ h) ⬝ᵥ (m ⨯₃ h))`. -/
theorem dotProduct_cross_cross_eq_neg_normSq (m h : Fin 3 → ℝ) :
    h ⬝ᵥ (m ⨯₃ (m ⨯₃ h)) = -((m ⨯₃ h) ⬝ᵥ (m ⨯₃ h)) := by
  rw [← triple_product_permutation (m ⨯₃ h) h m, ← cross_anticomm m h, dotProduct_neg]

/-- Expansion `h ⬝ᵥ (m ⨯₃ (m ⨯₃ h)) = -((m ⬝ᵥ m) * (h ⬝ᵥ h) - (m ⬝ᵥ h) ^ 2)`. -/
theorem dotProduct_cross_cross_eq_sub (m h : Fin 3 → ℝ) :
    h ⬝ᵥ (m ⨯₃ (m ⨯₃ h)) = -((m ⬝ᵥ m) * (h ⬝ᵥ h) - (m ⬝ᵥ h) ^ 2) := by
  rw [dotProduct_cross_cross_eq_neg_normSq, cross_dot_cross, dotProduct_comm h m, sq]

/-- The LLG vector field in `ℝ³` is orthogonal to `m`. -/
theorem dotProduct_self_llgR3Field (γ lam : ℝ) (h m : Fin 3 → ℝ) :
    m ⬝ᵥ llgR3Field γ lam h m = 0 := by
  rw [llgR3Field_def, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dot_self_cross, dot_self_cross]
  ring

/-- Inner product of the effective field `h` with the LLG vector field:
`h ⬝ᵥ llgR3Field γ lam h m = lam * ((m ⨯₃ h) ⬝ᵥ (m ⨯₃ h))`. -/
theorem dotProduct_field_llgR3Field (γ lam : ℝ) (h m : Fin 3 → ℝ) :
    h ⬝ᵥ llgR3Field γ lam h m = lam * ((m ⨯₃ h) ⬝ᵥ (m ⨯₃ h)) := by
  rw [llgR3Field_def, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dot_cross_self, dotProduct_cross_cross_eq_neg_normSq]
  ring

/-- The Euclidean dissipative cross-product pairing is non-positive:
`h.ofLp ⬝ᵥ (m.ofLp ⨯₃ (m.ofLp ⨯₃ h.ofLp)) = -‖WithLp.toLp 2 (m.ofLp ⨯₃ h.ofLp)‖ ^ 2 ≤ 0`. -/
theorem inner_toLp_cross_cross_nonpos (m h : EuclideanSpace ℝ (Fin 3)) :
    h.ofLp ⬝ᵥ (m.ofLp ⨯₃ (m.ofLp ⨯₃ h.ofLp)) ≤ 0 := by
  rw [dotProduct_cross_cross_eq_neg_normSq]
  have hsq : (m.ofLp ⨯₃ h.ofLp) ⬝ᵥ (m.ofLp ⨯₃ h.ofLp) =
      ‖WithLp.toLp 2 (m.ofLp ⨯₃ h.ofLp)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [star_trivial]
  rw [hsq]; linarith [sq_nonneg ‖WithLp.toLp 2 (m.ofLp ⨯₃ h.ofLp)‖]

/-- Energy dissipation identity in `ℝ³`: along a curve solving the LLG equation with effective
field `h = -gradient F (m t)`, `(d/dt) F(m(t)) = -lam * ‖m(t) ⨯₃ (-∇F(m(t)))‖²`. -/
theorem llgR3_energy_hasDerivAt {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin 3)} {γ lam t : ℝ} (hF : DifferentiableAt ℝ F (m t))
    (hm : HasDerivAt m
      (WithLp.toLp 2 (llgR3Field γ lam (-(gradient F (m t)).ofLp) (m t).ofLp)) t) :
    HasDerivAt (F ∘ m)
      (-lam * ‖WithLp.toLp 2 ((m t).ofLp ⨯₃ (-(gradient F (m t)).ofLp))‖ ^ 2) t := by
  have hchain : HasDerivAt (F ∘ m)
      (⟪gradient F (m t),
        WithLp.toLp 2 (llgR3Field γ lam (-(gradient F (m t)).ofLp) (m t).ofLp)⟫_ℝ) t := by
    simpa [InnerProductSpace.toDual_apply_apply] using
      hF.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hm
  have hinner :
      ⟪gradient F (m t),
        WithLp.toLp 2 (llgR3Field γ lam (-(gradient F (m t)).ofLp) (m t).ofLp)⟫_ℝ =
        -lam * ‖WithLp.toLp 2 ((m t).ofLp ⨯₃ (-(gradient F (m t)).ofLp))‖ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp only [star_trivial]
    have hdot := dotProduct_field_llgR3Field γ lam (-(gradient F (m t)).ofLp) (m t).ofLp
    rw [neg_dotProduct] at hdot
    have hval : (gradient F (m t)).ofLp ⬝ᵥ
          llgR3Field γ lam (-(gradient F (m t)).ofLp) (m t).ofLp =
        -(lam * (((m t).ofLp ⨯₃ (-(gradient F (m t)).ofLp)) ⬝ᵥ
          ((m t).ofLp ⨯₃ (-(gradient F (m t)).ofLp)))) := by linarith
    rw [hval, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]; ring
  rwa [hinner] at hchain

/-- Non-positivity of the energy derivative along the LLG flow in `ℝ³` when `0 ≤ lam`. -/
theorem llgR3_energy_deriv_nonpos {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin 3)} {γ lam t : ℝ} (hlam : 0 ≤ lam)
    (hF : DifferentiableAt ℝ F (m t))
    (hm : HasDerivAt m
      (WithLp.toLp 2 (llgR3Field γ lam (-(gradient F (m t)).ofLp) (m t).ofLp)) t) :
    deriv (F ∘ m) t ≤ 0 := by
  rw [(llgR3_energy_hasDerivAt hF hm).deriv]
  nlinarith [sq_nonneg ‖WithLp.toLp 2 ((m t).ofLp ⨯₃ (-(gradient F (m t)).ofLp))‖]

/-- Hamiltonian energy conservation in `ℝ³` when the damping parameter vanishes (`lam = 0`). -/
theorem llgR3_energy_conserved_of_zero_damping {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin 3)} {γ : ℝ} (hF : ∀ t, DifferentiableAt ℝ F (m t))
    (hm : ∀ t, HasDerivAt m
      (WithLp.toLp 2 (llgR3Field γ 0 (-(gradient F (m t)).ofLp) (m t).ofLp)) t)
    (t : ℝ) : F (m t) = F (m 0) := by
  have hd : ∀ s, HasDerivAt (F ∘ m) 0 s := fun s ↦ by
    simpa using llgR3_energy_hasDerivAt (hF s) (hm s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Squared norm conservation rate in `ℝ³`: `(d/dt) ‖m(t)‖² = 0` along any LLG solution. -/
theorem llgR3_norm_sq_hasDerivAt {m : ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ → Fin 3 → ℝ}
    {γ lam t : ℝ} (hm : HasDerivAt m (WithLp.toLp 2 (llgR3Field γ lam (h t) (m t).ofLp)) t) :
    HasDerivAt (fun s ↦ ‖m s‖ ^ 2) 0 t := by
  have hsq := hm.norm_sq
  have hzero : 2 * ⟪m t, WithLp.toLp 2 (llgR3Field γ lam (h t) (m t).ofLp)⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [star_trivial, dotProduct_self_llgR3Field]
  rwa [hzero] at hsq

/-- Magnitude invariance in `ℝ³` for `t ≥ 0`: `‖m t‖ = ‖m 0‖` along any LLG solution on
`[0, ∞)`. -/
theorem llgR3_norm_eq_of_hasDerivAt {m : ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ → Fin 3 → ℝ}
    {γ lam : ℝ}
    (hm : ∀ t ≥ 0, HasDerivAt m (WithLp.toLp 2 (llgR3Field γ lam (h t) (m t).ofLp)) t)
    (t : ℝ) (ht : 0 ≤ t) : ‖m t‖ = ‖m 0‖ := by
  let g : ℝ → ℝ := fun s ↦ ‖m s‖ ^ 2 - ‖m 0‖ ^ 2
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := ContinuousOn.sub
    (fun s hs ↦ (llgR3_norm_sq_hasDerivAt (hm s hs.1)).continuousAt.continuousWithinAt)
    continuousOn_const
  have hg_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt g 0 (Set.Ici s) s := fun s hs ↦
    ((llgR3_norm_sq_hasDerivAt (hm s hs.1)).sub_const (‖m 0‖ ^ 2)).hasDerivWithinAt
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 0)
    hg_cont hg_deriv (sub_self _) (fun s _ ↦ by simp) t ⟨ht, le_refl t⟩
  have hsq : ‖m t‖ ^ 2 = ‖m 0‖ ^ 2 := sub_eq_zero.mp hzero
  nlinarith [norm_nonneg (m t), norm_nonneg (m 0)]

/-- Sphere invariance in `ℝ³`: if `m 0 ∈ Metric.sphere 0 r`, then `m t ∈ Metric.sphere 0 r` for
all `t ≥ 0`. -/
theorem llgR3_mem_sphere_of_hasDerivAt {m : ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ → Fin 3 → ℝ}
    {γ lam r : ℝ} (hm0 : m 0 ∈ Metric.sphere 0 r)
    (hm : ∀ t ≥ 0, HasDerivAt m (WithLp.toLp 2 (llgR3Field γ lam (h t) (m t).ofLp)) t)
    (t : ℝ) (ht : 0 ≤ t) : m t ∈ Metric.sphere 0 r := by
  rw [Metric.mem_sphere, dist_zero_right] at hm0 ⊢
  rw [llgR3_norm_eq_of_hasDerivAt hm t ht, hm0]

end LLGR3

section LLGManifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The Hamiltonian tangent vector field on a Riemannian manifold (`\eqref{def:Hamiltonian}`):
`\widehat{\dot{m}_1} := ‖∇_g ℰ(x)‖_g^2 • v - ⟨∇_g ℰ(x), v⟩_g • ∇_g ℰ(x)`. -/
def llgHamiltonian (ℰ : M → ℝ) (x : M) (v : TangentSpace I x) : TangentSpace I x :=
  ‖TauCeti.Manifold.mgradient I ℰ x‖ ^ 2 • v -
    inner ℝ (TauCeti.Manifold.mgradient I ℰ x) v • TauCeti.Manifold.mgradient I ℰ x

theorem llgHamiltonian_def (ℰ : M → ℝ) (x : M) (v : TangentSpace I x) :
    llgHamiltonian I ℰ x v =
      ‖TauCeti.Manifold.mgradient I ℰ x‖ ^ 2 • v -
        inner ℝ (TauCeti.Manifold.mgradient I ℰ x) v • TauCeti.Manifold.mgradient I ℰ x := by
  rw [llgHamiltonian]

@[simp]
theorem llgHamiltonian_zero (ℰ : M → ℝ) (x : M) :
    llgHamiltonian I ℰ x 0 = 0 := by simp [llgHamiltonian]

@[simp]
theorem llgHamiltonian_mgradient (ℰ : M → ℝ) (x : M) :
    llgHamiltonian I ℰ x (TauCeti.Manifold.mgradient I ℰ x) = 0 := by
  rw [llgHamiltonian_def, real_inner_self_eq_norm_sq, sub_self]

/-- Orthogonality of the Hamiltonian term to the Riemannian gradient (`\eqref{eq:0}`):
`⟨∇_g ℰ(x), \widehat{v}⟩_g = 0`. -/
theorem inner_mgradient_llgHamiltonian (ℰ : M → ℝ) (x : M) (v : TangentSpace I x) :
    inner ℝ (TauCeti.Manifold.mgradient I ℰ x) (llgHamiltonian I ℰ x v) = 0 := by
  rw [llgHamiltonian_def, inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, mul_comm, sub_self]

/-- The energy differential annihilates the Hamiltonian term: `dℰ(x)(\widehat{v}) = 0`. -/
theorem mvfderiv_llgHamiltonian (ℰ : M → ℝ) (x : M) (v : TangentSpace I x) :
    mvfderiv I ℰ x (llgHamiltonian I ℰ x v) = 0 := by
  rw [← TauCeti.Manifold.inner_mgradient, inner_mgradient_llgHamiltonian]

/-- The generalized LLG tangent vector field on a Riemannian manifold (`\eqref{eq:LLGonM}`):
`\widehat{v} - ∇_g ℰ(x)`. -/
def llgManifoldField (ℰ : M → ℝ) (x : M) (v : TangentSpace I x) : TangentSpace I x :=
  llgHamiltonian I ℰ x v - TauCeti.Manifold.mgradient I ℰ x

theorem llgManifoldField_def (ℰ : M → ℝ) (x : M) (v : TangentSpace I x) :
    llgManifoldField I ℰ x v = llgHamiltonian I ℰ x v - TauCeti.Manifold.mgradient I ℰ x := by
  rw [llgManifoldField]

@[simp]
theorem llgManifoldField_zero (ℰ : M → ℝ) (x : M) :
    llgManifoldField I ℰ x 0 = -TauCeti.Manifold.mgradient I ℰ x := by
  simp [llgManifoldField]

/-- Energy dissipation for the generalized LLG equation on a Riemannian manifold
(Proposition 3.1(ii), `\eqref{eq:energydissipation}`): along any curve solving
`\eqref{eq:LLGonM}`, `(d/dt) ℰ(m(t)) = -‖∇_g ℰ(m(t))‖_g²`. -/
theorem llgManifold_energy_hasDerivAt {ℰ : M → ℝ} {m : ℝ → M}
    {m1Dot : (x : M) → ℝ → TangentSpace I x} {t : ℝ}
    (hℰ : MDifferentiableAt I 𝓘(ℝ) ℰ (m t))
    (hm : HasMFDerivAt 𝓘(ℝ, ℝ) I m t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (llgManifoldField I ℰ (m t) (m1Dot (m t) t)))) :
    HasDerivAt (ℰ ∘ m) (-‖TauCeti.Manifold.mgradient I ℰ (m t)‖ ^ 2) t := by
  have hcomp := TauCeti.Manifold.hasDerivAt_comp_curve hℰ hm
  have hval : mvfderiv I ℰ (m t) (llgManifoldField I ℰ (m t) (m1Dot (m t) t)) =
      -‖TauCeti.Manifold.mgradient I ℰ (m t)‖ ^ 2 := by
    rw [llgManifoldField_def, map_sub, mvfderiv_llgHamiltonian, zero_sub,
      TauCeti.Manifold.mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq]
  rwa [hval] at hcomp

/-- Non-positivity of the energy derivative along any manifold LLG solution curve. -/
theorem llgManifold_energy_deriv_nonpos {ℰ : M → ℝ} {m : ℝ → M}
    {m1Dot : (x : M) → ℝ → TangentSpace I x} {t : ℝ}
    (hℰ : MDifferentiableAt I 𝓘(ℝ) ℰ (m t))
    (hm : HasMFDerivAt 𝓘(ℝ, ℝ) I m t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (llgManifoldField I ℰ (m t) (m1Dot (m t) t)))) :
    deriv (ℰ ∘ m) t ≤ 0 := by
  rw [(llgManifold_energy_hasDerivAt I hℰ hm).deriv]
  linarith [sq_nonneg ‖TauCeti.Manifold.mgradient I ℰ (m t)‖]

/-- Regularity of the Hamiltonian field `\widehat{v}`: if `M` is `C²` with a `C¹` Riemannian
metric, `ℰ` is `C²`, and `v` is a `C¹` vector field, then `x ↦ llgHamiltonian I ℰ x (v x)` is
`C¹`. -/
theorem contMDiff_llgHamiltonian [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {ℰ : M → ℝ} (hℰ : ContMDiff I 𝓘(ℝ) 2 ℰ)
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent 1
      (fun x ↦ (⟨x, llgHamiltonian I ℰ x (v x)⟩ : TangentBundle I M)) := by
  have hM2 : IsManifold I ((1 : ℕ∞ω) + 1) M := by rwa [one_add_one_eq_two]
  have hℰ2 : ContMDiff I 𝓘(ℝ) ((1 : ℕ∞ω) + 1) ℰ := by rwa [one_add_one_eq_two]
  have hgrad := TauCeti.Manifold.contMDiff_mgradient (I := I) (n := 1) hℰ2
  have hnorm := TauCeti.Manifold.contMDiff_norm_sq_mgradient (I := I) (n := 1) hℰ2
  have hinner := ContMDiff.inner_bundle (IB := I) (F := E)
    (E := fun x : M ↦ TangentSpace I x) (b := id) hgrad hv
  have h1 := ContMDiff.smul_section (I := I) (F := E)
    (V := fun x : M ↦ TangentSpace I x) hnorm hv
  have h2 := ContMDiff.smul_section (I := I) (F := E)
    (V := fun x : M ↦ TangentSpace I x) hinner hgrad
  simp only [llgHamiltonian_def]
  exact h1.sub_section h2

/-- Regularity of the manifold LLG field `x ↦ llgManifoldField I ℰ x (v x)`. -/
theorem contMDiff_llgManifoldField [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {ℰ : M → ℝ} (hℰ : ContMDiff I 𝓘(ℝ) 2 ℰ)
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff I I.tangent 1
      (fun x ↦ (⟨x, llgManifoldField I ℰ x (v x)⟩ : TangentBundle I M)) := by
  have hM2 : IsManifold I ((1 : ℕ∞ω) + 1) M := by rwa [one_add_one_eq_two]
  have hℰ2 : ContMDiff I 𝓘(ℝ) ((1 : ℕ∞ω) + 1) ℰ := by rwa [one_add_one_eq_two]
  simp only [llgManifoldField_def]
  exact ContMDiff.sub_section (I := I) (F := E) (V := fun x : M ↦ TangentSpace I x)
    (contMDiff_llgHamiltonian I hℰ hv) (TauCeti.Manifold.contMDiff_mgradient (n := 1) hℰ2)

/-- Global existence, `M`-invariance, and energy dissipation for autonomous `C¹` manifold LLG
flows on compact `C²` Riemannian manifolds without boundary (Proposition 3.1). -/
theorem llgManifold_globalFlow_invariance_and_dissipation [CompactSpace M] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {ℰ : M → ℝ} (hℰ : ContMDiff I 𝓘(ℝ) 2 ℰ)
    {m1Dot : (x : M) → TangentSpace I x}
    (hm1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, m1Dot x⟩ : TangentBundle I M)))
    (m₀ : M) :
    ∃ m : ℝ → M, m 0 = m₀ ∧
      IsMIntegralCurve m (fun x ↦ llgManifoldField I ℰ x (m1Dot x)) ∧
      (∀ t : ℝ, HasDerivAt (ℰ ∘ m) (-‖TauCeti.Manifold.mgradient I ℰ (m t)‖ ^ 2) t) ∧
      (∀ t : ℝ, 0 ≤ t → ℰ (m t) ≤ ℰ m₀) := by
  let V : (x : M) → TangentSpace I x := fun x ↦ llgManifoldField I ℰ x (m1Dot x)
  have hV := contMDiff_llgManifoldField I hℰ hm1
  have hcomplete := TauCeti.isCompleteVectorField_of_compactSpace hV
  let m : ℝ → M := fun t ↦ TauCeti.globalFlow V hV hcomplete t m₀
  have hm0 : m 0 = m₀ := (TauCeti.globalFlow V hV hcomplete).map_zero' m₀
  have hm_int := TauCeti.isMIntegralCurve_globalFlow hV hcomplete m₀
  have hm_deriv : ∀ t : ℝ,
      HasDerivAt (ℰ ∘ m) (-‖TauCeti.Manifold.mgradient I ℰ (m t)‖ ^ 2) t := fun t ↦
    llgManifold_energy_hasDerivAt I (m1Dot := fun x _ ↦ m1Dot x)
      ((hℰ (m t)).mdifferentiableAt (by simp)) ((hm_int.isMIntegralCurveAt t).hasMFDerivAt)
  have hm_anti : Antitone (ℰ ∘ m) := antitone_of_deriv_nonpos
    (fun t ↦ (hm_deriv t).differentiableAt) fun t ↦ by
      rw [(hm_deriv t).deriv]; linarith [sq_nonneg ‖TauCeti.Manifold.mgradient I ℰ (m t)‖]
  exact ⟨m, hm0, hm_int, hm_deriv,
    fun t ht ↦ by simpa [Function.comp_apply, hm0] using hm_anti ht⟩

end LLGManifold

section BartaMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀]

variable (I) in
/-- Definition 4.1: a scalar function `ℰ : M₀ → ℝ` is a strict
Lyapunov function for the tangent vector field `F` when `dℰ(Q)(F(Q)) < 0` at every
non-equilibrium point `F Q ≠ 0`. -/
def IsStrictLyapunovField (F : (x : M₀) → TangentSpace I x) (ℰ : M₀ → ℝ) : Prop :=
  ∀ Q : M₀, F Q ≠ 0 → mvfderiv I ℰ Q (F Q) < 0

theorem isStrictLyapunovField_def (F : (x : M₀) → TangentSpace I x) (ℰ : M₀ → ℝ) :
    IsStrictLyapunovField I F ℰ ↔ ∀ Q : M₀, F Q ≠ 0 → mvfderiv I ℰ Q (F Q) < 0 := by
  rw [IsStrictLyapunovField]

@[simp]
theorem isStrictLyapunovField_iff (F : (x : M₀) → TangentSpace I x) (ℰ : M₀ → ℝ) :
    IsStrictLyapunovField I F ℰ ↔ ∀ Q : M₀, F Q ≠ 0 → mvfderiv I ℰ Q (F Q) < 0 := by
  rw [IsStrictLyapunovField]

/-- The non-equilibrium locus `M := {Q ∈ M₀ | F(Q) ≠ 0}`. -/
def nonEquilibriaSet (F : (x : M₀) → TangentSpace I x) : Set M₀ :=
  {Q | F Q ≠ 0}

theorem nonEquilibriaSet_def (F : (x : M₀) → TangentSpace I x) :
    nonEquilibriaSet F = {Q | F Q ≠ 0} := by rw [nonEquilibriaSet]

@[simp]
theorem mem_nonEquilibriaSet_iff (F : (x : M₀) → TangentSpace I x) (Q : M₀) :
    Q ∈ nonEquilibriaSet F ↔ F Q ≠ 0 := by
  rw [nonEquilibriaSet_def, Set.mem_ofPred_eq]

/-- If `F` is a continuous tangent vector field on `M₀`, then the non-equilibrium set
`{Q | F Q ≠ 0}` is open. -/
theorem isOpen_nonEquilibriaSet [IsManifold I 1 M₀] (F : (x : M₀) → TangentSpace I x)
    (hF : Continuous fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀)) :
    IsOpen (nonEquilibriaSet F) := by
  rw [isOpen_iff_mem_nhds]
  intro Q₀ hQ₀
  let e := trivializationAt E (TangentSpace I : M₀ → Type _) Q₀
  have hcont_at : ContinuousAt (fun Q ↦ (e ⟨Q, F Q⟩).2) Q₀ := continuousAt_snd.comp
    ((e.continuousOn.continuousAt (e.open_source.mem_nhds
      (e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt' Q₀)))).comp hF.continuousAt)
  have hne : (e ⟨Q₀, F Q₀⟩).2 ≠ 0 := fun hz ↦ hQ₀ <| by
    apply (e.linearEquivAt ℝ Q₀ (FiberBundle.mem_baseSet_trivializationAt' Q₀)).injective
    change (e ⟨Q₀, F Q₀⟩).2 = (e ⟨Q₀, 0⟩).2
    rw [hz, (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' Q₀)).map_zero]
  refine mem_of_superset (Filter.Eventually.and
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' Q₀))
      (hcont_at.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne))) fun Q hQ hFQ ↦ ?_
  apply hQ.2; change (e ⟨Q, F Q⟩).2 = 0
  rw [hFQ]; exact (e.linear ℝ hQ.1).map_zero

/-- The non-equilibrium open submanifold `M = {Q ∈ M₀ | F(Q) ≠ 0}` as an `Opens M₀`. -/
def nonEquilibriaOpens [IsManifold I 1 M₀] (F : (x : M₀) → TangentSpace I x)
    (hF : Continuous fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀)) :
    TopologicalSpace.Opens M₀ :=
  ⟨nonEquilibriaSet F, isOpen_nonEquilibriaSet F hF⟩

theorem coe_nonEquilibriaOpens [IsManifold I 1 M₀] (F : (x : M₀) → TangentSpace I x)
    (hF : Continuous fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀)) :
    (nonEquilibriaOpens F hF : Set M₀) = nonEquilibriaSet F := by
  rw [nonEquilibriaOpens, TopologicalSpace.Opens.coe_mk]

@[simp]
theorem mem_nonEquilibriaOpens_iff [IsManifold I 1 M₀] (F : (x : M₀) → TangentSpace I x)
    (hF : Continuous fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀)) (Q : M₀) :
    Q ∈ nonEquilibriaOpens F hF ↔ F Q ≠ 0 := by
  rw [← SetLike.mem_coe, coe_nonEquilibriaOpens, mem_nonEquilibriaSet_iff]

variable (I) in
/-- The kernel component `X₀ = X - (dℰ(X) / dℰ(F)) • F(Q)` in the decomposition
`T_Q M = Ker(dℰ) ⊕ ⟨F(Q)⟩` (`\eqref{eq:decomp}`). -/
def bartaProjKer (ℰ : M₀ → ℝ) (F : (x : M₀) → TangentSpace I x) (Q : M₀) :
    TangentSpace I Q →L[ℝ] TangentSpace I Q :=
  ContinuousLinearMap.id ℝ (TangentSpace I Q) -
    ((mvfderiv I ℰ Q (F Q))⁻¹ • mvfderiv I ℰ Q).smulRight (F Q)

theorem bartaProjKer_def (ℰ : M₀ → ℝ) (F : (x : M₀) → TangentSpace I x) (Q : M₀) :
    bartaProjKer I ℰ F Q =
      ContinuousLinearMap.id ℝ (TangentSpace I Q) -
        ((mvfderiv I ℰ Q (F Q))⁻¹ • mvfderiv I ℰ Q).smulRight (F Q) := by
  rw [bartaProjKer]

@[simp]
theorem bartaProjKer_apply (ℰ : M₀ → ℝ) (F : (x : M₀) → TangentSpace I x) (Q : M₀)
    (X : TangentSpace I Q) :
    bartaProjKer I ℰ F Q X =
      X - (mvfderiv I ℰ Q X / mvfderiv I ℰ Q (F Q)) • F Q := by
  rw [bartaProjKer_def, sub_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, ← div_eq_inv_mul]

variable (I) in
/-- The field-aligned component `X₁ = (dℰ(X) / dℰ(F)) • F(Q)` in the decomposition
`T_Q M = Ker(dℰ) ⊕ ⟨F(Q)⟩` (`\eqref{eq:decomp}`). -/
def bartaProjField (ℰ : M₀ → ℝ) (F : (x : M₀) → TangentSpace I x) (Q : M₀) :
    TangentSpace I Q →L[ℝ] TangentSpace I Q :=
  ((mvfderiv I ℰ Q (F Q))⁻¹ • mvfderiv I ℰ Q).smulRight (F Q)

theorem bartaProjField_def (ℰ : M₀ → ℝ) (F : (x : M₀) → TangentSpace I x) (Q : M₀) :
    bartaProjField I ℰ F Q =
      ((mvfderiv I ℰ Q (F Q))⁻¹ • mvfderiv I ℰ Q).smulRight (F Q) := by
  rw [bartaProjField]

@[simp]
theorem bartaProjField_apply (ℰ : M₀ → ℝ) (F : (x : M₀) → TangentSpace I x) (Q : M₀)
    (X : TangentSpace I Q) :
    bartaProjField I ℰ F Q X =
      (mvfderiv I ℰ Q X / mvfderiv I ℰ Q (F Q)) • F Q := by
  rw [bartaProjField_def, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    ← div_eq_inv_mul]

/-- Direct-sum decomposition `X = X₀ + X₁` (`\eqref{eq:decomp}`). -/
theorem bartaProjKer_add_bartaProjField (ℰ : M₀ → ℝ) (F : (x : M₀) → TangentSpace I x)
    (Q : M₀) (X : TangentSpace I Q) :
    bartaProjKer I ℰ F Q X + bartaProjField I ℰ F Q X = X := by
  simp only [bartaProjKer_apply, bartaProjField_apply, sub_add_cancel]

/-- The kernel component `X₀` lies in `Ker(dℰ(Q))`. -/
theorem mvfderiv_bartaProjKer_eq_zero {ℰ : M₀ → ℝ} {F : (x : M₀) → TangentSpace I x}
    {Q : M₀} (hQ : mvfderiv I ℰ Q (F Q) ≠ 0) (X : TangentSpace I Q) :
    mvfderiv I ℰ Q (bartaProjKer I ℰ F Q X) = 0 := by
  simp only [bartaProjKer_apply, map_sub, map_smul, smul_eq_mul]
  rw [div_mul_cancel₀ _ hQ, sub_self]

/-- The projection `bartaProjKer` vanishes on `F(Q)` whenever `dℰ(Q)(F(Q)) ≠ 0`. -/
theorem bartaProjKer_apply_field_eq_zero {ℰ : M₀ → ℝ} {F : (x : M₀) → TangentSpace I x}
    {Q : M₀} (hQ : mvfderiv I ℰ Q (F Q) ≠ 0) :
    bartaProjKer I ℰ F Q (F Q) = 0 := by
  rw [bartaProjKer_apply, div_self hQ, one_smul, sub_self]

/-- The component `X₁` lies in the span of `F(Q)`. -/
theorem bartaProjField_mem_span (ℰ : M₀ → ℝ) (F : (x : M₀) → TangentSpace I x) (Q : M₀)
    (X : TangentSpace I Q) :
    bartaProjField I ℰ F Q X ∈ Submodule.span ℝ ({F Q} : Set (TangentSpace I Q)) := by
  rw [bartaProjField_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

section MetricConstruction

variable [IsManifold I 1 M₀] {r : ℕ∞ω}

private def bartaBilinForm
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M₀ ↦ TangentSpace I x))
    (F : (x : M₀) → TangentSpace I x)
    (hFcont : Continuous fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀))
    (ℰ : M₀ → ℝ) (x : nonEquilibriaOpens F hFcont) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let L₁ : TangentSpace I x →L[ℝ] TangentSpace I x.1 :=
    (bartaProjKer I ℰ F x.1).comp
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap
  let L₂ : TangentSpace I x →L[ℝ] ℝ :=
    (mvfderiv I ℰ x.1).comp
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap
  let B₁ := (ContinuousLinearMap.precomp ℝ L₁).comp ((g.inner x.1).comp L₁)
  let B₂ := (ContinuousLinearMap.precomp ℝ L₂).comp
    (((-(mvfderiv I ℰ x.1 (F x.1))⁻¹) • ContinuousLinearMap.mul ℝ ℝ).comp L₂)
  B₁ + B₂

private lemma bartaBilinForm_apply
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M₀ ↦ TangentSpace I x))
    (F : (x : M₀) → TangentSpace I x)
    (hFcont : Continuous fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀))
    (ℰ : M₀ → ℝ) (x : nonEquilibriaOpens F hFcont) (X Y : TangentSpace I x) :
    bartaBilinForm g F hFcont ℰ x X Y =
      g.inner x.1
          (bartaProjKer I ℰ F x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x X))
          (bartaProjKer I ℰ F x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x Y)) -
        (1 / mvfderiv I ℰ x.1 (F x.1)) *
          mvfderiv I ℰ x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x X) *
          mvfderiv I ℰ x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x Y) := by
  dsimp only [bartaBilinForm]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.mul_apply', ContinuousLinearEquiv.coe_coe,
    one_div]
  ring

private lemma contMDiffAt_barta_inv_dEF
    (F : (x : M₀) → TangentSpace I x)
    (hF : ContMDiff I I.tangent r (fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀)))
    (ℰ : M₀ → ℝ) (hℰ : ContMDiff I 𝓘(ℝ) (r + 1) ℰ) (hL : IsStrictLyapunovField I F ℰ)
    (x₀ : nonEquilibriaOpens F hF.continuous) :
    ContMDiffAt I 𝓘(ℝ) r (fun x : nonEquilibriaOpens F hF.continuous ↦
      (mvfderiv I ℰ x.1 (F x.1))⁻¹) x₀ := by
  have hd : ContMDiffAt I 𝓘(ℝ) r (fun y : M₀ ↦ mvfderiv I ℰ y (F y)) x₀.1 :=
    (hℰ x₀.1).mvfderiv (hF x₀.1) le_rfl
  have hinv := hd.inv₀ (hL x₀.1 x₀.2).ne
  exact hinv.comp x₀
    (contMDiff_subtype_val (I := I) (U := nonEquilibriaOpens F hF.continuous)).contMDiffAt

private lemma contMDiffAt_barta_dE_coord
    (ℰ : M₀ → ℝ) (hℰ : ContMDiff I 𝓘(ℝ) (r + 1) ℰ)
    {U : TopologicalSpace.Opens M₀} (x₀ : U) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) r
      (inTangentCoordinates I 𝓘(ℝ, ℝ) id (ℰ ∘ Subtype.val : U → ℝ)
        (fun x : U ↦ (mfderiv I 𝓘(ℝ, ℝ) ℰ x.1).comp
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap) x₀) x₀ := by
  have hU : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) r
      (fun x : U ↦ inTangentCoordinates I 𝓘(ℝ, ℝ) id ℰ (mfderiv I 𝓘(ℝ, ℝ) ℰ) x₀.1 x.1) x₀ :=
    ((hℰ x₀.1).mfderiv_const le_rfl).comp x₀
      (contMDiff_subtype_val (I := I) (U := U)).contMDiffAt
  refine hU.congr_of_eventuallyEq ?_
  filter_upwards
    [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀]
    with y hsymm
  ext z
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, Function.comp_apply, id_eq]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe, hsymm z]

private lemma contMDiffAt_bartaProjKer_coord
    (F : (x : M₀) → TangentSpace I x)
    (hF : ContMDiff I I.tangent r (fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀)))
    (ℰ : M₀ → ℝ) (hℰ : ContMDiff I 𝓘(ℝ) (r + 1) ℰ) (hL : IsStrictLyapunovField I F ℰ)
    (x₀ : nonEquilibriaOpens F hF.continuous) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) r
      (inTangentCoordinates I I id (Subtype.val : nonEquilibriaOpens F hF.continuous → M₀)
        (fun x ↦ (bartaProjKer I ℰ F x.1).comp
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap) x₀) x₀ := by
  let U := nonEquilibriaOpens F hF.continuous
  let c : U → ℝ := fun x ↦ (mvfderiv I ℰ x.1 (F x.1))⁻¹
  let Φ : U → E →L[ℝ] ℝ := fun x ↦
    inTangentCoordinates I 𝓘(ℝ, ℝ) id ℰ (mfderiv I 𝓘(ℝ, ℝ) ℰ) x₀.1 x.1
  let Ftriv : U → E := fun x ↦
    (trivializationAt E (TangentSpace I : M₀ → Type _) x₀.1 ⟨x.1, F x.1⟩).2
  have hsub : ContMDiffAt I I r (Subtype.val : U → M₀) x₀ :=
    (contMDiff_subtype_val (I := I) (U := U)).contMDiffAt
  have hsub_top : ContMDiffAt I I ⊤ (Subtype.val : U → M₀) x₀ :=
    (contMDiff_subtype_val (I := I) (U := U)).contMDiffAt
  have hprod : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) r
      (fun x : U ↦ ContinuousLinearMap.smulRightL ℝ E E (c x • Φ x) (Ftriv x)) x₀ :=
    ((ContinuousLinearMap.smulRightL ℝ E E).contDiff.contMDiff.contMDiffAt.comp x₀
      ((contMDiffAt_barta_inv_dEF F hF ℰ hℰ hL x₀).smul
        (((hℰ x₀.1).mfderiv_const le_rfl).comp x₀ hsub))).clm_apply
      (((contMDiffAt_section_iff x₀.1).1 (hF x₀.1)).comp x₀ hsub)
  refine ((hsub_top.mfderiv_const le_top).sub hprod).congr_of_eventuallyEq ?_
  filter_upwards [
    continuousAt_subtype_val.eventually
      ((trivializationAt E (TangentSpace I : M₀ → Type _) x₀.1).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x₀.1)),
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀] with
      y hyM hsymm
  ext z
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, sub_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, TauCeti.Manifold.mfderiv_subtype_val, c, Φ, Ftriv]
  have htrivR (v : TangentSpace 𝓘(ℝ, ℝ) (ℰ y.1)) :
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (ℰ x₀.1)).continuousLinearMapAt ℝ
        (ℰ y.1) v = v :=
    (DFunLike.congr_fun
      (TangentBundle.continuousLinearMapAt_model_space (𝕜 := ℝ) (ℰ x₀.1) (ℰ y.1)) v).trans rfl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, htrivR, ← mvfderiv_apply_eq_mfderiv_apply,
    ContinuousLinearEquiv.coe_coe, bartaProjKer_apply, div_eq_inv_mul,
    Trivialization.continuousLinearMapAt_apply]
  change y.1 ∈ (trivializationAt E (TangentSpace I : M₀ → Type _) x₀.1).baseSet at hyM
  simp only [id_eq, map_sub, map_smul, Trivialization.linearMapAt_apply, hyM, ite_true, hsymm z]

variable (I) in
/-- Proposition 4.2 (, `\eqref{def:gtilde}`): explicit `C^r` Riemannian metric
construction of Bárta–Chill–Fašangová on the open non-equilibrium locus `{Q ∈ M₀ | F Q ≠ 0}`
from an ambient `C^r` Riemannian bundle metric `g`, a `C^r` strict Lyapunov vector field `F`,
and a `C^{r+1}` strict Lyapunov function `ℰ`. -/
def bartaMetric
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M₀ ↦ TangentSpace I x))
    (F : (x : M₀) → TangentSpace I x)
    (hF : ContMDiff I I.tangent r (fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀)))
    (ℰ : M₀ → ℝ) (hℰ : ContMDiff I 𝓘(ℝ) (r + 1) ℰ)
    (hL : IsStrictLyapunovField I F ℰ) :
    Bundle.ContMDiffRiemannianMetric I r E
      (fun x : nonEquilibriaOpens F hF.continuous ↦ TangentSpace I x) where
  inner x := bartaBilinForm g F hF.continuous ℰ x
  symm x X Y := by simp only [bartaBilinForm_apply]; rw [g.symm]; ring
  pos x X hX := by
    rw [bartaBilinForm_apply]
    let e := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x
    have hinv_neg : 0 < -(1 / mvfderiv I ℰ x.1 (F x.1)) := by
      rw [one_div, neg_pos, inv_lt_zero]; exact hL x.1 x.2
    have hterm1 : 0 ≤ g.inner x.1 (bartaProjKer I ℰ F x.1 (e X))
        (bartaProjKer I ℰ F x.1 (e X)) := by
      rcases eq_or_ne (bartaProjKer I ℰ F x.1 (e X)) 0 with hz | hnz
      · simp [hz]
      · exact (g.pos x.1 _ hnz).le
    have hterm2 : 0 ≤ -(1 / mvfderiv I ℰ x.1 (F x.1)) * (mvfderiv I ℰ x.1 (e X)) ^ 2 :=
      mul_nonneg hinv_neg.le (sq_nonneg _)
    have hsum :
        g.inner x.1 (bartaProjKer I ℰ F x.1 (e X)) (bartaProjKer I ℰ F x.1 (e X)) +
          -(1 / mvfderiv I ℰ x.1 (F x.1)) * (mvfderiv I ℰ x.1 (e X)) ^ 2 =
        g.inner x.1 (bartaProjKer I ℰ F x.1 (e X)) (bartaProjKer I ℰ F x.1 (e X)) -
          1 / mvfderiv I ℰ x.1 (F x.1) *
            mvfderiv I ℰ x.1 (e X) * mvfderiv I ℰ x.1 (e X) := by ring
    rw [← hsum]; by_contra hle; push Not at hle
    have hker_zero : bartaProjKer I ℰ F x.1 (e X) = 0 := by
      by_contra hne; linarith [g.pos x.1 _ hne]
    have hdX_zero : mvfderiv I ℰ x.1 (e X) = 0 := by
      rcases mul_eq_zero.mp (by linarith :
          -(1 / mvfderiv I ℰ x.1 (F x.1)) * (mvfderiv I ℰ x.1 (e X)) ^ 2 = 0) with h | h
      · linarith
      · exact sq_eq_zero_iff.mp h
    have heX_zero : e X = 0 := by
      have h0 := bartaProjKer_add_bartaProjField ℰ F x.1 (e X)
      rw [hker_zero, bartaProjField_apply, hdX_zero, zero_div, zero_smul, zero_add] at h0
      exact h0.symm
    exact hX (e.injective (by simpa using heX_zero))
  isVonNBounded x := by
    let e := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x
    let d : ℝ := mvfderiv I ℰ x.1 (F x.1)
    have hd_neg : d < 0 := hL x.1 x.2
    have hS₁ := (g.isVonNBounded x.1).image e.symm.toContinuousLinearMap
    let R : ℝ := 1 + (-d)⁻¹
    let K : Set (TangentSpace I x) := (fun c : ℝ ↦ c • e.symm (F x.1)) '' Set.Icc (-R) R
    have hK : Bornology.IsVonNBounded ℝ K :=
      (isCompact_Icc.image (continuous_id.smul continuous_const)).isVonNBounded ℝ
    refine (hS₁.add hK).subset fun X hX ↦ ?_
    change bartaBilinForm g F hF.continuous ℰ x X X < 1 at hX
    rw [bartaBilinForm_apply] at hX
    have hX' :
        g.inner x.1 (bartaProjKer I ℰ F x.1 (e X)) (bartaProjKer I ℰ F x.1 (e X)) +
          -(1 / d) * (mvfderiv I ℰ x.1 (e X)) ^ 2 < 1 := by
      change g.inner x.1 (bartaProjKer I ℰ F x.1 (e X)) (bartaProjKer I ℰ F x.1 (e X)) +
        -(1 / mvfderiv I ℰ x.1 (F x.1)) * (mvfderiv I ℰ x.1 (e X)) ^ 2 < 1
      linarith
    let X₀ : TangentSpace I x := e.symm (bartaProjKer I ℰ F x.1 (e X))
    let c : ℝ := mvfderiv I ℰ x.1 (e X) / d
    let X₁ : TangentSpace I x := c • e.symm (F x.1)
    have hX_sum : X₀ + X₁ = X := by
      apply e.injective; dsimp only [X₀, X₁, c, d]
      simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
        ← bartaProjField_apply ℰ F x.1 (e X)]
      exact bartaProjKer_add_bartaProjField ℰ F x.1 (e X)
    have hX₀_mem : X₀ ∈ e.symm '' {w : TangentSpace I x.1 | g.inner x.1 w w < 1} := by
      refine ⟨bartaProjKer I ℰ F x.1 (e X), ?_, rfl⟩
      have hpos : 0 < -(1 / d) := by rw [one_div, neg_pos, inv_lt_zero]; exact hd_neg
      have hterm2_nonneg : 0 ≤ -(1 / d) * (mvfderiv I ℰ x.1 (e X)) ^ 2 :=
        mul_nonneg hpos.le (sq_nonneg _)
      change g.inner x.1 (bartaProjKer I ℰ F x.1 (e X)) (bartaProjKer I ℰ F x.1 (e X)) < 1
      linarith
    have hX₁_mem : X₁ ∈ K := by
      refine ⟨c, ?_, rfl⟩
      have hterm1_nonneg : 0 ≤ g.inner x.1 (bartaProjKer I ℰ F x.1 (e X))
          (bartaProjKer I ℰ F x.1 (e X)) := by
        rcases eq_or_ne (bartaProjKer I ℰ F x.1 (e X)) 0 with hz | hnz
        · simp [hz]
        · exact (g.pos x.1 _ hnz).le
      have hsq_lt : -(1 / d) * (mvfderiv I ℰ x.1 (e X)) ^ 2 < 1 := by linarith
      have hpos : 0 < (-d)⁻¹ := by rw [inv_pos]; linarith
      have hc_sq : c ^ 2 < (-d)⁻¹ := by
        have h1 : c ^ 2 = (-d)⁻¹ * (-(1 / d) * (mvfderiv I ℰ x.1 (e X)) ^ 2) := by
          dsimp [c]; field_simp [hd_neg.ne]
        rw [h1]; nlinarith
      have hc_abs : |c| ≤ R := by
        by_cases hle1 : |c| ≤ 1
        · exact hle1.trans (by linarith [hpos])
        · have h1 : 1 < |c| := not_le.mp hle1
          have hsq_abs : |c| ≤ |c| ^ 2 := by nlinarith
          have : |c| ^ 2 < (-d)⁻¹ := by simpa [sq_abs] using hc_sq
          linarith
      exact abs_le.mp hc_abs
    rw [← hX_sum]
    exact Set.add_mem_add hX₀_mem hX₁_mem
  contMDiff x₀ := by
    let U := nonEquilibriaOpens F hF.continuous
    let L₁ : ∀ x : U, TangentSpace I x →L[ℝ] TangentSpace I x.1 := fun x ↦
      (bartaProjKer I ℰ F x.1).comp
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap
    let b₁ : ∀ x : U, TangentSpace I x.1 →L[ℝ] TangentSpace I x.1 →L[ℝ] ℝ := fun x ↦ g.inner x.1
    have hb₁ : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) r
        (fun x : U ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M₀ ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x.1 (b₁ x)) x₀ :=
      (g.contMDiff x₀.1).comp x₀ (contMDiff_subtype_val (I := I) (U := U)).contMDiffAt
    have hpart1 := Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates hb₁
      (contMDiffAt_bartaProjKer_coord F hF ℰ hℰ hL x₀ :
        ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) r
          (inTangentCoordinates I I id (Subtype.val : U → M₀) L₁ x₀) x₀)
    let L₂ : ∀ x : U, TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (ℰ x.1) := fun x ↦
      (mfderiv I 𝓘(ℝ, ℝ) ℰ x.1).comp
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap
    let b₂ : ∀ x : U, TangentSpace 𝓘(ℝ, ℝ) (ℰ x.1) →L[ℝ]
        TangentSpace 𝓘(ℝ, ℝ) (ℰ x.1) →L[ℝ] ℝ := fun x ↦
      (-(mvfderiv I ℰ x.1 (F x.1))⁻¹) • ContinuousLinearMap.mul ℝ ℝ
    have hb₂ : ContMDiffAt I (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) r
        (fun x : U ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
          (E := fun y : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) y →L[ℝ] ℝ)
          (ℰ x.1) (b₂ x)) x₀ := by
      have hmul := (contMDiffAt_barta_inv_dEF F hF ℰ hℰ hL x₀).neg.smul
        (contMDiffAt_const :
          ContMDiffAt I 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ) r (fun _ : U ↦ ContinuousLinearMap.mul ℝ ℝ) x₀)
      rw [contMDiffAt_totalSpace_iff]
      refine ⟨((hℰ x₀.1).of_le le_self_add).comp x₀
        (contMDiff_subtype_val (I := I) (U := U)).contMDiffAt,
        hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)⟩
      refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
      simp [b₂, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        TangentBundle.symmL_model_space]
      rfl
    have hpart2 := Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates
      (f := (ℰ ∘ Subtype.val : U → ℝ)) hb₂ (contMDiffAt_barta_dE_coord ℰ hℰ x₀ :
        ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) r
          (inTangentCoordinates I 𝓘(ℝ, ℝ) id (ℰ ∘ Subtype.val : U → ℝ) L₂ x₀) x₀)
    exact (hpart1.add_section hpart2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)

@[simp]
theorem bartaMetric_inner
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M₀ ↦ TangentSpace I x))
    (F : (x : M₀) → TangentSpace I x)
    (hF : ContMDiff I I.tangent r (fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀)))
    (ℰ : M₀ → ℝ) (hℰ : ContMDiff I 𝓘(ℝ) (r + 1) ℰ)
    (hL : IsStrictLyapunovField I F ℰ)
    (x : nonEquilibriaOpens F hF.continuous) (X Y : TangentSpace I x) :
    (bartaMetric I g F hF ℰ hℰ hL).inner x X Y =
      g.inner x.1
          (bartaProjKer I ℰ F x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x X))
          (bartaProjKer I ℰ F x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x Y)) -
        (1 / mvfderiv I ℰ x.1 (F x.1)) *
          mvfderiv I ℰ x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x X) *
          mvfderiv I ℰ x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x Y) :=
  bartaBilinForm_apply g F hF.continuous ℰ x X Y

/-- Compatibility identity `\eqref{eq:grad}` for `bartaMetric`: pairing `F(Q)` with any
tangent vector `X` under `bartaMetric` yields `-dℰ(Q)(X)`. -/
theorem bartaMetric_inner_field
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M₀ ↦ TangentSpace I x))
    (F : (x : M₀) → TangentSpace I x)
    (hF : ContMDiff I I.tangent r (fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀)))
    (ℰ : M₀ → ℝ) (hℰ : ContMDiff I 𝓘(ℝ) (r + 1) ℰ)
    (hL : IsStrictLyapunovField I F ℰ)
    (Q : nonEquilibriaOpens F hF.continuous) (X : TangentSpace I Q) :
    (bartaMetric I g F hF ℰ hℰ hL).inner Q
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) Q).symm (F Q.1)) X =
      -mvfderiv I ℰ Q.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) Q X) := by
  have hd : mvfderiv I ℰ Q.1 (F Q.1) ≠ 0 := (hL Q.1 Q.2).ne
  rw [bartaMetric_inner, ContinuousLinearEquiv.apply_symm_apply,
    bartaProjKer_apply_field_eq_zero hd]
  simp only [map_zero, zero_apply, zero_sub]
  field_simp [hd]

/-- Gradient identity of Proposition 4.2: with respect to `bartaMetric`,
the Riemannian gradient of `ℰ` on `M = {Q | F Q ≠ 0}` is `-F`. -/
theorem bartaMetric_mgradient [FiniteDimensional ℝ E]
    (g : Bundle.ContMDiffRiemannianMetric I r E (fun x : M₀ ↦ TangentSpace I x))
    (F : (x : M₀) → TangentSpace I x)
    (hF : ContMDiff I I.tangent r (fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀)))
    (ℰ : M₀ → ℝ) (hℰ : ContMDiff I 𝓘(ℝ) (r + 1) ℰ)
    (hL : IsStrictLyapunovField I F ℰ)
    (Q : nonEquilibriaOpens F hF.continuous) :
    let _ : RiemannianBundle
        (fun x : nonEquilibriaOpens F hF.continuous ↦ TangentSpace I x) :=
      ⟨(bartaMetric I g F hF ℰ hℰ hL).toRiemannianMetric⟩
    TauCeti.Manifold.mgradient I (ℰ ∘ Subtype.val) Q =
      -(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) Q).symm (F Q.1) := by
  let _ : RiemannianBundle
      (fun x : nonEquilibriaOpens F hF.continuous ↦ TangentSpace I x) :=
    ⟨(bartaMetric I g F hF ℰ hℰ hL).toRiemannianMetric⟩
  refine Eq.symm ((TauCeti.Manifold.eq_mgradient_iff).2 fun X ↦ ?_)
  rw [inner_neg_left,
    Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle (bartaMetric I g F hF ℰ hℰ hL),
    bartaMetric_inner_field, neg_neg]
  have hℰ_diff : MDifferentiableAt I 𝓘(ℝ) ℰ Q.1 :=
    ((hℰ Q.1).of_le le_add_self).mdifferentiableAt one_ne_zero
  have hsub_diff : MDifferentiableAt I I
      (Subtype.val : nonEquilibriaOpens F hF.continuous → M₀) Q :=
    (contMDiff_subtype_val (I := I) (U := nonEquilibriaOpens F hF.continuous)).mdifferentiableAt
      one_ne_zero
  rw [mvfderiv_comp Q hℰ_diff hsub_diff, ContinuousLinearMap.comp_apply,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]

/-- Proposition 4.2: existence of a `C^r` Riemannian metric `gtilde` on the
open non-equilibrium set `{Q ∈ M₀ | F Q ≠ 0}` such that `∇_{gtilde} ℰ = -F`. -/
theorem exists_bartaMetric [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M₀ ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I r E (fun x : M₀ ↦ TangentSpace I x)]
    (F : (x : M₀) → TangentSpace I x)
    (hF : ContMDiff I I.tangent r (fun Q ↦ (⟨Q, F Q⟩ : TangentBundle I M₀)))
    (ℰ : M₀ → ℝ) (hℰ : ContMDiff I 𝓘(ℝ) (r + 1) ℰ)
    (hL : IsStrictLyapunovField I F ℰ) :
    ∃ gtilde : Bundle.ContMDiffRiemannianMetric I r E
        (fun x : nonEquilibriaOpens F hF.continuous ↦ TangentSpace I x),
      (∀ (Q : nonEquilibriaOpens F hF.continuous) (X : TangentSpace I Q),
        gtilde.inner Q
            ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) Q).symm (F Q.1)) X =
          -mvfderiv I ℰ Q.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) Q X)) ∧
      (∀ Q : nonEquilibriaOpens F hF.continuous,
        let _ : RiemannianBundle
            (fun x : nonEquilibriaOpens F hF.continuous ↦ TangentSpace I x) :=
          ⟨gtilde.toRiemannianMetric⟩
        TauCeti.Manifold.mgradient I (ℰ ∘ Subtype.val) Q =
          -(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) Q).symm (F Q.1)) := by
  let g := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := r) (F := E) (V := fun x : M₀ ↦ TangentSpace I x)
  exact ⟨bartaMetric I g F hF ℰ hℰ hL,
    fun Q X ↦ bartaMetric_inner_field g F hF ℰ hℰ hL Q X,
    fun Q ↦ bartaMetric_mgradient g F hF ℰ hℰ hL Q⟩

end MetricConstruction

end BartaMetric

end Papers.arxiv_2202_11308
