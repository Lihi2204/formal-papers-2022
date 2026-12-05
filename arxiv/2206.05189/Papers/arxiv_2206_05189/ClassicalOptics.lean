module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Barion, M. J. H. Anthonissen, J. H. M.
   ten Thije Boonkkamp, W. L. IJzerman, "Alternative computation of the Seidel aberration
   coefficients using the Lie algebraic method", arXiv:2206.05189 (v1),
   https://arxiv.org/abs/2206.05189, DOI: https://doi.org/10.1364/JOSAA.465900. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Classical Formulation of Geometrical Optics in Phase Space

Formalizes Section 2 of Barion et al., `arXiv:2206.05189v1`:
- Optical Lagrangian $\mathcal{L}(\mathbf{q}, \dot{\mathbf{q}}, z) = n(\mathbf{q}, z)\sqrt{1 +
  \lvert\dot{\mathbf{q}}\rvert^2}$, canonical momenta $\mathbf{p}$, and the Legendre
  transformation to the optical Hamiltonian $H(\mathbf{q}, \mathbf{p}, z) = -p_z =
  -\sqrt{n(\mathbf{q}, z)^2 - \lvert\mathbf{p}\rvert^2}$ (Eqs. `\ref{eq::Lagrangian}`--
  `\ref{eq::ham2}`).
- Straight-line free propagation in a homogeneous medium of constant refractive index $n$
  (Eqs. `\ref{eq::posConservation}` and `\ref{eq::hamSols}`).
- Root transformations $\mathcal{R}_{n;\zeta}$ and $\mathcal{R}^{-1}_{n';\zeta}$, the interface
  refraction map $S_{n,n';\zeta} = \mathcal{R}^{-1}_{n';\zeta} \circ \mathcal{R}_{n;\zeta}$, and
  the reflection relation $n' = -n$ (Eqs. `\ref{eq::rootTransf}`--`\ref{eq::reflRoots}`).
- Exact third-order Taylor expansion of $S_{n,n';\zeta}(\mathbf{q}, \mathbf{p}) =
  (\mathbf{q}', \mathbf{p}')$ for a rotationally symmetric refracting surface
  $\zeta(\mathbf{q}) = \beta\lvert\mathbf{q}\rvert^2 + \delta(\lvert\mathbf{q}\rvert^2)^2$
  (Eqs. `\ref{eq::rotSurf}` and `\ref{eq::primed}`).

## Main declarations

- `Papers.arxiv_2206_05189.PhasePoint`: 4D optical phase space
  `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2206_05189.opticalLagrangian`, `opticalMomentum`, `axialMomentum`,
  `rayVelocity`, and `opticalHamiltonian`.
- `Papers.arxiv_2206_05189.legendre_opticalHamiltonian` and
  `Papers.arxiv_2206_05189.opticalMomentum_rayVelocity`.
- `Papers.arxiv_2206_05189.freePropagation` and `Papers.arxiv_2206_05189.freePropagation_add`.
- `Papers.arxiv_2206_05189.IsRootTransf`, `IsInvRootTransf`, `IsRefractedRay`, `IsReflectedRay`,
  and `Papers.arxiv_2206_05189.isRefractedRay_origin`.
- `Papers.arxiv_2206_05189.refractionThirdOrderQ` and `refractionThirdOrderP`: the exact
  third-order jet expansion of refraction at a rotationally symmetric surface
  (Eq. `\ref{eq::primed}`).

## Source correspondence

- `MAIN.tex`, Section 2,
  Eqs. (`\ref{eq::opticalPath}`)--(`\ref{eq::reflRoots}`).
-/

public section

namespace Papers.arxiv_2206_05189

/-- Planar transverse position or momentum vector in `ℝ²`. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Four-dimensional optical phase space `(q, p) ∈ ℝ² × ℝ²` on a standard screen `z = const`. -/
abbrev PhasePoint := Vec2 × Vec2

/-- The $z$-component $p_z = \sqrt{n^2 - \lvert\mathbf{p}\rvert^2}$ of the optical direction
vector for a forward-propagating ray in a medium of refractive index $n$. -/
noncomputable def axialMomentum (n : ℝ) (p : Vec2) : ℝ :=
  Real.sqrt (n ^ 2 - ‖p‖ ^ 2)

theorem axialMomentum_def (n : ℝ) (p : Vec2) :
    axialMomentum n p = Real.sqrt (n ^ 2 - ‖p‖ ^ 2) := by
  unfold axialMomentum
  rfl

theorem axialMomentum_pos {n : ℝ} {p : Vec2} (hn : 0 < n) (hp : ‖p‖ < n) :
    0 < axialMomentum n p := by
  rw [axialMomentum_def, Real.sqrt_pos]
  nlinarith [norm_nonneg p]

theorem axialMomentum_sq {n : ℝ} {p : Vec2} (hn : 0 ≤ n) (hp : ‖p‖ ≤ n) :
    (axialMomentum n p) ^ 2 = n ^ 2 - ‖p‖ ^ 2 := by
  rw [axialMomentum_def, Real.sq_sqrt]
  nlinarith [norm_nonneg p]

@[simp]
theorem axialMomentum_zero {n : ℝ} (hn : 0 ≤ n) :
    axialMomentum n 0 = n := by
  simp [axialMomentum_def, Real.sqrt_sq hn]

/-- Optical Lagrangian $\mathcal{L}(\mathbf{q}, \dot{\mathbf{q}}, z) =
n(\mathbf{q}, z)\sqrt{1 + \lvert\dot{\mathbf{q}}\rvert^2}$ (Eq. `\ref{eq::Lagrangian}`). -/
noncomputable def opticalLagrangian (n : Vec2 → ℝ → ℝ) (q qDot : Vec2) (z : ℝ) : ℝ :=
  n q z * Real.sqrt (1 + ‖qDot‖ ^ 2)

/-- Canonical optical momentum $\mathbf{p} = \partial\mathcal{L}/\partial\dot{\mathbf{q}} =
n(\mathbf{q}, z)\dot{\mathbf{q}} / \sqrt{1 + \lvert\dot{\mathbf{q}}\rvert^2}$
(Eq. `\ref{eq::momenta}`). -/
noncomputable def opticalMomentum (n : Vec2 → ℝ → ℝ) (q qDot : Vec2) (z : ℝ) : Vec2 :=
  (n q z / Real.sqrt (1 + ‖qDot‖ ^ 2)) • qDot

/-- Ray slope $\dot{\mathbf{q}} = \mathbf{p} / \sqrt{n(\mathbf{q}, z)^2 - \lvert\mathbf{p}\rvert^2}$
expressed in phase space variables (Eq. `\ref{eq::HamEq}`). -/
noncomputable def rayVelocity (n : Vec2 → ℝ → ℝ) (q p : Vec2) (z : ℝ) : Vec2 :=
  (1 / axialMomentum (n q z) p) • p

/-- Optical Hamiltonian $H(\mathbf{q}, \mathbf{p}, z) = -p_z =
-\sqrt{n(\mathbf{q}, z)^2 - \lvert\mathbf{p}\rvert^2}$ (Eq. `\ref{eq::ham2}`). -/
noncomputable def opticalHamiltonian (n : Vec2 → ℝ → ℝ) (q p : Vec2) (z : ℝ) : ℝ :=
  -axialMomentum (n q z) p

private lemma one_add_norm_rayVelocity_sq {n : Vec2 → ℝ → ℝ} {q p : Vec2} {z : ℝ}
    (hn : 0 < n q z) (hp : ‖p‖ < n q z) :
    1 + ‖rayVelocity n q p z‖ ^ 2 = (n q z) ^ 2 / ((n q z) ^ 2 - ‖p‖ ^ 2) := by
  have hpz_pos : 0 < axialMomentum (n q z) p := axialMomentum_pos hn hp
  have hpz_sq : (axialMomentum (n q z) p) ^ 2 = (n q z) ^ 2 - ‖p‖ ^ 2 :=
    axialMomentum_sq hn.le hp.le
  have hdiff_ne : (n q z) ^ 2 - ‖p‖ ^ 2 ≠ 0 := by
    rw [← hpz_sq]; exact pow_ne_zero 2 hpz_pos.ne'
  rw [rayVelocity, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpz_pos)]
  calc
    1 + (1 / axialMomentum (n q z) p * ‖p‖) ^ 2
        = 1 + ‖p‖ ^ 2 / (axialMomentum (n q z) p) ^ 2 := by ring
    _ = 1 + ‖p‖ ^ 2 / ((n q z) ^ 2 - ‖p‖ ^ 2) := by rw [hpz_sq]
    _ = (n q z) ^ 2 / ((n q z) ^ 2 - ‖p‖ ^ 2) := by field_simp [hdiff_ne]; ring

private lemma sqrt_one_add_norm_rayVelocity_sq {n : Vec2 → ℝ → ℝ} {q p : Vec2} {z : ℝ}
    (hn : 0 < n q z) (hp : ‖p‖ < n q z) :
    Real.sqrt (1 + ‖rayVelocity n q p z‖ ^ 2) = n q z / axialMomentum (n q z) p := by
  have hpz_pos : 0 < axialMomentum (n q z) p := axialMomentum_pos hn hp
  have hpz_sq : (axialMomentum (n q z) p) ^ 2 = (n q z) ^ 2 - ‖p‖ ^ 2 :=
    axialMomentum_sq hn.le hp.le
  rw [one_add_norm_rayVelocity_sq hn hp, ← hpz_sq,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hn.le, Real.sqrt_sq hpz_pos.le]

/-- Inverting Eq. (`\ref{eq::momenta}`): evaluating the canonical momentum at the Hamiltonian
velocity $\dot{\mathbf{q}} = \mathbf{p} / p_z$ recovers $\mathbf{p}$. -/
theorem opticalMomentum_rayVelocity {n : Vec2 → ℝ → ℝ} {q p : Vec2} {z : ℝ}
    (hn : 0 < n q z) (hp : ‖p‖ < n q z) :
    opticalMomentum n q (rayVelocity n q p z) z = p := by
  have hpz_pos : 0 < axialMomentum (n q z) p := axialMomentum_pos hn hp
  rw [opticalMomentum, sqrt_one_add_norm_rayVelocity_sq hn hp, rayVelocity, smul_smul]
  have hscalar : n q z / (n q z / axialMomentum (n q z) p) * (1 / axialMomentum (n q z) p) = 1 := by
    field_simp [hn.ne', hpz_pos.ne']
  rw [hscalar, one_smul]

/-- Legendre transformation identity (Eqs. `\ref{eq::ham}` and `\ref{eq::ham2}`):
$\mathbf{p} \cdot \dot{\mathbf{q}} - \mathcal{L}(\mathbf{q}, \dot{\mathbf{q}}, z) =
-\sqrt{n(\mathbf{q}, z)^2 - \lvert\mathbf{p}\rvert^2} = H(\mathbf{q}, \mathbf{p}, z)$. -/
theorem legendre_opticalHamiltonian {n : Vec2 → ℝ → ℝ} {q p : Vec2} {z : ℝ}
    (hn : 0 < n q z) (hp : ‖p‖ < n q z) :
    inner ℝ p (rayVelocity n q p z) - opticalLagrangian n q (rayVelocity n q p z) z =
      opticalHamiltonian n q p z := by
  have hpz_pos : 0 < axialMomentum (n q z) p := axialMomentum_pos hn hp
  have hpz_sq : (axialMomentum (n q z) p) ^ 2 = (n q z) ^ 2 - ‖p‖ ^ 2 :=
    axialMomentum_sq hn.le hp.le
  rw [opticalLagrangian, sqrt_one_add_norm_rayVelocity_sq hn hp, opticalHamiltonian,
    rayVelocity, inner_smul_right, real_inner_self_eq_norm_sq]
  calc
    1 / axialMomentum (n q z) p * ‖p‖ ^ 2 - n q z * (n q z / axialMomentum (n q z) p)
        = (‖p‖ ^ 2 - (n q z) ^ 2) / axialMomentum (n q z) p := by ring
    _ = -((axialMomentum (n q z) p) ^ 2) / axialMomentum (n q z) p := by
        rw [hpz_sq]; ring
    _ = -axialMomentum (n q z) p := by field_simp [hpz_pos.ne']

/-- Free propagation map $\mathcal{M}_d(\mathbf{q}, \mathbf{p}) =
(\mathbf{q} + (d / p_z)\mathbf{p}, \mathbf{p})$ across axial distance $d$ in a homogeneous
medium of constant refractive index $n$ (Eqs. `\ref{eq::posConservation}` and
`\ref{eq::hamSols}`). -/
noncomputable def freePropagation (n d : ℝ) (w : PhasePoint) : PhasePoint :=
  (w.1 + (d / axialMomentum n w.2) • w.2, w.2)

@[simp]
theorem freePropagation_zero (n : ℝ) (w : PhasePoint) :
    freePropagation n 0 w = w := by
  ext <;> simp [freePropagation]

theorem freePropagation_add (n d₁ d₂ : ℝ) (w : PhasePoint) :
    freePropagation n d₂ (freePropagation n d₁ w) = freePropagation n (d₁ + d₂) w := by
  ext
  · simp only [freePropagation, add_smul, add_div, add_assoc]
  · simp [freePropagation]

theorem freePropagation_neg_left (n d : ℝ) (w : PhasePoint) :
    freePropagation n (-d) (freePropagation n d w) = w := by
  rw [freePropagation_add, add_neg_cancel, freePropagation_zero]

/-- Two-dimensional gradient $\nabla\zeta(\mathbf{q})$ of a surface profile $\zeta : \mathbb{R}^2
\to \mathbb{R}$ expressed via directional Fréchet derivatives along the coordinate basis. -/
noncomputable def surfaceGrad (ζ : Vec2 → ℝ) (q : Vec2) : Vec2 :=
  WithLp.toLp 2 ![fderiv ℝ ζ q (EuclideanSpace.single 0 1),
    fderiv ℝ ζ q (EuclideanSpace.single 1 1)]

@[simp]
theorem surfaceGrad_zero_of_fderiv_zero {ζ : Vec2 → ℝ} (h : fderiv ℝ ζ 0 = 0) :
    surfaceGrad ζ 0 = 0 := by
  ext i
  fin_cases i <;> simp [surfaceGrad, h]

/-- Root transformation relation $\mathcal{R}_{n;\zeta}(\mathbf{q}, \mathbf{p}) =
(\bar{\mathbf{q}}, \bar{\mathbf{p}})$ conserving the impact point $\bar{\mathbf{q}}$ and
tangential momentum $\bar{\mathbf{p}}$ at $z = \zeta(\bar{\mathbf{q}})$
(Eqs. `\ref{eq::rootTransfQ}`--`\ref{eq::rootTransfP}`). -/
def IsRootTransf (n : ℝ) (ζ : Vec2 → ℝ) (q p qBar pBar : Vec2) : Prop :=
  qBar = q + (ζ qBar / axialMomentum n p) • p ∧
    pBar = p + axialMomentum n p • surfaceGrad ζ qBar

/-- Inverse root transformation relation $\mathcal{R}^{-1}_{n';\zeta}(\bar{\mathbf{q}},
\bar{\mathbf{p}}) = (\mathbf{q}', \mathbf{p}')$ (Eq. `\ref{eq::invRootTransf}`). -/
def IsInvRootTransf (n' : ℝ) (ζ : Vec2 → ℝ) (qBar pBar q' p' : Vec2) : Prop :=
  q' = qBar - (ζ qBar / axialMomentum n' p') • p' ∧
    p' = pBar - axialMomentum n' p' • surfaceGrad ζ qBar

/-- Conservation of impact coordinates and tangential momentum at a refracting interface
$z = \zeta(\mathbf{q})$ between refractive indices $n$ and $n'$
(Eqs. `\ref{eq::posConservation}`, `\ref{eq::momConservation}`, and `\ref{eq::refrOperator}`). -/
def IsRefractedRay (n n' : ℝ) (ζ : Vec2 → ℝ) (q p q' p' : Vec2) : Prop :=
  ∃ qBar pBar, IsRootTransf n ζ q p qBar pBar ∧ IsInvRootTransf n' ζ qBar pBar q' p'

/-- Reflection relation at an interface $z = \zeta(\mathbf{q})$ in a medium of refractive index $n$
(Eq. `\ref{eq::reflRoots}`). -/
def IsReflectedRay (n : ℝ) (ζ : Vec2 → ℝ) (q p q' p' : Vec2) : Prop :=
  ∃ qBar pBar, IsRootTransf n ζ q p qBar pBar ∧
    q' = qBar + (ζ qBar / axialMomentum n p') • p' ∧
    p' = pBar + axialMomentum n p' • surfaceGrad ζ qBar

/-- Equivalence between the direct root transformation $\mathcal{R}_{n';\zeta}$ and its inverse
$\mathcal{R}^{-1}_{n';\zeta}$ (Eqs. `\ref{eq::rootTransf}` and `\ref{eq::invRootTransf}`). -/
theorem isRootTransf_iff_isInvRootTransf (n' : ℝ) (ζ : Vec2 → ℝ) (qBar pBar q' p' : Vec2) :
    IsRootTransf n' ζ q' p' qBar pBar ↔ IsInvRootTransf n' ζ qBar pBar q' p' := by
  constructor
  · rintro ⟨hq, hp⟩
    refine ⟨?_, ?_⟩
    · calc
        q' = q' + (ζ qBar / axialMomentum n' p') • p' -
              (ζ qBar / axialMomentum n' p') • p' := (add_sub_cancel_right _ _).symm
        _ = qBar - (ζ qBar / axialMomentum n' p') • p' := by rw [← hq]
    · calc
        p' = p' + axialMomentum n' p' • surfaceGrad ζ qBar -
              axialMomentum n' p' • surfaceGrad ζ qBar := (add_sub_cancel_right _ _).symm
        _ = pBar - axialMomentum n' p' • surfaceGrad ζ qBar := by rw [← hp]
  · rintro ⟨hq, hp⟩
    refine ⟨?_, ?_⟩
    · calc
        qBar = qBar - (ζ qBar / axialMomentum n' p') • p' +
              (ζ qBar / axialMomentum n' p') • p' := (sub_add_cancel _ _).symm
        _ = q' + (ζ qBar / axialMomentum n' p') • p' := by rw [← hq]
    · calc
        pBar = pBar - axialMomentum n' p' • surfaceGrad ζ qBar +
              axialMomentum n' p' • surfaceGrad ζ qBar := (sub_add_cancel _ _).symm
        _ = p' + axialMomentum n' p' • surfaceGrad ζ qBar := by rw [← hp]

/-- The optical axis ray $(\mathbf{q}, \mathbf{p}) = (\mathbf{0}, \mathbf{0})$ is fixed by
$S_{n,n';\zeta}$ whenever $\zeta(\mathbf{0}) = 0$ and $\nabla\zeta(\mathbf{0}) = \mathbf{0}$. -/
theorem isRefractedRay_origin {n n' : ℝ} {ζ : Vec2 → ℝ}
    (hζ0 : ζ 0 = 0) (hd0 : fderiv ℝ ζ 0 = 0) :
    IsRefractedRay n n' ζ 0 0 0 0 := by
  refine ⟨0, 0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [hζ0, surfaceGrad_zero_of_fderiv_zero hd0]

section ThirdOrderExpansion

open MvPolynomial

/-- Coordinate variables `(q₁, q₂, p₁, p₂)` in `MvPolynomial (Fin 2 ⊕ Fin 2) ℝ`. -/
noncomputable def qCoord (i : Fin 2) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  X (Sum.inl i)

theorem qCoord_def (i : Fin 2) : qCoord i = X (Sum.inl i) := by
  unfold qCoord; rfl

/-- Momentum variables `(p₁, p₂)` in `MvPolynomial (Fin 2 ⊕ Fin 2) ℝ`. -/
noncomputable def pCoord (i : Fin 2) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  X (Sum.inr i)

theorem pCoord_def (i : Fin 2) : pCoord i = X (Sum.inr i) := by
  unfold pCoord; rfl

/-- Squared radial position $\lvert\mathbf{q}\rvert^2 = q_1^2 + q_2^2$. -/
noncomputable def qNormSq : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  qCoord 0 ^ 2 + qCoord 1 ^ 2

theorem qNormSq_def : qNormSq = qCoord 0 ^ 2 + qCoord 1 ^ 2 := by
  unfold qNormSq; rfl

/-- Squared momentum $\lvert\mathbf{p}\rvert^2 = p_1^2 + p_2^2$. -/
noncomputable def pNormSq : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  pCoord 0 ^ 2 + pCoord 1 ^ 2

theorem pNormSq_def : pNormSq = pCoord 0 ^ 2 + pCoord 1 ^ 2 := by
  unfold pNormSq; rfl

/-- Scalar product $\mathbf{p}\cdot\mathbf{q} = p_1 q_1 + p_2 q_2$. -/
noncomputable def pqInner : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  pCoord 0 * qCoord 0 + pCoord 1 * qCoord 1

theorem pqInner_def : pqInner = pCoord 0 * qCoord 0 + pCoord 1 * qCoord 1 := by
  unfold pqInner; rfl

theorem isHomogeneous_qCoord (i : Fin 2) : (qCoord i).IsHomogeneous 1 :=
  isHomogeneous_X (R := ℝ) (Sum.inl i)

theorem isHomogeneous_pCoord (i : Fin 2) : (pCoord i).IsHomogeneous 1 :=
  isHomogeneous_X (R := ℝ) (Sum.inr i)

theorem isHomogeneous_qNormSq : qNormSq.IsHomogeneous 2 :=
  (isHomogeneous_qCoord 0).pow 2 |>.add ((isHomogeneous_qCoord 1).pow 2)

theorem isHomogeneous_pNormSq : pNormSq.IsHomogeneous 2 :=
  (isHomogeneous_pCoord 0).pow 2 |>.add ((isHomogeneous_pCoord 1).pow 2)

theorem isHomogeneous_pqInner : pqInner.IsHomogeneous 2 :=
  ((isHomogeneous_pCoord 0).mul (isHomogeneous_qCoord 0)).add
    ((isHomogeneous_pCoord 1).mul (isHomogeneous_qCoord 1))

/-- Third-order polynomial jet equivalence: two polynomials agree in all homogeneous degrees
`d ≤ 3` (i.e. modulo `O(w⁴)`). -/
def Jet3Eq (f g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) : Prop :=
  ∀ d ≤ 3, homogeneousComponent d f = homogeneousComponent d g

theorem jet3Eq_iff (f g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) :
    Jet3Eq f g ↔ ∀ d ≤ 3, homogeneousComponent d f = homogeneousComponent d g :=
  Iff.rfl

theorem jet3Eq_refl (f : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) : Jet3Eq f f :=
  fun _ _ ↦ rfl

theorem jet3Eq_symm {f g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ} (h : Jet3Eq f g) : Jet3Eq g f :=
  fun d hd ↦ (h d hd).symm

theorem jet3Eq_trans {f g h : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ}
    (h1 : Jet3Eq f g) (h2 : Jet3Eq g h) : Jet3Eq f h :=
  fun d hd ↦ (h1 d hd).trans (h2 d hd)

private def JetLeZero (k : ℕ) (f : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) : Prop :=
  ∀ d ≤ k, homogeneousComponent d f = 0

private lemma finsupp_degree_add (a b : Fin 2 ⊕ Fin 2 →₀ ℕ) :
    (a + b).degree = a.degree + b.degree :=
  map_add Finsupp.degree a b

private lemma jetLeZero_of_isHomogeneous {k m : ℕ}
    {f : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ} (hf : f.IsHomogeneous m) (hm : k < m) :
    JetLeZero k f := by
  intro d hd
  ext c
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hc
  · exact hf.coeff_eq_zero (by omega)
  · rfl

private lemma jetLeZero_zero (k : ℕ) : JetLeZero k 0 := by
  intro d _
  rw [map_zero]

private lemma jetLeZero_mono {k₁ k₂ : ℕ} {f : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ}
    (hf : JetLeZero k₂ f) (h : k₁ ≤ k₂) : JetLeZero k₁ f :=
  fun d hd ↦ hf d (le_trans hd h)

private lemma jetLeZero_add {k : ℕ} {f g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ}
    (hf : JetLeZero k f) (hg : JetLeZero k g) : JetLeZero k (f + g) := by
  intro d hd
  rw [map_add, hf d hd, hg d hd, add_zero]

private lemma jetLeZero_sub {k : ℕ} {f g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ}
    (hf : JetLeZero k f) (hg : JetLeZero k g) : JetLeZero k (f - g) := by
  intro d hd
  rw [map_sub, hf d hd, hg d hd, sub_zero]

private lemma jetLeZero_neg {k : ℕ} {f : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ}
    (hf : JetLeZero k f) : JetLeZero k (-f) := by
  intro d hd
  rw [map_neg, hf d hd, neg_zero]

private lemma coeff_eq_zero_of_jetLeZero {k : ℕ} {f : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ}
    (hf : JetLeZero k f) {m : Fin 2 ⊕ Fin 2 →₀ ℕ} (hm : m.degree ≤ k) :
    f.coeff m = 0 := by
  have h0 := hf m.degree hm
  have hc : (homogeneousComponent m.degree f).coeff m = 0 := by
    rw [h0]
    simp
  simpa [coeff_homogeneousComponent] using hc

private lemma jetLeZero_mul {k : ℕ} {f g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ}
    (h : ∀ m₁ m₂ : Fin 2 ⊕ Fin 2 →₀ ℕ, m₁.degree + m₂.degree ≤ k →
      f.coeff m₁ = 0 ∨ g.coeff m₂ = 0) :
    JetLeZero k (f * g) := by
  intro d hd
  ext m
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hm
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    have hdeg : x.1.degree + x.2.degree ≤ k := by
      rw [← finsupp_degree_add, hx, hm]
      exact hd
    rcases h x.1 x.2 hdeg with h1 | h2
    · rw [h1, zero_mul]
    · rw [h2, mul_zero]
  · rfl

private lemma jetLeZero_mul_right {k : ℕ} {f : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ}
    (hf : JetLeZero k f) (g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) :
    JetLeZero k (f * g) :=
  jetLeZero_mul fun m₁ _ hdeg ↦ Or.inl (coeff_eq_zero_of_jetLeZero hf (by omega))

private lemma jetLeZero_mul_left {k : ℕ} (f : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ)
    {g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ} (hg : JetLeZero k g) :
    JetLeZero k (f * g) :=
  jetLeZero_mul fun _ m₂ hdeg ↦ Or.inr (coeff_eq_zero_of_jetLeZero hg (by omega))

private lemma jet3Eq_zero_mul_hom2 {f g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ}
    (hf : f.IsHomogeneous 2) (hg : JetLeZero 1 g) :
    JetLeZero 3 (f * g) :=
  jetLeZero_mul fun m₁ m₂ hdeg ↦ by
    by_cases h1 : m₁.degree = 2
    · exact Or.inr (coeff_eq_zero_of_jetLeZero hg (by omega))
    · exact Or.inl (hf.coeff_eq_zero h1)

private lemma jet3Eq_of_sub_jetLeZero {f g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ}
    (h : JetLeZero 3 (f - g)) : Jet3Eq f g := by
  intro d hd
  have h0 := h d hd
  rw [map_sub, sub_eq_zero] at h0
  exact h0

private lemma isHomogeneous_deg3_qp (i : Fin 2) :
    (qNormSq * pCoord i).IsHomogeneous 3 :=
  isHomogeneous_qNormSq.mul (isHomogeneous_pCoord i)

private lemma isHomogeneous_deg3_qq (i : Fin 2) :
    (qNormSq * qCoord i).IsHomogeneous 3 :=
  isHomogeneous_qNormSq.mul (isHomogeneous_qCoord i)

private lemma isHomogeneous_deg3_pq (i : Fin 2) :
    (pNormSq * qCoord i).IsHomogeneous 3 :=
  isHomogeneous_pNormSq.mul (isHomogeneous_qCoord i)

private lemma isHomogeneous_deg3_dotq (i : Fin 2) :
    (pqInner * qCoord i).IsHomogeneous 3 :=
  isHomogeneous_pqInner.mul (isHomogeneous_qCoord i)

/-- Second-order Taylor expansion of $\sqrt{n^2 - \lvert\mathbf{p}\rvert^2} =
n - \lvert\mathbf{p}\rvert^2 / (2n) + \mathcal{O}(w^4)$ in polynomial jet form. -/
noncomputable def sqrtMomentumJet2 (n : ℝ) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  C n - C (1 / (2 * n)) * pNormSq

/-- Second-order Taylor expansion of $1 / \sqrt{n^2 - \lvert\mathbf{p}\rvert^2} =
1/n + \lvert\mathbf{p}\rvert^2 / (2n^3) + \mathcal{O}(w^4)$ in polynomial jet form. -/
noncomputable def invSqrtMomentumJet2 (n : ℝ) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  C (1 / n) + C (1 / (2 * n ^ 3)) * pNormSq

/-- Third-order polynomial jet of the refracted position component $q'_i$ for a rotationally
symmetric surface $\zeta(\mathbf{q}) = \beta\lvert\mathbf{q}\rvert^2 +
\delta(\lvert\mathbf{q}\rvert^2)^2$ (Eq. `\ref{eq::qPrime}`). -/
noncomputable def refractionThirdOrderQ (n n' β : ℝ) (i : Fin 2) :
    MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  qCoord i +
    C (β * (1 / n - 1 / n')) * (qNormSq * pCoord i) +
    C (2 * β ^ 2 * (1 - n / n')) * (qNormSq * qCoord i)

theorem refractionThirdOrderQ_def (n n' β : ℝ) (i : Fin 2) :
    refractionThirdOrderQ n n' β i =
      qCoord i +
        C (β * (1 / n - 1 / n')) * (qNormSq * pCoord i) +
        C (2 * β ^ 2 * (1 - n / n')) * (qNormSq * qCoord i) := by
  unfold refractionThirdOrderQ; rfl

/-- Third-order polynomial jet of the refracted momentum component $p'_i$ for a rotationally
symmetric surface $\zeta(\mathbf{q}) = \beta\lvert\mathbf{q}\rvert^2 +
\delta(\lvert\mathbf{q}\rvert^2)^2$ (Eq. `\ref{eq::pPrime}`). -/
noncomputable def refractionThirdOrderP (n n' β δ : ℝ) (i : Fin 2) :
    MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  pCoord i +
    C (2 * β * (n - n')) * qCoord i -
    C (β * (1 / n - 1 / n')) * (pNormSq * qCoord i) +
    C (2 * β ^ 2 * (1 - n' / n)) * (qNormSq * pCoord i) -
    C (4 * β ^ 2 * (1 - n / n')) * (pqInner * qCoord i) +
    C (4 * (n - n') * (δ + β ^ 3 * (n - n') / n')) * (qNormSq * qCoord i)

theorem refractionThirdOrderP_def (n n' β δ : ℝ) (i : Fin 2) :
    refractionThirdOrderP n n' β δ i =
      pCoord i +
        C (2 * β * (n - n')) * qCoord i -
        C (β * (1 / n - 1 / n')) * (pNormSq * qCoord i) +
        C (2 * β ^ 2 * (1 - n' / n)) * (qNormSq * pCoord i) -
        C (4 * β ^ 2 * (1 - n / n')) * (pqInner * qCoord i) +
        C (4 * (n - n') * (δ + β ^ 3 * (n - n') / n')) * (qNormSq * qCoord i) := by
  unfold refractionThirdOrderP; rfl

private noncomputable def iterQBar (n β : ℝ) (j : Fin 2) :
    MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  qCoord j + C (β / n) * (qNormSq * pCoord j)

private noncomputable def iterQBarSq (n β : ℝ) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  iterQBar n β 0 ^ 2 + iterQBar n β 1 ^ 2

private noncomputable def iterZetaQBar (n β δ : ℝ) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  C β * iterQBarSq n β + C δ * iterQBarSq n β ^ 2

private noncomputable def iterGradZetaQBar (n β δ : ℝ) (j : Fin 2) :
    MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  (C (2 * β) + C (4 * δ) * iterQBarSq n β) * iterQBar n β j

private noncomputable def iterPBar (n β δ : ℝ) (j : Fin 2) :
    MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  pCoord j + iterGradZetaQBar n β δ j * sqrtMomentumJet2 n

private noncomputable def iterPPrime1 (n n' β δ : ℝ) (j : Fin 2) :
    MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  iterPBar n β δ j - iterGradZetaQBar n β δ j * sqrtMomentumJet2 n'

private noncomputable def iterPPrimeSq (n n' β δ : ℝ) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  iterPPrime1 n n' β δ 0 ^ 2 + iterPPrime1 n n' β δ 1 ^ 2

private noncomputable def iterPPrime2 (n n' β δ : ℝ) (j : Fin 2) :
    MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  iterPBar n β δ j - iterGradZetaQBar n β δ j * (C n' - C (1 / (2 * n')) * iterPPrimeSq n n' β δ)

private noncomputable def iterQPrime (n n' β δ : ℝ) (j : Fin 2) :
    MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  iterQBar n β j - iterZetaQBar n β δ * invSqrtMomentumJet2 n' * iterPPrime2 n n' β δ j

private noncomputable def iterGradLead (n β δ : ℝ) (j : Fin 2) :
    MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  C (2 * β) * qCoord j + C (2 * β ^ 2 / n) * (qNormSq * pCoord j) +
    C (4 * δ) * (qNormSq * qCoord j)

private noncomputable def iterPPrime1Lead (n n' β : ℝ) (j : Fin 2) :
    MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
  pCoord j + C (2 * β * (n - n')) * qCoord j

private lemma jetLeZero_iterQBarSq (n β : ℝ) :
    JetLeZero 3 (iterQBarSq n β - qNormSq) := by
  have hexp : iterQBarSq n β - qNormSq =
      C (2 * (β / n)) * (qNormSq * pqInner) +
        C ((β / n) ^ 2) * (qNormSq ^ 2 * pNormSq) := by
    unfold iterQBarSq iterQBar qNormSq pNormSq pqInner
    simp only [map_mul, map_ofNat, map_pow]
    ring
  rw [hexp]
  exact jetLeZero_add
    (jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous
      (isHomogeneous_qNormSq.mul isHomogeneous_pqInner) (by omega)))
    (jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous
      ((isHomogeneous_qNormSq.pow 2).mul isHomogeneous_pNormSq) (by omega)))

private lemma jetLeZero_iterZetaQBar (n β δ : ℝ) :
    JetLeZero 3 (iterZetaQBar n β δ - C β * qNormSq) := by
  have hsq : JetLeZero 3 (iterQBarSq n β ^ 2 - qNormSq ^ 2) := by
    have hfac : iterQBarSq n β ^ 2 - qNormSq ^ 2 =
        (iterQBarSq n β - qNormSq) * (iterQBarSq n β + qNormSq) := by ring
    rw [hfac]
    exact jetLeZero_mul_right (jetLeZero_iterQBarSq n β) _
  have hexp : iterZetaQBar n β δ - C β * qNormSq =
      C β * (iterQBarSq n β - qNormSq) + C δ * (iterQBarSq n β ^ 2 - qNormSq ^ 2) +
        C δ * qNormSq ^ 2 := by
    unfold iterZetaQBar
    ring
  rw [hexp]
  exact jetLeZero_add
    (jetLeZero_add (jetLeZero_mul_left _ (jetLeZero_iterQBarSq n β))
      (jetLeZero_mul_left _ hsq))
    (jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous
      (isHomogeneous_qNormSq.pow 2) (by omega)))

private lemma jetLeZero_iterGradZetaQBar (n β δ : ℝ) (j : Fin 2) :
    JetLeZero 3 (iterGradZetaQBar n β δ j - iterGradLead n β δ j) := by
  have hexp : iterGradZetaQBar n β δ j - iterGradLead n β δ j =
      C (4 * δ) * ((iterQBarSq n β - qNormSq) * iterQBar n β j) +
        C (4 * δ * (β / n)) * (qNormSq * (qNormSq * pCoord j)) +
        (C (2 * β) * iterQBar n β j -
          (C (2 * β) * qCoord j + C (2 * β ^ 2 / n) * (qNormSq * pCoord j))) := by
    unfold iterGradZetaQBar iterGradLead iterQBar
    simp only [map_mul, map_ofNat]
    ring
  have hlin : C (2 * β) * iterQBar n β j -
      (C (2 * β) * qCoord j + C (2 * β ^ 2 / n) * (qNormSq * pCoord j)) = 0 := by
    unfold iterQBar
    have hsc : (2 * β) * (β / n) = 2 * β ^ 2 / n := by ring
    calc
      C (2 * β) * (qCoord j + C (β / n) * (qNormSq * pCoord j)) -
          (C (2 * β) * qCoord j + C (2 * β ^ 2 / n) * (qNormSq * pCoord j))
          = (C ((2 * β) * (β / n)) - C (2 * β ^ 2 / n)) * (qNormSq * pCoord j) := by
            simp only [map_mul, map_ofNat]; ring
      _ = 0 := by rw [hsc, sub_self, zero_mul]
  rw [hexp, hlin, add_zero]
  exact jetLeZero_add
    (jetLeZero_mul_left _ (jetLeZero_mul_right (jetLeZero_iterQBarSq n β) _))
    (jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous
      (isHomogeneous_qNormSq.mul (isHomogeneous_deg3_qp j)) (by omega)))

private lemma jetLeZero_iterPPrime1 {n n' β δ : ℝ} (hn : n ≠ 0) (j : Fin 2) :
    JetLeZero 3 (iterPPrime1 n n' β δ j -
      (iterPPrime1Lead n n' β j -
        C (β * (1 / n - 1 / n')) * (pNormSq * qCoord j) +
        C (2 * β ^ 2 * (1 - n' / n)) * (qNormSq * pCoord j) +
        C (4 * δ * (n - n')) * (qNormSq * qCoord j))) := by
  have hdecomp : iterPPrime1 n n' β δ j =
      pCoord j + (iterGradZetaQBar n β δ j - iterGradLead n β δ j) *
        (sqrtMomentumJet2 n - sqrtMomentumJet2 n') +
        iterGradLead n β δ j * (sqrtMomentumJet2 n - sqrtMomentumJet2 n') := by
    unfold iterPPrime1 iterPBar
    ring
  have hgLead_prod : iterGradLead n β δ j * (sqrtMomentumJet2 n - sqrtMomentumJet2 n') -
      (C (2 * β * (n - n')) * qCoord j -
        C (β * (1 / n - 1 / n')) * (pNormSq * qCoord j) +
        C (2 * β ^ 2 * (1 - n' / n)) * (qNormSq * pCoord j) +
        C (4 * δ * (n - n')) * (qNormSq * qCoord j)) =
      C (-(2 * β ^ 2 / n) * (1 / (2 * n) - 1 / (2 * n'))) *
        (pNormSq * (qNormSq * pCoord j)) +
      C (-4 * δ * (1 / (2 * n) - 1 / (2 * n'))) *
        (pNormSq * (qNormSq * qCoord j)) := by
    unfold iterGradLead sqrtMomentumJet2
    have hd1 : C n - C (1 / (2 * n)) * pNormSq - (C n' - C (1 / (2 * n')) * pNormSq) =
        C (n - n') - C (1 / (2 * n) - 1 / (2 * n')) * pNormSq := by
      simp only [map_sub]; ring
    rw [hd1]
    have hsc0 : (2 * β) * (n - n') = 2 * β * (n - n') := rfl
    have hsc1 : (2 * β ^ 2 / n) * (n - n') = 2 * β ^ 2 * (1 - n' / n) := by
      field_simp [hn]
    have hsc2 : (2 * β) * (1 / (2 * n) - 1 / (2 * n')) = β * (1 / n - 1 / n') := by ring
    have hsc3 : (4 * δ) * (n - n') = 4 * δ * (n - n') := rfl
    generalize qCoord j = qi, pCoord j = pi, qNormSq = q2, pNormSq = p2
    calc
      (C (2 * β) * qi + C (2 * β ^ 2 / n) * (q2 * pi) + C (4 * δ) * (q2 * qi)) *
          (C (n - n') - C (1 / (2 * n) - 1 / (2 * n')) * p2) -
        (C (2 * β * (n - n')) * qi -
          C (β * (1 / n - 1 / n')) * (p2 * qi) +
          C (2 * β ^ 2 * (1 - n' / n)) * (q2 * pi) +
          C (4 * δ * (n - n')) * (q2 * qi))
          = (C ((2 * β) * (n - n')) - C (2 * β * (n - n'))) * qi +
            (C (β * (1 / n - 1 / n')) - C ((2 * β) * (1 / (2 * n) - 1 / (2 * n')))) * (p2 * qi) +
            (C ((2 * β ^ 2 / n) * (n - n')) - C (2 * β ^ 2 * (1 - n' / n))) * (q2 * pi) +
            (C ((4 * δ) * (n - n')) - C (4 * δ * (n - n'))) * (q2 * qi) +
            C (-(2 * β ^ 2 / n) * (1 / (2 * n) - 1 / (2 * n'))) * (p2 * (q2 * pi)) +
            C (-4 * δ * (1 / (2 * n) - 1 / (2 * n'))) * (p2 * (q2 * qi)) := by
            simp only [map_mul, map_neg]; ring
      _ = C (-(2 * β ^ 2 / n) * (1 / (2 * n) - 1 / (2 * n'))) * (p2 * (q2 * pi)) +
          C (-4 * δ * (1 / (2 * n) - 1 / (2 * n'))) * (p2 * (q2 * qi)) := by
            rw [hsc0, hsc1, hsc2, hsc3]; simp
  have hsub : iterPPrime1 n n' β δ j - (iterPPrime1Lead n n' β j -
      C (β * (1 / n - 1 / n')) * (pNormSq * qCoord j) +
      C (2 * β ^ 2 * (1 - n' / n)) * (qNormSq * pCoord j) +
      C (4 * δ * (n - n')) * (qNormSq * qCoord j)) =
      (iterGradZetaQBar n β δ j - iterGradLead n β δ j) *
        (sqrtMomentumJet2 n - sqrtMomentumJet2 n') +
        (iterGradLead n β δ j * (sqrtMomentumJet2 n - sqrtMomentumJet2 n') -
          (C (2 * β * (n - n')) * qCoord j -
            C (β * (1 / n - 1 / n')) * (pNormSq * qCoord j) +
            C (2 * β ^ 2 * (1 - n' / n)) * (qNormSq * pCoord j) +
            C (4 * δ * (n - n')) * (qNormSq * qCoord j))) := by
    rw [hdecomp]; unfold iterPPrime1Lead; ring
  rw [hsub, hgLead_prod]
  exact jetLeZero_add
    (jetLeZero_mul_right (jetLeZero_iterGradZetaQBar n β δ j) _)
    (jetLeZero_add
      (jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous
        (isHomogeneous_pNormSq.mul (isHomogeneous_deg3_qp j)) (by omega)))
      (jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous
        (isHomogeneous_pNormSq.mul (isHomogeneous_deg3_qq j)) (by omega))))

private lemma jetLeZero_iterPPrime1_lead2 {n n' β δ : ℝ} (hn : n ≠ 0) (j : Fin 2) :
    JetLeZero 2 (iterPPrime1 n n' β δ j - iterPPrime1Lead n n' β j) := by
  have hexp : iterPPrime1 n n' β δ j - iterPPrime1Lead n n' β j =
      (iterPPrime1 n n' β δ j - (iterPPrime1Lead n n' β j -
        C (β * (1 / n - 1 / n')) * (pNormSq * qCoord j) +
        C (2 * β ^ 2 * (1 - n' / n)) * (qNormSq * pCoord j) +
        C (4 * δ * (n - n')) * (qNormSq * qCoord j))) +
      (-C (β * (1 / n - 1 / n')) * (pNormSq * qCoord j) +
        C (2 * β ^ 2 * (1 - n' / n)) * (qNormSq * pCoord j) +
        C (4 * δ * (n - n')) * (qNormSq * qCoord j)) := by ring
  rw [hexp]
  exact jetLeZero_add (jetLeZero_mono (jetLeZero_iterPPrime1 hn j) (by omega))
    (jetLeZero_add
      (jetLeZero_add
        (jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous (isHomogeneous_deg3_pq j) (by omega)))
        (jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous (isHomogeneous_deg3_qp j) (by omega))))
      (jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous (isHomogeneous_deg3_qq j) (by omega))))

private lemma jetLeZero_iterPPrimeSq {n n' β δ : ℝ} (hn : n ≠ 0) :
    JetLeZero 3 (iterPPrimeSq n n' β δ -
      (pNormSq + C (4 * β * (n - n')) * pqInner +
        C (4 * β ^ 2 * (n - n') ^ 2) * qNormSq)) := by
  have hleadSq : iterPPrime1Lead n n' β 0 ^ 2 + iterPPrime1Lead n n' β 1 ^ 2 =
      pNormSq + C (4 * β * (n - n')) * pqInner +
        C (4 * β ^ 2 * (n - n') ^ 2) * qNormSq := by
    unfold iterPPrime1Lead pNormSq pqInner qNormSq
    simp only [map_mul, map_ofNat, map_pow]
    ring
  have hdiff : iterPPrimeSq n n' β δ -
      (iterPPrime1Lead n n' β 0 ^ 2 + iterPPrime1Lead n n' β 1 ^ 2) =
      (iterPPrime1 n n' β δ 0 - iterPPrime1Lead n n' β 0) *
        (iterPPrime1 n n' β δ 0 + iterPPrime1Lead n n' β 0) +
      (iterPPrime1 n n' β δ 1 - iterPPrime1Lead n n' β 1) *
        (iterPPrime1 n n' β δ 1 + iterPPrime1Lead n n' β 1) := by
    unfold iterPPrimeSq; ring
  rw [← hleadSq, hdiff]
  have hterm : ∀ j, JetLeZero 3
      ((iterPPrime1 n n' β δ j - iterPPrime1Lead n n' β j) *
        (iterPPrime1 n n' β δ j + iterPPrime1Lead n n' β j)) := by
    intro j
    have hp1_lead0 : JetLeZero 0 (iterPPrime1 n n' β δ j + iterPPrime1Lead n n' β j) := by
      have hsplit : iterPPrime1 n n' β δ j + iterPPrime1Lead n n' β j =
          (iterPPrime1 n n' β δ j - iterPPrime1Lead n n' β j) +
            C 2 * iterPPrime1Lead n n' β j := by
        simp only [map_ofNat]; ring
      have hhom : (iterPPrime1Lead n n' β j).IsHomogeneous 1 := by
        unfold iterPPrime1Lead
        exact (isHomogeneous_pCoord j).add
          ((isHomogeneous_C _ _).mul (isHomogeneous_qCoord j))
      rw [hsplit]
      exact jetLeZero_add
        (jetLeZero_mono (jetLeZero_iterPPrime1_lead2 hn j) (by omega))
        (jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous hhom (by omega)))
    refine jetLeZero_mul fun m₁ m₂ hdeg ↦ ?_
    by_cases hdeg1 : m₁.degree ≤ 2
    · exact Or.inl (coeff_eq_zero_of_jetLeZero (jetLeZero_iterPPrime1_lead2 hn j) hdeg1)
    · exact Or.inr (coeff_eq_zero_of_jetLeZero hp1_lead0 (by omega))
  exact jetLeZero_add (hterm 0) (hterm 1)

private lemma jet3Eq_iterQPrime {n n' β δ : ℝ} (hn : n ≠ 0) (hn' : n' ≠ 0) (i : Fin 2) :
    Jet3Eq (iterQPrime n n' β δ i) (refractionThirdOrderQ n n' β i) := by
  refine jet3Eq_of_sub_jetLeZero ?_
  have hp2_lead : JetLeZero 1 (iterPPrime2 n n' β δ i - iterPPrime1Lead n n' β i) := by
    have hexp : iterPPrime2 n n' β δ i - iterPPrime1Lead n n' β i =
        (iterPPrime1 n n' β δ i - iterPPrime1Lead n n' β i) +
          iterGradZetaQBar n β δ i * (C (1 / (2 * n')) * (iterPPrimeSq n n' β δ - pNormSq)) := by
      unfold iterPPrime2 iterPPrime1 sqrtMomentumJet2
      ring
    rw [hexp]
    refine jetLeZero_add
      (jetLeZero_mono (jetLeZero_iterPPrime1_lead2 hn i) (by omega))
      (jetLeZero_mul_left _ (jetLeZero_mul_left _ ?_))
    have h1 : iterPPrimeSq n n' β δ - pNormSq =
        (iterPPrimeSq n n' β δ - (pNormSq + C (4 * β * (n - n')) * pqInner +
          C (4 * β ^ 2 * (n - n') ^ 2) * qNormSq)) +
        (C (4 * β * (n - n')) * pqInner +
          C (4 * β ^ 2 * (n - n') ^ 2) * qNormSq) := by ring
    rw [h1]
    exact jetLeZero_add (jetLeZero_mono (jetLeZero_iterPPrimeSq hn) (by omega))
      (jetLeZero_add
        (jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous isHomogeneous_pqInner (by omega)))
        (jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous isHomogeneous_qNormSq (by omega))))
  have hq_exp : iterQPrime n n' β δ i - refractionThirdOrderQ n n' β i =
      -(iterZetaQBar n β δ - C β * qNormSq) * invSqrtMomentumJet2 n' * iterPPrime2 n n' β δ i -
      C β * qNormSq * (C (1 / (2 * n' ^ 3)) * pNormSq) * iterPPrime2 n n' β δ i -
      C (β * (1 / n')) * (qNormSq * (iterPPrime2 n n' β δ i - iterPPrime1Lead n n' β i)) +
      (iterQBar n β i - C β * qNormSq * C (1 / n') * iterPPrime1Lead n n' β i -
        refractionThirdOrderQ n n' β i) := by
    unfold iterQPrime invSqrtMomentumJet2
    rw [map_mul]
    generalize iterQBar n β i = qb, iterZetaQBar n β δ = zq, iterPPrime2 n n' β δ i = pp2,
      iterPPrime1Lead n n' β i = ppl, qNormSq = q2, pNormSq = p2,
      refractionThirdOrderQ n n' β i = rtq
    ring
  have hq_alg : iterQBar n β i - C β * qNormSq * C (1 / n') * iterPPrime1Lead n n' β i -
      refractionThirdOrderQ n n' β i = 0 := by
    have h1 : β / n - β * (1 / n') = β * (1 / n - 1 / n') := by ring
    have h2 : -(β * (1 / n') * (2 * β * (n - n'))) = 2 * β ^ 2 * (1 - n / n') := by
      field_simp [hn']; ring
    unfold iterQBar iterPPrime1Lead refractionThirdOrderQ
    generalize qCoord i = qi, pCoord i = pi, qNormSq = q2
    calc
      qi + C (β / n) * (q2 * pi) -
          C β * q2 * C (1 / n') * (pi + C (2 * β * (n - n')) * qi) -
          (qi + C (β * (1 / n - 1 / n')) * (q2 * pi) +
            C (2 * β ^ 2 * (1 - n / n')) * (q2 * qi))
          = (C (β / n - β * (1 / n')) - C (β * (1 / n - 1 / n'))) * (q2 * pi) +
            (C (-(β * (1 / n') * (2 * β * (n - n')))) - C (2 * β ^ 2 * (1 - n / n'))) *
              (q2 * qi) := by
            simp only [map_sub, map_mul, map_neg]; ring
      _ = 0 := by rw [h1, h2]; simp
  rw [hq_exp, hq_alg, add_zero]
  refine jetLeZero_sub (jetLeZero_sub ?_ ?_) ?_
  · exact jetLeZero_mul_right (jetLeZero_mul_right
      (jetLeZero_neg (jetLeZero_iterZetaQBar n β δ)) _) _
  · refine jetLeZero_mul_right ?_ _
    have : C β * qNormSq * (C (1 / (2 * n' ^ 3)) * pNormSq) =
        C (β * (1 / (2 * n' ^ 3))) * (qNormSq * pNormSq) := by
      simp only [map_mul]; ring
    rw [this]
    exact jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous
      (isHomogeneous_qNormSq.mul isHomogeneous_pNormSq) (by omega))
  · exact jetLeZero_mul_left _ (jet3Eq_zero_mul_hom2 isHomogeneous_qNormSq hp2_lead)

private lemma jet3Eq_iterPPrime2 {n n' β δ : ℝ} (hn : n ≠ 0) (hn' : n' ≠ 0) (i : Fin 2) :
    Jet3Eq (iterPPrime2 n n' β δ i) (refractionThirdOrderP n n' β δ i) := by
  refine jet3Eq_of_sub_jetLeZero ?_
  let sqLead : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
    pNormSq + C (4 * β * (n - n')) * pqInner + C (4 * β ^ 2 * (n - n') ^ 2) * qNormSq
  have hp_exp : iterPPrime2 n n' β δ i - refractionThirdOrderP n n' β δ i =
      (iterPPrime1 n n' β δ i - (iterPPrime1Lead n n' β i -
        C (β * (1 / n - 1 / n')) * (pNormSq * qCoord i) +
        C (2 * β ^ 2 * (1 - n' / n)) * (qNormSq * pCoord i) +
        C (4 * δ * (n - n')) * (qNormSq * qCoord i))) +
      (iterGradZetaQBar n β δ i - iterGradLead n β δ i) *
        (C (1 / (2 * n')) * (iterPPrimeSq n n' β δ - pNormSq)) +
      iterGradLead n β δ i * (C (1 / (2 * n')) * (iterPPrimeSq n n' β δ - sqLead)) +
      ((iterPPrime1Lead n n' β i -
        C (β * (1 / n - 1 / n')) * (pNormSq * qCoord i) +
        C (2 * β ^ 2 * (1 - n' / n)) * (qNormSq * pCoord i) +
        C (4 * δ * (n - n')) * (qNormSq * qCoord i)) +
        iterGradLead n β δ i * (C (1 / (2 * n')) * (sqLead - pNormSq)) -
        refractionThirdOrderP n n' β δ i) := by
    unfold iterPPrime2 iterPPrime1 sqrtMomentumJet2
    generalize iterPBar n β δ i = pb, iterGradZetaQBar n β δ i = gz, iterGradLead n β δ i = gl,
      iterPPrimeSq n n' β δ = pps, sqLead = sql, pNormSq = p2, iterPPrime1Lead n n' β i = ppl,
      qCoord i = qi, pCoord i = pi, qNormSq = q2, refractionThirdOrderP n n' β δ i = rtp
    ring
  have hp_alg : (iterPPrime1Lead n n' β i -
      C (β * (1 / n - 1 / n')) * (pNormSq * qCoord i) +
      C (2 * β ^ 2 * (1 - n' / n)) * (qNormSq * pCoord i) +
      C (4 * δ * (n - n')) * (qNormSq * qCoord i)) +
      iterGradLead n β δ i * (C (1 / (2 * n')) * (sqLead - pNormSq)) -
      refractionThirdOrderP n n' β δ i =
      C ((2 * β ^ 2 / n) * (1 / (2 * n')) * (4 * β * (n - n'))) *
        (pqInner * (qNormSq * pCoord i)) +
      C ((2 * β ^ 2 / n) * (1 / (2 * n')) * (4 * β ^ 2 * (n - n') ^ 2)) *
        (qNormSq * (qNormSq * pCoord i)) +
      C (4 * δ * (1 / (2 * n')) * (4 * β * (n - n'))) *
        (pqInner * (qNormSq * qCoord i)) +
      C (4 * δ * (1 / (2 * n')) * (4 * β ^ 2 * (n - n') ^ 2)) *
        (qNormSq * (qNormSq * qCoord i)) := by
    have hsq : sqLead - pNormSq =
        C (4 * β * (n - n')) * pqInner + C (4 * β ^ 2 * (n - n') ^ 2) * qNormSq := by
      dsimp only [sqLead]
      generalize pNormSq = p2, pqInner = pq, qNormSq = q2
      ring
    rw [hsq]
    have hsc_pq : (2 * β) * (1 / (2 * n') * (4 * β * (n - n'))) =
        -(4 * β ^ 2 * (1 - n / n')) := by
      field_simp [hn']; ring
    have hsc_qq : 4 * δ * (n - n') + (2 * β) * (1 / (2 * n') * (4 * β ^ 2 * (n - n') ^ 2)) =
        4 * (n - n') * (δ + β ^ 3 * (n - n') / n') := by
      field_simp [hn']
    unfold iterPPrime1Lead iterGradLead refractionThirdOrderP
    generalize qCoord i = qi, pCoord i = pi, qNormSq = q2, pNormSq = p2, pqInner = pq
    calc
      (pi + C (2 * β * (n - n')) * qi -
          C (β * (1 / n - 1 / n')) * (p2 * qi) +
          C (2 * β ^ 2 * (1 - n' / n)) * (q2 * pi) +
          C (4 * δ * (n - n')) * (q2 * qi)) +
          (C (2 * β) * qi + C (2 * β ^ 2 / n) * (q2 * pi) + C (4 * δ) * (q2 * qi)) *
          (C (1 / (2 * n')) *
            (C (4 * β * (n - n')) * pq + C (4 * β ^ 2 * (n - n') ^ 2) * q2)) -
        (pi + C (2 * β * (n - n')) * qi -
          C (β * (1 / n - 1 / n')) * (p2 * qi) +
          C (2 * β ^ 2 * (1 - n' / n)) * (q2 * pi) -
          C (4 * β ^ 2 * (1 - n / n')) * (pq * qi) +
          C (4 * (n - n') * (δ + β ^ 3 * (n - n') / n')) * (q2 * qi))
          = (C ((2 * β) * (1 / (2 * n') * (4 * β * (n - n')))) +
              C (4 * β ^ 2 * (1 - n / n'))) * (pq * qi) +
            (C (4 * δ * (n - n') + (2 * β) * (1 / (2 * n') * (4 * β ^ 2 * (n - n') ^ 2))) -
              C (4 * (n - n') * (δ + β ^ 3 * (n - n') / n'))) * (q2 * qi) +
            C ((2 * β ^ 2 / n) * (1 / (2 * n')) * (4 * β * (n - n'))) * (pq * (q2 * pi)) +
            C ((2 * β ^ 2 / n) * (1 / (2 * n')) * (4 * β ^ 2 * (n - n') ^ 2)) * (q2 * (q2 * pi)) +
            C (4 * δ * (1 / (2 * n')) * (4 * β * (n - n'))) * (pq * (q2 * qi)) +
            C (4 * δ * (1 / (2 * n')) * (4 * β ^ 2 * (n - n') ^ 2)) * (q2 * (q2 * qi)) := by
            simp only [map_add, map_mul]; ring
      _ = C ((2 * β ^ 2 / n) * (1 / (2 * n')) * (4 * β * (n - n'))) * (pq * (q2 * pi)) +
          C ((2 * β ^ 2 / n) * (1 / (2 * n')) * (4 * β ^ 2 * (n - n') ^ 2)) * (q2 * (q2 * pi)) +
          C (4 * δ * (1 / (2 * n')) * (4 * β * (n - n'))) * (pq * (q2 * qi)) +
          C (4 * δ * (1 / (2 * n')) * (4 * β ^ 2 * (n - n') ^ 2)) * (q2 * (q2 * qi)) := by
            rw [hsc_pq, hsc_qq, map_neg, neg_add_cancel, sub_self, zero_mul, zero_mul,
              zero_add, zero_add]
  rw [hp_exp, hp_alg]
  refine jetLeZero_add (jetLeZero_add (jetLeZero_add (jetLeZero_iterPPrime1 hn i) ?_) ?_) ?_
  · exact jetLeZero_mul_right (jetLeZero_iterGradZetaQBar n β δ i) _
  · exact jetLeZero_mul_left _ (jetLeZero_mul_left _ (jetLeZero_iterPPrimeSq hn))
  · refine jetLeZero_add (jetLeZero_add (jetLeZero_add ?_ ?_) ?_) ?_
    · exact jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous
        (isHomogeneous_pqInner.mul (isHomogeneous_deg3_qp i)) (by omega))
    · exact jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous
        (isHomogeneous_qNormSq.mul (isHomogeneous_deg3_qp i)) (by omega))
    · exact jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous
        (isHomogeneous_pqInner.mul (isHomogeneous_deg3_qq i)) (by omega))
    · exact jetLeZero_mul_left _ (jetLeZero_of_isHomogeneous
        (isHomogeneous_qNormSq.mul (isHomogeneous_deg3_qq i)) (by omega))

/-- Fixed-point iteration derivation of Eq. (`\ref{eq::primed}`): substituting the surface
$\zeta(\mathbf{q}) = \beta\lvert\mathbf{q}\rvert^2 + \delta(\lvert\mathbf{q}\rvert^2)^2$ and
$\nabla\zeta(\mathbf{q}) = (2\beta + 4\delta\lvert\mathbf{q}\rvert^2)\mathbf{q}$ into the
root-transformation equations (`\ref{eq::rootTransf}`) and (`\ref{eq::invRootTransf}`) yields
`refractionThirdOrderQ` and `refractionThirdOrderP` modulo degree $\ge 4$ (`Jet3Eq`). -/
theorem rootTransf_thirdOrder_jet {n n' β δ : ℝ} (hn : n ≠ 0) (hn' : n' ≠ 0) (i : Fin 2) :
    let qBar : Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := fun j ↦
      qCoord j + C (β / n) * (qNormSq * pCoord j)
    let qBarSq : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := qBar 0 ^ 2 + qBar 1 ^ 2
    let zetaQBar : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := C β * qBarSq + C δ * qBarSq ^ 2
    let gradZetaQBar : Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := fun j ↦
      (C (2 * β) + C (4 * δ) * qBarSq) * qBar j
    let pBar : Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := fun j ↦
      pCoord j + gradZetaQBar j * sqrtMomentumJet2 n
    let pPrime1 : Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := fun j ↦
      pBar j - gradZetaQBar j * sqrtMomentumJet2 n'
    let pPrimeSq : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := pPrime1 0 ^ 2 + pPrime1 1 ^ 2
    let pPrime2 : Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := fun j ↦
      pBar j - gradZetaQBar j * (C n' - C (1 / (2 * n')) * pPrimeSq)
    let qPrime : Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := fun j ↦
      qBar j - zetaQBar * invSqrtMomentumJet2 n' * pPrime2 j
    Jet3Eq (qPrime i) (refractionThirdOrderQ n n' β i) ∧
      Jet3Eq (pPrime2 i) (refractionThirdOrderP n n' β δ i) :=
  ⟨jet3Eq_iterQPrime hn hn' i, jet3Eq_iterPPrime2 hn hn' i⟩

end ThirdOrderExpansion

end Papers.arxiv_2206_05189
