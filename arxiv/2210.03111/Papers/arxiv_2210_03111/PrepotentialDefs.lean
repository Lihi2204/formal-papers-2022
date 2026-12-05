module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Coordinate Prepotential Calculus, Commutativity, and WDVV Definitions

This module defines the partial-derivative tensors, third-derivative matrices, commutativity
equations, WDVV systems, tangent-space multiplication, identity vector fields, and trigonometric
and logarithmic prepotential functions for the formalization of Maali Alkadhem and Misha Feigin,
*Commutativity equations and their trigonometric solutions* (`arXiv:2210.03111`).

## Main declarations

- `Papers.«arxiv-2210.03111».secondPartial`, `Papers.«arxiv-2210.03111».thirdPartial`,
  `Papers.«arxiv-2210.03111».thirdDerivMatrix`: second- and third-order partial derivatives
  $F_{ij}$, $F_{ijk}$, and matrices $F_i$.
- `Papers.«arxiv-2210.03111».SatisfiesCommutativityAt`,
  `Papers.«arxiv-2210.03111».SatisfiesCommutativityOn`: the commutativity equations
  $F_i F_j = F_j F_i$.
- `Papers.«arxiv-2210.03111».SatisfiesMetricWDVVAt`,
  `Papers.«arxiv-2210.03111».SatisfiesConstMetricWDVVAt`,
  `Papers.«arxiv-2210.03111».SatisfiesGeneralizedWDVVAt`: metric, constant-metric, and generalized
  WDVV equations.
- `Papers.«arxiv-2210.03111».tangentMul`, `Papers.«arxiv-2210.03111».identityBMatrix`,
  `Papers.«arxiv-2210.03111».directionalSecondPartial`,
  `Papers.«arxiv-2210.03111».IsIdentityFieldAt`: tangent-space multiplication and identity vector
  fields.
- `Papers.«arxiv-2210.03111».trigKernel`, `Papers.«arxiv-2210.03111».trigPrepotential`,
  `Papers.«arxiv-2210.03111».coordTrigPrepotential`,
  `Papers.«arxiv-2210.03111».rationalLogPrepotential`: trigonometric and logarithmic prepotentials.

## Source correspondence

- `\eqref{WDVV}`, `\eqref{G and e}`, `\eqref{commutativityEq}`, `\eqref{F.log}`
  (`main.tex:101-149`)
- `\eqref{trig.solution. general form 2}`, `\eqref{FF=FF.1}` (`main.tex:297-320`)
- `\eqref{WDVV with metric B form}`, `\eqref{FF.ch4}`, `\eqref{ab entry}` (`main.tex:1472-1538`)
- `\eqref{algebra.1}`, `\eqref{e the unity field}`, `\eqref{B matrix and e. formula}`,
  `\eqref{wdvv with const g}` (`main.tex:1995-2083`)

## Formalization notes

None in this definitions module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_03111

open scoped BigOperators Matrix

noncomputable section

section PrepotentialCalculus

variable {N : ℕ}

/-- Standard coordinate basis vector $e_i \in \mathbb{C}^N$. -/
def stdBasisVec (i : Fin N) : Fin N → ℂ :=
  Pi.single i 1

@[simp]
theorem stdBasisVec_apply (i j : Fin N) :
    stdBasisVec i j = if j = i then 1 else 0 := by
  simp [stdBasisVec, Pi.single_apply]

theorem stdBasisVec_def (i : Fin N) :
    stdBasisVec i = Pi.single i (1 : ℂ) := by
  rfl

/-- Second-order partial derivative $F_{ij}(x) = \frac{\partial^2 F}{\partial x^i \partial x^j}(x)$
of a function $F : \mathbb{C}^N \to \mathbb{C}$. -/
def secondPartial (F : (Fin N → ℂ) → ℂ) (x : Fin N → ℂ) (i j : Fin N) : ℂ :=
  iteratedFDeriv ℂ 2 F x ![stdBasisVec i, stdBasisVec j]

theorem secondPartial_def (F : (Fin N → ℂ) → ℂ) (x : Fin N → ℂ) (i j : Fin N) :
    secondPartial F x i j = iteratedFDeriv ℂ 2 F x ![stdBasisVec i, stdBasisVec j] := by
  rfl

/-- Third-order partial derivative
$F_{ijk}(x) = \frac{\partial^3 F}{\partial x^i \partial x^j \partial x^k}(x)$
of a function $F : \mathbb{C}^N \to \mathbb{C}$. -/
def thirdPartial (F : (Fin N → ℂ) → ℂ) (x : Fin N → ℂ) (i j k : Fin N) : ℂ :=
  iteratedFDeriv ℂ 3 F x ![stdBasisVec i, stdBasisVec j, stdBasisVec k]

theorem thirdPartial_def (F : (Fin N → ℂ) → ℂ) (x : Fin N → ℂ) (i j k : Fin N) :
    thirdPartial F x i j k =
      iteratedFDeriv ℂ 3 F x ![stdBasisVec i, stdBasisVec j, stdBasisVec k] := by
  rfl

/-- Symmetry of second-order partial derivatives $F_{ij}(x) = F_{ji}(x)$ when $F$ is $C^2$ at
$x$. -/
theorem secondPartial_symm {F : (Fin N → ℂ) → ℂ} {x : Fin N → ℂ}
    (hF : ContDiffAt ℂ 2 F x) (i j : Fin N) :
    secondPartial F x i j = secondPartial F x j i := by
  have hsymm : IsSymmSndFDerivAt ℂ F x :=
    hF.isSymmSndFDerivAt (by simp)
  exact hsymm.iteratedFDeriv_cons

/-- Symmetry of third-order partial derivatives in the first two indices $F_{ijk}(x) = F_{jik}(x)$
when $F$ is $C^3$ at $x$. -/
theorem thirdPartial_comm₁₂ {F : (Fin N → ℂ) → ℂ} {x : Fin N → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (i j k : Fin N) :
    thirdPartial F x i j k = thirdPartial F x j i k := by
  have hf' : ContDiffAt ℂ 2 (fderiv ℂ F) x := by
    have h3 : (2 : WithTop ℕ∞) + 1 ≤ (3 : WithTop ℕ∞) := by norm_num
    exact hF.fderiv_right h3
  have hsymm : IsSymmSndFDerivAt ℂ (fderiv ℂ F) x :=
    hf'.isSymmSndFDerivAt (by simp)
  have hstep (a b : Fin N) :
      thirdPartial F x a b k =
        iteratedFDeriv ℂ 2 (fderiv ℂ F) x ![stdBasisVec a, stdBasisVec b] (stdBasisVec k) := by
    rw [thirdPartial_def, iteratedFDeriv_succ_apply_right]
    have hinit : Fin.init ![stdBasisVec a, stdBasisVec b, stdBasisVec k] =
        ![stdBasisVec a, stdBasisVec b] := by
      ext r; fin_cases r <;> rfl
    rw [hinit]
    rfl
  rw [hstep i j, hstep j i, hsymm.iteratedFDeriv_cons]

/-- Symmetry of third-order partial derivatives in the last two indices $F_{ijk}(x) = F_{ikj}(x)$
when $F$ is $C^3$ at $x$. -/
theorem thirdPartial_comm₂₃ {F : (Fin N → ℂ) → ℂ} {x : Fin N → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (i j k : Fin N) :
    thirdPartial F x i j k = thirdPartial F x i k j := by
  rcases hF.contDiffOn (m := 3) le_rfl (by simp) with ⟨U, hU_nhds, hFU⟩
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hxV⟩
  have h2_le : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have heq : (fun y ↦ secondPartial F y j k) =ᶠ[nhds x] (fun y ↦ secondPartial F y k j) := by
    filter_upwards [hV_open.mem_nhds hxV] with y hy
    have hyC3 : ContDiffAt ℂ 3 F y :=
      (hFU.mono hVU y hy).contDiffAt (hV_open.mem_nhds hy)
    exact secondPartial_symm (hyC3.of_le h2_le) j k
  have hstep (b c : Fin N) :
      thirdPartial F x i b c = fderiv ℂ (fun y ↦ secondPartial F y b c) x (stdBasisVec i) := by
    rw [thirdPartial_def, iteratedFDeriv_succ_apply_left]
    let L := ContinuousMultilinearMap.apply ℂ (fun _ : Fin 2 ↦ Fin N → ℂ) ℂ
      ![stdBasisVec b, stdBasisVec c]
    have hfun : (fun y ↦ secondPartial F y b c) = L ∘ iteratedFDeriv ℂ 2 F := rfl
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ 2 F) x :=
      (hF.iteratedFDeriv_right (i := 2) (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfderiv : fderiv ℂ (L ∘ iteratedFDeriv ℂ 2 F) x =
        L.comp (fderiv ℂ (iteratedFDeriv ℂ 2 F) x) :=
      (L.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
    have htail : Fin.tail ![stdBasisVec i, stdBasisVec b, stdBasisVec c] =
        ![stdBasisVec b, stdBasisVec c] := by
      ext r; fin_cases r <;> rfl
    rw [hfun, hfderiv, htail]
    rfl
  rw [hstep j k, hstep k j, heq.fderiv_eq]

/-- Symmetry of third-order partial derivatives in the outer indices $F_{ijk}(x) = F_{kji}(x)$
when $F$ is $C^3$ at $x$. -/
theorem thirdPartial_comm₁₃ {F : (Fin N → ℂ) → ℂ} {x : Fin N → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (i j k : Fin N) :
    thirdPartial F x i j k = thirdPartial F x k j i := by
  rw [thirdPartial_comm₁₂ hF i j k, thirdPartial_comm₂₃ hF j i k, thirdPartial_comm₁₂ hF j k i]

/-- The $N \times N$ matrix $F_i(x)$ of third-order partial derivatives with entries
$(F_i(x))_{pq} = F_{ipq}(x)$. -/
def thirdDerivMatrix (F : (Fin N → ℂ) → ℂ) (x : Fin N → ℂ) (i : Fin N) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun p q ↦ thirdPartial F x i p q

@[simp]
theorem thirdDerivMatrix_apply (F : (Fin N → ℂ) → ℂ) (x : Fin N → ℂ) (i p q : Fin N) :
    thirdDerivMatrix F x i p q = thirdPartial F x i p q := by
  rfl

theorem thirdDerivMatrix_def (F : (Fin N → ℂ) → ℂ) (x : Fin N → ℂ) (i : Fin N) :
    thirdDerivMatrix F x i = Matrix.of fun p q ↦ thirdPartial F x i p q := by
  rfl

/-- Symmetry of the matrix $F_i(x)$ when $F$ is $C^3$ at $x$. -/
theorem thirdDerivMatrix_isSymm {F : (Fin N → ℂ) → ℂ} {x : Fin N → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (i : Fin N) :
    (thirdDerivMatrix F x i).IsSymm := by
  ext p q
  simp [Matrix.transpose_apply, thirdPartial_comm₂₃ hF]

/-- Individual summand $[F_i, F_j]_{(a,b)}^{\{m\}} = F_{iam} F_{jbm} - F_{ibm} F_{jam}$ of the
commutator entry. -/
def commutatorTerm (F : (Fin N → ℂ) → ℂ) (x : Fin N → ℂ) (i j a b m : Fin N) : ℂ :=
  thirdPartial F x i a m * thirdPartial F x j b m -
    thirdPartial F x i b m * thirdPartial F x j a m

@[simp]
theorem commutatorTerm_apply (F : (Fin N → ℂ) → ℂ) (x : Fin N → ℂ) (i j a b m : Fin N) :
    commutatorTerm F x i j a b m =
      thirdPartial F x i a m * thirdPartial F x j b m -
        thirdPartial F x i b m * thirdPartial F x j a m := by
  rfl

/-- Pointwise commutativity equations $F_i(x) F_j(x) = F_j(x) F_i(x)$ at a point
$x \in \mathbb{C}^N$ where $F$ is $C^3$. -/
def SatisfiesCommutativityAt (F : (Fin N → ℂ) → ℂ) (x : Fin N → ℂ) : Prop :=
  ContDiffAt ℂ 3 F x ∧
    ∀ i j : Fin N, thirdDerivMatrix F x i * thirdDerivMatrix F x j =
      thirdDerivMatrix F x j * thirdDerivMatrix F x i

@[simp]
theorem satisfiesCommutativityAt_iff (F : (Fin N → ℂ) → ℂ) (x : Fin N → ℂ) :
    SatisfiesCommutativityAt F x ↔
      ContDiffAt ℂ 3 F x ∧
        ∀ i j : Fin N, thirdDerivMatrix F x i * thirdDerivMatrix F x j =
          thirdDerivMatrix F x j * thirdDerivMatrix F x i := by
  rfl

/-- Commutativity equations $F_i F_j = F_j F_i$ holding at every point of a domain
$U \subseteq \mathbb{C}^N$. -/
def SatisfiesCommutativityOn (F : (Fin N → ℂ) → ℂ) (U : Set (Fin N → ℂ)) : Prop :=
  ∀ x ∈ U, SatisfiesCommutativityAt F x

@[simp]
theorem satisfiesCommutativityOn_iff (F : (Fin N → ℂ) → ℂ) (U : Set (Fin N → ℂ)) :
    SatisfiesCommutativityOn F U ↔ ∀ x ∈ U, SatisfiesCommutativityAt F x := by
  rfl

/-- Pointwise metric WDVV equations $F_i(x) B^{-1} F_j(x) = F_j(x) B^{-1} F_i(x)$ with respect to a
non-degenerate matrix $B = \sum_k A^k F_k(x)$. -/
def SatisfiesMetricWDVVAt (F : (Fin N → ℂ) → ℂ) (B : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℂ) : Prop :=
  ContDiffAt ℂ 3 F x ∧ IsUnit B.det ∧ (∃ A : Fin N → ℂ, B = ∑ k, A k • thirdDerivMatrix F x k) ∧
    ∀ i j : Fin N, thirdDerivMatrix F x i * B⁻¹ * thirdDerivMatrix F x j =
      thirdDerivMatrix F x j * B⁻¹ * thirdDerivMatrix F x i

@[simp]
theorem satisfiesMetricWDVVAt_iff (F : (Fin N → ℂ) → ℂ) (B : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℂ) :
    SatisfiesMetricWDVVAt F B x ↔
      ContDiffAt ℂ 3 F x ∧ IsUnit B.det ∧
        (∃ A : Fin N → ℂ, B = ∑ k, A k • thirdDerivMatrix F x k) ∧
        ∀ i j : Fin N, thirdDerivMatrix F x i * B⁻¹ * thirdDerivMatrix F x j =
          thirdDerivMatrix F x j * B⁻¹ * thirdDerivMatrix F x i := by
  rfl

/-- Metric WDVV equations $F_i(x) B(x)^{-1} F_j(x) = F_j(x) B(x)^{-1} F_i(x)$ on a domain
$U \subseteq \mathbb{C}^N$. -/
def SatisfiesMetricWDVVOn (F : (Fin N → ℂ) → ℂ)
    (B : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ) (U : Set (Fin N → ℂ)) : Prop :=
  ∀ x ∈ U, SatisfiesMetricWDVVAt F (B x) x

@[simp]
theorem satisfiesMetricWDVVOn_iff (F : (Fin N → ℂ) → ℂ)
    (B : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ) (U : Set (Fin N → ℂ)) :
    SatisfiesMetricWDVVOn F B U ↔ ∀ x ∈ U, SatisfiesMetricWDVVAt F (B x) x := by
  rfl

/-- Pointwise WDVV equations $F_{ij\alpha} g^{\alpha\beta} F_{\beta kl} =
F_{kj\alpha} g^{\alpha\beta} F_{\beta il}$ with respect to a matrix $g = (g^{\alpha\beta})$. -/
def SatisfiesConstMetricWDVVAt (F : (Fin N → ℂ) → ℂ) (g : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℂ) : Prop :=
  ContDiffAt ℂ 3 F x ∧
    ∀ i j k l : Fin N,
      ∑ α : Fin N, ∑ β : Fin N,
        thirdPartial F x i j α * g α β * thirdPartial F x β k l =
      ∑ α : Fin N, ∑ β : Fin N,
        thirdPartial F x k j α * g α β * thirdPartial F x β i l

@[simp]
theorem satisfiesConstMetricWDVVAt_iff (F : (Fin N → ℂ) → ℂ) (g : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℂ) :
    SatisfiesConstMetricWDVVAt F g x ↔
      ContDiffAt ℂ 3 F x ∧
        ∀ i j k l : Fin N,
          ∑ α : Fin N, ∑ β : Fin N,
            thirdPartial F x i j α * g α β * thirdPartial F x β k l =
          ∑ α : Fin N, ∑ β : Fin N,
            thirdPartial F x k j α * g α β * thirdPartial F x β i l := by
  rfl

/-- Constant-metric WDVV equations on a domain $U \subseteq \mathbb{C}^N$. -/
def SatisfiesConstMetricWDVVOn (F : (Fin N → ℂ) → ℂ) (g : Matrix (Fin N) (Fin N) ℂ)
    (U : Set (Fin N → ℂ)) : Prop :=
  ∀ x ∈ U, SatisfiesConstMetricWDVVAt F g x

@[simp]
theorem satisfiesConstMetricWDVVOn_iff (F : (Fin N → ℂ) → ℂ) (g : Matrix (Fin N) (Fin N) ℂ)
    (U : Set (Fin N → ℂ)) :
    SatisfiesConstMetricWDVVOn F g U ↔ ∀ x ∈ U, SatisfiesConstMetricWDVVAt F g x := by
  rfl

/-- Generalized WDVV equations $F_i(x) F_j(x)^{-1} F_k(x) = F_k(x) F_j(x)^{-1} F_i(x)$ when all
matrices $F_j(x)$ are invertible. -/
def SatisfiesGeneralizedWDVVAt (F : (Fin N → ℂ) → ℂ) (x : Fin N → ℂ) : Prop :=
  ContDiffAt ℂ 3 F x ∧ (∀ j : Fin N, IsUnit (thirdDerivMatrix F x j).det) ∧
    ∀ i j k : Fin N,
      thirdDerivMatrix F x i * (thirdDerivMatrix F x j)⁻¹ * thirdDerivMatrix F x k =
        thirdDerivMatrix F x k * (thirdDerivMatrix F x j)⁻¹ * thirdDerivMatrix F x i

@[simp]
theorem satisfiesGeneralizedWDVVAt_iff (F : (Fin N → ℂ) → ℂ) (x : Fin N → ℂ) :
    SatisfiesGeneralizedWDVVAt F x ↔
      ContDiffAt ℂ 3 F x ∧ (∀ j : Fin N, IsUnit (thirdDerivMatrix F x j).det) ∧
        ∀ i j k : Fin N,
          thirdDerivMatrix F x i * (thirdDerivMatrix F x j)⁻¹ * thirdDerivMatrix F x k =
            thirdDerivMatrix F x k * (thirdDerivMatrix F x j)⁻¹ * thirdDerivMatrix F x i := by
  rfl

/-- Tangent-space multiplication $(u \ast_x v)^k = \sum_{i,j} u^i v^j F_{ijk}(x)$ induced by the
third-order derivatives of $F$ at $x \in \mathbb{C}^N$. -/
def tangentMul (F : (Fin N → ℂ) → ℂ) (x u v : Fin N → ℂ) : Fin N → ℂ :=
  fun k ↦ ∑ i : Fin N, ∑ j : Fin N, u i * v j * thirdPartial F x i j k

@[simp]
theorem tangentMul_apply (F : (Fin N → ℂ) → ℂ) (x u v : Fin N → ℂ) (k : Fin N) :
    tangentMul F x u v k = ∑ i : Fin N, ∑ j : Fin N, u i * v j * thirdPartial F x i j k := by
  rfl

theorem tangentMul_def (F : (Fin N → ℂ) → ℂ) (x u v : Fin N → ℂ) :
    tangentMul F x u v = fun k ↦ ∑ i : Fin N, ∑ j : Fin N, u i * v j * thirdPartial F x i j k := by
  rfl

/-- Matrix $B(x)$ with entries $B_{ij}(x) = \sum_{k=1}^N e^k(x) F_{ijk}(x)$ associated to a vector
field $e$ and prepotential $F$. -/
def identityBMatrix (F : (Fin N → ℂ) → ℂ) (e : (Fin N → ℂ) → (Fin N → ℂ))
    (x : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ ∑ k : Fin N, e x k * thirdPartial F x i j k

@[simp]
theorem identityBMatrix_apply (F : (Fin N → ℂ) → ℂ) (e : (Fin N → ℂ) → (Fin N → ℂ))
    (x : Fin N → ℂ) (i j : Fin N) :
    identityBMatrix F e x i j = ∑ k : Fin N, e x k * thirdPartial F x i j k := by
  rfl

/-- Directional derivative $e(F_{ij})(x) = d(F_{ij})_x(e(x))$ of the second partial derivative
$F_{ij}$ along a vector field $e : \mathbb{C}^N \to \mathbb{C}^N$. -/
def directionalSecondPartial (F : (Fin N → ℂ) → ℂ) (e : (Fin N → ℂ) → (Fin N → ℂ))
    (x : Fin N → ℂ) (i j : Fin N) : ℂ :=
  fderiv ℂ (fun y ↦ secondPartial F y i j) x (e x)

theorem directionalSecondPartial_def (F : (Fin N → ℂ) → ℂ) (e : (Fin N → ℂ) → (Fin N → ℂ))
    (x : Fin N → ℂ) (i j : Fin N) :
    directionalSecondPartial F e x i j = fderiv ℂ (fun y ↦ secondPartial F y i j) x (e x) := by
  rfl

/-- When $F$ is $C^3$ at $x$, the directional derivative $e(F_{ij})(x)$ equals
$\sum_k e^k(x) F_{kij}(x)$. -/
theorem directionalSecondPartial_eq_sum {F : (Fin N → ℂ) → ℂ}
    (e : (Fin N → ℂ) → (Fin N → ℂ)) {x : Fin N → ℂ} (hF : ContDiffAt ℂ 3 F x) (i j : Fin N) :
    directionalSecondPartial F e x i j = ∑ k : Fin N, e x k * thirdPartial F x k i j := by
  rw [directionalSecondPartial_def]
  have he : e x = ∑ k : Fin N, e x k • stdBasisVec k := by
    ext m
    simp [stdBasisVec_apply]
  conv_lhs => rw [he, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  let L := ContinuousMultilinearMap.apply ℂ (fun _ : Fin 2 ↦ Fin N → ℂ) ℂ
    ![stdBasisVec i, stdBasisVec j]
  have hfun : (fun y ↦ secondPartial F y i j) = L ∘ iteratedFDeriv ℂ 2 F := rfl
  have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ 2 F) x :=
    (hF.iteratedFDeriv_right (i := 2) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfderiv : fderiv ℂ (L ∘ iteratedFDeriv ℂ 2 F) x =
      L.comp (fderiv ℂ (iteratedFDeriv ℂ 2 F) x) :=
    (L.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have htail : Fin.tail ![stdBasisVec k, stdBasisVec i, stdBasisVec j] =
      ![stdBasisVec i, stdBasisVec j] := by
    ext r; fin_cases r <;> rfl
  rw [thirdPartial_def, iteratedFDeriv_succ_apply_left, hfun, hfderiv, htail]
  rfl

/-- A vector field $e$ is the identity vector field of the tangent multiplication induced by $F$ at
$x$ if $e(x) \ast_x v = v$ for all $v \in \mathbb{C}^N$. -/
def IsIdentityFieldAt (F : (Fin N → ℂ) → ℂ) (e : (Fin N → ℂ) → (Fin N → ℂ))
    (x : Fin N → ℂ) : Prop :=
  ∀ v : Fin N → ℂ, tangentMul F x (e x) v = v

@[simp]
theorem isIdentityFieldAt_iff (F : (Fin N → ℂ) → ℂ) (e : (Fin N → ℂ) → (Fin N → ℂ))
    (x : Fin N → ℂ) :
    IsIdentityFieldAt F e x ↔ ∀ v : Fin N → ℂ, tangentMul F x (e x) v = v := by
  rfl

/-- A vector field $e$ is the identity vector field of the tangent multiplication on a domain
$U \subseteq \mathbb{C}^N$. -/
def IsIdentityFieldOn (F : (Fin N → ℂ) → ℂ) (e : (Fin N → ℂ) → (Fin N → ℂ))
    (U : Set (Fin N → ℂ)) : Prop :=
  ∀ x ∈ U, IsIdentityFieldAt F e x

@[simp]
theorem isIdentityFieldOn_iff (F : (Fin N → ℂ) → ℂ) (e : (Fin N → ℂ) → (Fin N → ℂ))
    (U : Set (Fin N → ℂ)) :
    IsIdentityFieldOn F e U ↔ ∀ x ∈ U, IsIdentityFieldAt F e x := by
  rfl

end PrepotentialCalculus

/-! ### Trigonometric Kernel and Prepotential Functions -/

section TrigPrepotential

/-- The trigonometric prepotential kernel
$f(z) = \frac{1}{6} i z^3 + \frac{1}{4} \mathrm{Li}_3(e^{-2iz})$ satisfying $f'''(z) = \cot z$
away from the principal trilogarithm branch cuts. -/
def trigKernel (z : ℂ) : ℂ :=
  (1 / 6 : ℂ) * Complex.I * z ^ 3 +
    (1 / 4 : ℂ) * TauCeti.Polylog.polylog 3 (Complex.exp (-2 * Complex.I * z))

theorem trigKernel_def (z : ℂ) :
    trigKernel z =
      (1 / 6 : ℂ) * Complex.I * z ^ 3 +
        (1 / 4 : ℂ) * TauCeti.Polylog.polylog 3 (Complex.exp (-2 * Complex.I * z)) := by
  rfl

/-- Standard symmetric $\mathbb{C}$-bilinear dot product $(x, y) = \sum_{i=1}^N x^i y^i$ on
$\mathbb{C}^N$. -/
def stdComplexBilin (N : ℕ) : LinearMap.BilinForm ℂ (Fin N → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y ↦ ∑ i : Fin N, x i * y i)
    (fun x₁ x₂ y ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun r x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun x y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun r x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)

@[simp]
theorem stdComplexBilin_apply {N : ℕ} (x y : Fin N → ℂ) :
    stdComplexBilin N x y = ∑ i : Fin N, x i * y i := by
  rfl

theorem stdComplexBilin_isSymm (N : ℕ) : (stdComplexBilin N).IsSymm :=
  ⟨fun x y ↦ by
    simp only [stdComplexBilin_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (y i)⟩

theorem stdComplexBilin_nondegenerate (N : ℕ) : (stdComplexBilin N).Nondegenerate := by
  constructor
  · intro x hx
    ext i
    simpa [stdComplexBilin_apply, stdBasisVec_apply] using hx (stdBasisVec i)
  · intro y hy
    ext i
    simpa [stdComplexBilin_apply, stdBasisVec_apply] using hy (stdBasisVec i)

/-- Regular complement $M_{\mathcal{A}} = \{x \in V \mid \forall \alpha \in \mathcal{A},\,
\sin B(\alpha, x) \neq 0\}$ of all trigonometric affine mirrors $B(\alpha, x) \in \pi \mathbb{Z}$.
-/
def TrigRegDomain {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (A : Finset V) : Set V :=
  {x : V | ∀ α ∈ A, Complex.sin (B α x) ≠ 0}

@[simp]
theorem mem_trigRegDomain {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : LinearMap.BilinForm ℂ V} {A : Finset V} {x : V} :
    x ∈ TrigRegDomain B A ↔ ∀ α ∈ A, Complex.sin (B α x) ≠ 0 := by
  rfl

/-- Single-valued holomorphic domain $\{x \in V \mid \forall \alpha \in \mathcal{A},\,
1 - e^{-2 i B(\alpha, x)} \in \mathrm{slitPlane}\}$ of `trigPrepotential` away from the principal
trilogarithm branch cuts. -/
def TrigAnalyticDomain {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (A : Finset V) : Set V :=
  {x : V | ∀ α ∈ A, 1 - Complex.exp (-2 * Complex.I * B α x) ∈ Complex.slitPlane}

@[simp]
theorem mem_trigAnalyticDomain {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : LinearMap.BilinForm ℂ V} {A : Finset V} {x : V} :
    x ∈ TrigAnalyticDomain B A ↔
      ∀ α ∈ A, 1 - Complex.exp (-2 * Complex.I * B α x) ∈ Complex.slitPlane := by
  rfl

/-- Trigonometric prepotential $F(x) = \sum_{\alpha \in \mathcal{A}} c_\alpha f(B(\alpha, x))$ on
$V$. -/
def trigPrepotential {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) (x : V) : ℂ :=
  ∑ α ∈ A, c α * trigKernel (B α x)

@[simp]
theorem trigPrepotential_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) (x : V) :
    trigPrepotential B A c x = ∑ α ∈ A, c α * trigKernel (B α x) := by
  rfl

/-- Coordinate trigonometric prepotential $F(x) = \sum_{\alpha \in \mathcal{A}} c_\alpha
f((\alpha, x))$ on $\mathbb{C}^N$. -/
def coordTrigPrepotential {N : ℕ} (A : Finset (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ)
    (x : Fin N → ℂ) : ℂ :=
  trigPrepotential (stdComplexBilin N) A c x

@[simp]
theorem coordTrigPrepotential_apply {N : ℕ} (A : Finset (Fin N → ℂ)) (c : (Fin N → ℂ) → ℂ)
    (x : Fin N → ℂ) :
    coordTrigPrepotential A c x = ∑ α ∈ A, c α * trigKernel (stdComplexBilin N α x) := by
  rfl

/-- Logarithmic rational prepotential $F(x) = \sum_{\alpha \in \mathcal{A}} B(\alpha, x)^2
\log B(\alpha, x)$ on $V$. -/
def rationalLogPrepotential {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (A : Finset V) (x : V) : ℂ :=
  ∑ α ∈ A, (B α x) ^ 2 * Complex.log (B α x)

@[simp]
theorem rationalLogPrepotential_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (A : Finset V) (x : V) :
    rationalLogPrepotential B A x = ∑ α ∈ A, (B α x) ^ 2 * Complex.log (B α x) := by
  rfl

/-- Single-valued holomorphic domain $\{x \in V \mid \forall \alpha \in \mathcal{A},\,
B(\alpha, x) \in \mathrm{slitPlane}\}$ of `rationalLogPrepotential`. -/
def RationalAnalyticDomain {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (A : Finset V) : Set V :=
  {x : V | ∀ α ∈ A, B α x ∈ Complex.slitPlane}

@[simp]
theorem mem_rationalAnalyticDomain {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : LinearMap.BilinForm ℂ V} {A : Finset V} {x : V} :
    x ∈ RationalAnalyticDomain B A ↔ ∀ α ∈ A, B α x ∈ Complex.slitPlane := by
  rfl

end TrigPrepotential

end

end Papers.arxiv_2210_03111
