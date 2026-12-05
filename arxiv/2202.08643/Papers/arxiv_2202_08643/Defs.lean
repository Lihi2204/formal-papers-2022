module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import PaperLib.Analysis.Electromagnetism.Basic

/-!
# Core Definitions for Topology, Waves, and the Refractive Index

Shared mathematical definitions and operator constructions for the formalization of
S. A. R. Horsley, *Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`),
under standard Lean axioms.

## Main declarations

* Coordinate calculus and complex plane geometry: `Vec2R`, `Vec2C`, `Vec4R`, `stdBasis`,
  `coordDeriv`, `matCoordDeriv`, `planarComplexEquiv`, `wirtingerDbar`, `wirtingerDz`,
  `hermitianInner`, `realSign`, `ePlus3`, `eMinus3`, `eZ3`, `ePlus2`, `eMinus2`.
* Differential-geometric connections and characteristic densities: `angleOneForm`,
  `sphericalNormal`, `solidAngleDensity`, `surfaceSpinConnection`, `complexTangentState`,
  `spinOneCrossOp`, `abelianBerryConnection`, `abelianBerryCurvature`, `firstChernDensity`,
  `leviCivita4`, `nonabelianCurvature`, `chernSimonsCurrent`, `secondChernDensity`.
* Wave operators, dispersion models, and zero-index conditions: `blochPermittivity`,
  `blochStatePlus`, `blochStateMinus`, `spectralAsymmetrySum`, `gyrotropicMaxwellSymbol`,
  `gyrotropicStateZero`, `gyrotropicStatePM`, `gyrotropicStatePMOrig`, `haldaneHamiltonian`,
  `honeycombVecA1`, `honeycombVecA2`, `haldaneCouplingG`, `haldaneCouplingF`, `inPlaneDir`,
  `inPlaneCrossEz`, `anisotropicIndexInvSq`, `anisotropicRefractiveIndex`,
  `bianisotropicMatrix`, `bianisotropicZeroIndexCond`, `freeSpaceKzBianisotropy`,
  `gyrotropicCompliance2D`, `gyrotropicStiffness2D`, `dirac2DSymbol`, `jackiwRebbiSpinor`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`):
* : `angleOneForm`.
* , ,
  : `sphericalNormal`, `solidAngleDensity`, `surfaceSpinConnection`.
* , , :
  `complexTangentState`, `abelianBerryConnection`, `spinOneCrossOp`.
* , , ,
  : `abelianBerryCurvature`, `firstChernDensity`,
  `nonabelianCurvature`, `secondChernDensity`, `chernSimonsCurrent`.
* , : `blochPermittivity`, `blochStatePlus`,
  `blochStateMinus`.
* , , ,
  , , ,
  : `spectralAsymmetrySum`, `haldaneHamiltonian`, `haldaneCouplingG`,
  `haldaneCouplingF`, `gyrotropicMaxwellSymbol`, `gyrotropicStatePM`, `gyrotropicStatePMOrig`,
  `gyrotropicStateZero`.
* , ,
  , ,
  , ,
  : `wirtingerDbar`, `wirtingerDz`, `anisotropicIndexInvSq`,
  `anisotropicRefractiveIndex`, `bianisotropicZeroIndexCond`, `gyrotropicCompliance2D`,
  `gyrotropicStiffness2D`, `dirac2DSymbol`, `jackiwRebbiSpinor`.

## Formalization Notes

In , the off-diagonal imaginary gyrotropy terms in the nonzero-eigenvalue
modes carry `-i α k_1, -i α k_2` in the source text rather than `+i α k_1, +i α k_2`; both the
repaired eigenvectors (`gyrotropicStatePM`) and the literal source expression
(`gyrotropicStatePMOrig`) are defined here so `GyrotropicMaxwell.lean` proves both the
counterexample and the repaired eigensystem.
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix Electromagnetism
open scoped Matrix

/-! ### Coordinate Spaces, Partial Derivatives, and Complex-Plane Identification -/

/-- Two-dimensional real coordinate vector space $\mathbb{R}^2$. -/
abbrev Vec2R : Type := Fin 2 → ℝ

/-- Two-dimensional complex coordinate vector space $\mathbb{C}^2$. -/
abbrev Vec2C : Type := Fin 2 → ℂ

/-- Four-dimensional real coordinate vector space $\mathbb{R}^4$. -/
abbrev Vec4R : Type := Fin 4 → ℝ

/-- Standard basis vector $e_i \in \mathbb{R}^d$. -/
def stdBasis {d : ℕ} (i : Fin d) : Fin d → ℝ := Pi.single i 1

lemma stdBasis_def {d : ℕ} (i : Fin d) : stdBasis i = Pi.single i 1 := by rfl

@[simp, grind =]
lemma stdBasis_apply {d : ℕ} (i j : Fin d) :
    stdBasis i j = if j = i then 1 else 0 := by
  simp [stdBasis, Pi.single_apply]

/-- For $d = 3$, `stdBasis` coincides with `Electromagnetism.stdBasisR`. -/
lemma stdBasis_fin3_eq (i : Fin 3) : stdBasis i = Electromagnetism.stdBasisR i := by rfl

/-- Coordinate partial derivative $\partial_i f(x) = Df(x)(e_i)$ on $\mathbb{R}^d$. -/
noncomputable def coordDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) : E :=
  fderiv ℝ f x (stdBasis i)

lemma coordDeriv_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (f : (Fin d → ℝ) → E) :
    coordDeriv i f = fun x ↦ fderiv ℝ f x (stdBasis i) := by rfl

@[simp, grind =]
lemma coordDeriv_apply {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin d) (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) :
    coordDeriv i f x = fderiv ℝ f x (stdBasis i) := by rfl

/-- For $d = 3$, `coordDeriv` coincides with `Electromagnetism.partialDerivC`. -/
lemma coordDeriv_fin3_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : Vec3R → E) (x : Vec3R) :
    coordDeriv i f x = Electromagnetism.partialDerivC i f x := by rfl

/-- Entrywise coordinate partial derivative $\partial_i M(x)$ of a complex matrix-valued field
$M : \mathbb{R}^d \to \mathbb{C}^{m \times n}$. -/
noncomputable def matCoordDeriv {d m n : ℕ} (i : Fin d)
    (M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) ℂ) (x : Fin d → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun a b ↦ coordDeriv i (fun y ↦ M y a b) x

lemma matCoordDeriv_def {d m n : ℕ} (i : Fin d) (M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) ℂ) :
    matCoordDeriv i M = fun x ↦ Matrix.of fun a b ↦ coordDeriv i (fun y ↦ M y a b) x := by rfl

@[simp, grind =]
lemma matCoordDeriv_apply {d m n : ℕ} (i : Fin d) (M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) ℂ)
    (x : Fin d → ℝ) (a : Fin m) (b : Fin n) :
    matCoordDeriv i M x a b = coordDeriv i (fun y ↦ M y a b) x := by rfl

/-- Real-linear equivalence identifying $(x, y) \in \mathbb{R}^2$ with $x + i y \in \mathbb{C}$. -/
def planarComplexEquiv : Vec2R ≃ₗ[ℝ] ℂ where
  toFun p := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
  map_add' p q := by simp; ring
  map_smul' c p := by simp [RingHom.id_apply, Complex.real_smul]; ring
  invFun z := ![z.re, z.im]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv z := by simp [Complex.re_add_im]

@[simp, grind =]
lemma planarComplexEquiv_apply (p : Vec2R) :
    planarComplexEquiv p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by rfl

@[simp, grind =]
lemma planarComplexEquiv_symm_apply_zero (z : ℂ) :
    planarComplexEquiv.symm z 0 = z.re := by rfl

@[simp, grind =]
lemma planarComplexEquiv_symm_apply_one (z : ℂ) :
    planarComplexEquiv.symm z 1 = z.im := by rfl

/-- Planar Cauchy-Riemann operator $\partial_x h + i \partial_y h$ ($2 \partial_{\bar{z}} h$). -/
noncomputable def wirtingerDbar (h : Vec2R → ℂ) (x : Vec2R) : ℂ :=
  coordDeriv 0 h x + Complex.I * coordDeriv 1 h x

lemma wirtingerDbar_def (h : Vec2R → ℂ) :
    wirtingerDbar h = fun x ↦ coordDeriv 0 h x + Complex.I * coordDeriv 1 h x := by rfl

@[simp, grind =]
lemma wirtingerDbar_apply (h : Vec2R → ℂ) (x : Vec2R) :
    wirtingerDbar h x = coordDeriv 0 h x + Complex.I * coordDeriv 1 h x := by rfl

/-- Conjugate planar Cauchy-Riemann operator $\partial_x h - i \partial_y h$
($2 \partial_z h$). -/
noncomputable def wirtingerDz (h : Vec2R → ℂ) (x : Vec2R) : ℂ :=
  coordDeriv 0 h x - Complex.I * coordDeriv 1 h x

lemma wirtingerDz_def (h : Vec2R → ℂ) :
    wirtingerDz h = fun x ↦ coordDeriv 0 h x - Complex.I * coordDeriv 1 h x := by rfl

@[simp, grind =]
lemma wirtingerDz_apply (h : Vec2R → ℂ) (x : Vec2R) :
    wirtingerDz h x = coordDeriv 0 h x - Complex.I * coordDeriv 1 h x := by rfl

/-- Dirac bra-ket Hermitian inner product $\langle u \mid v \rangle = \sum_i \overline{u_i} v_i$
on $\mathbb{C}^n$. -/
def hermitianInner {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, starRingEnd ℂ (u i) * v i

lemma hermitianInner_def {n : ℕ} :
    hermitianInner (n := n) = fun u v ↦ ∑ i : Fin n, starRingEnd ℂ (u i) * v i := by rfl

@[simp, grind =]
lemma hermitianInner_apply {n : ℕ} (u v : Fin n → ℂ) :
    hermitianInner u v = ∑ i : Fin n, starRingEnd ℂ (u i) * v i := by rfl

/-- For $n = 3$, `hermitianInner` coincides with `Electromagnetism.hermitianDot`. -/
lemma hermitianInner_fin3_eq (u v : Vec3C) :
    hermitianInner u v = Electromagnetism.hermitianDot u v := by rfl

/-- Real sign function returning $+1$ for $x > 0$, $-1$ for $x < 0$, and $0$ for $x = 0$. -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

lemma realSign_def :
    realSign = fun x : ℝ ↦ if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

@[simp]
lemma realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by
  simp [realSign, hx]

@[simp]
lemma realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  have hnp : ¬ 0 < x := not_lt.mpr hx.le
  simp [realSign, hnp, hx]

@[simp]
lemma realSign_zero : realSign 0 = 0 := by simp [realSign]

/-- Complex circular basis vector $e_+ = \frac{1}{\sqrt{2}}(e_x + i e_y) \in \mathbb{C}^3$. -/
noncomputable def ePlus3 : Vec3C :=
  ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0]

lemma ePlus3_def :
    ePlus3 = ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0] := by rfl

@[simp]
lemma ePlus3_zero : ePlus3 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl
@[simp]
lemma ePlus3_one : ePlus3 1 = Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl
@[simp]
lemma ePlus3_two : ePlus3 2 = 0 := by rfl

/-- Complex circular basis vector $e_- = \frac{1}{\sqrt{2}}(e_x - i e_y) \in \mathbb{C}^3$. -/
noncomputable def eMinus3 : Vec3C :=
  ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0]

lemma eMinus3_def :
    eMinus3 = ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, 0] := by rfl

@[simp]
lemma eMinus3_zero : eMinus3 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl
@[simp]
lemma eMinus3_one : eMinus3 1 = -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl
@[simp]
lemma eMinus3_two : eMinus3 2 = 0 := by rfl

/-- Out-of-plane unit vector $e_z = (0, 0, 1) \in \mathbb{C}^3$. -/
def eZ3 : Vec3C := ![0, 0, 1]

lemma eZ3_def : eZ3 = ![0, 0, 1] := by rfl

@[simp]
lemma eZ3_zero : eZ3 0 = 0 := by rfl
@[simp]
lemma eZ3_one : eZ3 1 = 0 := by rfl
@[simp]
lemma eZ3_two : eZ3 2 = 1 := by rfl

/-- Planar complex circular basis vector $e_+ = \frac{1}{\sqrt{2}}(1, i) \in \mathbb{C}^2$. -/
noncomputable def ePlus2 : Vec2C :=
  ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹]

lemma ePlus2_def :
    ePlus2 = ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹] := by rfl

@[simp]
lemma ePlus2_zero : ePlus2 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl
@[simp]
lemma ePlus2_one : ePlus2 1 = Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl

/-- Planar complex circular basis vector $e_- = \frac{1}{\sqrt{2}}(1, -i) \in \mathbb{C}^2$. -/
noncomputable def eMinus2 : Vec2C :=
  ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹]

lemma eMinus2_def :
    eMinus2 = ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹] := by rfl

@[simp]
lemma eMinus2_zero : eMinus2 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl
@[simp]
lemma eMinus2_one : eMinus2 1 = -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl

/-! ### Differential-Geometric Connections and Characteristic Densities -/

/-- Planar winding vector potential $A(x, y) = \frac{1}{x^2 + y^2}(-y, x)$ representing $d\theta$
on $\mathbb{R}^2 \setminus \{0\}$. -/
noncomputable def angleOneForm (x : Vec2R) : Vec2R :=
  ![-(x 1) / (x 0 ^ 2 + x 1 ^ 2), x 0 / (x 0 ^ 2 + x 1 ^ 2)]

lemma angleOneForm_def :
    angleOneForm = fun x : Vec2R ↦
      ![-(x 1) / (x 0 ^ 2 + x 1 ^ 2), x 0 / (x 0 ^ 2 + x 1 ^ 2)] := by rfl

@[simp, grind =]
lemma angleOneForm_zero (x : Vec2R) :
    angleOneForm x 0 = -(x 1) / (x 0 ^ 2 + x 1 ^ 2) := by rfl

@[simp, grind =]
lemma angleOneForm_one (x : Vec2R) :
    angleOneForm x 1 = x 0 / (x 0 ^ 2 + x 1 ^ 2) := by rfl

/-- Unit sphere parameterization $n(\theta, \phi) = (\sin\theta\cos\phi, \sin\theta\sin\phi,
\cos\theta) \in \mathbb{R}^3$. -/
noncomputable def sphericalNormal (θ φ : ℝ) : Vec3R :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

lemma sphericalNormal_def :
    sphericalNormal = fun θ φ : ℝ ↦
      ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := by rfl

@[simp]
lemma sphericalNormal_zero (θ φ : ℝ) :
    sphericalNormal θ φ 0 = Real.sin θ * Real.cos φ := by rfl
@[simp]
lemma sphericalNormal_one (θ φ : ℝ) :
    sphericalNormal θ φ 1 = Real.sin θ * Real.sin φ := by rfl
@[simp]
lemma sphericalNormal_two (θ φ : ℝ) :
    sphericalNormal θ φ 2 = Real.cos θ := by rfl

/-- Solid-angle Jacobian density $n(x) \cdot (\partial_0 n(x) \times \partial_1 n(x))$ of a map
$n : \mathbb{R}^2 \to \mathbb{R}^3$. -/
noncomputable def solidAngleDensity (n : Vec2R → Vec3R) (x : Vec2R) : ℝ :=
  n x ⬝ᵥ (coordDeriv 0 n x ⨯₃ coordDeriv 1 n x)

lemma solidAngleDensity_def (n : Vec2R → Vec3R) :
    solidAngleDensity n = fun x ↦ n x ⬝ᵥ (coordDeriv 0 n x ⨯₃ coordDeriv 1 n x) := by rfl

@[simp, grind =]
lemma solidAngleDensity_apply (n : Vec2R → Vec3R) (x : Vec2R) :
    solidAngleDensity n x = n x ⬝ᵥ (coordDeriv 0 n x ⨯₃ coordDeriv 1 n x) := by rfl

/-- Surface tangent-frame spin connection $A_j(x) = e_1(x) \cdot \partial_j e_2(x)$. -/
noncomputable def surfaceSpinConnection (e₁ e₂ : Vec2R → Vec3R) (j : Fin 2) (x : Vec2R) : ℝ :=
  e₁ x ⬝ᵥ coordDeriv j e₂ x

lemma surfaceSpinConnection_def (e₁ e₂ : Vec2R → Vec3R) (j : Fin 2) :
    surfaceSpinConnection e₁ e₂ j = fun x ↦ e₁ x ⬝ᵥ coordDeriv j e₂ x := by rfl

@[simp, grind =]
lemma surfaceSpinConnection_apply (e₁ e₂ : Vec2R → Vec3R) (j : Fin 2) (x : Vec2R) :
    surfaceSpinConnection e₁ e₂ j x = e₁ x ⬝ᵥ coordDeriv j e₂ x := by rfl

/-- Normalized complex tangent state $|\psi\rangle = \frac{1}{\sqrt{2}}(e_1 + i e_2) \in
\mathbb{C}^3$ associated to a pair of real vectors $e_1, e_2 \in \mathbb{R}^3$. -/
noncomputable def complexTangentState (e₁ e₂ : Vec3R) : Vec3C :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (realToComplexVec e₁ + Complex.I • realToComplexVec e₂)

lemma complexTangentState_def :
    complexTangentState = fun e₁ e₂ : Vec3R ↦
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (realToComplexVec e₁ + Complex.I • realToComplexVec e₂) := by
  rfl

@[simp, grind =]
lemma complexTangentState_apply (e₁ e₂ : Vec3R) (k : Fin 3) :
    complexTangentState e₁ e₂ k =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((e₁ k : ℂ) + Complex.I * (e₂ k : ℂ)) := by rfl

/-- Spin-$1$ Hermitian cross-product operator $\hat{L}(n) = i (n \times \cdot)$ as a $3 \times 3$
complex matrix. -/
def spinOneCrossOp (n : Vec3R) : Mat3C :=
  Matrix.of ![![0, -Complex.I * (n 2 : ℂ), Complex.I * (n 1 : ℂ)],
    ![Complex.I * (n 2 : ℂ), 0, -Complex.I * (n 0 : ℂ)],
    ![-Complex.I * (n 1 : ℂ), Complex.I * (n 0 : ℂ), 0]]

lemma spinOneCrossOp_def (n : Vec3R) :
    spinOneCrossOp n =
      Matrix.of ![![0, -Complex.I * (n 2 : ℂ), Complex.I * (n 1 : ℂ)],
        ![Complex.I * (n 2 : ℂ), 0, -Complex.I * (n 0 : ℂ)],
        ![-Complex.I * (n 1 : ℂ), Complex.I * (n 0 : ℂ), 0]] := by rfl

/-- Abelian Berry connection $A_j(x) = -i \langle \psi(x) \mid \partial_j \psi(x) \rangle$ of a
differentiable state family $\psi : \mathbb{R}^2 \to \mathbb{C}^n$. -/
noncomputable def abelianBerryConnection {n : ℕ} (ψ : Vec2R → Fin n → ℂ) (j : Fin 2)
    (x : Vec2R) : ℂ :=
  -Complex.I * hermitianInner (ψ x) (coordDeriv j ψ x)

lemma abelianBerryConnection_def {n : ℕ} (ψ : Vec2R → Fin n → ℂ) (j : Fin 2) :
    abelianBerryConnection ψ j =
      fun x ↦ -Complex.I * hermitianInner (ψ x) (coordDeriv j ψ x) := by rfl

@[simp, grind =]
lemma abelianBerryConnection_apply {n : ℕ} (ψ : Vec2R → Fin n → ℂ) (j : Fin 2) (x : Vec2R) :
    abelianBerryConnection ψ j x = -Complex.I * hermitianInner (ψ x) (coordDeriv j ψ x) := by rfl

/-- Abelian Berry curvature $\partial_0 A_1(x) - \partial_1 A_0(x)$ of $\psi : \mathbb{R}^2 \to
\mathbb{C}^n$. -/
noncomputable def abelianBerryCurvature {n : ℕ} (ψ : Vec2R → Fin n → ℂ) (x : Vec2R) : ℂ :=
  coordDeriv 0 (abelianBerryConnection ψ 1) x - coordDeriv 1 (abelianBerryConnection ψ 0) x

lemma abelianBerryCurvature_def {n : ℕ} (ψ : Vec2R → Fin n → ℂ) :
    abelianBerryCurvature ψ = fun x ↦
      coordDeriv 0 (abelianBerryConnection ψ 1) x -
        coordDeriv 1 (abelianBerryConnection ψ 0) x := by rfl

@[simp, grind =]
lemma abelianBerryCurvature_apply {n : ℕ} (ψ : Vec2R → Fin n → ℂ) (x : Vec2R) :
    abelianBerryCurvature ψ x =
      coordDeriv 0 (abelianBerryConnection ψ 1) x -
        coordDeriv 1 (abelianBerryConnection ψ 0) x := by rfl

/-- First Chern density $c_1(x) = \frac{1}{2\pi}(\partial_0 A_1(x) - \partial_1 A_0(x))$. -/
noncomputable def firstChernDensity {n : ℕ} (ψ : Vec2R → Fin n → ℂ) (x : Vec2R) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * abelianBerryCurvature ψ x

lemma firstChernDensity_def {n : ℕ} (ψ : Vec2R → Fin n → ℂ) :
    firstChernDensity ψ = fun x ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * abelianBerryCurvature ψ x := by rfl

@[simp, grind =]
lemma firstChernDensity_apply {n : ℕ} (ψ : Vec2R → Fin n → ℂ) (x : Vec2R) :
    firstChernDensity ψ x = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * abelianBerryCurvature ψ x := by rfl

/-- Totally antisymmetric four-dimensional Levi-Civita symbol $\varepsilon_{ijkl} \in \{-1,0,1\}$
for $i, j, k, l \in \mathrm{Fin}\,4$. -/
noncomputable def leviCivita4 (i j k l : Fin 4) : ℤ :=
  if h : Function.Injective ![i, j, k, l] then
    (Equiv.Perm.sign (Equiv.ofBijective ![i, j, k, l] (Finite.injective_iff_bijective.mp h)) : ℤ)
  else 0

lemma leviCivita4_def (i j k l : Fin 4) :
    leviCivita4 i j k l =
      if h : Function.Injective ![i, j, k, l] then
        (Equiv.Perm.sign (Equiv.ofBijective ![i, j, k, l]
          (Finite.injective_iff_bijective.mp h)) : ℤ)
      else 0 := by rfl

/-- Non-abelian bundle curvature component
$\Omega_{ij}(x) = \frac{1}{2}(\partial_i A_j - \partial_j A_i + i [A_i, A_j])$ for a matrix-valued
connection $A_\mu : \mathbb{R}^d \to \mathbb{C}^{N \times N}$. -/
noncomputable def nonabelianCurvature {d N : ℕ}
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (i j : Fin d) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((2 : ℂ)⁻¹) • (matCoordDeriv i (A j) x - matCoordDeriv j (A i) x +
    Complex.I • (A i x * A j x - A j x * A i x))

lemma nonabelianCurvature_def {d N : ℕ}
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (i j : Fin d) :
    nonabelianCurvature A i j = fun x ↦
      ((2 : ℂ)⁻¹) • (matCoordDeriv i (A j) x - matCoordDeriv j (A i) x +
        Complex.I • (A i x * A j x - A j x * A i x)) := by rfl

@[simp, grind =]
lemma nonabelianCurvature_apply {d N : ℕ}
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (i j : Fin d) (x : Fin d → ℝ) :
    nonabelianCurvature A i j x =
      ((2 : ℂ)⁻¹) • (matCoordDeriv i (A j) x - matCoordDeriv j (A i) x +
        Complex.I • (A i x * A j x - A j x * A i x)) := by rfl

/-- Second Chern density $c_2(x) = \frac{1}{8\pi^2} \sum_{i,j,k,l} \varepsilon_{ijkl}
\mathrm{tr}[\Omega_{ij}(x) \Omega_{kl}(x)]$ on $\mathbb{R}^4$. -/
noncomputable def secondChernDensity {N : ℕ}
    (A : Fin 4 → Vec4R → Matrix (Fin N) (Fin N) ℂ) (x : Vec4R) : ℂ :=
  ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      (leviCivita4 i j k l : ℂ) *
        (nonabelianCurvature A i j x * nonabelianCurvature A k l x).trace

lemma secondChernDensity_def {N : ℕ} (A : Fin 4 → Vec4R → Matrix (Fin N) (Fin N) ℂ) :
    secondChernDensity A = fun x ↦
      ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          (leviCivita4 i j k l : ℂ) *
            (nonabelianCurvature A i j x * nonabelianCurvature A k l x).trace := by rfl

@[simp, grind =]
lemma secondChernDensity_apply {N : ℕ} (A : Fin 4 → Vec4R → Matrix (Fin N) (Fin N) ℂ)
    (x : Vec4R) :
    secondChernDensity A x =
      ((8 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          (leviCivita4 i j k l : ℂ) *
            (nonabelianCurvature A i j x * nonabelianCurvature A k l x).trace := by rfl

/-- Four-dimensional Chern-Simons matrix current
$S_i(x) = \sum_{j,k,l} \varepsilon_{ijkl} (A_j \partial_k A_l + \frac{2 i}{3} A_j A_k A_l)$. -/
noncomputable def chernSimonsCurrent {N : ℕ}
    (A : Fin 4 → Vec4R → Matrix (Fin N) (Fin N) ℂ) (i : Fin 4) (x : Vec4R) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
    (leviCivita4 i j k l : ℂ) •
      (A j x * matCoordDeriv k (A l) x + ((2 * Complex.I / 3 : ℂ)) • (A j x * A k x * A l x))

lemma chernSimonsCurrent_def {N : ℕ} (A : Fin 4 → Vec4R → Matrix (Fin N) (Fin N) ℂ) (i : Fin 4) :
    chernSimonsCurrent A i = fun x ↦
      ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (leviCivita4 i j k l : ℂ) •
          (A j x * matCoordDeriv k (A l) x +
            ((2 * Complex.I / 3 : ℂ)) • (A j x * A k x * A l x)) := by rfl

@[simp, grind =]
lemma chernSimonsCurrent_apply {N : ℕ} (A : Fin 4 → Vec4R → Matrix (Fin N) (Fin N) ℂ)
    (i : Fin 4) (x : Vec4R) :
    chernSimonsCurrent A i x =
      ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (leviCivita4 i j k l : ℂ) •
          (A j x * matCoordDeriv k (A l) x +
            ((2 * Complex.I / 3 : ℂ)) • (A j x * A k x * A l x)) := by rfl

/-! ### Wave Operators, Dispersion Models, and Zero-Index Conditions -/

/-- Two-by-two lossless anisotropic in-plane permittivity family
$V_0 I_2 + V (n(\theta, \phi) \cdot \sigma)$ parameterized over the Bloch sphere. -/
noncomputable def blochPermittivity (V₀ V θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (V₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + V • TauCeti.pauli (sphericalNormal θ φ)

lemma blochPermittivity_def :
    blochPermittivity = fun V₀ V θ φ : ℝ ↦
      (V₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + V • TauCeti.pauli (sphericalNormal θ φ) := by
  rfl

@[simp, grind =]
lemma blochPermittivity_apply (V₀ V θ φ : ℝ) :
    blochPermittivity V₀ V θ φ =
      (V₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + V • TauCeti.pauli (sphericalNormal θ φ) := by
  rfl

/-- Upper Bloch-sphere polarization eigenstate
$|\psi_+(\theta, \phi)\rangle = (\cos(\theta/2), \sin(\theta/2) e^{i\phi})$. -/
noncomputable def blochStatePlus (θ φ : ℝ) : Vec2C :=
  ![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))]

lemma blochStatePlus_def (θ φ : ℝ) :
    blochStatePlus θ φ =
      ![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))] := by
  rfl

@[simp]
lemma blochStatePlus_zero (θ φ : ℝ) : blochStatePlus θ φ 0 = (Real.cos (θ / 2) : ℂ) := by rfl
@[simp]
lemma blochStatePlus_one (θ φ : ℝ) :
    blochStatePlus θ φ 1 = (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by rfl

/-- Lower Bloch-sphere polarization eigenstate
$|\psi_-(\theta, \phi)\rangle = (\sin(\theta/2) e^{-i\phi}, -\cos(\theta/2))$. -/
noncomputable def blochStateMinus (θ φ : ℝ) : Vec2C :=
  ![(Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)), -(Real.cos (θ / 2) : ℂ)]

lemma blochStateMinus_def (θ φ : ℝ) :
    blochStateMinus θ φ =
      ![(Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)),
        -(Real.cos (θ / 2) : ℂ)] := by rfl

@[simp]
lemma blochStateMinus_zero (θ φ : ℝ) :
    blochStateMinus θ φ 0 = (Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) := by rfl
@[simp]
lemma blochStateMinus_one (θ φ : ℝ) : blochStateMinus θ φ 1 = -(Real.cos (θ / 2) : ℂ) := by rfl

/-- Finite-band spectral asymmetry $\nu = \frac{1}{2} \sum_n \mathrm{sign}(\lambda_n)$. -/
noncomputable def spectralAsymmetrySum {N : ℕ} (eig : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n : Fin N, realSign (eig n)

lemma spectralAsymmetrySum_def {N : ℕ} :
    spectralAsymmetrySum (N := N) = fun eig ↦ (1 / 2 : ℝ) * ∑ n : Fin N, realSign (eig n) := by
  rfl

@[simp, grind =]
lemma spectralAsymmetrySum_apply {N : ℕ} (eig : Fin N → ℝ) :
    spectralAsymmetrySum eig = (1 / 2 : ℝ) * ∑ n : Fin N, realSign (eig n) := by rfl

/-- First honeycomb Bravais lattice vector $a_1 = \frac{d}{2}(1, \sqrt{3}) \in \mathbb{R}^2$. -/
noncomputable def honeycombVecA1 (d : ℝ) : Vec2R :=
  ![d / 2, d * Real.sqrt 3 / 2]

lemma honeycombVecA1_def (d : ℝ) :
    honeycombVecA1 d = ![d / 2, d * Real.sqrt 3 / 2] := by rfl

@[simp]
lemma honeycombVecA1_zero (d : ℝ) : honeycombVecA1 d 0 = d / 2 := by rfl
@[simp]
lemma honeycombVecA1_one (d : ℝ) : honeycombVecA1 d 1 = d * Real.sqrt 3 / 2 := by rfl

/-- Second honeycomb Bravais lattice vector $a_2 = \frac{d}{2}(-1, \sqrt{3}) \in \mathbb{R}^2$. -/
noncomputable def honeycombVecA2 (d : ℝ) : Vec2R :=
  ![-(d / 2), d * Real.sqrt 3 / 2]

lemma honeycombVecA2_def (d : ℝ) :
    honeycombVecA2 d = ![-(d / 2), d * Real.sqrt 3 / 2] := by rfl

@[simp]
lemma honeycombVecA2_zero (d : ℝ) : honeycombVecA2 d 0 = -(d / 2) := by rfl
@[simp]
lemma honeycombVecA2_one (d : ℝ) : honeycombVecA2 d 1 = d * Real.sqrt 3 / 2 := by rfl

/-- Nearest-neighbor honeycomb Bloch coupling $g(K)$ for lattice constant $d$ and coupling
$\alpha$. -/
noncomputable def haldaneCouplingG (α d : ℝ) (K : Vec2R) : ℂ :=
  (α : ℂ) * Complex.exp (-Complex.I * ((K 1 * d / Real.sqrt 3 : ℝ) : ℂ)) *
    (1 + Complex.exp (Complex.I * ((K ⬝ᵥ honeycombVecA1 d : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((K ⬝ᵥ honeycombVecA2 d : ℝ) : ℂ)))

lemma haldaneCouplingG_def (α d : ℝ) :
    haldaneCouplingG α d = fun K : Vec2R ↦
      (α : ℂ) * Complex.exp (-Complex.I * ((K 1 * d / Real.sqrt 3 : ℝ) : ℂ)) *
        (1 + Complex.exp (Complex.I * ((K ⬝ᵥ honeycombVecA1 d : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((K ⬝ᵥ honeycombVecA2 d : ℝ) : ℂ))) := by rfl

@[simp, grind =]
lemma haldaneCouplingG_apply (α d : ℝ) (K : Vec2R) :
    haldaneCouplingG α d K =
      (α : ℂ) * Complex.exp (-Complex.I * ((K 1 * d / Real.sqrt 3 : ℝ) : ℂ)) *
        (1 + Complex.exp (Complex.I * ((K ⬝ᵥ honeycombVecA1 d : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((K ⬝ᵥ honeycombVecA2 d : ℝ) : ℂ))) := by rfl

/-- Time-reversal-breaking Haldane next-nearest-neighbor Bloch coupling $f(K)$. -/
noncomputable def haldaneCouplingF (β d : ℝ) (K : Vec2R) : ℝ :=
  2 * β * (Real.sin (K 0 * d) - Real.sin ((K 0 + Real.sqrt 3 * K 1) * d / 2) -
    Real.sin ((K 0 - Real.sqrt 3 * K 1) * d / 2))

lemma haldaneCouplingF_def (β d : ℝ) :
    haldaneCouplingF β d = fun K : Vec2R ↦
      2 * β * (Real.sin (K 0 * d) - Real.sin ((K 0 + Real.sqrt 3 * K 1) * d / 2) -
        Real.sin ((K 0 - Real.sqrt 3 * K 1) * d / 2)) := by rfl

@[simp, grind =]
lemma haldaneCouplingF_apply (β d : ℝ) (K : Vec2R) :
    haldaneCouplingF β d K =
      2 * β * (Real.sin (K 0 * d) - Real.sin ((K 0 + Real.sqrt 3 * K 1) * d / 2) -
        Real.sin ((K 0 - Real.sqrt 3 * K 1) * d / 2)) := by rfl

/-- Traceless two-band resonator Bloch operator
$\hat{L}(K) = -f(K) \sigma_z - \mathrm{Re}\,g(K) \sigma_x + \mathrm{Im}\,g(K) \sigma_y$. -/
def haldaneHamiltonian (f : ℝ) (g : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![-g.re, g.im, -f]

lemma haldaneHamiltonian_def :
    haldaneHamiltonian = fun (f : ℝ) (g : ℂ) ↦ TauCeti.pauli ![-g.re, g.im, -f] := by rfl

@[simp, grind =]
lemma haldaneHamiltonian_apply (f : ℝ) (g : ℂ) :
    haldaneHamiltonian f g = TauCeti.pauli ![-g.re, g.im, -f] := by rfl

/-- Homogeneous planar gyrotropic TM Maxwell Fourier symbol
$L(\alpha, k_1, k_2) \in \mathbb{C}^{3 \times 3}$. -/
def gyrotropicMaxwellSymbol (α k₁ k₂ : ℝ) : Mat3C :=
  Matrix.of ![![0, Complex.I * (α : ℂ), -(k₂ : ℂ)],
    ![-Complex.I * (α : ℂ), 0, (k₁ : ℂ)],
    ![-(k₂ : ℂ), (k₁ : ℂ), 0]]

lemma gyrotropicMaxwellSymbol_def (α k₁ k₂ : ℝ) :
    gyrotropicMaxwellSymbol α k₁ k₂ =
      Matrix.of ![![0, Complex.I * (α : ℂ), -(k₂ : ℂ)],
        ![-Complex.I * (α : ℂ), 0, (k₁ : ℂ)],
        ![-(k₂ : ℂ), (k₁ : ℂ), 0]] := by rfl

/-- Zero-eigenvalue longitudinal eigenmode $|\psi_0\rangle$ of `gyrotropicMaxwellSymbol`. -/
noncomputable def gyrotropicStateZero (α k₁ k₂ : ℝ) : Vec3C :=
  let S := Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2)
  ((S : ℝ) : ℂ)⁻¹ • ![(k₁ : ℂ), (k₂ : ℂ), Complex.I * (α : ℂ)]

lemma gyrotropicStateZero_def (α k₁ k₂ : ℝ) :
    gyrotropicStateZero α k₁ k₂ =
      ((Real.sqrt (k₁ ^ 2 + k₂ ^ 2 + α ^ 2) : ℝ) : ℂ)⁻¹ •
        ![(k₁ : ℂ), (k₂ : ℂ), Complex.I * (α : ℂ)] := by rfl

/-- Repaired nonzero-eigenvalue eigenmode $|\psi_\pm\rangle$ of `gyrotropicMaxwellSymbol` for
$\lambda = s \sqrt{k_1^2 + k_2^2 + \alpha^2}$ ($s = \pm 1$), with $+i \alpha k_1, +i \alpha k_2$. -/
noncomputable def gyrotropicStatePM (s α k₁ k₂ : ℝ) : Vec3C :=
  let ksq := k₁ ^ 2 + k₂ ^ 2
  let k := Real.sqrt ksq
  let S := Real.sqrt (ksq + α ^ 2)
  let lam := s * S
  ((Real.sqrt 2 * k * S : ℝ) : ℂ)⁻¹ •
    ![-(lam : ℂ) * (k₂ : ℂ) + Complex.I * (α : ℂ) * (k₁ : ℂ),
      (lam : ℂ) * (k₁ : ℂ) + Complex.I * (α : ℂ) * (k₂ : ℂ),
      (ksq : ℂ)]

lemma gyrotropicStatePM_def (s α k₁ k₂ : ℝ) :
    gyrotropicStatePM s α k₁ k₂ =
      let ksq := k₁ ^ 2 + k₂ ^ 2
      let k := Real.sqrt ksq
      let S := Real.sqrt (ksq + α ^ 2)
      let lam := s * S
      ((Real.sqrt 2 * k * S : ℝ) : ℂ)⁻¹ •
        ![-(lam : ℂ) * (k₂ : ℂ) + Complex.I * (α : ℂ) * (k₁ : ℂ),
          (lam : ℂ) * (k₁ : ℂ) + Complex.I * (α : ℂ) * (k₂ : ℂ),
          (ksq : ℂ)] := by rfl

/-- Literal source vector from  carrying `-i α k_1, -i α k_2` (which is an
eigenvector of `gyrotropicMaxwellSymbol (-α) k₁ k₂` rather than `gyrotropicMaxwellSymbol α k₁ k₂`
whenever $\alpha \neq 0$ and $(k_1, k_2) \neq 0$). -/
noncomputable def gyrotropicStatePMOrig (s α k₁ k₂ : ℝ) : Vec3C :=
  gyrotropicStatePM s (-α) k₁ k₂

lemma gyrotropicStatePMOrig_def (s α k₁ k₂ : ℝ) :
    gyrotropicStatePMOrig s α k₁ k₂ = gyrotropicStatePM s (-α) k₁ k₂ := by rfl

/-- In-plane propagation unit vector $n(\theta) = (\cos\theta, \sin\theta) \in \mathbb{R}^2$. -/
noncomputable def inPlaneDir (θ : ℝ) : Vec2R := ![Real.cos θ, Real.sin θ]

lemma inPlaneDir_def (θ : ℝ) : inPlaneDir θ = ![Real.cos θ, Real.sin θ] := by rfl

@[simp]
lemma inPlaneDir_zero (θ : ℝ) : inPlaneDir θ 0 = Real.cos θ := by rfl
@[simp]
lemma inPlaneDir_one (θ : ℝ) : inPlaneDir θ 1 = Real.sin θ := by rfl

/-- Rotated in-plane propagation vector $n(\theta) \times e_z = (\sin\theta, -\cos\theta) \in
\mathbb{C}^2$. -/
noncomputable def inPlaneCrossEz (θ : ℝ) : Vec2C :=
  ![(Real.sin θ : ℂ), -(Real.cos θ : ℂ)]

lemma inPlaneCrossEz_def (θ : ℝ) :
    inPlaneCrossEz θ = ![(Real.sin θ : ℂ), -(Real.cos θ : ℂ)] := by rfl

@[simp]
lemma inPlaneCrossEz_zero (θ : ℝ) : inPlaneCrossEz θ 0 = (Real.sin θ : ℂ) := by rfl
@[simp]
lemma inPlaneCrossEz_one (θ : ℝ) : inPlaneCrossEz θ 1 = -(Real.cos θ : ℂ) := by rfl

/-- Inverse-square refractive index quadratic form
$(n(\theta) \times e_z)^\dagger \varepsilon_\parallel^{-1} (n(\theta) \times e_z)$ for a planar
TM wave. -/
noncomputable def anisotropicIndexInvSq (εInv : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) : ℂ :=
  hermitianInner (inPlaneCrossEz θ) (εInv *ᵥ inPlaneCrossEz θ)

lemma anisotropicIndexInvSq_def (εInv : Matrix (Fin 2) (Fin 2) ℂ) :
    anisotropicIndexInvSq εInv =
      fun θ : ℝ ↦ hermitianInner (inPlaneCrossEz θ) (εInv *ᵥ inPlaneCrossEz θ) := by rfl

@[simp, grind =]
lemma anisotropicIndexInvSq_apply (εInv : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) :
    anisotropicIndexInvSq εInv θ =
      hermitianInner (inPlaneCrossEz θ) (εInv *ᵥ inPlaneCrossEz θ) := by rfl

/-- Spectral angle-dependent refractive index formula
$n(\theta) = \sqrt{\frac{\varepsilon_1 \varepsilon_2}{\varepsilon_2 |\langle e_1 \mid
n(\theta) \times e_z\rangle|^2 + \varepsilon_1 |\langle e_2 \mid n(\theta) \times e_z\rangle|^2}}$
for positive principal permittivities $\varepsilon_1, \varepsilon_2$ and orthonormal eigenvectors
$e_1, e_2 \in \mathbb{C}^2$. -/
noncomputable def anisotropicRefractiveIndex (ε₁ ε₂ : ℝ) (e₁ e₂ : Vec2C) (θ : ℝ) : ℝ :=
  Real.sqrt ((ε₁ * ε₂) /
    (ε₂ * Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) +
      ε₁ * Complex.normSq (hermitianInner e₂ (inPlaneCrossEz θ))))

lemma anisotropicRefractiveIndex_def (ε₁ ε₂ : ℝ) (e₁ e₂ : Vec2C) :
    anisotropicRefractiveIndex ε₁ ε₂ e₁ e₂ = fun θ : ℝ ↦
      Real.sqrt ((ε₁ * ε₂) /
        (ε₂ * Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) +
          ε₁ * Complex.normSq (hermitianInner e₂ (inPlaneCrossEz θ)))) := by rfl

@[simp, grind =]
lemma anisotropicRefractiveIndex_apply (ε₁ ε₂ : ℝ) (e₁ e₂ : Vec2C) (θ : ℝ) :
    anisotropicRefractiveIndex ε₁ ε₂ e₁ e₂ θ =
      Real.sqrt ((ε₁ * ε₂) /
        (ε₂ * Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) +
          ε₁ * Complex.normSq (hermitianInner e₂ (inPlaneCrossEz θ)))) := by rfl

/-- Six-by-six lossless bi-anisotropic constitutive block matrix
$\begin{pmatrix} \varepsilon & \xi \\ \xi^\dagger & \mu \end{pmatrix}$ indexed on
$\mathrm{Fin}\,3 \oplus \mathrm{Fin}\,3$. -/
def bianisotropicMatrix (ε μ ξ : Mat3C) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks ε ξ ξᴴ μ

lemma bianisotropicMatrix_def (ε μ ξ : Mat3C) :
    bianisotropicMatrix ε μ ξ = Matrix.fromBlocks ε ξ ξᴴ μ := by rfl

/-- General bi-anisotropic directional zero-index condition
$(e \times e_z)^T (\alpha_E \varepsilon + \alpha_H \xi^\dagger) = 0$ and
$(e \times e_z)^T (\alpha_H \mu + \alpha_E \xi) = 0$. -/
def bianisotropicZeroIndexCond (e : Vec3C) (αE αH : ℂ) (ε μ ξ : Mat3C) : Prop :=
  vecMul (e ⨯₃ eZ3) (αE • ε + αH • ξᴴ) = 0 ∧
    vecMul (e ⨯₃ eZ3) (αH • μ + αE • ξ) = 0

lemma bianisotropicZeroIndexCond_def (e : Vec3C) (αE αH : ℂ) (ε μ ξ : Mat3C) :
    bianisotropicZeroIndexCond e αE αH ε μ ξ ↔
      vecMul (e ⨯₃ eZ3) (αE • ε + αH • ξᴴ) = 0 ∧
        vecMul (e ⨯₃ eZ3) (αH • μ + αE • ξ) = 0 := by rfl

@[simp, grind =]
lemma bianisotropicZeroIndexCond_iff {e : Vec3C} {αE αH : ℂ} {ε μ ξ : Mat3C} :
    bianisotropicZeroIndexCond e αE αH ε μ ξ ↔
      vecMul (e ⨯₃ eZ3) (αE • ε + αH • ξᴴ) = 0 ∧
        vecMul (e ⨯₃ eZ3) (αH • μ + αE • ξ) = 0 := by rfl

/-- Effective antisymmetric bi-anisotropy matrix $\frac{k_z}{k_0}(e_z \times \cdot)$ induced by
out-of-plane propagation with longitudinal wavenumber $k_z$. -/
noncomputable def freeSpaceKzBianisotropy (kz k₀ : ℝ) : Mat3C :=
  ((kz / k₀ : ℝ) : ℂ) •
    Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]

lemma freeSpaceKzBianisotropy_def (kz k₀ : ℝ) :
    freeSpaceKzBianisotropy kz k₀ =
      ((kz / k₀ : ℝ) : ℂ) •
        Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] := by rfl

/-- Two-by-two Hermitian anti-plane shear compliance matrix
$\begin{pmatrix} \kappa & -i\alpha \\ i\alpha & \kappa \end{pmatrix}$ relating
$(\partial_1 U_3, \partial_2 U_3)$ to $(\sigma_{31}, \sigma_{32})$. -/
def gyrotropicCompliance2D (κ α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(κ : ℂ), -Complex.I * (α : ℂ)], ![Complex.I * (α : ℂ), (κ : ℂ)]]

lemma gyrotropicCompliance2D_def (κ α : ℝ) :
    gyrotropicCompliance2D κ α =
      Matrix.of ![![(κ : ℂ), -Complex.I * (α : ℂ)], ![Complex.I * (α : ℂ), (κ : ℂ)]] := by rfl

/-- Two-by-two Hermitian anti-plane shear stiffness block
$\frac{2}{\kappa^2 - \alpha^2}\begin{pmatrix} \kappa & i\alpha \\ -i\alpha & \kappa \end{pmatrix}$
for entries $(C_{3a3b})_{a,b \in \{1,2\}}$. -/
noncomputable def gyrotropicStiffness2D (κ α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 / (κ ^ 2 - α ^ 2) : ℝ) : ℂ) •
    Matrix.of ![![(κ : ℂ), Complex.I * (α : ℂ)], ![-Complex.I * (α : ℂ), (κ : ℂ)]]

lemma gyrotropicStiffness2D_def (κ α : ℝ) :
    gyrotropicStiffness2D κ α =
      ((2 / (κ ^ 2 - α ^ 2) : ℝ) : ℂ) •
        Matrix.of ![![(κ : ℂ), Complex.I * (α : ℂ)], ![-Complex.I * (α : ℂ), (κ : ℂ)]] := by rfl

/-- Homogeneous two-dimensional massive Dirac Fourier symbol
$\begin{pmatrix} m & v(k_x + i k_y) \\ v(k_x - i k_y) & -m \end{pmatrix}$. -/
def dirac2DSymbol (m v kx ky : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(m : ℂ), (v : ℂ) * ((kx : ℂ) + Complex.I * (ky : ℂ))],
    ![(v : ℂ) * ((kx : ℂ) - Complex.I * (ky : ℂ)), -(m : ℂ)]]

lemma dirac2DSymbol_def (m v kx ky : ℝ) :
    dirac2DSymbol m v kx ky =
      Matrix.of ![![(m : ℂ), (v : ℂ) * ((kx : ℂ) + Complex.I * (ky : ℂ))],
        ![(v : ℂ) * ((kx : ℂ) - Complex.I * (ky : ℂ)), -(m : ℂ)]] := by rfl

/-- Chiral spinor $\frac{1}{\sqrt{2}}(1, i)^T \in \mathbb{C}^2$ of the two-dimensional
Jackiw-Rebbi interface state. -/
noncomputable def jackiwRebbiSpinor : Vec2C := ePlus2

lemma jackiwRebbiSpinor_def : jackiwRebbiSpinor = ePlus2 := by rfl

@[simp]
lemma jackiwRebbiSpinor_zero : jackiwRebbiSpinor 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl

@[simp]
lemma jackiwRebbiSpinor_one :
    jackiwRebbiSpinor 1 = Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rfl

end Papers.arxiv_2202_08643
