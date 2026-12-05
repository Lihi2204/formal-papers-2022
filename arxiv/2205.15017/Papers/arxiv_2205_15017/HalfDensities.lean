module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camosso Simone, "The half-form
   $\sqrt{dx}$", arXiv:2205.15017 (v1), https://arxiv.org/abs/2205.15017. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2205_15017.CorrectedIntegral
public import TauCeti.Geometry.Symplectic.Cotangent.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.LinearAlgebra.Density.Basic
public import TauCeti.LinearAlgebra.Density.Orientation

/-!
# Half-Densities, the Trivializing Half-Form $\sqrt{dx}$, and Half-Form $L^2$ Norms

Formalizes the $\frac{1}{2}$-density space $|\mathbb{R}|^{1/2}$ via ambient linear endomorphisms
(matching `TauCeti.Density`) and directly on the frame space $F(\mathbb{R}) \cong \mathbb{R}^\times$
under $GL(1, \mathbb{R})$, proves its $1$-dimensional fiber structure, connects to the canonical
symplectic structure and vertical Lagrangian polarization on $M = T^\vee\mathbb{R}$ via
`TauCeti.CotangentBundle`, constructs the tensor-square map into `TauCeti.Density` encoding
$\sqrt{dx} \otimes \sqrt{dx} = dx$ (`AlternatingMap.toDensity`), defines the trivializing section
$\sqrt{dx}$ and half-form $L^2$ norms $\|\sigma\|^2 = \int |f(x)|^2\,dx$, and establishes
$\|\sqrt{dx}\|_{[a,b]}^2 = b - a = \left(\prescript{}{\gamma}{\int_{[a,b]}} \sqrt{dx}\right)^2$
together with the map $\prescript{}{\gamma}{\int} : \Gamma(|\mathbb{R}|^{1/2}) \to \mathbb{R}$
from Sections III and IV of S. Camosso, *The half-form $\sqrt{dx}$* (`arXiv:2205.15017v1`).

## Main declarations

- `Papers.«arxiv-2205.15017».ComplexHalfDensity`,
  `Papers.«arxiv-2205.15017».RealFrameComplexHalfDensity`,
  `Papers.«arxiv-2205.15017».complexHalfDensityEquivFrame`: $\mathbb{C}$-valued
  $\frac{1}{2}$-densities and their linear equivalence with $GL(1, \mathbb{R})$-equivariant maps
  on frames $F(\mathbb{R}) \cong \mathbb{R}^\times$.
- `Papers.«arxiv-2205.15017».HalfDensity`,
  `Papers.«arxiv-2205.15017».finrank_complexHalfDensity`,
  `Papers.«arxiv-2205.15017».finrank_halfDensity`: $\mathbb{R}$-valued $\frac{1}{2}$-densities
  and their $1$-dimensional fiber property.
- `Papers.«arxiv-2205.15017».cotangentRealSymplecticForm`,
  `Papers.«arxiv-2205.15017».isSymplectic_cotangentReal`,
  `Papers.«arxiv-2205.15017».isLagrangian_verticalPolarization`: symplectic form and vertical
  Lagrangian polarization on $M = T^\vee\mathbb{R}$ via `TauCeti.CotangentBundle`.
- `Papers.«arxiv-2205.15017».HalfDensity.sq`, `Papers.«arxiv-2205.15017».dxForm`,
  `Papers.«arxiv-2205.15017».sqrtDx`, `Papers.«arxiv-2205.15017».sqrtDx_sq`,
  `Papers.«arxiv-2205.15017».sqrtDx_sq_eq_toDensity`: canonical trivializing section $\sqrt{dx}$
  and $\sqrt{dx} \otimes \sqrt{dx} = dx$.
- `Papers.«arxiv-2205.15017».halfFormNormSq`,
  `Papers.«arxiv-2205.15017».complexHalfFormNormSq`,
  `Papers.«arxiv-2205.15017».halfDensitySectionNormSq`,
  `Papers.«arxiv-2205.15017».halfDensitySectionIntervalNormSq`,
  `Papers.«arxiv-2205.15017».correctedHalfDensityIntegral`,
  `Papers.«arxiv-2205.15017».correctedHalfDensityIntegral_sqrtDx_mul_self_eq_normSq`: half-form
  $L^2$ norm squared, corrected integral on sections of $|\mathbb{R}|^{1/2}$, and
  $\|\sqrt{dx}\|_{[a,b]}^2 = b - a$.

## Source correspondence

* `main.tex` (`arXiv:2205.15017v1`):
  - Eq. (8) (`\label{densities}`, lines 145–155): `ComplexHalfDensity`,
    `RealFrameComplexHalfDensity`, `complexHalfDensityEquivFrame`, `HalfDensity`,
    `finrank_complexHalfDensity`, `finrank_halfDensity`.
  - Section III prose (lines 157–158): `cotangentRealSymplecticForm`, `isSymplectic_cotangentReal`,
    `isLagrangian_verticalPolarization`, `HalfDensity.sq`, `dxForm`, `sqrtDx`, `sqrtDx_sq`,
    `sqrtDx_sq_eq_toDensity`.
  - Eq. (9) (`\label{norm}`, lines 159–162): `halfFormNormSq`, `complexHalfFormNormSq`,
    `halfDensitySectionNormSq`.
  - Eqs. (10)–(13) (`\label{norm_example}`, `\label{norm_example_2}`, `\label{solution_problem}`,
    `\label{solution_problem_2}`) and Section IV prose (lines 167–200): `halfFormIntervalNormSq`,
    `halfFormIntervalNormSq_one`, `halfDensitySectionIntervalNormSq_sqrtDx`,
    `correctedHalfDensityIntegral`, `correctedHalfDensityIntegral_sqrtDx`,
    `correctedHalfDensityIntegral_one_sq_eq_halfFormIntervalNormSq`,
    `correctedHalfDensityIntegral_sqrtDx_mul_self_eq_normSq`.
-/

public section

open Filter MeasureTheory Set
open scoped Manifold Topology

namespace Papers.arxiv_2205_15017

/-! ### Complex and Real Half-Densities -/

/-- A complex-valued $\frac{1}{2}$-density on $m$-tuples of a real vector space $V$, transforming
by $|\det T|^{1/2}$ under any linear endomorphism $T : V \toₗ[ℝ] V$. -/
structure ComplexHalfDensity (V : Type*) [AddCommGroup V] [Module ℝ V] (m : ℕ) where
  /-- Evaluation on a tuple of vectors. -/
  toFun : (Fin m → V) → ℂ
  /-- Transformation law under an ambient linear endomorphism. -/
  map_comp : ∀ (T : V →ₗ[ℝ] V) (v : Fin m → V),
    toFun (T ∘ v) = (Real.sqrt |LinearMap.det T| : ℂ) * toFun v

namespace ComplexHalfDensity

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

instance : FunLike (ComplexHalfDensity V m) (Fin m → V) ℂ where
  coe := toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[ext]
theorem ext {μ ν : ComplexHalfDensity V m} (h : ∀ v, μ v = ν v) : μ = ν :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : (Fin m → V) → ℂ) (h) : (mk f h : (Fin m → V) → ℂ) = f := (rfl)

/-- The complex half-density transformation law in function-coercion notation. -/
theorem comp_apply (μ : ComplexHalfDensity V m) (T : V →ₗ[ℝ] V) (v : Fin m → V) :
    μ (T ∘ v) = (Real.sqrt |LinearMap.det T| : ℂ) * μ v := μ.map_comp T v

instance : Zero (ComplexHalfDensity V m) := ⟨⟨0, by simp⟩⟩

instance : Add (ComplexHalfDensity V m) := ⟨fun μ ν ↦
  ⟨μ + ν, fun T v ↦ by simp only [Pi.add_apply, comp_apply]; ring⟩⟩

instance : Neg (ComplexHalfDensity V m) := ⟨fun μ ↦
  ⟨-μ, fun T v ↦ by simp [comp_apply]⟩⟩

instance : Sub (ComplexHalfDensity V m) := ⟨fun μ ν ↦
  ⟨μ - ν, fun T v ↦ by simp only [Pi.sub_apply, comp_apply]; ring⟩⟩

instance {R : Type*} [SMul R ℂ] [SMulCommClass R ℂ ℂ] : SMul R (ComplexHalfDensity V m) :=
  ⟨fun c μ ↦ ⟨c • μ, fun T v ↦ by simp [comp_apply, mul_smul_comm]⟩⟩

@[simp]
theorem zero_apply (v : Fin m → V) : (0 : ComplexHalfDensity V m) v = 0 := (rfl)

@[simp]
theorem add_apply (μ ν : ComplexHalfDensity V m) (v : Fin m → V) : (μ + ν) v = μ v + ν v := (rfl)

@[simp]
theorem neg_apply (μ : ComplexHalfDensity V m) (v : Fin m → V) : (-μ) v = -μ v := (rfl)

@[simp]
theorem sub_apply (μ ν : ComplexHalfDensity V m) (v : Fin m → V) : (μ - ν) v = μ v - ν v := (rfl)

@[simp]
theorem smul_apply {R : Type*} [SMul R ℂ] [SMulCommClass R ℂ ℂ]
    (c : R) (μ : ComplexHalfDensity V m) (v : Fin m → V) : (c • μ) v = c • μ v := (rfl)

instance : AddCommGroup (ComplexHalfDensity V m) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (ComplexHalfDensity V m) :=
  Function.Injective.module ℂ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- Evaluation of a complex $\frac{1}{2}$-density on an arbitrary tuple via a basis `b`. -/
theorem apply_eq_sqrt_abs_det_mul (μ : ComplexHalfDensity V m) (b : Module.Basis (Fin m) ℝ V)
    (v : Fin m → V) : μ v = (Real.sqrt |b.det v| : ℂ) * μ b := by
  have hv : (b.constr ℝ v : V → V) ∘ b = v := by ext i; simp
  have hd : LinearMap.det (b.constr ℝ v) = b.det v := by
    simpa [hv, b.det_self] using (b.det_comp (b.constr ℝ v) b).symm
  calc
    μ v = μ ((b.constr ℝ v : V → V) ∘ b) := congrArg μ hv.symm
    _ = (Real.sqrt |b.det v| : ℂ) * μ b := by rw [comp_apply, hd]

end ComplexHalfDensity

/-- Construct a complex $\frac{1}{2}$-density with prescribed value `c : ℂ` on a basis `b`. -/
noncomputable def complexHalfDensityOfBasis {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V) (c : ℂ) : ComplexHalfDensity V m where
  toFun v := (Real.sqrt |b.det v| : ℂ) * c
  map_comp T v := by
    simp only [b.det_comp, abs_mul, Real.sqrt_mul (abs_nonneg _), Complex.ofReal_mul, mul_assoc]

@[simp]
theorem complexHalfDensityOfBasis_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V) (c : ℂ) (v : Fin m → V) :
    complexHalfDensityOfBasis b c v = (Real.sqrt |b.det v| : ℂ) * c := (rfl)

theorem complexHalfDensityOfBasis_apply_self {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V) (c : ℂ) :
    complexHalfDensityOfBasis b c b = c := by
  simp [b.det_self]

/-- Evaluation on a basis identifies `ComplexHalfDensity V m` with `ℂ` as a `1`-dimensional
complex vector space. -/
noncomputable def complexHalfDensityEquiv {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V) : ComplexHalfDensity V m ≃ₗ[ℂ] ℂ where
  toFun μ := μ b
  invFun := complexHalfDensityOfBasis b
  left_inv μ := by
    ext v
    simp [ComplexHalfDensity.apply_eq_sqrt_abs_det_mul μ b v]
  right_inv := complexHalfDensityOfBasis_apply_self b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Complex $\frac{1}{2}$-densities form a $1$-dimensional complex vector space. -/
theorem finrank_complexHalfDensity {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V) :
    Module.finrank ℂ (ComplexHalfDensity V m) = 1 := by
  rw [(complexHalfDensityEquiv b).finrank_eq, Module.finrank_self]

/-- Complex $\frac{1}{2}$-densities $|\mathbb{R}|^{1/2}$ represented directly on the frame set
$F(\mathbb{R}) \cong \mathbb{R}^\times$ under scalar multiplication by $GL(1, \mathbb{R}) \cong
\mathbb{R}^\times$: $\nu(a \cdot v) = |a|^{1/2}\nu(v)$ (`main.tex` line 148). -/
structure RealFrameComplexHalfDensity where
  /-- Evaluation on a frame $v \in F(\mathbb{R}) \cong \mathbb{R}^\times$. -/
  toFun : ℝˣ → ℂ
  /-- Equivariance under $GL(1, \mathbb{R}) \cong \mathbb{R}^\times$ acting by scalar
  multiplication. -/
  map_smul : ∀ (a v : ℝˣ), toFun (a * v) = (Real.sqrt |(a : ℝ)| : ℂ) * toFun v

namespace RealFrameComplexHalfDensity

instance : FunLike RealFrameComplexHalfDensity ℝˣ ℂ where
  coe := toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[ext]
theorem ext {μ ν : RealFrameComplexHalfDensity} (h : ∀ v, μ v = ν v) : μ = ν :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : ℝˣ → ℂ) (h) : (mk f h : ℝˣ → ℂ) = f := (rfl)

/-- Equivariance law in function-coercion notation. -/
theorem smul_apply_eq (ν : RealFrameComplexHalfDensity) (a v : ℝˣ) :
    ν (a * v) = (Real.sqrt |(a : ℝ)| : ℂ) * ν v := ν.map_smul a v

instance : Zero RealFrameComplexHalfDensity := ⟨⟨0, by simp⟩⟩

instance : Add RealFrameComplexHalfDensity := ⟨fun μ ν ↦
  ⟨μ + ν, fun a v ↦ by simp only [Pi.add_apply, smul_apply_eq]; ring⟩⟩

instance : Neg RealFrameComplexHalfDensity := ⟨fun μ ↦
  ⟨-μ, fun a v ↦ by simp [smul_apply_eq]⟩⟩

instance : Sub RealFrameComplexHalfDensity := ⟨fun μ ν ↦
  ⟨μ - ν, fun a v ↦ by simp only [Pi.sub_apply, smul_apply_eq]; ring⟩⟩

instance {R : Type*} [SMul R ℂ] [SMulCommClass R ℂ ℂ] : SMul R RealFrameComplexHalfDensity :=
  ⟨fun c μ ↦ ⟨c • μ, fun a v ↦ by simp [smul_apply_eq, mul_smul_comm]⟩⟩

instance : AddCommGroup RealFrameComplexHalfDensity :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ RealFrameComplexHalfDensity :=
  Function.Injective.module ℂ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)

end RealFrameComplexHalfDensity

/-- Canonical complex-linear equivalence identifying `ComplexHalfDensity ℝ 1` with the frame-set
model `RealFrameComplexHalfDensity` (`\label{densities}`). -/
noncomputable def complexHalfDensityEquivFrame :
    ComplexHalfDensity ℝ 1 ≃ₗ[ℂ] RealFrameComplexHalfDensity where
  toFun μ :=
    { toFun := fun v ↦ μ (fun _ ↦ (v : ℝ))
      map_smul := fun a v ↦ by
        let T : ℝ →ₗ[ℝ] ℝ := (a : ℝ) • LinearMap.id
        have hcomp : T ∘ (fun _ : Fin 1 ↦ (v : ℝ)) = fun _ ↦ ((a * v : ℝˣ) : ℝ) := by
          ext i
          simp [T]
        have hdet : LinearMap.det T = (a : ℝ) := by
          simp [T]
        calc
          μ (fun _ ↦ ((a * v : ℝˣ) : ℝ)) = μ (T ∘ fun _ ↦ (v : ℝ)) := congrArg μ hcomp.symm
          _ = (Real.sqrt |(a : ℝ)| : ℂ) * μ (fun _ ↦ (v : ℝ)) := by rw [μ.comp_apply, hdet] }
  invFun ν :=
    { toFun := fun w ↦ if hw : w 0 = 0 then 0 else ν (Units.mk0 (w 0) hw)
      map_comp := fun T w ↦ by
        have hT : ∀ x : ℝ, T x = T 1 * x := fun x ↦ by
          calc
            T x = T (x • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
            _ = x • T 1 := T.map_smul x 1
            _ = T 1 * x := (smul_eq_mul x (T 1)).trans (mul_comm x (T 1))
        have hdet : LinearMap.det T = T 1 := by
          have hTm : T = (T 1) • LinearMap.id := LinearMap.ext fun x ↦ by
            rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, hT x]
          conv_lhs => rw [hTm]
          rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
        by_cases hT0 : T 1 = 0
        · have hTw0 : T (w 0) = 0 := by rw [hT, hT0, zero_mul]
          simp [hdet, hT0, hTw0]
        · by_cases hw0 : w 0 = 0
          · have hTw0 : T (w 0) = 0 := by rw [hT, hw0, mul_zero]
            simp [hw0]
          · have hTw0 : T (w 0) ≠ 0 := by rw [hT]; exact mul_ne_zero hT0 hw0
            have hmul_u : Units.mk0 (T (w 0)) hTw0 =
                Units.mk0 (T 1) hT0 * Units.mk0 (w 0) hw0 := by
              ext
              exact hT (w 0)
            simp only [Function.comp_apply, dite_eq_right_of_eq_false (eq_false hw0),
              dite_eq_right_of_eq_false (eq_false hTw0)]
            rw [hmul_u, ν.smul_apply_eq, hdet]
            simp }
  left_inv μ := by
    ext w
    dsimp only
    by_cases hw0 : w 0 = 0
    · have hw : w = 0 := funext fun i ↦ by fin_cases i; exact hw0
      subst hw
      have h0 : (0 : ℝ →ₗ[ℝ] ℝ) ∘ (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := rfl
      have hμ0 : μ 0 = 0 := by
        calc
          μ 0 = μ ((0 : ℝ →ₗ[ℝ] ℝ) ∘ (fun _ : Fin 1 ↦ (1 : ℝ))) := congrArg μ h0.symm
          _ = (Real.sqrt |LinearMap.det (0 : ℝ →ₗ[ℝ] ℝ)| : ℂ) * μ (fun _ ↦ 1) :=
                μ.comp_apply 0 _
          _ = 0 := by simp
      simp [hμ0]
    · have hw : (fun _ : Fin 1 ↦ ((Units.mk0 (w 0) hw0 : ℝˣ) : ℝ)) = w := by
        ext i; fin_cases i; rfl
      simp only [ComplexHalfDensity.coe_mk, RealFrameComplexHalfDensity.coe_mk,
        dite_eq_right_of_eq_false (eq_false hw0), hw]
  right_inv ν := by
    ext v
    dsimp only
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A real-valued $\frac{1}{2}$-density on $m$-tuples of a real vector space $V$, transforming by
$\sqrt{|\det T|}$ under any linear endomorphism $T : V \toₗ[ℝ] V$. -/
structure HalfDensity (V : Type*) [AddCommGroup V] [Module ℝ V] (m : ℕ) where
  /-- Evaluation on a tuple of vectors. -/
  toFun : (Fin m → V) → ℝ
  /-- Transformation law under an ambient linear endomorphism. -/
  map_comp : ∀ (T : V →ₗ[ℝ] V) (v : Fin m → V),
    toFun (T ∘ v) = Real.sqrt |LinearMap.det T| * toFun v

namespace HalfDensity

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

instance : FunLike (HalfDensity V m) (Fin m → V) ℝ where
  coe := toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[ext]
theorem ext {μ ν : HalfDensity V m} (h : ∀ v, μ v = ν v) : μ = ν :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : (Fin m → V) → ℝ) (h) : (mk f h : (Fin m → V) → ℝ) = f := (rfl)

/-- The real half-density transformation law in function-coercion notation. -/
theorem comp_apply (μ : HalfDensity V m) (T : V →ₗ[ℝ] V) (v : Fin m → V) :
    μ (T ∘ v) = Real.sqrt |LinearMap.det T| * μ v := μ.map_comp T v

instance : Zero (HalfDensity V m) := ⟨⟨0, by simp⟩⟩

instance : Add (HalfDensity V m) := ⟨fun μ ν ↦
  ⟨μ + ν, fun T v ↦ by simp only [Pi.add_apply, comp_apply]; ring⟩⟩

instance : Neg (HalfDensity V m) := ⟨fun μ ↦
  ⟨-μ, fun T v ↦ by simp [comp_apply]⟩⟩

instance : Sub (HalfDensity V m) := ⟨fun μ ν ↦
  ⟨μ - ν, fun T v ↦ by simp only [Pi.sub_apply, comp_apply]; ring⟩⟩

instance {R : Type*} [SMul R ℝ] [SMulCommClass R ℝ ℝ] : SMul R (HalfDensity V m) :=
  ⟨fun c μ ↦ ⟨c • μ, fun T v ↦ by simp [comp_apply, mul_smul_comm]⟩⟩

@[simp]
theorem zero_apply (v : Fin m → V) : (0 : HalfDensity V m) v = 0 := (rfl)

@[simp]
theorem add_apply (μ ν : HalfDensity V m) (v : Fin m → V) : (μ + ν) v = μ v + ν v := (rfl)

@[simp]
theorem neg_apply (μ : HalfDensity V m) (v : Fin m → V) : (-μ) v = -μ v := (rfl)

@[simp]
theorem sub_apply (μ ν : HalfDensity V m) (v : Fin m → V) : (μ - ν) v = μ v - ν v := (rfl)

@[simp]
theorem smul_apply {R : Type*} [SMul R ℝ] [SMulCommClass R ℝ ℝ]
    (c : R) (μ : HalfDensity V m) (v : Fin m → V) : (c • μ) v = c • μ v := (rfl)

instance : AddCommGroup (HalfDensity V m) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (HalfDensity V m) :=
  Function.Injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- Evaluation of a real $\frac{1}{2}$-density on an arbitrary tuple via a basis `b`. -/
theorem apply_eq_sqrt_abs_det_mul (μ : HalfDensity V m) (b : Module.Basis (Fin m) ℝ V)
    (v : Fin m → V) : μ v = Real.sqrt |b.det v| * μ b := by
  have hv : (b.constr ℝ v : V → V) ∘ b = v := by ext i; simp
  have hd : LinearMap.det (b.constr ℝ v) = b.det v := by
    simpa [hv, b.det_self] using (b.det_comp (b.constr ℝ v) b).symm
  calc
    μ v = μ ((b.constr ℝ v : V → V) ∘ b) := congrArg μ hv.symm
    _ = Real.sqrt |b.det v| * μ b := by rw [comp_apply, hd]

/-- Tensor-square map $\nu \mapsto \nu^2$ sending a real $\frac{1}{2}$-density to a
$1$-density in `TauCeti.Density V m` (corresponding to $\sqrt{dx} \otimes \sqrt{dx} = dx$). -/
def sq (ν : HalfDensity V m) : TauCeti.Density V m where
  toFun v := (ν v) ^ 2
  map_comp T v := by
    rw [comp_apply, mul_pow, Real.sq_sqrt (abs_nonneg _)]

@[simp]
theorem sq_apply (ν : HalfDensity V m) (v : Fin m → V) :
    ν.sq v = (ν v) ^ 2 := (rfl)

end HalfDensity

/-- Construct a real $\frac{1}{2}$-density with prescribed value `c : ℝ` on a basis `b`. -/
noncomputable def halfDensityOfBasis {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V) (c : ℝ) : HalfDensity V m where
  toFun v := Real.sqrt |b.det v| * c
  map_comp T v := by
    simp only [b.det_comp, abs_mul, Real.sqrt_mul (abs_nonneg _), mul_assoc]

@[simp]
theorem halfDensityOfBasis_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V) (c : ℝ) (v : Fin m → V) :
    halfDensityOfBasis b c v = Real.sqrt |b.det v| * c := (rfl)

theorem halfDensityOfBasis_apply_self {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V) (c : ℝ) :
    halfDensityOfBasis b c b = c := by
  simp [b.det_self]

/-- Evaluation on a basis identifies `HalfDensity V m` with `ℝ` as a `1`-dimensional real vector
space. -/
noncomputable def halfDensityEquiv {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V) : HalfDensity V m ≃ₗ[ℝ] ℝ where
  toFun μ := μ b
  invFun := halfDensityOfBasis b
  left_inv μ := by
    ext v
    simp [HalfDensity.apply_eq_sqrt_abs_det_mul μ b v]
  right_inv := halfDensityOfBasis_apply_self b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Real $\frac{1}{2}$-densities form a $1$-dimensional real vector space. -/
theorem finrank_halfDensity {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V) :
    Module.finrank ℝ (HalfDensity V m) = 1 := by
  rw [(halfDensityEquiv b).finrank_eq, Module.finrank_self]

/-! ### Cotangent Symplectic Manifold $T^\vee\mathbb{R}$ and Vertical Polarization -/

/-- Canonical symplectic form on the cotangent bundle $M = T^\vee\mathbb{R}$
(`TauCeti.CotangentBundle`) with model space $\mathbb{R} \times \mathbb{R}^* \cong \mathbb{R}^2$. -/
noncomputable def cotangentRealSymplecticForm :
    TauCeti.SmoothTwoForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
      (TauCeti.CotangentBundle 𝓘(ℝ, ℝ) ℝ) :=
  TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ, ℝ) ℝ

/-- The canonical symplectic form on $M = T^\vee\mathbb{R}$ is closed and nondegenerate. -/
theorem isSymplectic_cotangentReal :
    (cotangentRealSymplecticForm).IsSymplectic :=
  TauCeti.CotangentBundle.isSymplectic_symplecticForm

/-- The vertical polarization $P = \ker(d\pi)$ on $M = T^\vee\mathbb{R}$ is Lagrangian at every
point $z \in T^\vee\mathbb{R}$ (and in the linear model $\mathbb{R} \times \mathbb{R}^*$). -/
theorem isLagrangian_verticalPolarization (z : TauCeti.CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    ((isSymplectic_cotangentReal).isNondegenerate.symplecticFormAt z).IsLagrangian
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ, ℝ)
        (Bundle.TotalSpace.proj : TauCeti.CotangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ) z).ker :=
  TauCeti.CotangentBundle.isLagrangian_ker_mfderiv_proj z

/-- The linear vertical fiber $\{0\} \times \mathbb{R}^*$ is Lagrangian for the canonical linear
cotangent symplectic form on $\mathbb{R} \times \mathbb{R}^*$. -/
theorem isLagrangian_realCotangentFiber :
    (TauCeti.cotangentSymplecticForm (V := ℝ)).IsLagrangian (TauCeti.cotangentFiber (V := ℝ)) :=
  TauCeti.SymplecticForm.isLagrangian_cotangentFiber

/-! ### Canonical Trivializing Section $\sqrt{dx}$, $dx$, and Half-Form $L^2$ Norms -/

/-- Standard oriented $1$-form $dx$ on $\mathbb{R}$ (`v ↦ v 0`), obtained as the determinant
alternating form of the standard unit basis. -/
noncomputable def dxForm : ℝ [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  (Module.Basis.singleton (Fin 1) ℝ).det

@[simp]
theorem dxForm_apply (v : Fin 1 → ℝ) : dxForm v = v 0 := by
  simp [dxForm, Module.Basis.det_apply, Module.Basis.toMatrix_apply]

/-- Standard orientation of $\mathbb{R}$ for which $dx$ is a positive volume form. -/
noncomputable def realOrientation : Orientation ℝ ℝ (Fin 1) :=
  (Module.Basis.singleton (Fin 1) ℝ).orientation

/-- Canonical trivializing half-form $\sqrt{dx}$ on $\mathbb{R}$, taking value $1$ on the
standard unit basis vector of $\mathbb{R}$. -/
noncomputable def sqrtDx : HalfDensity ℝ 1 :=
  halfDensityOfBasis (Module.Basis.singleton (Fin 1) ℝ) 1

/-- Evaluation of $\sqrt{dx}$ on a $1$-tuple $v : \mathrm{Fin}\ 1 \to \mathbb{R}$ gives
$\sqrt{|v_0|}$. -/
@[simp]
theorem sqrtDx_apply (v : Fin 1 → ℝ) :
    sqrtDx v = Real.sqrt |v 0| := by
  simp [sqrtDx, Module.Basis.det_apply, Module.Basis.toMatrix_apply]

/-- Tensor-square identity $\sqrt{dx} \otimes \sqrt{dx} = |dx|$ in `TauCeti.Density ℝ 1`. -/
theorem sqrtDx_sq :
    sqrtDx.sq = (Module.Basis.singleton (Fin 1) ℝ).density 1 := by
  ext v
  simp [HalfDensity.sq_apply, sqrtDx_apply, Real.sq_sqrt (abs_nonneg _),
    Module.Basis.det_apply, Module.Basis.toMatrix_apply]

/-- Tensor-square identity $\sqrt{dx} \otimes \sqrt{dx} = dx^{\mathrm{dens}}$ via
`AlternatingMap.toDensity` on the chosen orientation of $\mathbb{R}$. -/
theorem sqrtDx_sq_eq_toDensity :
    sqrtDx.sq = @AlternatingMap.toDensity ℝ _ _ 1 _ ⟨Module.finrank_self ℝ⟩
      dxForm realOrientation := by
  have : Fact (Module.finrank ℝ ℝ = 1) := ⟨Module.finrank_self ℝ⟩
  ext v
  have ho : (Module.Basis.singleton (Fin 1) ℝ).orientation = realOrientation := rfl
  rw [AlternatingMap.toDensity_apply_eq_abs_det_mul dxForm ho v]
  simp [HalfDensity.sq_apply, sqrtDx_apply, Real.sq_sqrt (abs_nonneg _),
    Module.Basis.det_apply, Module.Basis.toMatrix_apply]

/-- On positively oriented vectors ($v_0 > 0$), $(\sqrt{dx} \otimes \sqrt{dx})(v) = dx(v)$. -/
theorem sqrtDx_sq_apply_pos {v : Fin 1 → ℝ} (hv : 0 < v 0) :
    sqrtDx.sq v = dxForm v := by
  simp [HalfDensity.sq_apply, sqrtDx_apply, abs_of_pos hv, Real.sq_sqrt hv.le]

/-- Complex half-form $L^2$ norm squared $\|\sigma\|^2 = \int_{\mathbb{R}} \|f(x)\|^2\,dx$ for a
complex scalar amplitude $f : \mathbb{R} \to \mathbb{C}$ (`\label{norm}`). -/
noncomputable def complexHalfFormNormSq (f : ℝ → ℂ) : ℝ :=
  ∫ x : ℝ, ‖f x‖ ^ 2

/-- Definitional unfolding of `complexHalfFormNormSq`. -/
lemma complexHalfFormNormSq_def (f : ℝ → ℂ) :
    complexHalfFormNormSq f = ∫ x : ℝ, ‖f x‖ ^ 2 := (rfl)

/-- Half-form $L^2$ norm squared $\|\sigma\|^2 = \int_{\mathbb{R}} |f(x)|^2\,dx$ for a half-form
$\sigma = f(x)\sqrt{dx}$ with real amplitude $f : \mathbb{R} \to \mathbb{R}$ (`\label{norm}`). -/
noncomputable def halfFormNormSq (f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, |f x| ^ 2

/-- Definitional unfolding of `halfFormNormSq`. -/
lemma halfFormNormSq_def (f : ℝ → ℝ) :
    halfFormNormSq f = ∫ x : ℝ, |f x| ^ 2 := (rfl)

/-- Half-form $L^2$ norm squared $\|\sigma\|_{[a,b]}^2 = \int_a^b |f(x)|^2\,dx$ restricted to
an interval $[a, b]$. -/
noncomputable def halfFormIntervalNormSq (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, |f x| ^ 2

/-- Definitional unfolding of `halfFormIntervalNormSq`. -/
lemma halfFormIntervalNormSq_def (f : ℝ → ℝ) (a b : ℝ) :
    halfFormIntervalNormSq f a b = ∫ x in a..b, |f x| ^ 2 := (rfl)

/-- For $\sigma = 1 \cdot \sqrt{dx}$ on $[a, b]$, $\|\sigma\|_{[a,b]}^2 = \int_a^b 1\,dx =
b - a$ (`\label{norm_example}`). -/
@[simp]
theorem halfFormIntervalNormSq_one (a b : ℝ) :
    halfFormIntervalNormSq (fun _ ↦ 1) a b = b - a := by
  simp [halfFormIntervalNormSq_def, intervalIntegral.integral_const]

/-- Square-root relation $\left(\prescript{}{\gamma}{\int_{[a,b]}} \sqrt{dx}\right)^2 =
\|\sqrt{dx}\|_{[a,b]}^2 = b - a$ for all $a \le b$ (`\label{solution_problem_2}`). -/
theorem correctedHalfIntegral_one_sq_eq_halfFormIntervalNormSq {a b : ℝ} (hab : a ≤ b) :
    correctedHalfIntegral (fun _ ↦ 1) a b * correctedHalfIntegral (fun _ ↦ 1) a b =
      halfFormIntervalNormSq (fun _ ↦ 1) a b := by
  rw [correctedHalfIntegral_one_mul_self hab, halfFormIntervalNormSq_one]

/-- Scalar amplitude of a half-density section $\sigma : \mathbb{R} \to |\mathbb{R}|^{1/2}$ with
respect to the trivializing frame $\sqrt{dx}$. -/
noncomputable def halfDensityCoeff (σ : ℝ → HalfDensity ℝ 1) (x : ℝ) : ℝ :=
  halfDensityEquiv (Module.Basis.singleton (Fin 1) ℝ) (σ x)

/-- Build the half-density section $\sigma(x) = f(x)\sqrt{dx}$ from
$f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def sectionOfFun (f : ℝ → ℝ) : ℝ → HalfDensity ℝ 1 :=
  fun x ↦ f x • sqrtDx

@[simp]
theorem halfDensityCoeff_sectionOfFun (f : ℝ → ℝ) (x : ℝ) :
    halfDensityCoeff (sectionOfFun f) x = f x := by
  rw [halfDensityCoeff, sectionOfFun, map_smul, smul_eq_mul]
  have h1 : halfDensityEquiv (Module.Basis.singleton (Fin 1) ℝ) sqrtDx = 1 :=
    halfDensityOfBasis_apply_self (Module.Basis.singleton (Fin 1) ℝ) 1
  rw [h1, mul_one]

@[simp]
theorem halfDensityCoeff_sqrtDx (x : ℝ) :
    halfDensityCoeff (fun _ ↦ sqrtDx) x = 1 := by
  have h1 : halfDensityEquiv (Module.Basis.singleton (Fin 1) ℝ) sqrtDx = 1 :=
    halfDensityOfBasis_apply_self (Module.Basis.singleton (Fin 1) ℝ) 1
  simpa [halfDensityCoeff] using h1

/-- Half-form $L^2$ norm squared $\|\sigma\|^2 = \int_{\mathbb{R}} |f(x)|^2\,dx$ directly on a
section $\sigma : \mathbb{R} \to |\mathbb{R}|^{1/2}$. -/
noncomputable def halfDensitySectionNormSq (σ : ℝ → HalfDensity ℝ 1) : ℝ :=
  halfFormNormSq (halfDensityCoeff σ)

/-- Interval half-form $L^2$ norm squared $\|\sigma\|_{[a,b]}^2$ directly on a section
$\sigma : \mathbb{R} \to |\mathbb{R}|^{1/2}$. -/
noncomputable def halfDensitySectionIntervalNormSq (σ : ℝ → HalfDensity ℝ 1) (a b : ℝ) : ℝ :=
  halfFormIntervalNormSq (halfDensityCoeff σ) a b

/-- The corrected integral viewed directly as a functional
$\prescript{}{\gamma}{\int_{[a,b]}} : (\mathbb{R} \to |\mathbb{R}|^{1/2}) \to \mathbb{R}$
on half-density sections (`main.tex` line 200). -/
noncomputable def correctedHalfDensityIntegral (σ : ℝ → HalfDensity ℝ 1) (a b : ℝ) : ℝ :=
  correctedHalfIntegral (halfDensityCoeff σ) a b

@[simp]
theorem halfDensitySectionIntervalNormSq_sqrtDx (a b : ℝ) :
    halfDensitySectionIntervalNormSq (fun _ ↦ sqrtDx) a b = b - a := by
  have hfun : halfDensityCoeff (fun _ ↦ sqrtDx) = fun _ ↦ 1 := funext halfDensityCoeff_sqrtDx
  simp [halfDensitySectionIntervalNormSq, hfun]

@[simp]
theorem correctedHalfDensityIntegral_sqrtDx {a b : ℝ} (hab : a ≤ b) :
    correctedHalfDensityIntegral (fun _ ↦ sqrtDx) a b = Real.sqrt (b - a) := by
  have hfun : halfDensityCoeff (fun _ ↦ sqrtDx) = fun _ ↦ 1 := funext halfDensityCoeff_sqrtDx
  simp [correctedHalfDensityIntegral, hfun, correctedHalfIntegral_one hab]

theorem correctedHalfDensityIntegral_sqrtDx_mul_self_eq_normSq {a b : ℝ} (hab : a ≤ b) :
    correctedHalfDensityIntegral (fun _ ↦ sqrtDx) a b *
        correctedHalfDensityIntegral (fun _ ↦ sqrtDx) a b =
      halfDensitySectionIntervalNormSq (fun _ ↦ sqrtDx) a b := by
  rw [correctedHalfDensityIntegral_sqrtDx hab, halfDensitySectionIntervalNormSq_sqrtDx,
    Real.mul_self_sqrt (sub_nonneg.mpr hab)]

end Papers.arxiv_2205_15017
