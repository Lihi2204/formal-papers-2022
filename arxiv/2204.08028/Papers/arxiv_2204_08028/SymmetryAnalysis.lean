module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rohollah Bakhshandeh-Chamazkoti and Mohsen Alipour, "Lie symmetries reduction and spectral methods
on the fractional two-dimensional heat equation", arXiv:2204.08028,
https://arxiv.org/abs/2204.08028. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated, corrected where noted, and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Algebra.Lie.DiagonalWeight.Basic
public import Papers.arxiv_2204_08028.HeatEquation

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lie Symmetry Analysis of the $(2 + 1)$-Dimensional Fractional Heat Equation

Formalizes the infinitesimal Lie point symmetry analysis of Bakhshandeh-Chamazkoti and Alipour
(`arXiv:2204.08028`, Section 2, Theorem 1, Eqs. `(eq:vectorfield2)`–`(eq:coeff)`, and Table 1)
under standard Lean axioms:

1. **Vector fields and generators**: `PointVectorField` on $(t, x, y, u) \in \mathbb{R}^4$,
   `dirDeriv4`, Lie bracket `[V, W]`, generators `symGen1`–`symGen6`, and `symInfinitesimal`.
2. **Prolongation and determining system**: prolonged infinitesimals `prolongRLT`/`X`/`Y`
   (Eq. `(u0)`), Leibniz-reduced `prolongReducedRL*` / `prolongReducedWeyl*` (Eq. `(u1)`),
   bridge theorems on `symGen4`, `symGen6`, and separable power-law fields under `symGen5`,
   and verification of `SatisfiesDeterminingEqsRL` / `SatisfiesDeterminingEqsWeyl` (Eq. `(sys)`).
3. **Table 1 and Lie isomorphism**: all 25 entries of Table 1 (`table1_bracket`) and the explicit
   `ℝ`-Lie algebra equivalence `finSymmetryAlgLieEquiv` between `FinSymmetryAlg α β` and
   `LieAlgebra.DiagonalWeight ℝ ![α, β, β, 0]` (dimension `5`, solvability `derivedSeries 2 = ⊥`,
   non-abelianness, non-nilpotency, and center $\mathbb{R}\mathbf{X}_4$ for $\alpha, \beta > 0$).

Finite symmetry group transformations, counterexamples for $\alpha \neq \beta$ and inhomogeneous
scaling, and the full classification ("spanned by") theorem for `SatisfiesDeterminingEqsRL` on
`posOctant` live in `Papers.arxiv_2204_08028.SymmetryInvariance`.

## Source correspondence & errata

- Section 2, Eqs. `(eq:vectorfield2)`–`(eq:coeff)` and Table 1 (`RevisedNew.tex`, lines 113–228):
  `symGen1`–`symGen6`, `symInfinitesimal`, `prolongRL*`, `prolongReducedRL*`,
  `SatisfiesDeterminingEqsRL`/`Weyl`, `table1_bracket`, `finSymmetryAlgLieEquiv`.
- Errata: Eq. `(eq:coeff)` (line 210) swaps $\alpha \leftrightarrow \beta$ relative to
  Eq. `(eq:vectorfield2)` and writes $c_3 u$ for $c_4 u$; Eq. `(u1)` (lines 173, 182) writes
  $D_t^\alpha(U_u)$ for $D_t^n(U_u)$ and $-\beta(u_y X_u + X_y)$ for $-\beta(u_y Y_u + Y_y)$;
  anchor-$0$ Riemann–Liouville derivatives require $c_1 = c_2 = c_3 = 0$ whereas the whole-line
  Weyl formulation admits all $c_1, \dots, c_5$. Counterexamples and the full classification are
  proved in `Papers.arxiv_2204_08028.SymmetryInvariance`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2204_08028

/-! ### Partial Derivatives and Point-Transformation Vector Fields on $\mathbb{R}^4$ -/

/-- Coordinate partial derivative $\partial_t f(t, x, y, u)$ on $\mathbb{R}^4$. -/
noncomputable def partialT4 (f : ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ f (s, q.2.1, q.2.2.1, q.2.2.2)) q.1
/-- Coordinate partial derivative $\partial_x f(t, x, y, u)$ on $\mathbb{R}^4$. -/
noncomputable def partialX4 (f : ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ f (q.1, s, q.2.2.1, q.2.2.2)) q.2.1
/-- Coordinate partial derivative $\partial_y f(t, x, y, u)$ on $\mathbb{R}^4$. -/
noncomputable def partialY4 (f : ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ f (q.1, q.2.1, s, q.2.2.2)) q.2.2.1
/-- Coordinate partial derivative $\partial_u f(t, x, y, u)$ on $\mathbb{R}^4$. -/
noncomputable def partialU4 (f : ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ f (q.1, q.2.1, q.2.2.1, s)) q.2.2.2

lemma partialT4_def (f : ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    partialT4 f q = deriv (fun s ↦ f (s, q.2.1, q.2.2.1, q.2.2.2)) q.1 := rfl
lemma partialX4_def (f : ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    partialX4 f q = deriv (fun s ↦ f (q.1, s, q.2.2.1, q.2.2.2)) q.2.1 := rfl
lemma partialY4_def (f : ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    partialY4 f q = deriv (fun s ↦ f (q.1, q.2.1, s, q.2.2.2)) q.2.2.1 := rfl
lemma partialU4_def (f : ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    partialU4 f q = deriv (fun s ↦ f (q.1, q.2.1, q.2.2.1, s)) q.2.2.2 := rfl
@[simp] lemma partialT4_zero (q : ℝ × ℝ × ℝ × ℝ) : partialT4 0 q = 0 := by simp [partialT4_def]
@[simp] lemma partialX4_zero (q : ℝ × ℝ × ℝ × ℝ) : partialX4 0 q = 0 := by simp [partialX4_def]
@[simp] lemma partialY4_zero (q : ℝ × ℝ × ℝ × ℝ) : partialY4 0 q = 0 := by simp [partialY4_def]
@[simp] lemma partialU4_zero (q : ℝ × ℝ × ℝ × ℝ) : partialU4 0 q = 0 := by simp [partialU4_def]

private lemma deriv_const_mul_add (a b x : ℝ) : deriv (fun s : ℝ ↦ a * s + b) x = a := by simp

/-- A point-transformation vector field
$\mathbf{X} = T \partial_t + X \partial_x + Y \partial_y + U \partial_u$ on
$(t, x, y, u) \in \mathbb{R}^4$ (`RevisedNew.tex`, Eq. `(eq:vectorfield1)`). -/
@[ext]
structure PointVectorField where
  /-- Component $T(t, x, y, u)$ along $\partial_t$. -/
  T : ℝ × ℝ × ℝ × ℝ → ℝ
  /-- Component $X(t, x, y, u)$ along $\partial_x$. -/
  X : ℝ × ℝ × ℝ × ℝ → ℝ
  /-- Component $Y(t, x, y, u)$ along $\partial_y$. -/
  Y : ℝ × ℝ × ℝ × ℝ → ℝ
  /-- Component $U(t, x, y, u)$ along $\partial_u$. -/
  U : ℝ × ℝ × ℝ × ℝ → ℝ

namespace PointVectorField

instance : Zero PointVectorField := ⟨⟨0, 0, 0, 0⟩⟩
lemma zero_def : (0 : PointVectorField) = ⟨0, 0, 0, 0⟩ := rfl
@[simp, grind =] lemma zero_T : (0 : PointVectorField).T = 0 := rfl
@[simp, grind =] lemma zero_X : (0 : PointVectorField).X = 0 := rfl
@[simp, grind =] lemma zero_Y : (0 : PointVectorField).Y = 0 := rfl
@[simp, grind =] lemma zero_U : (0 : PointVectorField).U = 0 := rfl
instance : Add PointVectorField := ⟨fun V W ↦ ⟨V.T + W.T, V.X + W.X, V.Y + W.Y, V.U + W.U⟩⟩
lemma add_def (V W : PointVectorField) :
    V + W = ⟨V.T + W.T, V.X + W.X, V.Y + W.Y, V.U + W.U⟩ := rfl
@[simp, grind =] lemma add_T (V W : PointVectorField) : (V + W).T = V.T + W.T := rfl
@[simp, grind =] lemma add_X (V W : PointVectorField) : (V + W).X = V.X + W.X := rfl
@[simp, grind =] lemma add_Y (V W : PointVectorField) : (V + W).Y = V.Y + W.Y := rfl
@[simp, grind =] lemma add_U (V W : PointVectorField) : (V + W).U = V.U + W.U := rfl
instance : Neg PointVectorField := ⟨fun V ↦ ⟨-V.T, -V.X, -V.Y, -V.U⟩⟩
lemma neg_def (V : PointVectorField) : -V = ⟨-V.T, -V.X, -V.Y, -V.U⟩ := rfl
@[simp, grind =] lemma neg_T (V : PointVectorField) : (-V).T = -V.T := rfl
@[simp, grind =] lemma neg_X (V : PointVectorField) : (-V).X = -V.X := rfl
@[simp, grind =] lemma neg_Y (V : PointVectorField) : (-V).Y = -V.Y := rfl
@[simp, grind =] lemma neg_U (V : PointVectorField) : (-V).U = -V.U := rfl
instance : Sub PointVectorField := ⟨fun V W ↦ ⟨V.T - W.T, V.X - W.X, V.Y - W.Y, V.U - W.U⟩⟩
lemma sub_def (V W : PointVectorField) :
    V - W = ⟨V.T - W.T, V.X - W.X, V.Y - W.Y, V.U - W.U⟩ := rfl
@[simp, grind =] lemma sub_T (V W : PointVectorField) : (V - W).T = V.T - W.T := rfl
@[simp, grind =] lemma sub_X (V W : PointVectorField) : (V - W).X = V.X - W.X := rfl
@[simp, grind =] lemma sub_Y (V W : PointVectorField) : (V - W).Y = V.Y - W.Y := rfl
@[simp, grind =] lemma sub_U (V W : PointVectorField) : (V - W).U = V.U - W.U := rfl
instance {S : Type*} [SMul S ℝ] : SMul S PointVectorField :=
  ⟨fun s V ↦ ⟨s • V.T, s • V.X, s • V.Y, s • V.U⟩⟩
lemma smul_def {S : Type*} [SMul S ℝ] (s : S) (V : PointVectorField) :
    s • V = ⟨s • V.T, s • V.X, s • V.Y, s • V.U⟩ := rfl
@[simp, grind =] lemma smul_T {S : Type*} [SMul S ℝ] (s : S) (V : PointVectorField) :
    (s • V).T = s • V.T := rfl
@[simp, grind =] lemma smul_X {S : Type*} [SMul S ℝ] (s : S) (V : PointVectorField) :
    (s • V).X = s • V.X := rfl
@[simp, grind =] lemma smul_Y {S : Type*} [SMul S ℝ] (s : S) (V : PointVectorField) :
    (s • V).Y = s • V.Y := rfl
@[simp, grind =] lemma smul_U {S : Type*} [SMul S ℝ] (s : S) (V : PointVectorField) :
    (s • V).U = s • V.U := rfl
instance : AddCommGroup PointVectorField :=
  Function.Injective.addCommGroup
    (fun V : PointVectorField ↦ (V.T, V.X, V.Y, V.U))
    (fun V W h ↦ by
      cases V; cases W; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance {S : Type*} [Semiring S] [Module S ℝ] : Module S PointVectorField where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

end PointVectorField

/-- Directional derivative $V(f) = T \partial_t f + X \partial_x f + Y \partial_y f +
U \partial_u f$ of a function $f : \mathbb{R}^4 \to \mathbb{R}$ along `V : PointVectorField`. -/
noncomputable def dirDeriv4 (V : PointVectorField) (f : ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  V.T q * partialT4 f q + V.X q * partialX4 f q +
    V.Y q * partialY4 f q + V.U q * partialU4 f q

lemma dirDeriv4_def (V : PointVectorField) (f : ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    dirDeriv4 V f q = V.T q * partialT4 f q + V.X q * partialX4 f q +
      V.Y q * partialY4 f q + V.U q * partialU4 f q := rfl
@[simp] lemma dirDeriv4_zero_right (V : PointVectorField) (q : ℝ × ℝ × ℝ × ℝ) :
    dirDeriv4 V 0 q = 0 := by simp [dirDeriv4_def]
@[simp] lemma dirDeriv4_zero_left (f : ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    dirDeriv4 0 f q = 0 := by simp [dirDeriv4_def]
lemma dirDeriv4_add_left (V W : PointVectorField) (f : ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    dirDeriv4 (V + W) f q = dirDeriv4 V f q + dirDeriv4 W f q := by
  simp only [dirDeriv4_def, PointVectorField.add_T, PointVectorField.add_X, PointVectorField.add_Y,
    PointVectorField.add_U, Pi.add_apply]; ring
lemma dirDeriv4_smul_left (c : ℝ) (V : PointVectorField) (f : ℝ × ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ) : dirDeriv4 (c • V) f q = c * dirDeriv4 V f q := by
  simp only [dirDeriv4_def, PointVectorField.smul_T, PointVectorField.smul_X,
    PointVectorField.smul_Y, PointVectorField.smul_U, Pi.smul_apply, smul_eq_mul]; ring
noncomputable instance : Bracket PointVectorField PointVectorField where
  bracket V W :=
    { T := fun q ↦ dirDeriv4 V W.T q - dirDeriv4 W V.T q
      X := fun q ↦ dirDeriv4 V W.X q - dirDeriv4 W V.X q
      Y := fun q ↦ dirDeriv4 V W.Y q - dirDeriv4 W V.Y q
      U := fun q ↦ dirDeriv4 V W.U q - dirDeriv4 W V.U q }
lemma pointVectorField_bracket_def (V W : PointVectorField) :
    ⁅V, W⁆ =
      { T := fun q ↦ dirDeriv4 V W.T q - dirDeriv4 W V.T q
        X := fun q ↦ dirDeriv4 V W.X q - dirDeriv4 W V.X q
        Y := fun q ↦ dirDeriv4 V W.Y q - dirDeriv4 W V.Y q
        U := fun q ↦ dirDeriv4 V W.U q - dirDeriv4 W V.U q } := rfl
@[simp, grind =] lemma bracket_T (V W : PointVectorField) (q : ℝ × ℝ × ℝ × ℝ) :
    ⁅V, W⁆.T q = dirDeriv4 V W.T q - dirDeriv4 W V.T q := rfl
@[simp, grind =] lemma bracket_X (V W : PointVectorField) (q : ℝ × ℝ × ℝ × ℝ) :
    ⁅V, W⁆.X q = dirDeriv4 V W.X q - dirDeriv4 W V.X q := rfl
@[simp, grind =] lemma bracket_Y (V W : PointVectorField) (q : ℝ × ℝ × ℝ × ℝ) :
    ⁅V, W⁆.Y q = dirDeriv4 V W.Y q - dirDeriv4 W V.Y q := rfl
@[simp, grind =] lemma bracket_U (V W : PointVectorField) (q : ℝ × ℝ × ℝ × ℝ) :
    ⁅V, W⁆.U q = dirDeriv4 V W.U q - dirDeriv4 W V.U q := rfl

/-! ### Symmetry Generators (`eq:vectorfield2`) and General Infinitesimal (`eq:coeff`) -/

/-- Time-translation generator $\mathbf{X}_1 = \partial_t$ (`RevisedNew.tex`, Eq.
`(eq:vectorfield2)`). -/
def symGen1 : PointVectorField := ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
/-- $x$-translation generator $\mathbf{X}_2 = \partial_x$ (`RevisedNew.tex`, Eq.
`(eq:vectorfield2)`). -/
def symGen2 : PointVectorField := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩
/-- $y$-translation generator $\mathbf{X}_3 = \partial_y$ (`RevisedNew.tex`, Eq.
`(eq:vectorfield2)`). -/
def symGen3 : PointVectorField := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0⟩
/-- Dependent-variable scaling generator $\mathbf{X}_4 = u \partial_u$ (`RevisedNew.tex`, Eq.
`(eq:vectorfield2)`). -/
def symGen4 : PointVectorField := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun q ↦ q.2.2.2⟩
/-- Space-time dilation generator
$\mathbf{X}_5 = \alpha t \partial_t + \beta x \partial_x + \beta y \partial_y$
(`RevisedNew.tex`, Eq. `(eq:vectorfield2)`). -/
def symGen5 (α β : ℝ) : PointVectorField :=
  ⟨fun q ↦ α * q.1, fun q ↦ β * q.2.1, fun q ↦ β * q.2.2.1, fun _ ↦ 0⟩
/-- Infinite-dimensional superposition generator $\mathbf{X}_6 = g(t, x, y) \partial_u$
(`RevisedNew.tex`, Eq. `(eq:vectorfield2)`). -/
def symGen6 (g : ℝ × ℝ × ℝ → ℝ) : PointVectorField :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun q ↦ g (q.1, q.2.1, q.2.2.1)⟩

lemma symGen1_def : symGen1 = ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩ := rfl
lemma symGen2_def : symGen2 = ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩ := rfl
lemma symGen3_def : symGen3 = ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0⟩ := rfl
lemma symGen4_def : symGen4 = ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun q ↦ q.2.2.2⟩ := rfl
lemma symGen5_def (α β : ℝ) :
    symGen5 α β = ⟨fun q ↦ α * q.1, fun q ↦ β * q.2.1, fun q ↦ β * q.2.2.1, fun _ ↦ 0⟩ := rfl
lemma symGen6_def (g : ℝ × ℝ × ℝ → ℝ) :
    symGen6 g = ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun q ↦ g (q.1, q.2.1, q.2.2.1)⟩ := rfl

@[simp, grind =] lemma symGen1_T (q : ℝ × ℝ × ℝ × ℝ) : symGen1.T q = 1 := rfl
@[simp, grind =] lemma symGen1_X (q : ℝ × ℝ × ℝ × ℝ) : symGen1.X q = 0 := rfl
@[simp, grind =] lemma symGen1_Y (q : ℝ × ℝ × ℝ × ℝ) : symGen1.Y q = 0 := rfl
@[simp, grind =] lemma symGen1_U (q : ℝ × ℝ × ℝ × ℝ) : symGen1.U q = 0 := rfl
@[simp, grind =] lemma symGen2_T (q : ℝ × ℝ × ℝ × ℝ) : symGen2.T q = 0 := rfl
@[simp, grind =] lemma symGen2_X (q : ℝ × ℝ × ℝ × ℝ) : symGen2.X q = 1 := rfl
@[simp, grind =] lemma symGen2_Y (q : ℝ × ℝ × ℝ × ℝ) : symGen2.Y q = 0 := rfl
@[simp, grind =] lemma symGen2_U (q : ℝ × ℝ × ℝ × ℝ) : symGen2.U q = 0 := rfl
@[simp, grind =] lemma symGen3_T (q : ℝ × ℝ × ℝ × ℝ) : symGen3.T q = 0 := rfl
@[simp, grind =] lemma symGen3_X (q : ℝ × ℝ × ℝ × ℝ) : symGen3.X q = 0 := rfl
@[simp, grind =] lemma symGen3_Y (q : ℝ × ℝ × ℝ × ℝ) : symGen3.Y q = 1 := rfl
@[simp, grind =] lemma symGen3_U (q : ℝ × ℝ × ℝ × ℝ) : symGen3.U q = 0 := rfl
@[simp, grind =] lemma symGen4_T (q : ℝ × ℝ × ℝ × ℝ) : symGen4.T q = 0 := rfl
@[simp, grind =] lemma symGen4_X (q : ℝ × ℝ × ℝ × ℝ) : symGen4.X q = 0 := rfl
@[simp, grind =] lemma symGen4_Y (q : ℝ × ℝ × ℝ × ℝ) : symGen4.Y q = 0 := rfl
@[simp, grind =] lemma symGen4_U (q : ℝ × ℝ × ℝ × ℝ) : symGen4.U q = q.2.2.2 := rfl
@[simp, grind =] lemma symGen5_T (a b : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (symGen5 a b).T q = a * q.1 := rfl
@[simp, grind =] lemma symGen5_X (a b : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (symGen5 a b).X q = b * q.2.1 :=
  rfl
@[simp, grind =] lemma symGen5_Y (a b : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (symGen5 a b).Y q = b * q.2.2.1 := rfl
@[simp, grind =] lemma symGen5_U (a b : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (symGen5 a b).U q = 0 := rfl
@[simp, grind =] lemma symGen6_T (g : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (symGen6 g).T q = 0 :=
  rfl
@[simp, grind =] lemma symGen6_X (g : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (symGen6 g).X q = 0 :=
  rfl
@[simp, grind =] lemma symGen6_Y (g : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) : (symGen6 g).Y q = 0 :=
  rfl
@[simp, grind =] lemma symGen6_U (g : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (symGen6 g).U q = g (q.1, q.2.1, q.2.2.1) := rfl

/-- General infinitesimal generator
$\mathbf{X} = (c_5 \alpha t + c_1) \partial_t + (c_5 \beta x + c_2) \partial_x +
(c_5 \beta y + c_3) \partial_y + (g(t, x, y) + c_4 u) \partial_u$
(`RevisedNew.tex`, Eq. `(eq:coeff)`, correcting the $\alpha \leftrightarrow \beta$ and
$c_3 \to c_4$ typographical slips on line 210; the swapped-weight generator is
`symInfinitesimal β α c₁ c₂ c₃ c₄ c₅ g`). -/
def symInfinitesimal (α β c₁ c₂ c₃ c₄ c₅ : ℝ) (g : ℝ × ℝ × ℝ → ℝ) : PointVectorField where
  T q := c₅ * α * q.1 + c₁
  X q := c₅ * β * q.2.1 + c₂
  Y q := c₅ * β * q.2.2.1 + c₃
  U q := g (q.1, q.2.1, q.2.2.1) + c₄ * q.2.2.2

lemma symInfinitesimal_def (α β c₁ c₂ c₃ c₄ c₅ : ℝ) (g : ℝ × ℝ × ℝ → ℝ) :
    symInfinitesimal α β c₁ c₂ c₃ c₄ c₅ g =
      { T := fun q ↦ c₅ * α * q.1 + c₁
        X := fun q ↦ c₅ * β * q.2.1 + c₂
        Y := fun q ↦ c₅ * β * q.2.2.1 + c₃
        U := fun q ↦ g (q.1, q.2.1, q.2.2.1) + c₄ * q.2.2.2 } := rfl
@[simp, grind =] lemma symInfinitesimal_T (α β c₁ c₂ c₃ c₄ c₅ : ℝ) (g : ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ) : (symInfinitesimal α β c₁ c₂ c₃ c₄ c₅ g).T q = c₅ * α * q.1 + c₁ := rfl
@[simp, grind =] lemma symInfinitesimal_X (α β c₁ c₂ c₃ c₄ c₅ : ℝ) (g : ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ) : (symInfinitesimal α β c₁ c₂ c₃ c₄ c₅ g).X q = c₅ * β * q.2.1 + c₂ := rfl
@[simp, grind =] lemma symInfinitesimal_Y (α β c₁ c₂ c₃ c₄ c₅ : ℝ) (g : ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ) :
    (symInfinitesimal α β c₁ c₂ c₃ c₄ c₅ g).Y q = c₅ * β * q.2.2.1 + c₃ := rfl
@[simp, grind =] lemma symInfinitesimal_U (α β c₁ c₂ c₃ c₄ c₅ : ℝ) (g : ℝ × ℝ × ℝ → ℝ)
    (q : ℝ × ℝ × ℝ × ℝ) :
    (symInfinitesimal α β c₁ c₂ c₃ c₄ c₅ g).U q = g (q.1, q.2.1, q.2.2.1) + c₄ * q.2.2.2 := rfl

/-- Decomposition of `symInfinitesimal` as a linear combination of the six symmetry generators
`symGen1`–`symGen6` (`RevisedNew.tex`, Eqs. `(eq:vectorfield2)` and `(eq:coeff)`). -/
theorem symInfinitesimal_eq_linear_comb (α β c₁ c₂ c₃ c₄ c₅ : ℝ) (g : ℝ × ℝ × ℝ → ℝ) :
    symInfinitesimal α β c₁ c₂ c₃ c₄ c₅ g =
      c₁ • symGen1 + c₂ • symGen2 + c₃ • symGen3 + c₄ • symGen4 +
        c₅ • symGen5 α β + symGen6 g := by
  ext q <;> simp <;> ring

/-! ### Prolongation Coefficients (`u0`–`u1`) and Determining Equations (`sys`) -/

/-- First-order partial derivative $\partial_t u(t, x, y)$ on $\mathbb{R}^3$. -/
noncomputable def partialT3 (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ u (s, p.2.1, p.2.2)) p.1
/-- First-order partial derivative $\partial_x u(t, x, y)$ on $\mathbb{R}^3$. -/
noncomputable def partialX3 (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ u (p.1, s, p.2.2)) p.2.1
/-- First-order partial derivative $\partial_y u(t, x, y)$ on $\mathbb{R}^3$. -/
noncomputable def partialY3 (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ u (p.1, p.2.1, s)) p.2.2
/-- Evaluation of a jet function $\Phi(t, x, y, u)$ along a field $u(t, x, y)$. -/
def evalJet (u : ℝ × ℝ × ℝ → ℝ) (Φ : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Φ (p.1, p.2.1, p.2.2, u p)
/-- Evolutionary characteristic $Q = U - X u_x - Y u_y - T u_t$ (`RevisedNew.tex`, Eq. `(u0)`). -/
noncomputable def evolChar (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  evalJet u V.U p - evalJet u V.X p * partialX3 u p -
    evalJet u V.Y p * partialY3 u p - evalJet u V.T p * partialT3 u p

/-- Prolonged infinitesimal coefficient $U_\alpha^t$ in Eq. `(u0)` (`RevisedNew.tex`, line 148). -/
noncomputable def prolongRLT (α : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  rlPartialT α (evolChar V u) p + evalJet u V.X p * rlPartialT α (partialX3 u) p +
    evalJet u V.Y p * rlPartialT α (partialY3 u) p + evalJet u V.T p * rlPartialT (α + 1) u p
/-- Prolonged infinitesimal coefficient $U_\beta^x$ in Eq. `(u0)` (`RevisedNew.tex`, line 150). -/
noncomputable def prolongRLX (β : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  rlPartialX β (evolChar V u) p + evalJet u V.X p * rlPartialX β (partialX3 u) p +
    evalJet u V.Y p * rlPartialX β (partialY3 u) p + evalJet u V.T p * rlPartialX β (partialT3 u) p
/-- Prolonged infinitesimal coefficient $U_\beta^y$ in Eq. `(u0)` (`RevisedNew.tex`, line 152). -/
noncomputable def prolongRLY (β : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  rlPartialY β (evolChar V u) p + evalJet u V.X p * rlPartialY β (partialX3 u) p +
    evalJet u V.Y p * rlPartialY β (partialY3 u) p + evalJet u V.T p * rlPartialY β (partialT3 u) p

/-- Leibniz-reduced prolonged $t$-coefficient $U_\alpha^t$ from Eq. `(u1)` (lines 173–175). -/
noncomputable def prolongReducedRLT (α : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  rlPartialT α (fun r ↦ V.U (r.1, r.2.1, r.2.2, 0)) p +
    (partialU4 V.U (p.1, p.2.1, p.2.2, u p) - α * partialT4 V.T (p.1, p.2.1, p.2.2, u p)) *
      rlPartialT α u p
/-- Leibniz-reduced prolonged $x$-coefficient $U_\beta^x$ from Eq. `(u1)` (lines 177–179). -/
noncomputable def prolongReducedRLX (β : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  rlPartialX β (fun r ↦ V.U (r.1, r.2.1, r.2.2, 0)) p +
    (partialU4 V.U (p.1, p.2.1, p.2.2, u p) - β * partialX4 V.X (p.1, p.2.1, p.2.2, u p)) *
      rlPartialX β u p
/-- Leibniz-reduced prolonged $y$-coefficient $U_\beta^y$ from Eq. `(u1)` (lines 181–183). -/
noncomputable def prolongReducedRLY (β : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  rlPartialY β (fun r ↦ V.U (r.1, r.2.1, r.2.2, 0)) p +
    (partialU4 V.U (p.1, p.2.1, p.2.2, u p) - β * partialY4 V.Y (p.1, p.2.1, p.2.2, u p)) *
      rlPartialY β u p

/-- Whole-line Weyl reduced prolonged $t$-coefficient $U_\alpha^t$. -/
noncomputable def prolongReducedWeylT (α : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  weylPartialT α (fun r ↦ V.U (r.1, r.2.1, r.2.2, 0)) p +
    (partialU4 V.U (p.1, p.2.1, p.2.2, u p) - α * partialT4 V.T (p.1, p.2.1, p.2.2, u p)) *
      weylPartialT α u p
/-- Whole-line Weyl reduced prolonged $x$-coefficient $U_\beta^x$. -/
noncomputable def prolongReducedWeylX (β : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  weylPartialX β (fun r ↦ V.U (r.1, r.2.1, r.2.2, 0)) p +
    (partialU4 V.U (p.1, p.2.1, p.2.2, u p) - β * partialX4 V.X (p.1, p.2.1, p.2.2, u p)) *
      weylPartialX β u p
/-- Whole-line Weyl reduced prolonged $y$-coefficient $U_\beta^y$. -/
noncomputable def prolongReducedWeylY (β : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  weylPartialY β (fun r ↦ V.U (r.1, r.2.1, r.2.2, 0)) p +
    (partialU4 V.U (p.1, p.2.1, p.2.2, u p) - β * partialY4 V.Y (p.1, p.2.1, p.2.2, u p)) *
      weylPartialY β u p

/-- Definitional unfolding of `prolongReducedRLT`. -/
lemma prolongReducedRLT_def (α : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    prolongReducedRLT α V u p =
      rlPartialT α (fun r ↦ V.U (r.1, r.2.1, r.2.2, 0)) p +
        (partialU4 V.U (p.1, p.2.1, p.2.2, u p) - α * partialT4 V.T (p.1, p.2.1, p.2.2, u p)) *
          rlPartialT α u p := rfl

/-- Definitional unfolding of `prolongReducedRLX`. -/
lemma prolongReducedRLX_def (β : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    prolongReducedRLX β V u p =
      rlPartialX β (fun r ↦ V.U (r.1, r.2.1, r.2.2, 0)) p +
        (partialU4 V.U (p.1, p.2.1, p.2.2, u p) - β * partialX4 V.X (p.1, p.2.1, p.2.2, u p)) *
          rlPartialX β u p := rfl

/-- Definitional unfolding of `prolongReducedRLY`. -/
lemma prolongReducedRLY_def (β : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    prolongReducedRLY β V u p =
      rlPartialY β (fun r ↦ V.U (r.1, r.2.1, r.2.2, 0)) p +
        (partialU4 V.U (p.1, p.2.1, p.2.2, u p) - β * partialY4 V.Y (p.1, p.2.1, p.2.2, u p)) *
          rlPartialY β u p := rfl

/-- Definitional unfolding of `prolongReducedWeylT`. -/
lemma prolongReducedWeylT_def (α : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    prolongReducedWeylT α V u p =
      weylPartialT α (fun r ↦ V.U (r.1, r.2.1, r.2.2, 0)) p +
        (partialU4 V.U (p.1, p.2.1, p.2.2, u p) - α * partialT4 V.T (p.1, p.2.1, p.2.2, u p)) *
          weylPartialT α u p := rfl

/-- Definitional unfolding of `prolongReducedWeylX`. -/
lemma prolongReducedWeylX_def (β : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    prolongReducedWeylX β V u p =
      weylPartialX β (fun r ↦ V.U (r.1, r.2.1, r.2.2, 0)) p +
        (partialU4 V.U (p.1, p.2.1, p.2.2, u p) - β * partialX4 V.X (p.1, p.2.1, p.2.2, u p)) *
          weylPartialX β u p := rfl

/-- Definitional unfolding of `prolongReducedWeylY`. -/
lemma prolongReducedWeylY_def (β : ℝ) (V : PointVectorField) (u : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    prolongReducedWeylY β V u p =
      weylPartialY β (fun r ↦ V.U (r.1, r.2.1, r.2.2, 0)) p +
        (partialU4 V.U (p.1, p.2.1, p.2.2, u p) - β * partialY4 V.Y (p.1, p.2.1, p.2.2, u p)) *
          weylPartialY β u p := rfl

private lemma evolChar_symGen4 (u : ℝ × ℝ × ℝ → ℝ) : evolChar symGen4 u = u := by
  ext q; simp [evolChar, evalJet]
private lemma partialU4_symGen4 (q : ℝ × ℝ × ℝ × ℝ) : partialU4 symGen4.U q = 1 := by
  rw [partialU4_def]; simp
private lemma evolChar_symGen6 (g u : ℝ × ℝ × ℝ → ℝ) : evolChar (symGen6 g) u = g := by
  ext q; simp [evolChar, evalJet]

/-- Bridge from `prolongRLT` to `prolongReducedRLT` and `rlPartialT` for $\mathbf{X}_4$. -/
theorem prolongRLT_symGen4 (α : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    prolongRLT α symGen4 u p = prolongReducedRLT α symGen4 u p ∧
      prolongRLT α symGen4 u p = rlPartialT α u p := by
  simp [prolongRLT, prolongReducedRLT, evalJet, evolChar_symGen4, partialU4_symGen4, partialT4_def,
    show rlPartialT α (fun _ ↦ 0) p = 0 from rlPartialT_zero α p]
/-- Bridge from `prolongRLX` to `prolongReducedRLX` and `rlPartialX` for $\mathbf{X}_4$. -/
theorem prolongRLX_symGen4 (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    prolongRLX β symGen4 u p = prolongReducedRLX β symGen4 u p ∧
      prolongRLX β symGen4 u p = rlPartialX β u p := by
  simp [prolongRLX, prolongReducedRLX, evalJet, evolChar_symGen4, partialU4_symGen4, partialX4_def,
    show rlPartialX β (fun _ ↦ 0) p = 0 from rlPartialX_zero β p]
/-- Bridge from `prolongRLY` to `prolongReducedRLY` and `rlPartialY` for $\mathbf{X}_4$. -/
theorem prolongRLY_symGen4 (β : ℝ) (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    prolongRLY β symGen4 u p = prolongReducedRLY β symGen4 u p ∧
      prolongRLY β symGen4 u p = rlPartialY β u p := by
  simp [prolongRLY, prolongReducedRLY, evalJet, evolChar_symGen4, partialU4_symGen4, partialY4_def,
    show rlPartialY β (fun _ ↦ 0) p = 0 from rlPartialY_zero β p]
/-- Bridge from `prolongRLT` to `prolongReducedRLT` and `rlPartialT` for $\mathbf{X}_6$. -/
theorem prolongRLT_symGen6 (α : ℝ) (g u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    prolongRLT α (symGen6 g) u p = prolongReducedRLT α (symGen6 g) u p ∧
      prolongRLT α (symGen6 g) u p = rlPartialT α g p := by
  simp [prolongRLT, prolongReducedRLT, evalJet, evolChar_symGen6, partialU4_def, partialT4_def]
/-- Bridge from `prolongRLX` to `prolongReducedRLX` and `rlPartialX` for $\mathbf{X}_6$. -/
theorem prolongRLX_symGen6 (β : ℝ) (g u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    prolongRLX β (symGen6 g) u p = prolongReducedRLX β (symGen6 g) u p ∧
      prolongRLX β (symGen6 g) u p = rlPartialX β g p := by
  simp [prolongRLX, prolongReducedRLX, evalJet, evolChar_symGen6, partialU4_def, partialX4_def]
/-- Bridge from `prolongRLY` to `prolongReducedRLY` and `rlPartialY` for $\mathbf{X}_6$. -/
theorem prolongRLY_symGen6 (β : ℝ) (g u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    prolongRLY β (symGen6 g) u p = prolongReducedRLY β (symGen6 g) u p ∧
      prolongRLY β (symGen6 g) u p = rlPartialY β g p := by
  simp [prolongRLY, prolongReducedRLY, evalJet, evolChar_symGen6, partialU4_def, partialY4_def]

/-- Bridge from `prolongRLT` (Eq. `(u0)`) to `prolongReducedRLT` (Eq. `(u1)`) for `symGen5 a b` on
separable power-law fields $u(t, x, y) = t^\gamma f_x(x) f_y(y)$ with $0 < \alpha < 1$,
$\gamma > 0$, $\gamma \neq \alpha$, and $p \in (0, \infty)^3$. -/
theorem prolongRLT_symGen5_rpow {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    (hγα : γ ≠ α) (a b : ℝ) (fx fy : ℝ → ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∈ posOctant) :
    prolongRLT α (symGen5 a b) (fun q ↦ q.1 ^ γ * fx q.2.1 * fy q.2.2) p =
      prolongReducedRLT α (symGen5 a b) (fun q ↦ q.1 ^ γ * fx q.2.1 * fy q.2.2) p := by
  set u : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 ^ γ * fx q.2.1 * fy q.2.2
  have hpx : ∀ s : ℝ, partialX3 u (s, p.2.1, p.2.2) = s ^ γ * deriv fx p.2.1 * fy p.2.2 :=
    fun s ↦ by
      rw [partialX3, show (fun r ↦ s ^ γ * fx r * fy p.2.2) = fun r ↦ (s ^ γ * fy p.2.2) * fx r
        from funext fun _ ↦ by ring, deriv_const_mul_field]; ring
  have hpy : ∀ s : ℝ, partialY3 u (s, p.2.1, p.2.2) = s ^ γ * fx p.2.1 * deriv fy p.2.2 :=
    fun s ↦ deriv_const_mul_field (s ^ γ * fx p.2.1)
  have hpt : ∀ s : ℝ, 0 < s →
      partialT3 u (s, p.2.1, p.2.2) = γ * s ^ (γ - 1) * fx p.2.1 * fy p.2.2 := fun s hs ↦
    (((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).mul_const (fx p.2.1)).mul_const
      (fy p.2.2)).deriv
  set Cx := b * p.2.1 * (deriv fx p.2.1 * fy p.2.2)
  set Cy := b * p.2.2 * (fx p.2.1 * deriv fy p.2.2)
  set Ct := a * γ * (fx p.2.1 * fy p.2.2)
  have hevol : EqOn (fun s ↦ evolChar (symGen5 a b) u (s, p.2.1, p.2.2))
      (fun s ↦ -(Cx + Cy + Ct) * s ^ γ) (Ioo 0 (p.1 + 1)) := fun s hs ↦ by
    simp only [evolChar, evalJet, symGen5_U, symGen5_X, symGen5_Y, symGen5_T,
      hpx s, hpy s, hpt s hs.1, Cx, Cy, Ct]
    have hs1 : s * s ^ (γ - 1) = s ^ γ := by
      rw [show s * s ^ (γ - 1) = s ^ (1 : ℝ) * s ^ (γ - 1) by rw [Real.rpow_one],
        ← Real.rpow_add hs.1, add_sub_cancel]
    linear_combination -a * γ * fx p.2.1 * fy p.2.2 * hs1
  have hRL_evol : rlPartialT α (evolChar (symGen5 a b) u) p =
      -(Cx + Cy + Ct) * rlDeriv0 α (fun s ↦ s ^ γ) p.1 := by
    rw [rlPartialT_def, rlDeriv0_congr ⟨hp.1, by linarith⟩ hevol, rlDeriv0_const_mul]
  have hRL_px : rlPartialT α (partialX3 u) p =
      (deriv fx p.2.1 * fy p.2.2) * rlDeriv0 α (fun s ↦ s ^ γ) p.1 := by
    rw [rlPartialT_def, show (fun s ↦ partialX3 u (s, p.2.1, p.2.2)) =
      fun s ↦ (deriv fx p.2.1 * fy p.2.2) * s ^ γ from funext fun s ↦ by rw [hpx s]; ring,
      rlDeriv0_const_mul]
  have hRL_py : rlPartialT α (partialY3 u) p =
      (fx p.2.1 * deriv fy p.2.2) * rlDeriv0 α (fun s ↦ s ^ γ) p.1 := by
    rw [rlPartialT_def, show (fun s ↦ partialY3 u (s, p.2.1, p.2.2)) =
      fun s ↦ (fx p.2.1 * deriv fy p.2.2) * s ^ γ from funext fun s ↦ by rw [hpy s]; ring,
      rlDeriv0_const_mul]
  have hRL_u : rlPartialT α u p = (fx p.2.1 * fy p.2.2) * rlDeriv0 α (fun s ↦ s ^ γ) p.1 := by
    rw [show u = fun q ↦ q.1 ^ γ * fx q.2.1 * fy q.2.2 from rfl,
      rlPartialT_mul α (fun s ↦ s ^ γ) fx fy p]; ring
  have hRL_u1 : rlPartialT (α + 1) u p =
      (fx p.2.1 * fy p.2.2) * rlDeriv0 (α + 1) (fun s ↦ s ^ γ) p.1 := by
    rw [show u = fun q ↦ q.1 ^ γ * fx q.2.1 * fy q.2.2 from rfl,
      rlPartialT_mul (α + 1) (fun s ↦ s ^ γ) fx fy p]; ring
  have hDα : rlDeriv0 α (fun s ↦ s ^ γ) p.1 =
      Real.Gamma (γ + 1) / Real.Gamma (γ + 1 - α) * p.1 ^ (γ - α) :=
    rlDeriv0_rpow_of_Ioo (n := 1) (by norm_num; exact hα0) (by norm_num; exact hα1)
      hp.1 (by linarith) (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hDα1 : rlDeriv0 (α + 1) (fun s ↦ s ^ γ) p.1 =
      Real.Gamma (γ + 1) / Real.Gamma (γ - α) * p.1 ^ (γ - (α + 1)) := by
    have hG : ∀ k : ℕ, γ + 1 - (α + 1) ≠ -(k : ℝ) := fun k ↦ by
      rcases k with _ | k
      · simp [sub_ne_zero.mpr hγα]
      · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
        linarith
    simpa [show γ + 1 - (α + 1) = γ - α by ring] using
      rlDeriv0_rpow_of_Ioo (n := 2) (by norm_num; linarith) (by norm_num; linarith)
        hp.1 (by linarith) hG
  have hp1 : p.1 * p.1 ^ (γ - (α + 1)) = p.1 ^ (γ - α) := by
    rw [show p.1 * p.1 ^ (γ - (α + 1)) = p.1 ^ (1 : ℝ) * p.1 ^ (γ - (α + 1)) by rw [Real.rpow_one],
      ← Real.rpow_add hp.1, show 1 + (γ - (α + 1)) = γ - α by ring]
  have hrat : Real.Gamma (γ + 1) / Real.Gamma (γ - α) -
      γ * (Real.Gamma (γ + 1) / Real.Gamma (γ + 1 - α)) =
      -α * (Real.Gamma (γ + 1) / Real.Gamma (γ + 1 - α)) := by
    have hne : γ - α ≠ 0 := sub_ne_zero.mpr hγα
    rw [show γ + 1 - α = (γ - α) + 1 by ring, Real.Gamma_add_one hne,
      show Real.Gamma (γ + 1) / Real.Gamma (γ - α) =
        (γ - α) * (Real.Gamma (γ + 1) / ((γ - α) * Real.Gamma (γ - α))) by
        rw [← mul_div_assoc, mul_div_mul_left _ _ hne]]; ring
  have hTt : partialT4 (symGen5 a b).T (p.1, p.2.1, p.2.2, u p) = a := by rw [partialT4_def]; simp
  rw [prolongRLT, prolongReducedRLT, hRL_evol, hRL_px, hRL_py, hRL_u, hRL_u1]
  simp only [evalJet, symGen5_X, symGen5_Y, symGen5_T, symGen5_U, partialU4_def, hTt, zero_sub,
    deriv_const, show rlPartialT α (fun _ ↦ 0) p = 0 from rlPartialT_zero α p, zero_add]
  have hId : p.1 * rlDeriv0 (α + 1) (fun s ↦ s ^ γ) p.1 - γ * rlDeriv0 α (fun s ↦ s ^ γ) p.1 =
      -α * rlDeriv0 α (fun s ↦ s ^ γ) p.1 := by
    rw [hDα, hDα1]; linear_combination Real.Gamma (γ + 1) / Real.Gamma (γ - α) * hp1 +
      p.1 ^ (γ - α) * hrat
  linear_combination a * fx p.2.1 * fy p.2.2 * hId

/-- Decoupling and second-order jet equations in `(sys)` (`RevisedNew.tex`, line 199). -/
def DecoupledJet4 (V : PointVectorField) : Prop :=
  ∀ q : ℝ × ℝ × ℝ × ℝ,
    partialX4 V.T q = 0 ∧ partialY4 V.T q = 0 ∧ partialU4 V.T q = 0 ∧ partialT4 V.X q = 0 ∧
    partialY4 V.X q = 0 ∧ partialU4 V.X q = 0 ∧ partialT4 V.Y q = 0 ∧ partialX4 V.Y q = 0 ∧
    partialU4 V.Y q = 0 ∧ partialU4 (partialU4 V.U) q = 0 ∧ partialT4 (partialU4 V.U) q = 0 ∧
    partialX4 (partialU4 V.U) q = 0 ∧ partialY4 (partialU4 V.U) q = 0 ∧
    partialT4 (partialT4 V.T) q = 0 ∧ partialX4 (partialX4 V.X) q = 0 ∧
    partialY4 (partialY4 V.Y) q = 0

/-- Determining system (`RevisedNew.tex`, Eq. `(sys)`, lines 198–206) for an infinitesimal generator
`V : PointVectorField` of the homogeneous anchored-at-$0$ Riemann–Liouville fractional heat
equation on $\Omega \subseteq \mathbb{R}^3$. -/
@[reducible]
def SatisfiesDeterminingEqsRL (α β : ℝ) (V : PointVectorField) (Ω : Set (ℝ × ℝ × ℝ)) : Prop :=
  DecoupledJet4 V ∧
  (∀ q : ℝ × ℝ × ℝ × ℝ,
    V.T (0, q.2.1, q.2.2.1, q.2.2.2) = 0 ∧ V.X (q.1, 0, q.2.2.1, q.2.2.2) = 0 ∧
    V.Y (q.1, q.2.1, 0, q.2.2.2) = 0) ∧
  (∀ u : ℝ × ℝ × ℝ → ℝ, IsHomogFracHeatSolution α β u Ω →
    ∀ p ∈ Ω, prolongReducedRLT α V u p - prolongReducedRLX β V u p - prolongReducedRLY β V u p = 0)

/-- Determining system for an infinitesimal generator `V : PointVectorField` of the homogeneous
whole-line Weyl fractional heat equation `IsWeylFracHeatSolution α β 0 u Ω`. -/
@[reducible]
def SatisfiesDeterminingEqsWeyl (α β : ℝ) (V : PointVectorField) (Ω : Set (ℝ × ℝ × ℝ)) : Prop :=
  DecoupledJet4 V ∧
  (∀ u : ℝ × ℝ × ℝ → ℝ, IsWeylFracHeatSolution α β 0 u Ω →
    ∀ p ∈ Ω,
      prolongReducedWeylT α V u p - prolongReducedWeylX β V u p - prolongReducedWeylY β V u p = 0)

private lemma symInfinitesimal_partials (a b c₁ c₂ c₃ c₄ c₅ : ℝ) (g : ℝ × ℝ × ℝ → ℝ) :
    let V := symInfinitesimal a b c₁ c₂ c₃ c₄ c₅ g
    partialU4 V.U = (fun _ ↦ c₄) ∧ partialT4 V.T = (fun _ ↦ c₅ * a) ∧
    partialX4 V.X = (fun _ ↦ c₅ * b) ∧ partialY4 V.Y = (fun _ ↦ c₅ * b) := by
  refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_, funext fun r ↦ ?_, funext fun r ↦ ?_⟩
  · rw [partialU4_def]; simp only [symInfinitesimal_U, add_comm (g (r.1, r.2.1, r.2.2.1))]
    exact deriv_const_mul_add c₄ (g (r.1, r.2.1, r.2.2.1)) r.2.2.2
  · rw [partialT4_def]; exact deriv_const_mul_add (c₅ * a) c₁ r.1
  · rw [partialX4_def]; exact deriv_const_mul_add (c₅ * b) c₂ r.2.1
  · rw [partialY4_def]; exact deriv_const_mul_add (c₅ * b) c₃ r.2.2.1

private lemma symInfinitesimal_decoupled (a b c₁ c₂ c₃ c₄ c₅ : ℝ) (g : ℝ × ℝ × ℝ → ℝ) :
    DecoupledJet4 (symInfinitesimal a b c₁ c₂ c₃ c₄ c₅ g) := fun q ↦ by
  obtain ⟨hUu, hTt, hXx, hYy⟩ := symInfinitesimal_partials a b c₁ c₂ c₃ c₄ c₅ g
  simp [partialT4_def, partialX4_def, partialY4_def, partialU4_def, hUu, hTt, hXx, hYy]

/-- Evaluation of `prolongReducedRLT`, `prolongReducedRLX`, `prolongReducedRLY` on
`symInfinitesimal a b c₁ c₂ c₃ c₄ c₅ g`. -/
theorem prolongReducedRL_symInfinitesimal (α β a b c₁ c₂ c₃ c₄ c₅ : ℝ)
    (g u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    prolongReducedRLT α (symInfinitesimal a b c₁ c₂ c₃ c₄ c₅ g) u p =
      rlPartialT α g p + (c₄ - α * (c₅ * a)) * rlPartialT α u p ∧
    prolongReducedRLX β (symInfinitesimal a b c₁ c₂ c₃ c₄ c₅ g) u p =
      rlPartialX β g p + (c₄ - β * (c₅ * b)) * rlPartialX β u p ∧
    prolongReducedRLY β (symInfinitesimal a b c₁ c₂ c₃ c₄ c₅ g) u p =
      rlPartialY β g p + (c₄ - β * (c₅ * b)) * rlPartialY β u p := by
  obtain ⟨hUu, hTt, hXx, hYy⟩ := symInfinitesimal_partials a b c₁ c₂ c₃ c₄ c₅ g
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [prolongReducedRLT, prolongReducedRLX, prolongReducedRLY, hUu, hTt, hXx, hYy]

/-- Verification of the determining system `(sys)` for `symInfinitesimal α β 0 0 0 c₄ c₅ g`
whenever $g$ solves the homogeneous fractional heat equation and $\alpha = \beta$ or $c_5 = 0$. -/
theorem symInfinitesimal_satisfiesDeterminingEqsRL {α β c₄ c₅ : ℝ} {g : ℝ × ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} (hg : IsHomogFracHeatSolution α β g Ω) (hαβ : α = β ∨ c₅ = 0) :
    SatisfiesDeterminingEqsRL α β (symInfinitesimal α β 0 0 0 c₄ c₅ g) Ω := by
  refine ⟨symInfinitesimal_decoupled α β 0 0 0 c₄ c₅ g,
    fun q ↦ ⟨by simp, by simp, by simp⟩, fun u hu p hp ↦ ?_⟩
  obtain ⟨hT, hX, hY⟩ := prolongReducedRL_symInfinitesimal α β α β 0 0 0 c₄ c₅ g u p
  rw [hT, hX, hY, (isHomogFracHeatSolution_iff.mp hg) p hp,
    (isHomogFracHeatSolution_iff.mp hu) p hp]
  rcases hαβ with rfl | rfl <;> ring

/-- Verification of the determining system `(sys)` for the Eq. `(eq:coeff)` generator
`symInfinitesimal β α 0 0 0 c₄ c₅ g` for arbitrary orders $\alpha, \beta \in \mathbb{R}$. -/
theorem symInfinitesimal_coeff_satisfiesDeterminingEqsRL {α β c₄ c₅ : ℝ} {g : ℝ × ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} (hg : IsHomogFracHeatSolution α β g Ω) :
    SatisfiesDeterminingEqsRL α β (symInfinitesimal β α 0 0 0 c₄ c₅ g) Ω := by
  refine ⟨symInfinitesimal_decoupled β α 0 0 0 c₄ c₅ g,
    fun q ↦ ⟨by simp, by simp, by simp⟩, fun u hu p hp ↦ ?_⟩
  obtain ⟨hT, hX, hY⟩ := prolongReducedRL_symInfinitesimal α β β α 0 0 0 c₄ c₅ g u p
  rw [hT, hX, hY, (isHomogFracHeatSolution_iff.mp hg) p hp,
    (isHomogFracHeatSolution_iff.mp hu) p hp]
  ring

/-- Verification of the whole-line Weyl determining system for the full 5-parameter plus
superposition infinitesimal `symInfinitesimal β α c₁ c₂ c₃ c₄ c₅ g`. -/
theorem symInfinitesimal_coeff_satisfiesDeterminingEqsWeyl {α β c₁ c₂ c₃ c₄ c₅ : ℝ}
    {g : ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ)} (hg : IsWeylFracHeatSolution α β 0 g Ω) :
    SatisfiesDeterminingEqsWeyl α β (symInfinitesimal β α c₁ c₂ c₃ c₄ c₅ g) Ω := by
  refine ⟨symInfinitesimal_decoupled β α c₁ c₂ c₃ c₄ c₅ g, fun u hu p hp ↦ ?_⟩
  obtain ⟨hUu, hTt, hXx, hYy⟩ := symInfinitesimal_partials β α c₁ c₂ c₃ c₄ c₅ g
  have hg0 : (fun r : ℝ × ℝ × ℝ ↦ (symInfinitesimal β α c₁ c₂ c₃ c₄ c₅ g).U
      (r.1, r.2.1, r.2.2, 0)) = g := by ext r; simp
  have hgp : weylPartialT α g p = weylPartialX β g p + weylPartialY β g p := by
    simpa using (isWeylFracHeatSolution_iff.mp hg) p hp
  have hup : weylPartialT α u p = weylPartialX β u p + weylPartialY β u p := by
    simpa using (isWeylFracHeatSolution_iff.mp hu) p hp
  simp only [prolongReducedWeylT, prolongReducedWeylX, prolongReducedWeylY, hg0, hUu, hTt, hXx, hYy]
  rw [hgp, hup]; ring

/-! ### Commutation Relations (Table 1, ) -/

@[simp] theorem bracket_symGen1_self : ⁅symGen1, symGen1⁆ = 0 := by ext q <;> simp [dirDeriv4_def]
@[simp] theorem bracket_symGen2_self : ⁅symGen2, symGen2⁆ = 0 := by ext q <;> simp [dirDeriv4_def]
@[simp] theorem bracket_symGen3_self : ⁅symGen3, symGen3⁆ = 0 := by ext q <;> simp [dirDeriv4_def]
@[simp] theorem bracket_symGen4_self : ⁅symGen4, symGen4⁆ = 0 := by ext q <;> simp [dirDeriv4_def]
@[simp] theorem bracket_symGen5_self (α β : ℝ) : ⁅symGen5 α β, symGen5 α β⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def]
@[simp] theorem bracket_symGen1_symGen2 : ⁅symGen1, symGen2⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen2_symGen1 : ⁅symGen2, symGen1⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen1_symGen3 : ⁅symGen1, symGen3⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen3_symGen1 : ⁅symGen3, symGen1⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen1_symGen4 : ⁅symGen1, symGen4⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen4_symGen1 : ⁅symGen4, symGen1⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen2_symGen3 : ⁅symGen2, symGen3⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen3_symGen2 : ⁅symGen3, symGen2⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen2_symGen4 : ⁅symGen2, symGen4⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen4_symGen2 : ⁅symGen4, symGen2⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen3_symGen4 : ⁅symGen3, symGen4⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen4_symGen3 : ⁅symGen4, symGen3⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen1_symGen5 (α β : ℝ) : ⁅symGen1, symGen5 α β⁆ = α • symGen1 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen5_symGen1 (α β : ℝ) : ⁅symGen5 α β, symGen1⁆ = -(α • symGen1) := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen2_symGen5 (α β : ℝ) : ⁅symGen2, symGen5 α β⁆ = β • symGen2 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen5_symGen2 (α β : ℝ) : ⁅symGen5 α β, symGen2⁆ = -(β • symGen2) := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen3_symGen5 (α β : ℝ) : ⁅symGen3, symGen5 α β⁆ = β • symGen3 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen5_symGen3 (α β : ℝ) : ⁅symGen5 α β, symGen3⁆ = -(β • symGen3) := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen4_symGen5 (α β : ℝ) : ⁅symGen4, symGen5 α β⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]
@[simp] theorem bracket_symGen5_symGen4 (α β : ℝ) : ⁅symGen5 α β, symGen4⁆ = 0 := by
  ext q <;> simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]

/-- Ordered tuple of the five finite-dimensional symmetry generators
$(\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4, \mathbf{X}_5)$. -/
def symBasisVec (α β : ℝ) : Fin 5 → PointVectorField :=
  ![symGen1, symGen2, symGen3, symGen4, symGen5 α β]

lemma symBasisVec_def (α β : ℝ) :
    symBasisVec α β = ![symGen1, symGen2, symGen3, symGen4, symGen5 α β] := rfl

/-- Complete verification of all 25 entries of Table 1 (`RevisedNew.tex`, ,
lines 218–228) for $[\mathbf{X}_i, \mathbf{X}_j]$, $1 \le i, j \le 5$. -/
theorem table1_bracket (α β : ℝ) (i j : Fin 5) :
    ⁅symBasisVec α β i, symBasisVec α β j⁆ =
      if i = 0 ∧ j = 4 then α • symGen1
      else if i = 1 ∧ j = 4 then β • symGen2
      else if i = 2 ∧ j = 4 then β • symGen3
      else if i = 4 ∧ j = 0 then -(α • symGen1)
      else if i = 4 ∧ j = 1 then -(β • symGen2)
      else if i = 4 ∧ j = 2 then -(β • symGen3)
      else 0 := by
  rw [symBasisVec_def]; fin_cases i <;> fin_cases j <;> simp

/-! ### Five-Dimensional Symmetry Algebra and `DiagonalWeight` Lie Isomorphism -/

/-- Explicit 5-parameter vector-field combination
$c_1 \mathbf{X}_1 + c_2 \mathbf{X}_2 + c_3 \mathbf{X}_3 + c_4 \mathbf{X}_4 + c_5 \mathbf{X}_5$. -/
def finSymComb (α β c₁ c₂ c₃ c₄ c₅ : ℝ) : PointVectorField :=
  c₁ • symGen1 + c₂ • symGen2 + c₃ • symGen3 + c₄ • symGen4 + c₅ • symGen5 α β

lemma finSymComb_def (α β c₁ c₂ c₃ c₄ c₅ : ℝ) :
    finSymComb α β c₁ c₂ c₃ c₄ c₅ =
      c₁ • symGen1 + c₂ • symGen2 + c₃ • symGen3 + c₄ • symGen4 + c₅ • symGen5 α β := rfl
@[simp] lemma finSymComb_T (α β c₁ c₂ c₃ c₄ c₅ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (finSymComb α β c₁ c₂ c₃ c₄ c₅).T q = c₁ + c₅ * (α * q.1) := by simp [finSymComb_def]
@[simp] lemma finSymComb_X (α β c₁ c₂ c₃ c₄ c₅ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (finSymComb α β c₁ c₂ c₃ c₄ c₅).X q = c₂ + c₅ * (β * q.2.1) := by simp [finSymComb_def]
@[simp] lemma finSymComb_Y (α β c₁ c₂ c₃ c₄ c₅ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (finSymComb α β c₁ c₂ c₃ c₄ c₅).Y q = c₃ + c₅ * (β * q.2.2.1) := by simp [finSymComb_def]
@[simp] lemma finSymComb_U (α β c₁ c₂ c₃ c₄ c₅ : ℝ) (q : ℝ × ℝ × ℝ × ℝ) :
    (finSymComb α β c₁ c₂ c₃ c₄ c₅).U q = c₄ * q.2.2.2 := by simp [finSymComb_def]

private lemma bracket_finSymComb (α β c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ d₄ d₅ : ℝ) :
    ⁅finSymComb α β c₁ c₂ c₃ c₄ c₅, finSymComb α β d₁ d₂ d₃ d₄ d₅⁆ =
      finSymComb α β (α * (c₁ * d₅ - d₁ * c₅)) (β * (c₂ * d₅ - d₂ * c₅))
        (β * (c₃ * d₅ - d₃ * c₅)) 0 0 := by
  ext q <;>
    (simp [dirDeriv4_def, partialT4_def, partialX4_def, partialY4_def, partialU4_def]; ring)

/-- The 5-dimensional $\mathbb{R}$-subspace of `PointVectorField` spanned by
$\{\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4, \mathbf{X}_5\}$. -/
def finSymSubmodule (α β : ℝ) : Submodule ℝ PointVectorField :=
  Submodule.span ℝ (Set.range (symBasisVec α β))

private lemma finSymComb_mem_finSymSubmodule (α β c₁ c₂ c₃ c₄ c₅ : ℝ) :
    finSymComb α β c₁ c₂ c₃ c₄ c₅ ∈ finSymSubmodule α β := by
  have h : ∀ i : Fin 5, symBasisVec α β i ∈ finSymSubmodule α β :=
    fun i ↦ Submodule.subset_span ⟨i, rfl⟩
  rw [finSymComb_def]
  exact add_mem (add_mem (add_mem (add_mem
    (Submodule.smul_mem _ c₁ (by simpa [symBasisVec_def] using h 0))
    (Submodule.smul_mem _ c₂ (by simpa [symBasisVec_def] using h 1)))
    (Submodule.smul_mem _ c₃ (by simpa [symBasisVec_def] using h 2)))
    (Submodule.smul_mem _ c₄ (by simpa [symBasisVec_def] using h 3)))
    (Submodule.smul_mem _ c₅ (by simpa [symBasisVec_def] using h 4))

private lemma mem_finSymSubmodule_iff (α β : ℝ) (V : PointVectorField) :
    V ∈ finSymSubmodule α β ↔
      ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, V = finSymComb α β c₁ c₂ c₃ c₄ c₅ := by
  constructor
  · intro hV
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hV
    · rintro _ ⟨i, rfl⟩; rw [symBasisVec_def]; fin_cases i
      · exact ⟨1, 0, 0, 0, 0, by ext <;> simp⟩
      · exact ⟨0, 1, 0, 0, 0, by ext <;> simp⟩
      · exact ⟨0, 0, 1, 0, 0, by ext <;> simp⟩
      · exact ⟨0, 0, 0, 1, 0, by ext <;> simp⟩
      · exact ⟨0, 0, 0, 0, 1, by ext <;> simp⟩
    · exact ⟨0, 0, 0, 0, 0, by ext <;> simp⟩
    · rintro _ _ _ _ ⟨c₁, c₂, c₃, c₄, c₅, rfl⟩ ⟨d₁, d₂, d₃, d₄, d₅, rfl⟩
      exact ⟨c₁ + d₁, c₂ + d₂, c₃ + d₃, c₄ + d₄, c₅ + d₅, by ext <;> simp <;> ring⟩
    · rintro r _ _ ⟨c₁, c₂, c₃, c₄, c₅, rfl⟩
      exact ⟨r * c₁, r * c₂, r * c₃, r * c₄, r * c₅, by ext <;> simp <;> ring⟩
  · rintro ⟨c₁, c₂, c₃, c₄, c₅, rfl⟩; exact finSymComb_mem_finSymSubmodule α β c₁ c₂ c₃ c₄ c₅

private lemma bracket_mem_finSymSubmodule {α β : ℝ} {V W : PointVectorField}
    (hV : V ∈ finSymSubmodule α β) (hW : W ∈ finSymSubmodule α β) :
    ⁅V, W⁆ ∈ finSymSubmodule α β := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, rfl⟩ := (mem_finSymSubmodule_iff α β V).mp hV
  obtain ⟨d₁, d₂, d₃, d₄, d₅, rfl⟩ := (mem_finSymSubmodule_iff α β W).mp hW
  rw [bracket_finSymComb]; exact finSymComb_mem_finSymSubmodule α β _ _ _ _ _

/-- The 5-dimensional finite symmetry Lie algebra $\mathfrak{g} = \langle \mathbf{X}_1, \dots,
\mathbf{X}_5 \rangle$ of the $(2 + 1)$-dimensional fractional heat equation (`RevisedNew.tex`,
Section 2, Table 1). -/
def FinSymmetryAlg (α β : ℝ) : Type := finSymSubmodule α β

namespace FinSymmetryAlg

instance (α β : ℝ) : AddCommGroup (FinSymmetryAlg α β) :=
  inferInstanceAs (AddCommGroup (finSymSubmodule α β))
instance (α β : ℝ) : Module ℝ (FinSymmetryAlg α β) :=
  inferInstanceAs (Module ℝ (finSymSubmodule α β))

/-- Underlying `PointVectorField` of an element of `FinSymmetryAlg α β`. -/
def toVectorField {α β : ℝ} (V : FinSymmetryAlg α β) : PointVectorField := V.1

@[ext] theorem ext {α β : ℝ} {V W : FinSymmetryAlg α β}
    (h : V.toVectorField = W.toVectorField) : V = W := Subtype.ext h

end FinSymmetryAlg

end Papers.arxiv_2204_08028

end

public section

namespace Papers.arxiv_2204_08028

namespace FinSymmetryAlg

/-- Lie bracket on `FinSymmetryAlg α β` induced by the point-vector-field Lie bracket. -/
noncomputable def bracket {α β : ℝ} (V W : FinSymmetryAlg α β) : FinSymmetryAlg α β :=
  ⟨⁅V.1, W.1⁆, bracket_mem_finSymSubmodule V.2 W.2⟩

/-- Embedding of an explicit 5-parameter combination $c_1 \mathbf{X}_1 + \dots + c_5 \mathbf{X}_5$
into `FinSymmetryAlg α β`. -/
def ofComb (α β c₁ c₂ c₃ c₄ c₅ : ℝ) : FinSymmetryAlg α β :=
  ⟨finSymComb α β c₁ c₂ c₃ c₄ c₅, finSymComb_mem_finSymSubmodule α β c₁ c₂ c₃ c₄ c₅⟩

noncomputable instance (α β : ℝ) : Bracket (FinSymmetryAlg α β) (FinSymmetryAlg α β) :=
  ⟨FinSymmetryAlg.bracket⟩

noncomputable instance (α β : ℝ) : LieRing (FinSymmetryAlg α β) where
  add_lie X Y Z := by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, ha⟩ := (mem_finSymSubmodule_iff α β X.1).mp X.2
    obtain ⟨b₁, b₂, b₃, b₄, b₅, hb⟩ := (mem_finSymSubmodule_iff α β Y.1).mp Y.2
    obtain ⟨c₁, c₂, c₃, c₄, c₅, hc⟩ := (mem_finSymSubmodule_iff α β Z.1).mp Z.2
    apply FinSymmetryAlg.ext; change ⁅X.1 + Y.1, Z.1⁆ = ⁅X.1, Z.1⁆ + ⁅Y.1, Z.1⁆
    rw [show X.1 + Y.1 = finSymComb α β (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (a₄ + b₄) (a₅ + b₅) by
        rw [ha, hb]; ext <;> simp <;> ring,
      ha, hb, hc, bracket_finSymComb, bracket_finSymComb, bracket_finSymComb]; ext <;> simp <;> ring
  lie_add X Y Z := by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, ha⟩ := (mem_finSymSubmodule_iff α β X.1).mp X.2
    obtain ⟨b₁, b₂, b₃, b₄, b₅, hb⟩ := (mem_finSymSubmodule_iff α β Y.1).mp Y.2
    obtain ⟨c₁, c₂, c₃, c₄, c₅, hc⟩ := (mem_finSymSubmodule_iff α β Z.1).mp Z.2
    apply FinSymmetryAlg.ext; change ⁅X.1, Y.1 + Z.1⁆ = ⁅X.1, Y.1⁆ + ⁅X.1, Z.1⁆
    rw [show Y.1 + Z.1 = finSymComb α β (b₁ + c₁) (b₂ + c₂) (b₃ + c₃) (b₄ + c₄) (b₅ + c₅) by
        rw [hb, hc]; ext <;> simp <;> ring,
      ha, hb, hc, bracket_finSymComb, bracket_finSymComb, bracket_finSymComb]; ext <;> simp <;> ring
  lie_self X := by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, ha⟩ := (mem_finSymSubmodule_iff α β X.1).mp X.2
    apply FinSymmetryAlg.ext; change ⁅X.1, X.1⁆ = 0; rw [ha, bracket_finSymComb]; ext <;> simp
  leibniz_lie X Y Z := by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, ha⟩ := (mem_finSymSubmodule_iff α β X.1).mp X.2
    obtain ⟨b₁, b₂, b₃, b₄, b₅, hb⟩ := (mem_finSymSubmodule_iff α β Y.1).mp Y.2
    obtain ⟨c₁, c₂, c₃, c₄, c₅, hc⟩ := (mem_finSymSubmodule_iff α β Z.1).mp Z.2
    apply FinSymmetryAlg.ext; change ⁅X.1, ⁅Y.1, Z.1⁆⁆ = ⁅⁅X.1, Y.1⁆, Z.1⁆ + ⁅Y.1, ⁅X.1, Z.1⁆⁆
    rw [ha, hb, hc, bracket_finSymComb, bracket_finSymComb, bracket_finSymComb,
      bracket_finSymComb, bracket_finSymComb, bracket_finSymComb]; ext <;> simp <;> ring

noncomputable instance (α β : ℝ) : LieAlgebra ℝ (FinSymmetryAlg α β) where
  lie_smul r X Y := by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, ha⟩ := (mem_finSymSubmodule_iff α β X.1).mp X.2
    obtain ⟨b₁, b₂, b₃, b₄, b₅, hb⟩ := (mem_finSymSubmodule_iff α β Y.1).mp Y.2
    apply FinSymmetryAlg.ext; change ⁅X.1, r • Y.1⁆ = r • ⁅X.1, Y.1⁆
    rw [show r • Y.1 = finSymComb α β (r * b₁) (r * b₂) (r * b₃) (r * b₄) (r * b₅) by
        rw [hb]; ext <;> simp <;> ring,
      ha, hb, bracket_finSymComb, bracket_finSymComb]; ext <;> simp <;> ring

/-- Canonical embedding of `symGen4` ($\mathbf{X}_4 = u \partial_u$) into `FinSymmetryAlg α β`. -/
def gen4 (α β : ℝ) : FinSymmetryAlg α β :=
  ⟨symGen4, Submodule.subset_span ⟨3, by simp [symBasisVec_def]⟩⟩

end FinSymmetryAlg

/-- Explicit `ℝ`-Lie algebra equivalence between `FinSymmetryAlg α β` and
`LieAlgebra.DiagonalWeight ℝ ![α, β, β, 0]` for nonzero temporal order $\alpha \neq 0$. -/
noncomputable def finSymmetryAlgLieEquiv {α β : ℝ} (hα : α ≠ 0) :
    FinSymmetryAlg α β ≃ₗ⁅ℝ⁆ LieAlgebra.DiagonalWeight ℝ (![α, β, β, 0] : Fin 4 → ℝ) where
  toFun V :=
    { ab := ![V.1.T (0, 0, 0, 0), V.1.X (0, 0, 0, 0), V.1.Y (0, 0, 0, 0), V.1.U (0, 0, 0, 1)]
      scale := (V.1.T (1, 0, 0, 0) - V.1.T (0, 0, 0, 0)) / α }
  invFun x := FinSymmetryAlg.ofComb α β (x.ab 0) (x.ab 1) (x.ab 2) (x.ab 3) x.scale
  left_inv V := by
    obtain ⟨c₁, c₂, c₃, c₄, c₅, hV⟩ := (mem_finSymSubmodule_iff α β V.1).mp V.2
    apply FinSymmetryAlg.ext
    change finSymComb α β (V.1.T (0, 0, 0, 0)) (V.1.X (0, 0, 0, 0)) (V.1.Y (0, 0, 0, 0))
      (V.1.U (0, 0, 0, 1)) ((V.1.T (1, 0, 0, 0) - V.1.T (0, 0, 0, 0)) / α) = V.1
    rw [hV]; simp [mul_div_cancel_right₀ _ hα]
  right_inv x := by
    ext i
    · fin_cases i <;> simp [FinSymmetryAlg.ofComb]
    · simp [FinSymmetryAlg.ofComb, mul_div_cancel_right₀ _ hα]
  map_add' V W := by
    have hadd : (V + W).1 = V.1 + W.1 := rfl
    ext i
    · fin_cases i <;> simp [hadd]
    · simp only [LieAlgebra.DiagonalWeight.add_scale, hadd, PointVectorField.add_T,
      Pi.add_apply]; ring
  map_smul' r V := by
    have hsmul : (r • V).1 = r • V.1 := rfl
    ext i
    · fin_cases i <;> simp [hsmul, smul_eq_mul]
    · simp only [LieAlgebra.DiagonalWeight.smul_scale, hsmul, PointVectorField.smul_T,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  map_lie' {V W} := by
    obtain ⟨c₁, c₂, c₃, c₄, c₅, hV⟩ := (mem_finSymSubmodule_iff α β V.1).mp V.2
    obtain ⟨d₁, d₂, d₃, d₄, d₅, hW⟩ := (mem_finSymSubmodule_iff α β W.1).mp W.2
    have hVW : ⁅V, W⁆.1 = ⁅V.1, W.1⁆ := rfl
    ext i
    · fin_cases i <;> simp [hVW, hV, hW, bracket_finSymComb, mul_div_cancel_right₀ _ hα]
    · simp [hVW, hV, hW, bracket_finSymComb]

/-- The finite-dimensional symmetry algebra `FinSymmetryAlg α β` has dimension `5` over `ℝ`
whenever $\alpha \neq 0$. -/
theorem finrank_finSymmetryAlg {α β : ℝ} (hα : α ≠ 0) :
    Module.finrank ℝ (FinSymmetryAlg α β) = 5 := by
  rw [(finSymmetryAlgLieEquiv hα).toLinearEquiv.finrank_eq,
    LieAlgebra.DiagonalWeight.finrank_diagonalWeight]

/-- The symmetry algebra `FinSymmetryAlg α β` is solvable of derived length at most `2`
(`LieAlgebra.derivedSeries ℝ (FinSymmetryAlg α β) 2 = ⊥`). -/
theorem derivedSeries_two_finSymmetryAlg {α β : ℝ} (hα : α ≠ 0) :
    LieAlgebra.derivedSeries ℝ (FinSymmetryAlg α β) 2 = ⊥ := by
  let e := finSymmetryAlgLieEquiv (β := β) hα
  have hmap : (LieAlgebra.derivedSeries ℝ (FinSymmetryAlg α β) 2).map
        (e : FinSymmetryAlg α β →ₗ⁅ℝ⁆ _) =
      LieAlgebra.derivedSeries ℝ (LieAlgebra.DiagonalWeight ℝ (![α, β, β, 0] : Fin 4 → ℝ)) 2 :=
    LieIdeal.derivedSeries_map_eq 2 e.surjective
  rw [LieAlgebra.DiagonalWeight.derivedSeries_two_eq_bot, LieIdeal.map_eq_bot_iff] at hmap
  rw [eq_bot_iff]; intro x hx; rw [LieSubmodule.mem_bot]
  exact e.injective ((LieHom.mem_ker.mp (hmap hx)).trans (map_zero e).symm)

/-- For $\alpha > 0$, `FinSymmetryAlg α β` is non-abelian. -/
theorem not_isLieAbelian_finSymmetryAlg {α β : ℝ} (hα : 0 < α) :
    ¬ IsLieAbelian (FinSymmetryAlg α β) := by
  intro hab
  let x1 : FinSymmetryAlg α β := ⟨symGen1, Submodule.subset_span ⟨0, by simp [symBasisVec_def]⟩⟩
  let x5 : FinSymmetryAlg α β := ⟨symGen5 α β, Submodule.subset_span ⟨4, by simp [symBasisVec_def]⟩⟩
  have hT := congrArg (fun V : FinSymmetryAlg α β ↦ V.1.T (0, 0, 0, 0)) (trivial_lie_zero _ _ x1 x5)
  change ⁅symGen1, symGen5 α β⁆.T (0, 0, 0, 0) = 0 at hT
  rw [bracket_symGen1_symGen5] at hT; simp [hα.ne'] at hT

/-- For $\alpha > 0$, `FinSymmetryAlg α β` is not nilpotent. -/
theorem not_isNilpotent_finSymmetryAlg {α β : ℝ} (hα : 0 < α) :
    ¬ LieRing.IsNilpotent (FinSymmetryAlg α β) := by
  intro hnil
  have hnil' : LieRing.IsNilpotent (LieAlgebra.DiagonalWeight ℝ (![α, β, β, 0] : Fin 4 → ℝ)) :=
    (finSymmetryAlgLieEquiv (β := β) hα.ne').surjective.lieAlgebra_isNilpotent
  exact LieAlgebra.DiagonalWeight.not_isNilpotent_of_ne_zero ⟨0, by simp [hα.ne']⟩ hnil'

/-- For $\alpha > 0, \beta > 0$, the center of `FinSymmetryAlg α β` is the 1-dimensional subspace
$\mathbb{R} \mathbf{X}_4$ spanned by `FinSymmetryAlg.gen4 α β`. -/
theorem center_finSymmetryAlg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (LieAlgebra.center ℝ (FinSymmetryAlg α β) : Submodule ℝ (FinSymmetryAlg α β)) =
      Submodule.span ℝ {FinSymmetryAlg.gen4 α β} := by
  let e := finSymmetryAlgLieEquiv (β := β) hα.ne'
  ext V
  change V ∈ LieAlgebra.center ℝ (FinSymmetryAlg α β) ↔
    V ∈ Submodule.span ℝ {FinSymmetryAlg.gen4 α β}
  rw [LieModule.mem_maxTrivSubmodule, Submodule.mem_span_singleton]
  constructor
  · intro hV
    have heV :
        e V ∈ LieAlgebra.center ℝ (LieAlgebra.DiagonalWeight ℝ (![α, β, β, 0] : Fin 4 → ℝ)) := by
      rw [LieModule.mem_maxTrivSubmodule]; intro y
      have h1 := congrArg e (hV (e.symm y))
      rwa [LieEquiv.map_lie, map_zero, e.apply_symm_apply] at h1
    obtain ⟨hscale, hab⟩ :=
      (LieAlgebra.DiagonalWeight.mem_center_iff_of_exists_ne_zero ⟨0, by simp [hα.ne']⟩ (e V)).mp
        heV
    have hgen4 : (FinSymmetryAlg.gen4 α β).1 = symGen4 := rfl
    refine ⟨(e V).ab 3, e.injective ?_⟩
    ext i
    · fin_cases i
      · change (e V).ab 3 * (FinSymmetryAlg.gen4 α β).1.T (0, 0, 0, 0) = (e V).ab 0
        simp [hgen4, hab 0 (by simp [hα.ne'])]
      · change (e V).ab 3 * (FinSymmetryAlg.gen4 α β).1.X (0, 0, 0, 0) = (e V).ab 1
        simp [hgen4, hab 1 (by simp [hβ.ne'])]
      · change (e V).ab 3 * (FinSymmetryAlg.gen4 α β).1.Y (0, 0, 0, 0) = (e V).ab 2
        simp [hgen4, hab 2 (by simp [hβ.ne'])]
      · change (e V).ab 3 * (FinSymmetryAlg.gen4 α β).1.U (0, 0, 0, 1) = (e V).ab 3
        simp [hgen4]
    · change (((e V).ab 3 * (FinSymmetryAlg.gen4 α β).1.T (1, 0, 0, 0) -
          (e V).ab 3 * (FinSymmetryAlg.gen4 α β).1.T (0, 0, 0, 0)) / α) = (e V).scale
      simp [hgen4, hscale]
  · rintro ⟨c, rfl⟩ W
    obtain ⟨d₁, d₂, d₃, d₄, d₅, hW⟩ := (mem_finSymSubmodule_iff α β W.1).mp W.2
    apply FinSymmetryAlg.ext; change ⁅W.1, (c • FinSymmetryAlg.gen4 α β).1⁆ = 0
    have hgen : (c • FinSymmetryAlg.gen4 α β).1 = finSymComb α β 0 0 0 c 0 := by
      ext <;> simp [show (c • FinSymmetryAlg.gen4 α β).1 = c • symGen4 from rfl]
    rw [hW, hgen, bracket_finSymComb]; ext <;> simp

end Papers.arxiv_2204_08028

end
