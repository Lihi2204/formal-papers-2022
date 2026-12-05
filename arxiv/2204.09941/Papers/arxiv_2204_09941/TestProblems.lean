module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotada Okawa, Kotaro Fujisawa, Yu
   Yamamoto, Nobutoshi Yasutake, Misa Ogata, Shoichi Yamada, "Singularity-Avoiding
   Multi-Dimensional Root-Finder", arXiv:2204.09941v1, https://arxiv.org/abs/2204.09941. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Dimensional Nonlinear Benchmark Test Problems

Formalizes the seven two-dimensional nonlinear benchmark problems $\bm{F}(x, y) = \bm{0}$ on
`EuclideanSpace ℝ (Fin 2)`, their exact Fréchet derivatives via `Matrix.toEuclideanLin`,
determinants and singular Jacobian loci, exact or IVT-witnessed roots, and benchmark initial
guesses from Okawa et al., *Singularity-Avoiding Multi-Dimensional Root-Finder*
(`arXiv:2204.09941v1`, compiled source `draft_W4SV_v5.tex`):

1. **Rosenbrock** (`\label{eq:rosenbrock}`): globally nonsingular Jacobian ($\det J = 10$), unique
   root $(1, 1)^T$.
2. **Freudenstein & Roth** (`\label{eq:freudenstein}`): unique real root $(5, 4)^T$, quadratic
   determinant in $y$.
3. **Powell's badly scaled** (`\label{eq:powell}`): symmetric $x \leftrightarrow y$ problem with
   singular Jacobian locus $x = y$ (including initial guess $(1, 1)^T$, versus nonsingular
   $(0, 1)^T$) and IVT root existence.
4. **Brown's badly scaled** (`\label{eq:brown}`): exact rational root $(10^6, 2 \times 10^{-6})^T$
   and symmetric Jacobian.
5. **Beale's problem** (`\label{eq:beale}`): unique root $(3, 1/2)^T$ and singular Jacobian locus
   $x = 0 \lor y = 1$ containing both initial guesses $(1, 1)^T$ and $(0, 2)^T$.
6. **Hueso & Monteiro** (`\label{eq:hueso}`): singular-root problem at $(1, 2)^T$ and $(2, 2)^T$
   (plus cosine-zero roots along $x = 1$), Fréchet derivative for $y \neq 0$, and nonsingular
   initial guess $(1.5, 2.5)^T$.
7. **Fujisawa's problem** (`\label{eq:fujisawa}`): singular Jacobian locus
   $x = 0 \lor x = \pm\sqrt{2}\,y$ containing both initial guesses $(0, 1)^T$ and $(0, -1)^T$, and
   IVT existence of symmetric nonsingular roots $(\pm r, r^{-2})^T$ with $r \in (1/2, 1)$.

## Main declarations

- Rosenbrock: `rosenbrockF`, `rosenbrockJ`, `rosenbrockInitEq`, `rosenbrockInitTable`,
  `rosenbrockF_root`, `rosenbrockF_eq_zero_iff`, `hasFDerivAt_rosenbrockF`, `det_rosenbrockJ`,
  `det_rosenbrockJ_ne_zero`.
- Freudenstein & Roth: `freudensteinF`, `freudensteinJ`, `freudensteinInit`,
  `freudensteinF_root`, `freudensteinF_eq_zero_iff`, `hasFDerivAt_freudensteinF`,
  `det_freudensteinJ`, `det_freudensteinJ_root`, `det_freudensteinJ_init`.
- Powell: `powellF`, `powellJ`, `powellInit1`, `powellInit2`, `powellF_symm`,
  `hasFDerivAt_powellF`, `det_powellJ`, `det_powellJ_eq_zero_of_eq`, `det_powellJ_init1`,
  `det_powellJ_init1_ne_zero`, `det_powellJ_init_sing`, `det_powellJ_init2`,
  `exists_powellF_root`, `exists_powellF_root_symm`.
- Brown: `brownF`, `brownJ`, `brownInit`, `brownF_root`, `hasFDerivAt_brownF`, `det_brownJ`,
  `det_brownJ_init`, `det_brownJ_root_ne_zero`.
- Beale: `bealeF`, `bealeJ`, `bealeInit1`, `bealeInit2`, `bealeF_root`, `bealeF_eq_zero_iff`,
  `hasFDerivAt_bealeF`, `det_bealeJ`, `det_bealeJ_eq_zero_iff`, `det_bealeJ_init1`,
  `det_bealeJ_init2`, `det_bealeJ_root`.
- Hueso & Monteiro: `huesoMonteiroF`, `huesoMonteiroJ`, `huesoMonteiroInit`,
  `huesoMonteiroF_eq_zero_iff`, `huesoMonteiroF_root_one_two`, `huesoMonteiroF_root_diag_two`,
  `huesoMonteiroF_root_x_one_y_two`, `huesoMonteiroF_root_cos_zero`, `hasFDerivAt_huesoMonteiroF`,
  `det_huesoMonteiroJ`, `det_huesoMonteiroJ_eq_zero_of_fst_eq_one`,
  `det_huesoMonteiroJ_eq_zero_of_snd_eq_two`, `det_huesoMonteiroJ_eq_zero_at_root`,
  `det_huesoMonteiroJ_eq_zero_at_diag_two`, `det_huesoMonteiroJ_init_ne_zero`.
- Fujisawa: `fujisawaF`, `fujisawaJ`, `fujisawaInit1`, `fujisawaInit2`, `fujisawaF_symm`,
  `hasFDerivAt_fujisawaF`, `det_fujisawaJ`, `det_fujisawaJ_eq_zero_iff`,
  `det_fujisawaJ_eq_zero_iff_sq`, `det_fujisawaJ_init1`, `det_fujisawaJ_init2`,
  `exists_fujisawaF_root`, `exists_fujisawaF_root_symm`.

## Source correspondence

- `draft_W4SV_v5.tex`, Appendix A (`\label{sec:problem}`):
  - Eq. (A.1) (`\label{eq:rosenbrock}`): `rosenbrockF`, `rosenbrockInitEq`.
  - Eq. (A.2) (`\label{eq:freudenstein}`): `freudensteinF`, `freudensteinInit`.
  - Eq. (A.3) (`\label{eq:powell}`): `powellF`, `powellInit1`, `powellInit2`.
  - Eq. (A.4) (`\label{eq:brown}`): `brownF`, `brownInit`.
  - Eq. (A.5) (`\label{eq:beale}`): `bealeF`, `bealeInit1`, `bealeInit2`.
  - Eq. (A.6) (`\label{eq:hueso}`): `huesoMonteiroF`, `huesoMonteiroInit`.
  - Eq. (A.7) (`\label{eq:fujisawa}`): `fujisawaF`, `fujisawaInit1`, `fujisawaInit2`.
- `draft_W4SV_v5.tex`, Section 3 (`\label{sec:results}`), Tables 1–2 (`\label{table:tests_old}`,
  `\label{table:tests_new}`), and Subsections 3.1–3.3:
  - Table 1–2 initial guesses: `rosenbrockInitTable`, `freudensteinInit`, `powellInit1`,
    `powellInit2`, `brownInit`, `bealeInit1`, `bealeInit2`, `huesoMonteiroInit`, `fujisawaInit1`,
    `fujisawaInit2`.
  - Sec. 3.1 (Powell's function): `powellJ`, `det_powellJ`, `det_powellJ_eq_zero_of_eq`,
    `det_powellJ_init_sing`, `powellF_symm`.
  - Sec. 3.2 (Beale's function): `bealeJ`, `det_bealeJ`, `det_bealeJ_eq_zero_iff`,
    `det_bealeJ_init1`, `det_bealeJ_init2`.
  - Sec. 3.3 (Fujisawa's function): `fujisawaJ`, `det_fujisawaJ`, `det_fujisawaJ_eq_zero_iff`,
    `det_fujisawaJ_init1`, `det_fujisawaJ_init2`.

## Formalization notes

None. Note that for Rosenbrock's problem, Appendix A Eq. (A.1) (`\label{eq:rosenbrock}`) writes the
initial guess
$(1.2, 1)^T$ (`rosenbrockInitEq`) whereas Tables 1 and 2 use $(-1.2, 1)^T$ (`rosenbrockInitTable`);
both are provided explicitly.
-/

public section

namespace Papers.arxiv_2204_09941

open Set
open scoped Matrix

/-! ### Private Coordinate and Derivative Helpers -/

private lemma toLp_fin2_eq_zero_iff (a b : ℝ) :
    WithLp.toLp 2 ![a, b] = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h,
      by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h⟩
  · rintro ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl

private lemma fin2_eq_toLp_iff (v : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    v = WithLp.toLp 2 ![a, b] ↔ v 0 = a ∧ v 1 = b := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

private def coordProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

@[simp] private lemma coordProj_apply (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    coordProj i w = w i := rfl

private lemma hasFDerivAt_coord0 (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (coordProj 0) v :=
  (coordProj 0).hasFDerivAt

private lemma hasFDerivAt_coord1 (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (coordProj 1) v :=
  (coordProj 1).hasFDerivAt

private lemma hasFDerivAt_fin2 {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f'₀ f'₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hf₀ : HasFDerivAt f₀ f'₀ v) (hf₁ : HasFDerivAt f₁ f'₁ v)
    (h₀ : ∀ w : EuclideanSpace ℝ (Fin 2), f'₀ w = M 0 0 * w 0 + M 0 1 * w 1)
    (h₁ : ∀ w : EuclideanSpace ℝ (Fin 2), f'₁ w = M 1 0 * w 0 + M 1 1 * w 1) :
    HasFDerivAt (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x])
      M.toEuclideanLin.toContinuousLinearMap v := by
  have hpi : HasFDerivAt (fun x ↦ ![f₀ x, f₁ x])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then f'₀ else f'₁) v := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · simpa using hf₀
    · simpa using hf₁
  refine ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 ![f₀ v, f₁ v]).comp v hpi).congr_fderiv ?_
  ext w i; fin_cases i
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h₀ w]
  · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h₁ w]

/-! ### 1. Rosenbrock's Problem -/

section Rosenbrock

/-- Rosenbrock benchmark residual `(10 (y - x^2), 1 - x)^T`. -/
@[expose] def rosenbrockF (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![10 * (v 1 - v 0 ^ 2), 1 - v 0]

lemma rosenbrockF_def :
    rosenbrockF = fun v ↦ WithLp.toLp 2 ![10 * (v 1 - v 0 ^ 2), 1 - v 0] := rfl

@[simp, grind =] lemma rosenbrockF_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    rosenbrockF v 0 = 10 * (v 1 - v 0 ^ 2) := rfl

@[simp, grind =] lemma rosenbrockF_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    rosenbrockF v 1 = 1 - v 0 := rfl

/-- Jacobian matrix of Rosenbrock's system at `v`. -/
@[expose] def rosenbrockJ (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -20 * v 0 | 0, 1 => 10 | 1, 0 => -1 | 1, 1 => 0

lemma rosenbrockJ_def :
    rosenbrockJ = fun v ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -20 * v 0 | 0, 1 => 10 | 1, 0 => -1 | 1, 1 => 0 := rfl

@[simp, grind =] lemma rosenbrockJ_apply (v : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    rosenbrockJ v i j = match i, j with
      | 0, 0 => -20 * v 0 | 0, 1 => 10 | 1, 0 => -1 | 1, 1 => 0 := rfl

/-- Initial guess `(1.2, 1)^T` stated in the appendix problem list for Rosenbrock's system. -/
@[expose] def rosenbrockInitEq : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1.2, 1]

/-- Initial guess `(-1.2, 1)^T` used in the numerical tables for Rosenbrock's system. -/
@[expose] def rosenbrockInitTable : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1.2, 1]

/-- `(1, 1)^T` is a root of Rosenbrock's system. -/
theorem rosenbrockF_root : rosenbrockF (WithLp.toLp 2 ![1, 1]) = 0 := by
  rw [rosenbrockF_def, toLp_fin2_eq_zero_iff]; norm_num

/-- `(1, 1)^T` is the unique root of Rosenbrock's system. -/
theorem rosenbrockF_eq_zero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    rosenbrockF v = 0 ↔ v = WithLp.toLp 2 ![1, 1] := by
  rw [rosenbrockF_def, toLp_fin2_eq_zero_iff, fin2_eq_toLp_iff]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨h0, h1⟩; rw [h0, h1]; norm_num

/-- Fréchet derivative of `rosenbrockF` at `v` equals `(rosenbrockJ v).toEuclideanLin`. -/
theorem hasFDerivAt_rosenbrockF (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt rosenbrockF (rosenbrockJ v).toEuclideanLin.toContinuousLinearMap v := by
  have hx := hasFDerivAt_coord0 v
  have hy := hasFDerivAt_coord1 v
  refine hasFDerivAt_fin2 ((hy.sub (hx.pow 2)).const_mul 10)
    ((hasFDerivAt_const (1 : ℝ) v).sub hx) (fun w ↦ ?_) (fun w ↦ ?_)
  · simp; ring
  · simp

/-- The Jacobian determinant of Rosenbrock's system is identically `10`. -/
theorem det_rosenbrockJ (v : EuclideanSpace ℝ (Fin 2)) : (rosenbrockJ v).det = 10 := by
  rw [Matrix.det_fin_two]; simp

/-- Rosenbrock's Jacobian is nonsingular everywhere. -/
theorem det_rosenbrockJ_ne_zero (v : EuclideanSpace ℝ (Fin 2)) : (rosenbrockJ v).det ≠ 0 := by
  rw [det_rosenbrockJ]; norm_num

end Rosenbrock

/-! ### 2. Freudenstein & Roth's Problem -/

section Freudenstein

/-- Freudenstein & Roth benchmark residual
`(-13 + x + ((5 - y) y - 2) y, -29 + x + ((y + 1) y - 14) y)^T`. -/
@[expose] def freudensteinF (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-13 + v 0 + ((5 - v 1) * v 1 - 2) * v 1,
      -29 + v 0 + ((v 1 + 1) * v 1 - 14) * v 1]

lemma freudensteinF_def :
    freudensteinF = fun v ↦ WithLp.toLp 2
      ![-13 + v 0 + ((5 - v 1) * v 1 - 2) * v 1,
        -29 + v 0 + ((v 1 + 1) * v 1 - 14) * v 1] := rfl

@[simp, grind =] lemma freudensteinF_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    freudensteinF v 0 = -13 + v 0 + ((5 - v 1) * v 1 - 2) * v 1 := rfl

@[simp, grind =] lemma freudensteinF_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    freudensteinF v 1 = -29 + v 0 + ((v 1 + 1) * v 1 - 14) * v 1 := rfl

/-- Jacobian matrix of Freudenstein & Roth's system at `v`. -/
@[expose] def freudensteinJ (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -3 * v 1 ^ 2 + 10 * v 1 - 2
    | 1, 0 => 1 | 1, 1 => 3 * v 1 ^ 2 + 2 * v 1 - 14

lemma freudensteinJ_def :
    freudensteinJ = fun v ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => -3 * v 1 ^ 2 + 10 * v 1 - 2
      | 1, 0 => 1 | 1, 1 => 3 * v 1 ^ 2 + 2 * v 1 - 14 := rfl

@[simp, grind =] lemma freudensteinJ_apply (v : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    freudensteinJ v i j = match i, j with
      | 0, 0 => 1 | 0, 1 => -3 * v 1 ^ 2 + 10 * v 1 - 2
      | 1, 0 => 1 | 1, 1 => 3 * v 1 ^ 2 + 2 * v 1 - 14 := rfl

/-- Standard benchmark initial guess `(6, 3)^T` for Freudenstein & Roth's problem. -/
@[expose] def freudensteinInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 3]

/-- `(5, 4)^T` is a root of Freudenstein & Roth's system. -/
theorem freudensteinF_root : freudensteinF (WithLp.toLp 2 ![5, 4]) = 0 := by
  rw [freudensteinF_def, toLp_fin2_eq_zero_iff]; norm_num

/-- `(5, 4)^T` is the unique real root of Freudenstein & Roth's system. -/
theorem freudensteinF_eq_zero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    freudensteinF v = 0 ↔ v = WithLp.toLp 2 ![5, 4] := by
  rw [freudensteinF_def, toLp_fin2_eq_zero_iff, fin2_eq_toLp_iff]
  constructor
  · rintro ⟨h0, h1⟩
    have hdiff : 2 * (v 1 - 4) * ((v 1 + 1) ^ 2 + 1) = 0 := by linarith
    have hpos : (v 1 + 1) ^ 2 + 1 > 0 := by positivity
    have hy : v 1 = 4 := by rcases mul_eq_zero.mp hdiff with h | h <;> linarith
    exact ⟨by rw [hy] at h0; linarith, hy⟩
  · rintro ⟨h0, h1⟩; rw [h0, h1]; norm_num

/-- Fréchet derivative of `freudensteinF` at `v` equals `(freudensteinJ v).toEuclideanLin`. -/
theorem hasFDerivAt_freudensteinF (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt freudensteinF (freudensteinJ v).toEuclideanLin.toContinuousLinearMap v := by
  have hx := hasFDerivAt_coord0 v
  have hy := hasFDerivAt_coord1 v
  have hf0 := ((hasFDerivAt_const (-13 : ℝ) v).add hx).add
    ((((((hasFDerivAt_const (5 : ℝ) v).sub hy).mul hy).sub (hasFDerivAt_const (2 : ℝ) v))).mul hy)
  have hf1 := ((hasFDerivAt_const (-29 : ℝ) v).add hx).add
    ((((hy.add (hasFDerivAt_const (1 : ℝ) v)).mul hy).sub
      (hasFDerivAt_const (14 : ℝ) v)).mul hy)
  refine hasFDerivAt_fin2 hf0 hf1 ?_ ?_ <;> intro w <;> simp <;> ring

/-- Exact Jacobian determinant `6 y^2 - 8 y - 12` for Freudenstein & Roth's system. -/
theorem det_freudensteinJ (v : EuclideanSpace ℝ (Fin 2)) :
    (freudensteinJ v).det = 6 * v 1 ^ 2 - 8 * v 1 - 12 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Freudenstein & Roth's Jacobian is nonsingular with determinant `52` at `(5, 4)^T`. -/
theorem det_freudensteinJ_root : (freudensteinJ (WithLp.toLp 2 ![5, 4])).det = 52 := by
  rw [det_freudensteinJ]; norm_num

/-- Freudenstein & Roth's Jacobian is nonsingular with determinant `18` at `(6, 3)^T`. -/
theorem det_freudensteinJ_init : (freudensteinJ freudensteinInit).det = 18 := by
  rw [det_freudensteinJ]; simp [freudensteinInit]; norm_num

end Freudenstein

/-! ### 3. Powell's Badly Scaled Problem -/

section Powell

/-- Powell's badly scaled residual `(10^4 x y - 1, \exp(-x) + \exp(-y) - 1.0001)^T`. -/
@[expose] noncomputable def powellF (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![10 ^ 4 * (v 0 * v 1) - 1, Real.exp (-v 0) + Real.exp (-v 1) - 1.0001]

lemma powellF_def :
    powellF = fun v ↦ WithLp.toLp 2
      ![10 ^ 4 * (v 0 * v 1) - 1, Real.exp (-v 0) + Real.exp (-v 1) - 1.0001] := rfl

@[simp, grind =] lemma powellF_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    powellF v 0 = 10 ^ 4 * (v 0 * v 1) - 1 := rfl

@[simp, grind =] lemma powellF_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    powellF v 1 = Real.exp (-v 0) + Real.exp (-v 1) - 1.0001 := rfl

/-- Jacobian matrix of Powell's badly scaled problem at `v`. -/
@[expose] noncomputable def powellJ (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 10 ^ 4 * v 1 | 0, 1 => 10 ^ 4 * v 0
    | 1, 0 => -Real.exp (-v 0) | 1, 1 => -Real.exp (-v 1)

lemma powellJ_def :
    powellJ = fun v ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 10 ^ 4 * v 1 | 0, 1 => 10 ^ 4 * v 0
      | 1, 0 => -Real.exp (-v 0) | 1, 1 => -Real.exp (-v 1) := rfl

@[simp, grind =] lemma powellJ_apply (v : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    powellJ v i j = match i, j with
      | 0, 0 => 10 ^ 4 * v 1 | 0, 1 => 10 ^ 4 * v 0
      | 1, 0 => -Real.exp (-v 0) | 1, 1 => -Real.exp (-v 1) := rfl

/-- Nonsingular initial guess `(0, 1)^T` for Powell's badly scaled problem. -/
@[expose] def powellInit1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Singular initial guess `(1, 1)^T` for Powell's badly scaled problem. -/
@[expose] def powellInit2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- Powell's residual is symmetric under swapping `x` and `y`. -/
theorem powellF_symm (x y : ℝ) :
    powellF (WithLp.toLp 2 ![y, x]) = powellF (WithLp.toLp 2 ![x, y]) := by
  ext i; fin_cases i
  · simp [mul_comm]
  · simp [add_comm]

/-- Fréchet derivative of `powellF` at `v` equals `(powellJ v).toEuclideanLin`. -/
theorem hasFDerivAt_powellF (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt powellF (powellJ v).toEuclideanLin.toContinuousLinearMap v := by
  have hx := hasFDerivAt_coord0 v
  have hy := hasFDerivAt_coord1 v
  have hf0 := ((hx.mul hy).const_mul ((10 : ℝ) ^ 4)).sub (hasFDerivAt_const (1 : ℝ) v)
  have hf1 := ((hx.neg.exp).add (hy.neg.exp)).sub (hasFDerivAt_const (1.0001 : ℝ) v)
  refine hasFDerivAt_fin2 hf0 hf1 (fun w ↦ ?_) (fun w ↦ ?_)
  · simp; ring
  · simp

/-- Exact Jacobian determinant `10^4 (x \exp(-x) - y \exp(-y))` for Powell's problem. -/
theorem det_powellJ (v : EuclideanSpace ℝ (Fin 2)) :
    (powellJ v).det = 10 ^ 4 * (v 0 * Real.exp (-v 0) - v 1 * Real.exp (-v 1)) := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Powell's Jacobian is singular whenever `x = y`. -/
theorem det_powellJ_eq_zero_of_eq {v : EuclideanSpace ℝ (Fin 2)} (h : v 0 = v 1) :
    (powellJ v).det = 0 := by rw [det_powellJ, h, sub_self, mul_zero]

/-- At `powellInit1 = (0, 1)^T`, Powell's Jacobian determinant equals `-10^4 \exp(-1)`. -/
theorem det_powellJ_init1 : (powellJ powellInit1).det = -10 ^ 4 * Real.exp (-1) := by
  rw [det_powellJ]; simp [powellInit1]

/-- Powell's Jacobian is nonsingular at `(0, 1)^T`. -/
theorem det_powellJ_init1_ne_zero : (powellJ powellInit1).det ≠ 0 := by
  rw [det_powellJ_init1]; exact mul_ne_zero (by norm_num) (Real.exp_pos _).ne'

/-- Powell's Jacobian is singular at `(1, 1)^T`. -/
theorem det_powellJ_init_sing : (powellJ (WithLp.toLp 2 ![1, 1])).det = 0 :=
  det_powellJ_eq_zero_of_eq rfl

/-- Powell's Jacobian is singular at `powellInit2 = (1, 1)^T`. -/
theorem det_powellJ_init2 : (powellJ powellInit2).det = 0 := det_powellJ_init_sing

/-- Existence of a pair of distinct symmetric roots `v` and `(v 1, v 0)^T` for Powell's badly
scaled problem, with `0 < v 0 < 1 < v 1`, proved via the Intermediate Value Theorem on
`[1 / 200000, 1 / 10000]`. -/
theorem exists_powellF_root_symm :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      0 < v 0 ∧ v 0 < v 1 ∧ powellF v = 0 ∧ powellF (WithLp.toLp 2 ![v 1, v 0]) = 0 := by
  let a : ℝ := 1 / 200000
  let b : ℝ := 1 / 10000
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x) + Real.exp (-(10000 * x)⁻¹) - 1.0001
  have hab : a ≤ b := by norm_num [a, b]
  have hcont : ContinuousOn g (Icc a b) := by
    refine ((Real.continuous_exp.comp continuous_neg).continuousOn.add ?_).sub
      continuousOn_const
    refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg ?_)
    refine ContinuousOn.inv₀ ((continuous_const.mul continuous_id).continuousOn) fun x hx ↦ ?_
    have ha : (0 : ℝ) < a := by norm_num [a]
    linarith [hx.1]
  have hga : g a < 0 := by
    have h1 : Real.exp (-a) < 1 := by rw [← Real.exp_zero, Real.exp_lt_exp]; norm_num [a]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    have h2 : Real.exp (-20) < (1 / 2 : ℝ) ^ 20 := by
      rw [show (-20 : ℝ) = (20 : ℕ) * (-1) by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ hinv (Real.exp_pos _).le (by norm_num)
    have harg : -(10000 * a)⁻¹ = -20 := by norm_num [a]
    dsimp only [g]; rw [harg]; norm_num at h2; linarith
  have hgb : 0 < g b := by
    have h1 : 1 - b ≤ Real.exp (-b) := by linarith [Real.add_one_le_exp (-b)]
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      rw [show (-1 : ℝ) = (2 : ℕ) * (-(1 / 2)) by norm_num, Real.exp_nat_mul]; nlinarith
    have harg : -(10000 * b)⁻¹ = -1 := by norm_num [b]
    dsimp only [g]; rw [harg]; norm_num [b] at h1; linarith
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc hab hcont ⟨hga.le, hgb.le⟩
  have hra : (1 / 200000 : ℝ) ≤ r := hr.1
  have hrb : r ≤ 1 / 10000 := hr.2
  have hr_pos : 0 < r := by linarith
  let y : ℝ := (10000 * r)⁻¹
  have hry : r < y := by
    have hy1 : (1 : ℝ) ≤ y := by dsimp only [y]; rw [one_le_inv₀ (by positivity)]; linarith
    linarith
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, y]
  have hroot : powellF v = 0 := by
    rw [powellF_def, toLp_fin2_eq_zero_iff]
    refine ⟨?_, by simpa [v, y, g] using hgr⟩
    have hne : (10000 * r) ≠ 0 := by positivity
    calc (10 : ℝ) ^ 4 * (v 0 * v 1) - 1 = (10000 * r) * (10000 * r)⁻¹ - 1 := by simp [v, y]; ring
      _ = 0 := by rw [mul_inv_cancel₀ hne, sub_self]
  exact ⟨v, hr_pos, hry, hroot, by simpa [v] using (powellF_symm r y).trans hroot⟩

/-- Existence of a root for Powell's badly scaled problem. -/
theorem exists_powellF_root : ∃ v : EuclideanSpace ℝ (Fin 2), powellF v = 0 :=
  let ⟨v, _, _, hv, _⟩ := exists_powellF_root_symm; ⟨v, hv⟩

end Powell

/-! ### 4. Brown's Badly Scaled Problem -/

section Brown

/-- Brown's badly scaled residual `(x y^2 - 2 y + x - 10^6, x^2 y - 2 x + y - 2 \cdot 10^{-6})^T`.
-/
@[expose] noncomputable def brownF (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![v 0 * v 1 ^ 2 - 2 * v 1 + v 0 - 10 ^ 6,
      v 0 ^ 2 * v 1 - 2 * v 0 + v 1 - 2 * (10 : ℝ) ^ (-6 : ℤ)]

lemma brownF_def :
    brownF = fun v ↦ WithLp.toLp 2
      ![v 0 * v 1 ^ 2 - 2 * v 1 + v 0 - 10 ^ 6,
        v 0 ^ 2 * v 1 - 2 * v 0 + v 1 - 2 * (10 : ℝ) ^ (-6 : ℤ)] := rfl

@[simp, grind =] lemma brownF_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    brownF v 0 = v 0 * v 1 ^ 2 - 2 * v 1 + v 0 - 10 ^ 6 := rfl

@[simp, grind =] lemma brownF_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    brownF v 1 = v 0 ^ 2 * v 1 - 2 * v 0 + v 1 - 2 * (10 : ℝ) ^ (-6 : ℤ) := rfl

/-- Symmetric Jacobian matrix of Brown's badly scaled problem at `v`. -/
@[expose] def brownJ (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => v 1 ^ 2 + 1 | 0, 1 => 2 * v 0 * v 1 - 2
    | 1, 0 => 2 * v 0 * v 1 - 2 | 1, 1 => v 0 ^ 2 + 1

lemma brownJ_def :
    brownJ = fun v ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => v 1 ^ 2 + 1 | 0, 1 => 2 * v 0 * v 1 - 2
      | 1, 0 => 2 * v 0 * v 1 - 2 | 1, 1 => v 0 ^ 2 + 1 := rfl

@[simp, grind =] lemma brownJ_apply (v : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    brownJ v i j = match i, j with
      | 0, 0 => v 1 ^ 2 + 1 | 0, 1 => 2 * v 0 * v 1 - 2
      | 1, 0 => 2 * v 0 * v 1 - 2 | 1, 1 => v 0 ^ 2 + 1 := rfl

/-- Standard benchmark initial guess `(1, 1)^T` for Brown's badly scaled problem. -/
@[expose] def brownInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- `(10^6, 2 \cdot 10^{-6})^T` is an exact rational root of Brown's badly scaled problem. -/
theorem brownF_root : brownF (WithLp.toLp 2 ![10 ^ 6, 2 * (10 : ℝ) ^ (-6 : ℤ)]) = 0 := by
  rw [brownF_def, toLp_fin2_eq_zero_iff]; norm_num

/-- Fréchet derivative of `brownF` at `v` equals `(brownJ v).toEuclideanLin`. -/
theorem hasFDerivAt_brownF (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt brownF (brownJ v).toEuclideanLin.toContinuousLinearMap v := by
  have hx := hasFDerivAt_coord0 v
  have hy := hasFDerivAt_coord1 v
  have hf0 := (((hx.mul (hy.pow 2)).sub (hy.const_mul 2)).add hx).sub
    (hasFDerivAt_const ((10 : ℝ) ^ 6) v)
  have hf1 := ((((hx.pow 2).mul hy).sub (hx.const_mul 2)).add hy).sub
    (hasFDerivAt_const (2 * (10 : ℝ) ^ (-6 : ℤ)) v)
  refine hasFDerivAt_fin2 hf0 hf1 ?_ ?_ <;> intro w <;> simp <;> ring

/-- Exact Jacobian determinant `(x^2 + 1)(y^2 + 1) - (2 x y - 2)^2` for Brown's problem. -/
theorem det_brownJ (v : EuclideanSpace ℝ (Fin 2)) :
    (brownJ v).det = (v 0 ^ 2 + 1) * (v 1 ^ 2 + 1) - (2 * v 0 * v 1 - 2) ^ 2 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Brown's Jacobian is nonsingular with determinant `4` at `(1, 1)^T`. -/
theorem det_brownJ_init : (brownJ brownInit).det = 4 := by
  rw [det_brownJ]; simp [brownInit]; norm_num

/-- Brown's Jacobian is nonsingular at the exact root `(10^6, 2 \cdot 10^{-6})^T`. -/
theorem det_brownJ_root_ne_zero :
    (brownJ (WithLp.toLp 2 ![10 ^ 6, 2 * (10 : ℝ) ^ (-6 : ℤ)])).det ≠ 0 := by
  rw [det_brownJ]; norm_num

end Brown

/-! ### 5. Beale's Problem -/

section Beale

/-- Beale's benchmark residual `(1.5 - x(1 - y), 2.25 - x(1 - y^2))^T`. -/
@[expose] def bealeF (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1.5 - v 0 * (1 - v 1), 2.25 - v 0 * (1 - v 1 ^ 2)]

lemma bealeF_def :
    bealeF = fun v ↦ WithLp.toLp 2 ![1.5 - v 0 * (1 - v 1), 2.25 - v 0 * (1 - v 1 ^ 2)] := rfl

@[simp, grind =] lemma bealeF_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    bealeF v 0 = 1.5 - v 0 * (1 - v 1) := rfl

@[simp, grind =] lemma bealeF_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    bealeF v 1 = 2.25 - v 0 * (1 - v 1 ^ 2) := rfl

/-- Jacobian matrix of Beale's problem at `v`. -/
@[expose] def bealeJ (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => v 1 - 1 | 0, 1 => v 0 | 1, 0 => v 1 ^ 2 - 1 | 1, 1 => 2 * v 0 * v 1

lemma bealeJ_def :
    bealeJ = fun v ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => v 1 - 1 | 0, 1 => v 0 | 1, 0 => v 1 ^ 2 - 1 | 1, 1 => 2 * v 0 * v 1 := rfl

@[simp, grind =] lemma bealeJ_apply (v : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    bealeJ v i j = match i, j with
      | 0, 0 => v 1 - 1 | 0, 1 => v 0 | 1, 0 => v 1 ^ 2 - 1 | 1, 1 => 2 * v 0 * v 1 := rfl

/-- First singular initial guess `(1, 1)^T` for Beale's problem. -/
@[expose] def bealeInit1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- Second singular initial guess `(0, 2)^T` for Beale's problem. -/
@[expose] def bealeInit2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]

/-- `(3, 1/2)^T` is a root of Beale's problem. -/
theorem bealeF_root : bealeF (WithLp.toLp 2 ![3, 1 / 2]) = 0 := by
  rw [bealeF_def, toLp_fin2_eq_zero_iff]; norm_num

/-- `(3, 1/2)^T` is the unique root of Beale's problem. -/
theorem bealeF_eq_zero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    bealeF v = 0 ↔ v = WithLp.toLp 2 ![3, 1 / 2] := by
  rw [bealeF_def, toLp_fin2_eq_zero_iff, fin2_eq_toLp_iff]
  constructor
  · rintro ⟨h0, h1⟩
    have hprod : v 0 * (1 - v 1) = 1.5 := by linarith
    have hprod2 : v 0 * (1 - v 1) * (1 + v 1) = 2.25 := by linarith
    rw [hprod] at hprod2
    have hy : v 1 = 1 / 2 := by linarith
    exact ⟨by rw [hy] at hprod; linarith, hy⟩
  · rintro ⟨h0, h1⟩; rw [h0, h1]; norm_num

/-- Fréchet derivative of `bealeF` at `v` equals `(bealeJ v).toEuclideanLin`. -/
theorem hasFDerivAt_bealeF (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt bealeF (bealeJ v).toEuclideanLin.toContinuousLinearMap v := by
  have hx := hasFDerivAt_coord0 v
  have hy := hasFDerivAt_coord1 v
  have hf0 := (hasFDerivAt_const (1.5 : ℝ) v).sub
    (hx.mul ((hasFDerivAt_const (1 : ℝ) v).sub hy))
  have hf1 := (hasFDerivAt_const (2.25 : ℝ) v).sub
    (hx.mul ((hasFDerivAt_const (1 : ℝ) v).sub (hy.pow 2)))
  refine hasFDerivAt_fin2 hf0 hf1 ?_ ?_ <;> intro w <;> simp <;> ring

/-- Exact Jacobian determinant `x (y - 1)^2` for Beale's problem. -/
theorem det_bealeJ (v : EuclideanSpace ℝ (Fin 2)) : (bealeJ v).det = v 0 * (v 1 - 1) ^ 2 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Beale's Jacobian is singular if and only if `x = 0` or `y = 1`. -/
theorem det_bealeJ_eq_zero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    (bealeJ v).det = 0 ↔ v 0 = 0 ∨ v 1 = 1 := by
  rw [det_bealeJ, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]

/-- Beale's Jacobian is singular at `bealeInit1 = (1, 1)^T`. -/
theorem det_bealeJ_init1 : (bealeJ bealeInit1).det = 0 := by
  rw [det_bealeJ_eq_zero_iff]; right; rfl

/-- Beale's Jacobian is singular at `bealeInit2 = (0, 2)^T`. -/
theorem det_bealeJ_init2 : (bealeJ bealeInit2).det = 0 := by
  rw [det_bealeJ_eq_zero_iff]; left; rfl

/-- Beale's Jacobian is nonsingular with determinant `3/4` at the root `(3, 1/2)^T`. -/
theorem det_bealeJ_root : (bealeJ (WithLp.toLp 2 ![3, 1 / 2])).det = 3 / 4 := by
  rw [det_bealeJ]; norm_num

end Beale

/-! ### 6. Hueso & Monteiro's Problem -/

section HuesoMonteiro

/-- Hueso & Monteiro's residual `((x - 1)^2 (x - y), (y - 2)^5 \cos(2 x / y))^T`. -/
@[expose] noncomputable def huesoMonteiroF
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(v 0 - 1) ^ 2 * (v 0 - v 1), (v 1 - 2) ^ 5 * Real.cos (2 * v 0 / v 1)]

lemma huesoMonteiroF_def :
    huesoMonteiroF = fun v ↦ WithLp.toLp 2
      ![(v 0 - 1) ^ 2 * (v 0 - v 1), (v 1 - 2) ^ 5 * Real.cos (2 * v 0 / v 1)] := rfl

@[simp, grind =] lemma huesoMonteiroF_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    huesoMonteiroF v 0 = (v 0 - 1) ^ 2 * (v 0 - v 1) := rfl

@[simp, grind =] lemma huesoMonteiroF_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    huesoMonteiroF v 1 = (v 1 - 2) ^ 5 * Real.cos (2 * v 0 / v 1) := rfl

/-- Jacobian matrix of Hueso & Monteiro's system at `v` (exact Fréchet derivative for `v 1 ≠ 0`).
-/
@[expose] noncomputable def huesoMonteiroJ
    (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 * (v 0 - 1) * (v 0 - v 1) + (v 0 - 1) ^ 2 | 0, 1 => -(v 0 - 1) ^ 2
    | 1, 0 => -2 * (v 1 - 2) ^ 5 * Real.sin (2 * v 0 / v 1) / v 1
    | 1, 1 => 5 * (v 1 - 2) ^ 4 * Real.cos (2 * v 0 / v 1) +
        2 * v 0 * (v 1 - 2) ^ 5 * Real.sin (2 * v 0 / v 1) / v 1 ^ 2

lemma huesoMonteiroJ_def :
    huesoMonteiroJ = fun v ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2 * (v 0 - 1) * (v 0 - v 1) + (v 0 - 1) ^ 2 | 0, 1 => -(v 0 - 1) ^ 2
      | 1, 0 => -2 * (v 1 - 2) ^ 5 * Real.sin (2 * v 0 / v 1) / v 1
      | 1, 1 => 5 * (v 1 - 2) ^ 4 * Real.cos (2 * v 0 / v 1) +
          2 * v 0 * (v 1 - 2) ^ 5 * Real.sin (2 * v 0 / v 1) / v 1 ^ 2 := rfl

@[simp, grind =] lemma huesoMonteiroJ_apply (v : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    huesoMonteiroJ v i j = match i, j with
      | 0, 0 => 2 * (v 0 - 1) * (v 0 - v 1) + (v 0 - 1) ^ 2 | 0, 1 => -(v 0 - 1) ^ 2
      | 1, 0 => -2 * (v 1 - 2) ^ 5 * Real.sin (2 * v 0 / v 1) / v 1
      | 1, 1 => 5 * (v 1 - 2) ^ 4 * Real.cos (2 * v 0 / v 1) +
          2 * v 0 * (v 1 - 2) ^ 5 * Real.sin (2 * v 0 / v 1) / v 1 ^ 2 := rfl

/-- Standard benchmark initial guess `(1.5, 2.5)^T` for Hueso & Monteiro's problem. -/
@[expose] def huesoMonteiroInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1.5, 2.5]

/-- Exact characterization of the zero locus of Hueso & Monteiro's system away from `y = 0`. -/
theorem huesoMonteiroF_eq_zero_iff (v : EuclideanSpace ℝ (Fin 2)) (hv : v 1 ≠ 0) :
    huesoMonteiroF v = 0 ↔
      (v 0 = 1 ∨ v 0 = v 1) ∧ (v 1 = 2 ∨ ∃ k : ℤ, 4 * v 0 = (2 * k + 1) * Real.pi * v 1) := by
  rw [huesoMonteiroF_def, toLp_fin2_eq_zero_iff]
  simp only [mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
    pow_eq_zero_iff (by norm_num : 5 ≠ 0), sub_eq_zero, Real.cos_eq_zero_iff]
  refine and_congr_right fun _ ↦ or_congr_right (exists_congr fun k ↦ ?_)
  rw [div_eq_div_iff hv (by norm_num), show 2 * v 0 * 2 = 4 * v 0 by ring]

/-- `(1, 2)^T` is a singular root of Hueso & Monteiro's system. -/
theorem huesoMonteiroF_root_one_two : huesoMonteiroF (WithLp.toLp 2 ![1, 2]) = 0 := by
  rw [huesoMonteiroF_eq_zero_iff _ (by norm_num)]; norm_num

/-- `(2, 2)^T` is a diagonal root of Hueso & Monteiro's system. -/
theorem huesoMonteiroF_root_diag_two : huesoMonteiroF (WithLp.toLp 2 ![2, 2]) = 0 := by
  rw [huesoMonteiroF_eq_zero_iff _ (by norm_num)]; norm_num

/-- Along the line `y = 2`, the roots of Hueso & Monteiro's system are exactly `(1, 2)^T` and
`(2, 2)^T`. -/
theorem huesoMonteiroF_root_x_one_y_two (v : EuclideanSpace ℝ (Fin 2)) (hv : v 1 = 2) :
    huesoMonteiroF v = 0 ↔ v 0 = 1 ∨ v 0 = 2 := by
  have hv_ne : v 1 ≠ 0 := by rw [hv]; norm_num
  rw [huesoMonteiroF_eq_zero_iff v hv_ne, hv]; simp

/-- Infinitely many additional roots `(1, 4 / ((2 k + 1) π))^T` with nonzero `y`-coordinate along
`x = 1`. -/
theorem huesoMonteiroF_root_cos_zero (k : ℤ) :
    4 / ((2 * (k : ℝ) + 1) * Real.pi) ≠ 0 ∧
    huesoMonteiroF (WithLp.toLp 2 ![1, 4 / ((2 * (k : ℝ) + 1) * Real.pi)]) = 0 := by
  have hk : (2 * (k : ℝ) + 1) ≠ 0 := by
    intro h; have h1 : (2 : ℤ) * k + 1 = 0 := by exact_mod_cast h
    omega
  have hy_ne : 4 / ((2 * (k : ℝ) + 1) * Real.pi) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero hk Real.pi_ne_zero)
  refine ⟨hy_ne, ?_⟩
  rw [huesoMonteiroF_eq_zero_iff _ hy_ne]
  refine ⟨Or.inl rfl, Or.inr ⟨k, ?_⟩⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hk, Real.pi_ne_zero]

/-- Fréchet derivative of `huesoMonteiroF` at any point `v` with `v 1 ≠ 0`. -/
theorem hasFDerivAt_huesoMonteiroF (v : EuclideanSpace ℝ (Fin 2)) (hv : v 1 ≠ 0) :
    HasFDerivAt huesoMonteiroF (huesoMonteiroJ v).toEuclideanLin.toContinuousLinearMap v := by
  have hx := hasFDerivAt_coord0 v
  have hy := hasFDerivAt_coord1 v
  have hf0 := ((hx.sub (hasFDerivAt_const (1 : ℝ) v)).pow 2).mul (hx.sub hy)
  have hq' := (hx.const_mul 2).mul ((hasDerivAt_inv hv).comp_hasFDerivAt v hy)
  have hq := hq'.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ div_eq_mul_inv (2 * u 0) (u 1))
  have hf1 := ((hy.sub (hasFDerivAt_const (2 : ℝ) v)).pow 5).mul hq.cos
  refine hasFDerivAt_fin2 hf0 hf1 ?_ ?_ <;> intro w
  · simp; ring
  · simp [sub_eq_add_neg]; field_simp [hv]; ring

/-- Factored determinant formula for `huesoMonteiroJ` when `v 1 ≠ 0`. -/
theorem det_huesoMonteiroJ (v : EuclideanSpace ℝ (Fin 2)) (hv : v 1 ≠ 0) :
    (huesoMonteiroJ v).det =
      (v 0 - 1) * (v 1 - 2) ^ 4 *
        (5 * (3 * v 0 - 2 * v 1 - 1) * Real.cos (2 * v 0 / v 1) +
          2 * (3 * v 0 - 1) * (v 0 - v 1) * (v 1 - 2) *
            Real.sin (2 * v 0 / v 1) / v 1 ^ 2) := by
  rw [Matrix.det_fin_two]; simp; field_simp [hv]; ring

/-- `huesoMonteiroJ` is singular whenever `x = 1` and `y ≠ 0`. -/
theorem det_huesoMonteiroJ_eq_zero_of_fst_eq_one {v : EuclideanSpace ℝ (Fin 2)} (hv : v 1 ≠ 0)
    (h : v 0 = 1) :
    (huesoMonteiroJ v).det = 0 := by
  rw [det_huesoMonteiroJ v hv, h]; simp

/-- `huesoMonteiroJ` is singular whenever `y = 2`. -/
theorem det_huesoMonteiroJ_eq_zero_of_snd_eq_two {v : EuclideanSpace ℝ (Fin 2)} (h : v 1 = 2) :
    (huesoMonteiroJ v).det = 0 := by rw [Matrix.det_fin_two]; simp [h]

/-- `huesoMonteiroJ` is singular at the root `(1, 2)^T`. -/
theorem det_huesoMonteiroJ_eq_zero_at_root :
    (huesoMonteiroJ (WithLp.toLp 2 ![1, 2])).det = 0 :=
  det_huesoMonteiroJ_eq_zero_of_fst_eq_one (by norm_num) rfl

/-- `huesoMonteiroJ` is singular at the root `(2, 2)^T`. -/
theorem det_huesoMonteiroJ_eq_zero_at_diag_two :
    (huesoMonteiroJ (WithLp.toLp 2 ![2, 2])).det = 0 :=
  det_huesoMonteiroJ_eq_zero_of_snd_eq_two rfl

/-- `huesoMonteiroJ` is nonsingular at the benchmark initial guess `(1.5, 2.5)^T`. -/
theorem det_huesoMonteiroJ_init_ne_zero : (huesoMonteiroJ huesoMonteiroInit).det ≠ 0 := by
  have hv1 : huesoMonteiroInit 1 ≠ 0 := by simp [huesoMonteiroInit]; norm_num
  rw [det_huesoMonteiroJ _ hv1]
  have harg : (2 * huesoMonteiroInit 0 / huesoMonteiroInit 1) = 6 / 5 := by
    simp [huesoMonteiroInit]; norm_num
  rw [harg]
  have hpi := Real.pi_gt_three
  have hcos : 0 < Real.cos (6 / 5) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : 0 < Real.sin (6 / 5) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hval : 5 * (3 * huesoMonteiroInit 0 - 2 * huesoMonteiroInit 1 - 1) * Real.cos (6 / 5) +
      2 * (3 * huesoMonteiroInit 0 - 1) * (huesoMonteiroInit 0 - huesoMonteiroInit 1) *
        (huesoMonteiroInit 1 - 2) * Real.sin (6 / 5) / huesoMonteiroInit 1 ^ 2 < 0 := by
    simp only [huesoMonteiroInit, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; nlinarith
  have hpref : (huesoMonteiroInit 0 - 1) * (huesoMonteiroInit 1 - 2) ^ 4 > 0 := by
    simp [huesoMonteiroInit]; norm_num
  exact mul_ne_zero hpref.ne' hval.ne

end HuesoMonteiro

/-! ### 7. Fujisawa's Problem -/

section Fujisawa

/-- Fujisawa's benchmark residual `(x^2 + y^2 - 4, x^2 y - 1)^T`. -/
@[expose] def fujisawaF (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v 0 ^ 2 + v 1 ^ 2 - 4, v 0 ^ 2 * v 1 - 1]

lemma fujisawaF_def :
    fujisawaF = fun v ↦ WithLp.toLp 2 ![v 0 ^ 2 + v 1 ^ 2 - 4, v 0 ^ 2 * v 1 - 1] := rfl

@[simp, grind =] lemma fujisawaF_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    fujisawaF v 0 = v 0 ^ 2 + v 1 ^ 2 - 4 := rfl

@[simp, grind =] lemma fujisawaF_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    fujisawaF v 1 = v 0 ^ 2 * v 1 - 1 := rfl

/-- Jacobian matrix of Fujisawa's problem at `v`. -/
@[expose] def fujisawaJ (v : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 * v 0 | 0, 1 => 2 * v 1 | 1, 0 => 2 * v 0 * v 1 | 1, 1 => v 0 ^ 2

lemma fujisawaJ_def :
    fujisawaJ = fun v ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2 * v 0 | 0, 1 => 2 * v 1 | 1, 0 => 2 * v 0 * v 1 | 1, 1 => v 0 ^ 2 := rfl

@[simp, grind =] lemma fujisawaJ_apply (v : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    fujisawaJ v i j = match i, j with
      | 0, 0 => 2 * v 0 | 0, 1 => 2 * v 1 | 1, 0 => 2 * v 0 * v 1 | 1, 1 => v 0 ^ 2 := rfl

/-- First singular initial guess `(0, 1)^T` for Fujisawa's problem. -/
@[expose] def fujisawaInit1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Second singular initial guess `(0, -1)^T` for Fujisawa's problem. -/
@[expose] def fujisawaInit2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]

/-- Fujisawa's residual is even in `x`. -/
theorem fujisawaF_symm (x y : ℝ) :
    fujisawaF (WithLp.toLp 2 ![-x, y]) = fujisawaF (WithLp.toLp 2 ![x, y]) := by
  ext i; fin_cases i <;> simp

/-- Fréchet derivative of `fujisawaF` at `v` equals `(fujisawaJ v).toEuclideanLin`. -/
theorem hasFDerivAt_fujisawaF (v : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt fujisawaF (fujisawaJ v).toEuclideanLin.toContinuousLinearMap v := by
  have hx := hasFDerivAt_coord0 v
  have hy := hasFDerivAt_coord1 v
  have hf0 := ((hx.pow 2).add (hy.pow 2)).sub (hasFDerivAt_const (4 : ℝ) v)
  have hf1 := ((hx.pow 2).mul hy).sub (hasFDerivAt_const (1 : ℝ) v)
  refine hasFDerivAt_fin2 hf0 hf1 (fun w ↦ ?_) (fun w ↦ ?_)
  · simp
  · simp; ring

/-- Exact Jacobian determinant `2 x (x^2 - 2 y^2)` for Fujisawa's problem. -/
theorem det_fujisawaJ (v : EuclideanSpace ℝ (Fin 2)) :
    (fujisawaJ v).det = 2 * v 0 * (v 0 ^ 2 - 2 * v 1 ^ 2) := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Quadratic singular-locus characterization `(fujisawaJ v).det = 0 ↔ x = 0 ∨ x^2 = 2 y^2`. -/
theorem det_fujisawaJ_eq_zero_iff_sq (v : EuclideanSpace ℝ (Fin 2)) :
    (fujisawaJ v).det = 0 ↔ v 0 = 0 ∨ v 0 ^ 2 = 2 * v 1 ^ 2 := by
  rw [det_fujisawaJ, mul_eq_zero, mul_eq_zero, sub_eq_zero]; simp

/-- Singular-locus characterization `(fujisawaJ v).det = 0 ↔ x = 0 ∨ x = ±√2 y` for Fujisawa's
problem. -/
theorem det_fujisawaJ_eq_zero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    (fujisawaJ v).det = 0 ↔ v 0 = 0 ∨ v 0 = √2 * v 1 ∨ v 0 = -(√2 * v 1) := by
  rw [det_fujisawaJ_eq_zero_iff_sq]
  have hfac : (v 0 - √2 * v 1) * (v 0 + √2 * v 1) = v 0 ^ 2 - 2 * v 1 ^ 2 := by
    calc (v 0 - √2 * v 1) * (v 0 + √2 * v 1) = v 0 ^ 2 - (√2) ^ 2 * v 1 ^ 2 := by ring
      _ = v 0 ^ 2 - 2 * v 1 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · rcases mul_eq_zero.mp (by linarith : (v 0 - √2 * v 1) * (v 0 + √2 * v 1) = 0) with h1 | h1
      · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1))
  · rintro (h | h | h)
    · exact Or.inl h
    · right; have : (v 0 - √2 * v 1) * (v 0 + √2 * v 1) = 0 := by rw [h]; ring
      linarith
    · right; have : (v 0 - √2 * v 1) * (v 0 + √2 * v 1) = 0 := by rw [h]; ring
      linarith

/-- Fujisawa's Jacobian is singular at `fujisawaInit1 = (0, 1)^T`. -/
theorem det_fujisawaJ_init1 : (fujisawaJ fujisawaInit1).det = 0 := by
  rw [det_fujisawaJ_eq_zero_iff]; left; rfl

/-- Fujisawa's Jacobian is singular at `fujisawaInit2 = (0, -1)^T`. -/
theorem det_fujisawaJ_init2 : (fujisawaJ fujisawaInit2).det = 0 := by
  rw [det_fujisawaJ_eq_zero_iff]; left; rfl

/-- Existence of a symmetric pair of nonsingular roots `(±r, r^{-2})^T` with `r ∈ (1/2, 1)` for
Fujisawa's problem, proved via the Intermediate Value Theorem on `x^6 - 4 x^4 + 1`. -/
theorem exists_fujisawaF_root_symm :
    ∃ r ∈ Ioo (1 / 2 : ℝ) 1,
      fujisawaF (WithLp.toLp 2 ![r, r ^ (-2 : ℤ)]) = 0 ∧
      fujisawaF (WithLp.toLp 2 ![-r, r ^ (-2 : ℤ)]) = 0 ∧
      (fujisawaJ (WithLp.toLp 2 ![r, r ^ (-2 : ℤ)])).det ≠ 0 := by
  let h : ℝ → ℝ := fun x ↦ x ^ 6 - 4 * x ^ 4 + 1
  have hcont : ContinuousOn h (Icc (1 / 2 : ℝ) 1) := by dsimp only [h]; fun_prop
  have h0 : (0 : ℝ) ∈ h '' Icc (1 / 2 : ℝ) 1 :=
    intermediate_value_Icc' (by norm_num) hcont ⟨by norm_num [h], by norm_num [h]⟩
  obtain ⟨r, hr, hhr⟩ := h0
  have hr_half : 1 / 2 < r := lt_of_le_of_ne hr.1 fun heq ↦ by
    have : h (1 / 2) = 0 := heq ▸ hhr; norm_num [h] at this
  have hr_one : r < 1 := lt_of_le_of_ne hr.2 fun heq ↦ by
    have : h 1 = 0 := heq.symm ▸ hhr; norm_num [h] at this
  have hr_pos : 0 < r := by linarith
  have hy2 : (r ^ (-2 : ℤ)) ^ 2 = (r ^ 4)⁻¹ := by rw [zpow_neg, zpow_two, inv_pow]; ring
  have hroot : fujisawaF (WithLp.toLp 2 ![r, r ^ (-2 : ℤ)]) = 0 := by
    rw [fujisawaF_def, toLp_fin2_eq_zero_iff]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hy2]
      have hpoly : r ^ 6 - 4 * r ^ 4 + 1 = 0 := hhr
      field_simp [hr_pos.ne']; linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [zpow_neg, zpow_two]; field_simp [hr_pos.ne']; ring
  have hdet : (fujisawaJ (WithLp.toLp 2 ![r, r ^ (-2 : ℤ)])).det ≠ 0 := by
    rw [ne_eq, det_fujisawaJ_eq_zero_iff_sq]
    rintro (h0' | hsq)
    · exact hr_pos.ne' (by simpa using h0')
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq; rw [hy2] at hsq
      have hr6 : r ^ 6 = 2 := by
        have hmul := congrArg (· * r ^ 4) hsq
        field_simp [pow_ne_zero 4 hr_pos.ne'] at hmul; linarith
      linarith [pow_lt_one₀ hr_pos.le hr_one (by norm_num : 6 ≠ 0)]
  exact ⟨r, ⟨hr_half, hr_one⟩, hroot, by rw [fujisawaF_symm]; exact hroot, hdet⟩

/-- Existence of a root for Fujisawa's problem. -/
theorem exists_fujisawaF_root : ∃ v : EuclideanSpace ℝ (Fin 2), fujisawaF v = 0 :=
  let ⟨r, _, hroot, _⟩ := exists_fujisawaF_root_symm; ⟨WithLp.toLp 2 ![r, r ^ (-2 : ℤ)], hroot⟩

end Fujisawa

end Papers.arxiv_2204_09941
