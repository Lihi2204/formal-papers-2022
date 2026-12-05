module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Shaoshuai Chu, Michael
   Herty, Alexander Kurganov, Maria Lukacova-Medvidova, "Local Characteristic Decomposition
   Based Central-Upwind Scheme", arXiv:2206.08803, https://arxiv.org/abs/2206.08803, DOI:
   https://doi.org/10.1016/j.jcp.2022.111718. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import PaperLib.NumericalAnalysis.FiniteVolume.ThreeArgMinmod
public import Mathlib.Data.Matrix.Basic

/-!
# Multi-Argument Minmod Limiter and 1-D LCD Piecewise Linear Reconstruction

Formalization of the multi-argument `minmod` slope limiter and the 1-D local characteristic
decomposition (LCD) piecewise linear reconstruction from Section 2.1 of Chertock, Chu, Herty,
Kurganov, and Lukáčová-Medviďová (`arXiv:2206.08803`), built directly on the canonical finite-volume
declarations in `PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind` and
`PaperLib.NumericalAnalysis.FiniteVolume.ThreeArgMinmod`.

## Main declarations

- `Papers.arxiv_2206_08803.finMinmod`, `Papers.arxiv_2206_08803.finMinmod_def`,
  `Papers.arxiv_2206_08803.finMinmod_three`: arbitrary-arity $\mathrm{minmod}(z_1, z_2, \ldots)$
  limiter on `Fin (n + 1) → ℝ` and its specialization to three arguments.
- `Papers.arxiv_2206_08803.minmod3`, `Papers.arxiv_2206_08803.minmod3_eq_ite`,
  `Papers.arxiv_2206_08803.vecMinmod3`: three-argument scalar and componentwise `minmod` slope
  limiters delegating to `NumericalAnalysis.FiniteVolume.minmod3`.
- `Papers.arxiv_2206_08803.charVar1D`, `Papers.arxiv_2206_08803.lcdSlope1D`,
  `Papers.arxiv_2206_08803.lcdCharLeft1D`, `Papers.arxiv_2206_08803.lcdCharRight1D`,
  `Papers.arxiv_2206_08803.lcdStateLeft1D`, `Papers.arxiv_2206_08803.lcdStateRight1D`:
  1-D local characteristic variables, minmod-limited slopes, characteristic interface values, and
  reconstructed conservative interface states at $x_{j+1/2}$.
- `Papers.arxiv_2206_08803.lcdStateRight1D_sub_lcdStateLeft1D`,
  `Papers.arxiv_2206_08803.lcdStateLeft1D_const`,
  `Papers.arxiv_2206_08803.lcdStateRight1D_const`,
  `Papers.arxiv_2206_08803.lcdStateLeft1D_affine`,
  `Papers.arxiv_2206_08803.lcdStateRight1D_affine`: jump factorization, constant-state
  exactness, and second-order exactness on affine profiles.
- `Papers.arxiv_2206_08803.lcdSlope1D_apply_eq_genMinmodSlope`,
  `Papers.arxiv_2206_08803.lcdSlope1D_eq_piGenMinmodSlope`,
  `Papers.arxiv_2206_08803.lcdCharLeft1D_apply_eq_genMusclRightMinus`,
  `Papers.arxiv_2206_08803.lcdCharLeft1D_eq_piGenMusclRightMinus`,
  `Papers.arxiv_2206_08803.lcdCharRight1D_apply_eq_genMusclLeftPlus`,
  `Papers.arxiv_2206_08803.lcdCharRight1D_eq_piGenMusclLeftPlus`,
  `Papers.arxiv_2206_08803.lcdStateLeft1D_eq_charMusclRightMinus`,
  `Papers.arxiv_2206_08803.lcdStateRight1D_eq_charMusclLeftPlus`,
  `Papers.arxiv_2206_08803.midpoint_lcdStateRight1D_lcdStateLeft1D`: bridge identities
  connecting 1-D LCD reconstruction to `genMinmodSlope 2`, `genMusclRightMinus 2`,
  `genMusclLeftPlus 2`, `charMusclRightMinus`, `charMusclLeftPlus`, and midpoint conservation.

## Source correspondence

- `Chertock-Chu-Herty-Kurganov-Lukacova.tex`:
  - Eq. `(2.7)`: `finMinmod`, `finMinmod_def`, `finMinmod_three`, `minmod3`, `minmod3_eq_ite`,
    `vecMinmod3`.
  - Unnumbered display before `(2.5)`: `charVar1D`.
  - Eqs. `(2.5)`–`(2.6)`: `lcdSlope1D`.
  - Unnumbered display before `(2.8)` and Eq. `(2.8)`: `lcdCharLeft1D`, `lcdCharRight1D`,
    `lcdStateLeft1D`, `lcdStateRight1D`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08803

open NumericalAnalysis.FiniteVolume

section MinmodThree

/-- Arbitrary-arity `minmod` limiter $\mathrm{minmod}(z_1, z_2, \ldots)$ from Eq. `(2.7)`:
returns $\min_j z_j$ when $z_j > 0$ for all $j$, $\max_j z_j$ when $z_j < 0$ for all $j$,
and $0$ otherwise. -/
noncomputable def finMinmod {n : ℕ} (z : Fin (n + 1) → ℝ) : ℝ :=
  if ∀ i, 0 < z i then Finset.univ.inf' Finset.univ_nonempty z
  else if ∀ i, z i < 0 then Finset.univ.sup' Finset.univ_nonempty z
  else 0

/-- Definitional unfolding of `finMinmod`. -/
theorem finMinmod_def {n : ℕ} (z : Fin (n + 1) → ℝ) :
    finMinmod z =
      if ∀ i, 0 < z i then Finset.univ.inf' Finset.univ_nonempty z
      else if ∀ i, z i < 0 then Finset.univ.sup' Finset.univ_nonempty z
      else 0 := rfl

private theorem finset_univ_inf'_three (z : Fin 3 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty z = min (z 0) (min (z 1) (z 2)) := by
  simp only [Fin.univ_succ, Finset.univ_unique, Fin.default_eq_zero]
  rfl

private theorem finset_univ_sup'_three (z : Fin 3 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty z = max (z 0) (max (z 1) (z 2)) := by
  simp only [Fin.univ_succ, Finset.univ_unique, Fin.default_eq_zero]
  rfl

/-- Specialization of the arbitrary-arity `finMinmod` limiter to three arguments equals
`minmod3`. -/
theorem finMinmod_three (a b c : ℝ) : finMinmod ![a, b, c] = minmod3 a b c := by
  rw [finMinmod_def, minmod3_eq_ite, finset_univ_inf'_three, finset_univ_sup'_three]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons]
  rfl

/-- Three-argument `minmod` limiter delegating to `NumericalAnalysis.FiniteVolume.minmod3`.
It returns $\min(a, b, c)$ when $a, b, c > 0$, $\max(a, b, c)$ when $a, b, c < 0$, and $0$
otherwise. -/
public noncomputable abbrev minmod3 (a b c : ℝ) : ℝ := NumericalAnalysis.FiniteVolume.minmod3 a b c

theorem minmod3_def (a b c : ℝ) : minmod3 a b c = minmod a (minmod b c) :=
  NumericalAnalysis.FiniteVolume.minmod3_eq_minmod_minmod a b c

/-- Explicit piecewise branch characterization of `minmod3`. -/
theorem minmod3_eq_ite (a b c : ℝ) :
    minmod3 a b c =
      if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
      else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
      else 0 :=
  NumericalAnalysis.FiniteVolume.minmod3_eq_ite a b c

theorem minmod3_self (a : ℝ) : minmod3 a a a = a :=
  NumericalAnalysis.FiniteVolume.minmod3_self a

theorem minmod3_zero_left (b c : ℝ) : minmod3 0 b c = 0 :=
  NumericalAnalysis.FiniteVolume.minmod3_zero_left b c

theorem minmod3_zero_mid (a c : ℝ) : minmod3 a 0 c = 0 :=
  NumericalAnalysis.FiniteVolume.minmod3_zero_mid a c

theorem minmod3_zero_right (a b : ℝ) : minmod3 a b 0 = 0 :=
  NumericalAnalysis.FiniteVolume.minmod3_zero_right a b

/-- Oddness of `minmod3`: $\mathrm{minmod3}(-a, -b, -c) = -\mathrm{minmod3}(a, b, c)$. -/
theorem minmod3_neg (a b c : ℝ) : minmod3 (-a) (-b) (-c) = -minmod3 a b c :=
  NumericalAnalysis.FiniteVolume.minmod3_neg a b c

/-- Positive homogeneity of `minmod3`:
$\mathrm{minmod3}(s a, s b, s c) = s\,\mathrm{minmod3}(a, b, c)$ for $s \ge 0$. -/
theorem minmod3_mul_of_nonneg {s : ℝ} (hs : 0 ≤ s) (a b c : ℝ) :
    minmod3 (s * a) (s * b) (s * c) = s * minmod3 a b c :=
  NumericalAnalysis.FiniteVolume.minmod3_mul_of_nonneg hs a b c

/-- Positive division scaling of `minmod3`:
$\mathrm{minmod3}(a/s, b/s, c/s) = \mathrm{minmod3}(a, b, c)/s$ for $s > 0$. -/
theorem minmod3_div_of_pos {s : ℝ} (hs : 0 < s) (a b c : ℝ) :
    minmod3 (a / s) (b / s) (c / s) = minmod3 a b c / s :=
  NumericalAnalysis.FiniteVolume.minmod3_div_of_pos hs a b c

/-- Contraction bounds on `minmod3` against each argument. -/
theorem abs_minmod3_le_left (a b c : ℝ) : |minmod3 a b c| ≤ |a| :=
  NumericalAnalysis.FiniteVolume.abs_minmod3_le_left a b c

theorem abs_minmod3_le_mid (a b c : ℝ) : |minmod3 a b c| ≤ |b| :=
  NumericalAnalysis.FiniteVolume.abs_minmod3_le_mid a b c

theorem abs_minmod3_le_right (a b c : ℝ) : |minmod3 a b c| ≤ |c| :=
  NumericalAnalysis.FiniteVolume.abs_minmod3_le_right a b c

/-- Exact evaluation when the outer arguments equal $2 s$ and the middle argument equals $s$. -/
theorem minmod3_two_mul_self (s : ℝ) : minmod3 (2 * s) s (2 * s) = s :=
  NumericalAnalysis.FiniteVolume.minmod3_mul_self_of_one_le (by norm_num) s

/-- Componentwise three-argument `minmod` limiter on `Fin d → ℝ`. -/
noncomputable def vecMinmod3 {d : ℕ} (u v w : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ minmod3 (u i) (v i) (w i)

theorem vecMinmod3_def {d : ℕ} (u v w : Fin d → ℝ) :
    vecMinmod3 u v w = fun i ↦ minmod3 (u i) (v i) (w i) := rfl

@[simp, grind =]
theorem vecMinmod3_apply {d : ℕ} (u v w : Fin d → ℝ) (i : Fin d) :
    vecMinmod3 u v w i = minmod3 (u i) (v i) (w i) := rfl

@[simp, grind =]
theorem vecMinmod3_self {d : ℕ} (u : Fin d → ℝ) : vecMinmod3 u u u = u := by
  ext i; simp

theorem vecMinmod3_zero {d : ℕ} : vecMinmod3 (0 : Fin d → ℝ) 0 0 = 0 := by
  ext i; simp

/-- Exact evaluation of `vecMinmod3` on `(2 • s, s, 2 • s)`. -/
theorem vecMinmod3_two_smul_self {d : ℕ} (s : Fin d → ℝ) :
    vecMinmod3 ((2 : ℝ) • s) s ((2 : ℝ) • s) = s := by
  ext i
  simp [Pi.smul_apply, smul_eq_mul, minmod3_two_mul_self]

end MinmodThree

section Reconstruction1D

variable {d : ℕ}

/-- Local characteristic variable $\bm{\Gamma}_k = R^{-1} \overline{\mathbf{U}}_k$ obtained by
projecting cell average $\overline{\mathbf{U}}_k$ through the left eigenvector matrix $R^{-1}$. -/
def charVar1D (Rinv : Matrix (Fin d) (Fin d) ℝ) (Ubar : ℤ → (Fin d → ℝ)) (k : ℤ) :
    Fin d → ℝ :=
  Rinv.mulVec (Ubar k)

theorem charVar1D_def (Rinv : Matrix (Fin d) (Fin d) ℝ) (Ubar : ℤ → (Fin d → ℝ)) (k : ℤ) :
    charVar1D Rinv Ubar k = Rinv.mulVec (Ubar k) := rfl

/-- Evaluation of `charVar1D` on a spatially constant cell-average sequence. -/
theorem charVar1D_const (Rinv : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) (k : ℤ) :
    charVar1D Rinv (fun _ ↦ c) k = Rinv.mulVec c := rfl

/-- Minmod-limited local characteristic slope
$(\bm{\Gamma}_x)_k = \mathrm{minmod}\bigl(2\,\frac{\bm{\Gamma}_k - \bm{\Gamma}_{k-1}}{\Delta x},\,
\frac{\bm{\Gamma}_{k+1} - \bm{\Gamma}_{k-1}}{2\Delta x},\,
2\,\frac{\bm{\Gamma}_{k+1} - \bm{\Gamma}_k}{\Delta x}\bigr)$
in cell $k$ on a uniform mesh of spacing `dx`. -/
noncomputable def lcdSlope1D (dx : ℝ) (Gamma : ℤ → (Fin d → ℝ)) (k : ℤ) : Fin d → ℝ :=
  vecMinmod3
    ((2 : ℝ) • backwardDiff dx Gamma k)
    (centralDiff dx Gamma k)
    ((2 : ℝ) • forwardDiff dx Gamma k)

theorem lcdSlope1D_def (dx : ℝ) (Gamma : ℤ → (Fin d → ℝ)) (k : ℤ) :
    lcdSlope1D dx Gamma k =
      vecMinmod3
        ((2 : ℝ) • backwardDiff dx Gamma k)
        (centralDiff dx Gamma k)
        ((2 : ℝ) • forwardDiff dx Gamma k) := rfl

/-- Vanishing of `lcdSlope1D` on a spatially constant characteristic profile. -/
theorem lcdSlope1D_const (dx : ℝ) (c : Fin d → ℝ) (k : ℤ) :
    lcdSlope1D dx (fun _ ↦ c) k = 0 := by
  simp [lcdSlope1D]

/-- Exactness of `lcdSlope1D` on affine characteristic profiles
$k \mapsto x_k \cdot \mathbf{s} + \mathbf{c}$ for $\Delta x \neq 0$. -/
theorem lcdSlope1D_affine {dx : ℝ} (hdx : dx ≠ 0) (s c : Fin d → ℝ) (k : ℤ) :
    lcdSlope1D dx (fun m ↦ cellCenter dx m • s + c) k = s := by
  rw [lcdSlope1D_def, backwardDiff_affine hdx, centralDiff_affine hdx, forwardDiff_affine hdx,
    vecMinmod3_two_smul_self]

/-- Left-sided characteristic interface state $\bm{\Gamma}^-_{j+1/2} = \bm{\Gamma}_j +
\frac{\Delta x}{2}(\bm{\Gamma}_x)_j$ at $x_{j+1/2}$. -/
noncomputable def lcdCharLeft1D (dx : ℝ) (Rinv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) : Fin d → ℝ :=
  let Gamma := charVar1D Rinv Ubar
  Gamma j + (dx / 2) • lcdSlope1D dx Gamma j

/-- Right-sided characteristic interface state $\bm{\Gamma}^+_{j+1/2} = \bm{\Gamma}_{j+1} -
\frac{\Delta x}{2}(\bm{\Gamma}_x)_{j+1}$ at $x_{j+1/2}$. -/
noncomputable def lcdCharRight1D (dx : ℝ) (Rinv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) : Fin d → ℝ :=
  let Gamma := charVar1D Rinv Ubar
  Gamma (j + 1) - (dx / 2) • lcdSlope1D dx Gamma (j + 1)

theorem lcdCharLeft1D_def (dx : ℝ) (Rinv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) :
    lcdCharLeft1D dx Rinv Ubar j =
      charVar1D Rinv Ubar j + (dx / 2) • lcdSlope1D dx (charVar1D Rinv Ubar) j := rfl

theorem lcdCharRight1D_def (dx : ℝ) (Rinv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) :
    lcdCharRight1D dx Rinv Ubar j =
      charVar1D Rinv Ubar (j + 1) - (dx / 2) • lcdSlope1D dx (charVar1D Rinv Ubar) (j + 1) := rfl

/-- Left-sided reconstructed conservative state $\mathbf{U}^-_{j+1/2} = R\,\bm{\Gamma}^-_{j+1/2}$
at $x_{j+1/2}$. -/
noncomputable def lcdStateLeft1D (dx : ℝ) (R Rinv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) : Fin d → ℝ :=
  R.mulVec (lcdCharLeft1D dx Rinv Ubar j)

/-- Right-sided reconstructed conservative state $\mathbf{U}^+_{j+1/2} = R\,\bm{\Gamma}^+_{j+1/2}$
at $x_{j+1/2}$. -/
noncomputable def lcdStateRight1D (dx : ℝ) (R Rinv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) : Fin d → ℝ :=
  R.mulVec (lcdCharRight1D dx Rinv Ubar j)

theorem lcdStateLeft1D_def (dx : ℝ) (R Rinv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) :
    lcdStateLeft1D dx R Rinv Ubar j = R.mulVec (lcdCharLeft1D dx Rinv Ubar j) := rfl

theorem lcdStateRight1D_def (dx : ℝ) (R Rinv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) :
    lcdStateRight1D dx R Rinv Ubar j = R.mulVec (lcdCharRight1D dx Rinv Ubar j) := rfl

/-- Jump across interface $x_{j+1/2}$ in conservative variables equals the $R$-image of the
characteristic jump: $\mathbf{U}^+_{j+1/2} - \mathbf{U}^-_{j+1/2} =
R(\bm{\Gamma}^+_{j+1/2} - \bm{\Gamma}^-_{j+1/2})$. -/
theorem lcdStateRight1D_sub_lcdStateLeft1D (dx : ℝ) (R Rinv : Matrix (Fin d) (Fin d) ℝ)
    (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) :
    lcdStateRight1D dx R Rinv Ubar j - lcdStateLeft1D dx R Rinv Ubar j =
      R.mulVec (lcdCharRight1D dx Rinv Ubar j - lcdCharLeft1D dx Rinv Ubar j) := by
  rw [lcdStateRight1D_def, lcdStateLeft1D_def, Matrix.mulVec_sub]

/-- Projecting reconstructed conservative states back through $R^{-1}$ recovers the
characteristic interface states when $R^{-1} R = I$. -/
theorem mulVec_lcdStateLeft1D {dx : ℝ} {R Rinv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : Rinv * R = 1) (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) :
    Rinv.mulVec (lcdStateLeft1D dx R Rinv Ubar j) = lcdCharLeft1D dx Rinv Ubar j := by
  rw [lcdStateLeft1D_def, Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]

theorem mulVec_lcdStateRight1D {dx : ℝ} {R Rinv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : Rinv * R = 1) (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) :
    Rinv.mulVec (lcdStateRight1D dx R Rinv Ubar j) = lcdCharRight1D dx Rinv Ubar j := by
  rw [lcdStateRight1D_def, Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]

/-- Constant-state preservation for 1-D LCD piecewise linear reconstruction when $R R^{-1} = I$. -/
theorem lcdStateLeft1D_const {dx : ℝ} {R Rinv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : R * Rinv = 1) (c : Fin d → ℝ) (j : ℤ) :
    lcdStateLeft1D dx R Rinv (fun _ ↦ c) j = c := by
  have hGamma : charVar1D Rinv (fun _ ↦ c) = fun _ ↦ Rinv.mulVec c := rfl
  rw [lcdStateLeft1D_def, lcdCharLeft1D_def, hGamma, lcdSlope1D_const, smul_zero, add_zero,
    Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]

theorem lcdStateRight1D_const {dx : ℝ} {R Rinv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : R * Rinv = 1) (c : Fin d → ℝ) (j : ℤ) :
    lcdStateRight1D dx R Rinv (fun _ ↦ c) j = c := by
  have hGamma : charVar1D Rinv (fun _ ↦ c) = fun _ ↦ Rinv.mulVec c := rfl
  rw [lcdStateRight1D_def, lcdCharRight1D_def, hGamma, lcdSlope1D_const, smul_zero, sub_zero,
    Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]

/-- Second-order exactness on affine profiles $k \mapsto x_k \cdot \mathbf{s} + \mathbf{c}$:
both `lcdStateLeft1D` and `lcdStateRight1D` recover the exact interface value
$x_{j+1/2} \cdot \mathbf{s} + \mathbf{c}$ when $\Delta x \neq 0$ and $R R^{-1} = I$. -/
theorem lcdStateLeft1D_affine {dx : ℝ} (hdx : dx ≠ 0) {R Rinv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : R * Rinv = 1) (s c : Fin d → ℝ) (j : ℤ) :
    lcdStateLeft1D dx R Rinv (fun k ↦ cellCenter dx k • s + c) j =
      cellRightEdge dx j • s + c := by
  have hGamma : charVar1D Rinv (fun k ↦ cellCenter dx k • s + c) =
      fun k ↦ cellCenter dx k • Rinv.mulVec s + Rinv.mulVec c := by
    ext k i
    simp [charVar1D_def, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [lcdStateLeft1D_def, lcdCharLeft1D_def, hGamma, lcdSlope1D_affine hdx]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hInv,
    Matrix.one_mulVec, cellCenter_def, cellRightEdge_def]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem lcdStateRight1D_affine {dx : ℝ} (hdx : dx ≠ 0) {R Rinv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : R * Rinv = 1) (s c : Fin d → ℝ) (j : ℤ) :
    lcdStateRight1D dx R Rinv (fun k ↦ cellCenter dx k • s + c) j =
      cellRightEdge dx j • s + c := by
  have hGamma : charVar1D Rinv (fun k ↦ cellCenter dx k • s + c) =
      fun k ↦ cellCenter dx k • Rinv.mulVec s + Rinv.mulVec c := by
    ext k i
    simp [charVar1D_def, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [lcdStateRight1D_def, lcdCharRight1D_def, hGamma, lcdSlope1D_affine hdx]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    hInv, Matrix.one_mulVec, cellCenter_def, cellRightEdge_def, Int.cast_add, Int.cast_one]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Componentwise bridge identifying `lcdSlope1D` with `genMinmodSlope 2`. -/
theorem lcdSlope1D_apply_eq_genMinmodSlope (dx : ℝ) (Gamma : ℤ → (Fin d → ℝ)) (k : ℤ)
    (i : Fin d) :
    lcdSlope1D dx Gamma k i =
      genMinmodSlope 2 dx (Gamma (k - 1) i) (Gamma k i) (Gamma (k + 1) i) := by
  rw [lcdSlope1D_def, vecMinmod3_apply, genMinmodSlope_def]
  simp only [Pi.smul_apply, smul_eq_mul, backwardDiff_def, centralDiff_def, forwardDiff_def,
    Pi.sub_apply]
  congr 1 <;> ring

/-- Vector bridge identifying `lcdSlope1D` with `piGenMinmodSlope 2`. -/
theorem lcdSlope1D_eq_piGenMinmodSlope (dx : ℝ) (Gamma : ℤ → (Fin d → ℝ)) (k : ℤ) :
    lcdSlope1D dx Gamma k =
      piGenMinmodSlope 2 dx (Gamma (k - 1)) (Gamma k) (Gamma (k + 1)) := by
  ext i
  exact lcdSlope1D_apply_eq_genMinmodSlope dx Gamma k i

/-- Componentwise bridge identifying `lcdCharLeft1D` at $x_{j+1/2}$ with the right-edge MUSCL
reconstruction `genMusclRightMinus 2` in cell $j$ when $\Delta x > 0$. -/
theorem lcdCharLeft1D_apply_eq_genMusclRightMinus {dx : ℝ} (hdx : 0 < dx)
    (Rinv : Matrix (Fin d) (Fin d) ℝ) (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) (i : Fin d) :
    lcdCharLeft1D dx Rinv Ubar j i =
      genMusclRightMinus 2 (charVar1D Rinv Ubar (j - 1) i) (charVar1D Rinv Ubar j i)
        (charVar1D Rinv Ubar (j + 1) i) := by
  rw [lcdCharLeft1D_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    lcdSlope1D_apply_eq_genMinmodSlope,
    ← genMusclRightMinus_eq_of_genMinmodSlope hdx 2]

/-- Vector bridge identifying `lcdCharLeft1D` with `piGenMusclRightMinus 2` when $\Delta x > 0$. -/
theorem lcdCharLeft1D_eq_piGenMusclRightMinus {dx : ℝ} (hdx : 0 < dx)
    (Rinv : Matrix (Fin d) (Fin d) ℝ) (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) :
    lcdCharLeft1D dx Rinv Ubar j =
      piGenMusclRightMinus 2 (charVar1D Rinv Ubar (j - 1)) (charVar1D Rinv Ubar j)
        (charVar1D Rinv Ubar (j + 1)) := by
  ext i
  exact lcdCharLeft1D_apply_eq_genMusclRightMinus hdx Rinv Ubar j i

/-- Componentwise bridge identifying `lcdCharRight1D` at $x_{j+1/2}$ with the left-edge MUSCL
reconstruction `genMusclLeftPlus 2` in cell $j + 1$ when $\Delta x > 0$. -/
theorem lcdCharRight1D_apply_eq_genMusclLeftPlus {dx : ℝ} (hdx : 0 < dx)
    (Rinv : Matrix (Fin d) (Fin d) ℝ) (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) (i : Fin d) :
    lcdCharRight1D dx Rinv Ubar j i =
      genMusclLeftPlus 2 (charVar1D Rinv Ubar j i) (charVar1D Rinv Ubar (j + 1) i)
        (charVar1D Rinv Ubar (j + 2) i) := by
  rw [lcdCharRight1D_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    lcdSlope1D_apply_eq_genMinmodSlope, add_sub_cancel_right,
    show (j + 1) + 1 = j + 2 by ring, ← genMusclLeftPlus_eq_of_genMinmodSlope hdx 2]

/-- Vector bridge identifying `lcdCharRight1D` with `piGenMusclLeftPlus 2` when $\Delta x > 0$. -/
theorem lcdCharRight1D_eq_piGenMusclLeftPlus {dx : ℝ} (hdx : 0 < dx)
    (Rinv : Matrix (Fin d) (Fin d) ℝ) (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) :
    lcdCharRight1D dx Rinv Ubar j =
      piGenMusclLeftPlus 2 (charVar1D Rinv Ubar j) (charVar1D Rinv Ubar (j + 1))
        (charVar1D Rinv Ubar (j + 2)) := by
  ext i
  exact lcdCharRight1D_apply_eq_genMusclLeftPlus hdx Rinv Ubar j i

/-- Bridge identifying `lcdStateLeft1D` at $x_{j+1/2}$ with `charMusclRightMinus` ($\theta = 2$)
in cell $j$ when $\Delta x > 0$. -/
theorem lcdStateLeft1D_eq_charMusclRightMinus {dx : ℝ} (hdx : 0 < dx)
    (R Rinv : Matrix (Fin d) (Fin d) ℝ) (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) :
    lcdStateLeft1D dx R Rinv Ubar j =
      charMusclRightMinus R Rinv 2 (Ubar (j - 1)) (Ubar j) (Ubar (j + 1)) := by
  rw [lcdStateLeft1D_def, lcdCharLeft1D_eq_piGenMusclRightMinus hdx, charMusclRightMinus_def]
  rfl

/-- Bridge identifying `lcdStateRight1D` at $x_{j+1/2}$ with `charMusclLeftPlus` ($\theta = 2$)
in cell $j + 1$ when $\Delta x > 0$. -/
theorem lcdStateRight1D_eq_charMusclLeftPlus {dx : ℝ} (hdx : 0 < dx)
    (R Rinv : Matrix (Fin d) (Fin d) ℝ) (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) :
    lcdStateRight1D dx R Rinv Ubar j =
      charMusclLeftPlus R Rinv 2 (Ubar j) (Ubar (j + 1)) (Ubar (j + 2)) := by
  rw [lcdStateRight1D_def, lcdCharRight1D_eq_piGenMusclLeftPlus hdx, charMusclLeftPlus_def]
  rfl

/-- Cell-average midpoint conservation in cell $j$: the arithmetic mean of the left-edge state
$\mathbf{U}^+_{j-1/2}$ and right-edge state $\mathbf{U}^-_{j+1/2}$ equals $\overline{\mathbf{U}}_j$
whenever $R R^{-1} = I$. -/
theorem midpoint_lcdStateRight1D_lcdStateLeft1D (dx : ℝ) {R Rinv : Matrix (Fin d) (Fin d) ℝ}
    (hInv : R * Rinv = 1) (Ubar : ℤ → (Fin d → ℝ)) (j : ℤ) :
    (1 / 2 : ℝ) •
        (lcdStateRight1D dx R Rinv Ubar (j - 1) + lcdStateLeft1D dx R Rinv Ubar j) =
      Ubar j := by
  have hchar : (1 / 2 : ℝ) •
      (lcdCharRight1D dx Rinv Ubar (j - 1) + lcdCharLeft1D dx Rinv Ubar j) =
      charVar1D Rinv Ubar j := by
    rw [lcdCharRight1D_def, lcdCharLeft1D_def, sub_add_cancel]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [lcdStateRight1D_def, lcdStateLeft1D_def, ← Matrix.mulVec_add, ← Matrix.mulVec_smul,
    hchar, charVar1D_def, Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]

end Reconstruction1D

end Papers.arxiv_2206_08803
