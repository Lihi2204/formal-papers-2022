module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Masakazu Onitsuka,
   "Hyers-Ulam stability for differential systems with $2\times 2$ constant coefficient matrix",
   arXiv:2203.13065, https://arxiv.org/abs/2203.13065. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2203_13065.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Matrix Exponential Formulas via Putzer's Algorithm and Lower Bounds for HUS Constants

Explicit formulas for $e^{tA}$ in all three spectral regimes (distinct real eigenvalues,
repeated real eigenvalue, complex conjugate eigenvalues) and the sharp lower bound
$K \ge \|A^{-1}\mathbf{e}\|_\infty$ (and $K \ge \|A^{-1}\|_\infty$) on Hyers-Ulam stability
constants.

## Main declarations

- `Papers.«arxiv-2203.13065».exp_smul_distinct_real`: matrix exponential $e^{tA}$ for distinct
  real eigenvalues $\lambda_1 \ne \lambda_2$ (Lemma 2.1, first part).
- `Papers.«arxiv-2203.13065».exp_smul_repeated_real`: matrix exponential $e^{tA}$ for a repeated
  real eigenvalue $\lambda$ (Lemma 2.1, second part).
- `Papers.«arxiv-2203.13065».exp_smul_complex`: matrix exponential $e^{tA}$ for complex
  eigenvalues $\alpha \pm i\beta$ with $\beta \ne 0$ (Lemma 2.1, third part).
- `Papers.«arxiv-2203.13065».husConstant_ge_norm_inv_mulVec_distinct_real`: lower bound
  $K \ge \|A^{-1}\mathbf{e}\|_\infty$ for distinct nonzero real eigenvalues (Lemma 2.2).
- `Papers.«arxiv-2203.13065».husConstant_ge_norm_inv_mulVec_repeated_real`: lower bound
  $K \ge \|A^{-1}\mathbf{e}\|_\infty$ for a repeated nonzero real eigenvalue (Lemma 2.2).
- `Papers.«arxiv-2203.13065».husConstant_ge_norm_inv_mulVec_complex`: lower bound
  $K \ge \|A^{-1}\mathbf{e}\|_\infty$ for complex eigenvalues with $\alpha \ne 0$ (Lemma 2.2).
- `Papers.«arxiv-2203.13065».exists_unit_vec_norm_mulVec_eq`: existence of a unit vector
  attaining the $\ell^\infty$ operator norm of a $2 \times 2$ matrix.
- `Papers.«arxiv-2203.13065».husConstant_ge_norm_inv_of_forall_unit`: lower bound
  $K \ge \|A^{-1}\|_\infty$ from $K \ge \|A^{-1}\mathbf{e}\|_\infty$ on all unit vectors.

## Source correspondence

- `main.tex` (`arXiv:2203.13065`): Lemma `\ref{distinct}`
  (Equations `\eqref{Aformdistinct}`, `\eqref{distinctev}`, `\eqref{Aformrepeat}`,
  `\eqref{repeatev}`, `\eqref{Aformcomplex}`, `\eqref{complexev}`), Lemma `\ref{lower-bound}`.
-/

public section

namespace Papers.arxiv_2203_13065

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Uniqueness characterization of the matrix exponential $e^{tA}$: any matrix-valued function
$M : \mathbb{R} \to M_2(\mathbb{R})$ with $M(0) = I_2$, $M'(t) = A M(t)$, and $A M(t) = M(t) A$
equals $e^{tA}$. -/
private theorem exp_smul_eq_of_hasDerivAt {A : Matrix (Fin 2) (Fin 2) ℝ}
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (h0 : M 0 = 1)
    (hderiv : ∀ t : ℝ, HasDerivAt M (A * M t) t) :
    ∀ t : ℝ, NormedSpace.exp (t • A) = M t := by
  intro t
  let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ NormedSpace.exp ((-s) • A) * M s
  have hΦ : ∀ s : ℝ, HasDerivAt Φ 0 s := by
    intro s
    have hprod := (hasDerivAt_exp_neg_smul A s).mul (hderiv s)
    convert hprod using 1
    · rfl
    · simp only [neg_mul, mul_assoc, neg_add_cancel]
  have hconst : Φ t = Φ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hΦ s).differentiableAt) (fun s ↦ (hΦ s).deriv) t 0
  have h1 : NormedSpace.exp ((-t) • A) * M t = 1 := by
    simpa [Φ, h0] using hconst
  calc
    NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * 1 := by rw [mul_one]
    _ = NormedSpace.exp (t • A) * (NormedSpace.exp ((-t) • A) * M t) := by rw [h1]
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) * M t := by rw [mul_assoc]
    _ = M t := by rw [exp_smul_mul_exp_neg_smul, one_mul]

/-- Entrywise `HasDerivAt` constructor for $2 \times 2$ matrix-valued functions. -/
private theorem hasDerivAt_mat2 {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (h00 : HasDerivAt (fun s ↦ M s 0 0) (M' 0 0) t)
    (h01 : HasDerivAt (fun s ↦ M s 0 1) (M' 0 1) t)
    (h10 : HasDerivAt (fun s ↦ M s 1 0) (M' 1 0) t)
    (h11 : HasDerivAt (fun s ↦ M s 1 1) (M' 1 1) t) :
    HasDerivAt M M' t :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
    fin_cases i <;> fin_cases j <;> assumption

private lemma hasDerivAt_exp_const_mul (r s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (r * u)) (r * Real.exp (r * s)) s := by
  convert (Real.hasDerivAt_exp (r * s)).comp s ((hasDerivAt_id s).const_mul r) using 1
  · rfl
  · ring

private lemma hasDerivAt_cos_const_mul (r s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cos (r * u)) (-Real.sin (r * s) * r) s := by
  convert (Real.hasDerivAt_cos (r * s)).comp s ((hasDerivAt_id s).const_mul r) using 1
  · rfl
  · ring

private lemma hasDerivAt_sin_const_mul (r s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sin (r * u)) (Real.cos (r * s) * r) s := by
  convert (Real.hasDerivAt_sin (r * s)).comp s ((hasDerivAt_id s).const_mul r) using 1
  · rfl
  · ring

/-- Matrix exponential formula (Putzer's algorithm) when $A$ has distinct real eigenvalues
$\lambda_1 \ne \lambda_2$:
$e^{tA} = \frac{1}{\lambda_1 - \lambda_2}
\begin{bmatrix} (a-\lambda_2)e^{\lambda_1 t}+(\lambda_1-a)e^{\lambda_2 t} &
b(e^{\lambda_1 t}-e^{\lambda_2 t}) \\
c(e^{\lambda_1 t}-e^{\lambda_2 t}) &
(\lambda_1-a)e^{\lambda_1 t}+(a-\lambda_2)e^{\lambda_2 t} \end{bmatrix}$. -/
theorem exp_smul_distinct_real {a b c l₁ l₂ : ℝ} (hne : l₁ ≠ l₂)
    (hbc : b * c = (l₁ - a) * (a - l₂)) (t : ℝ) :
    NormedSpace.exp (t • !![a, b; c, l₁ + l₂ - a]) =
      (1 / (l₁ - l₂)) •
        !![(a - l₂) * Real.exp (l₁ * t) + (l₁ - a) * Real.exp (l₂ * t),
           b * (Real.exp (l₁ * t) - Real.exp (l₂ * t));
           c * (Real.exp (l₁ * t) - Real.exp (l₂ * t)),
           (l₁ - a) * Real.exp (l₁ * t) + (a - l₂) * Real.exp (l₂ * t)] := by
  have hsub : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr hne
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, l₁ + l₂ - a]
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    (1 / (l₁ - l₂)) •
      !![(a - l₂) * Real.exp (l₁ * s) + (l₁ - a) * Real.exp (l₂ * s),
         b * (Real.exp (l₁ * s) - Real.exp (l₂ * s));
         c * (Real.exp (l₁ * s) - Real.exp (l₂ * s)),
         (l₁ - a) * Real.exp (l₁ * s) + (a - l₂) * Real.exp (l₂ * s)]
  refine exp_smul_eq_of_hasDerivAt (A := A) (M := M) ?_ ?_ t
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M] <;>
      field_simp
  · intro s
    have he1 := hasDerivAt_exp_const_mul l₁ s
    have he2 := hasDerivAt_exp_const_mul l₂ s
    refine hasDerivAt_mat2 ?_ ?_ ?_ ?_
    · convert (((he1.const_mul (a - l₂)).add (he2.const_mul (l₁ - a))).const_mul
        (1 / (l₁ - l₂))) using 1
      · rfl
      · dsimp [A, M]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        symm
        calc
          1 / (l₁ - l₂) *
              ((a - l₂) * (l₁ * Real.exp (l₁ * s)) + (l₁ - a) * (l₂ * Real.exp (l₂ * s)))
            = 1 / (l₁ - l₂) * ((a * (a - l₂) + (l₁ - a) * (a - l₂)) * Real.exp (l₁ * s) +
                (a * (l₁ - a) - (l₁ - a) * (a - l₂)) * Real.exp (l₂ * s)) := by ring
          _ = 1 / (l₁ - l₂) * ((a * (a - l₂) + b * c) * Real.exp (l₁ * s) +
                (a * (l₁ - a) - b * c) * Real.exp (l₂ * s)) := by rw [← hbc]
          _ = a * (1 / (l₁ - l₂) * ((a - l₂) * Real.exp (l₁ * s) + (l₁ - a) * Real.exp (l₂ * s))) +
                b * (1 / (l₁ - l₂) * (c * (Real.exp (l₁ * s) - Real.exp (l₂ * s)))) := by ring
    · convert ((he1.sub he2).const_mul b |>.const_mul (1 / (l₁ - l₂))) using 1
      · rfl
      · dsimp [A, M]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        ring
    · convert ((he1.sub he2).const_mul c |>.const_mul (1 / (l₁ - l₂))) using 1
      · rfl
      · dsimp [A, M]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        ring
    · convert (((he1.const_mul (l₁ - a)).add (he2.const_mul (a - l₂))).const_mul
        (1 / (l₁ - l₂))) using 1
      · rfl
      · dsimp [A, M]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        symm
        calc
          1 / (l₁ - l₂) *
              ((l₁ - a) * (l₁ * Real.exp (l₁ * s)) + (a - l₂) * (l₂ * Real.exp (l₂ * s)))
            = 1 / (l₁ - l₂) *
                (((l₁ - a) * (a - l₂) + (l₁ + l₂ - a) * (l₁ - a)) * Real.exp (l₁ * s) +
                  (-((l₁ - a) * (a - l₂)) + (l₁ + l₂ - a) * (a - l₂)) * Real.exp (l₂ * s)) := by
              ring
          _ = 1 / (l₁ - l₂) * ((b * c + (l₁ + l₂ - a) * (l₁ - a)) * Real.exp (l₁ * s) +
                (-b * c + (l₁ + l₂ - a) * (a - l₂)) * Real.exp (l₂ * s)) := by rw [← hbc]; ring
          _ = c * (1 / (l₁ - l₂) * (b * (Real.exp (l₁ * s) - Real.exp (l₂ * s)))) +
                (l₁ + l₂ - a) * (1 / (l₁ - l₂) *
                  ((l₁ - a) * Real.exp (l₁ * s) + (a - l₂) * Real.exp (l₂ * s))) := by ring

/-- Spectral projector decomposition $e^{tA} = e^{\lambda_1 t} A_1 + e^{\lambda_2 t} A_2$
for distinct real eigenvalues $\lambda_1 \ne \lambda_2$. -/
theorem exp_smul_distinct_real_split {a b c l₁ l₂ : ℝ} (hne : l₁ ≠ l₂)
    (hbc : b * c = (l₁ - a) * (a - l₂)) (t : ℝ) :
    NormedSpace.exp (t • !![a, b; c, l₁ + l₂ - a]) =
      Real.exp (l₁ * t) • ((1 / (l₁ - l₂)) • !![a - l₂, b; c, l₁ - a]) +
        Real.exp (l₂ * t) • ((1 / (l₁ - l₂)) • !![l₁ - a, -b; -c, a - l₂]) := by
  rw [exp_smul_distinct_real hne hbc t]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply] <;>
    ring

/-- Matrix exponential formula (Putzer's algorithm) when $A$ has a repeated real eigenvalue
$\lambda \in \mathbb{R}$, with
$A = \begin{bmatrix} \lambda - \eta & b \\ c & \lambda + \eta \end{bmatrix}$
and $bc + \eta^2 = 0$:
$e^{tA} = e^{\lambda t} \begin{bmatrix} 1 - \eta t & b t \\ c t & 1 + \eta t \end{bmatrix}$. -/
theorem exp_smul_repeated_real {η b c lam : ℝ} (hbc : b * c + η ^ 2 = 0) (t : ℝ) :
    NormedSpace.exp (t • !![lam - η, b; c, lam + η]) =
      Real.exp (lam * t) • !![1 - η * t, b * t; c * t, 1 + η * t] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![lam - η, b; c, lam + η]
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    Real.exp (lam * s) • !![1 - η * s, b * s; c * s, 1 + η * s]
  refine exp_smul_eq_of_hasDerivAt (A := A) (M := M) ?_ ?_ t
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  · intro s
    have he := hasDerivAt_exp_const_mul lam s
    refine hasDerivAt_mat2 ?_ ?_ ?_ ?_
    · have hd : HasDerivAt (fun u : ℝ ↦ 1 - η * u) (-η) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul η) using 1
        · rfl
        · ring
      convert he.mul hd using 1
      · rfl
      · dsimp [A, M]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        linear_combination Real.exp (lam * s) * s * hbc
    · have hd : HasDerivAt (fun u : ℝ ↦ b * u) b s := by
        convert (hasDerivAt_id s).const_mul b using 1
        · rfl
        · ring
      convert he.mul hd using 1
      · rfl
      · dsimp [A, M]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        ring
    · have hd : HasDerivAt (fun u : ℝ ↦ c * u) c s := by
        convert (hasDerivAt_id s).const_mul c using 1
        · rfl
        · ring
      convert he.mul hd using 1
      · rfl
      · dsimp [A, M]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        ring
    · have hd : HasDerivAt (fun u : ℝ ↦ 1 + η * u) η s := by
        convert (hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).const_mul η) using 1
        · rfl
        · ring
      convert he.mul hd using 1
      · rfl
      · dsimp [A, M]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        linear_combination Real.exp (lam * s) * s * hbc

/-- Matrix exponential formula (Putzer's algorithm) when $A$ has complex conjugate eigenvalues
$\alpha \pm i\beta$ with $\beta \ne 0$, where
$A = \begin{bmatrix} a & b \\ c & 2\alpha - a \end{bmatrix}$ and
$(\alpha - a)^2 + bc + \beta^2 = 0$:
$e^{tA} = e^{\alpha t} \begin{bmatrix} \cos(\beta t) + \frac{a-\alpha}{\beta}\sin(\beta t) &
\frac{b}{\beta}\sin(\beta t) \\
\frac{c}{\beta}\sin(\beta t) &
\cos(\beta t) + \frac{\alpha-a}{\beta}\sin(\beta t) \end{bmatrix}$. -/
theorem exp_smul_complex {a b c α β : ℝ} (hβ : β ≠ 0)
    (hbc : (α - a) ^ 2 + b * c + β ^ 2 = 0) (t : ℝ) :
    NormedSpace.exp (t • !![a, b; c, 2 * α - a]) =
      Real.exp (α * t) •
        !![Real.cos (β * t) + (a - α) / β * Real.sin (β * t), b / β * Real.sin (β * t);
           c / β * Real.sin (β * t),
           Real.cos (β * t) + (α - a) / β * Real.sin (β * t)] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, 2 * α - a]
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    Real.exp (α * s) •
      !![Real.cos (β * s) + (a - α) / β * Real.sin (β * s), b / β * Real.sin (β * s);
         c / β * Real.sin (β * s),
         Real.cos (β * s) + (α - a) / β * Real.sin (β * s)]
  refine exp_smul_eq_of_hasDerivAt (A := A) (M := M) ?_ ?_ t
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  · intro s
    have he := hasDerivAt_exp_const_mul α s
    have hcos := hasDerivAt_cos_const_mul β s
    have hsin := hasDerivAt_sin_const_mul β s
    refine hasDerivAt_mat2 ?_ ?_ ?_ ?_
    · convert he.mul (hcos.add (hsin.const_mul ((a - α) / β))) using 1
      · rfl
      · dsimp [A, M]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        field_simp [hβ]
        linear_combination Real.sin (s * β) * hbc
    · convert he.mul (hsin.const_mul (b / β)) using 1
      · rfl
      · dsimp [A, M]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        field_simp [hβ]
        ring
    · convert he.mul (hsin.const_mul (c / β)) using 1
      · rfl
      · dsimp [A, M]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        field_simp [hβ]
        ring
    · convert he.mul (hcos.add (hsin.const_mul ((α - a) / β))) using 1
      · rfl
      · dsimp [A, M]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.smul_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        field_simp [hβ]
        linear_combination Real.sin (s * β) * hbc

/-- Common reduction for Lemma 2.2: if $A$ is invertible, $\mathbf{e}$ is a unit vector,
$K$ is a Hyers-Ulam stability constant for $A$, and no nonzero $\mathbf{y}_0 \in \mathbb{R}^2$
makes $t \mapsto e^{tA}\mathbf{y}_0$ bounded on $\mathbb{R}$,
then $K \ge \|A^{-1}\mathbf{e}\|_\infty$. -/
private theorem husConstant_ge_norm_inv_mulVec_of_unbounded {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : A.det ≠ 0) {K : ℝ} (hK : IsHUSWithConstant A K)
    {e : Fin 2 → ℝ} (he : ‖e‖ = 1)
    (hunb : ∀ y₀ : Fin 2 → ℝ, y₀ ≠ 0 → ∀ B : ℝ,
      ∃ t : ℝ, B < ‖(NormedSpace.exp (t • A)).mulVec y₀‖) :
    ‖A⁻¹.mulVec e‖ ≤ K := by
  let v : Fin 2 → ℝ := A⁻¹.mulVec e
  let φ : ℝ → (Fin 2 → ℝ) := fun t ↦ (NormedSpace.exp (t • A) - 1).mulVec v
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (A.mulVec ((NormedSpace.exp (t • A)).mulVec v)) t := by
    intro t
    have h1 := hasDerivAt_exp_smul_mulVec A v t
    have h2 : HasDerivAt (fun _ : ℝ ↦ v) 0 t := hasDerivAt_const t v
    convert h1.sub h2 using 1
    · ext s; simp [φ, Matrix.sub_mulVec, Matrix.one_mulVec]
    · simp
  have hφ_pert : IsPerturbedSolution A 1 φ := by
    rw [isPerturbedSolution_def]
    refine ⟨fun t ↦ (hφ_deriv t).differentiableAt, fun t ↦ ?_⟩
    rw [(hφ_deriv t).deriv]
    have h1 : (NormedSpace.exp (t • A)).mulVec v - φ t = v := by
      simp only [φ, Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel]
    have hdiff : A.mulVec ((NormedSpace.exp (t • A)).mulVec v) - A.mulVec (φ t) = e := by
      calc
        A.mulVec ((NormedSpace.exp (t • A)).mulVec v) - A.mulVec (φ t)
          = A.mulVec ((NormedSpace.exp (t • A)).mulVec v - φ t) := (Matrix.mulVec_sub _ _ _).symm
        _ = A.mulVec v := by rw [h1]
        _ = (A * A⁻¹).mulVec e := by simp only [v, Matrix.mulVec_mulVec]
        _ = e := by
          rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    rw [hdiff, he]
  rw [isHUSWithConstant_def] at hK
  obtain ⟨x, hxsol, hxbound⟩ := hK 1 zero_lt_one φ hφ_pert
  let y₀ : Fin 2 → ℝ := v - x 0
  have hy₀ : y₀ = 0 := by
    by_contra hne
    obtain ⟨t, ht⟩ := hunb y₀ hne (K * 1 + ‖v‖)
    have hsub : φ t - x t = (NormedSpace.exp (t • A)).mulVec y₀ - v := by
      rw [isSystemSolution_eq_exp_smul hxsol t]
      simp only [φ, y₀, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
      abel
    have htri : ‖(NormedSpace.exp (t • A)).mulVec y₀‖ ≤ ‖φ t - x t‖ + ‖v‖ := by
      calc
        ‖(NormedSpace.exp (t • A)).mulVec y₀‖
          = ‖((NormedSpace.exp (t • A)).mulVec y₀ - v) + v‖ := by rw [sub_add_cancel]
        _ ≤ ‖(NormedSpace.exp (t • A)).mulVec y₀ - v‖ + ‖v‖ := norm_add_le _ _
        _ = ‖φ t - x t‖ + ‖v‖ := by rw [hsub]
    have hb := hxbound t
    linarith
  have hx0 : x 0 = v := (sub_eq_zero.mp hy₀).symm
  have h0 : φ 0 - x 0 = -v := by
    simp [φ, hx0]
  have hb0 := hxbound 0
  rw [h0, norm_neg, mul_one] at hb0
  exact hb0

/-- Lower bound for Hyers-Ulam stability constants (Lemma 2.2, distinct real eigenvalues):
if $A$ has distinct nonzero real eigenvalues $\lambda_1 > \lambda_2$, then every HUS constant $K$
satisfies $K \ge \|A^{-1}\mathbf{e}\|_\infty$ for every unit vector $\mathbf{e}$. -/
theorem husConstant_ge_norm_inv_mulVec_distinct_real {a b c l₁ l₂ K : ℝ}
    (hgt : l₂ < l₁) (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0)
    (hbc : b * c = (l₁ - a) * (a - l₂))
    (hK : IsHUSWithConstant !![a, b; c, l₁ + l₂ - a] K)
    {e : Fin 2 → ℝ} (he : ‖e‖ = 1) :
    ‖(!![a, b; c, l₁ + l₂ - a])⁻¹.mulVec e‖ ≤ K := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, l₁ + l₂ - a]
  have hdet : A.det = l₁ * l₂ := by
    simp only [A, Matrix.det_fin_two_of]
    linear_combination -hbc
  have hdet0 : A.det ≠ 0 := by rw [hdet]; exact mul_ne_zero hl₁ hl₂
  refine husConstant_ge_norm_inv_mulVec_of_unbounded hdet0 hK he fun y₀ hy₀ B ↦ ?_
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / (l₁ - l₂)) • !![a - l₂, b; c, l₁ - a]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / (l₁ - l₂)) • !![l₁ - a, -b; -c, a - l₂]
  have hsub : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr hgt.ne'
  have hsub_pos : 0 < l₁ - l₂ := sub_pos.mpr hgt
  have hsum : A₁ + A₂ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₁, A₂] <;>
      field_simp [hsub] <;> ring
  have hexp_mat : ∀ t : ℝ, NormedSpace.exp (t • A) =
      Real.exp (l₁ * t) • A₁ + Real.exp (l₂ * t) • A₂ :=
    fun t ↦ exp_smul_distinct_real_split hgt.ne' hbc t
  have hexp : ∀ t : ℝ, (NormedSpace.exp (t • A)).mulVec y₀ =
      Real.exp (l₁ * t) • (A₁.mulVec y₀) + Real.exp (l₂ * t) • (A₂.mulVec y₀) := by
    intro t
    calc
      (NormedSpace.exp (t • A)).mulVec y₀
        = (Real.exp (l₁ * t) • A₁ + Real.exp (l₂ * t) • A₂).mulVec y₀ := by rw [hexp_mat t]
      _ = (Real.exp (l₁ * t) • A₁).mulVec y₀ + (Real.exp (l₂ * t) • A₂).mulVec y₀ :=
          Matrix.add_mulVec _ _ _
      _ = Real.exp (l₁ * t) • (A₁.mulVec y₀) + Real.exp (l₂ * t) • (A₂.mulVec y₀) := by
          rw [Matrix.smul_mulVec (Real.exp (l₁ * t)), Matrix.smul_mulVec (Real.exp (l₂ * t))]
  by_cases hpos : 0 < l₁
  · by_cases h1 : A₁.mulVec y₀ = 0
    · have h2 : A₂.mulVec y₀ ≠ 0 := by
        intro h2
        apply hy₀
        calc
          y₀ = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec y₀ := (Matrix.one_mulVec y₀).symm
          _ = (A₁ + A₂).mulVec y₀ := by rw [hsum]
          _ = A₁.mulVec y₀ + A₂.mulVec y₀ := Matrix.add_mulVec A₁ A₂ y₀
          _ = 0 := by rw [h1, h2, add_zero]
      have hn2 : 0 < ‖A₂.mulVec y₀‖ := norm_pos_iff.mpr h2
      rcases lt_trichotomy l₂ 0 with h2neg | rfl | h2pos
      · obtain ⟨R, hR⟩ := exists_nat_gt ((max B 0 + 1) / ((-l₂) * ‖A₂.mulVec y₀‖))
        refine ⟨-(R : ℝ), ?_⟩
        rw [hexp, h1, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        have harg : ((-l₂) * (R : ℝ)) + 1 ≤ Real.exp ((-l₂) * (R : ℝ)) :=
          Real.add_one_le_exp _
        have hmul : max B 0 + 1 < (R : ℝ) * ((-l₂) * ‖A₂.mulVec y₀‖) :=
          (div_lt_iff₀ (mul_pos (neg_pos.mpr h2neg) hn2)).mp hR
        have hexpeq : l₂ * -(R : ℝ) = (-l₂) * (R : ℝ) := by ring
        rw [hexpeq]
        nlinarith [le_max_left B 0]
      · exact False.elim (hl₂ rfl)
      · obtain ⟨R, hR⟩ := exists_nat_gt ((max B 0 + 1) / (l₂ * ‖A₂.mulVec y₀‖))
        refine ⟨(R : ℝ), ?_⟩
        rw [hexp, h1, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        have harg : l₂ * (R : ℝ) + 1 ≤ Real.exp (l₂ * (R : ℝ)) :=
          Real.add_one_le_exp _
        have hmul : max B 0 + 1 < (R : ℝ) * (l₂ * ‖A₂.mulVec y₀‖) :=
          (div_lt_iff₀ (mul_pos h2pos hn2)).mp hR
        nlinarith [le_max_left B 0]
    · have hn1 : 0 < ‖A₁.mulVec y₀‖ := norm_pos_iff.mpr h1
      obtain ⟨R, hR⟩ := exists_nat_gt
        (max ((2 * ‖A₂.mulVec y₀‖) / ((l₁ - l₂) * ‖A₁.mulVec y₀‖))
          ((2 * (max B 0 + 1)) / (l₁ * ‖A₁.mulVec y₀‖)))
      refine ⟨(R : ℝ), ?_⟩
      rw [hexp]
      have hR1 : (2 * ‖A₂.mulVec y₀‖) / ((l₁ - l₂) * ‖A₁.mulVec y₀‖) < (R : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) hR
      have hR2 : (2 * (max B 0 + 1)) / (l₁ * ‖A₁.mulVec y₀‖) < (R : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hR
      have hdom : Real.exp (l₂ * (R : ℝ)) * ‖A₂.mulVec y₀‖ ≤
          (1 / 2) * (Real.exp (l₁ * (R : ℝ)) * ‖A₁.mulVec y₀‖) := by
        have hlin : (l₁ - l₂) * (R : ℝ) + 1 ≤ Real.exp ((l₁ - l₂) * (R : ℝ)) :=
          Real.add_one_le_exp _
        have hmul : 2 * ‖A₂.mulVec y₀‖ < (R : ℝ) * ((l₁ - l₂) * ‖A₁.mulVec y₀‖) :=
          (div_lt_iff₀ (mul_pos hsub_pos hn1)).mp hR1
        have hgap : 2 * ‖A₂.mulVec y₀‖ ≤ Real.exp ((l₁ - l₂) * (R : ℝ)) * ‖A₁.mulVec y₀‖ := by
          nlinarith [norm_nonneg (A₂.mulVec y₀)]
        have hexp_split : Real.exp (l₁ * (R : ℝ)) =
            Real.exp (l₂ * (R : ℝ)) * Real.exp ((l₁ - l₂) * (R : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp_split]
        nlinarith [Real.exp_pos (l₂ * (R : ℝ))]
      have htri : (1 / 2) * (Real.exp (l₁ * (R : ℝ)) * ‖A₁.mulVec y₀‖) ≤
          ‖Real.exp (l₁ * (R : ℝ)) • (A₁.mulVec y₀) +
            Real.exp (l₂ * (R : ℝ)) • (A₂.mulVec y₀)‖ := by
        have hle := norm_add_le
          (Real.exp (l₁ * (R : ℝ)) • (A₁.mulVec y₀) + Real.exp (l₂ * (R : ℝ)) • (A₂.mulVec y₀))
          (-(Real.exp (l₂ * (R : ℝ)) • (A₂.mulVec y₀)))
        rw [add_neg_cancel_right, norm_neg, norm_smul, norm_smul,
          Real.norm_of_nonneg (Real.exp_nonneg _),
          Real.norm_of_nonneg (Real.exp_nonneg _)] at hle
        linarith
      have harg : l₁ * (R : ℝ) + 1 ≤ Real.exp (l₁ * (R : ℝ)) := Real.add_one_le_exp _
      have hmul : 2 * (max B 0 + 1) < (R : ℝ) * (l₁ * ‖A₁.mulVec y₀‖) :=
        (div_lt_iff₀ (mul_pos hpos hn1)).mp hR2
      have hnn : 0 ≤ max B 0 + 1 := by linarith [le_max_right B 0]
      nlinarith [le_max_left B 0, hnn]
  · have h1neg : l₁ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hl₁
    have h2neg : l₂ < 0 := hgt.trans h1neg
    by_cases h2 : A₂.mulVec y₀ = 0
    · have h1 : A₁.mulVec y₀ ≠ 0 := by
        intro h1
        apply hy₀
        calc
          y₀ = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec y₀ := (Matrix.one_mulVec y₀).symm
          _ = (A₁ + A₂).mulVec y₀ := by rw [hsum]
          _ = A₁.mulVec y₀ + A₂.mulVec y₀ := Matrix.add_mulVec A₁ A₂ y₀
          _ = 0 := by rw [h1, h2, add_zero]
      have hn1 : 0 < ‖A₁.mulVec y₀‖ := norm_pos_iff.mpr h1
      obtain ⟨R, hR⟩ := exists_nat_gt ((max B 0 + 1) / ((-l₁) * ‖A₁.mulVec y₀‖))
      refine ⟨-(R : ℝ), ?_⟩
      rw [hexp, h2, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have harg : (-l₁) * (R : ℝ) + 1 ≤ Real.exp ((-l₁) * (R : ℝ)) :=
        Real.add_one_le_exp _
      have hmul : max B 0 + 1 < (R : ℝ) * ((-l₁) * ‖A₁.mulVec y₀‖) :=
        (div_lt_iff₀ (mul_pos (neg_pos.mpr h1neg) hn1)).mp hR
      have hexpeq : l₁ * -(R : ℝ) = (-l₁) * (R : ℝ) := by ring
      rw [hexpeq]
      nlinarith [le_max_left B 0]
    · have hn2 : 0 < ‖A₂.mulVec y₀‖ := norm_pos_iff.mpr h2
      obtain ⟨R, hR⟩ := exists_nat_gt
        (max ((2 * ‖A₁.mulVec y₀‖) / ((l₁ - l₂) * ‖A₂.mulVec y₀‖))
          ((2 * (max B 0 + 1)) / ((-l₂) * ‖A₂.mulVec y₀‖)))
      refine ⟨-(R : ℝ), ?_⟩
      rw [hexp]
      have hR1 : (2 * ‖A₁.mulVec y₀‖) / ((l₁ - l₂) * ‖A₂.mulVec y₀‖) < (R : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) hR
      have hR2 : (2 * (max B 0 + 1)) / ((-l₂) * ‖A₂.mulVec y₀‖) < (R : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hR
      have hdom : Real.exp (l₁ * -(R : ℝ)) * ‖A₁.mulVec y₀‖ ≤
          (1 / 2) * (Real.exp ((-l₂) * (R : ℝ)) * ‖A₂.mulVec y₀‖) := by
        have hlin : (l₁ - l₂) * (R : ℝ) + 1 ≤ Real.exp ((l₁ - l₂) * (R : ℝ)) :=
          Real.add_one_le_exp _
        have hmul : 2 * ‖A₁.mulVec y₀‖ < (R : ℝ) * ((l₁ - l₂) * ‖A₂.mulVec y₀‖) :=
          (div_lt_iff₀ (mul_pos hsub_pos hn2)).mp hR1
        have hgap : 2 * ‖A₁.mulVec y₀‖ ≤ Real.exp ((l₁ - l₂) * (R : ℝ)) * ‖A₂.mulVec y₀‖ := by
          nlinarith [norm_nonneg (A₁.mulVec y₀)]
        have hexp_split : Real.exp ((-l₂) * (R : ℝ)) =
            Real.exp (l₁ * -(R : ℝ)) * Real.exp ((l₁ - l₂) * (R : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp_split]
        nlinarith [Real.exp_pos (l₁ * -(R : ℝ))]
      have htri : (1 / 2) * (Real.exp ((-l₂) * (R : ℝ)) * ‖A₂.mulVec y₀‖) ≤
          ‖Real.exp (l₁ * -(R : ℝ)) • (A₁.mulVec y₀) +
            Real.exp (l₂ * -(R : ℝ)) • (A₂.mulVec y₀)‖ := by
        have hle := norm_add_le
          (Real.exp (l₁ * -(R : ℝ)) • (A₁.mulVec y₀) + Real.exp (l₂ * -(R : ℝ)) • (A₂.mulVec y₀))
          (-(Real.exp (l₁ * -(R : ℝ)) • (A₁.mulVec y₀)))
        rw [add_neg_cancel_comm, norm_neg, norm_smul, norm_smul,
          Real.norm_of_nonneg (Real.exp_nonneg _),
          Real.norm_of_nonneg (Real.exp_nonneg _)] at hle
        have hexpeq : l₂ * -(R : ℝ) = (-l₂) * (R : ℝ) := by ring
        rw [hexpeq] at hle ⊢
        linarith
      have harg : (-l₂) * (R : ℝ) + 1 ≤ Real.exp ((-l₂) * (R : ℝ)) := Real.add_one_le_exp _
      have hmul : 2 * (max B 0 + 1) < (R : ℝ) * ((-l₂) * ‖A₂.mulVec y₀‖) :=
        (div_lt_iff₀ (mul_pos (neg_pos.mpr h2neg) hn2)).mp hR2
      have hnn : 0 ≤ max B 0 + 1 := by linarith [le_max_right B 0]
      nlinarith [le_max_left B 0, hnn]

/-- Lower bound for Hyers-Ulam stability constants (Lemma 2.2, repeated real eigenvalue):
if $A$ has a repeated nonzero real eigenvalue $\lambda$, then every HUS constant $K$
satisfies $K \ge \|A^{-1}\mathbf{e}\|_\infty$ for every unit vector $\mathbf{e}$. -/
theorem husConstant_ge_norm_inv_mulVec_repeated_real {η b c lam K : ℝ}
    (hlam : lam ≠ 0) (hbc : b * c + η ^ 2 = 0)
    (hK : IsHUSWithConstant !![lam - η, b; c, lam + η] K)
    {e : Fin 2 → ℝ} (he : ‖e‖ = 1) :
    ‖(!![lam - η, b; c, lam + η])⁻¹.mulVec e‖ ≤ K := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![lam - η, b; c, lam + η]
  have hdet : A.det = lam ^ 2 := by
    simp only [A, Matrix.det_fin_two_of]
    linear_combination -hbc
  have hdet0 : A.det ≠ 0 := by rw [hdet]; exact pow_ne_zero 2 hlam
  refine husConstant_ge_norm_inv_mulVec_of_unbounded hdet0 hK he fun y₀ hy₀ B ↦ ?_
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![-η, b; c, η]
  have hexp : ∀ t : ℝ, (NormedSpace.exp (t • A)).mulVec y₀ =
      Real.exp (lam * t) • (y₀ + t • (N.mulVec y₀)) := by
    intro t
    rw [exp_smul_repeated_real hbc t, Matrix.smul_mulVec]
    congr 1
    ext i
    fin_cases i <;>
      simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  have hsign : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ 0 < lam * sgn := by
    rcases lt_trichotomy lam 0 with hneg | rfl | hpos
    · exact ⟨-1, Or.inr rfl, by nlinarith⟩
    · exact False.elim (hlam rfl)
    · exact ⟨1, Or.inl rfl, by nlinarith⟩
  obtain ⟨sgn, hsgn, hlamsgn⟩ := hsign
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> simp
  by_cases hNy : N.mulVec y₀ = 0
  · have hny0 : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
    obtain ⟨R, hR⟩ := exists_nat_gt ((max B 0 + 1) / ((lam * sgn) * ‖y₀‖))
    refine ⟨sgn * (R : ℝ), ?_⟩
    rw [hexp, hNy, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have harg : (lam * sgn) * (R : ℝ) + 1 ≤ Real.exp ((lam * sgn) * (R : ℝ)) :=
      Real.add_one_le_exp _
    have hmul : max B 0 + 1 < (R : ℝ) * ((lam * sgn) * ‖y₀‖) :=
      (div_lt_iff₀ (mul_pos hlamsgn hny0)).mp hR
    have hexpeq : lam * (sgn * (R : ℝ)) = (lam * sgn) * (R : ℝ) := by ring
    rw [hexpeq]
    nlinarith [le_max_left B 0]
  · have hnNy : 0 < ‖N.mulVec y₀‖ := norm_pos_iff.mpr hNy
    obtain ⟨R, hR⟩ := exists_nat_gt ((max B 0 + 1 + ‖y₀‖) / ‖N.mulVec y₀‖)
    refine ⟨sgn * (R : ℝ), ?_⟩
    rw [hexp, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp_ge : 1 ≤ Real.exp (lam * (sgn * (R : ℝ))) :=
      Real.one_le_exp (by nlinarith)
    have hvec : max B 0 + 1 ≤ ‖y₀ + (sgn * (R : ℝ)) • (N.mulVec y₀)‖ := by
      have htri : ‖(sgn * (R : ℝ)) • (N.mulVec y₀)‖ - ‖y₀‖ ≤
          ‖y₀ + (sgn * (R : ℝ)) • (N.mulVec y₀)‖ := by
        have hcancel : (y₀ + (sgn * (R : ℝ)) • (N.mulVec y₀)) + -y₀ =
            (sgn * (R : ℝ)) • (N.mulVec y₀) := by abel
        have hle := norm_add_le (y₀ + (sgn * (R : ℝ)) • (N.mulVec y₀)) (-y₀)
        rw [hcancel, norm_neg] at hle
        linarith
      rw [norm_smul, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul,
        abs_of_nonneg (Nat.cast_nonneg R)] at htri
      have hmul : max B 0 + 1 + ‖y₀‖ < (R : ℝ) * ‖N.mulVec y₀‖ :=
        (div_lt_iff₀ hnNy).mp hR
      linarith
    have hnonneg : 0 ≤ max B 0 + 1 := by linarith [le_max_right B 0]
    nlinarith [le_max_left B 0, hnonneg]

/-- Lower bound for Hyers-Ulam stability constants (Lemma 2.2, complex eigenvalues):
if $A$ has complex conjugate eigenvalues $\alpha \pm i\beta$ with $\alpha \ne 0$ and $\beta \ne 0$,
then every HUS constant $K$ satisfies $K \ge \|A^{-1}\mathbf{e}\|_\infty$ for every unit vector
$\mathbf{e}$. -/
theorem husConstant_ge_norm_inv_mulVec_complex {a b c α β K : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hbc : (α - a) ^ 2 + b * c + β ^ 2 = 0)
    (hK : IsHUSWithConstant !![a, b; c, 2 * α - a] K)
    {e : Fin 2 → ℝ} (he : ‖e‖ = 1) :
    ‖(!![a, b; c, 2 * α - a])⁻¹.mulVec e‖ ≤ K := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, 2 * α - a]
  have hdet : A.det = α ^ 2 + β ^ 2 := by
    simp only [A, Matrix.det_fin_two_of]
    linear_combination -hbc
  have hdet0 : A.det ≠ 0 := by rw [hdet]; positivity
  refine husConstant_ge_norm_inv_mulVec_of_unbounded hdet0 hK he fun y₀ hy₀ B ↦ ?_
  have hny0 : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  have hsign : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ 0 < α * sgn := by
    rcases lt_trichotomy α 0 with hneg | rfl | hpos
    · exact ⟨-1, Or.inr rfl, by nlinarith⟩
    · exact False.elim (hα rfl)
    · exact ⟨1, Or.inl rfl, by nlinarith⟩
  obtain ⟨sgn, hsgn, hαsgn⟩ := hsign
  let step : ℝ := 2 * Real.pi / β
  have hstep_ne : step ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hβ
  have hα_step : 0 < α * (sgn * step) ∨ 0 < α * (-sgn * step) := by
    rcases lt_trichotomy step 0 with hsneg | hs0 | hspos
    · right; nlinarith
    · exact False.elim (hstep_ne hs0)
    · left; nlinarith
  obtain ⟨s₀, hs₀_eq, hαs₀⟩ : ∃ s₀ : ℝ, (s₀ = sgn * step ∨ s₀ = -sgn * step) ∧ 0 < α * s₀ := by
    rcases hα_step with h1 | h2
    · exact ⟨sgn * step, Or.inl rfl, h1⟩
    · exact ⟨-sgn * step, Or.inr rfl, h2⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((max B 0 + 1) / ((α * s₀) * ‖y₀‖))
  let t : ℝ := (n : ℝ) * s₀
  refine ⟨t, ?_⟩
  have hβt : β * t = ((2 * n : ℕ) : ℝ) * Real.pi ∨ β * t = -(((2 * n : ℕ) : ℝ) * Real.pi) := by
    rcases hs₀_eq with rfl | rfl <;> rcases hsgn with rfl | rfl
    · left; simp only [t, step, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hβ]
    · right; simp only [t, step, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hβ]
    · right; simp only [t, step, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hβ]
    · left; simp only [t, step, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hβ]
  have hsin0 : Real.sin (β * t) = 0 := by
    rcases hβt with h1 | h2
    · rw [h1, Real.sin_nat_mul_pi]
    · rw [h2, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
  have hcos1 : Real.cos (β * t) = 1 := by
    rcases hβt with h1 | h2
    · rw [h1, Real.cos_nat_mul_pi, Even.neg_one_pow (even_two_mul n)]
    · rw [h2, Real.cos_neg, Real.cos_nat_mul_pi, Even.neg_one_pow (even_two_mul n)]
  have hexp : (NormedSpace.exp (t • A)).mulVec y₀ = Real.exp (α * t) • y₀ := by
    rw [exp_smul_complex hβ hbc t]
    ext i
    fin_cases i <;>
      simp [hsin0, hcos1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hexp, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have harg : (α * s₀) * (n : ℝ) + 1 ≤ Real.exp ((α * s₀) * (n : ℝ)) :=
    Real.add_one_le_exp _
  have hmul : max B 0 + 1 < (n : ℝ) * ((α * s₀) * ‖y₀‖) :=
    (div_lt_iff₀ (mul_pos hαs₀ hny0)).mp hn
  have hexpeq : α * t = (α * s₀) * (n : ℝ) := by simp only [t]; ring
  rw [hexpeq]
  nlinarith [le_max_left B 0]

/-- Existence of a unit vector $\mathbf{e} \in \mathbb{R}^2$ ($\|\mathbf{e}\|_\infty = 1$)
attaining the $\ell^\infty$ operator norm $\|M\|_\infty = \|M\mathbf{e}\|_\infty$ for any
$2 \times 2$ real matrix $M$. -/
theorem exists_unit_vec_norm_mulVec_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ e : Fin 2 → ℝ, ‖e‖ = 1 ∧ ‖M.mulVec e‖ = ‖M‖ := by
  let s0 : ℝ := if 0 ≤ M 0 0 then 1 else -1
  let s1 : ℝ := if 0 ≤ M 0 1 then 1 else -1
  let t0 : ℝ := if 0 ≤ M 1 0 then 1 else -1
  let t1 : ℝ := if 0 ≤ M 1 1 then 1 else -1
  have hs0 : M 0 0 * s0 = |M 0 0| ∧ |s0| = 1 := by
    dsimp [s0]; split_ifs with h
    · exact ⟨by rw [mul_one, abs_of_nonneg h], abs_one⟩
    · exact ⟨by rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)], by simp⟩
  have hs1 : M 0 1 * s1 = |M 0 1| ∧ |s1| = 1 := by
    dsimp [s1]; split_ifs with h
    · exact ⟨by rw [mul_one, abs_of_nonneg h], abs_one⟩
    · exact ⟨by rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)], by simp⟩
  have ht0 : M 1 0 * t0 = |M 1 0| ∧ |t0| = 1 := by
    dsimp [t0]; split_ifs with h
    · exact ⟨by rw [mul_one, abs_of_nonneg h], abs_one⟩
    · exact ⟨by rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)], by simp⟩
  have ht1 : M 1 1 * t1 = |M 1 1| ∧ |t1| = 1 := by
    dsimp [t1]; split_ifs with h
    · exact ⟨by rw [mul_one, abs_of_nonneg h], abs_one⟩
    · exact ⟨by rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)], by simp⟩
  by_cases hrow : |M 1 0| + |M 1 1| ≤ |M 0 0| + |M 0 1|
  · have hnorm : ‖(![s0, s1] : Fin 2 → ℝ)‖ = 1 := by
      rw [norm_vec2_eq]; simp [hs0.2, hs1.2]
    refine ⟨![s0, s1], hnorm, ?_⟩
    apply le_antisymm
    · exact (Matrix.linfty_opNorm_mulVec M ![s0, s1]).trans_eq (by rw [hnorm, mul_one])
    · rw [linfty_norm_mat2_eq, max_eq_left hrow, norm_vec2_eq]
      refine le_max_of_le_left ?_
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hs0.1, hs1.1]
      exact le_abs_self _
  · have hnorm : ‖(![t0, t1] : Fin 2 → ℝ)‖ = 1 := by
      rw [norm_vec2_eq]; simp [ht0.2, ht1.2]
    refine ⟨![t0, t1], hnorm, ?_⟩
    apply le_antisymm
    · exact (Matrix.linfty_opNorm_mulVec M ![t0, t1]).trans_eq (by rw [hnorm, mul_one])
    · rw [linfty_norm_mat2_eq, max_eq_right (le_of_not_ge hrow), norm_vec2_eq]
      refine le_max_of_le_right ?_
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, ht0.1, ht1.1]
      exact le_abs_self _

/-- Lower bound $\|A^{-1}\|_\infty \le K$ for any Hyers-Ulam stability constant $K$ when the
lower bound $\|A^{-1}\mathbf{e}\|_\infty \le K$ holds for all unit vectors $\mathbf{e}$. -/
theorem husConstant_ge_norm_inv_of_forall_unit {A : Matrix (Fin 2) (Fin 2) ℝ} {K : ℝ}
    (hunit : ∀ e : Fin 2 → ℝ, ‖e‖ = 1 → ‖A⁻¹.mulVec e‖ ≤ K) :
    ‖A⁻¹‖ ≤ K := by
  obtain ⟨e, he, hmul⟩ := exists_unit_vec_norm_mulVec_eq A⁻¹
  rw [← hmul]
  exact hunit e he

end Papers.arxiv_2203_13065

end
