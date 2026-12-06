module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yingnan Cui and Anuradha M. Annaswamy, "Accelerated Performance and Accelerated Learning with
Discrete-Time High-Order Tuners", arXiv:2203.16438, https://arxiv.org/abs/2203.16438. Original
paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Control.PersistentExcitation
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Statement and Normalized Gradient Descent Formulation

This module formalizes Section 2 (*Problem Statement*) of Yingnan Cui and Anuradha M. Annaswamy,
"Accelerated Performance and Accelerated Learning with Discrete-Time High-Order Tuners"
(`arXiv:2203.16438`), covering the discrete-time nonlinear plant model, linear regression
parameterization, prediction error, squared loss and its Fréchet derivative, normalized gradient
descent stability, and compiled-source notation discrepancies in Section 2.

## Main declarations

- **Discrete-time nonlinear plant model**: `Papers.arxiv_2203_16438.plantOutputLag`,
  `Papers.arxiv_2203_16438.plantOutputLag_def`, `Papers.arxiv_2203_16438.plantOutputLag_apply`,
  `Papers.arxiv_2203_16438.plantInputLag`, `Papers.arxiv_2203_16438.plantInputLag_def`,
  `Papers.arxiv_2203_16438.plantInputLag_apply`, `Papers.arxiv_2203_16438.plantRegressor`,
  `Papers.arxiv_2203_16438.plantRegressor_def`, `Papers.arxiv_2203_16438.plantRegressor_apply`,
  `Papers.arxiv_2203_16438.plantParam`, `Papers.arxiv_2203_16438.plantParam_def`,
  `Papers.arxiv_2203_16438.plantParam_apply`, `Papers.arxiv_2203_16438.errataPlantParam`,
  `Papers.arxiv_2203_16438.errataPlantParam_def`,
  `Papers.arxiv_2203_16438.errataPlantParam_apply`,
  `Papers.arxiv_2203_16438.plant_eq_inner_plantRegressor`,
  `Papers.arxiv_2203_16438.errata_plant_sign_discrepancy`,
  `Papers.arxiv_2203_16438.memℓp_infty_plantRegressor_of_bibo`.
- **Linear regression, prediction error, squared loss, and gradient**:
  `Papers.arxiv_2203_16438.linearOutput`, `Papers.arxiv_2203_16438.linearOutput_def`,
  `Papers.arxiv_2203_16438.linearOutput_apply`, `Papers.arxiv_2203_16438.outputEstimate`,
  `Papers.arxiv_2203_16438.outputEstimate_def`, `Papers.arxiv_2203_16438.outputEstimate_apply`,
  `Papers.arxiv_2203_16438.paramError`, `Papers.arxiv_2203_16438.paramError_def`,
  `Papers.arxiv_2203_16438.paramError_apply`, `Papers.arxiv_2203_16438.predError`,
  `Papers.arxiv_2203_16438.predError_def`, `Papers.arxiv_2203_16438.predError_apply`,
  `Papers.arxiv_2203_16438.predError_eq_sub`, `Papers.arxiv_2203_16438.sqLoss`,
  `Papers.arxiv_2203_16438.sqLoss_def`, `Papers.arxiv_2203_16438.sqLoss_apply`,
  `Papers.arxiv_2203_16438.sqLoss_nonneg`, `Papers.arxiv_2203_16438.sqLossGrad`,
  `Papers.arxiv_2203_16438.sqLossGrad_def`, `Papers.arxiv_2203_16438.sqLossGrad_apply`,
  `Papers.arxiv_2203_16438.inner_sub_sqLossGrad`, `Papers.arxiv_2203_16438.norm_sqLossGrad_sq`,
  `Papers.arxiv_2203_16438.hasFDerivAt_sqLoss`.
- **Normalized gradient descent**: `Papers.arxiv_2203_16438.ngdStep`,
  `Papers.arxiv_2203_16438.ngdStep_def`, `Papers.arxiv_2203_16438.ngdStep_apply`,
  `Papers.arxiv_2203_16438.ngdTrajectory`, `Papers.arxiv_2203_16438.ngdTrajectory_zero`,
  `Papers.arxiv_2203_16438.ngdTrajectory_succ`, `Papers.arxiv_2203_16438.ngdStep_norm_sq_sub`,
  `Papers.arxiv_2203_16438.ngdStep_norm_sq_le`,
  `Papers.arxiv_2203_16438.ngdTrajectory_memℓp_infty`.
- **Literal PE index discrepancy witness**: `Papers.arxiv_2203_16438.errataBrokenPe`,
  `Papers.arxiv_2203_16438.errataBrokenPe_def`, `Papers.arxiv_2203_16438.errataBrokenPe_iff`,
  `Papers.arxiv_2203_16438.not_errataBrokenPe_of_two_orthonormal`.

## Source correspondence

Anchored to `main.tex`:

- **Discrete-time nonlinear plant model**: `Eqs. (1)–(2)` (`main.tex:112-121`):
  `Papers.arxiv_2203_16438.plantOutputLag`, `Papers.arxiv_2203_16438.plantInputLag`,
  `Papers.arxiv_2203_16438.plantRegressor`, `Papers.arxiv_2203_16438.plantParam`,
  `Papers.arxiv_2203_16438.plant_eq_inner_plantRegressor`,
  and `Papers.arxiv_2203_16438.memℓp_infty_plantRegressor_of_bibo`.
- **Linear regression, prediction error, squared loss, and gradient**: `Eqs. (3)–(5)`
  (`main.tex:122-137`): `Papers.arxiv_2203_16438.linearOutput`,
  `Papers.arxiv_2203_16438.outputEstimate`, `Papers.arxiv_2203_16438.paramError`,
  `Papers.arxiv_2203_16438.predError`, `Papers.arxiv_2203_16438.sqLoss`,
  `Papers.arxiv_2203_16438.sqLossGrad`, and `Papers.arxiv_2203_16438.hasFDerivAt_sqLoss`.
- **Normalized gradient descent**: `Eq. (6)` (`main.tex:139-143`):
  `Papers.arxiv_2203_16438.ngdStep`, `Papers.arxiv_2203_16438.ngdTrajectory`,
  `Papers.arxiv_2203_16438.ngdStep_norm_sq_sub`, `Papers.arxiv_2203_16438.ngdStep_norm_sq_le`,
  and `Papers.arxiv_2203_16438.ngdTrajectory_memℓp_infty`.
- **Persistent excitation**: `Definition 2.1` / `Eq. (7)` (`main.tex:145-152`):
  `Optimization.IsPersistentlyExciting` (repaired window summand `|⟪φ i, w⟫_ℝ|`), contrasted with
  the literal printed condition `Papers.arxiv_2203_16438.errataBrokenPe`.
- **Sequence spaces**: `Definition 2.2` / `Eqs. (8)–(9)` (`main.tex:153-164`): standard `Memℓp`
  membership (`Memℓp · ∞`).

## Formalization Notes

1. In `Eqs. (1)–(2)` (`main.tex:112-121`), `Eq. (1)` writes `-∑_{i=1}^n a_i^* y_{k-i}` while the
   accompanying parameter vector below `Eq. (2)` lists `+a_1^*, ..., +a_n^*` rather than
   `-a_1^*, ..., -a_n^*` (and writes `c_\ell^*` for the last entry `c_p^*`).
   `Papers.arxiv_2203_16438.plantParam` negates the `a` block to make `y_k = ⟪φ_k, θ^*⟫` hold,
   while `Papers.arxiv_2203_16438.errata_plant_sign_discrepancy` exhibits the sign mismatch
   against `Papers.arxiv_2203_16438.errataPlantParam`.
2. In `Definition 2.1` / `Eq. (7)` (`main.tex:145-152`), the summand is printed as `‖\phi_k^\top w‖`
   with index `k` instead of the summation index `i` (and on `ℝ^n` instead of the regressor
   dimension `n + m + p`). `Papers.arxiv_2203_16438.not_errataBrokenPe_of_two_orthonormal` proves
   that the literal `φ_k`-indexed inequality `Papers.arxiv_2203_16438.errataBrokenPe` is
   unsatisfiable in every inner product space admitting two orthonormal vectors.
3. In `Definition 2.2` / `Eq. (8)` (`main.tex:153-158`), the printed `\ell_p` norm symbol reads
   `‖ξ‖_∞` instead of `‖ξ‖_p`.
-/

public section

open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2203_16438

/-! ### 1. Discrete-time nonlinear plant model -/

section PlantModel

/-- Output lag vector `z_{k-1} = [y_{k-1}, ..., y_{k-n}]ᵀ` in `EuclideanSpace ℝ (Fin n)`
collecting the `n` past plant outputs preceding step `k : ℤ`. -/
@[nolint defsWithUnderscore]
def plantOutputLag {n : ℕ} (y : ℤ → ℝ) (k : ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ y (k - ((i : ℕ) + 1 : ℤ))

/-- Definitional equality for `Papers.arxiv_2203_16438.plantOutputLag`. -/
theorem plantOutputLag_def {n : ℕ} (y : ℤ → ℝ) (k : ℤ) :
    plantOutputLag y k = WithLp.toLp 2 fun i : Fin n ↦ y (k - ((i : ℕ) + 1 : ℤ)) := by
  rfl

@[simp, grind =]
theorem plantOutputLag_apply {n : ℕ} (y : ℤ → ℝ) (k : ℤ) (i : Fin n) :
    plantOutputLag y k i = y (k - ((i : ℕ) + 1 : ℤ)) := by
  rfl

/-- Delayed input lag vector `v_{k-d-1} = [u_{k-1-d}, ..., u_{k-m-d}]ᵀ` in
`EuclideanSpace ℝ (Fin m)` with known time-delay `d : ℕ`. -/
@[nolint defsWithUnderscore]
def plantInputLag {m : ℕ} (d : ℕ) (u : ℤ → ℝ) (k : ℤ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ u (k - ((j : ℕ) + 1 : ℤ) - (d : ℤ))

/-- Definitional equality for `Papers.arxiv_2203_16438.plantInputLag`. -/
theorem plantInputLag_def {m : ℕ} (d : ℕ) (u : ℤ → ℝ) (k : ℤ) :
    plantInputLag d u k = WithLp.toLp 2 fun j : Fin m ↦ u (k - ((j : ℕ) + 1 : ℤ) - (d : ℤ)) := by
  rfl

@[simp, grind =]
theorem plantInputLag_apply {m : ℕ} (d : ℕ) (u : ℤ → ℝ) (k : ℤ) (j : Fin m) :
    plantInputLag d u k j = u (k - ((j : ℕ) + 1 : ℤ) - (d : ℤ)) := by
  rfl

/-- Combined plant regressor `φ_k ∈ EuclideanSpace ℝ (Fin (n + m + p))` concatenating
`plantOutputLag y k`, `plantInputLag d u k`, and the nonlinear feature values
`f l (plantOutputLag y k) (plantInputLag d u k)`. -/
@[nolint defsWithUnderscore]
def plantRegressor {n m p : ℕ} (d : ℕ)
    (f : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (y u : ℤ → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin (n + m + p)) :=
  WithLp.toLp 2 fun i : Fin (n + m + p) ↦
    if h1 : (i : ℕ) < n then
      plantOutputLag y k (⟨i, h1⟩ : Fin n)
    else if h2 : (i : ℕ) < n + m then
      plantInputLag (m := m) d u k (⟨(i : ℕ) - n, by omega⟩ : Fin m)
    else
      f (⟨(i : ℕ) - (n + m), by omega⟩ : Fin p) (plantOutputLag y k) (plantInputLag d u k)

/-- Definitional equality for `Papers.arxiv_2203_16438.plantRegressor`. -/
theorem plantRegressor_def {n m p : ℕ} (d : ℕ)
    (f : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (y u : ℤ → ℝ) (k : ℕ) :
    plantRegressor d f y u k = WithLp.toLp 2 fun i : Fin (n + m + p) ↦
      if h1 : (i : ℕ) < n then
        plantOutputLag y k (⟨i, h1⟩ : Fin n)
      else if h2 : (i : ℕ) < n + m then
        plantInputLag (m := m) d u k (⟨(i : ℕ) - n, by omega⟩ : Fin m)
      else
        f (⟨(i : ℕ) - (n + m), by omega⟩ : Fin p) (plantOutputLag y k) (plantInputLag d u k) := by
  rfl

@[simp, grind =]
theorem plantRegressor_apply {n m p : ℕ} (d : ℕ)
    (f : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (y u : ℤ → ℝ) (k : ℕ) (i : Fin (n + m + p)) :
    plantRegressor d f y u k i =
      if h1 : (i : ℕ) < n then
        plantOutputLag y k (⟨i, h1⟩ : Fin n)
      else if h2 : (i : ℕ) < n + m then
        plantInputLag (m := m) d u k (⟨(i : ℕ) - n, by omega⟩ : Fin m)
      else
        f (⟨(i : ℕ) - (n + m), by omega⟩ : Fin p) (plantOutputLag y k) (plantInputLag d u k) := by
  rfl

/-- Plant parameter vector `θ^* ∈ EuclideanSpace ℝ (Fin (n + m + p))` carrying `-a i` on the
output-lag coordinates, `b j` on the input-lag coordinates, and `c l` on the nonlinear feature
coordinates so that the plant model matches the inner-product linear regression. -/
@[nolint defsWithUnderscore]
def plantParam {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) :
    EuclideanSpace ℝ (Fin (n + m + p)) :=
  WithLp.toLp 2 fun i : Fin (n + m + p) ↦
    if h1 : (i : ℕ) < n then -a ⟨i, h1⟩
    else if h2 : (i : ℕ) < n + m then b ⟨(i : ℕ) - n, by omega⟩
    else c ⟨(i : ℕ) - (n + m), by omega⟩

/-- Definitional equality for `Papers.arxiv_2203_16438.plantParam`. -/
theorem plantParam_def {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) :
    plantParam a b c = WithLp.toLp 2 fun i : Fin (n + m + p) ↦
      if h1 : (i : ℕ) < n then -a ⟨i, h1⟩
      else if h2 : (i : ℕ) < n + m then b ⟨(i : ℕ) - n, by omega⟩
      else c ⟨(i : ℕ) - (n + m), by omega⟩ := by
  rfl

@[simp, grind =]
theorem plantParam_apply {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ)
    (i : Fin (n + m + p)) :
    plantParam a b c i =
      if h1 : (i : ℕ) < n then -a ⟨i, h1⟩
      else if h2 : (i : ℕ) < n + m then b ⟨(i : ℕ) - n, by omega⟩
      else c ⟨(i : ℕ) - (n + m), by omega⟩ := by
  rfl

/-- Unnegated plant parameter vector `[a, b, c]ᵀ` matching the literal printed sign convention
in the linear-regression parameter list of the source text. -/
@[nolint defsWithUnderscore]
def errataPlantParam {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) :
    EuclideanSpace ℝ (Fin (n + m + p)) :=
  WithLp.toLp 2 fun i : Fin (n + m + p) ↦
    if h1 : (i : ℕ) < n then a ⟨i, h1⟩
    else if h2 : (i : ℕ) < n + m then b ⟨(i : ℕ) - n, by omega⟩
    else c ⟨(i : ℕ) - (n + m), by omega⟩

/-- Definitional equality for `Papers.arxiv_2203_16438.errataPlantParam`. -/
theorem errataPlantParam_def {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) :
    errataPlantParam a b c = WithLp.toLp 2 fun i : Fin (n + m + p) ↦
      if h1 : (i : ℕ) < n then a ⟨i, h1⟩
      else if h2 : (i : ℕ) < n + m then b ⟨(i : ℕ) - n, by omega⟩
      else c ⟨(i : ℕ) - (n + m), by omega⟩ := by
  rfl

@[simp, grind =]
theorem errataPlantParam_apply {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ)
    (i : Fin (n + m + p)) :
    errataPlantParam a b c i =
      if h1 : (i : ℕ) < n then a ⟨i, h1⟩
      else if h2 : (i : ℕ) < n + m then b ⟨(i : ℕ) - n, by omega⟩
      else c ⟨(i : ℕ) - (n + m), by omega⟩ := by
  rfl

private lemma sum_univ_three_blocks {n m p : ℕ} (g : Fin (n + m + p) → ℝ) :
    ∑ i : Fin (n + m + p), g i =
      (∑ i : Fin n, g ⟨i, by omega⟩) +
      (∑ j : Fin m, g ⟨n + j, by omega⟩) +
      (∑ l : Fin p, g ⟨n + m + l, by omega⟩) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  rfl

/-- Exact equivalence between the discrete-time nonlinear plant equation and the inner product
`⟪plantRegressor d f y u k, plantParam a b c⟫_ℝ`. -/
theorem plant_eq_inner_plantRegressor {n m p : ℕ} (d : ℕ)
    (f : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (y u : ℤ → ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) (k : ℕ) :
    -∑ i : Fin n, a i * y ((k : ℤ) - ((i : ℕ) + 1 : ℤ)) +
        ∑ j : Fin m, b j * u ((k : ℤ) - ((j : ℕ) + 1 : ℤ) - (d : ℤ)) +
        ∑ l : Fin p, c l * f l (plantOutputLag y k) (plantInputLag d u k) =
      ⟪plantRegressor d f y u k, plantParam a b c⟫_ℝ := by
  rw [PiLp.inner_apply, sum_univ_three_blocks, plantRegressor_def, plantParam_def]
  simp only [RCLike.inner_apply, conj_trivial]
  have h1 : ∑ i : Fin n,
      (if h1 : (i : ℕ) < n then -a ⟨i, h1⟩
        else if h2 : (i : ℕ) < n + m then b ⟨(i : ℕ) - n, by omega⟩
        else c ⟨(i : ℕ) - (n + m), by omega⟩) *
      (if h1 : (i : ℕ) < n then plantOutputLag y k ⟨i, h1⟩
        else if h2 : (i : ℕ) < n + m then plantInputLag (m := m) d u k ⟨(i : ℕ) - n, by omega⟩
        else f ⟨(i : ℕ) - (n + m), by omega⟩ (plantOutputLag y k) (plantInputLag d u k)) =
      -∑ i : Fin n, a i * y ((k : ℤ) - ((i : ℕ) + 1 : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.isLt]
  have h2 : ∑ j : Fin m,
      (if h1 : n + (j : ℕ) < n then -a ⟨n + (j : ℕ), h1⟩
        else if h2 : n + (j : ℕ) < n + m then b ⟨n + (j : ℕ) - n, by omega⟩
        else c ⟨n + (j : ℕ) - (n + m), by omega⟩) *
      (if h1 : n + (j : ℕ) < n then plantOutputLag y k ⟨n + (j : ℕ), h1⟩
        else if h2 : n + (j : ℕ) < n + m then
          plantInputLag (m := m) d u k ⟨n + (j : ℕ) - n, by omega⟩
        else f ⟨n + (j : ℕ) - (n + m), by omega⟩ (plantOutputLag y k) (plantInputLag d u k)) =
      ∑ j : Fin m, b j * u ((k : ℤ) - ((j : ℕ) + 1 : ℤ) - (d : ℤ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hn : ¬ n + (j : ℕ) < n := by omega
    have hnm : n + (j : ℕ) < n + m := by omega
    simp [hn, hnm]
  have h3 : ∑ l : Fin p,
      (if h1 : n + m + (l : ℕ) < n then -a ⟨n + m + (l : ℕ), h1⟩
        else if h2 : n + m + (l : ℕ) < n + m then b ⟨n + m + (l : ℕ) - n, by omega⟩
        else c ⟨n + m + (l : ℕ) - (n + m), by omega⟩) *
      (if h1 : n + m + (l : ℕ) < n then plantOutputLag y k ⟨n + m + (l : ℕ), h1⟩
        else if h2 : n + m + (l : ℕ) < n + m then
          plantInputLag (m := m) d u k ⟨n + m + (l : ℕ) - n, by omega⟩
        else f ⟨n + m + (l : ℕ) - (n + m), by omega⟩
          (plantOutputLag y k) (plantInputLag d u k)) =
      ∑ l : Fin p, c l * f l (plantOutputLag y k) (plantInputLag d u k) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hn : ¬ n + m + (l : ℕ) < n := by omega
    have hnm : ¬ n + m + (l : ℕ) < n + m := by omega
    simp [hn, hnm]
  rw [h1, h2, h3]

/-- Concrete witness of the sign discrepancy between the plant output sum `-∑ a_i y_{k-i}` and the
inner product with the unnegated parameter vector `errataPlantParam`: for `n = 1, m = 0, p = 0`,
`a = ![1]`, and `y _ = 1`, the plant output is `-1` whereas the inner product with
`errataPlantParam` is `1`. -/
theorem errata_plant_sign_discrepancy :
    let a : Fin 1 → ℝ := ![1];
    let b : Fin 0 → ℝ := Fin.elim0;
    let c : Fin 0 → ℝ := Fin.elim0;
    let f : Fin 0 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) → ℝ := Fin.elim0;
    let y : ℤ → ℝ := fun _ ↦ 1;
    let u : ℤ → ℝ := fun _ ↦ 0;
    -∑ i : Fin 1, a i * y ((0 : ℤ) - ((i : ℕ) + 1 : ℤ)) = -1 ∧
      ⟪plantRegressor (n := 1) (m := 0) (p := 0) 0 f y u 0, errataPlantParam a b c⟫_ℝ = 1 ∧
      -∑ i : Fin 1, a i * y ((0 : ℤ) - ((i : ℕ) + 1 : ℤ)) ≠
        ⟪plantRegressor (n := 1) (m := 0) (p := 0) 0 f y u 0, errataPlantParam a b c⟫_ℝ := by
  intro a b c f y u
  have hlhs : -∑ i : Fin 1, a i * y ((0 : ℤ) - ((i : ℕ) + 1 : ℤ)) = -1 := by
    simp [a, y]
  have hrhs :
      ⟪plantRegressor (n := 1) (m := 0) (p := 0) 0 f y u 0, errataPlantParam a b c⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, plantRegressor_def, errataPlantParam_def]
    simp [a, y]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Under bounded-input bounded-output trajectories (`y`, `u` uniformly bounded) and continuous
nonlinearities `f l`, the plant regressor sequence `plantRegressor d f y u` belongs to `ℓ^∞`. -/
theorem memℓp_infty_plantRegressor_of_bibo {n m p : ℕ} (d : ℕ)
    (f : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ∀ l : Fin p, Continuous (Function.uncurry (f l)))
    {y u : ℤ → ℝ} (hy : ∃ My : ℝ, ∀ t : ℤ, |y t| ≤ My)
    (hu : ∃ Mu : ℝ, ∀ t : ℤ, |u t| ≤ Mu) :
    Memℓp (plantRegressor d f y u) ∞ := by
  obtain ⟨My, hMy⟩ := hy
  obtain ⟨Mu, hMu⟩ := hu
  have hMy_nonneg : 0 ≤ My := (abs_nonneg (y 0)).trans (hMy 0)
  have hMu_nonneg : 0 ≤ Mu := (abs_nonneg (u 0)).trans (hMu 0)
  set Ky : ℝ := Real.sqrt n * My
  set Ku : ℝ := Real.sqrt m * Mu
  have hKy_nonneg : 0 ≤ Ky := mul_nonneg (Real.sqrt_nonneg _) hMy_nonneg
  have hKu_nonneg : 0 ≤ Ku := mul_nonneg (Real.sqrt_nonneg _) hMu_nonneg
  set S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    Metric.closedBall 0 Ky ×ˢ Metric.closedBall 0 Ku
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) Ky).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) Ku)
  set g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun z ↦ ∑ l : Fin p, (f l z.1 z.2) ^ 2
  have hg_cont : Continuous g := by fun_prop
  obtain ⟨Mf, hMf⟩ := (hS_compact.image hg_cont).bddAbove
  set B : ℝ := Real.sqrt ((n : ℝ) * My ^ 2 + (m : ℝ) * Mu ^ 2 + max Mf 0)
  refine Optimization.memℓp_infty_of_norm_le (C := B) fun k ↦ ?_
  have hy_lag : plantOutputLag y (k : ℤ) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Ky := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) hKy_nonneg).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, plantOutputLag_def]
    have hterm : ∀ i : Fin n, y ((k : ℤ) - ((i : ℕ) + 1 : ℤ)) ^ 2 ≤ My ^ 2 := fun i ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMy _) 2
    calc ∑ i : Fin n, y ((k : ℤ) - ((i : ℕ) + 1 : ℤ)) ^ 2
        ≤ ∑ _i : Fin n, My ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) * My ^ 2 := by simp
      _ = Ky ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hu_lag :
      plantInputLag d u (k : ℤ) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) Ku := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) hKu_nonneg).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, plantInputLag_def]
    have hterm : ∀ j : Fin m, u ((k : ℤ) - ((j : ℕ) + 1 : ℤ) - (d : ℤ)) ^ 2 ≤ Mu ^ 2 := fun j ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMu _) 2
    calc ∑ j : Fin m, u ((k : ℤ) - ((j : ℕ) + 1 : ℤ) - (d : ℤ)) ^ 2
        ≤ ∑ _j : Fin m, Mu ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (m : ℝ) * Mu ^ 2 := by simp
      _ = Ku ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  have hmem_S : (plantOutputLag y (k : ℤ), plantInputLag d u (k : ℤ)) ∈ S := ⟨hy_lag, hu_lag⟩
  have hgf_le : g (plantOutputLag y (k : ℤ), plantInputLag d u (k : ℤ)) ≤ max Mf 0 :=
    (hMf ⟨_, hmem_S, rfl⟩).trans (le_max_left Mf 0)
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq, plantRegressor_def]
  rw [sum_univ_three_blocks]
  have hs1 : ∑ i : Fin n,
      (if h1 : (i : ℕ) < n then plantOutputLag y k ⟨i, h1⟩
        else if h2 : (i : ℕ) < n + m then plantInputLag (m := m) d u k ⟨(i : ℕ) - n, by omega⟩
        else f ⟨(i : ℕ) - (n + m), by omega⟩ (plantOutputLag y k) (plantInputLag d u k)) ^ 2 ≤
      (n : ℝ) * My ^ 2 := by
    calc ∑ i : Fin n, _
        = ∑ i : Fin n, (plantOutputLag y (k : ℤ) i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp
      _ = ‖plantOutputLag y (k : ℤ)‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, plantOutputLag_def]
      _ ≤ (n : ℝ) * My ^ 2 := by
          rw [Metric.mem_closedBall, dist_zero_right] at hy_lag
          calc ‖plantOutputLag y (k : ℤ)‖ ^ 2
              ≤ Ky ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_lag 2
            _ = (n : ℝ) * My ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hs2 : ∑ j : Fin m,
      (if h1 : n + (j : ℕ) < n then plantOutputLag y k ⟨n + (j : ℕ), h1⟩
        else if h2 : n + (j : ℕ) < n + m then
          plantInputLag (m := m) d u k ⟨n + (j : ℕ) - n, by omega⟩
        else f ⟨n + (j : ℕ) - (n + m), by omega⟩
          (plantOutputLag y k) (plantInputLag d u k)) ^ 2 ≤
      (m : ℝ) * Mu ^ 2 := by
    calc ∑ j : Fin m, _
        = ∑ j : Fin m, (plantInputLag d u (k : ℤ) j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hn : ¬ n + (j : ℕ) < n := by omega
          have hnm : n + (j : ℕ) < n + m := by omega
          simp [hn, hnm]
      _ = ‖plantInputLag d u (k : ℤ)‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, plantInputLag_def]
      _ ≤ (m : ℝ) * Mu ^ 2 := by
          rw [Metric.mem_closedBall, dist_zero_right] at hu_lag
          calc ‖plantInputLag d u (k : ℤ)‖ ^ 2
              ≤ Ku ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu_lag 2
            _ = (m : ℝ) * Mu ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  have hs3 : ∑ l : Fin p,
      (if h1 : n + m + (l : ℕ) < n then plantOutputLag y k ⟨n + m + (l : ℕ), h1⟩
        else if h2 : n + m + (l : ℕ) < n + m then
          plantInputLag (m := m) d u k ⟨n + m + (l : ℕ) - n, by omega⟩
        else f ⟨n + m + (l : ℕ) - (n + m), by omega⟩
          (plantOutputLag y k) (plantInputLag d u k)) ^ 2 =
      g (plantOutputLag y (k : ℤ), plantInputLag d u (k : ℤ)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hn : ¬ n + m + (l : ℕ) < n := by omega
    have hnm : ¬ n + m + (l : ℕ) < n + m := by omega
    simp [hn, hnm]
  linarith

end PlantModel

/-! ### 2. Linear regression, prediction error, squared loss, and gradient -/

section LossAndGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- True plant output `y_k = ⟪φ k, θ^*⟫_ℝ` in the linear-regression parameterization. -/
@[nolint defsWithUnderscore]
def linearOutput (φ : ℕ → E) (θstar : E) (k : ℕ) : ℝ :=
  ⟪φ k, θstar⟫_ℝ

/-- Definitional equality for `Papers.arxiv_2203_16438.linearOutput`. -/
theorem linearOutput_def (φ : ℕ → E) (θstar : E) (k : ℕ) :
    linearOutput φ θstar k = ⟪φ k, θstar⟫_ℝ := by
  rfl

@[simp, grind =]
theorem linearOutput_apply (φ : ℕ → E) (θstar : E) (k : ℕ) :
    linearOutput φ θstar k = ⟪φ k, θstar⟫_ℝ := by
  rfl

/-- Estimator output `ŷ_k = ⟪φ k, θ k⟫_ℝ` at step `k`. -/
@[nolint defsWithUnderscore]
def outputEstimate (φ : ℕ → E) (θ : ℕ → E) (k : ℕ) : ℝ :=
  ⟪φ k, θ k⟫_ℝ

/-- Definitional equality for `Papers.arxiv_2203_16438.outputEstimate`. -/
theorem outputEstimate_def (φ : ℕ → E) (θ : ℕ → E) (k : ℕ) :
    outputEstimate φ θ k = ⟪φ k, θ k⟫_ℝ := by
  rfl

@[simp, grind =]
theorem outputEstimate_apply (φ : ℕ → E) (θ : ℕ → E) (k : ℕ) :
    outputEstimate φ θ k = ⟪φ k, θ k⟫_ℝ := by
  rfl

/-- Parameter estimation error `θ̃_k = θ k - θstar` at step `k`. -/
@[nolint defsWithUnderscore]
def paramError (θstar : E) (θ : ℕ → E) (k : ℕ) : E :=
  θ k - θstar

omit [InnerProductSpace ℝ E] in
/-- Definitional equality for `Papers.arxiv_2203_16438.paramError`. -/
theorem paramError_def (θstar : E) (θ : ℕ → E) (k : ℕ) :
    paramError θstar θ k = θ k - θstar := by
  rfl

omit [InnerProductSpace ℝ E] in
@[simp, grind =]
theorem paramError_apply (θstar : E) (θ : ℕ → E) (k : ℕ) :
    paramError θstar θ k = θ k - θstar := by
  rfl

/-- Output prediction error `e_{y,k}(θ) = ⟪φ k, θ - θstar⟫_ℝ` at step `k`. -/
@[nolint defsWithUnderscore]
def predError (φ : ℕ → E) (θstar θ : E) (k : ℕ) : ℝ :=
  ⟪φ k, θ - θstar⟫_ℝ

/-- Definitional equality for `Papers.arxiv_2203_16438.predError`. -/
theorem predError_def (φ : ℕ → E) (θstar θ : E) (k : ℕ) :
    predError φ θstar θ k = ⟪φ k, θ - θstar⟫_ℝ := by
  rfl

@[simp, grind =]
theorem predError_apply (φ : ℕ → E) (θstar θ : E) (k : ℕ) :
    predError φ θstar θ k = ⟪φ k, θ - θstar⟫_ℝ := by
  rfl

/-- Output difference identity `⟪φ k, θ⟫_ℝ - ⟪φ k, θstar⟫_ℝ = predError φ θstar θ k`. -/
theorem predError_eq_sub (φ : ℕ → E) (θstar θ : E) (k : ℕ) :
    ⟪φ k, θ⟫_ℝ - ⟪φ k, θstar⟫_ℝ = predError φ θstar θ k := by
  rw [predError_apply, inner_sub_right]

/-- Instantaneous squared prediction loss `L_k(θ) = (1 / 2) * predError φ θstar θ k ^ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def sqLoss (φ : ℕ → E) (θstar : E) (k : ℕ) (θ : E) : ℝ :=
  (1 / 2 : ℝ) * predError φ θstar θ k ^ 2

/-- Definitional equality for `Papers.arxiv_2203_16438.sqLoss`. -/
theorem sqLoss_def (φ : ℕ → E) (θstar : E) (k : ℕ) (θ : E) :
    sqLoss φ θstar k θ = (1 / 2 : ℝ) * predError φ θstar θ k ^ 2 := by
  rfl

@[simp, grind =]
theorem sqLoss_apply (φ : ℕ → E) (θstar : E) (k : ℕ) (θ : E) :
    sqLoss φ θstar k θ = (1 / 2 : ℝ) * predError φ θstar θ k ^ 2 := by
  rfl

/-- Nonnegativity of `Papers.arxiv_2203_16438.sqLoss`. -/
theorem sqLoss_nonneg (φ : ℕ → E) (θstar : E) (k : ℕ) (θ : E) :
    0 ≤ sqLoss φ θstar k θ := by
  rw [sqLoss_apply]
  positivity

/-- Gradient `∇ L_k(θ) = predError φ θstar θ k • φ k` of the instantaneous squared loss. -/
@[nolint defsWithUnderscore]
def sqLossGrad (φ : ℕ → E) (θstar : E) (k : ℕ) (θ : E) : E :=
  predError φ θstar θ k • φ k

/-- Definitional equality for `Papers.arxiv_2203_16438.sqLossGrad`. -/
theorem sqLossGrad_def (φ : ℕ → E) (θstar : E) (k : ℕ) (θ : E) :
    sqLossGrad φ θstar k θ = predError φ θstar θ k • φ k := by
  rfl

@[simp, grind =]
theorem sqLossGrad_apply (φ : ℕ → E) (θstar : E) (k : ℕ) (θ : E) :
    sqLossGrad φ θstar k θ = predError φ θstar θ k • φ k := by
  rfl

/-- Inner product of the parameter error `θ - θstar` with `sqLossGrad φ θstar k θ` equals the
squared prediction error `predError φ θstar θ k ^ 2`. -/
theorem inner_sub_sqLossGrad (φ : ℕ → E) (θstar : E) (k : ℕ) (θ : E) :
    ⟪θ - θstar, sqLossGrad φ θstar k θ⟫_ℝ = predError φ θstar θ k ^ 2 := by
  rw [sqLossGrad_apply, real_inner_smul_right, real_inner_comm, ← predError_apply, sq]

/-- Squared norm identity `‖sqLossGrad φ θstar k θ‖ ^ 2 = ‖φ k‖ ^ 2 * predError φ θstar θ k ^ 2`. -/
theorem norm_sqLossGrad_sq (φ : ℕ → E) (θstar : E) (k : ℕ) (θ : E) :
    ‖sqLossGrad φ θstar k θ‖ ^ 2 = ‖φ k‖ ^ 2 * predError φ θstar θ k ^ 2 := by
  rw [sqLossGrad_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Fréchet differentiability of `sqLoss φ θstar k` at every `θ : E`, with derivative
`InnerProductSpace.toDualMap ℝ E (sqLossGrad φ θstar k θ)` (requiring no `[CompleteSpace E]`). -/
theorem hasFDerivAt_sqLoss (φ : ℕ → E) (θstar : E) (k : ℕ) (θ : E) :
    HasFDerivAt (sqLoss φ θstar k)
      (InnerProductSpace.toDualMap ℝ E (sqLossGrad φ θstar k θ)) θ := by
  have hlin : HasFDerivAt (fun x : E ↦ predError φ θstar x k) (innerSL ℝ (φ k)) θ := by
    have hsub : HasFDerivAt (fun x : E ↦ x - θstar) (ContinuousLinearMap.id ℝ E) θ :=
      (hasFDerivAt_id θ).sub_const θstar
    have hinner : HasFDerivAt (innerSL ℝ (φ k)) (innerSL ℝ (φ k)) (θ - θstar) :=
      (innerSL ℝ (φ k)).hasFDerivAt
    simpa only [Function.comp_def, innerSL_apply_apply, ContinuousLinearMap.comp_id,
      ← predError_apply] using hinner.comp θ hsub
  have hpow := (hlin.pow 2).const_smul (1 / 2 : ℝ)
  have hloss : HasFDerivAt (sqLoss φ θstar k)
      ((1 / 2 : ℝ) • ((2 • predError φ θstar θ k ^ (2 - 1)) • innerSL ℝ (φ k))) θ := by
    convert hpow using 1
    rfl
  refine hloss.congr_fderiv ?_
  ext v
  simp [sqLossGrad_apply]
  ring

end LossAndGradient

/-! ### 3. Normalized gradient descent -/

section NormalizedGradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One step of the normalized gradient descent (NGD) update
`θ - (α / normalizingSignal φ k) • sqLossGrad φ θstar k θ`. -/
@[nolint defsWithUnderscore]
noncomputable def ngdStep (φ : ℕ → E) (θstar : E) (α : ℝ) (k : ℕ) (θ : E) : E :=
  θ - (α / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k θ

/-- Definitional equality for `Papers.arxiv_2203_16438.ngdStep`. -/
theorem ngdStep_def (φ : ℕ → E) (θstar : E) (α : ℝ) (k : ℕ) (θ : E) :
    ngdStep φ θstar α k θ =
      θ - (α / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k θ := by
  rfl

@[simp, grind =]
theorem ngdStep_apply (φ : ℕ → E) (θstar : E) (α : ℝ) (k : ℕ) (θ : E) :
    ngdStep φ θstar α k θ =
      θ - (α / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k θ := by
  rfl

/-- Parameter trajectory generated by iterating `Papers.arxiv_2203_16438.ngdStep` from `θ₀ : E`.
-/
@[nolint defsWithUnderscore]
noncomputable def ngdTrajectory (φ : ℕ → E) (θstar : E) (α : ℝ) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | k + 1 => ngdStep φ θstar α k (ngdTrajectory φ θstar α θ₀ k)

@[simp, grind =]
theorem ngdTrajectory_zero (φ : ℕ → E) (θstar : E) (α : ℝ) (θ₀ : E) :
    ngdTrajectory φ θstar α θ₀ 0 = θ₀ := by
  rfl

@[simp, grind =]
theorem ngdTrajectory_succ (φ : ℕ → E) (θstar : E) (α : ℝ) (θ₀ : E) (k : ℕ) :
    ngdTrajectory φ θstar α θ₀ (k + 1) =
      ngdStep φ θstar α k (ngdTrajectory φ θstar α θ₀ k) := by
  rfl

/-- Exact one-step squared-norm variation of the parameter error under
`Papers.arxiv_2203_16438.ngdStep`. -/
theorem ngdStep_norm_sq_sub (φ : ℕ → E) (θstar : E) (α : ℝ) (k : ℕ) (θ : E) :
    ‖ngdStep φ θstar α k θ - θstar‖ ^ 2 - ‖θ - θstar‖ ^ 2 =
      -(α * (2 - α * (‖φ k‖ ^ 2 / Optimization.normalizingSignal φ k)) /
        Optimization.normalizingSignal φ k) * predError φ θstar θ k ^ 2 := by
  have hN_pos : 0 < Optimization.normalizingSignal φ k := Optimization.normalizingSignal_pos φ k
  have hsub : ngdStep φ θstar α k θ - θstar =
      (θ - θstar) - (α / Optimization.normalizingSignal φ k) • sqLossGrad φ θstar k θ := by
    rw [ngdStep_apply, sub_right_comm]
  rw [hsub, norm_sub_sq_real, real_inner_smul_right, inner_sub_sqLossGrad, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, norm_sqLossGrad_sq]
  field_simp [hN_pos.ne']
  ring

/-- Lyapunov monotonicity of normalized gradient descent: for `0 < α < 2`, every step of
`Papers.arxiv_2203_16438.ngdStep` is non-expansive in squared distance to `θstar`. -/
theorem ngdStep_norm_sq_le (φ : ℕ → E) (θstar : E) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (k : ℕ) (θ : E) :
    ‖ngdStep φ θstar α k θ - θstar‖ ^ 2 ≤ ‖θ - θstar‖ ^ 2 := by
  have hN_pos : 0 < Optimization.normalizingSignal φ k := Optimization.normalizingSignal_pos φ k
  have hratio_le : ‖φ k‖ ^ 2 / Optimization.normalizingSignal φ k ≤ 1 :=
    (div_le_one hN_pos).mpr (Optimization.norm_sq_le_normalizingSignal φ k)
  have hfactor : 0 ≤ 2 - α * (‖φ k‖ ^ 2 / Optimization.normalizingSignal φ k) := by
    nlinarith
  have hcoeff : 0 ≤ α * (2 - α * (‖φ k‖ ^ 2 / Optimization.normalizingSignal φ k)) /
      Optimization.normalizingSignal φ k :=
    div_nonneg (mul_nonneg hα₀.le hfactor) hN_pos.le
  have hdiff := ngdStep_norm_sq_sub φ θstar α k θ
  have hprod : 0 ≤ (α * (2 - α * (‖φ k‖ ^ 2 / Optimization.normalizingSignal φ k)) /
      Optimization.normalizingSignal φ k) * predError φ θstar θ k ^ 2 :=
    mul_nonneg hcoeff (sq_nonneg _)
  linarith

/-- Uniform `ℓ^∞` boundedness of the normalized gradient descent parameter error trajectory
`k ↦ ngdTrajectory φ θstar α θ₀ k - θstar` whenever `0 < α < 2`. -/
theorem ngdTrajectory_memℓp_infty (φ : ℕ → E) (θstar : E) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (θ₀ : E) :
    Memℓp (fun k ↦ ngdTrajectory φ θstar α θ₀ k - θstar) ∞ := by
  refine Optimization.memℓp_infty_of_norm_le (C := ‖θ₀ - θstar‖) fun k ↦ ?_
  have hsq : ‖ngdTrajectory φ θstar α θ₀ k - θstar‖ ^ 2 ≤ ‖θ₀ - θstar‖ ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ngdTrajectory_succ]
      exact (ngdStep_norm_sq_le φ θstar hα₀ hα₂ k (ngdTrajectory φ θstar α θ₀ k)).trans ih
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end NormalizedGradientDescent

/-! ### 4. Literal persistent-excitation index discrepancy witness -/

section ErrataBrokenPe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Literal printed persistent-excitation predicate with the regressor evaluated at the window
endpoint `k` (`|⟪φ k, w⟫_ℝ|`) rather than the summation variable `i` (`|⟪φ i, w⟫_ℝ|`). -/
@[nolint defsWithUnderscore]
def errataBrokenPe (φ : ℕ → E) (ΔT : ℕ) (ε : ℝ) : Prop :=
  0 < ΔT ∧ 0 < ε ∧ ∀ (k : ℕ) (w : E), ΔT ≤ k → ‖w‖ = 1 →
    ε ≤ (1 / (ΔT : ℝ)) * ∑ _i ∈ Finset.Ico (k - ΔT) k, |⟪φ k, w⟫_ℝ|

/-- Definitional equality for `Papers.arxiv_2203_16438.errataBrokenPe`. -/
theorem errataBrokenPe_def (φ : ℕ → E) (ΔT : ℕ) (ε : ℝ) :
    errataBrokenPe φ ΔT ε = (0 < ΔT ∧ 0 < ε ∧ ∀ (k : ℕ) (w : E), ΔT ≤ k → ‖w‖ = 1 →
      ε ≤ (1 / (ΔT : ℝ)) * ∑ _i ∈ Finset.Ico (k - ΔT) k, |⟪φ k, w⟫_ℝ|) := by
  rfl

@[simp, grind =]
theorem errataBrokenPe_iff {φ : ℕ → E} {ΔT : ℕ} {ε : ℝ} :
    errataBrokenPe φ ΔT ε ↔ 0 < ΔT ∧ 0 < ε ∧ ∀ (k : ℕ) (w : E), ΔT ≤ k → ‖w‖ = 1 →
      ε ≤ (1 / (ΔT : ℝ)) * ∑ _i ∈ Finset.Ico (k - ΔT) k, |⟪φ k, w⟫_ℝ| := by
  rfl

/-- Unsatisfiability of the literal `φ_k`-indexed condition
`Papers.arxiv_2203_16438.errataBrokenPe` in every inner product space `E` containing two
orthonormal vectors `e₁, e₂`: at `k = ΔT`, choosing a unit vector `w ∈ span{e₁, e₂}` orthogonal to
`φ ΔT` annihilates every summand identically. -/
theorem not_errataBrokenPe_of_two_orthonormal {e₁ e₂ : E} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫_ℝ = 0) (φ : ℕ → E) (ΔT : ℕ) (ε : ℝ) :
    ¬ errataBrokenPe φ ΔT ε := by
  intro ⟨_, hε, hall⟩
  set a : ℝ := ⟪φ ΔT, e₁⟫_ℝ
  set b : ℝ := ⟪φ ΔT, e₂⟫_ℝ
  set u : E := b • e₁ - a • e₂
  have hinner_u : ⟪φ ΔT, u⟫_ℝ = 0 := by
    simp only [u, inner_sub_right, real_inner_smul_right, a, b]
    ring
  have hu_sq : ‖u‖ ^ 2 = b ^ 2 + a ^ 2 := by
    simp only [u, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he₁, he₂, mul_one,
      sq_abs, real_inner_smul_left, real_inner_smul_right, horth, mul_zero, sub_zero]
  obtain ⟨w, hw_norm, hw_inner⟩ : ∃ w : E, ‖w‖ = 1 ∧ ⟪φ ΔT, w⟫_ℝ = 0 := by
    by_cases hu0 : u = 0
    · have ha0 : a = 0 := by
        have hsq0 : b ^ 2 + a ^ 2 = 0 := by
          rw [← hu_sq, hu0, norm_zero, sq, mul_zero]
        nlinarith [sq_nonneg b]
      exact ⟨e₁, he₁, ha0⟩
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      refine ⟨(‖u‖⁻¹) • u, ?_, ?_⟩
      · simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
          inv_mul_cancel₀ hu_pos.ne']
      · rw [real_inner_smul_right, hinner_u, mul_zero]
  have hbad := hall ΔT w le_rfl hw_norm
  simp only [hw_inner, abs_zero, Finset.sum_const_zero, mul_zero] at hbad
  linarith

end ErrataBrokenPe

end Papers.arxiv_2203_16438
