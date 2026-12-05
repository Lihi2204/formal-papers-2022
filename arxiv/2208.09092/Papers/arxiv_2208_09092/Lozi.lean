module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman and Alexandra Rodkina, "On Target-Oriented Control of Hénon and Lozi maps",
arXiv:2208.09092 (v1), https://arxiv.org/abs/2208.09092 (DOI: 10.1080/10236198.2022.2088286).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2208_09092.Deterministic
public import Papers.arxiv_2208_09092.MatrixNorms
public import Papers.arxiv_2208_09092.Stochastic

/-!
# Lozi Map Dynamics and Target-Oriented Control Stabilization

Formalization of the Lozi map definitions, equilibria, piecewise-linear and global Lipschitz
factorizations, deterministic constant and step-dependent Vector Modified Target-Oriented Control
(VMTOC) stabilization across `ℓ_∞`, `ℓ_1`, `ℓ_2`, and arbitrary finite-dimensional norms, and
uniformly contracting bounded-noise stochastic VMTOC stabilization from Elena Braverman and
Alexandra Rodkina, *On Target-Oriented Control of Hénon and Lozi maps* (`arXiv:2208.09092v1`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2208_09092`:
- `loziMap`, `loziEqPos`, `loziEqNeg`, `loziMap_fixed_iff`, `loziEqPos_sevenFifths_threeTenths`:
  the 2D Lozi map, its two equilibria, fixed-point classification, and exact canonical equilibrium
  `(10/21, 1/7)`.
- `loziMap_sub_eq_mulVec_of_nonneg`, `loziMap_sub_eq_mulVec_of_nonpos`,
  `lozi_controlled_sub_eq_mulVec_pos`, `lozi_controlled_sub_eq_mulVec_neg`,
  `lozi_global_componentwise_lipschitz`: exact half-plane linearizations and global componentwise
  Lipschitz bound.
- `loziJacobian`, `lozi_const_schurCohn_iff`, `lozi_const_vmtoc_locally_asymptoticallyStable`:
  Schur–Cohn spectral criterion and adapted-norm local asymptotic stability for constant VMTOC,
  with canonical (`a = 7/5`, `b = 3/10`) instances at `β = 0` (`α > 7/17`) and `β = 9/10`
  (`α > 43/143`).
- `lozi_global_linfty_vmtoc_contraction`, `lozi_global_linfty_vmtoc_tendsto`,
  `lozi_linfty_vmtoc_asymptoticallyStable`, `lozi_global_l1_vmtoc_contraction`,
  `lozi_global_l1_vmtoc_tendsto`, `lozi_l1_vmtoc_asymptoticallyStable`,
  `lozi_global_l2_vmtoc_contraction`, `lozi_global_l2_vmtoc_tendsto`,
  `lozi_l2_vmtoc_asymptoticallyStable`: global plane contraction, global convergence, and local
  asymptotic stability for variable VMTOC in `ℓ_∞`, `ℓ_1`, and `ℓ_2` together with canonical
  numerical parameter specializations.
- `loziVarThreshold`, `prop_lozi_explicit`, `prop_lozi`, `prop_lozi_stoch`,
  `prop_lozi_stoch_solution`: radius-independent variable control threshold in arbitrary 2D real
  normed spaces and deterministic/bounded-noise global stabilization.

## Source correspondence

- `GDEA-2021-0365-R2-final_formatted_corrected_for_arxiv.tex`
  (`arXiv:2208.09092v1`):
  - Section 1,  (lines 128–142, 229–232): `loziMap`, `loziEqPos`, `loziEqNeg`,
    `loziMap_fixed_iff`, `loziEqPos_fixed`, `loziEqNeg_fixed`, `loziEqPos_zero_pos`,
    `loziEqNeg_zero_neg`, `loziEqPos_sevenFifths_threeTenths`.
  - Section 2.2.2,  and  (lines 485–531):
    `loziJacobian`, `lozi_const_schurCohn_iff`, `lozi_const_vmtoc_locally_asymptoticallyStable`,
    `lozi_const_vmtoc_sevenFifths_threeTenths_beta_zero`,
    `lozi_const_vmtoc_sevenFifths_threeTenths_beta_nineTenths`,
    `lozi_global_linfty_vmtoc_contraction`, `lozi_global_linfty_vmtoc_tendsto`,
    `lozi_global_linfty_sevenFifths_threeTenths`.
  - Section 2.3.2, , , , and
     (lines 666–734): `loziMap_sub_eq_mulVec_of_nonneg`,
    `lozi_controlled_sub_eq_mulVec_pos`, `lozi_global_componentwise_lipschitz`,
    `lozi_linfty_vmtoc_asymptoticallyStable`, `lozi_linfty_sevenFifths_threeTenths_concrete`,
    `lozi_global_l1_vmtoc_contraction`, `lozi_global_l1_vmtoc_tendsto`,
    `lozi_l1_vmtoc_asymptoticallyStable`, `lozi_l1_sevenFifths_threeTenths_beta_zero`,
    `lozi_l1_sevenFifths_threeTenths_beta_nineTenths`,
    `lozi_l1_sevenFifths_threeTenths_beta_nineTenths_concrete`,
    `lozi_global_l2_vmtoc_contraction`, `lozi_global_l2_vmtoc_tendsto`,
    `lozi_l2_vmtoc_asymptoticallyStable`, `lozi_l2_sevenFifths_threeTenths_beta_zero`,
    `lozi_l2_sevenFifths_threeTenths_beta_nineTenths`, `loziVarThreshold`,
    `prop_lozi_explicit`, `prop_lozi`.
  - Section 3.2,  (lines 891–896): `prop_lozi_stoch`,
    `prop_lozi_stoch_solution`.

## Formalization Notes

- In Section 2.2.2 (, line 529), `1 - 1 / (1 + a)` for `a = 1.4 = 7 / 5` is
  written as `0.5833` and the condition as `α > 0.5833`; the exact threshold is `7 / 12`
  (`0.58333... > 5833 / 10000`), so our formalization uses `7 / 12 < αStar` (and
  `584 / 1000 ≤ αStar` matching Section 2.3.2, line 690).
- In  (lines 521–524) and Section 2.3.2 (lines 673–681, 716, 725), the
  displayed formulas assume `x^* > 0` or `x ∈ (x^* - R, x^* + R)` with `R < |x^*|`; globally on
  `ℝ^2`, the reverse triangle inequality `||x| - |x^*|| ≤ |x - x^*|` yields the same componentwise
  matrix bound without sign or radius restrictions, so `loziVarThreshold`, `prop_lozi`, and
  `prop_lozi_stoch` hold for all radii `R` and globally on `E`.
-/

@[expose] public section

namespace Papers.arxiv_2208_09092

open scoped Matrix
open Filter

noncomputable section Lozi

/-! ### 1. Lozi Map and Equilibria -/

section LoziMapAndEquilibria

/-- Two-dimensional Lozi map `(x, y) ↦ (y + 1 - a |x|, b x)`. -/
def loziMap (a b : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![p 1 + 1 - a * |p 0|, b * p 0]

/-- Definitional expansion of `loziMap`. -/
theorem loziMap_def (a b : ℝ) (p : Fin 2 → ℝ) :
    loziMap a b p = ![p 1 + 1 - a * |p 0|, b * p 0] := rfl

@[simp, grind =]
theorem loziMap_apply_zero (a b : ℝ) (p : Fin 2 → ℝ) :
    loziMap a b p 0 = p 1 + 1 - a * |p 0| := rfl

@[simp, grind =]
theorem loziMap_apply_one (a b : ℝ) (p : Fin 2 → ℝ) :
    loziMap a b p 1 = b * p 0 := rfl

/-- Right half-plane equilibrium `(1 / (1 + a - b), b / (1 + a - b))` of `loziMap a b`. -/
def loziEqPos (a b : ℝ) : Fin 2 → ℝ :=
  ![1 / (1 + a - b), b / (1 + a - b)]

/-- Definitional expansion of `loziEqPos`. -/
theorem loziEqPos_def (a b : ℝ) :
    loziEqPos a b = ![1 / (1 + a - b), b / (1 + a - b)] := rfl

@[simp, grind =]
theorem loziEqPos_zero (a b : ℝ) : loziEqPos a b 0 = 1 / (1 + a - b) := rfl

@[simp, grind =]
theorem loziEqPos_one (a b : ℝ) : loziEqPos a b 1 = b / (1 + a - b) := rfl

/-- Left half-plane equilibrium `(1 / (1 - a - b), b / (1 - a - b))` of `loziMap a b`. -/
def loziEqNeg (a b : ℝ) : Fin 2 → ℝ :=
  ![1 / (1 - a - b), b / (1 - a - b)]

/-- Definitional expansion of `loziEqNeg`. -/
theorem loziEqNeg_def (a b : ℝ) :
    loziEqNeg a b = ![1 / (1 - a - b), b / (1 - a - b)] := rfl

@[simp, grind =]
theorem loziEqNeg_zero (a b : ℝ) : loziEqNeg a b 0 = 1 / (1 - a - b) := rfl

@[simp, grind =]
theorem loziEqNeg_one (a b : ℝ) : loziEqNeg a b 1 = b / (1 - a - b) := rfl

/-- The first coordinate of `loziEqPos a b` is strictly positive whenever `-a < 1 - b`. -/
theorem loziEqPos_zero_pos {a b : ℝ} (h : -a < 1 - b) : 0 < loziEqPos a b 0 :=
  div_pos zero_lt_one (by linarith)

/-- The first coordinate of `loziEqNeg a b` is strictly negative whenever `1 - b < a`. -/
theorem loziEqNeg_zero_neg {a b : ℝ} (h : 1 - b < a) : loziEqNeg a b 0 < 0 :=
  div_neg_of_pos_of_neg zero_lt_one (by linarith)

/-- `loziEqPos a b` is a fixed point of `loziMap a b` whenever `-a < 1 - b`. -/
theorem loziEqPos_fixed {a b : ℝ} (h : -a < 1 - b) :
    loziMap a b (loziEqPos a b) = loziEqPos a b := by
  have hden : 0 < 1 + a - b := by linarith
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [loziMap_apply_zero, loziEqPos_zero, loziEqPos_one]
    rw [abs_of_pos (div_pos zero_lt_one hden)]
    field_simp [hden.ne']; ring
  · simp only [loziMap_apply_one, loziEqPos_zero, loziEqPos_one]; ring

/-- `loziEqNeg a b` is a fixed point of `loziMap a b` whenever `1 - b < a`. -/
theorem loziEqNeg_fixed {a b : ℝ} (h : 1 - b < a) :
    loziMap a b (loziEqNeg a b) = loziEqNeg a b := by
  have hden : 1 - a - b < 0 := by linarith
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [loziMap_apply_zero, loziEqNeg_zero, loziEqNeg_one]
    rw [abs_of_neg (div_neg_of_pos_of_neg zero_lt_one hden)]
    field_simp [hden.ne]; ring
  · simp only [loziMap_apply_one, loziEqNeg_zero, loziEqNeg_one]; ring

/-- Classification of fixed points of `loziMap a b` when `-a < 1 - b` and `1 - b < a`. -/
theorem loziMap_fixed_iff {a b : ℝ} (hpos : -a < 1 - b) (hneg : 1 - b < a) (p : Fin 2 → ℝ) :
    loziMap a b p = p ↔ p = loziEqPos a b ∨ p = loziEqNeg a b := by
  constructor
  · intro hfix
    have h0 : p 1 + 1 - a * |p 0| = p 0 := by simpa using congr_fun hfix 0
    have h1 : b * p 0 = p 1 := by simpa using congr_fun hfix 1
    rcases le_or_gt 0 (p 0) with hp0 | hp0
    · left
      rw [abs_of_nonneg hp0] at h0
      have hp0_eq : p 0 = 1 / (1 + a - b) := by
        rw [eq_div_iff (by linarith)]; linear_combination -h0 - h1
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp [hp0_eq]
      · simp [← h1, hp0_eq]; ring
    · right
      rw [abs_of_neg hp0] at h0
      have hp0_eq : p 0 = 1 / (1 - a - b) := by
        rw [eq_div_iff (by linarith)]; linear_combination -h0 - h1
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp [hp0_eq]
      · simp [← h1, hp0_eq]; ring
  · rintro (rfl | rfl)
    · exact loziEqPos_fixed hpos
    · exact loziEqNeg_fixed hneg

/-- Exact right half-plane equilibrium `(10 / 21, 1 / 7)` for `a = 7 / 5`, `b = 3 / 10`. -/
theorem loziEqPos_sevenFifths_threeTenths :
    loziEqPos (7 / 5) (3 / 10) = ![10 / 21, 1 / 7] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> norm_num

end LoziMapAndEquilibria

/-! ### 2. Piecewise-Linear Factorization and Global Componentwise Lipschitz Bound -/

section FactorizationAndLipschitz

/-- Exact matrix factorization of `loziMap a b p - xStar` on the right half-plane `0 ≤ p 0`
around an equilibrium `xStar` with `0 ≤ xStar 0`. -/
theorem loziMap_sub_eq_mulVec_of_nonneg {a b : ℝ} {xStar p : Fin 2 → ℝ}
    (hxStar : loziMap a b xStar = xStar) (hxStar0 : 0 ≤ xStar 0) (hp0 : 0 ≤ p 0) :
    loziMap a b p - xStar = ctrlMatrix (-a) 1 b *ᵥ (p - xStar) := by
  have hfix0 : xStar 1 + 1 - a * |xStar 0| = xStar 0 := by simpa using congr_fun hxStar 0
  have hfix1 : b * xStar 0 = xStar 1 := by simpa using congr_fun hxStar 1
  rw [abs_of_nonneg hxStar0] at hfix0
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Pi.sub_apply, loziMap_apply_zero, ctrlMatrix_mulVec, Matrix.cons_val_zero]
    rw [abs_of_nonneg hp0]
    linear_combination hfix0
  · simp only [Pi.sub_apply, loziMap_apply_one, ctrlMatrix_mulVec, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hfix1

/-- Exact matrix factorization of `loziMap a b p - xStar` on the left half-plane `p 0 ≤ 0`
around an equilibrium `xStar` with `xStar 0 ≤ 0`. -/
theorem loziMap_sub_eq_mulVec_of_nonpos {a b : ℝ} {xStar p : Fin 2 → ℝ}
    (hxStar : loziMap a b xStar = xStar) (hxStar0 : xStar 0 ≤ 0) (hp0 : p 0 ≤ 0) :
    loziMap a b p - xStar = ctrlMatrix a 1 b *ᵥ (p - xStar) := by
  have hfix0 : xStar 1 + 1 - a * |xStar 0| = xStar 0 := by simpa using congr_fun hxStar 0
  have hfix1 : b * xStar 0 = xStar 1 := by simpa using congr_fun hxStar 1
  rw [abs_of_nonpos hxStar0] at hfix0
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Pi.sub_apply, loziMap_apply_zero, ctrlMatrix_mulVec, Matrix.cons_val_zero]
    rw [abs_of_nonpos hp0]
    linear_combination hfix0
  · simp only [Pi.sub_apply, loziMap_apply_one, ctrlMatrix_mulVec, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hfix1

private lemma toLin_one_sub_diagonal_apply (α β : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    (Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (1 - Matrix.diagonal ![α, β]) v) i =
      (if i = 0 then 1 - α else 1 - β) * v i := by
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Matrix.mulVec_diagonal]
  revert i
  rw [Fin.forall_fin_two]
  constructor <;> simp [sub_mul]

private lemma toLin_one_sub_diagonal_ctrlMatrix_mulVec (α β c₁ c₂ d₁ : ℝ) (v : Fin 2 → ℝ) :
    Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (1 - Matrix.diagonal ![α, β]) (ctrlMatrix c₁ c₂ d₁ *ᵥ v) =
      ctrlMatrix ((1 - α) * c₁) ((1 - α) * c₂) ((1 - β) * d₁) *ᵥ v := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    · rw [toLin_one_sub_diagonal_apply]; simp [ctrlMatrix_mulVec]; ring

/-- Controlled right half-plane error equation `(I - diag(α, β))(loziMap a b p - xStar)`. -/
theorem lozi_controlled_sub_eq_mulVec_pos {a b α β : ℝ} {xStar p : Fin 2 → ℝ}
    (hxStar : loziMap a b xStar = xStar) (hxStar0 : 0 ≤ xStar 0) (hp0 : 0 ≤ p 0) :
    Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (1 - Matrix.diagonal ![α, β]) (loziMap a b p - xStar) =
      ctrlMatrix (-(1 - α) * a) (1 - α) ((1 - β) * b) *ᵥ (p - xStar) := by
  rw [loziMap_sub_eq_mulVec_of_nonneg hxStar hxStar0 hp0, toLin_one_sub_diagonal_ctrlMatrix_mulVec]
  simp only [mul_neg, neg_mul, mul_one]

/-- Controlled left half-plane error equation `(I - diag(α, β))(loziMap a b p - xStar)`. -/
theorem lozi_controlled_sub_eq_mulVec_neg {a b α β : ℝ} {xStar p : Fin 2 → ℝ}
    (hxStar : loziMap a b xStar = xStar) (hxStar0 : xStar 0 ≤ 0) (hp0 : p 0 ≤ 0) :
    Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (1 - Matrix.diagonal ![α, β]) (loziMap a b p - xStar) =
      ctrlMatrix ((1 - α) * a) (1 - α) ((1 - β) * b) *ᵥ (p - xStar) := by
  rw [loziMap_sub_eq_mulVec_of_nonpos hxStar hxStar0 hp0, toLin_one_sub_diagonal_ctrlMatrix_mulVec]
  simp only [mul_one]

private lemma lozi_global_abs_lipschitz {a b : ℝ} {xStar : Fin 2 → ℝ}
    (hxStar : loziMap a b xStar = xStar) (p : Fin 2 → ℝ) (i : Fin 2) :
    |loziMap a b p i - xStar i| ≤ ∑ j : Fin 2, ctrlMatrix |a| 1 |b| i j * |p j - xStar j| := by
  have hfix0 : xStar 1 + 1 - a * |xStar 0| = xStar 0 := by simpa using congr_fun hxStar 0
  have hfix1 : b * xStar 0 = xStar 1 := by simpa using congr_fun hxStar 1
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · rw [Fin.sum_univ_two, ctrlMatrix_00, ctrlMatrix_01, one_mul, loziMap_apply_zero]
    have hdiff : p 1 + 1 - a * |p 0| - xStar 0 = (p 1 - xStar 1) - a * (|p 0| - |xStar 0|) := by
      linear_combination hfix0
    rw [hdiff]
    calc |p 1 - xStar 1 - a * (|p 0| - |xStar 0|)|
        ≤ |p 1 - xStar 1| + |a * (|p 0| - |xStar 0|)| := abs_sub _ _
      _ = |p 1 - xStar 1| + |a| * abs (|p 0| - |xStar 0|) := by rw [abs_mul]
      _ ≤ |p 1 - xStar 1| + |a| * |p 0 - xStar 0| :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _))
      _ = |a| * |p 0 - xStar 0| + |p 1 - xStar 1| := add_comm _ _
  · rw [Fin.sum_univ_two, ctrlMatrix_10, ctrlMatrix_11, zero_mul, add_zero, loziMap_apply_one,
      ← hfix1, ← mul_sub, abs_mul]

/-- Global componentwise Lipschitz bound for `loziMap a b` around any equilibrium `xStar` when
`a ≥ 0` and `b ≥ 0`. -/
theorem lozi_global_componentwise_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar) (p : Fin 2 → ℝ) (i : Fin 2) :
    |loziMap a b p i - xStar i| ≤ ∑ j : Fin 2, ctrlMatrix a 1 b i j * |p j - xStar j| := by
  simpa only [abs_of_nonneg ha, abs_of_nonneg hb] using lozi_global_abs_lipschitz hxStar p i

end FactorizationAndLipschitz

/-! ### 3. Step-Independent (Constant) VMTOC for Lozi -/

section ConstantVMTOC

/-- Right half-plane controlled Jacobian `[[-(1 - α) * a, 1 - α], [(1 - β) * b, 0]]` of
constant VMTOC for `loziMap a b`. -/
def loziJacobian (a b α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ctrlMatrix (-(1 - α) * a) (1 - α) ((1 - β) * b)

/-- Definitional expansion of `loziJacobian`. -/
theorem loziJacobian_def (a b α β : ℝ) :
    loziJacobian a b α β = ctrlMatrix (-(1 - α) * a) (1 - α) ((1 - β) * b) := rfl

/-- Schur–Cohn spectral stability equivalence for `loziJacobian a b α β`: for `a > 0`, `b > 0`,
`α < 1`, and `β ≤ 1`, all complex eigenvalues lie strictly inside the open unit disk if and only
if `1 - α < 1 / (a + (1 - β) * b)`. -/
theorem lozi_const_schurCohn_iff {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : α < 1) (hβ : β ≤ 1) :
    (∀ μ : ℂ, Polynomial.aeval μ
        ((loziJacobian a b α β).map (algebraMap ℝ ℂ)).charpoly = 0 → ‖μ‖ < 1) ↔
      1 - α < 1 / (a + (1 - β) * b) := by
  rw [loziJacobian_def, abs_eigenvalue_lt_one_iff_trace_det, ctrlMatrix_trace, ctrlMatrix_det]
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ
  have hden : 0 < a + (1 - β) * b := by positivity
  have hdet_lt : 1 + -((1 - α) * ((1 - β) * b)) < 2 := by
    have hnn : 0 ≤ (1 - α) * ((1 - β) * b) := by positivity
    linarith
  have htr_abs : |-(1 - α) * a| = (1 - α) * a := by
    rw [abs_mul, abs_neg, abs_of_pos h1α, abs_of_pos ha]
  rw [htr_abs, lt_div_iff₀ hden]
  exact ⟨fun ⟨h1, _⟩ => by linarith, fun hmul => ⟨by linarith, hdet_lt⟩⟩

private lemma l2_norm_toLp_le_two_mul_pi (w : Fin 2 → ℝ) : ‖WithLp.toLp 2 w‖ ≤ 2 * ‖w‖ := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hterm : ∀ i : Fin 2, ‖w i‖ ^ 2 ≤ ‖w‖ ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w i) 2
  calc ∑ i : Fin 2, ‖w i‖ ^ 2 ≤ ∑ _i : Fin 2, ‖w‖ ^ 2 := Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * ‖w‖ ^ 2 := by simp
    _ ≤ (2 * ‖w‖) ^ 2 := by nlinarith [sq_nonneg ‖w‖]

private lemma toEuclideanLin_inv_mul_self {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsUnit P.det)
    (v : EuclideanSpace ℝ (Fin 2)) : P⁻¹.toEuclideanLin (P.toEuclideanLin v) = v := by
  have hcomp : P⁻¹.toEuclideanLin (P.toEuclideanLin v) = (P⁻¹ * P).toEuclideanLin v := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hcomp, Matrix.nonsing_inv_mul P hP, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- Local asymptotic stability of the right half-plane equilibrium `loziEqPos a b` under constant
diagonal VMTOC when `1 - α < 1 / (a + (1 - β) * b)`. -/
theorem lozi_const_vmtoc_locally_asymptoticallyStable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hpos : -a < 1 - b) {α β : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hcond : 1 - α < 1 / (a + (1 - β) * b)) :
    ∃ R > 0, IsAsymptoticallyStableInBall
      (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (loziMap a b) (loziEqPos a b)
        (fun _ => Matrix.diagonal ![α, β]))
      (loziEqPos a b) R := by
  let xStar : Fin 2 → ℝ := loziEqPos a b
  have hxStar0 : 0 < xStar 0 := loziEqPos_zero_pos hpos
  have hxStar_fix : loziMap a b xStar = xStar := loziEqPos_fixed hpos
  have hTD := (abs_eigenvalue_lt_one_iff_trace_det (loziJacobian a b α β)).mp
    ((lozi_const_schurCohn_iff ha hb hα.2 hβ.2.le).mpr hcond)
  obtain ⟨P, hP, ν, hν, hcontr⟩ := exists_adapted_norm_contraction_of_trace_det hTD.1 hTD.2
  let P_clm := P.toEuclideanLin.toContinuousLinearMap
  let Pinv_clm := P⁻¹.toEuclideanLin.toContinuousLinearMap
  let C₁ : ℝ := max 1 ‖Pinv_clm‖
  let C₂ : ℝ := max 1 ‖P_clm‖
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le (le_max_left 1 _)
  have hC₂_pos : 0 < C₂ := zero_lt_one.trans_le (le_max_left 1 _)
  let qnorm : (Fin 2 → ℝ) → ℝ := fun w => ‖P.toEuclideanLin (WithLp.toLp 2 w)‖
  have hnorm_le : ∀ w : Fin 2 → ℝ, ‖w‖ ≤ C₁ * qnorm w := fun w => by
    have hpi : ‖w‖ ≤ ‖WithLp.toLp 2 w‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => PiLp.norm_apply_le (WithLp.toLp 2 w) i
    have heq : WithLp.toLp 2 w = Pinv_clm (P.toEuclideanLin (WithLp.toLp 2 w)) :=
      (toEuclideanLin_inv_mul_self hP (WithLp.toLp 2 w)).symm
    calc ‖w‖ ≤ ‖Pinv_clm (P.toEuclideanLin (WithLp.toLp 2 w))‖ := by rwa [← heq]
      _ ≤ ‖Pinv_clm‖ * qnorm w := Pinv_clm.le_opNorm _
      _ ≤ C₁ * qnorm w := mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _)
  have hqnorm_le : ∀ w : Fin 2 → ℝ, qnorm w ≤ 2 * C₂ * ‖w‖ := fun w => by
    calc qnorm w = ‖P_clm (WithLp.toLp 2 w)‖ := rfl
      _ ≤ ‖P_clm‖ * ‖WithLp.toLp 2 w‖ := P_clm.le_opNorm _
      _ ≤ C₂ * (2 * ‖w‖) := mul_le_mul (le_max_right 1 _) (l2_norm_toLp_le_two_mul_pi w)
          (norm_nonneg _) hC₂_pos.le
      _ = 2 * C₂ * ‖w‖ := by ring
  let r : ℝ := xStar 0 / C₁
  let R : ℝ := r / (2 * C₂)
  have hR_pos : 0 < R := div_pos (div_pos hxStar0 hC₁_pos) (by positivity)
  let orbit := vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (loziMap a b) xStar
    (fun _ => Matrix.diagonal ![α, β])
  have hdecay : ∀ p₀ ∈ Metric.ball xStar R, ∀ n : ℕ,
      qnorm (orbit p₀ n - xStar) ≤ ν ^ n * qnorm (p₀ - xStar) ∧ qnorm (orbit p₀ n - xStar) < r := by
    intro p₀ hp₀ n
    have hp₀_q : qnorm (p₀ - xStar) < r := by
      have hp₀_lt : ‖p₀ - xStar‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hp₀
      calc qnorm (p₀ - xStar) ≤ 2 * C₂ * ‖p₀ - xStar‖ := hqnorm_le _
        _ < 2 * C₂ * R := mul_lt_mul_of_pos_left hp₀_lt (by positivity)
        _ = r := by dsimp [R]; field_simp [hC₂_pos.ne']
    induction n with
    | zero => simpa [orbit] using hp₀_q
    | succ n ih =>
      obtain ⟨ih_pow, ih_r⟩ := ih
      have hp_pos : 0 ≤ (orbit p₀ n) 0 := by
        have h0 : |orbit p₀ n 0 - xStar 0| ≤ ‖orbit p₀ n - xStar‖ :=
          norm_le_pi_norm (orbit p₀ n - xStar) 0
        have h1 : |orbit p₀ n 0 - xStar 0| < xStar 0 := by
          calc |orbit p₀ n 0 - xStar 0| ≤ ‖orbit p₀ n - xStar‖ := h0
            _ ≤ C₁ * qnorm (orbit p₀ n - xStar) := hnorm_le _
            _ < C₁ * r := mul_lt_mul_of_pos_left ih_r hC₁_pos
            _ = xStar 0 := by dsimp [r]; field_simp [hC₁_pos.ne']
        linarith [(abs_lt.mp h1).1]
      have hstep_vec : orbit p₀ (n + 1) - xStar = loziJacobian a b α β *ᵥ (orbit p₀ n - xStar) := by
        dsimp only [orbit]; rw [vmtocOrbit_succ, vmtocStep_sub_eq, loziJacobian_def]
        exact lozi_controlled_sub_eq_mulVec_pos hxStar_fix hxStar0.le hp_pos
      have hstep_q : qnorm (orbit p₀ (n + 1) - xStar) ≤ ν * qnorm (orbit p₀ n - xStar) := by
        dsimp only [qnorm]
        rw [show WithLp.toLp 2 (orbit p₀ (n + 1) - xStar) =
            (loziJacobian a b α β).toEuclideanLin (WithLp.toLp 2 (orbit p₀ n - xStar)) by
          rw [hstep_vec, Matrix.toEuclideanLin, Matrix.toLpLin_apply]]
        exact hcontr _
      have hpow_succ : qnorm (orbit p₀ (n + 1) - xStar) ≤ ν ^ (n + 1) * qnorm (p₀ - xStar) := by
        calc qnorm (orbit p₀ (n + 1) - xStar) ≤ ν * qnorm (orbit p₀ n - xStar) := hstep_q
          _ ≤ ν * (ν ^ n * qnorm (p₀ - xStar)) := mul_le_mul_of_nonneg_left ih_pow hν.1.le
          _ = ν ^ (n + 1) * qnorm (p₀ - xStar) := by rw [pow_succ', mul_assoc]
      refine ⟨hpow_succ, hpow_succ.trans_lt ?_⟩
      calc ν ^ (n + 1) * qnorm (p₀ - xStar) ≤ 1 * qnorm (p₀ - xStar) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hν.1.le hν.2.le) (norm_nonneg _)
        _ < r := by simpa only [one_mul] using hp₀_q
  let K : ℝ := 2 * C₁ * C₂
  have hK_pos : 0 < K := by positivity
  have hbound : ∀ p₀ ∈ Metric.ball xStar R, ∀ n : ℕ,
      ‖orbit p₀ n - xStar‖ ≤ K * ν ^ n * ‖p₀ - xStar‖ := fun p₀ hp₀ n => by
    calc ‖orbit p₀ n - xStar‖ ≤ C₁ * qnorm (orbit p₀ n - xStar) := hnorm_le _
      _ ≤ C₁ * (ν ^ n * qnorm (p₀ - xStar)) :=
          mul_le_mul_of_nonneg_left (hdecay p₀ hp₀ n).1 hC₁_pos.le
      _ ≤ C₁ * (ν ^ n * (2 * C₂ * ‖p₀ - xStar‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hqnorm_le _) (pow_nonneg hν.1.le n)) hC₁_pos.le
      _ = K * ν ^ n * ‖p₀ - xStar‖ := by dsimp [K]; ring
  refine ⟨R, hR_pos,
    (isAsymptoticallyStableInBall_iff _ _ _).mpr ⟨fun ε hε => ?_, fun p₀ hp₀ => ?_⟩⟩
  · refine ⟨ε / K, div_pos hε hK_pos, fun p₀ hp₀ hp₀_lt n => ?_⟩
    calc ‖orbit p₀ n - xStar‖ ≤ K * ν ^ n * ‖p₀ - xStar‖ := hbound p₀ hp₀ n
      _ ≤ K * 1 * ‖p₀ - xStar‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hν.1.le hν.2.le) hK_pos.le) (norm_nonneg _)
      _ < K * 1 * (ε / K) := mul_lt_mul_of_pos_left hp₀_lt (by positivity)
      _ = ε := by field_simp [hK_pos.ne']
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => K * ν ^ n * ‖p₀ - xStar‖) atTop (nhds 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hν.1.le hν.2).const_mul K).mul_const ‖p₀ - xStar‖
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hbound p₀ hp₀ n) hlim

/-- Constant VMTOC stabilization for `a = 7 / 5`, `b = 3 / 10`, `β = 0`, and `α ∈ (7 / 17, 1)`. -/
theorem lozi_const_vmtoc_sevenFifths_threeTenths_beta_zero {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hgt : 7 / 17 < α) :
    (∀ μ : ℂ, Polynomial.aeval μ
        ((loziJacobian (7 / 5) (3 / 10) α 0).map (algebraMap ℝ ℂ)).charpoly = 0 → ‖μ‖ < 1) ∧
    ∃ R > 0, IsAsymptoticallyStableInBall
      (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (loziMap (7 / 5) (3 / 10)) ![10 / 21, 1 / 7]
        (fun _ => Matrix.diagonal ![α, 0]))
      ![10 / 21, 1 / 7] R := by
  have hcond : 1 - α < 1 / ((7 / 5 : ℝ) + (1 - 0) * (3 / 10)) := by linarith
  refine ⟨(lozi_const_schurCohn_iff (by norm_num) (by norm_num) hα.2 (by norm_num)).mpr hcond, ?_⟩
  simpa only [loziEqPos_sevenFifths_threeTenths] using
    lozi_const_vmtoc_locally_asymptoticallyStable (a := 7 / 5) (b := 3 / 10) (by norm_num)
      (by norm_num) (by norm_num) hα ⟨le_rfl, zero_lt_one⟩ hcond

/-- Constant VMTOC stabilization for `a = 7 / 5`, `b = 3 / 10`, `β = 9 / 10`, and
`α ∈ (43 / 143, 1)`. -/
theorem lozi_const_vmtoc_sevenFifths_threeTenths_beta_nineTenths {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hgt : 43 / 143 < α) :
    (∀ μ : ℂ, Polynomial.aeval μ
        ((loziJacobian (7 / 5) (3 / 10) α (9 / 10)).map (algebraMap ℝ ℂ)).charpoly = 0 →
        ‖μ‖ < 1) ∧
    ∃ R > 0, IsAsymptoticallyStableInBall
      (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (loziMap (7 / 5) (3 / 10)) ![10 / 21, 1 / 7]
        (fun _ => Matrix.diagonal ![α, 9 / 10]))
      ![10 / 21, 1 / 7] R := by
  have hcond : 1 - α < 1 / ((7 / 5 : ℝ) + (1 - 9 / 10) * (3 / 10)) := by linarith
  refine ⟨(lozi_const_schurCohn_iff (by norm_num) (by norm_num) hα.2 (by norm_num)).mpr hcond, ?_⟩
  simpa only [loziEqPos_sevenFifths_threeTenths] using
    lozi_const_vmtoc_locally_asymptoticallyStable (a := 7 / 5) (b := 3 / 10) (by norm_num)
      (by norm_num) (by norm_num) hα ⟨by norm_num, by norm_num⟩ hcond

end ConstantVMTOC

/-! ### 4. Global and Norm-Specific Variable VMTOC Stabilization -/

section VariableVMTOCByNorm

private lemma global_vmtoc_contraction {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Module.Basis (Fin m) ℝ E} {F : E → E} {xStar : E} {U : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {νStar : ℝ} (hν : νStar ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ n ≥ 1, ∀ x : E, ‖Matrix.toLin b b (1 - U n) (F x - xStar)‖ ≤ νStar * ‖x - xStar‖)
    (x₀ : E) (n : ℕ) :
    ‖vmtocOrbit b F xStar U x₀ n - xStar‖ ≤ νStar ^ n * ‖x₀ - xStar‖ :=
  (vmtocOrbit_mem_ball_and_norm_le (R := ‖x₀ - xStar‖ + 1) hν (fun k hk x _ => hcontr k hk x)
    (by rw [Metric.mem_ball, dist_eq_norm]; linarith) n).2

private lemma global_vmtoc_tendsto {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Module.Basis (Fin m) ℝ E} {F : E → E} {xStar : E} {U : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {νStar : ℝ} (hν : νStar ∈ Set.Ioo (0 : ℝ) 1)
    (hcontr : ∀ n ≥ 1, ∀ x : E, ‖Matrix.toLin b b (1 - U n) (F x - xStar)‖ ≤ νStar * ‖x - xStar‖)
    (x₀ : E) :
    Tendsto (vmtocOrbit b F xStar U x₀) atTop (nhds xStar) :=
  vmtocOrbit_tendsto (R := ‖x₀ - xStar‖ + 1) hν (fun k hk x _ => hcontr k hk x)
    (by rw [Metric.mem_ball, dist_eq_norm]; linarith)

private lemma lozi_abs_controlled_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar)
    {α αStar β βStar : ℝ} (hα : αStar ≤ α) (hα1 : α ≤ 1) (hβ : βStar ≤ β) (hβ1 : β ≤ 1)
    (p : Fin 2 → ℝ) (i : Fin 2) :
    |(Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (1 - Matrix.diagonal ![α, β]) (loziMap a b p - xStar)) i| ≤
      (ctrlMatrix ((1 - αStar) * a) (1 - αStar) ((1 - βStar) * b) *ᵥ
        (fun j => |p j - xStar j|)) i := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have h1α_le : 1 - α ≤ 1 - αStar := sub_le_sub_left hα 1
  have h1β_le : 1 - β ≤ 1 - βStar := sub_le_sub_left hβ 1
  rw [toLin_one_sub_diagonal_apply]
  revert i; rw [Fin.forall_fin_two]; constructor
  · simp only [↓reduceIte, abs_mul, abs_of_nonneg h1α, ctrlMatrix_mulVec, Matrix.cons_val_zero]
    have hcomp := lozi_global_componentwise_lipschitz ha hb hxStar p 0
    rw [Fin.sum_univ_two, ctrlMatrix_00, ctrlMatrix_01, one_mul] at hcomp
    calc (1 - α) * |loziMap a b p 0 - xStar 0|
        ≤ (1 - α) * (a * |p 0 - xStar 0| + |p 1 - xStar 1|) :=
          mul_le_mul_of_nonneg_left hcomp h1α
      _ ≤ (1 - αStar) * (a * |p 0 - xStar 0| + |p 1 - xStar 1|) :=
          mul_le_mul_of_nonneg_right h1α_le (by positivity)
      _ = (1 - αStar) * a * |p 0 - xStar 0| + (1 - αStar) * |p 1 - xStar 1| := by ring
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, abs_mul, abs_of_nonneg h1β,
      ctrlMatrix_mulVec, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcomp := lozi_global_componentwise_lipschitz ha hb hxStar p 1
    rw [Fin.sum_univ_two, ctrlMatrix_10, ctrlMatrix_11, zero_mul, add_zero] at hcomp
    calc (1 - β) * |loziMap a b p 1 - xStar 1|
        ≤ (1 - β) * (b * |p 0 - xStar 0|) := mul_le_mul_of_nonneg_left hcomp h1β
      _ ≤ (1 - βStar) * (b * |p 0 - xStar 0|) := mul_le_mul_of_nonneg_right h1β_le (by positivity)
      _ = (1 - βStar) * b * |p 0 - xStar 0| := by ring

private lemma lozi_linfty_step_norm_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar)
    {α αStar β βStar : ℝ} (hα : αStar ≤ α) (hα1 : α ≤ 1) (hβ : βStar ≤ β) (hβ1 : β ≤ 1)
    (p : Fin 2 → ℝ) :
    ‖Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (1 - Matrix.diagonal ![α, β]) (loziMap a b p - xStar)‖ ≤
      max ((1 - αStar) * (1 + a)) ((1 - βStar) * b) * ‖p - xStar‖ := by
  have h1αStar : 0 ≤ 1 - αStar := sub_nonneg.mpr (hα.trans hα1)
  have h1βStar : 0 ≤ 1 - βStar := sub_nonneg.mpr (hβ.trans hβ1)
  let B := ctrlMatrix ((1 - αStar) * a) (1 - αStar) ((1 - βStar) * b)
  let w : Fin 2 → ℝ := fun j => |p j - xStar j|
  have hw_norm : ‖w‖ = ‖p - xStar‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      by simpa only [w, Pi.sub_apply, Real.norm_eq_abs, abs_abs] using
        norm_le_pi_norm (p - xStar) i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      by simpa only [w, Pi.sub_apply, Real.norm_eq_abs, abs_abs] using norm_le_pi_norm w i)
  have hvec := linfty_mulVec_ctrlMatrix_le ((1 - αStar) * a) (1 - αStar) ((1 - βStar) * b) w
  have hmax_eq : max (|(1 - αStar) * a| + |1 - αStar|) |(1 - βStar) * b| =
      max ((1 - αStar) * (1 + a)) ((1 - βStar) * b) := by
    rw [abs_of_nonneg (mul_nonneg h1αStar ha), abs_of_nonneg h1αStar,
      abs_of_nonneg (mul_nonneg h1βStar hb)]
    congr 1; ring
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  intro i
  calc ‖(Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
          (1 - Matrix.diagonal ![α, β]) (loziMap a b p - xStar)) i‖
      = |(Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
          (1 - Matrix.diagonal ![α, β]) (loziMap a b p - xStar)) i| := Real.norm_eq_abs _
    _ ≤ (B *ᵥ w) i := lozi_abs_controlled_sub_le ha hb hxStar hα hα1 hβ hβ1 p i
    _ ≤ |(B *ᵥ w) i| := le_abs_self _
    _ ≤ ‖B *ᵥ w‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (B *ᵥ w) i
    _ ≤ max ((1 - αStar) * (1 + a)) ((1 - βStar) * b) * ‖p - xStar‖ := by
        simpa only [hmax_eq, hw_norm] using hvec

private lemma linfty_contraction_mem_Ioo {a b αStar βStar : ℝ} (ha : 0 ≤ a)
    {αn : ℕ → ℝ} (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1)
    (hν : max ((1 - αStar) * (1 + a)) ((1 - βStar) * b) < 1) :
    max ((1 - αStar) * (1 + a)) ((1 - βStar) * b) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(mul_pos (sub_pos.mpr ((hαn 0).1.trans_lt (hαn 0).2)) (by linarith)).trans_le (le_max_left _ _),
    hν⟩

/-- Global `ℓ_∞` contraction bound on the entire plane for variable VMTOC of `loziMap a b`. -/
theorem lozi_global_linfty_vmtoc_contraction {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar) {αStar βStar : ℝ} {αn βn : ℕ → ℝ}
    (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1) (hβn : ∀ n, βStar ≤ βn n ∧ βn n < 1)
    (hν : max ((1 - αStar) * (1 + a)) ((1 - βStar) * b) < 1) (p₀ : Fin 2 → ℝ) (n : ℕ) :
    ‖vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (loziMap a b) xStar
        (fun k => Matrix.diagonal ![αn k, βn k]) p₀ n - xStar‖ ≤
      (max ((1 - αStar) * (1 + a)) ((1 - βStar) * b)) ^ n * ‖p₀ - xStar‖ :=
  global_vmtoc_contraction (linfty_contraction_mem_Ioo ha hαn hν)
    (fun k _ p => lozi_linfty_step_norm_le ha hb hxStar (hαn k).1 (hαn k).2.le
      (hβn k).1 (hβn k).2.le p) p₀ n

/-- Global `ℓ_∞` convergence to `xStar` from every initial point in `ℝ^2` for variable VMTOC. -/
theorem lozi_global_linfty_vmtoc_tendsto {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar) {αStar βStar : ℝ} {αn βn : ℕ → ℝ}
    (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1) (hβn : ∀ n, βStar ≤ βn n ∧ βn n < 1)
    (hν : max ((1 - αStar) * (1 + a)) ((1 - βStar) * b) < 1) (p₀ : Fin 2 → ℝ) :
    Tendsto (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (loziMap a b) xStar
      (fun k => Matrix.diagonal ![αn k, βn k]) p₀) atTop (nhds xStar) :=
  global_vmtoc_tendsto (linfty_contraction_mem_Ioo ha hαn hν)
    (fun k _ p => lozi_linfty_step_norm_le ha hb hxStar (hαn k).1 (hαn k).2.le
      (hβn k).1 (hβn k).2.le p) p₀

/-- Asymptotic stability in every ball `Metric.ball xStar R` in `ℓ_∞` for variable VMTOC. -/
theorem lozi_linfty_vmtoc_asymptoticallyStable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar) {αStar βStar : ℝ} {αn βn : ℕ → ℝ}
    (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1) (hβn : ∀ n, βStar ≤ βn n ∧ βn n < 1)
    (hν : max ((1 - αStar) * (1 + a)) ((1 - βStar) * b) < 1) (R : ℝ) :
    IsAsymptoticallyStableInBall (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (loziMap a b) xStar
      (fun k => Matrix.diagonal ![αn k, βn k])) xStar R :=
  isAsymptoticallyStableInBall_vmtoc (linfty_contraction_mem_Ioo ha hαn hν)
    fun k _ p _ => lozi_linfty_step_norm_le ha hb hxStar (hαn k).1 (hαn k).2.le
      (hβn k).1 (hβn k).2.le p

/-- Global `ℓ_∞` stabilization for `a = 7 / 5`, `b = 3 / 10` when `7 / 12 < αStar`,
`βStar ∈ [0, 1)`. -/
theorem lozi_global_linfty_sevenFifths_threeTenths
    {xStar : Fin 2 → ℝ} (hxStar : loziMap (7 / 5) (3 / 10) xStar = xStar)
    {αStar βStar : ℝ} (hαStar : 7 / 12 < αStar) (hβStar : βStar ∈ Set.Ico (0 : ℝ) 1)
    {αn βn : ℕ → ℝ} (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1) (hβn : ∀ n, βStar ≤ βn n ∧ βn n < 1)
    (p₀ : Fin 2 → ℝ) :
    Tendsto (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (loziMap (7 / 5) (3 / 10)) xStar
      (fun k => Matrix.diagonal ![αn k, βn k]) p₀) atTop (nhds xStar) :=
  lozi_global_linfty_vmtoc_tendsto (by norm_num) (by norm_num) hxStar hαn hβn
    (max_lt (by linarith) (by linarith [hβStar.1])) p₀

/-- Concrete `ℓ_∞` stabilization for `a = 7 / 5`, `b = 3 / 10` with `α_* = 584 / 1000` and
`β_n ∈ [0, 1)`. -/
theorem lozi_linfty_sevenFifths_threeTenths_concrete
    {xStar : Fin 2 → ℝ} (hxStar : loziMap (7 / 5) (3 / 10) xStar = xStar)
    {αn βn : ℕ → ℝ} (hαn : ∀ n, 584 / 1000 ≤ αn n ∧ αn n < 1)
    (hβn : ∀ n, 0 ≤ βn n ∧ βn n < 1) (R : ℝ) :
    IsAsymptoticallyStableInBall (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (loziMap (7 / 5) (3 / 10))
      xStar (fun k => Matrix.diagonal ![αn k, βn k])) xStar R ∧
      ∀ p₀, Tendsto (vmtocOrbit (Pi.basisFun ℝ (Fin 2)) (loziMap (7 / 5) (3 / 10)) xStar
        (fun k => Matrix.diagonal ![αn k, βn k]) p₀) atTop (nhds xStar) := by
  have hν : max ((1 - (584 / 1000 : ℝ)) * (1 + 7 / 5)) ((1 - 0) * (3 / 10)) < 1 := by norm_num
  exact ⟨lozi_linfty_vmtoc_asymptoticallyStable (by norm_num) (by norm_num) hxStar hαn hβn hν R,
    fun p₀ => lozi_global_linfty_vmtoc_tendsto (by norm_num) (by norm_num) hxStar hαn hβn hν p₀⟩

private lemma lozi_l1_step_norm_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar)
    {α αStar β βStar νStar : ℝ} (hα : αStar ≤ α) (hα1 : α ≤ 1) (hβ : βStar ≤ β) (hβ1 : β ≤ 1)
    (h1 : (1 - αStar) * a + (1 - βStar) * b ≤ νStar) (h2 : 1 - αStar ≤ νStar)
    (p : PiLp 1 (fun _ : Fin 2 => ℝ)) :
    ‖Matrix.toLin (PiLp.basisFun 1 ℝ (Fin 2)) (PiLp.basisFun 1 ℝ (Fin 2))
        (1 - Matrix.diagonal ![α, β])
        (WithLp.toLp 1 (loziMap a b (WithLp.ofLp p)) - WithLp.toLp 1 xStar)‖ ≤
      νStar * ‖p - WithLp.toLp 1 xStar‖ := by
  have h1αStar : 0 ≤ 1 - αStar := sub_nonneg.mpr (hα.trans hα1)
  have h1βStar : 0 ≤ 1 - βStar := sub_nonneg.mpr (hβ.trans hβ1)
  let B := ctrlMatrix ((1 - αStar) * a) (1 - αStar) ((1 - βStar) * b)
  let w : PiLp 1 (fun _ : Fin 2 => ℝ) := WithLp.toLp 1 (fun j => |p.ofLp j - xStar j|)
  have hw_norm : ‖w‖ = ‖p - WithLp.toLp 1 xStar‖ := by
    simp only [PiLp.norm_eq_of_L1, Fin.sum_univ_two, w, Real.norm_eq_abs, abs_abs]; rfl
  have hlin_eq : Matrix.toLin (PiLp.basisFun 1 ℝ (Fin 2)) (PiLp.basisFun 1 ℝ (Fin 2))
        (1 - Matrix.diagonal ![α, β])
        (WithLp.toLp 1 (loziMap a b (WithLp.ofLp p)) - WithLp.toLp 1 xStar) =
      WithLp.toLp 1 (Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (1 - Matrix.diagonal ![α, β]) (loziMap a b p.ofLp - xStar)) := by
    rw [← Matrix.toLpLin_eq_toLin, Matrix.toLpLin_apply, Matrix.toLin_eq_toLin',
      Matrix.toLin'_apply]
    rfl
  rw [hlin_eq]
  have hnorm_le_B : ‖WithLp.toLp 1 (Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (1 - Matrix.diagonal ![α, β]) (loziMap a b p.ofLp - xStar))‖ ≤
      ‖WithLp.toLp 1 (B *ᵥ w.ofLp)‖ := by
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    exact add_le_add
      ((lozi_abs_controlled_sub_le ha hb hxStar hα hα1 hβ hβ1 p.ofLp 0).trans (le_abs_self _))
      ((lozi_abs_controlled_sub_le ha hb hxStar hα hα1 hβ hβ1 p.ofLp 1).trans (le_abs_self _))
  have hB_le : ‖WithLp.toLp 1 (B *ᵥ w.ofLp)‖ ≤ νStar * ‖w‖ := by
    have hmax_le : max (|(1 - αStar) * a| + |(1 - βStar) * b|) |1 - αStar| ≤ νStar := by
      rw [abs_of_nonneg (mul_nonneg h1αStar ha), abs_of_nonneg (mul_nonneg h1βStar hb),
        abs_of_nonneg h1αStar]
      exact max_le h1 h2
    exact (l1_mulVec_ctrlMatrix_le _ _ _ w).trans
      (mul_le_mul_of_nonneg_right hmax_le (norm_nonneg w))
  exact hnorm_le_B.trans (by simpa only [hw_norm] using hB_le)

private lemma l1_contraction_mem_Ioo {αStar νStar : ℝ} {αn : ℕ → ℝ}
    (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1) (h2 : 1 - αStar ≤ νStar) (hν : νStar < 1) :
    νStar ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨(sub_pos.mpr ((hαn 0).1.trans_lt (hαn 0).2)).trans_le h2, hν⟩

/-- Global `ℓ_1` contraction bound on `PiLp 1 (fun _ : Fin 2 => ℝ)` for variable VMTOC. -/
theorem lozi_global_l1_vmtoc_contraction {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar) {αStar βStar νStar : ℝ}
    {αn βn : ℕ → ℝ} (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1) (hβn : ∀ n, βStar ≤ βn n ∧ βn n < 1)
    (h1 : (1 - αStar) * a + (1 - βStar) * b ≤ νStar) (h2 : 1 - αStar ≤ νStar) (hν : νStar < 1)
    (p₀ : PiLp 1 (fun _ : Fin 2 => ℝ)) (n : ℕ) :
    ‖vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2)) (fun x => WithLp.toLp 1 (loziMap a b (WithLp.ofLp x)))
        (WithLp.toLp 1 xStar) (fun k => Matrix.diagonal ![αn k, βn k]) p₀ n -
        WithLp.toLp 1 xStar‖ ≤ νStar ^ n * ‖p₀ - WithLp.toLp 1 xStar‖ :=
  global_vmtoc_contraction (l1_contraction_mem_Ioo hαn h2 hν)
    (fun k _ p => lozi_l1_step_norm_le ha hb hxStar (hαn k).1 (hαn k).2.le
      (hβn k).1 (hβn k).2.le h1 h2 p) p₀ n

/-- Global `ℓ_1` convergence to `WithLp.toLp 1 xStar` for variable VMTOC of `loziMap a b`. -/
theorem lozi_global_l1_vmtoc_tendsto {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar) {αStar βStar νStar : ℝ}
    {αn βn : ℕ → ℝ} (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1) (hβn : ∀ n, βStar ≤ βn n ∧ βn n < 1)
    (h1 : (1 - αStar) * a + (1 - βStar) * b ≤ νStar) (h2 : 1 - αStar ≤ νStar) (hν : νStar < 1)
    (p₀ : PiLp 1 (fun _ : Fin 2 => ℝ)) :
    Tendsto (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
      (fun x => WithLp.toLp 1 (loziMap a b (WithLp.ofLp x)))
      (WithLp.toLp 1 xStar) (fun k => Matrix.diagonal ![αn k, βn k]) p₀)
      atTop (nhds (WithLp.toLp 1 xStar)) :=
  global_vmtoc_tendsto (l1_contraction_mem_Ioo hαn h2 hν)
    (fun k _ p => lozi_l1_step_norm_le ha hb hxStar (hαn k).1 (hαn k).2.le
      (hβn k).1 (hβn k).2.le h1 h2 p) p₀

/-- Asymptotic stability in every ball in `ℓ_1` (`PiLp 1`) for variable VMTOC of `loziMap a b`. -/
theorem lozi_l1_vmtoc_asymptoticallyStable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar) {αStar βStar νStar : ℝ}
    {αn βn : ℕ → ℝ} (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1) (hβn : ∀ n, βStar ≤ βn n ∧ βn n < 1)
    (h1 : (1 - αStar) * a + (1 - βStar) * b ≤ νStar) (h2 : 1 - αStar ≤ νStar) (hν : νStar < 1)
    (R : ℝ) :
    IsAsymptoticallyStableInBall (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
      (fun x => WithLp.toLp 1 (loziMap a b (WithLp.ofLp x)))
      (WithLp.toLp 1 xStar) (fun k => Matrix.diagonal ![αn k, βn k]))
      (WithLp.toLp 1 xStar) R :=
  isAsymptoticallyStableInBall_vmtoc (l1_contraction_mem_Ioo hαn h2 hν)
    fun k _ p _ => lozi_l1_step_norm_le ha hb hxStar (hαn k).1 (hαn k).2.le
      (hβn k).1 (hβn k).2.le h1 h2 p

/-- `ℓ_1` variable VMTOC stabilization for `a = 7 / 5`, `b = 3 / 10`, and `β_n ≥ 0` whenever
`1 / 2 < αStar`. -/
theorem lozi_l1_sevenFifths_threeTenths_beta_zero
    {xStar : Fin 2 → ℝ} (hxStar : loziMap (7 / 5) (3 / 10) xStar = xStar)
    {αStar : ℝ} (hαStar : 1 / 2 < αStar) {αn βn : ℕ → ℝ}
    (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1) (hβn : ∀ n, 0 ≤ βn n ∧ βn n < 1) (R : ℝ) :
    IsAsymptoticallyStableInBall (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
        (fun x => WithLp.toLp 1 (loziMap (7 / 5) (3 / 10) (WithLp.ofLp x)))
        (WithLp.toLp 1 xStar) (fun k => Matrix.diagonal ![αn k, βn k]))
        (WithLp.toLp 1 xStar) R ∧
      ∀ p₀, Tendsto (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
        (fun x => WithLp.toLp 1 (loziMap (7 / 5) (3 / 10) (WithLp.ofLp x)))
        (WithLp.toLp 1 xStar) (fun k => Matrix.diagonal ![αn k, βn k]) p₀)
        atTop (nhds (WithLp.toLp 1 xStar)) := by
  let νStar : ℝ := max ((1 - αStar) * (7 / 5) + (1 - 0) * (3 / 10)) (1 - αStar)
  have hν : νStar < 1 := max_lt (by linarith) (by linarith)
  exact ⟨lozi_l1_vmtoc_asymptoticallyStable (by norm_num) (by norm_num) hxStar hαn hβn
      (le_max_left _ _) (le_max_right _ _) hν R,
    fun p₀ => lozi_global_l1_vmtoc_tendsto (by norm_num) (by norm_num) hxStar hαn hβn
      (le_max_left _ _) (le_max_right _ _) hν p₀⟩

/-- `ℓ_1` variable VMTOC stabilization for `a = 7 / 5`, `b = 3 / 10`, and `β_n ≥ 9 / 10`
whenever `43 / 140 < αStar`. -/
theorem lozi_l1_sevenFifths_threeTenths_beta_nineTenths
    {xStar : Fin 2 → ℝ} (hxStar : loziMap (7 / 5) (3 / 10) xStar = xStar)
    {αStar : ℝ} (hαStar : 43 / 140 < αStar) {αn βn : ℕ → ℝ}
    (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1) (hβn : ∀ n, 9 / 10 ≤ βn n ∧ βn n < 1) (R : ℝ) :
    IsAsymptoticallyStableInBall (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
        (fun x => WithLp.toLp 1 (loziMap (7 / 5) (3 / 10) (WithLp.ofLp x)))
        (WithLp.toLp 1 xStar) (fun k => Matrix.diagonal ![αn k, βn k]))
        (WithLp.toLp 1 xStar) R ∧
      ∀ p₀, Tendsto (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
        (fun x => WithLp.toLp 1 (loziMap (7 / 5) (3 / 10) (WithLp.ofLp x)))
        (WithLp.toLp 1 xStar) (fun k => Matrix.diagonal ![αn k, βn k]) p₀)
        atTop (nhds (WithLp.toLp 1 xStar)) := by
  let νStar : ℝ := max ((1 - αStar) * (7 / 5) + (1 - 9 / 10) * (3 / 10)) (1 - αStar)
  have hν : νStar < 1 := max_lt (by linarith) (by linarith)
  exact ⟨lozi_l1_vmtoc_asymptoticallyStable (by norm_num) (by norm_num) hxStar hαn hβn
      (le_max_left _ _) (le_max_right _ _) hν R,
    fun p₀ => lozi_global_l1_vmtoc_tendsto (by norm_num) (by norm_num) hxStar hαn hβn
      (le_max_left _ _) (le_max_right _ _) hν p₀⟩

/-- Concrete `ℓ_1` stabilization for `a = 7 / 5`, `b = 3 / 10`, `β_n ≥ 9 / 10`, and
`α_n ≥ 31 / 100`. -/
theorem lozi_l1_sevenFifths_threeTenths_beta_nineTenths_concrete
    {xStar : Fin 2 → ℝ} (hxStar : loziMap (7 / 5) (3 / 10) xStar = xStar)
    {αn βn : ℕ → ℝ} (hαn : ∀ n, 31 / 100 ≤ αn n ∧ αn n < 1)
    (hβn : ∀ n, 9 / 10 ≤ βn n ∧ βn n < 1) (R : ℝ) :
    IsAsymptoticallyStableInBall (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
        (fun x => WithLp.toLp 1 (loziMap (7 / 5) (3 / 10) (WithLp.ofLp x)))
        (WithLp.toLp 1 xStar) (fun k => Matrix.diagonal ![αn k, βn k]))
        (WithLp.toLp 1 xStar) R ∧
      ∀ p₀, Tendsto (vmtocOrbit (PiLp.basisFun 1 ℝ (Fin 2))
        (fun x => WithLp.toLp 1 (loziMap (7 / 5) (3 / 10) (WithLp.ofLp x)))
        (WithLp.toLp 1 xStar) (fun k => Matrix.diagonal ![αn k, βn k]) p₀)
        atTop (nhds (WithLp.toLp 1 xStar)) :=
  lozi_l1_sevenFifths_threeTenths_beta_nineTenths hxStar (by norm_num) hαn hβn R

private lemma lozi_l2_step_norm_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar)
    {α αStar β βStar ν : ℝ} (hα : αStar ≤ α) (hα1 : α ≤ 1) (hβ : βStar ≤ β) (hβ1 : β ≤ 1)
    (hB : open scoped Matrix.Norms.L2Operator in
      ‖ctrlMatrix (a * (1 - αStar)) (1 - αStar) ((1 - βStar) * b)‖ ≤ ν)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (1 - Matrix.diagonal ![α, β])
        (WithLp.toLp 2 (loziMap a b (WithLp.ofLp p)) - WithLp.toLp 2 xStar)‖ ≤
      ν * ‖p - WithLp.toLp 2 xStar‖ := by
  let B := ctrlMatrix (a * (1 - αStar)) (1 - αStar) ((1 - βStar) * b)
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j => |p.ofLp j - xStar j|)
  have hw_norm : ‖w‖ = ‖p - WithLp.toLp 2 xStar‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [w, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  let lhsVec := Matrix.toLin (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
    (1 - Matrix.diagonal ![α, β]) (loziMap a b p.ofLp - xStar)
  have hlin_eq : Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (1 - Matrix.diagonal ![α, β])
        (WithLp.toLp 2 (loziMap a b (WithLp.ofLp p)) - WithLp.toLp 2 xStar) =
      WithLp.toLp 2 lhsVec := by
    rw [EuclideanSpace.basisFun_toBasis, ← Matrix.toLpLin_eq_toLin, Matrix.toLpLin_apply]
    dsimp only [lhsVec]; rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
    rfl
  rw [hlin_eq]
  have hBeq : ctrlMatrix ((1 - αStar) * a) (1 - αStar) ((1 - βStar) * b) = B := by
    dsimp only [B]; rw [mul_comm (1 - αStar) a]
  have hsq_le : ‖WithLp.toLp 2 lhsVec‖ ^ 2 ≤ ‖B.toEuclideanLin w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : |lhsVec 0| ≤ (B *ᵥ w.ofLp) 0 := by
      rw [← hBeq]; exact lozi_abs_controlled_sub_le ha hb hxStar hα hα1 hβ hβ1 p.ofLp 0
    have h1 : |lhsVec 1| ≤ (B *ᵥ w.ofLp) 1 := by
      rw [← hBeq]; exact lozi_abs_controlled_sub_le ha hb hxStar hα hα1 hβ hβ1 p.ofLp 1
    have hB0 : B.toEuclideanLin w 0 = (B *ᵥ w.ofLp) 0 := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hB1 : B.toEuclideanLin w 1 = (B *ᵥ w.ofLp) 1 := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp only [Real.norm_eq_abs, sq_abs, hB0, hB1]
    exact add_le_add (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2)
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2)
  have hnorm_le_B : ‖WithLp.toLp 2 lhsVec‖ ≤ ‖B.toEuclideanLin w‖ := by
    nlinarith [norm_nonneg (WithLp.toLp 2 lhsVec), norm_nonneg (B.toEuclideanLin w)]
  have hBw : ‖B.toEuclideanLin w‖ ≤ ν * ‖w‖ := by
    have hmul : ‖B.toEuclideanLin w‖ ≤ open scoped Matrix.Norms.L2Operator in ‖B‖ * ‖w‖ := by
      change ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (B *ᵥ w.ofLp)‖ ≤ _
      exact Matrix.l2_opNorm_mulVec B w
    exact hmul.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg w))
  exact hnorm_le_B.trans (by simpa only [hw_norm] using hBw)

/-- Global `ℓ_2` (spectral) contraction bound on `EuclideanSpace ℝ (Fin 2)` for variable VMTOC. -/
theorem lozi_global_l2_vmtoc_contraction {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar) {αStar βStar : ℝ} {αn βn : ℕ → ℝ}
    (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1) (hβn : ∀ n, βStar ≤ βn n ∧ βn n < 1)
    (hb_sq : ((1 - βStar) * b) ^ 2 < 1)
    (hα_sq : (1 - αStar) ^ 2 * (a ^ 2 + 1 - ((1 - βStar) * b) ^ 2) < 1 - ((1 - βStar) * b) ^ 2) :
    ∃ ν ∈ Set.Ioo (0 : ℝ) 1, ∀ (p₀ : EuclideanSpace ℝ (Fin 2)) (n : ℕ),
      ‖vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (fun x => WithLp.toLp 2 (loziMap a b (WithLp.ofLp x)))
          (WithLp.toLp 2 xStar) (fun k => Matrix.diagonal ![αn k, βn k]) p₀ n -
          WithLp.toLp 2 xStar‖ ≤ ν ^ n * ‖p₀ - WithLp.toLp 2 xStar‖ := by
  obtain ⟨ν, hν, hB⟩ := exists_l2_opNorm_ctrlMatrix_lt_one hb_sq hα_sq
  exact ⟨ν, hν, fun p₀ n => global_vmtoc_contraction hν
    (fun k _ p => lozi_l2_step_norm_le ha hb hxStar (hαn k).1 (hαn k).2.le
      (hβn k).1 (hβn k).2.le hB p) p₀ n⟩

/-- Global `ℓ_2` convergence to `WithLp.toLp 2 xStar` for variable VMTOC of `loziMap a b`. -/
theorem lozi_global_l2_vmtoc_tendsto {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar) {αStar βStar : ℝ} {αn βn : ℕ → ℝ}
    (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1) (hβn : ∀ n, βStar ≤ βn n ∧ βn n < 1)
    (hb_sq : ((1 - βStar) * b) ^ 2 < 1)
    (hα_sq : (1 - αStar) ^ 2 * (a ^ 2 + 1 - ((1 - βStar) * b) ^ 2) < 1 - ((1 - βStar) * b) ^ 2)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fun x => WithLp.toLp 2 (loziMap a b (WithLp.ofLp x)))
      (WithLp.toLp 2 xStar) (fun k => Matrix.diagonal ![αn k, βn k]) p₀)
      atTop (nhds (WithLp.toLp 2 xStar)) := by
  obtain ⟨ν, hν, hB⟩ := exists_l2_opNorm_ctrlMatrix_lt_one hb_sq hα_sq
  exact global_vmtoc_tendsto hν (fun k _ p => lozi_l2_step_norm_le ha hb hxStar
    (hαn k).1 (hαn k).2.le (hβn k).1 (hβn k).2.le hB p) p₀

/-- Asymptotic stability in every ball in `ℓ_2` (`EuclideanSpace ℝ (Fin 2)`) for variable VMTOC. -/
theorem lozi_l2_vmtoc_asymptoticallyStable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a b xStar = xStar) {αStar βStar : ℝ} {αn βn : ℕ → ℝ}
    (hαn : ∀ n, αStar ≤ αn n ∧ αn n < 1) (hβn : ∀ n, βStar ≤ βn n ∧ βn n < 1)
    (hb_sq : ((1 - βStar) * b) ^ 2 < 1)
    (hα_sq : (1 - αStar) ^ 2 * (a ^ 2 + 1 - ((1 - βStar) * b) ^ 2) < 1 - ((1 - βStar) * b) ^ 2)
    (R : ℝ) :
    IsAsymptoticallyStableInBall (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fun x => WithLp.toLp 2 (loziMap a b (WithLp.ofLp x)))
      (WithLp.toLp 2 xStar) (fun k => Matrix.diagonal ![αn k, βn k]))
      (WithLp.toLp 2 xStar) R := by
  obtain ⟨ν, hν, hB⟩ := exists_l2_opNorm_ctrlMatrix_lt_one hb_sq hα_sq
  exact isAsymptoticallyStableInBall_vmtoc hν fun k _ p _ =>
    lozi_l2_step_norm_le ha hb hxStar (hαn k).1 (hαn k).2.le (hβn k).1 (hβn k).2.le hB p

/-- Spectral `ℓ_2` stabilization for `a = 7 / 5`, `b = 3 / 10`, `α_n ≥ 44 / 100`, `β_n ≥ 0`. -/
theorem lozi_l2_sevenFifths_threeTenths_beta_zero
    {xStar : Fin 2 → ℝ} (hxStar : loziMap (7 / 5) (3 / 10) xStar = xStar)
    {αn βn : ℕ → ℝ} (hαn : ∀ n, 44 / 100 ≤ αn n ∧ αn n < 1)
    (hβn : ∀ n, 0 ≤ βn n ∧ βn n < 1) (R : ℝ) :
    IsAsymptoticallyStableInBall (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fun x => WithLp.toLp 2 (loziMap (7 / 5) (3 / 10) (WithLp.ofLp x)))
        (WithLp.toLp 2 xStar) (fun k => Matrix.diagonal ![αn k, βn k]))
        (WithLp.toLp 2 xStar) R ∧
      ∀ p₀, Tendsto (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fun x => WithLp.toLp 2 (loziMap (7 / 5) (3 / 10) (WithLp.ofLp x)))
        (WithLp.toLp 2 xStar) (fun k => Matrix.diagonal ![αn k, βn k]) p₀)
        atTop (nhds (WithLp.toLp 2 xStar)) :=
  ⟨lozi_l2_vmtoc_asymptoticallyStable (by norm_num) (by norm_num) hxStar hαn hβn
      (by norm_num) (by norm_num) R,
    fun p₀ => lozi_global_l2_vmtoc_tendsto (by norm_num) (by norm_num) hxStar hαn hβn
      (by norm_num) (by norm_num) p₀⟩

/-- Spectral `ℓ_2` stabilization for `a = 7 / 5`, `b = 3 / 10`, `α_n ≥ 42 / 100`,
`β_n ≥ 9 / 10`. -/
theorem lozi_l2_sevenFifths_threeTenths_beta_nineTenths
    {xStar : Fin 2 → ℝ} (hxStar : loziMap (7 / 5) (3 / 10) xStar = xStar)
    {αn βn : ℕ → ℝ} (hαn : ∀ n, 42 / 100 ≤ αn n ∧ αn n < 1)
    (hβn : ∀ n, 9 / 10 ≤ βn n ∧ βn n < 1) (R : ℝ) :
    IsAsymptoticallyStableInBall (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fun x => WithLp.toLp 2 (loziMap (7 / 5) (3 / 10) (WithLp.ofLp x)))
        (WithLp.toLp 2 xStar) (fun k => Matrix.diagonal ![αn k, βn k]))
        (WithLp.toLp 2 xStar) R ∧
      ∀ p₀, Tendsto (vmtocOrbit (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (fun x => WithLp.toLp 2 (loziMap (7 / 5) (3 / 10) (WithLp.ofLp x)))
        (WithLp.toLp 2 xStar) (fun k => Matrix.diagonal ![αn k, βn k]) p₀)
        atTop (nhds (WithLp.toLp 2 xStar)) :=
  ⟨lozi_l2_vmtoc_asymptoticallyStable (by norm_num) (by norm_num) hxStar hαn hβn
      (by norm_num) (by norm_num) R,
    fun p₀ => lozi_global_l2_vmtoc_tendsto (by norm_num) (by norm_num) hxStar hαn hβn
      (by norm_num) (by norm_num) p₀⟩

end VariableVMTOCByNorm

/-! ### 5. Arbitrary-Norm Variable Control Threshold and Bounded-Noise Stochastic Stabilization -/

section ArbitraryNormAndStochastic

/-- Radius-independent variable-control threshold for the Lozi map on an arbitrary 2D real normed
space `E` equipped with basis `b : Module.Basis (Fin 2) ℝ E`, guaranteeing contraction rate
`νStar ∈ (0, 1)`. -/
def loziVarThreshold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) (a bParam νStar : ℝ) : ℝ :=
  let C : ℝ := Classical.choose (exists_pos_norm_toLin_diagonal_le b)
  let L : ℝ := (∑ i : Fin 2, ‖b i‖) * max (|a| + 1) |bParam| *
    ‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖
  1 - νStar / max 1 (C * L)

/-- Definitional expansion of `loziVarThreshold`. -/
theorem loziVarThreshold_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) (a bParam νStar : ℝ) :
    loziVarThreshold b a bParam νStar =
      1 - νStar / max 1 (Classical.choose (exists_pos_norm_toLin_diagonal_le b) *
        ((∑ i : Fin 2, ‖b i‖) * max (|a| + 1) |bParam| *
          ‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖)) := rfl

/-- When `νStar ∈ (0, 1)`, `loziVarThreshold b a bParam νStar` lies strictly in `(0, 1)`. -/
theorem loziVarThreshold_mem_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) (a bParam : ℝ) {νStar : ℝ} (hν : νStar ∈ Set.Ioo (0 : ℝ) 1) :
    loziVarThreshold b a bParam νStar ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [loziVarThreshold_def]
  set M : ℝ := max 1 (Classical.choose (exists_pos_norm_toLin_diagonal_le b) *
    ((∑ i : Fin 2, ‖b i‖) * max (|a| + 1) |bParam| * ‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖))
  have hM_ge : 1 ≤ M := le_max_left 1 _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  exact ⟨sub_pos.mpr ((div_lt_one hM_pos).mpr (hν.2.trans_le hM_ge)),
    sub_lt_self 1 (div_pos hν.1 hM_pos)⟩

private lemma lozi_arbitrary_norm_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) {a bParam : ℝ}
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a bParam xStar = xStar) (x : E) :
    ‖b.equivFun.symm (loziMap a bParam (b.equivFun x)) - b.equivFun.symm xStar‖ ≤
      ((∑ i : Fin 2, ‖b i‖) * max (|a| + 1) |bParam| *
        ‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖) *
        ‖x - b.equivFun.symm xStar‖ := by
  let xStarE : E := b.equivFun.symm xStar
  have hsymm_le : ∀ w : Fin 2 → ℝ, ‖b.equivFun.symm w‖ ≤ (∑ i : Fin 2, ‖b i‖) * ‖w‖ := fun w => by
    rw [b.equivFun_symm_apply]
    calc ‖∑ i : Fin 2, w i • b i‖ ≤ ∑ i : Fin 2, ‖w i • b i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 2, |w i| * ‖b i‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin 2, ‖w‖ * ‖b i‖ := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w i) (norm_nonneg _)
      _ = (∑ i : Fin 2, ‖b i‖) * ‖w‖ := by rw [← Finset.mul_sum, mul_comm]
  have hmap_le : ‖loziMap a bParam (b.equivFun x) - xStar‖ ≤
      max (|a| + 1) |bParam| * ‖b.equivFun x - xStar‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_of_le_right (abs_nonneg _)) (norm_nonneg _))]
    intro i
    have hc0 : |b.equivFun x 0 - xStar 0| ≤ ‖b.equivFun x - xStar‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (b.equivFun x - xStar) 0
    have hc1 : |b.equivFun x 1 - xStar 1| ≤ ‖b.equivFun x - xStar‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (b.equivFun x - xStar) 1
    rw [Real.norm_eq_abs]; revert i; rw [Fin.forall_fin_two]; constructor
    · have hcomp := lozi_global_abs_lipschitz hxStar (b.equivFun x) 0
      rw [Fin.sum_univ_two, ctrlMatrix_00, ctrlMatrix_01, one_mul] at hcomp
      calc |loziMap a bParam (b.equivFun x) 0 - xStar 0|
          ≤ |a| * |b.equivFun x 0 - xStar 0| + |b.equivFun x 1 - xStar 1| := hcomp
        _ ≤ |a| * ‖b.equivFun x - xStar‖ + ‖b.equivFun x - xStar‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hc0 (abs_nonneg _)) hc1
        _ = (|a| + 1) * ‖b.equivFun x - xStar‖ := by ring
        _ ≤ max (|a| + 1) |bParam| * ‖b.equivFun x - xStar‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · have hcomp := lozi_global_abs_lipschitz hxStar (b.equivFun x) 1
      rw [Fin.sum_univ_two, ctrlMatrix_10, ctrlMatrix_11, zero_mul, add_zero] at hcomp
      calc |loziMap a bParam (b.equivFun x) 1 - xStar 1|
          ≤ |bParam| * |b.equivFun x 0 - xStar 0| := hcomp
        _ ≤ |bParam| * ‖b.equivFun x - xStar‖ := mul_le_mul_of_nonneg_left hc0 (abs_nonneg _)
        _ ≤ max (|a| + 1) |bParam| * ‖b.equivFun x - xStar‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hequiv_le : ‖b.equivFun x - xStar‖ ≤ ‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖ * ‖x - xStarE‖ := by
    have hsub : b.equivFun x - xStar = (b.equivFunL : E →L[ℝ] Fin 2 → ℝ) (x - xStarE) := by
      rw [map_sub]; congr 1; exact (b.equivFun.apply_symm_apply xStar).symm
    rw [hsub]; exact ContinuousLinearMap.le_opNorm _ _
  have hsum_nn : 0 ≤ ∑ i : Fin 2, ‖b i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hmax_nn : 0 ≤ max (|a| + 1) |bParam| := le_max_of_le_right (abs_nonneg _)
  calc ‖b.equivFun.symm (loziMap a bParam (b.equivFun x)) - xStarE‖
      = ‖b.equivFun.symm (loziMap a bParam (b.equivFun x) - xStar)‖ := by rw [← map_sub]
    _ ≤ (∑ i : Fin 2, ‖b i‖) * ‖loziMap a bParam (b.equivFun x) - xStar‖ := hsymm_le _
    _ ≤ (∑ i : Fin 2, ‖b i‖) * (max (|a| + 1) |bParam| * ‖b.equivFun x - xStar‖) :=
        mul_le_mul_of_nonneg_left hmap_le hsum_nn
    _ ≤ (∑ i : Fin 2, ‖b i‖) * (max (|a| + 1) |bParam| *
          (‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖ * ‖x - xStarE‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hequiv_le hmax_nn) hsum_nn
    _ = ((∑ i : Fin 2, ‖b i‖) * max (|a| + 1) |bParam| *
          ‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖) * ‖x - xStarE‖ := by ring

private lemma lozi_arbitrary_norm_step_contraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b : Module.Basis (Fin 2) ℝ E) {a bParam : ℝ}
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a bParam xStar = xStar)
    {νStar : ℝ} (hν : νStar ∈ Set.Ioo (0 : ℝ) 1)
    {α β : ℝ} (hα : loziVarThreshold b a bParam νStar ≤ α) (hα1 : α < 1)
    (hβ : loziVarThreshold b a bParam νStar ≤ β) (hβ1 : β < 1) (x : E) :
    ‖Matrix.toLin b b (1 - Matrix.diagonal ![α, β])
        (b.equivFun.symm (loziMap a bParam (b.equivFun x)) - b.equivFun.symm xStar)‖ ≤
      νStar * ‖x - b.equivFun.symm xStar‖ := by
  let C : ℝ := Classical.choose (exists_pos_norm_toLin_diagonal_le b)
  obtain ⟨hC_pos, hC_spec⟩ := Classical.choose_spec (exists_pos_norm_toLin_diagonal_le b)
  let L : ℝ := (∑ i : Fin 2, ‖b i‖) * max (|a| + 1) |bParam| *
    ‖(b.equivFunL : E →L[ℝ] Fin 2 → ℝ)‖
  let M : ℝ := max 1 (C * L)
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left 1 _)
  let d : Fin 2 → ℝ := ![1 - α, 1 - β]
  have hmat : (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.diagonal ![α, β] = Matrix.diagonal d := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1; refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [d]
  let gap : ℝ := νStar / M
  have hgap_pos : 0 < gap := div_pos hν.1 hM_pos
  have hthresh : 1 - loziVarThreshold b a bParam νStar = gap := by
    rw [loziVarThreshold_def]; change 1 - (1 - νStar / M) = gap; ring
  have hd_le : ∀ i : Fin 2, |d i| ≤ gap := by
    rw [Fin.forall_fin_two]; constructor
    · dsimp only [d]; rw [Matrix.cons_val_zero, abs_of_nonneg (sub_nonneg.mpr hα1.le), ← hthresh]
      exact sub_le_sub_left hα 1
    · dsimp only [d]; rw [Matrix.cons_val_one, Matrix.cons_val_fin_one,
        abs_of_nonneg (sub_nonneg.mpr hβ1.le), ← hthresh]
      exact sub_le_sub_left hβ 1
  have hlin := hC_spec d gap hgap_pos.le hd_le
    (b.equivFun.symm (loziMap a bParam (b.equivFun x)) - b.equivFun.symm xStar)
  have hCLM : C * L / M ≤ 1 := (div_le_one hM_pos).mpr (le_max_right 1 _)
  rw [hmat]
  calc ‖Matrix.toLin b b (Matrix.diagonal d)
          (b.equivFun.symm (loziMap a bParam (b.equivFun x)) - b.equivFun.symm xStar)‖
      ≤ C * gap * ‖b.equivFun.symm (loziMap a bParam (b.equivFun x)) - b.equivFun.symm xStar‖ :=
        hlin
    _ ≤ C * gap * (L * ‖x - b.equivFun.symm xStar‖) :=
        mul_le_mul_of_nonneg_left (lozi_arbitrary_norm_lipschitz b hxStar x)
          (mul_nonneg hC_pos.le hgap_pos.le)
    _ = νStar * (C * L / M) * ‖x - b.equivFun.symm xStar‖ := by dsimp [gap]; ring
    _ ≤ νStar * 1 * ‖x - b.equivFun.symm xStar‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCLM hν.1.le) (norm_nonneg _)
    _ = νStar * ‖x - b.equivFun.symm xStar‖ := by ring

/-- Explicit threshold variable-control stabilization for `loziMap a bParam` in an arbitrary 2D
real normed space `(E, b)`: for any `αn, βn` in `[loziVarThreshold b a bParam νStar, 1)`, the
controlled orbit decays at rate `νStar ^ n` and converges globally to `b.equivFun.symm xStar` on
`E` (and is asymptotically stable in `Metric.ball (b.equivFun.symm xStar) R` for every `R`). -/
theorem prop_lozi_explicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) {a bParam : ℝ}
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a bParam xStar = xStar)
    {νStar : ℝ} (hν : νStar ∈ Set.Ioo (0 : ℝ) 1) {αn βn : ℕ → ℝ}
    (hαn : ∀ n, loziVarThreshold b a bParam νStar ≤ αn n ∧ αn n < 1)
    (hβn : ∀ n, loziVarThreshold b a bParam νStar ≤ βn n ∧ βn n < 1) :
    (∀ x₀ : E, ∀ n : ℕ, ‖vmtocOrbit b (fun x => b.equivFun.symm (loziMap a bParam (b.equivFun x)))
        (b.equivFun.symm xStar) (fun k => Matrix.diagonal ![αn k, βn k]) x₀ n -
        b.equivFun.symm xStar‖ ≤ νStar ^ n * ‖x₀ - b.equivFun.symm xStar‖) ∧
    (∀ R : ℝ, IsAsymptoticallyStableInBall
      (vmtocOrbit b (fun x => b.equivFun.symm (loziMap a bParam (b.equivFun x)))
        (b.equivFun.symm xStar) (fun k => Matrix.diagonal ![αn k, βn k]))
      (b.equivFun.symm xStar) R) ∧
    (∀ x₀ : E, Tendsto (vmtocOrbit b (fun x => b.equivFun.symm (loziMap a bParam (b.equivFun x)))
      (b.equivFun.symm xStar) (fun k => Matrix.diagonal ![αn k, βn k]) x₀)
      atTop (nhds (b.equivFun.symm xStar))) := by
  have hstep : ∀ k ≥ 1, ∀ x : E,
      ‖Matrix.toLin b b (1 - Matrix.diagonal ![αn k, βn k])
          (b.equivFun.symm (loziMap a bParam (b.equivFun x)) - b.equivFun.symm xStar)‖ ≤
        νStar * ‖x - b.equivFun.symm xStar‖ := fun k _ x =>
    lozi_arbitrary_norm_step_contraction b hxStar hν (hαn k).1 (hαn k).2 (hβn k).1 (hβn k).2 x
  exact ⟨global_vmtoc_contraction hν hstep,
    fun R => isAsymptoticallyStableInBall_vmtoc hν fun k hk x _ => hstep k hk x,
    global_vmtoc_tendsto hν hstep⟩

/-- Existential variable-control stabilization of `loziMap a bParam` around any equilibrium
`xStar` in an arbitrary 2D real normed space `(E, b)`, uniformly over all radii `R` and globally on
`E`. -/
theorem prop_lozi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) {a bParam : ℝ}
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a bParam xStar = xStar) :
    ∃ αStar ∈ Set.Ico (0 : ℝ) 1, ∃ βStar ∈ Set.Ico (0 : ℝ) 1,
      ∀ αn βn : ℕ → ℝ, (∀ n, αn n ∈ Set.Ioo αStar 1) → (∀ n, βn n ∈ Set.Ioo βStar 1) →
        (∀ R : ℝ, IsAsymptoticallyStableInBall
          (vmtocOrbit b (fun x => b.equivFun.symm (loziMap a bParam (b.equivFun x)))
            (b.equivFun.symm xStar) (fun k => Matrix.diagonal ![αn k, βn k]))
          (b.equivFun.symm xStar) R) ∧
        (∀ x₀ : E, Tendsto
          (vmtocOrbit b (fun x => b.equivFun.symm (loziMap a bParam (b.equivFun x)))
            (b.equivFun.symm xStar) (fun k => Matrix.diagonal ![αn k, βn k]) x₀)
          atTop (nhds (b.equivFun.symm xStar))) := by
  have hν : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hthresh := loziVarThreshold_mem_Ioo b a bParam hν
  refine ⟨loziVarThreshold b a bParam (1 / 2), ⟨hthresh.1.le, hthresh.2⟩,
    loziVarThreshold b a bParam (1 / 2), ⟨hthresh.1.le, hthresh.2⟩, fun αn βn hαn hβn => ?_⟩
  have hres := prop_lozi_explicit b hxStar hν
    (fun n => ⟨(hαn n).1.le, (hαn n).2⟩) (fun n => ⟨(hβn n).1.le, (hβn n).2⟩)
  exact ⟨hres.2.1, hres.2.2⟩

private lemma stochControl_lozi_bounds {dStar α₁ α₂ ℓ₁ ℓ₂ : ℝ} {Ω : Type*}
    {χ : Fin 2 → ℕ → Ω → ℝ} (hbdd : ∀ i n ω, |χ i n ω| ≤ 1)
    (hα₁ : α₁ ∈ Set.Ioo dStar 1) (hα₂ : α₂ ∈ Set.Ioo dStar 1)
    (hℓ₁ : ℓ₁ ∈ Set.Ico (0 : ℝ) (min (α₁ - dStar) (1 - α₁)))
    (hℓ₂ : ℓ₂ ∈ Set.Ico (0 : ℝ) (min (α₂ - dStar) (1 - α₂))) (ω : Ω) :
    (∀ n, dStar ≤ stochControl ![α₁, α₂] ![ℓ₁, ℓ₂] χ n ω 0 ∧
        stochControl ![α₁, α₂] ![ℓ₁, ℓ₂] χ n ω 0 < 1) ∧
      (∀ n, dStar ≤ stochControl ![α₁, α₂] ![ℓ₁, ℓ₂] χ n ω 1 ∧
        stochControl ![α₁, α₂] ![ℓ₁, ℓ₂] χ n ω 1 < 1) := by
  have hm₁ := lt_min_iff.mp hℓ₁.2
  have hm₂ := lt_min_iff.mp hℓ₂.2
  refine ⟨fun n => ?_, fun n => ?_⟩
  · by_cases h0 : ℓ₁ = 0
    · simp only [stochControl_apply, Matrix.cons_val_zero, h0, zero_mul, add_zero]
      exact ⟨hα₁.1.le, hα₁.2⟩
    · have hmem := stochControl_mem_Icc (α := ![α₁, α₂]) (ℓ := ![ℓ₁, ℓ₂]) (χ := χ)
        (n := n) (ω := ω) (i := 0) hℓ₁.1 (hbdd 0 n ω)
      simp only [Matrix.cons_val_zero] at hmem
      exact ⟨by linarith [hmem.1, hm₁.1], by linarith [hmem.2, hm₁.2]⟩
  · by_cases h0 : ℓ₂ = 0
    · simp only [stochControl_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, h0, zero_mul,
        add_zero]
      exact ⟨hα₂.1.le, hα₂.2⟩
    · have hmem := stochControl_mem_Icc (α := ![α₁, α₂]) (ℓ := ![ℓ₁, ℓ₂]) (χ := χ)
        (n := n) (ω := ω) (i := 1) hℓ₂.1 (hbdd 1 n ω)
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmem
      exact ⟨by linarith [hmem.1, hm₂.1], by linarith [hmem.2, hm₂.2]⟩

/-- Bounded-noise stochastic stabilization of `loziMap a bParam` in an arbitrary 2D real normed
space `(E, b)`: whenever `α₁, α₂ ∈ (loziVarThreshold b a bParam νStar, 1)` and noise amplitudes
satisfy `ℓ₁ ∈ [0, min (α₁ - αStar) (1 - α₁))`, `ℓ₂ ∈ [0, min (α₂ - αStar) (1 - α₂))`, the
stochastic VMTOC orbit decays at rate `νStar ^ n` and converges to `b.equivFun.symm xStar` for
every `ω : Ω` and every initial point in `E` (and in particular in `Metric.ball xStar R`). -/
theorem prop_lozi_stoch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) {a bParam : ℝ}
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a bParam xStar = xStar)
    {νStar : ℝ} (hν : νStar ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : Type*} (χ : Fin 2 → ℕ → Ω → ℝ) (hbdd : ∀ i n ω, |χ i n ω| ≤ 1)
    {α₁ α₂ ℓ₁ ℓ₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Ioo (loziVarThreshold b a bParam νStar) 1)
    (hα₂ : α₂ ∈ Set.Ioo (loziVarThreshold b a bParam νStar) 1)
    (hℓ₁ : ℓ₁ ∈ Set.Ico (0 : ℝ) (min (α₁ - loziVarThreshold b a bParam νStar) (1 - α₁)))
    (hℓ₂ : ℓ₂ ∈ Set.Ico (0 : ℝ) (min (α₂ - loziVarThreshold b a bParam νStar) (1 - α₂)))
    (ω : Ω) :
    (∀ x₀ : E, ∀ n : ℕ, ‖vmtocOrbit b (fun x => b.equivFun.symm (loziMap a bParam (b.equivFun x)))
        (b.equivFun.symm xStar)
        (fun k => Matrix.diagonal (stochControl ![α₁, α₂] ![ℓ₁, ℓ₂] χ k ω)) x₀ n -
        b.equivFun.symm xStar‖ ≤ νStar ^ n * ‖x₀ - b.equivFun.symm xStar‖) ∧
    (∀ R : ℝ, IsAsymptoticallyStableInBall
      (vmtocOrbit b (fun x => b.equivFun.symm (loziMap a bParam (b.equivFun x)))
        (b.equivFun.symm xStar)
        (fun k => Matrix.diagonal (stochControl ![α₁, α₂] ![ℓ₁, ℓ₂] χ k ω)))
      (b.equivFun.symm xStar) R) ∧
    (∀ x₀ : E, Tendsto (vmtocOrbit b (fun x => b.equivFun.symm (loziMap a bParam (b.equivFun x)))
      (b.equivFun.symm xStar)
      (fun k => Matrix.diagonal (stochControl ![α₁, α₂] ![ℓ₁, ℓ₂] χ k ω)) x₀)
      atTop (nhds (b.equivFun.symm xStar))) := by
  obtain ⟨h0, h1⟩ := stochControl_lozi_bounds hbdd hα₁ hα₂ hℓ₁ hℓ₂ ω
  have hdiag : ∀ k : ℕ, Matrix.diagonal (stochControl ![α₁, α₂] ![ℓ₁, ℓ₂] χ k ω) =
      Matrix.diagonal ![stochControl ![α₁, α₂] ![ℓ₁, ℓ₂] χ k ω 0,
        stochControl ![α₁, α₂] ![ℓ₁, ℓ₂] χ k ω 1] := fun k => by
    congr 1; refine funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  simp_rw [hdiag]
  exact prop_lozi_explicit b hxStar hν h0 h1

/-- Solution-recurrence form of `prop_lozi_stoch`: any stochastic process `X : ℕ → Ω → E` solving
the stochastically controlled Lozi recurrence from any initial condition `X₀ : E` converges to
`b.equivFun.symm xStar` for every `ω : Ω`. -/
theorem prop_lozi_stoch_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) {a bParam : ℝ}
    {xStar : Fin 2 → ℝ} (hxStar : loziMap a bParam xStar = xStar)
    {νStar : ℝ} (hν : νStar ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : Type*} (χ : Fin 2 → ℕ → Ω → ℝ) (hbdd : ∀ i n ω, |χ i n ω| ≤ 1)
    {α₁ α₂ ℓ₁ ℓ₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Ioo (loziVarThreshold b a bParam νStar) 1)
    (hα₂ : α₂ ∈ Set.Ioo (loziVarThreshold b a bParam νStar) 1)
    (hℓ₁ : ℓ₁ ∈ Set.Ico (0 : ℝ) (min (α₁ - loziVarThreshold b a bParam νStar) (1 - α₁)))
    (hℓ₂ : ℓ₂ ∈ Set.Ico (0 : ℝ) (min (α₂ - loziVarThreshold b a bParam νStar) (1 - α₂)))
    (X₀ : E) (X : ℕ → Ω → E) (hX₀ : ∀ ω, X 0 ω = X₀)
    (hX_step : ∀ n ω, X (n + 1) ω =
      Matrix.toLin b b (Matrix.diagonal (stochControl ![α₁, α₂] ![ℓ₁, ℓ₂] χ (n + 1) ω))
        (b.equivFun.symm xStar) +
      Matrix.toLin b b (1 - Matrix.diagonal (stochControl ![α₁, α₂] ![ℓ₁, ℓ₂] χ (n + 1) ω))
        (b.equivFun.symm (loziMap a bParam (b.equivFun (X n ω)))))
    (ω : Ω) :
    Tendsto (fun n => X n ω) atTop (nhds (b.equivFun.symm xStar)) := by
  have hX_eq : (fun n => X n ω) =
      vmtocOrbit b (fun x => b.equivFun.symm (loziMap a bParam (b.equivFun x)))
        (b.equivFun.symm xStar)
        (fun k => Matrix.diagonal (stochControl ![α₁, α₂] ![ℓ₁, ℓ₂] χ k ω)) X₀ := by
    ext n
    induction n with
    | zero => simp [hX₀]
    | succ n ih => rw [vmtocOrbit_succ, vmtocStep_def, hX_step n ω, ih]
  rw [hX_eq]
  exact (prop_lozi_stoch b hxStar hν χ hbdd hα₁ hα₂ hℓ₁ hℓ₂ ω).2.2 X₀

end ArbitraryNormAndStochastic

end Lozi

end Papers.arxiv_2208_09092
