module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianliang Zhang, Feiqi Deng, Peng Shi,
   "Non-fragile Finite-time Stabilization for Discrete Mean-field Stochastic Systems",
   arXiv:2208.01414v1 (2022-08-02), https://arxiv.org/abs/2208.01414. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.PetersenLMI
public import Papers.arxiv_2208_01414.BackwardLyapunov

/-!
# Repaired Non-Fragile Robustness LMI and Convex Synthesis Parameterization

Formalization of the non-fragile LMI stabilization theorem and its convex
synthesis parameterization from Section 4 of Tianliang Zhang, Feiqi Deng, and Peng Shi, *Non-fragile
Finite-time Stabilization for Discrete Mean-field Stochastic Systems*
(`ss.tex`, `arXiv:2208.01414v1`):

1. **Repaired Petersen uncertainty LMI (`repairedLMI`)**: constructs the exact uncertainty
   factorization `stepStack (augStepBlocks ...) = nomStepStack + H₀ * diag(F_k, F_k) * E₀`
   incorporating both `B * M` and `D * M` perturbation channels, defines `repairedLMI` via
   `Matrix.petersenBlockLMI`, and proves sufficiency in both non-strict (`≤ 0`) and strict
   (`(-·).PosDef`) forms for `IsFiniteTimeStable` and `IsFiniteTimeStabilizable`.
2. **Convex synthesis parameterization (`synthLMI`)**: applies the congruence change of variables
   `X_k = c_k • diag(Z, Z)`, `Y₁ = K₁ Z`, `Y₂ = K₂ Z` to obtain an affine matrix inequality
   `synthLMI` in `(Z, Y₁, Y₂)` whose feasible set is convex (`convex_setOf_synthLMI_le_zero`) and
   directly yields a stabilizing non-fragile controller (`isFiniteTimeStabilizable_of_synthLMI`).

## Main declarations

- `Papers.arxiv_2208_01414.nomStepBlocks`, `Papers.arxiv_2208_01414.nomStepStack`,
  `Papers.arxiv_2208_01414.repairedLMIHBlocks`, `Papers.arxiv_2208_01414.repairedLMIH0`,
  `Papers.arxiv_2208_01414.repairedLMIE0`, `Papers.arxiv_2208_01414.repairedLMIY`,
  `Papers.arxiv_2208_01414.repairedLMIH`, `Papers.arxiv_2208_01414.repairedLMIE`,
  `Papers.arxiv_2208_01414.repairedLMI`, `Papers.arxiv_2208_01414.repairedLMI_def`,
  `Papers.arxiv_2208_01414.repairedLMI_isSymm`,
  `Papers.arxiv_2208_01414.stepStack_augStepBlocks_eq`
- `Papers.arxiv_2208_01414.projE₁_inv_le_iff_fromBlocks_le_zero`,
  `Papers.arxiv_2208_01414.fromBlocks_init_le_zero_of_inv_le`,
  `Papers.arxiv_2208_01414.isFiniteTimeStable_of_repairedLMI`,
  `Papers.arxiv_2208_01414.isFiniteTimeStabilizable_of_repairedLMI`,
  `Papers.arxiv_2208_01414.isFiniteTimeStable_of_neg_repairedLMI_posDef`,
  `Papers.arxiv_2208_01414.isFiniteTimeStabilizable_of_neg_repairedLMI_posDef`
- `Papers.arxiv_2208_01414.synthNomBlocks`, `Papers.arxiv_2208_01414.synthNomStack`,
  `Papers.arxiv_2208_01414.synthLMIE0`, `Papers.arxiv_2208_01414.synthLMI`,
  `Papers.arxiv_2208_01414.convex_setOf_synthLMI_le_zero`,
  `Papers.arxiv_2208_01414.isFiniteTimeStabilizable_of_synthLMI`

## Source correspondence

- Repaired Theorem 4.3:
  `repairedLMI`, `stepStack_augStepBlocks_eq`, `isFiniteTimeStable_of_repairedLMI`,
  `isFiniteTimeStabilizable_of_repairedLMI`, `isFiniteTimeStable_of_neg_repairedLMI_posDef`,
  `isFiniteTimeStabilizable_of_neg_repairedLMI_posDef`, `synthLMI`,
  `convex_setOf_synthLMI_le_zero`, `isFiniteTimeStabilizable_of_synthLMI`.

## Formalization Notes

- The printed seven-block LMI `\label{2019finite-LMI1}` in `\label{theorem4.3}` fails sufficiency
  (`Papers.arxiv_2208_01414.ForwardLyapunovErrata`). Using backward-Lyapunov congruence and
  Petersen's uncertainty LMI with both `B * M` and `D * M` channels yields `repairedLMI`, which
  suffices for non-fragile finite-time stability and stabilizability.
-/

@[expose] public section

namespace Papers.arxiv_2208_01414

open MeasureTheory ProbabilityTheory Matrix Set
open scoped MatrixOrder Kronecker

/-! ### 1. Repaired uncertainty factorization and Petersen LMI (`repairedLMI`) -/

/-- Nominal four step blocks `[√ᾱ A₀, √(1-ᾱ) A₀, √ᾱ C₀, √(1-ᾱ) C₀]` obtained from `plant`,
`ctrl`, and `αBar` at `F = 0`. -/
noncomputable def nomStepBlocks {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) : Fin 4 → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  let sα := Real.sqrt αBar
  let s1α := Real.sqrt (1 - αBar)
  let A₀ := fromBlocks (plant.A₁ + plant.A₂ + plant.B * (ctrl.K₁ + ctrl.K₂)) 0 0
    (plant.A₁ + plant.B * ctrl.K₁)
  let C₀ := fromBlocks 0 0 (plant.C₂ + plant.C₁ + plant.D * (ctrl.K₂ + ctrl.K₁))
    (plant.C₁ + plant.D * ctrl.K₁)
  ![sα • A₀, s1α • A₀, sα • C₀, s1α • C₀]

/-- Definitional equation for `nomStepBlocks`. -/
theorem nomStepBlocks_def {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) : nomStepBlocks plant ctrl αBar =
      ![Real.sqrt αBar • fromBlocks (plant.A₁ + plant.A₂ + plant.B * (ctrl.K₁ + ctrl.K₂)) 0 0
          (plant.A₁ + plant.B * ctrl.K₁),
        Real.sqrt (1 - αBar) • fromBlocks (plant.A₁ + plant.A₂ + plant.B * (ctrl.K₁ + ctrl.K₂)) 0 0
          (plant.A₁ + plant.B * ctrl.K₁),
        Real.sqrt αBar • fromBlocks 0 0 (plant.C₂ + plant.C₁ + plant.D * (ctrl.K₂ + ctrl.K₁))
          (plant.C₁ + plant.D * ctrl.K₁),
        Real.sqrt (1 - αBar) • fromBlocks 0 0
          (plant.C₂ + plant.C₁ + plant.D * (ctrl.K₂ + ctrl.K₁))
          (plant.C₁ + plant.D * ctrl.K₁)] := rfl

@[simp]
theorem nomStepBlocks_0 {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) : nomStepBlocks plant ctrl αBar 0 = Real.sqrt αBar •
      fromBlocks (plant.A₁ + plant.A₂ + plant.B * (ctrl.K₁ + ctrl.K₂)) 0 0
        (plant.A₁ + plant.B * ctrl.K₁) := rfl

@[simp]
theorem nomStepBlocks_1 {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) : nomStepBlocks plant ctrl αBar 1 = Real.sqrt (1 - αBar) •
      fromBlocks (plant.A₁ + plant.A₂ + plant.B * (ctrl.K₁ + ctrl.K₂)) 0 0
        (plant.A₁ + plant.B * ctrl.K₁) := rfl

@[simp]
theorem nomStepBlocks_2 {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) : nomStepBlocks plant ctrl αBar 2 = Real.sqrt αBar •
      fromBlocks 0 0 (plant.C₂ + plant.C₁ + plant.D * (ctrl.K₂ + ctrl.K₁))
        (plant.C₁ + plant.D * ctrl.K₁) := rfl

@[simp]
theorem nomStepBlocks_3 {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) : nomStepBlocks plant ctrl αBar 3 = Real.sqrt (1 - αBar) •
      fromBlocks 0 0 (plant.C₂ + plant.C₁ + plant.D * (ctrl.K₂ + ctrl.K₁))
        (plant.C₁ + plant.D * ctrl.K₁) := rfl

/-- Vertical stacking of `nomStepBlocks`. -/
noncomputable def nomStepStack {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) : Matrix (Fin 4 × (Fin n ⊕ Fin n)) (Fin n ⊕ Fin n) ℝ :=
  stepStack (nomStepBlocks plant ctrl αBar)

/-- Definitional equation for `nomStepStack`. -/
theorem nomStepStack_def {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) :
    nomStepStack plant ctrl αBar = stepStack (nomStepBlocks plant ctrl αBar) := rfl

@[simp, grind =]
theorem nomStepStack_apply {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) (b : Fin 4) (i j : Fin n ⊕ Fin n) :
    nomStepStack plant ctrl αBar (b, i) j = nomStepBlocks plant ctrl αBar b i j := rfl

/-- Left uncertainty-input blocks for the four stochastic/Bernoulli branches of `repairedLMI`,
incorporating both `B * M` and `D * M` perturbation channels. -/
noncomputable def repairedLMIHBlocks {n m p q : ℕ} (plant : Plant n m p q) (αBar : ℝ) :
    Fin 4 → Matrix (Fin n ⊕ Fin n) (Fin p ⊕ Fin p) ℝ :=
  let sα := Real.sqrt αBar
  let s1α := Real.sqrt (1 - αBar)
  let BM := plant.B * plant.M
  let DM := plant.D * plant.M
  ![fromBlocks ((sα * αBar) • BM) 0 ((sα * (1 - αBar)) • BM) (sα • BM),
    fromBlocks ((s1α * αBar) • BM) 0 ((-(s1α * αBar)) • BM) 0,
    fromBlocks 0 0 (sα • DM) (sα • DM),
    0]

@[simp]
theorem repairedLMIHBlocks_0 {n m p q : ℕ} (plant : Plant n m p q) (αBar : ℝ) :
    repairedLMIHBlocks plant αBar 0 =
      fromBlocks ((Real.sqrt αBar * αBar) • (plant.B * plant.M)) 0
        ((Real.sqrt αBar * (1 - αBar)) • (plant.B * plant.M))
        (Real.sqrt αBar • (plant.B * plant.M)) := rfl

@[simp]
theorem repairedLMIHBlocks_1 {n m p q : ℕ} (plant : Plant n m p q) (αBar : ℝ) :
    repairedLMIHBlocks plant αBar 1 =
      fromBlocks ((Real.sqrt (1 - αBar) * αBar) • (plant.B * plant.M)) 0
        ((-(Real.sqrt (1 - αBar) * αBar)) • (plant.B * plant.M)) 0 := rfl

@[simp]
theorem repairedLMIHBlocks_2 {n m p q : ℕ} (plant : Plant n m p q) (αBar : ℝ) :
    repairedLMIHBlocks plant αBar 2 =
      fromBlocks 0 0 (Real.sqrt αBar • (plant.D * plant.M))
        (Real.sqrt αBar • (plant.D * plant.M)) := rfl

@[simp]
theorem repairedLMIHBlocks_3 {n m p q : ℕ} (plant : Plant n m p q) (αBar : ℝ) :
    repairedLMIHBlocks plant αBar 3 = 0 := rfl

/-- Stacked left uncertainty-input matrix `H₀` for `repairedLMI`. -/
noncomputable def repairedLMIH0 {n m p q : ℕ} (plant : Plant n m p q) (αBar : ℝ) :
    Matrix (Fin 4 × (Fin n ⊕ Fin n)) (Fin p ⊕ Fin p) ℝ :=
  of fun (b, i) j ↦ repairedLMIHBlocks plant αBar b i j

/-- Definitional equation for `repairedLMIH0`. -/
theorem repairedLMIH0_def {n m p q : ℕ} (plant : Plant n m p q) (αBar : ℝ) :
    repairedLMIH0 plant αBar = of fun (b, i) j ↦ repairedLMIHBlocks plant αBar b i j := rfl

@[simp, grind =]
theorem repairedLMIH0_apply {n m p q : ℕ} (plant : Plant n m p q) (αBar : ℝ)
    (b : Fin 4) (i : Fin n ⊕ Fin n) (j : Fin p ⊕ Fin p) :
    repairedLMIH0 plant αBar (b, i) j = repairedLMIHBlocks plant αBar b i j := rfl

/-- Right uncertainty-factor matrix `E₀ = diag(N₁ + N₂, N₁)` for `repairedLMI`. -/
def repairedLMIE0 {n m p q : ℕ} (plant : Plant n m p q) :
    Matrix (Fin q ⊕ Fin q) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks (plant.N₁ + plant.N₂) 0 0 plant.N₁

/-- Definitional equation for `repairedLMIE0`. -/
theorem repairedLMIE0_def {n m p q : ℕ} (plant : Plant n m p q) :
    repairedLMIE0 plant = fromBlocks (plant.N₁ + plant.N₂) 0 0 plant.N₁ := rfl

@[simp, grind =]
theorem repairedLMIE0_apply {n m p q : ℕ} (plant : Plant n m p q)
    (i : Fin q ⊕ Fin q) (j : Fin n ⊕ Fin n) :
    repairedLMIE0 plant i j = fromBlocks (plant.N₁ + plant.N₂) 0 0 plant.N₁ i j := rfl

/-- Nominal Schur block `Y` of `repairedLMI` relating `(X₀, X₁)` via `nomStepStack`. -/
noncomputable def repairedLMIY {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) (X₀ X₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin 4 × (Fin n ⊕ Fin n)))
      ((Fin n ⊕ Fin n) ⊕ (Fin 4 × (Fin n ⊕ Fin n))) ℝ :=
  fromBlocks (-X₀) (X₀ * (nomStepStack plant ctrl αBar)ᵀ)
    (nomStepStack plant ctrl αBar * X₀) (-((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ X₁))

/-- Definitional equation for `repairedLMIY`. -/
theorem repairedLMIY_def {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) (X₀ X₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    repairedLMIY plant ctrl αBar X₀ X₁ =
      fromBlocks (-X₀) (X₀ * (nomStepStack plant ctrl αBar)ᵀ)
        (nomStepStack plant ctrl αBar * X₀) (-((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ X₁)) := rfl

/-- Left uncertainty-coupling matrix `H = [0; H₀]` in `repairedLMI`. -/
noncomputable def repairedLMIH {n m p q : ℕ} (plant : Plant n m p q) (αBar : ℝ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin 4 × (Fin n ⊕ Fin n))) (Fin p ⊕ Fin p) ℝ :=
  fromRows (0 : Matrix (Fin n ⊕ Fin n) (Fin p ⊕ Fin p) ℝ) (repairedLMIH0 plant αBar)

/-- Definitional equation for `repairedLMIH`. -/
theorem repairedLMIH_def {n m p q : ℕ} (plant : Plant n m p q) (αBar : ℝ) :
    repairedLMIH plant αBar =
      fromRows (0 : Matrix (Fin n ⊕ Fin n) (Fin p ⊕ Fin p) ℝ) (repairedLMIH0 plant αBar) := rfl

/-- Right uncertainty-coupling matrix `E = [E₀ * X₀, 0]` in `repairedLMI`. -/
def repairedLMIE {n m p q : ℕ} (plant : Plant n m p q)
    (X₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin q ⊕ Fin q) ((Fin n ⊕ Fin n) ⊕ (Fin 4 × (Fin n ⊕ Fin n))) ℝ :=
  fromCols (repairedLMIE0 plant * X₀)
    (0 : Matrix (Fin q ⊕ Fin q) (Fin 4 × (Fin n ⊕ Fin n)) ℝ)

/-- Definitional equation for `repairedLMIE`. -/
theorem repairedLMIE_def {n m p q : ℕ} (plant : Plant n m p q)
    (X₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    repairedLMIE plant X₀ =
      fromCols (repairedLMIE0 plant * X₀)
        (0 : Matrix (Fin q ⊕ Fin q) (Fin 4 × (Fin n ⊕ Fin n)) ℝ) := rfl

/-- **Repaired Petersen uncertainty LMI** for step `(X₀, X₁)` of the backward Lyapunov congruence:
`Matrix.petersenBlockLMI (repairedLMIY ...) (repairedLMIH ...) (repairedLMIE ...) γ`. -/
noncomputable def repairedLMI {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) (X₀ X₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (γ : ℝ) :
    Matrix ((((Fin n ⊕ Fin n) ⊕ (Fin 4 × (Fin n ⊕ Fin n))) ⊕ (Fin p ⊕ Fin p)) ⊕
        (Fin q ⊕ Fin q))
      ((((Fin n ⊕ Fin n) ⊕ (Fin 4 × (Fin n ⊕ Fin n))) ⊕ (Fin p ⊕ Fin p)) ⊕
        (Fin q ⊕ Fin q)) ℝ :=
  Matrix.petersenBlockLMI (repairedLMIY plant ctrl αBar X₀ X₁) (repairedLMIH plant αBar)
    (repairedLMIE plant X₀) γ

/-- Definitional equation for `repairedLMI`. -/
theorem repairedLMI_def {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) (X₀ X₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (γ : ℝ) :
    repairedLMI plant ctrl αBar X₀ X₁ γ =
      Matrix.petersenBlockLMI (repairedLMIY plant ctrl αBar X₀ X₁) (repairedLMIH plant αBar)
        (repairedLMIE plant X₀) γ := rfl

/-- Symmetry of `repairedLMI` whenever `X₀` and `X₁` are symmetric. -/
theorem repairedLMI_isSymm {n m p q : ℕ} (plant : Plant n m p q) (ctrl : Controller m n)
    (αBar : ℝ) {X₀ X₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX₀ : X₀.IsSymm)
    (hX₁ : X₁.IsSymm) (γ : ℝ) :
    (repairedLMI plant ctrl αBar X₀ X₁ γ).IsSymm := by
  refine Matrix.isSymm_petersenBlockLMI ?_ _ _ γ
  rw [IsSymm, repairedLMIY, fromBlocks_transpose, transpose_neg, hX₀.eq, transpose_mul,
    transpose_mul, transpose_transpose, hX₀.eq, transpose_neg, ← kroneckerMap_transpose,
    transpose_one, hX₁.eq]

private lemma rowBlock_mul_apply {α β γ : Type*} [Fintype β] (A : Fin 4 → Matrix α β ℝ)
    (B : Matrix β γ ℝ) (b : Fin 4) (i : α) (j : γ) :
    ((of fun (b', r) c ↦ A b' r c) * B) (b, i) j = (A b * B) i j := rfl

/-- Exact uncertainty factorization of the closed-loop stacked step blocks:
`stepStack (augStepBlocks plant ctrl F αBar k) = nomStepStack + H₀ * diag(F k, F k) * E₀`. -/
theorem stepStack_augStepBlocks_eq {n m p q T : ℕ} (plant : Plant n m p q)
    (ctrl : Controller m n) (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (αBar : ℝ) (k : Fin T) :
    stepStack (augStepBlocks plant ctrl F αBar k) =
      nomStepStack plant ctrl αBar +
        repairedLMIH0 plant αBar * fromBlocks (F k) 0 0 (F k) * repairedLMIE0 plant := by
  ext ⟨b, i⟩ j
  rw [Matrix.add_apply, Matrix.mul_assoc, repairedLMIH0, rowBlock_mul_apply]
  have hF : fromBlocks (F k) 0 0 (F k) * repairedLMIE0 plant =
      fromBlocks (F k * (plant.N₁ + plant.N₂)) 0 0 (F k * plant.N₁) := by
    rw [repairedLMIE0, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hF, stepStack_apply, augStepBlocks_def, augLinearStepBlocks_of_lt _ _ _ _ _ k.isLt,
    nomStepStack, stepStack_apply]
  have hk' : (⟨k.val, k.isLt⟩ : Fin T) = k := rfl
  rw [hk']
  rcases b with ⟨_ | _ | _ | _ | _, hb⟩
  · have hb0 : (⟨0, hb⟩ : Fin 4) = 0 := rfl; rw [hb0]
    rw [stepBlocks_zero, nomStepBlocks_0, repairedLMIHBlocks_0, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [augA₁_def, augA₂_def, deltaK₁_def, deltaK₂_def]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_assoc] <;> ring
  · have hb1 : (⟨1, hb⟩ : Fin 4) = 1 := rfl; rw [hb1]
    rw [stepBlocks_one, nomStepBlocks_1, repairedLMIHBlocks_1, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [augA₁_def, deltaK₁_def, deltaK₂_def]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_assoc] <;> ring
  · have hb2 : (⟨2, hb⟩ : Fin 4) = 2 := rfl; rw [hb2]
    rw [stepBlocks_two, nomStepBlocks_2, repairedLMIHBlocks_2, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [augC₁_def, augC₂_def, deltaK₁_def, deltaK₂_def]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.zero_apply, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_assoc,
        Matrix.smul_apply, smul_eq_mul] <;> ring
  · have hb3 : (⟨3, hb⟩ : Fin 4) = 3 := rfl; rw [hb3]
    rw [stepBlocks_three, nomStepBlocks_3, repairedLMIHBlocks_3, Matrix.zero_mul, Matrix.zero_apply,
      add_zero, augC₁_def]
  · omega

/-! ### 2. Backward Schur and Petersen soundness theorems -/

private lemma backward_schur_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X₀ X₁ : Matrix ι ι ℝ} (hX₀ : X₀.PosDef) (hX₁ : X₁.PosDef)
    (S : Matrix (Fin 4 × ι) ι ℝ)
    (h : fromBlocks (-X₀) (X₀ * Sᵀ) (S * X₀) (-((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ X₁)) ≤ 0) :
    Sᵀ * ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ X₁⁻¹) * S ≤ X₀⁻¹ := by
  have hX₀T : X₀ᵀ = X₀ := (isHermitian_iff_isSymm.mp hX₀.isHermitian).eq
  have hsym : S * X₀ = (X₀ * Sᵀ)ᵀ := by rw [transpose_mul, transpose_transpose, hX₀T]
  rw [hsym] at h
  have hschur := (Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ (-X₀) (X₀ * Sᵀ)
    (PosDef.one.kronecker hX₁)).mp h
  rw [Matrix.inv_one_kronecker, ← hsym, Matrix.mul_assoc (X₀ * Sᵀ)] at hschur
  have hcong := Matrix.transpose_mul_mul_le_zero_of_le_zero hschur X₀⁻¹
  have hX₀invT : (X₀⁻¹)ᵀ = X₀⁻¹ := (isHermitian_iff_isSymm.mp hX₀.inv.isHermitian).eq
  let _ : Invertible X₀ := hX₀.isUnit.invertible
  rw [hX₀invT, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.inv_mul_of_invertible, Matrix.one_mul] at hcong
  have hmid : X₀⁻¹ * (X₀ * Sᵀ * (((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ X₁⁻¹) * (S * X₀))) * X₀⁻¹ =
      Sᵀ * ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ X₁⁻¹) * S := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, ← Matrix.mul_assoc X₀⁻¹ X₀,
      Matrix.inv_mul_of_invertible, Matrix.one_mul]
  rw [hmid, add_comm, ← sub_eq_add_neg, sub_nonpos] at hcong
  exact hcong

private lemma petersen_backward_step {ι p' q' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype p'] [DecidableEq p'] [Fintype q'] [DecidableEq q']
    {X₀ X₁ : Matrix ι ι ℝ} (hX₀ : X₀.PosDef) (hX₁ : X₁.PosDef)
    (S₀ : Matrix (Fin 4 × ι) ι ℝ) (H₀ : Matrix (Fin 4 × ι) p' ℝ) (E₀ : Matrix q' ι ℝ)
    (F' : Matrix p' q' ℝ) {γ : ℝ} (hγ : 0 < γ) (hF' : F'ᵀ * F' ≤ 1)
    (hLMI : Matrix.petersenBlockLMI
      (fromBlocks (-X₀) (X₀ * S₀ᵀ) (S₀ * X₀) (-((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ X₁)))
      (fromRows 0 H₀) (fromCols (E₀ * X₀) (0 : Matrix q' (Fin 4 × ι) ℝ)) γ ≤ 0) :
    let S := S₀ + H₀ * F' * E₀
    Sᵀ * ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ X₁⁻¹) * S ≤ X₀⁻¹ := by
  have hunc := Matrix.le_zero_add_uncertainty_of_petersenBlockLMI_le_zero hγ hF' hLMI
  have hX₀T : X₀ᵀ = X₀ := (isHermitian_iff_isSymm.mp hX₀.isHermitian).eq
  have hHFE : fromRows (0 : Matrix ι p' ℝ) H₀ * F' *
      fromCols (E₀ * X₀) (0 : Matrix q' (Fin 4 × ι) ℝ) =
      fromBlocks (0 : Matrix ι ι ℝ) 0 (H₀ * F' * E₀ * X₀) 0 := by
    rw [fromRows_mul, Matrix.zero_mul, fromRows_mul_fromCols, Matrix.zero_mul, Matrix.mul_zero]
    simp only [Matrix.mul_zero, Matrix.mul_assoc]
  have hHFEt : (fromRows (0 : Matrix ι p' ℝ) H₀ * F' *
      fromCols (E₀ * X₀) (0 : Matrix q' (Fin 4 × ι) ℝ))ᵀ =
      fromBlocks (0 : Matrix ι ι ℝ) (X₀ * (H₀ * F' * E₀)ᵀ) 0 0 := by
    rw [hHFE]; simp only [fromBlocks_transpose, transpose_zero, transpose_mul, hX₀T]
  rw [hHFEt, hHFE, fromBlocks_add, fromBlocks_add] at hunc
  simp only [add_zero, ← Matrix.mul_add, ← Matrix.add_mul, ← transpose_add] at hunc
  exact backward_schur_step hX₀ hX₁ (S₀ + H₀ * F' * E₀) hunc

/-- Equivalence between the `E₁`-projected initial inverse bound
`(projE₁ n)ᵀ * X₀⁻¹ * projE₁ n ≤ (ε₂ / ε₁) • R₀` and the linear Schur-complement LMI
`fromBlocks (-((ε₂ / ε₁) • R₀)) (projE₁ n)ᵀ (projE₁ n) (-X₀) ≤ 0`. -/
theorem projE₁_inv_le_iff_fromBlocks_le_zero {n : ℕ} (R₀ : Matrix (Fin n) (Fin n) ℝ)
    {X₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX₀ : X₀.PosDef) (ε₁ ε₂ : ℝ) :
    (projE₁ n)ᵀ * X₀⁻¹ * projE₁ n ≤ (ε₂ / ε₁) • R₀ ↔
      fromBlocks (-((ε₂ / ε₁) • R₀)) (projE₁ n)ᵀ (projE₁ n) (-X₀) ≤ 0 := by
  have hT : ((projE₁ n)ᵀ)ᵀ = projE₁ n := transpose_transpose _
  calc (projE₁ n)ᵀ * X₀⁻¹ * projE₁ n ≤ (ε₂ / ε₁) • R₀
      ↔ -((ε₂ / ε₁) • R₀) + (projE₁ n)ᵀ * X₀⁻¹ * ((projE₁ n)ᵀ)ᵀ ≤ 0 := by
        rw [hT, add_comm, ← sub_eq_add_neg, sub_nonpos]
    _ ↔ fromBlocks (-((ε₂ / ε₁) • R₀)) (projE₁ n)ᵀ ((projE₁ n)ᵀ)ᵀ (-X₀) ≤ 0 :=
        (Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ _ (projE₁ n)ᵀ hX₀).symm
    _ ↔ fromBlocks (-((ε₂ / ε₁) • R₀)) (projE₁ n)ᵀ (projE₁ n) (-X₀) ≤ 0 := by rw [hT]

/-- Sufficiency of `(ε₁ / ε₂) • (Rbar R 0)⁻¹ ≤ X₀` for the linear initial LMI when `0 < ε₁`,
`0 < ε₂`, and `(R 0).PosDef`. -/
theorem fromBlocks_init_le_zero_of_inv_le {n T : ℕ}
    {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR₀ : (R 0).PosDef)
    {X₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX₀ : X₀.PosDef)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hle : (ε₁ / ε₂) • (Rbar R 0)⁻¹ ≤ X₀) :
    fromBlocks (-((ε₂ / ε₁) • R 0)) (projE₁ n)ᵀ (projE₁ n) (-X₀) ≤ 0 := by
  rw [← projE₁_inv_le_iff_fromBlocks_le_zero (R 0) hX₀ ε₁ ε₂]
  have hinv_pd : ((ε₁ / ε₂) • (Rbar R 0)⁻¹).PosDef :=
    (posDef_Rbar hR₀).inv.smul (div_pos hε₁ hε₂)
  have hinv := hinv_pd.inv_le_inv hle
  have hsmul : ((ε₁ / ε₂) • (Rbar R 0)⁻¹)⁻¹ = (ε₂ / ε₁) • Rbar R 0 := by
    let _ : Invertible (Rbar R 0) := (posDef_Rbar hR₀).isUnit.invertible
    let _ : Invertible (Rbar R 0)⁻¹ := (posDef_Rbar hR₀).inv.isUnit.invertible
    let _ : Invertible (ε₁ / ε₂) := invertibleOfNonzero (div_pos hε₁ hε₂).ne'
    rw [Matrix.inv_smul _ _ ((isUnit_iff_isUnit_det _).mp (posDef_Rbar hR₀).inv.isUnit),
      invOf_eq_inv, inv_div, Matrix.inv_inv_of_invertible]
  rw [hsmul] at hinv
  have hproj := Matrix.transpose_mul_mul_le_transpose_mul_mul hinv (projE₁ n)
  rwa [Matrix.mul_smul, Matrix.smul_mul, projE₁_transpose_mul_Rbar_mul_projE₁] at hproj

private lemma blockDiag_adm {p q : ℕ} {F : Matrix (Fin p) (Fin q) ℝ} (hF : Fᵀ * F ≤ 1) :
    (fromBlocks F 0 0 F)ᵀ * fromBlocks F 0 0 F ≤ 1 := by
  rw [fromBlocks_transpose, transpose_zero, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hsub : (1 : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ) - fromBlocks (Fᵀ * F) 0 0 (Fᵀ * F) =
      fromBlocks (1 - Fᵀ * F) 0 0 (1 - Fᵀ * F) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [Matrix.le_iff, hsub]
  rw [Matrix.le_iff] at hF
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, transpose_zero,
      ← conjTranspose_eq_transpose_of_trivial, hF.isHermitian.eq]
  · simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, star_trivial,
      dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact add_nonneg (hF.dotProduct_mulVec_nonneg _) (hF.dotProduct_mulVec_nonneg _)

/-- Non-fragile finite-time stability (`IsFiniteTimeStable`) from `repairedLMI ≤ 0`: if
`X_k > 0` satisfies the initial Schur block, `X_k ≤ (Rbar R k)⁻¹`, and `repairedLMI ≤ 0` for all
`k : Fin T`, then the closed-loop LDMFS system is finite-time stable for every admissible `F`. -/
theorem isFiniteTimeStable_of_repairedLMI {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (hF : IsAdmissibleUncertainty F)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ γ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    (hγ : 0 < γ) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    {X : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX : ∀ k, (X k).PosDef)
    (hX₀ : fromBlocks (-((ε₂ / ε₁) • R 0)) (projE₁ n)ᵀ (projE₁ n) (-(X 0)) ≤ 0)
    (hXk : ∀ k : Fin (T + 1), X k ≤ (Rbar R k)⁻¹)
    (hLMI : ∀ k : Fin T,
      repairedLMI plant ctrl noise.αBar (X k.castSucc) (X k.succ) γ ≤ 0) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R := by
  have hQ0 : (projE₁ n)ᵀ * (X 0)⁻¹ * projE₁ n ≤ (ε₂ / ε₁) • R 0 :=
    (projE₁_inv_le_iff_fromBlocks_le_zero (R 0) (hX 0) ε₁ ε₂).mpr hX₀
  have hQk : ∀ k : Fin (T + 1), Rbar R k ≤ (X k)⁻¹ := fun k ↦ by
    let _ : Invertible (Rbar R k) := (posDef_Rbar (hR k)).isUnit.invertible
    simpa only [Matrix.inv_inv_of_invertible] using (hX k).inv_le_inv (hXk k)
  have hstep : ∀ k : Fin T,
      backwardLyapOp (augA₁ plant ctrl F noise.αBar k) (augA₂ plant F k)
        (augC₁ plant ctrl) (augC₂ plant F k) noise.αBar (X k.succ)⁻¹ ≤ (X k.castSucc)⁻¹ := by
    intro k
    have hLMI' := hLMI k
    rw [repairedLMI_def, repairedLMIY, repairedLMIH, repairedLMIE] at hLMI'
    have hpet := petersen_backward_step (hX k.castSucc) (hX k.succ)
      (nomStepStack plant ctrl noise.αBar) (repairedLMIH0 plant noise.αBar)
      (repairedLMIE0 plant) (fromBlocks (F k) 0 0 (F k)) hγ (blockDiag_adm (hF k)) hLMI'
    dsimp only at hpet
    rw [← stepStack_augStepBlocks_eq plant ctrl F noise.αBar k] at hpet
    rw [augStepBlocks_def, augLinearStepBlocks_of_lt _ _ _ _ _ k.isLt] at hpet
    rwa [backwardLyapOp_eq_stepStack _ _ _ _ noise.αBar_nonneg noise.αBar_le_one]
  exact isFiniteTimeStable_of_backwardLyapIneq P plant ctrl F noise hε₁ hε₂ hR hQk hstep hQ0

/-- Non-fragile finite-time stabilizability (`IsFiniteTimeStabilizable`) from feasibility of
`repairedLMI ≤ 0` across all admissible uncertainties. -/
theorem isFiniteTimeStabilizable_of_repairedLMI {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (plant : Plant n m p q)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ γ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    (hγ : 0 < γ) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (ctrl : Controller m n) {X : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hX : ∀ k, (X k).PosDef)
    (hX₀ : fromBlocks (-((ε₂ / ε₁) • R 0)) (projE₁ n)ᵀ (projE₁ n) (-(X 0)) ≤ 0)
    (hXk : ∀ k : Fin (T + 1), X k ≤ (Rbar R k)⁻¹)
    (hLMI : ∀ k : Fin T,
      repairedLMI plant ctrl noise.αBar (X k.castSucc) (X k.succ) γ ≤ 0) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R :=
  ⟨ctrl, fun F hadm ↦
    isFiniteTimeStable_of_repairedLMI P plant ctrl F hadm noise hε₁ hε₂ hγ hR hX hX₀ hXk hLMI⟩

/-- Strict negative-definite form of `isFiniteTimeStable_of_repairedLMI` under
`(-repairedLMI ...).PosDef`. -/
theorem isFiniteTimeStable_of_neg_repairedLMI_posDef {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (plant : Plant n m p q) (ctrl : Controller m n)
    (F : Fin T → Matrix (Fin p) (Fin q) ℝ) (hF : IsAdmissibleUncertainty F)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ γ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    (hγ : 0 < γ) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    {X : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hX : ∀ k, (X k).PosDef)
    (hX₀ : fromBlocks (-((ε₂ / ε₁) • R 0)) (projE₁ n)ᵀ (projE₁ n) (-(X 0)) ≤ 0)
    (hXk : ∀ k : Fin (T + 1), X k ≤ (Rbar R k)⁻¹)
    (hLMI : ∀ k : Fin T,
      (-repairedLMI plant ctrl noise.αBar (X k.castSucc) (X k.succ) γ).PosDef) :
    IsFiniteTimeStable P plant ctrl F noise ε₁ ε₂ R :=
  isFiniteTimeStable_of_repairedLMI P plant ctrl F hF noise hε₁ hε₂ hγ hR hX hX₀ hXk
    fun k ↦ Matrix.posSemidef_of_neg_posDef (hLMI k)

/-- Strict negative-definite form of `isFiniteTimeStabilizable_of_repairedLMI` under
`(-repairedLMI ...).PosDef`. -/
theorem isFiniteTimeStabilizable_of_neg_repairedLMI_posDef {n m p q T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (plant : Plant n m p q)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ γ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    (hγ : 0 < γ) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    (ctrl : Controller m n) {X : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hX : ∀ k, (X k).PosDef)
    (hX₀ : fromBlocks (-((ε₂ / ε₁) • R 0)) (projE₁ n)ᵀ (projE₁ n) (-(X 0)) ≤ 0)
    (hXk : ∀ k : Fin (T + 1), X k ≤ (Rbar R k)⁻¹)
    (hLMI : ∀ k : Fin T,
      (-repairedLMI plant ctrl noise.αBar (X k.castSucc) (X k.succ) γ).PosDef) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R :=
  ⟨ctrl, fun F hadm ↦
    isFiniteTimeStable_of_neg_repairedLMI_posDef P plant ctrl F hadm noise hε₁ hε₂ hγ hR hX
      hX₀ hXk hLMI⟩

/-! ### 3. Convex synthesis parameterization (`synthLMI`) -/

/-- Linearized nominal step blocks parameterized by `(Z, Y₁, Y₂)` corresponding to `K₁ Z = Y₁`,
`K₂ Z = Y₂`. -/
noncomputable def synthNomBlocks {n m p q : ℕ} (plant : Plant n m p q)
    (Z : Matrix (Fin n) (Fin n) ℝ) (Y₁ Y₂ : Matrix (Fin m) (Fin n) ℝ) (αBar : ℝ) :
    Fin 4 → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  let sα := Real.sqrt αBar
  let s1α := Real.sqrt (1 - αBar)
  let A₀ := fromBlocks ((plant.A₁ + plant.A₂) * Z + plant.B * (Y₁ + Y₂)) 0 0
    (plant.A₁ * Z + plant.B * Y₁)
  let C₀ := fromBlocks 0 0 ((plant.C₂ + plant.C₁) * Z + plant.D * (Y₂ + Y₁))
    (plant.C₁ * Z + plant.D * Y₁)
  ![sα • A₀, s1α • A₀, sα • C₀, s1α • C₀]

private lemma synthNomBlocks_0 {n m p q : ℕ} (plant : Plant n m p q)
    (Z : Matrix (Fin n) (Fin n) ℝ) (Y₁ Y₂ : Matrix (Fin m) (Fin n) ℝ) (αBar : ℝ) :
    synthNomBlocks plant Z Y₁ Y₂ αBar 0 = Real.sqrt αBar •
      fromBlocks ((plant.A₁ + plant.A₂) * Z + plant.B * (Y₁ + Y₂)) 0 0
        (plant.A₁ * Z + plant.B * Y₁) := rfl

private lemma synthNomBlocks_1 {n m p q : ℕ} (plant : Plant n m p q)
    (Z : Matrix (Fin n) (Fin n) ℝ) (Y₁ Y₂ : Matrix (Fin m) (Fin n) ℝ) (αBar : ℝ) :
    synthNomBlocks plant Z Y₁ Y₂ αBar 1 = Real.sqrt (1 - αBar) •
      fromBlocks ((plant.A₁ + plant.A₂) * Z + plant.B * (Y₁ + Y₂)) 0 0
        (plant.A₁ * Z + plant.B * Y₁) := rfl

private lemma synthNomBlocks_2 {n m p q : ℕ} (plant : Plant n m p q)
    (Z : Matrix (Fin n) (Fin n) ℝ) (Y₁ Y₂ : Matrix (Fin m) (Fin n) ℝ) (αBar : ℝ) :
    synthNomBlocks plant Z Y₁ Y₂ αBar 2 = Real.sqrt αBar •
      fromBlocks 0 0 ((plant.C₂ + plant.C₁) * Z + plant.D * (Y₂ + Y₁))
        (plant.C₁ * Z + plant.D * Y₁) := rfl

private lemma synthNomBlocks_3 {n m p q : ℕ} (plant : Plant n m p q)
    (Z : Matrix (Fin n) (Fin n) ℝ) (Y₁ Y₂ : Matrix (Fin m) (Fin n) ℝ) (αBar : ℝ) :
    synthNomBlocks plant Z Y₁ Y₂ αBar 3 = Real.sqrt (1 - αBar) •
      fromBlocks 0 0 ((plant.C₂ + plant.C₁) * Z + plant.D * (Y₂ + Y₁))
        (plant.C₁ * Z + plant.D * Y₁) := rfl

/-- Stacked linearized nominal operator `synthNomStack`. -/
noncomputable def synthNomStack {n m p q : ℕ} (plant : Plant n m p q)
    (Z : Matrix (Fin n) (Fin n) ℝ) (Y₁ Y₂ : Matrix (Fin m) (Fin n) ℝ) (αBar : ℝ) :
    Matrix (Fin 4 × (Fin n ⊕ Fin n)) (Fin n ⊕ Fin n) ℝ :=
  stepStack (synthNomBlocks plant Z Y₁ Y₂ αBar)

/-- Linearized right uncertainty factor `E₀ diag(Z, Z) = diag((N₁ + N₂) Z, N₁ Z)`. -/
def synthLMIE0 {n m p q : ℕ} (plant : Plant n m p q) (Z : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin q ⊕ Fin q) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks ((plant.N₁ + plant.N₂) * Z) 0 0 (plant.N₁ * Z)

/-- Affine convex-synthesis LMI at step `k : Fin T` for fixed scalar schedule `c : Fin (T + 1) → ℝ`
and uncertainty multiplier `γ : ℝ`, linear in `(Z, Y₁, Y₂)`. -/
noncomputable def synthLMI {n m p q T : ℕ} (plant : Plant n m p q) (αBar : ℝ)
    (c : Fin (T + 1) → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) (Y₁ Y₂ : Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ) (k : Fin T) :
    Matrix ((((Fin n ⊕ Fin n) ⊕ (Fin 4 × (Fin n ⊕ Fin n))) ⊕ (Fin p ⊕ Fin p)) ⊕
        (Fin q ⊕ Fin q))
      ((((Fin n ⊕ Fin n) ⊕ (Fin 4 × (Fin n ⊕ Fin n))) ⊕ (Fin p ⊕ Fin p)) ⊕
        (Fin q ⊕ Fin q)) ℝ :=
  let X₀ := c k.castSucc • fromBlocks Z 0 0 Z
  let X₁ := c k.succ • fromBlocks Z 0 0 Z
  let S₀ := c k.castSucc • synthNomStack plant Z Y₁ Y₂ αBar
  Matrix.petersenBlockLMI
    (fromBlocks (-X₀) S₀ᵀ S₀ (-((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ X₁)))
    (repairedLMIH plant αBar)
    (fromCols (c k.castSucc • synthLMIE0 plant Z) 0) γ

private lemma petersenBlockLMI_one_sub_smul_add_smul {n' p' q' : Type*}
    [DecidableEq p'] [DecidableEq q'] (Y₁ Y₂ : Matrix n' n' ℝ) (H : Matrix n' p' ℝ)
    (E₁ E₂ : Matrix q' n' ℝ) (γ t : ℝ) :
    Matrix.petersenBlockLMI ((1 - t) • Y₁ + t • Y₂) H ((1 - t) • E₁ + t • E₂) γ =
      (1 - t) • Matrix.petersenBlockLMI Y₁ H E₁ γ +
        t • Matrix.petersenBlockLMI Y₂ H E₂ γ := by
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [Matrix.petersenBlockLMI_def, fromBlocks] <;> ring

private lemma synthNomStack_linear {n m p q : ℕ} (plant : Plant n m p q) (αBar t : ℝ)
    (Z₁ Z₂ : Matrix (Fin n) (Fin n) ℝ) (Y₁₁ Y₁₂ Y₂₁ Y₂₂ : Matrix (Fin m) (Fin n) ℝ) :
    synthNomStack plant ((1 - t) • Z₁ + t • Z₂) ((1 - t) • Y₁₁ + t • Y₁₂)
        ((1 - t) • Y₂₁ + t • Y₂₂) αBar =
      (1 - t) • synthNomStack plant Z₁ Y₁₁ Y₂₁ αBar +
        t • synthNomStack plant Z₂ Y₁₂ Y₂₂ αBar := by
  ext ⟨b, i⟩ j
  simp only [synthNomStack, stepStack_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rcases b with ⟨_ | _ | _ | _ | _, hb⟩
  · have hb0 : (⟨0, hb⟩ : Fin 4) = 0 := rfl; rw [hb0, synthNomBlocks_0, synthNomBlocks_0,
      synthNomBlocks_0]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_add, Matrix.mul_smul,
        Matrix.add_apply] <;> ring
  · have hb1 : (⟨1, hb⟩ : Fin 4) = 1 := rfl; rw [hb1, synthNomBlocks_1, synthNomBlocks_1,
      synthNomBlocks_1]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_add, Matrix.mul_smul,
        Matrix.add_apply] <;> ring
  · have hb2 : (⟨2, hb⟩ : Fin 4) = 2 := rfl; rw [hb2, synthNomBlocks_2, synthNomBlocks_2,
      synthNomBlocks_2]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_add, Matrix.mul_smul,
        Matrix.add_apply] <;> ring
  · have hb3 : (⟨3, hb⟩ : Fin 4) = 3 := rfl; rw [hb3, synthNomBlocks_3, synthNomBlocks_3,
      synthNomBlocks_3]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_add, Matrix.mul_smul,
        Matrix.add_apply] <;> ring
  · omega

/-- Convexity of the `synthLMI ≤ 0` feasible set in `(Z, Y₁, Y₂)` for fixed `(αBar, c, γ)`. -/
theorem convex_setOf_synthLMI_le_zero {n m p q T : ℕ} (plant : Plant n m p q) (αBar : ℝ)
    (c : Fin (T + 1) → ℝ) (γ : ℝ) :
    Convex ℝ {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ |
      ∀ k : Fin T, synthLMI plant αBar c p.1 p.2.1 p.2.2 γ k ≤ 0} := by
  intro ⟨Z₁, Y₁₁, Y₂₁⟩ h₁ ⟨Z₂, Y₁₂, Y₂₂⟩ h₂ a b ha hb hab k
  obtain rfl : a = 1 - b := by linarith
  have hX : ∀ (r : ℝ),
      r • fromBlocks ((1 - b) • Z₁ + b • Z₂) 0 0 ((1 - b) • Z₁ + b • Z₂) =
        (1 - b) • (r • fromBlocks Z₁ 0 0 Z₁) + b • (r • fromBlocks Z₂ 0 0 Z₂) := fun r ↦ by
    ext (i | i) (j | j) <;> simp <;> ring
  have hS :
      c k.castSucc • synthNomStack plant ((1 - b) • Z₁ + b • Z₂) ((1 - b) • Y₁₁ + b • Y₁₂)
          ((1 - b) • Y₂₁ + b • Y₂₂) αBar =
        (1 - b) • (c k.castSucc • synthNomStack plant Z₁ Y₁₁ Y₂₁ αBar) +
          b • (c k.castSucc • synthNomStack plant Z₂ Y₁₂ Y₂₂ αBar) := by
    rw [synthNomStack_linear, smul_add, smul_smul, smul_smul, mul_comm (c _), mul_comm (c _),
      ← smul_smul, ← smul_smul]
  have hE :
      fromCols (c k.castSucc • synthLMIE0 plant ((1 - b) • Z₁ + b • Z₂))
          (0 : Matrix (Fin q ⊕ Fin q) (Fin 4 × (Fin n ⊕ Fin n)) ℝ) =
        (1 - b) • fromCols (c k.castSucc • synthLMIE0 plant Z₁)
            (0 : Matrix (Fin q ⊕ Fin q) (Fin 4 × (Fin n ⊕ Fin n)) ℝ) +
          b • fromCols (c k.castSucc • synthLMIE0 plant Z₂)
            (0 : Matrix (Fin q ⊕ Fin q) (Fin 4 × (Fin n ⊕ Fin n)) ℝ) := by
    ext (i | i) ((j | j) | k') <;>
      simp [synthLMIE0, Matrix.mul_add, Matrix.mul_smul] <;> ring
  have hY :
      fromBlocks (-(c k.castSucc • fromBlocks ((1 - b) • Z₁ + b • Z₂) 0 0
          ((1 - b) • Z₁ + b • Z₂)))
        (c k.castSucc • synthNomStack plant ((1 - b) • Z₁ + b • Z₂) ((1 - b) • Y₁₁ + b • Y₁₂)
          ((1 - b) • Y₂₁ + b • Y₂₂) αBar)ᵀ
        (c k.castSucc • synthNomStack plant ((1 - b) • Z₁ + b • Z₂) ((1 - b) • Y₁₁ + b • Y₁₂)
          ((1 - b) • Y₂₁ + b • Y₂₂) αBar)
        (-((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ
          (c k.succ • fromBlocks ((1 - b) • Z₁ + b • Z₂) 0 0 ((1 - b) • Z₁ + b • Z₂)))) =
        (1 - b) • fromBlocks (-(c k.castSucc • fromBlocks Z₁ 0 0 Z₁))
            (c k.castSucc • synthNomStack plant Z₁ Y₁₁ Y₂₁ αBar)ᵀ
            (c k.castSucc • synthNomStack plant Z₁ Y₁₁ Y₂₁ αBar)
            (-((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (c k.succ • fromBlocks Z₁ 0 0 Z₁))) +
          b • fromBlocks (-(c k.castSucc • fromBlocks Z₂ 0 0 Z₂))
            (c k.castSucc • synthNomStack plant Z₂ Y₁₂ Y₂₂ αBar)ᵀ
            (c k.castSucc • synthNomStack plant Z₂ Y₁₂ Y₂₂ αBar)
            (-((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (c k.succ • fromBlocks Z₂ 0 0 Z₂))) := by
    rw [hX (c k.castSucc), hX (c k.succ), hS]
    ext (i | ⟨b₁, i⟩) (j | ⟨b₂, j⟩) <;>
      simp [fromBlocks] <;> ring
  have hlin :
      synthLMI plant αBar c ((1 - b) • Z₁ + b • Z₂) ((1 - b) • Y₁₁ + b • Y₁₂)
          ((1 - b) • Y₂₁ + b • Y₂₂) γ k =
        (1 - b) • synthLMI plant αBar c Z₁ Y₁₁ Y₂₁ γ k +
          b • synthLMI plant αBar c Z₂ Y₁₂ Y₂₂ γ k := by
    dsimp only [synthLMI]
    rw [hY, hE]
    exact petersenBlockLMI_one_sub_smul_add_smul _ _ _ _ _ γ b
  change synthLMI plant αBar c ((1 - b) • Z₁ + b • Z₂) ((1 - b) • Y₁₁ + b • Y₁₂)
      ((1 - b) • Y₂₁ + b • Y₂₂) γ k ≤ 0
  rw [hlin]
  exact Matrix.one_sub_smul_add_smul_le_zero (h₁ k) (h₂ k) ⟨hb, by linarith⟩

private lemma synthNomStack_eq {n m p q : ℕ} (plant : Plant n m p q)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : IsUnit Z) (Y₁ Y₂ : Matrix (Fin m) (Fin n) ℝ)
    (αBar : ℝ) :
    nomStepStack plant ⟨Y₁ * Z⁻¹, Y₂ * Z⁻¹⟩ αBar * fromBlocks Z 0 0 Z =
      synthNomStack plant Z Y₁ Y₂ αBar := by
  let _ : Invertible Z := hZ.invertible
  ext ⟨b, i⟩ j
  rw [nomStepStack, stepStack_def, rowBlock_mul_apply, synthNomStack, stepStack_apply]
  rcases b with ⟨_ | _ | _ | _ | _, hb⟩
  · have hb0 : (⟨0, hb⟩ : Fin 4) = 0 := rfl
    rw [hb0, nomStepBlocks_0, synthNomBlocks_0, Matrix.smul_mul, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  · have hb1 : (⟨1, hb⟩ : Fin 4) = 1 := rfl
    rw [hb1, nomStepBlocks_1, synthNomBlocks_1, Matrix.smul_mul, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  · have hb2 : (⟨2, hb⟩ : Fin 4) = 2 := rfl
    rw [hb2, nomStepBlocks_2, synthNomBlocks_2, Matrix.smul_mul, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  · have hb3 : (⟨3, hb⟩ : Fin 4) = 3 := rfl
    rw [hb3, nomStepBlocks_3, synthNomBlocks_3, Matrix.smul_mul, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
  · omega

/-- **Convex synthesis sufficiency**: any solution `(Z, Y₁, Y₂)` with `Z.PosDef`, `c k > 0`, side
bounds, and `synthLMI plant noise.αBar c Z Y₁ Y₂ γ k ≤ 0` synthesizes a non-fragile stabilizing
controller `⟨Y₁ * Z⁻¹, Y₂ * Z⁻¹⟩` proving `IsFiniteTimeStabilizable`. -/
theorem isFiniteTimeStabilizable_of_synthLMI {n m p q T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (plant : Plant n m p q)
    (noise : BernoulliWhiteNoise Ω P T) {ε₁ ε₂ γ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    (hγ : 0 < γ) {R : Fin (T + 1) → Matrix (Fin n) (Fin n) ℝ} (hR : ∀ k, (R k).PosDef)
    {c : Fin (T + 1) → ℝ} (hc : ∀ k, 0 < c k) {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.PosDef)
    (Y₁ Y₂ : Matrix (Fin m) (Fin n) ℝ)
    (hZ₀ : fromBlocks (-((ε₂ / ε₁) • R 0)) (projE₁ n)ᵀ (projE₁ n)
      (-(c 0 • fromBlocks Z 0 0 Z)) ≤ 0)
    (hZk : ∀ k : Fin (T + 1), c k • fromBlocks Z 0 0 Z ≤ (Rbar R k)⁻¹)
    (hLMI : ∀ k : Fin T, synthLMI plant noise.αBar c Z Y₁ Y₂ γ k ≤ 0) :
    IsFiniteTimeStabilizable P plant noise ε₁ ε₂ R := by
  let X : Fin (T + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    fun k ↦ c k • fromBlocks Z 0 0 Z
  have hX : ∀ k, (X k).PosDef := fun k ↦ by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, fromBlocks_transpose, transpose_zero,
        ← conjTranspose_eq_transpose_of_trivial, hZ.isHermitian.eq]
    · simp only [X, smul_mulVec, dotProduct_smul, smul_eq_mul, fromBlocks_mulVec, zero_mulVec,
        add_zero, zero_add, star_trivial, dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr]
      refine mul_pos (hc k) ?_
      by_cases h1 : x ∘ Sum.inl = 0
      · have h2 : x ∘ Sum.inr ≠ 0 := fun h2 ↦ hx (by
          ext (i | i); exacts [congrFun h1 i, congrFun h2 i])
        exact add_pos_of_nonneg_of_pos (hZ.posSemidef.dotProduct_mulVec_nonneg _)
          (hZ.dotProduct_mulVec_pos h2)
      · exact add_pos_of_pos_of_nonneg (hZ.dotProduct_mulVec_pos h1)
          (hZ.posSemidef.dotProduct_mulVec_nonneg _)
  have hZT : Zᵀ = Z := (isHermitian_iff_isSymm.mp hZ.isHermitian).eq
  have hrepaired : ∀ k : Fin T,
      repairedLMI plant ⟨Y₁ * Z⁻¹, Y₂ * Z⁻¹⟩ noise.αBar (X k.castSucc) (X k.succ) γ ≤ 0 := by
    intro k
    have hLk := hLMI k
    have hS : nomStepStack plant ⟨Y₁ * Z⁻¹, Y₂ * Z⁻¹⟩ noise.αBar * X k.castSucc =
        c k.castSucc • synthNomStack plant Z Y₁ Y₂ noise.αBar := by
      dsimp only [X]
      rw [Matrix.mul_smul, synthNomStack_eq plant hZ.isUnit Y₁ Y₂ noise.αBar]
    have hSt : X k.castSucc * (nomStepStack plant ⟨Y₁ * Z⁻¹, Y₂ * Z⁻¹⟩ noise.αBar)ᵀ =
        (c k.castSucc • synthNomStack plant Z Y₁ Y₂ noise.αBar)ᵀ := by
      rw [← hS, transpose_mul, transpose_smul, fromBlocks_transpose, transpose_zero, hZT]
    have hE : repairedLMIE0 plant * X k.castSucc = c k.castSucc • synthLMIE0 plant Z := by
      dsimp only [X]
      rw [repairedLMIE0, Matrix.mul_smul, fromBlocks_multiply, synthLMIE0]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [repairedLMI_def, repairedLMIY, repairedLMIE, hS, hSt, hE]
    exact hLk
  exact isFiniteTimeStabilizable_of_repairedLMI P plant noise hε₁ hε₂ hγ hR
    ⟨Y₁ * Z⁻¹, Y₂ * Z⁻¹⟩ hX hZ₀ hZk hrepaired

end Papers.arxiv_2208_01414
