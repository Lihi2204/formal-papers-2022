module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, and Tao Zhang,
   "Alternating direction method of multipliers for convex programming: a lift-and-permute scheme",
   arXiv:2203.16271, https://arxiv.org/abs/2203.16271. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2203_16271.Core

/-!
# Primal Lifting, Sherman–Morrison–Woodbury Solve, and Douglas–Rachford Equivalences
  (`arXiv:2203.16271`)

Formalization of Section 2 ("Why lift") of Shiru Li, Yong Xia, and Tao Zhang, *Alternating direction
method of multipliers for convex programming: a lift-and-permute scheme* (`arXiv:2203.16271v1`),
under standard Lean axioms:

- **Section 2.1 (Primal lifted ADMM & Sherman–Morrison–Woodbury linear solve)**: the primal lifted
  feasible set `primalLiftedFeasible`, four-step / two-block lifted ADMM (`IsPrimalLiftedAdmmStep`),
  equivalence between the $y$-subproblem and normal equations $(A^\top A + I_n) z = q^k$, and the
  Sherman–Morrison–Woodbury reduction to $(I_m + A A^\top) \widetilde{y} = A q^k$.
- **Section 2.2 (Lifted reformulation `\eqref{dr2}`, explicit proximal mappings & DRS
  equivalences)**: indicator potentials `drsIndicatorSigmaYEqB`, `drsPotentialF`, and
  `drsIndicatorAxEqSigmaY`, closed-form proximal mappings / Euclidean projections
  (`drsProjAxEqSigmaY`), equivalence between Douglas–Rachford splitting with $(\mathcal{A},
  \mathcal{B}) = (\partial \varphi_{Ax = \sigma y}, \partial F)$ and Balanced ALM `\eqref{BALM}`
  under $\tau r = 1$ and $\tau \sigma^2 = \delta$, and equivalence between DRS with $(\mathcal{A},
  \mathcal{B}) = (\partial F, \partial \varphi_{Ax = \sigma y})$ and Dual-Primal Balanced ALM
  `\eqref{311}` under $\tau r = 1$ and $\tau \sigma^2 = \delta$.

## Source correspondence

Read against `main.tex` (Section 2, lines 284–441):
- Primal lifted reformulation & `\eqref{ADMM2}`: `primalLiftedFeasible`, `primalLiftedAdmmYObj`,
  `primalLiftedAdmmRhs`, `IsPrimalLiftedAdmmStep`, `isMinOn_primalLiftedAdmmYObj_iff`,
  `isPrimalLiftedAdmmStep_iff_normalEq`.
- Sherman–Morrison–Woodbury system: `normalEq_eq_iff_shermanMorrisonWoodbury`,
  `exists_shermanMorrisonWoodbury_iff`.
- Lifted reformulation `\eqref{dr2}` & explicit proximal operators: `drsIndicatorSigmaYEqB`,
  `drsPotentialF`, `drsIndicatorAxEqSigmaY`, `drsProjAxEqSigmaY`,
  `isMinOn_charIndicator_sigmaYEqB_quad_iff`, `proximalOp_charIndicator_sigmaYEqB`,
  `isMinOn_drsPotentialF_quad_iff`, `proximalOp_drsPotentialF_prodL2`,
  `isMinOn_drsIndicatorAxEqSigmaY_quad_iff`, `proximalOp_drsIndicatorAxEqSigmaY_prodL2`.
- Equivalence between DRS and Balanced ALM `\eqref{BALM}` (`\eqref{dr5}`–`\eqref{dr7}`):
  `drsStep`, `drsIter`, `IsDrsStep`, `drs_step_implies_balmStep`, `drsIter_implies_balmIter`,
  `balmStep_lifts_to_drs_step`, `balmIter_lifts_to_drsIter`.
- Equivalence between DRS and Dual-Primal Balanced ALM `\eqref{311}`
  (`\eqref{dr9}`–`\eqref{dr16}`): `drsReversedStep`, `drsReversedIter`, `IsDrsReversedStep`,
  `drs_reversed_step_implies_dpBalmStep`, `drsReversedIter_implies_dpBalmIter`,
  `dpBalmStep_lifts_to_drs_reversed_step`, `dpBalmIter_lifts_to_drsReversedIter`, and
  non-vacuity witness `exists_nontrivial_lifting_drs_fin2`.

## Formalization notes

In the display formula for $\mathrm{prox}_{\varphi_{Ax = \sigma y}}(z)$ on lines 347–353 of
`main.tex`, the sign before $\binom{A^\top}{-\sigma I}$ is printed as $+$ rather than $-$, while
`\eqref{dr5}` and `\eqref{dr11}`–`\eqref{dr12}` use the exact minus sign; we formalize the exact
projection formula matching `\eqref{dr5}` and `\eqref{dr11}`–`\eqref{dr12}`.
-/

@[expose] public section

noncomputable section

open Matrix Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2203_16271

section PrimalLiftedAdmm

variable {n m : ℕ}

/-- Primal lifted feasible set $\{(x, y) \in \mathbb{R}^n \times \mathbb{R}^n \mid A y = b,\,
x = y\}$ of Section 2.1. -/
def primalLiftedFeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | A.toEuclideanLin p.2 = b ∧ p.1 = p.2}

/-- Definitional unfolding of `primalLiftedFeasible`. -/
theorem primalLiftedFeasible_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    primalLiftedFeasible A b = {p | A.toEuclideanLin p.2 = b ∧ p.1 = p.2} := rfl

/-- Membership characterization for `primalLiftedFeasible`. -/
@[simp, grind =]
theorem mem_primalLiftedFeasible_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    p ∈ primalLiftedFeasible A b ↔ A.toEuclideanLin p.2 = b ∧ p.1 = p.2 := Iff.rfl

/-- Equivalence between membership in `primalLiftedFeasible` and `primalFeasible`. -/
theorem mem_primalLiftedFeasible_iff_mem_primalFeasible {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x y : EuclideanSpace ℝ (Fin n)} :
    (x, y) ∈ primalLiftedFeasible A b ↔ x ∈ primalFeasible A b ∧ x = y := by
  rw [mem_primalLiftedFeasible_iff, mem_primalFeasible_iff]; dsimp only
  exact ⟨fun ⟨hy, hxy⟩ ↦ ⟨hxy ▸ hy, hxy⟩, fun ⟨hx, hxy⟩ ↦ ⟨hxy ▸ hx, hxy⟩⟩

/-- Projection equivalence between `primalLiftedFeasible` and `primalFeasible`. -/
theorem exists_mem_primalLiftedFeasible_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    (∃ y, (x, y) ∈ primalLiftedFeasible A b) ↔ x ∈ primalFeasible A b :=
  ⟨fun ⟨_, hy⟩ ↦ (mem_primalLiftedFeasible_iff_mem_primalFeasible.mp hy).1,
    fun hx ↦ ⟨x, mem_primalLiftedFeasible_iff_mem_primalFeasible.mpr ⟨hx, rfl⟩⟩⟩

/-- Equivalence of primal minimizers between `(P)` and the primal lifted formulation. -/
theorem isPrimalMinimizer_iff_primalLifted (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsPrimalMinimizer f A b x ↔
      (x, x) ∈ primalLiftedFeasible A b ∧ ∀ p ∈ primalLiftedFeasible A b, f x ≤ f p.1 := by
  rw [isPrimalMinimizer_def]
  exact ⟨fun ⟨hx, hmin⟩ ↦
      ⟨mem_primalLiftedFeasible_iff_mem_primalFeasible.mpr ⟨hx, rfl⟩,
        fun p hp ↦ hmin p.1 (mem_primalLiftedFeasible_iff_mem_primalFeasible.mp hp).1⟩,
    fun ⟨hxx, hmin⟩ ↦
      ⟨(mem_primalLiftedFeasible_iff_mem_primalFeasible.mp hxx).1,
        fun y hy ↦ hmin (y, y) (mem_primalLiftedFeasible_iff_mem_primalFeasible.mpr ⟨hy, rfl⟩)⟩⟩

/-- Quadratic $y$-subproblem objective in `\eqref{ADMM2}`:
$(\lambda_1^k)^\top A y - (\lambda_2^k)^\top y + \frac{\beta}{2}\|A y - b\|^2 +
\frac{\beta}{2}\|x^{k+1} - y\|^2$. -/
def primalLiftedAdmmYObj (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (xNext y : EuclideanSpace ℝ (Fin n)) (lam₁ : EuclideanSpace ℝ (Fin m))
    (lam₂ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪lam₁, A.toEuclideanLin y⟫_ℝ - ⟪lam₂, y⟫_ℝ +
    (β / 2) * ‖A.toEuclideanLin y - b‖ ^ 2 + (β / 2) * ‖xNext - y‖ ^ 2

/-- Definitional unfolding of `primalLiftedAdmmYObj`. -/
theorem primalLiftedAdmmYObj_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (xNext y : EuclideanSpace ℝ (Fin n)) (lam₁ : EuclideanSpace ℝ (Fin m))
    (lam₂ : EuclideanSpace ℝ (Fin n)) :
    primalLiftedAdmmYObj A b β xNext y lam₁ lam₂ =
      ⟪lam₁, A.toEuclideanLin y⟫_ℝ - ⟪lam₂, y⟫_ℝ +
        (β / 2) * ‖A.toEuclideanLin y - b‖ ^ 2 + (β / 2) * ‖xNext - y‖ ^ 2 := rfl

/-- Right-hand side $q^k := \beta^{-1}(\lambda_2^k + \beta A^\top b + \beta x^{k+1} -
A^\top \lambda_1^k)$ of the normal equations $(A^\top A + I_n) z = q^k$ in Section 2.1. -/
def primalLiftedAdmmRhs (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (lam₁ : EuclideanSpace ℝ (Fin m))
    (lam₂ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  β⁻¹ • (lam₂ + β • Aᵀ.toEuclideanLin b + β • xNext - Aᵀ.toEuclideanLin lam₁)

/-- Definitional unfolding of `primalLiftedAdmmRhs`. -/
theorem primalLiftedAdmmRhs_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : ℝ) (xNext : EuclideanSpace ℝ (Fin n)) (lam₁ : EuclideanSpace ℝ (Fin m))
    (lam₂ : EuclideanSpace ℝ (Fin n)) :
    primalLiftedAdmmRhs A b β xNext lam₁ lam₂ =
      β⁻¹ • (lam₂ + β • Aᵀ.toEuclideanLin b + β • xNext - Aᵀ.toEuclideanLin lam₁) := rfl

/-- Single iteration relation $(x^k, y^k, \lambda_1^k, \lambda_2^k) \mapsto
(x^{k+1}, y^{k+1}, \lambda_1^{k+1}, \lambda_2^{k+1})$ of the primal lifted ADMM `\eqref{ADMM2}`. -/
def IsPrimalLiftedAdmmStep (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (_x y xNext yNext : EuclideanSpace ℝ (Fin n)) (lam₁ lam₁Next : EuclideanSpace ℝ (Fin m))
    (lam₂ lam₂Next : EuclideanSpace ℝ (Fin n)) : Prop :=
  xNext = VariationalAnalysis.proximalOp f (Real.toNNReal β⁻¹) (y - β⁻¹ • lam₂) ∧
    IsMinOn (fun u ↦ primalLiftedAdmmYObj A b β xNext u lam₁ lam₂) Set.univ yNext ∧
    lam₁Next = lam₁ + β • (A.toEuclideanLin yNext - b) ∧
    lam₂Next = lam₂ + β • (xNext - yNext)

/-- Definitional unfolding of `IsPrimalLiftedAdmmStep`. -/
theorem isPrimalLiftedAdmmStep_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β : ℝ)
    (x y xNext yNext : EuclideanSpace ℝ (Fin n)) (lam₁ lam₁Next : EuclideanSpace ℝ (Fin m))
    (lam₂ lam₂Next : EuclideanSpace ℝ (Fin n)) :
    IsPrimalLiftedAdmmStep f A b β x y xNext yNext lam₁ lam₁Next lam₂ lam₂Next ↔
      xNext = VariationalAnalysis.proximalOp f (Real.toNNReal β⁻¹) (y - β⁻¹ • lam₂) ∧
        IsMinOn (fun u ↦ primalLiftedAdmmYObj A b β xNext u lam₁ lam₂) Set.univ yNext ∧
        lam₁Next = lam₁ + β • (A.toEuclideanLin yNext - b) ∧
        lam₂Next = lam₂ + β • (xNext - yNext) := Iff.rfl

private lemma primalLiftedAdmmYObj_sub_eq (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {β : ℝ} (hβ : β ≠ 0) (xNext y z : EuclideanSpace ℝ (Fin n))
    (lam₁ : EuclideanSpace ℝ (Fin m)) (lam₂ : EuclideanSpace ℝ (Fin n)) :
    primalLiftedAdmmYObj A b β xNext y lam₁ lam₂ -
        primalLiftedAdmmYObj A b β xNext z lam₁ lam₂ =
      β * ⟪(Aᵀ * A + 1).toEuclideanLin z - primalLiftedAdmmRhs A b β xNext lam₁ lam₂,
          y - z⟫_ℝ +
        (β / 2) * (‖A.toEuclideanLin (y - z)‖ ^ 2 + ‖y - z‖ ^ 2) := by
  rw [primalLiftedAdmmYObj_def, primalLiftedAdmmYObj_def]
  have h1 : ⟪lam₁, A.toEuclideanLin y⟫_ℝ - ⟪lam₁, A.toEuclideanLin z⟫_ℝ =
      ⟪Aᵀ.toEuclideanLin lam₁, y - z⟫_ℝ := by
    rw [← inner_sub_right, ← map_sub, Matrix.inner_toEuclideanLin_eq_inner_transpose]
  have h2 : ⟪lam₂, y⟫_ℝ - ⟪lam₂, z⟫_ℝ = ⟪lam₂, y - z⟫_ℝ := by rw [← inner_sub_right]
  have h3 : ‖A.toEuclideanLin y - b‖ ^ 2 - ‖A.toEuclideanLin z - b‖ ^ 2 =
      2 * ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin z - b), y - z⟫_ℝ +
        ‖A.toEuclideanLin (y - z)‖ ^ 2 := by
    rw [show A.toEuclideanLin y - b = (A.toEuclideanLin z - b) + A.toEuclideanLin (y - z) by
        rw [map_sub]; module, norm_add_sq_real, Matrix.inner_toEuclideanLin_eq_inner_transpose]
    ring
  have h4 : ‖xNext - y‖ ^ 2 - ‖xNext - z‖ ^ 2 = -2 * ⟪xNext - z, y - z⟫_ℝ + ‖y - z‖ ^ 2 := by
    rw [show xNext - y = (xNext - z) - (y - z) by module, norm_sub_sq_real]; ring
  have hgrad : β • ((Aᵀ * A + 1).toEuclideanLin z - primalLiftedAdmmRhs A b β xNext lam₁ lam₂) =
      Aᵀ.toEuclideanLin lam₁ - lam₂ + β • Aᵀ.toEuclideanLin (A.toEuclideanLin z - b) -
        β • (xNext - z) := by
    rw [primalLiftedAdmmRhs_def, smul_sub, smul_smul, mul_inv_cancel₀ hβ, one_smul,
      map_add, LinearMap.add_apply, Matrix.mul_toEuclideanLin_apply,
      show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z = z by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_one], map_sub]; module
  have hinner_grad :
      β * ⟪(Aᵀ * A + 1).toEuclideanLin z - primalLiftedAdmmRhs A b β xNext lam₁ lam₂,
        y - z⟫_ℝ =
      ⟪Aᵀ.toEuclideanLin lam₁, y - z⟫_ℝ - ⟪lam₂, y - z⟫_ℝ +
        β * ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin z - b), y - z⟫_ℝ -
        β * ⟪xNext - z, y - z⟫_ℝ := by
    rw [← real_inner_smul_left, hgrad, inner_sub_left, inner_add_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left]
  linear_combination h1 - h2 + (β / 2) * h3 + (β / 2) * h4 - hinner_grad

/-- Characterization of the $y$-subproblem in `\eqref{ADMM2}` by the normal equations
$(A^\top A + I_n) z = q^k$ for $\beta > 0$. -/
theorem isMinOn_primalLiftedAdmmYObj_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {β : ℝ} (hβ : 0 < β) (xNext z : EuclideanSpace ℝ (Fin n))
    (lam₁ : EuclideanSpace ℝ (Fin m)) (lam₂ : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun u ↦ primalLiftedAdmmYObj A b β xNext u lam₁ lam₂) Set.univ z ↔
      (Aᵀ * A + 1).toEuclideanLin z = primalLiftedAdmmRhs A b β xNext lam₁ lam₂ := by
  rw [isMinOn_univ_iff]; refine ⟨fun hmin ↦ ?_, fun heq y ↦ ?_⟩
  · set g := (Aᵀ * A + 1).toEuclideanLin z - primalLiftedAdmmRhs A b β xNext lam₁ lam₂
    by_cases hg : g = 0
    · exact sub_eq_zero.mp hg
    · exfalso; have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
      set c := ‖A.toEuclideanLin g‖ ^ 2 + ‖g‖ ^ 2 + 1; have hc : 0 < c := by positivity
      set t := ‖g‖ ^ 2 / c; have ht : 0 < t := div_pos (sq_pos_of_pos hg_pos) hc
      have hdiff := primalLiftedAdmmYObj_sub_eq A b hβ.ne' xNext (z - t • g) z lam₁ lam₂
      rw [show (z - t • g) - z = -(t • g) by module, map_neg, map_smul, norm_neg, norm_neg,
        norm_smul, norm_smul, Real.norm_of_nonneg ht.le, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at hdiff
      change primalLiftedAdmmYObj A b β xNext (z - t • g) lam₁ lam₂ -
          primalLiftedAdmmYObj A b β xNext z lam₁ lam₂ =
        β * -(t * ‖g‖ ^ 2) + (β / 2) * ((t * ‖A.toEuclideanLin g‖) ^ 2 + (t * ‖g‖) ^ 2) at hdiff
      have hquad : 0 ≤ β * -(t * ‖g‖ ^ 2) +
          (β / 2) * ((t * ‖A.toEuclideanLin g‖) ^ 2 + (t * ‖g‖) ^ 2) := by
        linarith [sub_nonneg.mpr (hmin (z - t • g))]
      have htc : t * (‖A.toEuclideanLin g‖ ^ 2 + ‖g‖ ^ 2) ≤ ‖g‖ ^ 2 := by
        have h1 : t * c = ‖g‖ ^ 2 := div_mul_cancel₀ _ hc.ne'
        have h2 : ‖A.toEuclideanLin g‖ ^ 2 + ‖g‖ ^ 2 ≤ c := by dsimp only [c]; linarith
        nlinarith
      have hquad2 : (β / 2) * ((t * ‖A.toEuclideanLin g‖) ^ 2 + (t * ‖g‖) ^ 2) ≤
          (β / 2) * (t * ‖g‖ ^ 2) := by
        have hsq_eq : (t * ‖A.toEuclideanLin g‖) ^ 2 + (t * ‖g‖) ^ 2 =
            t * (t * (‖A.toEuclideanLin g‖ ^ 2 + ‖g‖ ^ 2)) := by ring
        rw [hsq_eq]; have hpos : 0 ≤ (β / 2) * t := by positivity
        nlinarith
      have hneg : 0 < (β / 2) * (t * ‖g‖ ^ 2) := by positivity
      linarith
  · have hdiff := primalLiftedAdmmYObj_sub_eq A b hβ.ne' xNext y z lam₁ lam₂
    rw [heq, sub_self, inner_zero_left, mul_zero, zero_add] at hdiff
    have hnonneg : 0 ≤ (β / 2) * (‖A.toEuclideanLin (y - z)‖ ^ 2 + ‖y - z‖ ^ 2) := by positivity
    linarith

/-- Equivalence between `IsPrimalLiftedAdmmStep` and its normal-equation form for $\beta > 0$. -/
theorem isPrimalLiftedAdmmStep_iff_normalEq (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {β : ℝ} (hβ : 0 < β)
    (x y xNext yNext : EuclideanSpace ℝ (Fin n)) (lam₁ lam₁Next : EuclideanSpace ℝ (Fin m))
    (lam₂ lam₂Next : EuclideanSpace ℝ (Fin n)) :
    IsPrimalLiftedAdmmStep f A b β x y xNext yNext lam₁ lam₁Next lam₂ lam₂Next ↔
      xNext = VariationalAnalysis.proximalOp f (Real.toNNReal β⁻¹) (y - β⁻¹ • lam₂) ∧
        (Aᵀ * A + 1).toEuclideanLin yNext = primalLiftedAdmmRhs A b β xNext lam₁ lam₂ ∧
        lam₁Next = lam₁ + β • (A.toEuclideanLin yNext - b) ∧
        lam₂Next = lam₂ + β • (xNext - yNext) := by
  rw [isPrimalLiftedAdmmStep_def, isMinOn_primalLiftedAdmmYObj_iff A b hβ]

private lemma normalEq_of_shermanMorrisonWoodbury (A : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (yTilde : EuclideanSpace ℝ (Fin m))
    (hy : (balmPrecond A 1 1).toEuclideanLin yTilde = A.toEuclideanLin q) :
    (Aᵀ * A + 1).toEuclideanLin (q - Aᵀ.toEuclideanLin yTilde) = q := by
  have hy' : A.toEuclideanLin (Aᵀ.toEuclideanLin yTilde) + yTilde = A.toEuclideanLin q := by
    simpa [balmPrecond_toEuclideanLin_apply] using hy
  have hone (u : EuclideanSpace ℝ (Fin n)) :
      (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u = u := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [map_sub, map_add, LinearMap.add_apply, hone, LinearMap.add_apply, hone,
    Matrix.mul_toEuclideanLin_apply, Matrix.mul_toEuclideanLin_apply,
    show Aᵀ.toEuclideanLin (A.toEuclideanLin q) + q -
        (Aᵀ.toEuclideanLin (A.toEuclideanLin (Aᵀ.toEuclideanLin yTilde)) +
          Aᵀ.toEuclideanLin yTilde) =
      Aᵀ.toEuclideanLin (A.toEuclideanLin q) -
        Aᵀ.toEuclideanLin (A.toEuclideanLin (Aᵀ.toEuclideanLin yTilde) + yTilde) + q by
      rw [map_add]; module,
    hy', sub_self, zero_add]

/-- **Sherman–Morrison–Woodbury closed-form equivalence** (Section 2.1):
$(A^\top A + I_n) z = q \iff z = q - A^\top (I_m + A A^\top)^{-1} A q$. -/
theorem normalEq_eq_iff_shermanMorrisonWoodbury (A : Matrix (Fin m) (Fin n) ℝ)
    (z q : EuclideanSpace ℝ (Fin n)) :
    (Aᵀ * A + 1).toEuclideanLin z = q ↔
      z = q - Aᵀ.toEuclideanLin ((balmPrecondInv A 1 1).toEuclideanLin (A.toEuclideanLin q)) := by
  have hpreA : balmPrecond Aᵀ 1 1 = Aᵀ * A + 1 := by
    rw [balmPrecond_def, Matrix.transpose_transpose, one_smul, one_smul]
  set yTilde := (balmPrecondInv A 1 1).toEuclideanLin (A.toEuclideanLin q)
  have hz' := normalEq_of_shermanMorrisonWoodbury A q yTilde
    ((balmPrecond_toEuclideanLin_eq_iff A zero_le_one zero_lt_one yTilde
      (A.toEuclideanLin q)).mpr rfl)
  refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz]; exact hz'⟩
  have heq1 : (balmPrecond Aᵀ 1 1).toEuclideanLin z = q := by rwa [hpreA]
  have heq2 : (balmPrecond Aᵀ 1 1).toEuclideanLin (q - Aᵀ.toEuclideanLin yTilde) = q := by
    rwa [hpreA]
  rw [balmPrecond_toEuclideanLin_eq_iff Aᵀ zero_le_one zero_lt_one] at heq1 heq2
  exact heq1.trans heq2.symm

/-- **Sherman–Morrison–Woodbury existential system equivalence** (Section 2.1):
$(A^\top A + I_n) z = q \iff \exists \widetilde{y}, (I_m + A A^\top) \widetilde{y} = A q \wedge
z = q - A^\top \widetilde{y}$. -/
theorem exists_shermanMorrisonWoodbury_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (z q : EuclideanSpace ℝ (Fin n)) :
    (Aᵀ * A + 1).toEuclideanLin z = q ↔
      ∃ yTilde : EuclideanSpace ℝ (Fin m),
        (balmPrecond A 1 1).toEuclideanLin yTilde = A.toEuclideanLin q ∧
          z = q - Aᵀ.toEuclideanLin yTilde := by
  rw [normalEq_eq_iff_shermanMorrisonWoodbury]
  refine ⟨fun hz ↦ ⟨(balmPrecondInv A 1 1).toEuclideanLin (A.toEuclideanLin q),
      (balmPrecond_toEuclideanLin_eq_iff A zero_le_one zero_lt_one _ _).mpr rfl, hz⟩,
    fun ⟨yTilde, hy, hz⟩ ↦ ?_⟩
  rwa [← (balmPrecond_toEuclideanLin_eq_iff A zero_le_one zero_lt_one yTilde _).mp hy]

end PrimalLiftedAdmm

section DrsPotentialsAndProx

variable {n m : ℕ}

/-- Indicator potential $\phi_{\sigma y = b}(x, y)$ of $\{y \in \mathbb{R}^m \mid \sigma y = b\}$
on $\mathbb{R}^n \times \mathbb{R}^m$ (`\eqref{dr2}`). -/
def drsIndicatorSigmaYEqB (σ : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : EReal :=
  VariationalAnalysis.charIndicator {y' : EuclideanSpace ℝ (Fin m) | σ • y' = b} z.2

/-- Definitional unfolding of `drsIndicatorSigmaYEqB`. -/
theorem drsIndicatorSigmaYEqB_def (σ : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    drsIndicatorSigmaYEqB σ b z =
      VariationalAnalysis.charIndicator {y' : EuclideanSpace ℝ (Fin m) | σ • y' = b} z.2 := rfl

/-- Evaluation of `drsIndicatorSigmaYEqB` on feasible $y$. -/
@[simp, grind =]
theorem drsIndicatorSigmaYEqB_of_eq {σ : ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} (hz : σ • z.2 = b) :
    drsIndicatorSigmaYEqB σ b z = 0 :=
  VariationalAnalysis.charIndicator_of_mem hz

/-- Evaluation of `drsIndicatorSigmaYEqB` outside $\{\sigma y = b\}$. -/
@[simp, grind =]
theorem drsIndicatorSigmaYEqB_of_ne {σ : ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} (hz : σ • z.2 ≠ b) :
    drsIndicatorSigmaYEqB σ b z = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem hz

/-- Lifted primal objective $F(x, y) := f(x) + \phi_{\sigma y = b}(y)$ in `\eqref{dr2}`. -/
def drsPotentialF (f : EuclideanSpace ℝ (Fin n) → EReal) (σ : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EReal :=
  f z.1 + drsIndicatorSigmaYEqB σ b z

/-- Definitional unfolding of `drsPotentialF`. -/
theorem drsPotentialF_def (f : EuclideanSpace ℝ (Fin n) → EReal) (σ : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    drsPotentialF f σ b z = f z.1 + drsIndicatorSigmaYEqB σ b z := rfl

/-- Indicator potential $\varphi_{Ax = \sigma y}(x, y)$ of $\{(x, y) \mid A x = \sigma y\}$ in
`\eqref{dr2}`. -/
def drsIndicatorAxEqSigmaY (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EReal :=
  VariationalAnalysis.charIndicator
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) | A.toEuclideanLin z.1 = σ • z.2}

/-- Definitional unfolding of `drsIndicatorAxEqSigmaY`. -/
theorem drsIndicatorAxEqSigmaY_def (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    drsIndicatorAxEqSigmaY A σ z = VariationalAnalysis.charIndicator
      {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) | A.toEuclideanLin w.1 = σ • w.2}
      z := rfl

/-- Evaluation of `drsIndicatorAxEqSigmaY` when $A x = \sigma y$. -/
@[simp, grind =]
theorem drsIndicatorAxEqSigmaY_of_eq {A : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hz : A.toEuclideanLin z.1 = σ • z.2) :
    drsIndicatorAxEqSigmaY A σ z = 0 := VariationalAnalysis.charIndicator_of_mem hz

/-- Evaluation of `drsIndicatorAxEqSigmaY` when $A x \neq \sigma y$. -/
@[simp, grind =]
theorem drsIndicatorAxEqSigmaY_of_ne {A : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hz : A.toEuclideanLin z.1 ≠ σ • z.2) :
    drsIndicatorAxEqSigmaY A σ z = ⊤ := VariationalAnalysis.charIndicator_of_notMem hz

/-- Explicit Euclidean projection onto $\{z' = (x', y') \mid A x' = \sigma y'\}$ using
$H = (A A^\top + \sigma^2 I_m)^{-1} = \mathrm{balmPrecondInv}\;A\;1\;\sigma^2$ (`\eqref{dr5}`,
`\eqref{dr11}`–`\eqref{dr12}`). -/
def drsProjAxEqSigmaY (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let w := (balmPrecondInv A 1 (σ ^ 2)).toEuclideanLin (A.toEuclideanLin z.1 - σ • z.2)
  (z.1 - Aᵀ.toEuclideanLin w, z.2 + σ • w)

/-- Definitional unfolding of `drsProjAxEqSigmaY`. -/
theorem drsProjAxEqSigmaY_def (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    drsProjAxEqSigmaY A σ z =
      let w := (balmPrecondInv A 1 (σ ^ 2)).toEuclideanLin (A.toEuclideanLin z.1 - σ • z.2)
      (z.1 - Aᵀ.toEuclideanLin w, z.2 + σ • w) := rfl

/-- Feasibility of `drsProjAxEqSigmaY A σ z`: $A x' = \sigma y'$ whenever $\sigma \neq 0$. -/
theorem drsProjAxEqSigmaY_mem (A : Matrix (Fin m) (Fin n) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    A.toEuclideanLin (drsProjAxEqSigmaY A σ z).1 = σ • (drsProjAxEqSigmaY A σ z).2 := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  rw [drsProjAxEqSigmaY_def]; dsimp only
  set w := (balmPrecondInv A 1 (σ ^ 2)).toEuclideanLin (A.toEuclideanLin z.1 - σ • z.2)
  have hw : (balmPrecond A 1 (σ ^ 2)).toEuclideanLin w = A.toEuclideanLin z.1 - σ • z.2 :=
    (balmPrecond_toEuclideanLin_eq_iff A zero_le_one hσ2 w _).mpr rfl
  rw [balmPrecond_toEuclideanLin_apply, one_smul] at hw
  rw [map_sub, smul_add, smul_smul, ← sq]
  exact sub_eq_zero.mp (by
    rw [show A.toEuclideanLin z.1 - A.toEuclideanLin (Aᵀ.toEuclideanLin w) -
        (σ • z.2 + (σ ^ 2) • w) =
      (A.toEuclideanLin z.1 - σ • z.2) -
        (A.toEuclideanLin (Aᵀ.toEuclideanLin w) + (σ ^ 2) • w) by module, hw, sub_self])

private lemma smul_inv_eq_of_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {σ : ℝ}
    (hσ : σ ≠ 0) {y b : E} (hy : σ • y = b) : y = σ⁻¹ • b := by
  rw [← hy, smul_smul, inv_mul_cancel₀ hσ, one_smul]

private lemma proximalOp_eq_of_isMinOn_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → EReal} {τ : ℝ≥0} (hτ : 0 < τ)
    (hbot : ∀ z : E, φ z ≠ ⊥) (hconv : Convex ℝ {q : E × ℝ | φ q.1 ≤ (q.2 : EReal)})
    (hne : ∃ z₀ : E, φ z₀ ≠ ⊤) {x p : E}
    (hmin : IsMinOn (fun u ↦ φ u + ((‖u - x‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) Set.univ p) :
    VariationalAnalysis.proximalOp φ τ x = p := by
  rw [isMinOn_univ_iff] at hmin
  have hres : p ∈ TauCeti.moreauYosidaResolvent φ τ x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro u
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x p,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x u, dist_comm x p, dist_comm x u,
      dist_eq_norm, dist_eq_norm]; exact hmin u
  exact VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton
    ((VariationalAnalysis.subsingleton_moreauYosidaResolvent hτ hbot hconv hne
      x).eq_singleton_of_mem hres)

private lemma proximalOp_charIndicator_eq_of_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) {τ : ℝ≥0}
    (hτ : 0 < τ) {x p : E}
    (hmin : IsMinOn (fun u ↦ VariationalAnalysis.charIndicator s u +
        ((‖u - x‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) Set.univ p) :
    VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator s) τ x = p := by
  obtain ⟨z₀, hz₀⟩ := hne
  refine proximalOp_eq_of_isMinOn_norm_sq hτ
    (fun z ↦ by
      by_cases hz : z ∈ s
      · rw [VariationalAnalysis.charIndicator_of_mem hz]; exact EReal.zero_ne_bot
      · rw [VariationalAnalysis.charIndicator_of_notMem hz]; simp)
    (fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_)
    ⟨z₀, by rw [VariationalAnalysis.charIndicator_of_mem hz₀]; exact EReal.coe_ne_top 0⟩ hmin
  change VariationalAnalysis.charIndicator s q₁.1 ≤ (q₁.2 : EReal) at hq₁
  change VariationalAnalysis.charIndicator s q₂.1 ≤ (q₂.2 : EReal) at hq₂
  have h1 : q₁.1 ∈ s ∧ 0 ≤ q₁.2 := by
    by_cases hm : q₁.1 ∈ s
    · rw [VariationalAnalysis.charIndicator_of_mem hm, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        at hq₁; exact ⟨hm, hq₁⟩
    · exfalso; rw [VariationalAnalysis.charIndicator_of_notMem hm, top_le_iff] at hq₁
      exact EReal.coe_ne_top _ hq₁
  have h2 : q₂.1 ∈ s ∧ 0 ≤ q₂.2 := by
    by_cases hm : q₂.1 ∈ s
    · rw [VariationalAnalysis.charIndicator_of_mem hm, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        at hq₂; exact ⟨hm, hq₂⟩
    · exfalso; rw [VariationalAnalysis.charIndicator_of_notMem hm, top_le_iff] at hq₂
      exact EReal.coe_ne_top _ hq₂
  have hm : (a • q₁ + b • q₂).1 ∈ s := hs h1.1 h2.1 ha hb hab
  have hr : 0 ≤ (a • q₁ + b • q₂).2 := add_nonneg (mul_nonneg ha h1.2) (mul_nonneg hb h2.2)
  change VariationalAnalysis.charIndicator s (a • q₁ + b • q₂).1 ≤ ((a • q₁ + b • q₂).2 : EReal)
  rw [VariationalAnalysis.charIndicator_of_mem hm, ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact hr

/-- Unique proximal minimizer characterization for $\phi_{\sigma y = b}(y') +
\frac{1}{2\tau}\|y' - y\|^2$ ($\sigma \neq 0$, $\tau > 0$). -/
theorem isMinOn_charIndicator_sigmaYEqB_quad_iff {σ : ℝ} (hσ : σ ≠ 0)
    (b y y' : EuclideanSpace ℝ (Fin m)) {τ : ℝ≥0} (_hτ : 0 < τ) :
    IsMinOn (fun u ↦ VariationalAnalysis.charIndicator {v | σ • v = b} u +
        ((‖u - y‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) Set.univ y' ↔
      y' = σ⁻¹ • b := by
  have hb_mem : σ⁻¹ • b ∈ {v : EuclideanSpace ℝ (Fin m) | σ • v = b} := by
    change σ • (σ⁻¹ • b) = b; rw [smul_smul, mul_inv_cancel₀ hσ, one_smul]
  rw [isMinOn_univ_iff]; constructor
  · intro hmin; have hle := hmin (σ⁻¹ • b)
    rw [VariationalAnalysis.charIndicator_of_mem hb_mem, zero_add] at hle
    by_cases hy' : σ • y' = b
    · exact smul_inv_eq_of_smul_eq hσ hy'
    · exfalso; rw [VariationalAnalysis.charIndicator_of_notMem hy',
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
  · rintro rfl u; rw [VariationalAnalysis.charIndicator_of_mem hb_mem, zero_add]
    by_cases hu : σ • u = b
    · rw [smul_inv_eq_of_smul_eq hσ hu, VariationalAnalysis.charIndicator_of_mem hb_mem, zero_add]
    · rw [VariationalAnalysis.charIndicator_of_notMem hu,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-- Closed-form proximal operator of the indicator of $\{\sigma y = b\}$ ($\sigma \neq 0$,
$\tau > 0$). -/
theorem proximalOp_charIndicator_sigmaYEqB {σ : ℝ} (hσ : σ ≠ 0)
    (b y : EuclideanSpace ℝ (Fin m)) {τ : ℝ≥0} (hτ : 0 < τ) :
    VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator {v | σ • v = b}) τ y =
      σ⁻¹ • b := by
  have hb_mem : σ⁻¹ • b ∈ {v : EuclideanSpace ℝ (Fin m) | σ • v = b} := by
    change σ • (σ⁻¹ • b) = b; rw [smul_smul, mul_inv_cancel₀ hσ, one_smul]
  have hs : Convex ℝ {v : EuclideanSpace ℝ (Fin m) | σ • v = b} := by
    intro v₁ hv₁ v₂ hv₂ a b' ha hb' hab'; change σ • (a • v₁ + b' • v₂) = b
    rw [smul_add, smul_smul, mul_comm σ a, ← smul_smul, hv₁,
      smul_smul, mul_comm σ b', ← smul_smul, hv₂, ← add_smul, hab', one_smul]
  exact proximalOp_charIndicator_eq_of_isMinOn hs ⟨σ⁻¹ • b, hb_mem⟩ hτ
    ((isMinOn_charIndicator_sigmaYEqB_quad_iff hσ b y (σ⁻¹ • b) hτ).mpr rfl)

/-- Unique proximal minimizer characterization for $F(x', y') +
\frac{\|x' - x\|^2 + \|y' - y\|^2}{2\tau}$ (`hf : IsClosedProperConvex f`, $\sigma \neq 0$,
$\tau > 0$). -/
theorem isMinOn_drsPotentialF_quad_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) {σ : ℝ} (hσ : σ ≠ 0) (b : EuclideanSpace ℝ (Fin m))
    (z z' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) {τ : ℝ≥0} (hτ : 0 < τ) :
    IsMinOn (fun u ↦ drsPotentialF f σ b u +
        (((‖u.1 - z.1‖ ^ 2 + ‖u.2 - z.2‖ ^ 2) / (2 * (τ : ℝ)) : ℝ) : EReal)) Set.univ z' ↔
      z' = (VariationalAnalysis.proximalOp f τ z.1, σ⁻¹ • b) := by
  have hb_mem : σ • (σ⁻¹ • b) = b := by rw [smul_smul, mul_inv_cancel₀ hσ, one_smul]
  set p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    (VariationalAnalysis.proximalOp f τ z.1, σ⁻¹ • b)
  have hp_mem : p.1 ∈ TauCeti.moreauYosidaResolvent f τ z.1 :=
    VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent hf.1 hf.2.1 hf.2.2 hτ z.1
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff] at hp_mem
  have hp_norm (u : EuclideanSpace ℝ (Fin n)) :
      f p.1 + ((‖p.1 - z.1‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
        f u + ((‖u - z.1‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    have hpu := hp_mem u
    rwa [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ z.1 p.1,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ z.1 u, dist_comm z.1 p.1, dist_comm z.1 u,
      dist_eq_norm, dist_eq_norm] at hpu
  have hp_val : drsPotentialF f σ b p +
      (((‖p.1 - z.1‖ ^ 2 + ‖p.2 - z.2‖ ^ 2) / (2 * (τ : ℝ)) : ℝ) : EReal) =
      (f p.1 + ((‖p.1 - z.1‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) +
        ((‖p.2 - z.2‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    rw [drsPotentialF_def, drsIndicatorSigmaYEqB_of_eq hb_mem, add_zero, add_div, EReal.coe_add,
      add_assoc]
  rw [isMinOn_univ_iff]; constructor
  · intro hmin; have hle := hmin p
    by_cases hz'2 : σ • z'.2 = b
    · have hz'2_eq : z'.2 = σ⁻¹ • b := smul_inv_eq_of_smul_eq hσ hz'2
      have hz'_val : drsPotentialF f σ b z' +
          (((‖z'.1 - z.1‖ ^ 2 + ‖z'.2 - z.2‖ ^ 2) / (2 * (τ : ℝ)) : ℝ) : EReal) =
          (f z'.1 + ((‖z'.1 - z.1‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) +
            ((‖p.2 - z.2‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
        rw [drsPotentialF_def, drsIndicatorSigmaYEqB_of_eq hz'2, add_zero, hz'2_eq, add_div,
          EReal.coe_add, add_assoc]
      rw [hz'_val, hp_val] at hle
      have hx_le : f z'.1 + ((‖z'.1 - z.1‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
          f p.1 + ((‖p.1 - z.1‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
        cases hfz' : f z'.1 <;> cases hfp : f p.1 <;>
          simp_all [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hz'1_mem : z'.1 ∈ TauCeti.moreauYosidaResolvent f τ z.1 := by
        rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro u
        rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ z.1 z'.1,
          TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ z.1 u, dist_comm z.1 z'.1, dist_comm z.1 u,
          dist_eq_norm, dist_eq_norm]; exact hx_le.trans (hp_norm u)
      exact Prod.ext
        ((VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent
          hf.1 hf.2.1 hf.2.2 hτ).mpr hz'1_mem) hz'2_eq
    · exfalso
      rw [drsPotentialF_def, drsIndicatorSigmaYEqB_of_ne hz'2,
        EReal.add_top_of_ne_bot (hf.1.ne_bot z'.1),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff, hp_val] at hle
      have h1 : f p.1 + ((‖p.1 - z.1‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≠ ⊤ :=
        EReal.add_ne_top (VariationalAnalysis.apply_proximalOp_ne_top hf.1 hf.2.1 hf.2.2 hτ z.1)
          (EReal.coe_ne_top _)
      exact EReal.add_ne_top h1 (EReal.coe_ne_top _) hle
  · rintro rfl u
    by_cases hu2 : σ • u.2 = b
    · have hu_val : drsPotentialF f σ b u +
          (((‖u.1 - z.1‖ ^ 2 + ‖u.2 - z.2‖ ^ 2) / (2 * (τ : ℝ)) : ℝ) : EReal) =
          (f u.1 + ((‖u.1 - z.1‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) +
            ((‖p.2 - z.2‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
        rw [drsPotentialF_def, drsIndicatorSigmaYEqB_of_eq hu2, add_zero,
          smul_inv_eq_of_smul_eq hσ hu2, add_div, EReal.coe_add, add_assoc]
      rw [hp_val, hu_val]; exact add_le_add (hp_norm u.1) le_rfl
    · rw [hp_val, drsPotentialF_def f σ b u, drsIndicatorSigmaYEqB_of_ne hu2,
        EReal.add_top_of_ne_bot (hf.1.ne_bot u.1),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-- Closed-form proximal operator of $F(x, y) = f(x) + \phi_{\sigma y = b}(y)$ on the $L^2$
product space `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`. -/
theorem proximalOp_drsPotentialF_prodL2 {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) {σ : ℝ} (hσ : σ ≠ 0) (b : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) {τ : ℝ≥0} (hτ : 0 < τ) :
    VariationalAnalysis.proximalOp
        (fun u : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
          drsPotentialF f σ b (WithLp.ofLp u)) τ (WithLp.toLp 2 z) =
      WithLp.toLp 2 (VariationalAnalysis.proximalOp f τ z.1, σ⁻¹ • b) := by
  have hb_mem : σ • (σ⁻¹ • b) = b := by rw [smul_smul, mul_inv_cancel₀ hσ, one_smul]
  obtain ⟨x₀, hx₀⟩ := hf.1.2
  have hne : ∃ u₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      drsPotentialF f σ b (WithLp.ofLp u₀) ≠ ⊤ :=
    ⟨WithLp.toLp 2 (x₀, σ⁻¹ • b), by
      rw [drsPotentialF_def, drsIndicatorSigmaYEqB_of_eq hb_mem, add_zero]; exact hx₀⟩
  have hbot : ∀ u : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      drsPotentialF f σ b (WithLp.ofLp u) ≠ ⊥ := by
    intro u; rw [drsPotentialF_def]
    by_cases hy : σ • (WithLp.ofLp u).2 = b
    · rw [drsIndicatorSigmaYEqB_of_eq hy, add_zero]; exact hf.1.ne_bot _
    · rw [drsIndicatorSigmaYEqB_of_ne hy, EReal.add_top_of_ne_bot (hf.1.ne_bot _)]; simp
  have hconv : Convex ℝ {q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × ℝ |
      drsPotentialF f σ b (WithLp.ofLp q.1) ≤ (q.2 : EReal)} := by
    intro q₁ hq₁ q₂ hq₂ a b' ha hb' hab'
    change drsPotentialF f σ b (WithLp.ofLp q₁.1) ≤ (q₁.2 : EReal) at hq₁
    change drsPotentialF f σ b (WithLp.ofLp q₂.1) ≤ (q₂.2 : EReal) at hq₂
    have h1 : ((WithLp.ofLp q₁.1).1, q₁.2) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ |
        f p.1 ≤ (p.2 : EReal)} ∧ σ • (WithLp.ofLp q₁.1).2 = b := by
      rw [drsPotentialF_def] at hq₁
      by_cases hy : σ • (WithLp.ofLp q₁.1).2 = b
      · rw [drsIndicatorSigmaYEqB_of_eq hy, add_zero] at hq₁; exact ⟨hq₁, hy⟩
      · exfalso; rw [drsIndicatorSigmaYEqB_of_ne hy, EReal.add_top_of_ne_bot (hf.1.ne_bot _),
          top_le_iff] at hq₁; exact EReal.coe_ne_top _ hq₁
    have h2 : ((WithLp.ofLp q₂.1).1, q₂.2) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ |
        f p.1 ≤ (p.2 : EReal)} ∧ σ • (WithLp.ofLp q₂.1).2 = b := by
      rw [drsPotentialF_def] at hq₂
      by_cases hy : σ • (WithLp.ofLp q₂.1).2 = b
      · rw [drsIndicatorSigmaYEqB_of_eq hy, add_zero] at hq₂; exact ⟨hq₂, hy⟩
      · exfalso; rw [drsIndicatorSigmaYEqB_of_ne hy, EReal.add_top_of_ne_bot (hf.1.ne_bot _),
          top_le_iff] at hq₂; exact EReal.coe_ne_top _ hq₂
    have hy_comb : σ • (WithLp.ofLp (a • q₁ + b' • q₂).1).2 = b := by
      change σ • (a • (WithLp.ofLp q₁.1).2 + b' • (WithLp.ofLp q₂.1).2) = b
      rw [smul_add, smul_smul, mul_comm σ a, ← smul_smul, h1.2,
        smul_smul, mul_comm σ b', ← smul_smul, h2.2, ← add_smul, hab', one_smul]
    have hf_comb : f (WithLp.ofLp (a • q₁ + b' • q₂).1).1 ≤ ((a • q₁ + b' • q₂).2 : EReal) :=
      hf.2.1 h1.1 h2.1 ha hb' hab'
    change drsPotentialF f σ b (WithLp.ofLp (a • q₁ + b' • q₂).1) ≤ ((a • q₁ + b' • q₂).2 : EReal)
    rw [drsPotentialF_def, drsIndicatorSigmaYEqB_of_eq hy_comb, add_zero]; exact hf_comb
  refine proximalOp_eq_of_isMinOn_norm_sq hτ hbot hconv hne ?_
  rw [isMinOn_univ_iff]; intro u
  have hmin := isMinOn_univ_iff.mp ((isMinOn_drsPotentialF_quad_iff hf hσ b z
    (VariationalAnalysis.proximalOp f τ z.1, σ⁻¹ • b) hτ).mpr rfl) (WithLp.ofLp u)
  convert hmin using 2 <;> simp only [WithLp.prod_norm_sq_eq_of_L2] <;> rfl

/-- Unique proximal minimizer characterization for $\varphi_{Ax = \sigma y}(z') +
\frac{\|x' - x\|^2 + \|y' - y\|^2}{2\tau}$ (`\eqref{dr5}`, `\eqref{dr11}`–`\eqref{dr12}`):
$z'$ minimizes iff $z' = \mathrm{drsProjAxEqSigmaY}\;A\;\sigma\;z$ ($\sigma > 0$, $\tau > 0$). -/
theorem isMinOn_drsIndicatorAxEqSigmaY_quad_iff (A : Matrix (Fin m) (Fin n) ℝ) {σ : ℝ}
    (hσ : 0 < σ) (z z' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) {τ : ℝ≥0}
    (hτ : 0 < τ) :
    IsMinOn (fun u ↦ drsIndicatorAxEqSigmaY A σ u +
        (((‖u.1 - z.1‖ ^ 2 + ‖u.2 - z.2‖ ^ 2) / (2 * (τ : ℝ)) : ℝ) : EReal)) Set.univ z' ↔
      z' = drsProjAxEqSigmaY A σ z := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set p := drsProjAxEqSigmaY A σ z
  have hp_mem : A.toEuclideanLin p.1 = σ • p.2 := drsProjAxEqSigmaY_mem A hσ.ne' z
  set w := (balmPrecondInv A 1 (σ ^ 2)).toEuclideanLin (A.toEuclideanLin z.1 - σ • z.2)
  have hp1_sub : p.1 - z.1 = -Aᵀ.toEuclideanLin w := by
    dsimp only [p]; rw [drsProjAxEqSigmaY_def]; dsimp only [w]; module
  have hp2_sub : p.2 - z.2 = σ • w := by
    dsimp only [p]; rw [drsProjAxEqSigmaY_def]; dsimp only [w]; module
  have horth (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      (hu : A.toEuclideanLin u.1 = σ • u.2) :
      ‖u.1 - z.1‖ ^ 2 + ‖u.2 - z.2‖ ^ 2 =
        ‖u.1 - p.1‖ ^ 2 + ‖u.2 - p.2‖ ^ 2 + ‖p.1 - z.1‖ ^ 2 + ‖p.2 - z.2‖ ^ 2 := by
    have hinner0 : ⟪u.1 - p.1, p.1 - z.1⟫_ℝ + ⟪u.2 - p.2, p.2 - z.2⟫_ℝ = 0 := by
      rw [hp1_sub, hp2_sub, inner_neg_right, real_inner_smul_right,
        Matrix.inner_toEuclideanLin_eq_inner_transpose, Matrix.transpose_transpose,
        ← real_inner_smul_left, map_sub, smul_sub, hu, hp_mem, neg_add_cancel]
    rw [show u.1 - z.1 = (u.1 - p.1) + (p.1 - z.1) by module,
      show u.2 - z.2 = (u.2 - p.2) + (p.2 - z.2) by module, norm_add_sq_real, norm_add_sq_real]
    linarith
  rw [isMinOn_univ_iff]; constructor
  · intro hmin; have hle := hmin p
    by_cases hz' : A.toEuclideanLin z'.1 = σ • z'.2
    · rw [drsIndicatorAxEqSigmaY_of_eq hz', zero_add, drsIndicatorAxEqSigmaY_of_eq hp_mem,
        zero_add, EReal.coe_le_coe_iff, horth z' hz'] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 2 * (τ : ℝ))
      rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at hmul
      have hsq1 : 0 ≤ ‖z'.1 - p.1‖ ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ ‖z'.2 - p.2‖ ^ 2 := sq_nonneg _
      exact Prod.ext
        (sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [sq_nonneg ‖z'.1 - p.1‖])))
        (sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [sq_nonneg ‖z'.2 - p.2‖])))
    · exfalso; rw [drsIndicatorAxEqSigmaY_of_ne hz', EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        drsIndicatorAxEqSigmaY_of_eq hp_mem, zero_add, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
  · rintro rfl u; rw [drsIndicatorAxEqSigmaY_of_eq hp_mem, zero_add]
    by_cases hu : A.toEuclideanLin u.1 = σ • u.2
    · rw [drsIndicatorAxEqSigmaY_of_eq hu, zero_add, EReal.coe_le_coe_iff, horth u hu]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsq1 : 0 ≤ ‖u.1 - p.1‖ ^ 2 := sq_nonneg _; have hsq2 : 0 ≤ ‖u.2 - p.2‖ ^ 2 := sq_nonneg _
      linarith
    · rw [drsIndicatorAxEqSigmaY_of_ne hu, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- Closed-form proximal operator of $\varphi_{Ax = \sigma y}$ on the $L^2$ product space
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))` ($\sigma > 0$, $\tau > 0$). -/
theorem proximalOp_drsIndicatorAxEqSigmaY_prodL2 (A : Matrix (Fin m) (Fin n) ℝ) {σ : ℝ}
    (hσ : 0 < σ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) {τ : ℝ≥0}
    (hτ : 0 < τ) :
    VariationalAnalysis.proximalOp
        (fun u : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
          drsIndicatorAxEqSigmaY A σ (WithLp.ofLp u)) τ (WithLp.toLp 2 z) =
      WithLp.toLp 2 (drsProjAxEqSigmaY A σ z) := by
  have hs : Convex ℝ {u : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) |
      A.toEuclideanLin (WithLp.ofLp u).1 = σ • (WithLp.ofLp u).2} := by
    intro u₁ hu₁ u₂ hu₂ a b' ha hb' hab'
    change A.toEuclideanLin (a • (WithLp.ofLp u₁).1 + b' • (WithLp.ofLp u₂).1) =
      σ • (a • (WithLp.ofLp u₁).2 + b' • (WithLp.ofLp u₂).2)
    rw [map_add, map_smul, map_smul, hu₁, hu₂]; module
  have hfun : (fun u : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      drsIndicatorAxEqSigmaY A σ (WithLp.ofLp u)) =
      VariationalAnalysis.charIndicator
        {u : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) |
          A.toEuclideanLin (WithLp.ofLp u).1 = σ • (WithLp.ofLp u).2} := by
    ext u; by_cases hu : A.toEuclideanLin (WithLp.ofLp u).1 = σ • (WithLp.ofLp u).2
    · rw [drsIndicatorAxEqSigmaY_of_eq hu, VariationalAnalysis.charIndicator_of_mem hu]
    · rw [drsIndicatorAxEqSigmaY_of_ne hu, VariationalAnalysis.charIndicator_of_notMem hu]
  rw [hfun]
  refine proximalOp_charIndicator_eq_of_isMinOn hs ⟨WithLp.toLp 2 0, by simp⟩ hτ ?_
  rw [isMinOn_univ_iff]; intro u
  have hmin := isMinOn_univ_iff.mp
    ((isMinOn_drsIndicatorAxEqSigmaY_quad_iff A hσ z (drsProjAxEqSigmaY A σ z) hτ).mpr rfl)
    (WithLp.ofLp u)
  rw [← hfun]
  convert hmin using 2 <;> simp only [WithLp.prod_norm_sq_eq_of_L2] <;> rfl

end DrsPotentialsAndProx

section DrsAlgorithmsAndEquivalences

variable {n m : ℕ}

/-- Lifted state space `(w, z) = ((xTilde, yTilde), (x, y))` for Douglas–Rachford splitting on
`\eqref{dr2}`. -/
abbrev DrsState (n m : ℕ) :=
  (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))

/-- Single Douglas–Rachford splitting step with $(\mathcal{A}, \mathcal{B}) =
(\partial \varphi_{Ax = \sigma y}, \partial F)$ for `\eqref{dr2}` (Theorem 1). -/
def drsStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s : DrsState n m) : DrsState n m :=
  let u := ((2 : ℝ) • s.2.1 - s.1.1, (2 : ℝ) • s.2.2 - s.1.2)
  let p := drsProjAxEqSigmaY A σ u
  let wNext := (p.1 + s.1.1 - s.2.1, p.2 + s.1.2 - s.2.2)
  (wNext, (VariationalAnalysis.proximalOp f (Real.toNNReal τ) wNext.1, σ⁻¹ • b))

/-- Definitional unfolding of `drsStep`. -/
theorem drsStep_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s : DrsState n m) :
    drsStep f A b σ τ s =
      let u := ((2 : ℝ) • s.2.1 - s.1.1, (2 : ℝ) • s.2.2 - s.1.2)
      let p := drsProjAxEqSigmaY A σ u
      let wNext := (p.1 + s.1.1 - s.2.1, p.2 + s.1.2 - s.2.2)
      (wNext, (VariationalAnalysis.proximalOp f (Real.toNNReal τ) wNext.1, σ⁻¹ • b)) := rfl

/-- Sequence $\{(w^k, z^k)\}_{k \ge 0}$ generated by `drsStep`. -/
def drsIter (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s₀ : DrsState n m) (k : ℕ) : DrsState n m :=
  (drsStep f A b σ τ)^[k] s₀

/-- Definitional unfolding of `drsIter`. -/
theorem drsIter_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s₀ : DrsState n m) (k : ℕ) :
    drsIter f A b σ τ s₀ k = (drsStep f A b σ τ)^[k] s₀ := rfl

@[simp, grind =]
theorem drsIter_zero (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s₀ : DrsState n m) :
    drsIter f A b σ τ s₀ 0 = s₀ := rfl

@[simp, grind =]
theorem drsIter_succ (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s₀ : DrsState n m) (k : ℕ) :
    drsIter f A b σ τ s₀ (k + 1) = drsStep f A b σ τ (drsIter f A b σ τ s₀ k) :=
  Function.iterate_succ_apply' (drsStep f A b σ τ) k s₀

/-- Explicit optimality-condition relation `\eqref{dr5}`–`\eqref{dr6}` characterizing a single
step of `drsStep`. -/
def IsDrsStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s sNext : DrsState n m) : Prop :=
  let H := balmPrecondInv A 1 (σ ^ 2)
  let u := A.toEuclideanLin ((2 : ℝ) • s.2.1 - s.1.1) - σ • ((2 : ℝ) • s.2.2 - s.1.2)
  sNext.1.1 = s.2.1 - Aᵀ.toEuclideanLin (H.toEuclideanLin u) ∧
    sNext.1.2 = s.2.2 + σ • (H.toEuclideanLin u) ∧
    τ⁻¹ • (sNext.1.1 - sNext.2.1) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f sNext.2.1 ∧
    σ • sNext.2.2 = b

/-- Definitional unfolding of `IsDrsStep`. -/
theorem isDrsStep_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s sNext : DrsState n m) :
    IsDrsStep f A b σ τ s sNext ↔
      let H := balmPrecondInv A 1 (σ ^ 2)
      let u := A.toEuclideanLin ((2 : ℝ) • s.2.1 - s.1.1) - σ • ((2 : ℝ) • s.2.2 - s.1.2)
      sNext.1.1 = s.2.1 - Aᵀ.toEuclideanLin (H.toEuclideanLin u) ∧
        sNext.1.2 = s.2.2 + σ • (H.toEuclideanLin u) ∧
        τ⁻¹ • (sNext.1.1 - sNext.2.1) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f sNext.2.1 ∧
        σ • sNext.2.2 = b := Iff.rfl

private lemma inv_eq_of_mul_eq_one {a b : ℝ} (ha : a ≠ 0) (hab : a * b = 1) : a⁻¹ = b := by
  rw [← mul_one a⁻¹, ← hab, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

private lemma eq_proximalOp_of_pos_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) {τ : ℝ} (hτ : 0 < τ) (x p : EuclideanSpace ℝ (Fin n)) :
    p = VariationalAnalysis.proximalOp f (Real.toNNReal τ) x ↔
      τ⁻¹ • (x - p) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f p := by
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hf.1 hf.2.1 hf.2.2
    (by simpa [Real.toNNReal_pos] using hτ), Real.coe_toNNReal τ hτ.le]

/-- Exact equivalence between `sNext = drsStep f A b σ τ s` and the optimality conditions
`IsDrsStep` (`0 < τ`, `σ ≠ 0`, closed proper convex `f`). -/
theorem drsStep_eq_iff {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {σ τ : ℝ} (hσ : σ ≠ 0)
    (hτ : 0 < τ) (s sNext : DrsState n m) :
    sNext = drsStep f A b σ τ s ↔ IsDrsStep f A b σ τ s sNext := by
  rw [drsStep_def, isDrsStep_def]; dsimp only; rw [drsProjAxEqSigmaY_def]; dsimp only
  set w := (balmPrecondInv A 1 (σ ^ 2)).toEuclideanLin
    (A.toEuclideanLin ((2 : ℝ) • s.2.1 - s.1.1) - σ • ((2 : ℝ) • s.2.2 - s.1.2))
  rw [show (2 : ℝ) • s.2.1 - s.1.1 - Aᵀ.toEuclideanLin w + s.1.1 - s.2.1 =
      s.2.1 - Aᵀ.toEuclideanLin w by module,
    show (2 : ℝ) • s.2.2 - s.1.2 + σ • w + s.1.2 - s.2.2 = s.2.2 + σ • w by module]
  refine ⟨fun hs ↦ ?_, fun ⟨hw1_eq, hw2_eq, hsub, hz2⟩ ↦ ?_⟩
  · have hw1_eq : sNext.1.1 = s.2.1 - Aᵀ.toEuclideanLin w := congrArg (fun q ↦ q.1.1) hs
    have hw2_eq : sNext.1.2 = s.2.2 + σ • w := congrArg (fun q ↦ q.1.2) hs
    have hz1_eq : sNext.2.1 = VariationalAnalysis.proximalOp f (Real.toNNReal τ) _ :=
      congrArg (fun q ↦ q.2.1) hs
    have hz2_eq : sNext.2.2 = σ⁻¹ • b := congrArg (fun q ↦ q.2.2) hs
    rw [← hw1_eq] at hz1_eq
    exact ⟨hw1_eq, hw2_eq, (eq_proximalOp_of_pos_iff hf hτ _ _).mp hz1_eq,
      by rw [hz2_eq, smul_smul, mul_inv_cancel₀ hσ, one_smul]⟩
  · exact Prod.ext (Prod.ext hw1_eq hw2_eq)
      (Prod.ext (by rw [← hw1_eq]; exact (eq_proximalOp_of_pos_iff hf hτ _ _).mpr hsub)
        (smul_inv_eq_of_smul_eq hσ hz2))

private lemma balmPrecondInv_cancel_sq (A : Matrix (Fin m) (Fin n) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (v : EuclideanSpace ℝ (Fin m)) :
    (balmPrecondInv A 1 (σ ^ 2)).toEuclideanLin
      (A.toEuclideanLin (Aᵀ.toEuclideanLin v) + (σ ^ 2) • v) = v := by
  have h0 := (balmPrecond_toEuclideanLin_eq_iff A zero_le_one (sq_pos_of_ne_zero hσ)
    ((balmPrecondInv A 1 (σ ^ 2)).toEuclideanLin v) v).mpr rfl
  rw [balmPrecond_toEuclideanLin_apply, one_smul] at h0
  exact ((balmPrecond_toEuclideanLin_eq_iff A zero_le_one (sq_pos_of_ne_zero hσ) _ _).mp
    (by rw [balmPrecond_toEuclideanLin_apply, one_smul])).symm

private lemma balmPrecondInv_scaled_eq (A : Matrix (Fin m) (Fin n) ℝ) {r δ σ τ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (_hτ : 0 < τ) (hσ : σ ≠ 0)
    (hτr : τ * r = 1) (hτσ : τ * σ ^ 2 = δ) :
    r • balmPrecondInv A 1 (σ ^ 2) = balmPrecondInv A r⁻¹ δ := by
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hpre : balmPrecond A r⁻¹ δ = τ • balmPrecond A 1 (σ ^ 2) := by
    rw [balmPrecond_def, balmPrecond_def, smul_add, smul_smul, mul_one,
      inv_eq_of_mul_eq_one hr.ne' (mul_comm r τ ▸ hτr), smul_smul, hτσ]
  have hmul : balmPrecond A r⁻¹ δ * (r • balmPrecondInv A 1 (σ ^ 2)) = 1 := by
    rw [hpre, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hτr, one_smul,
      balmPrecond_mul_inv A zero_le_one (sq_pos_of_ne_zero hσ)]
  rw [← one_mul (r • balmPrecondInv A 1 (σ ^ 2)), ← balmPrecondInv_mul A hr_inv.le hδ,
    Matrix.mul_assoc, hmul, Matrix.mul_one]

private lemma drsStep_x_sub_y_rel {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ τ : ℝ} (hσ : σ ≠ 0)
    {s₀ s₁ : DrsState n m} (hy₀ : σ • s₀.2.2 = b) (hs₁ : IsDrsStep f A b σ τ s₀ s₁) :
    s₁.1.1 = s₀.2.1 - σ⁻¹ • Aᵀ.toEuclideanLin (s₁.1.2 - σ⁻¹ • b) := by
  rcases hs₁ with ⟨hw1_x, hw1_y, _, _⟩
  set u₀ := (balmPrecondInv A 1 (σ ^ 2)).toEuclideanLin
    (A.toEuclideanLin ((2 : ℝ) • s₀.2.1 - s₀.1.1) - σ • ((2 : ℝ) • s₀.2.2 - s₀.1.2))
  have hdiff_y : s₁.1.2 - σ⁻¹ • b = σ • u₀ := by
    rw [hw1_y, smul_inv_eq_of_smul_eq hσ hy₀]; module
  rw [hw1_x, hdiff_y, map_smul, smul_smul, inv_mul_cancel₀ hσ, one_smul]

/-- **Theorem 1 (DRS $\Rightarrow$ Balanced ALM, Section 2.2)**:
For $\tau r = 1$ and $\tau \sigma^2 = \delta$ ($\sigma > 0$, $\tau > 0$), two consecutive steps
$s_0 \mapsto s_1 \mapsto s_2$ of `IsDrsStep` with $\sigma s_0.2.2 = b$ recover a full step
`IsBalmStep f A b r δ s₀.2.1 s₁.2.1 lam₀ lam₁` with
$\lambda^k = \frac{1}{\tau\sigma}(\widetilde{y}^{k+1} - \sigma^{-1} b)$
(`\eqref{dr5}`–`\eqref{dr7}`). -/
theorem drs_step_implies_balmStep {f : EuclideanSpace ℝ (Fin n) → EReal}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {σ τ r δ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hr : 0 < r) (hδ : 0 < δ)
    (hτr : τ * r = 1) (hτσ : τ * σ ^ 2 = δ)
    (s₀ s₁ s₂ : DrsState n m) (hy₀ : σ • s₀.2.2 = b)
    (hs₁ : IsDrsStep f A b σ τ s₀ s₁) (hs₂ : IsDrsStep f A b σ τ s₁ s₂) :
    let lam₀ := (τ * σ)⁻¹ • (s₁.1.2 - σ⁻¹ • b)
    let lam₁ := (τ * σ)⁻¹ • (s₂.1.2 - σ⁻¹ • b)
    IsBalmStep f A b r δ s₀.2.1 s₁.2.1 lam₀ lam₁ := by
  intro lam₀ lam₁
  have hr_eq : τ⁻¹ = r := inv_eq_of_mul_eq_one hτ.ne' hτr
  have hdr7 := drsStep_x_sub_y_rel hσ.ne' hy₀ hs₁
  have hx_cond : -(r • (s₁.2.1 - s₀.2.1) + Aᵀ.toEuclideanLin lam₀) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f s₁.2.1 := by
    have heq : τ⁻¹ • (s₁.1.1 - s₁.2.1) = -(r • (s₁.2.1 - s₀.2.1) + Aᵀ.toEuclideanLin lam₀) := by
      dsimp only [lam₀]
      rw [hdr7, map_smul, smul_sub, smul_sub, smul_smul,
        show τ⁻¹ * σ⁻¹ = (τ * σ)⁻¹ by rw [mul_inv], hr_eq]; module
    rw [← heq]; exact hs₁.2.2.1
  have hlam_diff : lam₁ - lam₀ =
      (balmPrecondInv A r⁻¹ δ).toEuclideanLin
        (A.toEuclideanLin ((2 : ℝ) • s₁.2.1 - s₀.2.1) - b) := by
    set H := balmPrecondInv A 1 (σ ^ 2)
    have hinner_u : A.toEuclideanLin ((2 : ℝ) • s₁.2.1 - s₁.1.1) -
        σ • ((2 : ℝ) • s₁.2.2 - s₁.1.2) =
        (A.toEuclideanLin ((2 : ℝ) • s₁.2.1 - s₀.2.1) - b) +
          σ⁻¹ • (A.toEuclideanLin (Aᵀ.toEuclideanLin (s₁.1.2 - σ⁻¹ • b)) +
            (σ ^ 2) • (s₁.1.2 - σ⁻¹ • b)) := by
      rw [hdr7, smul_inv_eq_of_smul_eq hσ.ne' hs₁.2.2.2, two_smul, two_smul]
      simp only [map_sub, map_add, map_smul, smul_sub, smul_add, smul_smul]
      rw [mul_inv_cancel₀ hσ.ne', one_smul,
        show σ⁻¹ * σ ^ 2 = σ by rw [sq, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul],
        show σ⁻¹ * (σ ^ 2 * σ⁻¹) = 1 by rw [sq]; field_simp [hσ.ne'], one_smul]; module
    have hy2_step : s₂.1.2 = s₁.1.2 +
        σ • H.toEuclideanLin (A.toEuclideanLin ((2 : ℝ) • s₁.2.1 - s₀.2.1) - b) := by
      rw [hs₂.2.1, hinner_u, smul_inv_eq_of_smul_eq hσ.ne' hs₁.2.2.2, map_add, map_smul,
        smul_add, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul,
        balmPrecondInv_cancel_sq A hσ.ne']; module
    dsimp only [lam₁, lam₀]
    rw [hy2_step, ← balmPrecondInv_scaled_eq A hr hδ hτ hσ.ne' hτr hτσ,
      show (r • H).toEuclideanLin (A.toEuclideanLin ((2 : ℝ) • s₁.2.1 - s₀.2.1) - b) =
        r • H.toEuclideanLin (A.toEuclideanLin ((2 : ℝ) • s₁.2.1 - s₀.2.1) - b) by
          simp [Matrix.toEuclideanLin],
      ← show (τ * σ)⁻¹ * σ = r by rw [mul_inv, inv_mul_cancel_right₀ hσ.ne', hr_eq],
      smul_sub, smul_sub, smul_add, smul_smul]; module
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  exact ⟨hx_cond, sub_eq_zero.mpr ((balmPrecond_toEuclideanLin_eq_iff A hr_inv.le hδ (lam₁ - lam₀)
    (A.toEuclideanLin ((2 : ℝ) • s₁.2.1 - s₀.2.1) - b)).mpr hlam_diff)⟩

/-- Trajectory correspondence for Theorem 1: when $\sigma y^0 = b$ (or from $k = 1$ onward for
arbitrary $y^0$), the iterates of `drsStep` project onto `balmIter`. -/
theorem drsIter_implies_balmIter {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ τ r δ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hr : 0 < r)
    (hδ : 0 < δ) (hτr : τ * r = 1) (hτσ : τ * σ ^ 2 = δ)
    (s₀ : DrsState n m) (hy₀ : σ • s₀.2.2 = b) (k : ℕ) :
    let s := drsIter f A b σ τ s₀ k
    let sNext := drsIter f A b σ τ s₀ (k + 1)
    let lam₀ := (τ * σ)⁻¹ • ((drsIter f A b σ τ s₀ 1).1.2 - σ⁻¹ • b)
    balmIter f A b r δ s₀.2.1 lam₀ k = (s.2.1, (τ * σ)⁻¹ • (sNext.1.2 - σ⁻¹ • b)) := by
  dsimp only
  have hy_all : ∀ j, σ • (drsIter f A b σ τ s₀ j).2.2 = b := by
    intro j; cases j with
    | zero => exact hy₀
    | succ j =>
      rw [drsIter_succ, drsStep_def]; dsimp only
      rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  induction k with
  | zero => simp [drsIter_zero, balmIter_zero]
  | succ k ih =>
    rw [balmIter_succ, ih, eq_comm, balmStep_eq_iff hf A b hr hδ]
    exact drs_step_implies_balmStep A b hσ hτ hr hδ hτr hτσ _ _ _ (hy_all k)
      ((drsStep_eq_iff hf A b hσ.ne' hτ _ _).mp (drsIter_succ f A b σ τ s₀ k))
      ((drsStep_eq_iff hf A b hσ.ne' hτ _ _).mp (drsIter_succ f A b σ τ s₀ (k + 1)))

/-- **Converse of Theorem 1 (Balanced ALM $\Rightarrow$ DRS)**:
Every Balanced ALM step `IsBalmStep f A b r δ x₀ x₁ lam₀ lam₁` lifts to two consecutive steps
$s_0 \mapsto s_1 \mapsto s_2$ of `IsDrsStep` with $\sigma s_0.2.2 = b$ and
$\lambda^k = \frac{1}{\tau\sigma}(\widetilde{y}^{k+1} - \sigma^{-1} b)$ for $k \in \{0, 1\}$. -/
theorem balmStep_lifts_to_drs_step {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ τ r δ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hr : 0 < r)
    (hδ : 0 < δ) (hτr : τ * r = 1) (hτσ : τ * σ ^ 2 = δ)
    (x₀ x₁ x₂ : EuclideanSpace ℝ (Fin n)) (lam₀ lam₁ : EuclideanSpace ℝ (Fin m))
    (hstep0 : IsBalmStep f A b r δ x₀ x₁ lam₀ lam₁) (hx2 : x₂ = balmStepX f A r x₁ lam₁) :
    ∃ s₀ s₁ s₂ : DrsState n m,
      s₀.2.1 = x₀ ∧ s₁.2.1 = x₁ ∧ s₂.2.1 = x₂ ∧ σ • s₀.2.2 = b ∧
        lam₀ = (τ * σ)⁻¹ • (s₁.1.2 - σ⁻¹ • b) ∧ lam₁ = (τ * σ)⁻¹ • (s₂.1.2 - σ⁻¹ • b) ∧
        IsDrsStep f A b σ τ s₀ s₁ ∧ IsDrsStep f A b σ τ s₁ s₂ := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ.ne'
  have hr_eq : τ⁻¹ = r := inv_eq_of_mul_eq_one hτ.ne' hτr
  set s₀ : DrsState n m :=
    ((x₀ - τ • Aᵀ.toEuclideanLin lam₀, σ⁻¹ • b + (τ * σ) • lam₀ - σ⁻¹ • (A.toEuclideanLin x₀ - b)),
      (x₀, σ⁻¹ • b))
  set s₁ := drsStep f A b σ τ s₀; set s₂ := drsStep f A b σ τ s₁
  have hs1 : IsDrsStep f A b σ τ s₀ s₁ := (drsStep_eq_iff hf A b hσ.ne' hτ s₀ s₁).mp rfl
  have hs2 : IsDrsStep f A b σ τ s₁ s₂ := (drsStep_eq_iff hf A b hσ.ne' hτ s₁ s₂).mp rfl
  set H := balmPrecondInv A 1 (σ ^ 2)
  have hH_cancel : H.toEuclideanLin (τ • (A.toEuclideanLin (Aᵀ.toEuclideanLin lam₀) +
      (σ ^ 2) • lam₀)) = τ • lam₀ := by
    refine ((balmPrecond_toEuclideanLin_eq_iff A zero_le_one hσ2 _ _).mp ?_).symm
    rw [balmPrecond_toEuclideanLin_apply, one_smul, map_smul, smul_add, smul_smul,
      mul_comm (σ ^ 2) τ, map_smul, mul_smul]
  have hu0 : A.toEuclideanLin ((2 : ℝ) • s₀.2.1 - s₀.1.1) -
      σ • ((2 : ℝ) • s₀.2.2 - s₀.1.2) =
      τ • (A.toEuclideanLin (Aᵀ.toEuclideanLin lam₀) + (σ ^ 2) • lam₀) := by
    dsimp only [s₀]; rw [two_smul, two_smul]
    simp only [map_sub, map_add, map_smul, smul_sub, smul_add, smul_smul]
    rw [mul_inv_cancel₀ hσ.ne', one_smul, show σ * (τ * σ) = τ * σ ^ 2 by ring]; module
  have hw1_y : s₁.1.2 = σ⁻¹ • b + (τ * σ) • lam₀ := by
    rcases hs1 with ⟨_, hw1y, _, _⟩; dsimp only [s₀] at hw1y ⊢
    rw [hw1y, hu0, hH_cancel, smul_smul, mul_comm σ τ]
  have hw1_x : s₁.1.1 = x₀ - τ • Aᵀ.toEuclideanLin lam₀ := by
    rcases hs1 with ⟨hw1x, _, _, _⟩; dsimp only [s₀] at hw1x ⊢
    rw [hw1x, hu0, hH_cancel, map_smul]
  have hlam0_eq : lam₀ = (τ * σ)⁻¹ • (s₁.1.2 - σ⁻¹ • b) := by
    rw [hw1_y, show σ⁻¹ • b + (τ * σ) • lam₀ - σ⁻¹ • b = (τ * σ) • lam₀ by module,
      smul_smul, inv_mul_cancel₀ (mul_ne_zero hτ.ne' hσ.ne'), one_smul]
  have hs1_x : s₁.2.1 = x₁ := by
    have h1 := (eq_proximalOp_of_pos_iff hf hτ s₁.1.1 s₁.2.1).mpr hs1.2.2.1
    have h2 := (eq_proximalOp_of_pos_iff hf hτ s₁.1.1 x₁).mpr (by
      rw [show τ⁻¹ • (s₁.1.1 - x₁) = -(r • (x₁ - x₀) + Aᵀ.toEuclideanLin lam₀) by
        rw [hw1_x, hr_eq, smul_sub, smul_sub, smul_smul, mul_comm r τ, hτr, one_smul]; module]
      exact hstep0.1)
    exact h1.trans h2.symm
  have hy0 : σ • s₀.2.2 = b := by dsimp only [s₀]; rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have hbalm' := drs_step_implies_balmStep A b hσ hτ hr hδ hτr hτσ s₀ s₁ s₂ hy0 hs1 hs2
  dsimp only at hbalm'; rw [hs1_x, ← hlam0_eq] at hbalm'
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hlam1_eq : lam₁ = (τ * σ)⁻¹ • (s₂.1.2 - σ⁻¹ • b) :=
    sub_left_inj.mp (((balmPrecond_toEuclideanLin_eq_iff A hr_inv.le hδ (lam₁ - lam₀)
      (A.toEuclideanLin ((2 : ℝ) • x₁ - x₀) - b)).mp (sub_eq_zero.mp hstep0.2)).trans
      ((balmPrecond_toEuclideanLin_eq_iff A hr_inv.le hδ ((τ * σ)⁻¹ • (s₂.1.2 - σ⁻¹ • b) - lam₀)
        (A.toEuclideanLin ((2 : ℝ) • x₁ - x₀) - b)).mp (sub_eq_zero.mp hbalm'.2)).symm)
  have hs2_x : s₂.2.1 = x₂ := by
    have hdr7_2 := drsStep_x_sub_y_rel hσ.ne' hs1.2.2.2 hs2
    have h1 := (eq_proximalOp_of_pos_iff hf hτ s₂.1.1 s₂.2.1).mpr hs2.2.2.1
    have h2 := (eq_proximalOp_of_pos_iff hf hτ s₂.1.1 x₂).mpr (by
      have heq : τ⁻¹ • (s₂.1.1 - x₂) = -(r • (x₂ - x₁) + Aᵀ.toEuclideanLin lam₁) := by
        rw [hdr7_2, hs1_x, hlam1_eq, map_smul, smul_sub, smul_sub, smul_smul,
          show τ⁻¹ * σ⁻¹ = (τ * σ)⁻¹ by rw [mul_inv], hr_eq]; module
      rw [heq]; exact (eq_balmStepX_iff hf A hr x₁ x₂ lam₁).mp hx2)
    exact h1.trans h2.symm
  exact ⟨s₀, s₁, s₂, rfl, hs1_x, hs2_x, hy0, hlam0_eq, hlam1_eq, hs1, hs2⟩

/-- Global trajectory lift for Theorem 1: every Balanced ALM sequence `balmIter f A b r δ x₀ lam₀`
arises as the projection of a `drsIter` trajectory starting from $\sigma y^0 = b$. -/
theorem balmIter_lifts_to_drsIter {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ τ r δ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hr : 0 < r)
    (hδ : 0 < δ) (hτr : τ * r = 1) (hτσ : τ * σ ^ 2 = δ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ s₀ : DrsState n m, σ • s₀.2.2 = b ∧
      ∀ k : ℕ,
        let s := drsIter f A b σ τ s₀ k
        let sNext := drsIter f A b σ τ s₀ (k + 1)
        balmIter f A b r δ x₀ lam₀ k = (s.2.1, (τ * σ)⁻¹ • (sNext.1.2 - σ⁻¹ • b)) := by
  let p₁ := balmStep f A b r δ (x₀, lam₀)
  obtain ⟨s₀, s₁, _, hs0_x, _, _, hy0, hlam0_eq, _, hs1, _⟩ :=
    balmStep_lifts_to_drs_step hf A b hσ hτ hr hδ hτr hτσ x₀ p₁.1
      (balmStepX f A r p₁.1 p₁.2) lam₀ p₁.2
      ((balmStep_eq_iff hf A b hr hδ x₀ p₁.1 lam₀ p₁.2).mp rfl) rfl
  refine ⟨s₀, hy0, fun k ↦ ?_⟩
  have htraj := drsIter_implies_balmIter hf A b hσ hτ hr hδ hτr hτσ s₀ hy0 k
  dsimp only at htraj ⊢
  rwa [hs0_x, drsIter_succ, drsIter_zero, ((drsStep_eq_iff hf A b hσ.ne' hτ s₀ s₁).mpr hs1).symm,
    ← hlam0_eq] at htraj

/-- Single reversed-order Douglas–Rachford splitting step with $(\mathcal{A}, \mathcal{B}) =
(\partial F, \partial \varphi_{Ax = \sigma y})$ for `\eqref{dr2}` (Theorem 2). -/
def drsReversedStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s : DrsState n m) : DrsState n m :=
  let u := ((2 : ℝ) • s.2.1 - s.1.1, (2 : ℝ) • s.2.2 - s.1.2)
  let wNext := (VariationalAnalysis.proximalOp f (Real.toNNReal τ) u.1 + s.1.1 - s.2.1,
    σ⁻¹ • b + s.1.2 - s.2.2)
  (wNext, drsProjAxEqSigmaY A σ wNext)

/-- Definitional unfolding of `drsReversedStep`. -/
theorem drsReversedStep_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s : DrsState n m) :
    drsReversedStep f A b σ τ s =
      let u := ((2 : ℝ) • s.2.1 - s.1.1, (2 : ℝ) • s.2.2 - s.1.2)
      let wNext := (VariationalAnalysis.proximalOp f (Real.toNNReal τ) u.1 + s.1.1 - s.2.1,
        σ⁻¹ • b + s.1.2 - s.2.2)
      (wNext, drsProjAxEqSigmaY A σ wNext) := rfl

/-- Sequence $\{(w^k, z^k)\}_{k \ge 0}$ generated by `drsReversedStep`. -/
def drsReversedIter (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s₀ : DrsState n m) (k : ℕ) : DrsState n m :=
  (drsReversedStep f A b σ τ)^[k] s₀

/-- Definitional unfolding of `drsReversedIter`. -/
theorem drsReversedIter_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s₀ : DrsState n m) (k : ℕ) :
    drsReversedIter f A b σ τ s₀ k = (drsReversedStep f A b σ τ)^[k] s₀ := rfl

@[simp, grind =]
theorem drsReversedIter_zero (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s₀ : DrsState n m) :
    drsReversedIter f A b σ τ s₀ 0 = s₀ := rfl

@[simp, grind =]
theorem drsReversedIter_succ (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s₀ : DrsState n m) (k : ℕ) :
    drsReversedIter f A b σ τ s₀ (k + 1) =
      drsReversedStep f A b σ τ (drsReversedIter f A b σ τ s₀ k) :=
  Function.iterate_succ_apply' (drsReversedStep f A b σ τ) k s₀

/-- Explicit optimality-condition relation `\eqref{dr9}`–`\eqref{dr12}` characterizing a single
step of `drsReversedStep` with $\widehat{x}^{k+1} = \widetilde{x}^{k+1} - \widetilde{x}^k + x^k$. -/
def IsDrsReversedStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s sNext : DrsState n m) : Prop :=
  let xHat := sNext.1.1 - s.1.1 + s.2.1
  let H := balmPrecondInv A 1 (σ ^ 2)
  let v := A.toEuclideanLin sNext.1.1 - σ • sNext.1.2
  τ⁻¹ • ((2 : ℝ) • s.2.1 - s.1.1 - xHat) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xHat ∧
    σ • (sNext.1.2 - s.1.2 + s.2.2) = b ∧
    sNext.2.1 = sNext.1.1 - Aᵀ.toEuclideanLin (H.toEuclideanLin v) ∧
    sNext.2.2 = sNext.1.2 + σ • (H.toEuclideanLin v)

/-- Definitional unfolding of `IsDrsReversedStep`. -/
theorem isDrsReversedStep_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (σ τ : ℝ) (s sNext : DrsState n m) :
    IsDrsReversedStep f A b σ τ s sNext ↔
      let xHat := sNext.1.1 - s.1.1 + s.2.1
      let H := balmPrecondInv A 1 (σ ^ 2)
      let v := A.toEuclideanLin sNext.1.1 - σ • sNext.1.2
      τ⁻¹ • ((2 : ℝ) • s.2.1 - s.1.1 - xHat) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xHat ∧
        σ • (sNext.1.2 - s.1.2 + s.2.2) = b ∧
        sNext.2.1 = sNext.1.1 - Aᵀ.toEuclideanLin (H.toEuclideanLin v) ∧
        sNext.2.2 = sNext.1.2 + σ • (H.toEuclideanLin v) := Iff.rfl

/-- Exact equivalence between `sNext = drsReversedStep f A b σ τ s` and the optimality conditions
`IsDrsReversedStep` (`0 < τ`, `σ ≠ 0`, closed proper convex `f`). -/
theorem drsReversedStep_eq_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {σ τ : ℝ} (hσ : σ ≠ 0) (hτ : 0 < τ) (s sNext : DrsState n m) :
    sNext = drsReversedStep f A b σ τ s ↔ IsDrsReversedStep f A b σ τ s sNext := by
  rw [drsReversedStep_def, isDrsReversedStep_def]; dsimp only
  rw [drsProjAxEqSigmaY_def]; dsimp only
  refine ⟨fun hs ↦ ?_, fun ⟨hsub, hy_eq, hz1_eq, hz2_eq⟩ ↦ ?_⟩
  · have hw1_eq : sNext.1.1 = VariationalAnalysis.proximalOp f (Real.toNNReal τ)
        ((2 : ℝ) • s.2.1 - s.1.1) + s.1.1 - s.2.1 := congrArg (fun q ↦ q.1.1) hs
    have hw2_eq : sNext.1.2 = σ⁻¹ • b + s.1.2 - s.2.2 := congrArg (fun q ↦ q.1.2) hs
    have hz1_eq : sNext.2.1 = _ := congrArg (fun q ↦ q.2.1) hs
    have hz2_eq : sNext.2.2 = _ := congrArg (fun q ↦ q.2.2) hs
    rw [← hw1_eq, ← hw2_eq] at hz1_eq hz2_eq
    refine ⟨?_, ?_, hz1_eq, hz2_eq⟩
    · rw [show sNext.1.1 - s.1.1 + s.2.1 =
        VariationalAnalysis.proximalOp f (Real.toNNReal τ) ((2 : ℝ) • s.2.1 - s.1.1) by
          rw [hw1_eq]; module]
      exact (eq_proximalOp_of_pos_iff hf hτ _ _).mp rfl
    · rw [show sNext.1.2 - s.1.2 + s.2.2 = σ⁻¹ • b by rw [hw2_eq]; module,
        smul_smul, mul_inv_cancel₀ hσ, one_smul]
  · have hxHat := (eq_proximalOp_of_pos_iff hf hτ _ _).mpr hsub
    have hw1_eq : sNext.1.1 = VariationalAnalysis.proximalOp f (Real.toNNReal τ)
        ((2 : ℝ) • s.2.1 - s.1.1) + s.1.1 - s.2.1 := by rw [← hxHat]; module
    have hw2_eq : sNext.1.2 = σ⁻¹ • b + s.1.2 - s.2.2 := by
      rw [← smul_inv_eq_of_smul_eq hσ hy_eq]; module
    exact Prod.ext (Prod.ext hw1_eq hw2_eq)
      (Prod.ext (by rw [← hw1_eq, ← hw2_eq]; exact hz1_eq)
        (by rw [← hw1_eq, ← hw2_eq]; exact hz2_eq))

private lemma drsReversedStep_hdr14 {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ τ : ℝ} (hσ : σ ≠ 0)
    {s₀ s₁ : DrsState n m} (hz₀ : s₀.2 = drsProjAxEqSigmaY A σ s₀.1)
    (hs₁ : IsDrsReversedStep f A b σ τ s₀ s₁) :
    Aᵀ.toEuclideanLin s₁.1.2 + σ • (s₁.1.1 - (s₁.1.1 - s₀.1.1 + s₀.2.1)) =
      σ⁻¹ • Aᵀ.toEuclideanLin b := by
  have hz0x : s₀.2.1 = (drsProjAxEqSigmaY A σ s₀.1).1 := congrArg Prod.fst hz₀
  have hz0y : s₀.2.2 = (drsProjAxEqSigmaY A σ s₀.1).2 := congrArg Prod.snd hz₀
  rw [drsProjAxEqSigmaY_def] at hz0x hz0y; dsimp only at hz0x hz0y
  set v₀ := (balmPrecondInv A 1 (σ ^ 2)).toEuclideanLin (A.toEuclideanLin s₀.1.1 - σ • s₀.1.2)
  have hdr13_0 : s₀.2.1 = -σ⁻¹ • Aᵀ.toEuclideanLin (s₀.2.2 - s₀.1.2) + s₀.1.1 := by
    rw [hz0x, show s₀.2.2 - s₀.1.2 = σ • v₀ by rw [hz0y]; module,
      map_smul, neg_smul, smul_smul, inv_mul_cancel₀ hσ, one_smul]; module
  rw [show s₁.1.1 - (s₁.1.1 - s₀.1.1 + s₀.2.1) = s₀.1.1 - s₀.2.1 by module, hdr13_0,
    show s₀.1.1 - (-σ⁻¹ • Aᵀ.toEuclideanLin (s₀.2.2 - s₀.1.2) + s₀.1.1) =
      σ⁻¹ • Aᵀ.toEuclideanLin (s₀.2.2 - s₀.1.2) by module,
    smul_smul, mul_inv_cancel₀ hσ, one_smul, ← map_add,
    show s₁.1.2 + (s₀.2.2 - s₀.1.2) = s₁.1.2 - s₀.1.2 + s₀.2.2 by module,
    smul_inv_eq_of_smul_eq hσ hs₁.2.1, map_smul]

/-- **Theorem 2 (Reversed DRS $\Rightarrow$ Dual-Primal Balanced ALM, Section 2.2)**:
For $\tau r = 1$ and $\tau \sigma^2 = \delta$ ($\sigma > 0$, $\tau > 0$), two consecutive steps
$s_0 \mapsto s_1 \mapsto s_2$ of `IsDrsReversedStep` initialized with
$s_0.2 = \mathrm{drsProjAxEqSigmaY}\;A\;\sigma\;s_0.1$ recover `IsDpBalmStep` with
$\widehat{x}^{k+1} = \widetilde{x}^{k+1} - \widetilde{x}^k + x^k$ and
$\lambda^k = -\frac{1}{\tau\sigma}(\widetilde{y}^{k+1} - \sigma^{-1} b)$
(`\eqref{dr9}`–`\eqref{dr16}`). -/
theorem drs_reversed_step_implies_dpBalmStep {f : EuclideanSpace ℝ (Fin n) → EReal}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {σ τ r δ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hr : 0 < r) (hδ : 0 < δ)
    (hτr : τ * r = 1) (_hτσ : τ * σ ^ 2 = δ)
    (s₀ s₁ s₂ : DrsState n m) (hz₀ : s₀.2 = drsProjAxEqSigmaY A σ s₀.1)
    (hs₁ : IsDrsReversedStep f A b σ τ s₀ s₁) (hs₂ : IsDrsReversedStep f A b σ τ s₁ s₂) :
    let xHat₁ := s₁.1.1 - s₀.1.1 + s₀.2.1
    let xHat₂ := s₂.1.1 - s₁.1.1 + s₁.2.1
    let lamNeg1 := -((τ * σ)⁻¹ • (s₁.1.2 - σ⁻¹ • b))
    let lam₀ := -((τ * σ)⁻¹ • (s₂.1.2 - σ⁻¹ • b))
    let lam₁ := lam₀ + (balmPrecondInv A r⁻¹ δ).toEuclideanLin (A.toEuclideanLin xHat₂ - b)
    IsDpBalmStep f A b r δ xHat₁ xHat₂ lamNeg1 lam₀ lam₁ := by
  intro xHat₁ xHat₂ lamNeg1 lam₀ lam₁
  have hr_eq : τ⁻¹ = r := inv_eq_of_mul_eq_one hτ.ne' hτr
  have hσ_sq_inv : σ⁻¹ * σ⁻¹ = (σ ^ 2)⁻¹ := by rw [sq, mul_inv]
  have hdr13_1 : s₁.2.1 = -σ⁻¹ • Aᵀ.toEuclideanLin (s₁.2.2 - s₁.1.2) + s₁.1.1 := by
    set v₁ := (balmPrecondInv A 1 (σ ^ 2)).toEuclideanLin (A.toEuclideanLin s₁.1.1 - σ • s₁.1.2)
    rw [hs₁.2.2.1, show s₁.2.2 - s₁.1.2 = σ • v₁ by rw [hs₁.2.2.2]; module,
      map_smul, neg_smul, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]; module
  have hdr14_0 := drsReversedStep_hdr14 hσ.ne' hz₀ hs₁
  have hdr16 : -(2 : ℝ) • s₁.2.1 + s₁.1.1 =
      Aᵀ.toEuclideanLin (-((2 : ℝ) * σ⁻¹) • s₂.1.2 + σ⁻¹ • s₁.1.2 + (σ ^ 2)⁻¹ • b) - xHat₁ := by
    have hstep2 : -s₁.1.1 = σ⁻¹ • Aᵀ.toEuclideanLin s₁.1.2 - xHat₁ -
        (σ ^ 2)⁻¹ • Aᵀ.toEuclideanLin b := by
      have hdiff : s₁.1.1 - xHat₁ =
          (σ ^ 2)⁻¹ • Aᵀ.toEuclideanLin b - σ⁻¹ • Aᵀ.toEuclideanLin s₁.1.2 := by
        rw [show s₁.1.1 - xHat₁ = σ⁻¹ • (σ • (s₁.1.1 - xHat₁)) by
            rw [smul_smul, inv_mul_cancel₀ hσ.ne', one_smul],
          show σ • (s₁.1.1 - xHat₁) = σ⁻¹ • Aᵀ.toEuclideanLin b - Aᵀ.toEuclideanLin s₁.1.2 by
            rw [← hdr14_0]; module,
          smul_sub, smul_smul, hσ_sq_inv]
      rw [show -s₁.1.1 = -(s₁.1.1 - xHat₁) - xHat₁ by module, hdiff]; module
    have hy12 : s₁.2.2 - s₁.1.2 = σ⁻¹ • b - s₂.1.2 := by
      rw [← smul_inv_eq_of_smul_eq hσ.ne' hs₂.2.1]; module
    rw [hdr13_1,
      show -(2 : ℝ) • (-σ⁻¹ • Aᵀ.toEuclideanLin (s₁.2.2 - s₁.1.2) + s₁.1.1) + s₁.1.1 =
        ((2 : ℝ) * σ⁻¹) • Aᵀ.toEuclideanLin (s₁.2.2 - s₁.1.2) + (-s₁.1.1) by module,
      hy12, hstep2, map_add, map_add, map_sub, map_smul, map_smul, map_smul, map_smul]; module
  have hmult_comb : -((2 : ℝ) * σ⁻¹) • s₂.1.2 + σ⁻¹ • s₁.1.2 + (σ ^ 2)⁻¹ • b =
      τ • ((2 : ℝ) • lam₀ - lamNeg1) := by
    dsimp only [lam₀, lamNeg1]
    have ht1 : τ • ((2 : ℝ) • ((τ * σ)⁻¹ • (s₂.1.2 - σ⁻¹ • b))) =
        ((2 : ℝ) * σ⁻¹) • (s₂.1.2 - σ⁻¹ • b) := by
      rw [smul_comm τ (2 : ℝ), mul_smul]; congr 1
      rw [smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    have ht2 : τ • ((τ * σ)⁻¹ • (s₁.1.2 - σ⁻¹ • b)) = σ⁻¹ • (s₁.1.2 - σ⁻¹ • b) := by
      rw [smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    rw [smul_sub, smul_neg, smul_neg, smul_neg, ht1, ht2, smul_sub, smul_sub, smul_smul,
      mul_assoc, hσ_sq_inv]; module
  have hx_cond : -(r • (xHat₂ - xHat₁) + Aᵀ.toEuclideanLin ((2 : ℝ) • lam₀ - lamNeg1)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xHat₂ := by
    have heq : τ⁻¹ • ((2 : ℝ) • s₁.2.1 - s₁.1.1 - xHat₂) =
        -(r • (xHat₂ - xHat₁) + Aᵀ.toEuclideanLin ((2 : ℝ) • lam₀ - lamNeg1)) := by
      rw [show (2 : ℝ) • s₁.2.1 - s₁.1.1 = -(-(2 : ℝ) • s₁.2.1 + s₁.1.1) by module,
        hdr16, hmult_comb, map_smul, hr_eq, smul_sub, smul_sub, smul_neg, smul_sub,
        smul_smul, mul_comm r τ, hτr, one_smul]; module
    rw [← heq]; exact hs₂.1
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  exact ⟨hx_cond, (balmPrecond_toEuclideanLin_eq_iff A hr_inv.le hδ (lam₁ - lam₀)
    (A.toEuclideanLin xHat₂ - b)).mpr (by dsimp only [lam₁]; module)⟩

private lemma drsReversedStep_lam_update {f : EuclideanSpace ℝ (Fin n) → EReal}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {σ τ r δ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hr : 0 < r) (hδ : 0 < δ)
    (hτr : τ * r = 1) (hτσ : τ * σ ^ 2 = δ)
    (s_a s_b s_c : DrsState n m) (hz_a : s_a.2 = drsProjAxEqSigmaY A σ s_a.1)
    (hs2 : IsDrsReversedStep f A b σ τ s_a s_b) (hs3 : IsDrsReversedStep f A b σ τ s_b s_c) :
    let xHat := s_b.1.1 - s_a.1.1 + s_a.2.1
    let lam₀ := -((τ * σ)⁻¹ • (s_b.1.2 - σ⁻¹ • b))
    let lam₁ := -((τ * σ)⁻¹ • (s_c.1.2 - σ⁻¹ • b))
    lam₁ = dpBalmStepLam A b r δ xHat lam₀ := by
  intro xHat lam₀ lam₁
  have hr_eq : τ⁻¹ = r := inv_eq_of_mul_eq_one hτ.ne' hτr
  have hσ_sq_inv : σ⁻¹ * σ⁻¹ = (σ ^ 2)⁻¹ := by rw [sq, mul_inv]
  set H := balmPrecondInv A 1 (σ ^ 2)
  have hdr14_b := drsReversedStep_hdr14 hσ.ne' hz_a hs2
  have hAxb : A.toEuclideanLin s_b.1.1 =
      A.toEuclideanLin xHat - σ⁻¹ • A.toEuclideanLin (Aᵀ.toEuclideanLin s_b.1.2) +
        (σ ^ 2)⁻¹ • A.toEuclideanLin (Aᵀ.toEuclideanLin b) := by
    rw [show s_b.1.1 = xHat + σ⁻¹ • (σ • (s_b.1.1 - xHat)) by
        rw [smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]; module,
      show σ • (s_b.1.1 - xHat) = σ⁻¹ • Aᵀ.toEuclideanLin b - Aᵀ.toEuclideanLin s_b.1.2 by
        rw [← hdr14_b]; module,
      map_add, map_smul, map_sub, map_smul, smul_sub, smul_smul, hσ_sq_inv]; module
  have hzb_y : s_b.2.2 = σ • H.toEuclideanLin (A.toEuclideanLin xHat) +
      σ⁻¹ • H.toEuclideanLin (A.toEuclideanLin (Aᵀ.toEuclideanLin b)) := by
    have harg : A.toEuclideanLin s_b.1.1 - σ • s_b.1.2 =
        A.toEuclideanLin xHat + (σ ^ 2)⁻¹ • A.toEuclideanLin (Aᵀ.toEuclideanLin b) -
          σ⁻¹ • (A.toEuclideanLin (Aᵀ.toEuclideanLin s_b.1.2) + (σ ^ 2) • s_b.1.2) := by
      rw [hAxb, smul_add, smul_smul,
        show σ⁻¹ * σ ^ 2 = σ by rw [sq, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]]; module
    rw [hs2.2.2.2, harg, map_sub, map_add, map_smul, map_smul,
      balmPrecondInv_cancel_sq A hσ.ne', smul_sub, smul_add,
      show σ • ((σ ^ 2)⁻¹ • H.toEuclideanLin (A.toEuclideanLin (Aᵀ.toEuclideanLin b))) =
        σ⁻¹ • H.toEuclideanLin (A.toEuclideanLin (Aᵀ.toEuclideanLin b)) by
          rw [smul_smul, ← hσ_sq_inv, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul],
      smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]; module
  have hb_split : σ⁻¹ • b - σ⁻¹ • H.toEuclideanLin (A.toEuclideanLin (Aᵀ.toEuclideanLin b)) =
      σ • H.toEuclideanLin b := by
    have hHb := balmPrecondInv_cancel_sq A hσ.ne' b; rw [map_add, map_smul] at hHb
    have h1 : σ⁻¹ • (H.toEuclideanLin (A.toEuclideanLin (Aᵀ.toEuclideanLin b)) +
        (σ ^ 2) • H.toEuclideanLin b) = σ⁻¹ • b := by rw [hHb]
    rw [smul_add, smul_smul, sq, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul] at h1
    rw [← h1]; module
  have hdr15 : s_c.1.2 = s_b.1.2 - σ • H.toEuclideanLin (A.toEuclideanLin xHat - b) := by
    rw [show s_c.1.2 = σ⁻¹ • b + s_b.1.2 - s_b.2.2 by
        rw [← smul_inv_eq_of_smul_eq hσ.ne' hs3.2.1]; module,
      hzb_y, map_sub, smul_sub,
      show σ⁻¹ • b + s_b.1.2 - (σ • H.toEuclideanLin (A.toEuclideanLin xHat) +
        σ⁻¹ • H.toEuclideanLin (A.toEuclideanLin (Aᵀ.toEuclideanLin b))) =
        s_b.1.2 - σ • H.toEuclideanLin (A.toEuclideanLin xHat) +
          (σ⁻¹ • b - σ⁻¹ • H.toEuclideanLin (A.toEuclideanLin (Aᵀ.toEuclideanLin b))) by module,
      hb_split]; module
  dsimp only [lam₁, lam₀]
  rw [dpBalmStepLam_def, hdr15, ← balmPrecondInv_scaled_eq A hr hδ hτ hσ.ne' hτr hτσ,
    show (r • H).toEuclideanLin (A.toEuclideanLin xHat - b) =
      r • H.toEuclideanLin (A.toEuclideanLin xHat - b) by simp [Matrix.toEuclideanLin]]
  have hcoeff : (τ * σ)⁻¹ * σ = r := by rw [mul_inv, inv_mul_cancel_right₀ hσ.ne', hr_eq]
  rw [← hcoeff, smul_sub, smul_sub, smul_smul]; module

/-- Trajectory correspondence for Theorem 2: when
$s_0.2 = \mathrm{drsProjAxEqSigmaY}\;A\;\sigma\;s_0.1$ (or from $k = 1$ onward for arbitrary
$s_0.2$), the iterates of `drsReversedStep` project onto `dpBalmIter`. -/
theorem drsReversedIter_implies_dpBalmIter {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ τ r δ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hr : 0 < r)
    (hδ : 0 < δ) (hτr : τ * r = 1) (hτσ : τ * σ ^ 2 = δ)
    (s₀ : DrsState n m) (hz₀ : s₀.2 = drsProjAxEqSigmaY A σ s₀.1) (k : ℕ) :
    let s := drsReversedIter f A b σ τ s₀ k
    let sNext := drsReversedIter f A b σ τ s₀ (k + 1)
    let sNext2 := drsReversedIter f A b σ τ s₀ (k + 2)
    let xHat₀ := (drsReversedIter f A b σ τ s₀ 1).1.1 - s₀.1.1 + s₀.2.1
    let lamNeg1 := -((τ * σ)⁻¹ • ((drsReversedIter f A b σ τ s₀ 1).1.2 - σ⁻¹ • b))
    let lam₀ := -((τ * σ)⁻¹ • ((drsReversedIter f A b σ τ s₀ 2).1.2 - σ⁻¹ • b))
    dpBalmIter f A b r δ xHat₀ lamNeg1 lam₀ k =
      (sNext.1.1 - s.1.1 + s.2.1, -((τ * σ)⁻¹ • (sNext.1.2 - σ⁻¹ • b)),
        -((τ * σ)⁻¹ • (sNext2.1.2 - σ⁻¹ • b))) := by
  dsimp only
  have hz_all : ∀ j, (drsReversedIter f A b σ τ s₀ j).2 =
      drsProjAxEqSigmaY A σ (drsReversedIter f A b σ τ s₀ j).1 := by
    intro j; cases j with
    | zero => exact hz₀
    | succ j => rw [drsReversedIter_succ, drsReversedStep_def]
  induction k with
  | zero => simp [drsReversedIter_zero, dpBalmIter_zero]
  | succ k ih =>
    rw [dpBalmIter_succ, ih, dpBalmStep_def]; dsimp only
    have hs1 :=
      (drsReversedStep_eq_iff hf A b hσ.ne' hτ _ _).mp (drsReversedIter_succ f A b σ τ s₀ k)
    have hs2 :=
      (drsReversedStep_eq_iff hf A b hσ.ne' hτ _ _).mp (drsReversedIter_succ f A b σ τ s₀ (k + 1))
    have hs3 :=
      (drsReversedStep_eq_iff hf A b hσ.ne' hτ _ _).mp (drsReversedIter_succ f A b σ τ s₀ (k + 2))
    have hdp := drs_reversed_step_implies_dpBalmStep A b hσ hτ hr hδ hτr hτσ _ _ _
      (hz_all k) hs1 hs2
    have hlam_next := drsReversedStep_lam_update A b hσ hτ hr hδ hτr hτσ _ _ _
      (hz_all (k + 1)) hs2 hs3
    dsimp only at hdp hlam_next
    rw [← (eq_dpBalmStepX_iff hf A hr _ _ _ _).mpr hdp.1, ← hlam_next]

/-- **Converse of Theorem 2 (Dual-Primal Balanced ALM $\Rightarrow$ Reversed DRS)**:
Every Dual-Primal Balanced ALM step `IsDpBalmStep f A b r δ x₀ x₁ lamNeg1 lam₀ lam₁` (with
compatible initial multiplier step $(A x^0 - b) = (\frac{1}{r} A A^\top + \delta I_m)
(\lambda^0 - \lambda^{-1})$) and next $x$-update $x^2 = \mathrm{dpBalmStepX}\;f\;A\;r\;x^1\;
\lambda^0\;\lambda^1$ lift to two steps $s_0 \mapsto s_1 \mapsto s_2$ of `IsDrsReversedStep`. -/
theorem dpBalmStep_lifts_to_drs_reversed_step {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ τ r δ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hr : 0 < r)
    (hδ : 0 < δ) (hτr : τ * r = 1) (hτσ : τ * σ ^ 2 = δ)
    (x₀ x₁ x₂ : EuclideanSpace ℝ (Fin n)) (lamNeg1 lam₀ lam₁ : EuclideanSpace ℝ (Fin m))
    (hcompat : (balmPrecond A r⁻¹ δ).toEuclideanLin (lam₀ - lamNeg1) = A.toEuclideanLin x₀ - b)
    (hstep : IsDpBalmStep f A b r δ x₀ x₁ lamNeg1 lam₀ lam₁)
    (hx2 : x₂ = dpBalmStepX f A r x₁ lam₀ lam₁) :
    ∃ s₀ s₁ s₂ : DrsState n m,
      s₀.2 = drsProjAxEqSigmaY A σ s₀.1 ∧
        s₁.1.1 - s₀.1.1 + s₀.2.1 = x₁ ∧ s₂.1.1 - s₁.1.1 + s₁.2.1 = x₂ ∧
        lam₀ = -((τ * σ)⁻¹ • (s₁.1.2 - σ⁻¹ • b)) ∧ lam₁ = -((τ * σ)⁻¹ • (s₂.1.2 - σ⁻¹ • b)) ∧
        IsDrsReversedStep f A b σ τ s₀ s₁ ∧ IsDrsReversedStep f A b σ τ s₁ s₂ := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ.ne'
  have hr_inv_eq : r⁻¹ = τ := inv_eq_of_mul_eq_one hr.ne' (mul_comm r τ ▸ hτr)
  set H := balmPrecondInv A 1 (σ ^ 2)
  set w₀ := (x₀ + τ • Aᵀ.toEuclideanLin lamNeg1, σ⁻¹ • b - (τ * σ) • lamNeg1)
  set s₀ : DrsState n m := (w₀, drsProjAxEqSigmaY A σ w₀)
  set s₁ := drsReversedStep f A b σ τ s₀; set s₂ := drsReversedStep f A b σ τ s₁
  have hs1 : IsDrsReversedStep f A b σ τ s₀ s₁ :=
    (drsReversedStep_eq_iff hf A b hσ.ne' hτ s₀ s₁).mp rfl
  have hs2 : IsDrsReversedStep f A b σ τ s₁ s₂ :=
    (drsReversedStep_eq_iff hf A b hσ.ne' hτ s₁ s₂).mp rfl
  have hcompat_scaled : A.toEuclideanLin x₀ - b =
      τ • (A.toEuclideanLin (Aᵀ.toEuclideanLin (lam₀ - lamNeg1)) + (σ ^ 2) • (lam₀ - lamNeg1)) := by
    rw [← hcompat, balmPrecond_toEuclideanLin_apply, hr_inv_eq, ← hτσ, smul_add, smul_smul]
  have hv₀ : A.toEuclideanLin w₀.1 - σ • w₀.2 =
      τ • (A.toEuclideanLin (Aᵀ.toEuclideanLin lam₀) + (σ ^ 2) • lam₀) := by
    dsimp only [w₀]
    rw [map_add, map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul,
      smul_smul, show σ * (τ * σ) = τ * σ ^ 2 by ring,
      show A.toEuclideanLin x₀ + τ • A.toEuclideanLin (Aᵀ.toEuclideanLin lamNeg1) -
          (b - (τ * σ ^ 2) • lamNeg1) = (A.toEuclideanLin x₀ - b) +
        τ • (A.toEuclideanLin (Aᵀ.toEuclideanLin lamNeg1) + (σ ^ 2) • lamNeg1) by
          rw [smul_add, smul_smul]; module,
      hcompat_scaled, ← smul_add]
    congr 1; rw [map_sub, map_sub, smul_sub]; module
  have hH_lam₀ : H.toEuclideanLin (A.toEuclideanLin w₀.1 - σ • w₀.2) = τ • lam₀ := by
    rw [hv₀]; refine ((balmPrecond_toEuclideanLin_eq_iff A zero_le_one hσ2 _ _).mp ?_).symm
    rw [balmPrecond_toEuclideanLin_apply, one_smul, map_smul, smul_add, smul_smul,
      mul_comm (σ ^ 2) τ, map_smul, mul_smul]
  have hz₀_x : s₀.2.1 = x₀ - τ • Aᵀ.toEuclideanLin (lam₀ - lamNeg1) := by
    change w₀.1 - Aᵀ.toEuclideanLin (H.toEuclideanLin (A.toEuclideanLin w₀.1 - σ • w₀.2)) = _
    rw [hH_lam₀, map_smul]; dsimp only [w₀]; rw [map_sub, smul_sub]; module
  have hz₀_y : s₀.2.2 = σ⁻¹ • b + (τ * σ) • (lam₀ - lamNeg1) := by
    change w₀.2 + σ • (H.toEuclideanLin (A.toEuclideanLin w₀.1 - σ • w₀.2)) = _
    rw [hH_lam₀, smul_smul, mul_comm σ τ]; dsimp only [w₀]; rw [smul_sub]; module
  have hw1_y : s₁.1.2 = σ⁻¹ • b - (τ * σ) • lam₀ := by
    rw [show s₁.1.2 = (s₁.1.2 - s₀.1.2 + s₀.2.2) + s₀.1.2 - s₀.2.2 by module,
      smul_inv_eq_of_smul_eq hσ.ne' hs1.2.1,
      show s₀.1.2 = σ⁻¹ • b - (τ * σ) • lamNeg1 from rfl, hz₀_y, smul_sub]; module
  have hlam₀_eq : lam₀ = -((τ * σ)⁻¹ • (s₁.1.2 - σ⁻¹ • b)) := by
    rw [hw1_y, show σ⁻¹ • b - (τ * σ) • lam₀ - σ⁻¹ • b = -((τ * σ) • lam₀) by module,
      smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ (mul_ne_zero hτ.ne' hσ.ne'), one_smul]
  have hxHat1 : s₁.1.1 - s₀.1.1 + s₀.2.1 = x₁ := by
    have harg : (2 : ℝ) • s₀.2.1 - s₀.1.1 =
        x₀ - r⁻¹ • Aᵀ.toEuclideanLin ((2 : ℝ) • lam₀ - lamNeg1) := by
      rw [hz₀_x, hr_inv_eq, two_smul, two_smul]; simp only [map_sub, map_add, smul_sub]; module
    have hprox1 := ((eq_dpBalmStepX_iff hf A hr x₀ x₁ lamNeg1 lam₀).mpr hstep.1).symm
    rw [dpBalmStepX_def, ← harg, hr_inv_eq] at hprox1
    rw [show s₁.1.1 = VariationalAnalysis.proximalOp f (Real.toNNReal τ)
      ((2 : ℝ) • s₀.2.1 - s₀.1.1) + s₀.1.1 - s₀.2.1 from rfl, hprox1]; module
  have hdp' := drs_reversed_step_implies_dpBalmStep A b hσ hτ hr hδ hτr hτσ s₀ s₁ s₂ rfl hs1 hs2
  dsimp only at hdp'; rw [hxHat1, ← hlam₀_eq] at hdp'
  have hlam₁_eq : lam₁ = -((τ * σ)⁻¹ • (s₂.1.2 - σ⁻¹ • b)) := by
    have hlam_up := drsReversedStep_lam_update A b hσ hτ hr hδ hτr hτσ s₀ s₁ s₂ rfl hs1 hs2
    dsimp only at hlam_up; rw [hxHat1, ← hlam₀_eq] at hlam_up
    exact (congrArg Prod.snd ((dpBalmStep_eq_iff hf A b hr hδ x₀ x₁ lamNeg1 lam₀ lam₁).mpr
      hstep)).trans hlam_up.symm
  have hxHat2 : s₂.1.1 - s₁.1.1 + s₁.2.1 = x₂ := by
    have hdp1 := hdp'.1; rw [← hlam₁_eq] at hdp1
    exact ((eq_dpBalmStepX_iff hf A hr x₁ _ lam₀ lam₁).mpr hdp1).trans hx2.symm
  exact ⟨s₀, s₁, s₂, rfl, hxHat1, hxHat2, hlam₀_eq, hlam₁_eq, hs1, hs2⟩

/-- Global trajectory lift for Theorem 2: every Dual-Primal Balanced ALM sequence
`dpBalmIter f A b r δ x₀ lamNeg1 lam₀` (with compatible initial step) arises from a
`drsReversedIter` trajectory starting at $s_0.2 = \mathrm{drsProjAxEqSigmaY}\;A\;\sigma\;s_0.1$. -/
theorem dpBalmIter_lifts_to_drsReversedIter {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {σ τ r δ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hr : 0 < r)
    (hδ : 0 < δ) (hτr : τ * r = 1) (hτσ : τ * σ ^ 2 = δ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m))
    (hcompat : (balmPrecond A r⁻¹ δ).toEuclideanLin (lam₀ - lamNeg1) = A.toEuclideanLin x₀ - b) :
    ∃ s₀ : DrsState n m, s₀.2 = drsProjAxEqSigmaY A σ s₀.1 ∧
      ∀ k : ℕ,
        let s := drsReversedIter f A b σ τ s₀ k
        let sNext := drsReversedIter f A b σ τ s₀ (k + 1)
        let sNext2 := drsReversedIter f A b σ τ s₀ (k + 2)
        dpBalmIter f A b r δ x₀ lamNeg1 lam₀ (k + 1) =
          (sNext.1.1 - s.1.1 + s.2.1, -((τ * σ)⁻¹ • (sNext.1.2 - σ⁻¹ • b)),
            -((τ * σ)⁻¹ • (sNext2.1.2 - σ⁻¹ • b))) := by
  let p₁ := dpBalmStep f A b r δ (x₀, lamNeg1, lam₀)
  obtain ⟨s₀, s₁, _, hz0, hxHat1, _, hlam0_eq, _, hs1, _⟩ :=
    dpBalmStep_lifts_to_drs_reversed_step hf A b hσ hτ hr hδ hτr hτσ x₀ p₁.1
      (dpBalmStepX f A r p₁.1 lam₀ p₁.2.2) lamNeg1 lam₀ p₁.2.2 hcompat
      ((dpBalmStep_eq_iff hf A b hr hδ x₀ p₁.1 lamNeg1 lam₀ p₁.2.2).mp rfl) rfl
  refine ⟨s₀, hz0, fun k ↦ ?_⟩
  have hs1_eq : drsReversedIter f A b σ τ s₀ 1 = s₁ :=
    ((drsReversedStep_eq_iff hf A b hσ.ne' hτ s₀ s₁).mpr hs1).symm
  have htraj := drsReversedIter_implies_dpBalmIter hf A b hσ hτ hr hδ hτr hτσ s₀ hz0 k
  dsimp only at htraj ⊢; rw [hs1_eq, hxHat1, ← hlam0_eq] at htraj
  have hiter_shift : ∀ j, dpBalmIter f A b r δ x₀ lamNeg1 lam₀ (j + 1) =
      dpBalmIter f A b r δ p₁.1 lam₀ p₁.2.2 j := by
    intro j; induction j with | zero => rfl | succ j ih => rw [dpBalmIter_succ, ih, dpBalmIter_succ]
  have hlam2_match :
      -((τ * σ)⁻¹ • ((drsReversedIter f A b σ τ s₀ 2).1.2 - σ⁻¹ • b)) = p₁.2.2 := by
    have hlam_up := drsReversedStep_lam_update A b hσ hτ hr hδ hτr hτσ s₀ s₁
      (drsReversedStep f A b σ τ s₁) hz0 hs1 ((drsReversedStep_eq_iff hf A b hσ.ne' hτ s₁ _).mp rfl)
    dsimp only at hlam_up; rw [hxHat1, ← hlam0_eq] at hlam_up
    rw [drsReversedIter_succ, hs1_eq, hlam_up]; rfl
  rwa [hlam2_match, ← hiter_shift k] at htraj

end DrsAlgorithmsAndEquivalences

section IntendedDomainWitness

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `m = 2`: jointly inhabits
`IsPrimalLiftedAdmmStep`, `IsDrsStep` / `IsBalmStep`, and non-zero iterates. -/
theorem exists_nontrivial_lifting_drs_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EReal) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (σ τ r δ : ℝ) (s₀ s₁ s₂ : DrsState 2 2)
      (xAdmm₁ yAdmm₁ lam₁Admm lam₂Admm : EuclideanSpace ℝ (Fin 2)),
      IsClosedProperConvex f ∧ 0 < σ ∧ 0 < τ ∧ 0 < r ∧ 0 < δ ∧
        τ * r = 1 ∧ τ * σ ^ 2 = δ ∧
        IsPrimalLiftedAdmmStep f A b 1 s₁.2.1 s₁.2.1 xAdmm₁ yAdmm₁ 0 lam₁Admm 0 lam₂Admm ∧
        IsDrsStep f A b σ τ s₀ s₁ ∧ IsDrsStep f A b σ τ s₁ s₂ ∧
        IsBalmStep f A b r δ s₀.2.1 s₁.2.1
          ((τ * σ)⁻¹ • (s₁.1.2 - σ⁻¹ • b)) ((τ * σ)⁻¹ • (s₂.1.2 - σ⁻¹ • b)) ∧
        s₁.2.1 ≠ 0 := by
  obtain ⟨f, A, b, r, δ, x₀, x₁, lam₀, lam₁, _, hf, hr, hδ, _, _, hbalm, _, hx1_ne⟩ :=
    exists_nontrivial_balm_dpBalm_fin2
  set τ := r⁻¹; set σ := Real.sqrt (δ * r); have hδr : 0 < δ * r := mul_pos hδ hr
  have hτσ : τ * σ ^ 2 = δ := by
    dsimp only [τ, σ]
    rw [Real.sq_sqrt hδr.le, mul_comm δ r, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  obtain ⟨s₀, s₁, s₂, _, hs1_x, _, hy0, _, _, hs1, hs2⟩ :=
    balmStep_lifts_to_drs_step hf A b (Real.sqrt_pos.mpr hδr) (inv_pos.mpr hr) hr hδ
      (inv_mul_cancel₀ hr.ne') hτσ x₀ x₁ (balmStepX f A r x₁ lam₁) lam₀ lam₁ hbalm rfl
  have hbalm_drs := drs_step_implies_balmStep A b (Real.sqrt_pos.mpr hδr) (inv_pos.mpr hr) hr hδ
    (inv_mul_cancel₀ hr.ne') hτσ s₀ s₁ s₂ hy0 hs1 hs2
  dsimp only at hbalm_drs
  let xAdmm₁ := VariationalAnalysis.proximalOp f (Real.toNNReal (1 : ℝ)⁻¹)
    (s₁.2.1 - (1 : ℝ)⁻¹ • (0 : EuclideanSpace ℝ (Fin 2)))
  let qAdmm := primalLiftedAdmmRhs A b 1 xAdmm₁ 0 0
  let yAdmm₁ := (balmPrecondInv Aᵀ 1 1).toEuclideanLin qAdmm
  have hadmm : IsPrimalLiftedAdmmStep f A b 1 s₁.2.1 s₁.2.1 xAdmm₁ yAdmm₁
      0 ((0 : EuclideanSpace ℝ (Fin 2)) + (1 : ℝ) • (A.toEuclideanLin yAdmm₁ - b))
      0 ((0 : EuclideanSpace ℝ (Fin 2)) + (1 : ℝ) • (xAdmm₁ - yAdmm₁)) := by
    rw [isPrimalLiftedAdmmStep_iff_normalEq f A b one_pos]; refine ⟨rfl, ?_, rfl, rfl⟩
    rw [show Aᵀ * A + 1 = balmPrecond Aᵀ 1 1 by
      rw [balmPrecond_def, Matrix.transpose_transpose, one_smul, one_smul]]
    exact (balmPrecond_toEuclideanLin_eq_iff Aᵀ zero_le_one one_pos yAdmm₁ qAdmm).mpr rfl
  exact ⟨f, A, b, σ, τ, r, δ, s₀, s₁, s₂, xAdmm₁, yAdmm₁, _, _, hf, Real.sqrt_pos.mpr hδr,
    inv_pos.mpr hr, hr, hδ, inv_mul_cancel₀ hr.ne', hτσ, hadmm, hs1, hs2, hbalm_drs,
    hs1_x ▸ hx1_ne⟩

end IntendedDomainWitness

end Papers.arxiv_2203_16271
