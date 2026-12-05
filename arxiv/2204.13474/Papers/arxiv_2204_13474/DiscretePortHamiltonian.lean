module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Morandin, Jonas Nicodemus,
   Benjamin Unger, "Port-Hamiltonian Dynamic Mode Decomposition", arXiv:2204.13474v2,
   https://arxiv.org/abs/2204.13474. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13474.PortHamiltonianSystem

/-!
# Implicit-Midpoint Discrete-Time Port-Hamiltonian Systems and Mass-Spring-Damper Benchmark

Formalizes the discrete-time part of Section 2.2 (`eq:discretePH`, `eq:discreteExplicitPH`,
`eq:discretePH2`, `eq:discretePassivity`, Remark 2.5, Lemma 2.6, Remark 2.7) and the Section 4.1
(`sec:msd`) SISO $n = 6$ Mass-Spring-Damper benchmark of Riccardo Morandin, Jonas Nicodemus, and
Benjamin Unger, *Port-Hamiltonian dynamic mode decomposition* (`arXiv:2204.13474v2`):

1. **Section 2.2 — Implicit-midpoint discrete-time port-Hamiltonian systems**:
   - Single-step, constant-step, and variable-step implicit-midpoint predicates
     `Papers.arxiv_2204_13474.SatisfiesDiscretePHStep`,
     `Papers.arxiv_2204_13474.SatisfiesDiscretePH`, and
     `Papers.arxiv_2204_13474.SatisfiesVarStepDiscretePH`, plus equivalence with the block-matrix
     midpoint formulation (`eq:discretePH2`).
   - Unconditional invertibility of the implicit-midpoint matrix pencil
     $\frac{1}{\delta_t} H - \frac{1}{2}(J - R)$ for all $H \succ 0$, $J^\top = -J$, $R \succeq 0$,
     and $\delta_t > 0$ (Remark 2.5), and equivalence with the explicit state-output recursion
     (`eq:discreteExplicitPH`).
   - Midpoint quadratic-Hamiltonian difference identity (`Lemma 2.6`), exact discrete power
     balance, discrete dissipation inequality (`eq:discretePassivity`), single-step and
     telescoped variable-step passivity (`Remark 2.7`), and unforced Lyapunov monotonicity
     ($u = 0$).
2. **Section 4.1 — SISO $n = 6$ Mass-Spring-Damper benchmark (`sec:msd`)**:
   - Explicit $6 \times 6$ Hamiltonian Hessian `Papers.arxiv_2204_13474.msdHamiltonianMat`,
     skew-symmetric interconnection matrix `Papers.arxiv_2204_13474.msdSkewMat`, diagonal
     dissipation matrix `Papers.arxiv_2204_13474.msdDissipationMat`, and $6 \times 1$ input
     matrix `Papers.arxiv_2204_13474.msdInputMat`.
   - Sum-of-squares decomposition, positive definiteness $H \succ 0$, skew-symmetry
     $J^\top = -J$, positive semidefiniteness $R \succeq 0$, full co-energy port-Hamiltonian
     structure `Papers.arxiv_2204_13474.isCoEnergyPHStructure_msd`, numerical benchmark
     specialization ($m_i = k_i = 4$, $c_i = 1$), and midpoint pencil invertibility at
     $\delta_t = 1 / 25$.
3. **Witnesses**:
   - Positive and negative `Fin 2` single-step witnesses and concrete decaying constant-step and
     variable-step trajectory witnesses.

## Main declarations

- **Discrete-time pH dynamics & passivity**: `Papers.arxiv_2204_13474.SatisfiesDiscretePHStep`,
  `Papers.arxiv_2204_13474.SatisfiesDiscretePH`,
  `Papers.arxiv_2204_13474.SatisfiesVarStepDiscretePH`,
  `Papers.arxiv_2204_13474.satisfiesVarStepDiscretePH_const`,
  `Papers.arxiv_2204_13474.satisfiesDiscretePHStep_iff_block_eq`,
  `Papers.arxiv_2204_13474.isUnit_midpoint_pencil`,
  `Papers.arxiv_2204_13474.satisfiesDiscretePH_iff_explicit_recursion`,
  `Papers.arxiv_2204_13474.midpoint_quadHamiltonian_diff_eq`,
  `Papers.arxiv_2204_13474.quadHamiltonian_sub_eq_midpoint`,
  `Papers.arxiv_2204_13474.discretePH_power_balance`,
  `Papers.arxiv_2204_13474.discretePH_dissipation_ineq`,
  `Papers.arxiv_2204_13474.quadHamiltonian_sub_le_of_discretePHStep`,
  `Papers.arxiv_2204_13474.quadHamiltonian_le_of_discretePHStep_unforced`,
  `Papers.arxiv_2204_13474.quadHamiltonian_le_of_discretePH_unforced`,
  `Papers.arxiv_2204_13474.varStepDiscretePH_dissipation_ineq`, and
  `Papers.arxiv_2204_13474.quadHamiltonian_sub_le_sum_of_varStepDiscretePH`.
- **Section 4.1 Mass-Spring-Damper benchmark**:
  `Papers.arxiv_2204_13474.msdHamiltonianMat`, `Papers.arxiv_2204_13474.msdSkewMat`,
  `Papers.arxiv_2204_13474.msdDissipationMat`, `Papers.arxiv_2204_13474.msdInputMat`,
  `Papers.arxiv_2204_13474.transpose_msdInputMat`,
  `Papers.arxiv_2204_13474.dotProduct_mulVec_msdHamiltonianMat`,
  `Papers.arxiv_2204_13474.posDef_msdHamiltonianMat`,
  `Papers.arxiv_2204_13474.skewSymm_msdSkewMat`,
  `Papers.arxiv_2204_13474.posSemidef_msdDissipationMat`,
  `Papers.arxiv_2204_13474.isCoEnergyPHStructure_msd`,
  `Papers.arxiv_2204_13474.isCoEnergyPHStructure_msd_benchmark`, and
  `Papers.arxiv_2204_13474.isUnit_midpoint_msd_benchmark`.
- **Witnesses**: `Papers.arxiv_2204_13474.satisfiesDiscretePHStep_witness_fin_two`,
  `Papers.arxiv_2204_13474.not_satisfiesDiscretePHStep_witness_fin_two`,
  `Papers.arxiv_2204_13474.satisfiesDiscretePH_witness_fin_two`, and
  `Papers.arxiv_2204_13474.satisfiesVarStepDiscretePH_witness_fin_two`.

## Source correspondence (`MorNU22.tex`)

- `\label{eq:discretePH}` (lines 323–336): `SatisfiesDiscretePHStep`, `SatisfiesDiscretePH`,
  `SatisfiesVarStepDiscretePH`.
- `\label{eq:discreteExplicitPH}` & Remark 2.5 (lines 338–348): `isUnit_midpoint_pencil`,
  `satisfiesDiscretePH_iff_explicit_recursion`.
- `\label{eq:discretePH2}` (lines 350–356): `satisfiesDiscretePHStep_iff_block_eq`.
- Lemma 2.6, & Remark 2.7 (lines 356–372):
  `midpoint_quadHamiltonian_diff_eq`, `quadHamiltonian_sub_eq_midpoint`,
  `discretePH_power_balance`, `discretePH_dissipation_ineq`,
  `quadHamiltonian_sub_le_of_discretePHStep`, `quadHamiltonian_le_of_discretePHStep_unforced`,
  `quadHamiltonian_le_of_discretePH_unforced`, `varStepDiscretePH_dissipation_ineq`,
  `quadHamiltonian_sub_le_sum_of_varStepDiscretePH`.
- `\label{sec:msd}` & Section 4.3 (lines 838–928, 1027–1031): `msdHamiltonianMat`, `msdSkewMat`,
  `msdDissipationMat`, `msdInputMat`, `transpose_msdInputMat`,
  `dotProduct_mulVec_msdHamiltonianMat`, `posDef_msdHamiltonianMat`, `skewSymm_msdSkewMat`,
  `posSemidef_msdDissipationMat`, `isCoEnergyPHStructure_msd`,
  `isCoEnergyPHStructure_msd_benchmark`, `isUnit_midpoint_msd_benchmark`, `msdTrainingInput`,
  `msdMIMOInputMat`, `msdMIMOTrainingInput`, `isCoEnergyPHStructure_msd_mimo`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_13474

open Matrix
open scoped Matrix

/-! ### 1. Implicit-midpoint discrete-time port-Hamiltonian systems -/

section DiscreteTimePH

private lemma isSymm_of_posSemidef {k : Type*} {M : Matrix k k ℝ} (hM : M.PosSemidef) :
    M.IsSymm := by
  simpa only [Matrix.IsSymm, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    using hM.isHermitian

private lemma dotProduct_mulVec_skew_eq_zero {k : Type*} [Fintype k]
    {J : Matrix k k ℝ} (hJ : Jᵀ = -J) (v : k → ℝ) : v ⬝ᵥ (J *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (J *ᵥ v) = -(v ⬝ᵥ (J *ᵥ v)) := by
    calc v ⬝ᵥ (J *ᵥ v) = (Jᵀ *ᵥ v) ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = ((-J) *ᵥ v) ⬝ᵥ v := by rw [hJ]
      _ = -(v ⬝ᵥ (J *ᵥ v)) := by rw [neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

private lemma sum_elim_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (v₁ w₁ : n → ℝ) (v₂ w₂ : m → ℝ) :
    Sum.elim v₁ v₂ ⬝ᵥ Sum.elim w₁ w₂ = v₁ ⬝ᵥ w₁ + v₂ ⬝ᵥ w₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_sub_eq {n m : Type*}
    (A₁ A₂ : Matrix n n ℝ) (B₁ B₂ : Matrix n m ℝ) (C₁ C₂ : Matrix m n ℝ) (D₁ D₂ : Matrix m m ℝ) :
    fromBlocks A₁ B₁ C₁ D₁ - fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (i | i) (j | j) <;> rfl

private lemma coEnergy_algebraic_balance {n m : Type*} [Fintype n] [Fintype m]
    {J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hJ : Jᵀ = -J) (hN : Nᵀ = -N) {v x : n → ℝ} {u y : m → ℝ}
    (hstate : v = (J - R) *ᵥ x + (G - P) *ᵥ u)
    (hout : y = (G + P)ᵀ *ᵥ x + (S - N) *ᵥ u) :
    x ⬝ᵥ v = y ⬝ᵥ u - Sum.elim x u ⬝ᵥ (fromBlocks R P Pᵀ S *ᵥ Sum.elim x u) := by
  have hxJ : x ⬝ᵥ (J *ᵥ x) = 0 := dotProduct_mulVec_skew_eq_zero hJ x
  have huN : u ⬝ᵥ (N *ᵥ u) = 0 := dotProduct_mulVec_skew_eq_zero hN u
  have hGx : (Gᵀ *ᵥ x) ⬝ᵥ u = x ⬝ᵥ (G *ᵥ u) := by rw [dotProduct_mulVec, mulVec_transpose]
  have hPx : (Pᵀ *ᵥ x) ⬝ᵥ u = x ⬝ᵥ (P *ᵥ u) := by rw [dotProduct_mulVec, mulVec_transpose]
  have hPx' : u ⬝ᵥ (Pᵀ *ᵥ x) = x ⬝ᵥ (P *ᵥ u) := by rw [dotProduct_comm, hPx]
  have hSu : (S *ᵥ u) ⬝ᵥ u = u ⬝ᵥ (S *ᵥ u) := dotProduct_comm _ _
  have hNu : (N *ᵥ u) ⬝ᵥ u = 0 := by rw [dotProduct_comm, huN]
  rw [hstate, hout, sub_mulVec, sub_mulVec, transpose_add, add_mulVec, sub_mulVec,
    fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sum_elim_dotProduct]
  simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
    hxJ, hNu, hGx, hPx, hPx', hSu]
  ring

section DiscreteStepDefs
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Single-step implicit-midpoint discrete-time port-Hamiltonian relation with step size
$\delta_t$:
$$H \frac{x_1 - x_0}{\delta_t} = (J - R)\frac{x_1 + x_0}{2} + (G - P)\frac{u_1 + u_0}{2},
\qquad \frac{y_1 + y_0}{2} = (G + P)^\top \frac{x_1 + x_0}{2} + (S - N)\frac{u_1 + u_0}{2}.$$ -/
def SatisfiesDiscretePHStep (H J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (δt : ℝ) (x₀ x₁ : n → ℝ) (u₀ u₁ y₀ y₁ : m → ℝ) : Prop :=
  H *ᵥ ((1 / δt) • (x₁ - x₀)) =
      (J - R) *ᵥ ((1 / 2 : ℝ) • (x₁ + x₀)) + (G - P) *ᵥ ((1 / 2 : ℝ) • (u₁ + u₀)) ∧
    (1 / 2 : ℝ) • (y₁ + y₀) =
      (G + P)ᵀ *ᵥ ((1 / 2 : ℝ) • (x₁ + x₀)) + (S - N) *ᵥ ((1 / 2 : ℝ) • (u₁ + u₀))

theorem satisfiesDiscretePHStep_def (H J R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) (δt : ℝ) (x₀ x₁ : n → ℝ) (u₀ u₁ y₀ y₁ : m → ℝ) :
    SatisfiesDiscretePHStep H J R G P S N δt x₀ x₁ u₀ u₁ y₀ y₁ ↔
      H *ᵥ ((1 / δt) • (x₁ - x₀)) =
          (J - R) *ᵥ ((1 / 2 : ℝ) • (x₁ + x₀)) + (G - P) *ᵥ ((1 / 2 : ℝ) • (u₁ + u₀)) ∧
        (1 / 2 : ℝ) • (y₁ + y₀) =
          (G + P)ᵀ *ᵥ ((1 / 2 : ℝ) • (x₁ + x₀)) + (S - N) *ᵥ ((1 / 2 : ℝ) • (u₁ + u₀)) := Iff.rfl

@[simp, grind =] theorem satisfiesDiscretePHStep_iff
    {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ} {δt : ℝ}
    {x₀ x₁ : n → ℝ} {u₀ u₁ y₀ y₁ : m → ℝ} :
    SatisfiesDiscretePHStep H J R G P S N δt x₀ x₁ u₀ u₁ y₀ y₁ ↔
      H *ᵥ ((1 / δt) • (x₁ - x₀)) =
          (J - R) *ᵥ ((1 / 2 : ℝ) • (x₁ + x₀)) + (G - P) *ᵥ ((1 / 2 : ℝ) • (u₁ + u₀)) ∧
        (1 / 2 : ℝ) • (y₁ + y₀) =
          (G + P)ᵀ *ᵥ ((1 / 2 : ℝ) • (x₁ + x₀)) + (S - N) *ᵥ ((1 / 2 : ℝ) • (u₁ + u₀)) := Iff.rfl

/-- Constant-step discrete-time port-Hamiltonian trajectory predicate across all $i \in \mathbb{N}$.
-/
def SatisfiesDiscretePH (H J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (δt : ℝ) (x : ℕ → n → ℝ) (u y : ℕ → m → ℝ) : Prop :=
  ∀ i : ℕ, SatisfiesDiscretePHStep H J R G P S N δt (x i) (x (i + 1)) (u i) (u (i + 1))
    (y i) (y (i + 1))

theorem satisfiesDiscretePH_def (H J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (δt : ℝ) (x : ℕ → n → ℝ) (u y : ℕ → m → ℝ) :
    SatisfiesDiscretePH H J R G P S N δt x u y ↔
      ∀ i : ℕ, SatisfiesDiscretePHStep H J R G P S N δt (x i) (x (i + 1)) (u i) (u (i + 1))
        (y i) (y (i + 1)) := Iff.rfl

@[simp, grind =] theorem satisfiesDiscretePH_iff
    {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ} {δt : ℝ}
    {x : ℕ → n → ℝ} {u y : ℕ → m → ℝ} :
    SatisfiesDiscretePH H J R G P S N δt x u y ↔
      ∀ i : ℕ, SatisfiesDiscretePHStep H J R G P S N δt (x i) (x (i + 1)) (u i) (u (i + 1))
        (y i) (y (i + 1)) := Iff.rfl

/-- Variable-step discrete-time port-Hamiltonian trajectory predicate with time steps
$\delta : \mathbb{N} \to \mathbb{R}$. -/
def SatisfiesVarStepDiscretePH (H J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (δ : ℕ → ℝ) (x : ℕ → n → ℝ) (u y : ℕ → m → ℝ) : Prop :=
  ∀ i : ℕ, SatisfiesDiscretePHStep H J R G P S N (δ i) (x i) (x (i + 1)) (u i) (u (i + 1))
    (y i) (y (i + 1))

theorem satisfiesVarStepDiscretePH_def (H J R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) (δ : ℕ → ℝ) (x : ℕ → n → ℝ) (u y : ℕ → m → ℝ) :
    SatisfiesVarStepDiscretePH H J R G P S N δ x u y ↔
      ∀ i : ℕ, SatisfiesDiscretePHStep H J R G P S N (δ i) (x i) (x (i + 1)) (u i) (u (i + 1))
        (y i) (y (i + 1)) := Iff.rfl

@[simp, grind =] theorem satisfiesVarStepDiscretePH_iff
    {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ} {δ : ℕ → ℝ}
    {x : ℕ → n → ℝ} {u y : ℕ → m → ℝ} :
    SatisfiesVarStepDiscretePH H J R G P S N δ x u y ↔
      ∀ i : ℕ, SatisfiesDiscretePHStep H J R G P S N (δ i) (x i) (x (i + 1)) (u i) (u (i + 1))
        (y i) (y (i + 1)) := Iff.rfl

/-- At a constant step sequence `fun _ ↦ δt`, `SatisfiesVarStepDiscretePH` coincides with
`SatisfiesDiscretePH`. -/
theorem satisfiesVarStepDiscretePH_const (H J R : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) (δt : ℝ) (x : ℕ → n → ℝ) (u y : ℕ → m → ℝ) :
    SatisfiesVarStepDiscretePH H J R G P S N (fun _ ↦ δt) x u y ↔
      SatisfiesDiscretePH H J R G P S N δt x u y := Iff.rfl

/-- Exact equivalence between `SatisfiesDiscretePHStep` and the block port-Hamiltonian midpoint
equation
$\begin{bmatrix} H \frac{x_1 - x_0}{\delta_t} \\ -\frac{y_1 + y_0}{2} \end{bmatrix}
= (\widehat{\mathcal{J}} - \widehat{\mathcal{R}})
\begin{bmatrix} \frac{x_1 + x_0}{2} \\ \frac{u_1 + u_0}{2} \end{bmatrix}$. -/
theorem satisfiesDiscretePHStep_iff_block_eq
    (H J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) (δt : ℝ)
    (x₀ x₁ : n → ℝ) (u₀ u₁ y₀ y₁ : m → ℝ) :
    SatisfiesDiscretePHStep H J R G P S N δt x₀ x₁ u₀ u₁ y₀ y₁ ↔
      Sum.elim (H *ᵥ ((1 / δt) • (x₁ - x₀))) (-((1 / 2 : ℝ) • (y₁ + y₀))) =
        (fromBlocks J G (-Gᵀ) N - fromBlocks R P Pᵀ S) *ᵥ
          Sum.elim ((1 / 2 : ℝ) • (x₁ + x₀)) ((1 / 2 : ℝ) • (u₁ + u₀)) := by
  rw [satisfiesDiscretePHStep_iff, fromBlocks_sub_eq, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hbot : ∀ (x_m : n → ℝ) (u_m : m → ℝ),
      (-Gᵀ - Pᵀ) *ᵥ x_m + (N - S) *ᵥ u_m = -((G + P)ᵀ *ᵥ x_m + (S - N) *ᵥ u_m) := fun x_m u_m ↦ by
    have h1 : -Gᵀ - Pᵀ = -(G + P)ᵀ := by rw [transpose_add]; abel
    have h2 : N - S = -(S - N) := by abel
    rw [h1, h2, neg_mulVec, neg_mulVec]; abel
  rw [hbot]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦
    ⟨congrArg (· ∘ Sum.inl) h, neg_inj.mp (congrArg (· ∘ Sum.inr) h)⟩⟩
  ext (i | j)
  · exact congrFun h1 i
  · exact congrFun (congrArg Neg.neg h2) j

end DiscreteStepDefs

/-- **Unconditional invertibility of the implicit-midpoint port-Hamiltonian matrix pencil**:
for all $H \succ 0$, $J^\top = -J$, $R \succeq 0$, and *every* positive step size $\delta_t > 0$,
the matrix $\frac{1}{\delta_t} H - \frac{1}{2}(J - R)$ is invertible. -/
theorem isUnit_midpoint_pencil {n : Type*} [Fintype n] [DecidableEq n]
    {H J R : Matrix n n ℝ} (hH : H.PosDef) (hJ : Jᵀ = -J) (hR : R.PosSemidef)
    {δt : ℝ} (hδ : 0 < δt) :
    IsUnit ((1 / δt) • H - (1 / 2 : ℝ) • (J - R)) := by
  set M : Matrix n n ℝ := (1 / δt) • H - (1 / 2 : ℝ) • (J - R)
  refine Matrix.mulVec_injective_iff_isUnit.mp fun v₁ v₂ hv ↦ ?_
  by_contra hne
  set v : n → ℝ := v₁ - v₂
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hzero : v ⬝ᵥ (M *ᵥ v) = 0 := by rw [mulVec_sub, hv, sub_self, dotProduct_zero]
  have hexpand : v ⬝ᵥ (M *ᵥ v) =
      (1 / δt) * (v ⬝ᵥ (H *ᵥ v)) + (1 / 2 : ℝ) * (v ⬝ᵥ (R *ᵥ v)) := by
    simp only [M, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_mulVec_skew_eq_zero hJ]; ring
  have hHpos : 0 < (1 / δt) * (v ⬝ᵥ (H *ᵥ v)) :=
    mul_pos (one_div_pos.mpr hδ) (by simpa only [star_trivial] using hH.dotProduct_mulVec_pos hv_ne)
  have hRnn : 0 ≤ (1 / 2 : ℝ) * (v ⬝ᵥ (R *ᵥ v)) :=
    mul_nonneg (by norm_num) (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg v)
  linarith

/-- **Explicit state-output recursion characterization of discrete-time port-Hamiltonian systems**:
for $\delta_t > 0$, `IsCoEnergyPHStructure H J R G P S N`, and consistent output initialization
$y_0 = (G + P)^\top x_0 + (S - N) u_0$, the implicit-midpoint equations hold for all
$i \in \mathbb{N}$ if and only if the explicit recursion holds for all $i \in \mathbb{N}$. -/
theorem satisfiesDiscretePH_iff_explicit_recursion {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    {δt : ℝ} (hδ : 0 < δt) (hPH : IsCoEnergyPHStructure H J R G P S N)
    {x : ℕ → n → ℝ} {u y : ℕ → m → ℝ}
    (hy0 : y 0 = (G + P)ᵀ *ᵥ x 0 + (S - N) *ᵥ u 0) :
    (∀ i : ℕ, SatisfiesDiscretePHStep H J R G P S N δt (x i) (x (i + 1)) (u i) (u (i + 1))
        (y i) (y (i + 1))) ↔
      ∀ i : ℕ,
        x (i + 1) = ((1 / δt) • H - (1 / 2 : ℝ) • (J - R))⁻¹ *ᵥ
          (((1 / δt) • H + (1 / 2 : ℝ) • (J - R)) *ᵥ x i +
            (1 / 2 : ℝ) • ((G - P) *ᵥ (u (i + 1) + u i))) ∧
        y i = (G + P)ᵀ *ᵥ x i + (S - N) *ᵥ u i := by
  set A := J - R; set B := G - P; set C := (G + P)ᵀ; set D := S - N
  set M := (1 / δt) • H - (1 / 2 : ℝ) • A
  set M_p := (1 / δt) • H + (1 / 2 : ℝ) • A
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    (isUnit_midpoint_pencil hPH.posDef_H hPH.skewSymm_J hPH.posSemidef_R hδ)
  have hstate_iff : ∀ i : ℕ,
      H *ᵥ ((1 / δt) • (x (i + 1) - x i)) =
          A *ᵥ ((1 / 2 : ℝ) • (x (i + 1) + x i)) + B *ᵥ ((1 / 2 : ℝ) • (u (i + 1) + u i)) ↔
        x (i + 1) = M⁻¹ *ᵥ (M_p *ᵥ x i + (1 / 2 : ℝ) • (B *ᵥ (u (i + 1) + u i))) := fun i ↦ by
    have hlin :
        (H *ᵥ ((1 / δt) • (x (i + 1) - x i)) =
          A *ᵥ ((1 / 2 : ℝ) • (x (i + 1) + x i)) + B *ᵥ ((1 / 2 : ℝ) • (u (i + 1) + u i))) ↔
        M *ᵥ x (i + 1) = M_p *ᵥ x i + (1 / 2 : ℝ) • (B *ᵥ (u (i + 1) + u i)) := by
      simp only [M, M_p, mulVec_smul, mulVec_sub, mulVec_add, sub_mulVec, add_mulVec, smul_mulVec,
        smul_sub, smul_add]
      constructor <;> intro h <;> ext j <;> have hj := congrFun h j <;>
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢ <;> linarith
    rw [hlin]
    refine ⟨fun hMx ↦ ?_, fun hx1 ↦ by
      rw [hx1, mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet, one_mulVec]⟩
    calc x (i + 1) = (M⁻¹ * M) *ᵥ x (i + 1) := by rw [Matrix.nonsing_inv_mul M hMdet, one_mulVec]
      _ = M⁻¹ *ᵥ (M_p *ᵥ x i + (1 / 2 : ℝ) • (B *ᵥ (u (i + 1) + u i))) := by
          rw [← mulVec_mulVec, hMx]
  constructor
  · intro hstep
    have hy_all : ∀ i : ℕ, y i = C *ᵥ x i + D *ᵥ u i := fun i ↦ by
      induction i with
      | zero => exact hy0
      | succ k ih =>
        have hout := (satisfiesDiscretePHStep_iff.mp (hstep k)).2
        change (1 / 2 : ℝ) • (y (k + 1) + y k) =
          C *ᵥ ((1 / 2 : ℝ) • (x (k + 1) + x k)) + D *ᵥ ((1 / 2 : ℝ) • (u (k + 1) + u k)) at hout
        simp only [mulVec_smul, mulVec_add, smul_add] at hout
        ext j; have hj := congrFun hout j; have hihj := congrFun ih j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj hihj ⊢; linarith
    exact fun i ↦ ⟨(hstate_iff i).mp (satisfiesDiscretePHStep_iff.mp (hstep i)).1, hy_all i⟩
  · intro hexp i
    rw [satisfiesDiscretePHStep_iff]
    refine ⟨(hstate_iff i).mpr (hexp i).1, ?_⟩
    change (1 / 2 : ℝ) • (y (i + 1) + y i) =
      C *ᵥ ((1 / 2 : ℝ) • (x (i + 1) + x i)) + D *ᵥ ((1 / 2 : ℝ) • (u (i + 1) + u i))
    rw [(hexp i).2, (hexp (i + 1)).2]; simp only [mulVec_smul, mulVec_add, smul_add]; abel

/-- **Midpoint quadratic-Hamiltonian difference identity**: for symmetric $H$,
$$\frac{1}{\delta_t}\bigl(\mathcal{H}(x_1) - \mathcal{H}(x_0)\bigr)
= \left(\frac{x_1 + x_0}{2}\right)^\top H \left(\frac{x_1 - x_0}{\delta_t}\right).$$ -/
theorem midpoint_quadHamiltonian_diff_eq {n : Type*} [Fintype n]
    {H : Matrix n n ℝ} (hH : H.IsSymm) (δt : ℝ) (x₀ x₁ : n → ℝ) :
    (1 / δt) * (quadHamiltonian H x₁ - quadHamiltonian H x₀) =
      ((1 / 2 : ℝ) • (x₁ + x₀)) ⬝ᵥ (H *ᵥ ((1 / δt) • (x₁ - x₀))) := by
  have hcross : x₀ ⬝ᵥ (H *ᵥ x₁) = x₁ ⬝ᵥ (H *ᵥ x₀) := by
    calc x₀ ⬝ᵥ (H *ᵥ x₁) = (Hᵀ *ᵥ x₀) ⬝ᵥ x₁ := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = x₁ ⬝ᵥ (H *ᵥ x₀) := by rw [hH.eq, dotProduct_comm]
  simp only [quadHamiltonian_def, mulVec_smul, mulVec_sub, smul_dotProduct, dotProduct_smul,
    add_dotProduct, dotProduct_sub, smul_eq_mul, hcross]; ring

/-- Unscaled midpoint energy-difference identity for $\delta_t \ne 0$:
$\mathcal{H}(x_1) - \mathcal{H}(x_0)
= \delta_t \cdot \left(\frac{x_1 + x_0}{2}\right)^\top H
\left(\frac{x_1 - x_0}{\delta_t}\right)$. -/
theorem quadHamiltonian_sub_eq_midpoint {n : Type*} [Fintype n]
    {H : Matrix n n ℝ} (hH : H.IsSymm) {δt : ℝ} (hδ : δt ≠ 0) (x₀ x₁ : n → ℝ) :
    quadHamiltonian H x₁ - quadHamiltonian H x₀ =
      δt * (((1 / 2 : ℝ) • (x₁ + x₀)) ⬝ᵥ (H *ᵥ ((1 / δt) • (x₁ - x₀)))) := by
  rw [← midpoint_quadHamiltonian_diff_eq hH δt x₀ x₁, ← mul_assoc, mul_one_div_cancel hδ, one_mul]

section DiscretePassivity
variable {n m : Type*} [Fintype n] [Fintype m]
  {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}

/-- **Exact discrete-time port-Hamiltonian power-balance identity**:
$$\frac{\mathcal{H}(x_1) - \mathcal{H}(x_0)}{\delta_t}
= \left(\frac{y_1 + y_0}{2}\right)^\top \left(\frac{u_1 + u_0}{2}\right)
- \begin{bmatrix} \frac{x_1 + x_0}{2} \\ \frac{u_1 + u_0}{2} \end{bmatrix}^\top
\begin{bmatrix} R & P \\ P^\top & S \end{bmatrix}
\begin{bmatrix} \frac{x_1 + x_0}{2} \\ \frac{u_1 + u_0}{2} \end{bmatrix}.$$ -/
theorem discretePH_power_balance (hH : H.IsSymm) (hJ : Jᵀ = -J) (hN : Nᵀ = -N) {δt : ℝ}
    {x₀ x₁ : n → ℝ} {u₀ u₁ y₀ y₁ : m → ℝ}
    (hstep : SatisfiesDiscretePHStep H J R G P S N δt x₀ x₁ u₀ u₁ y₀ y₁) :
    (1 / δt) * (quadHamiltonian H x₁ - quadHamiltonian H x₀) =
      ((1 / 2 : ℝ) • (y₁ + y₀)) ⬝ᵥ ((1 / 2 : ℝ) • (u₁ + u₀)) -
        Sum.elim ((1 / 2 : ℝ) • (x₁ + x₀)) ((1 / 2 : ℝ) • (u₁ + u₀)) ⬝ᵥ
          (fromBlocks R P Pᵀ S *ᵥ
            Sum.elim ((1 / 2 : ℝ) • (x₁ + x₀)) ((1 / 2 : ℝ) • (u₁ + u₀))) := by
  rw [midpoint_quadHamiltonian_diff_eq hH δt x₀ x₁]
  exact coEnergy_algebraic_balance hJ hN hstep.1 hstep.2

/-- **Discrete-time dissipation inequality**: any implicit-midpoint port-Hamiltonian step satisfies
$\frac{\mathcal{H}(x_1) - \mathcal{H}(x_0)}{\delta_t}
\le \left(\frac{y_1 + y_0}{2}\right)^\top \left(\frac{u_1 + u_0}{2}\right)$. -/
theorem discretePH_dissipation_ineq (hPH : IsCoEnergyPHStructure H J R G P S N) {δt : ℝ}
    {x₀ x₁ : n → ℝ} {u₀ u₁ y₀ y₁ : m → ℝ}
    (hstep : SatisfiesDiscretePHStep H J R G P S N δt x₀ x₁ u₀ u₁ y₀ y₁) :
    (1 / δt) * (quadHamiltonian H x₁ - quadHamiltonian H x₀) ≤
      ((1 / 2 : ℝ) • (y₁ + y₀)) ⬝ᵥ ((1 / 2 : ℝ) • (u₁ + u₀)) := by
  rw [discretePH_power_balance (isSymm_of_posSemidef hPH.posDef_H.posSemidef)
    hPH.skewSymm_J hPH.skewSymm_N hstep]
  have hnn : 0 ≤ Sum.elim ((1 / 2 : ℝ) • (x₁ + x₀)) ((1 / 2 : ℝ) • (u₁ + u₀)) ⬝ᵥ
      (fromBlocks R P Pᵀ S *ᵥ
        Sum.elim ((1 / 2 : ℝ) • (x₁ + x₀)) ((1 / 2 : ℝ) • (u₁ + u₀))) := by
    simpa only [star_trivial] using hPH.posSemidef_block.dotProduct_mulVec_nonneg _
  linarith

/-- Single-step energy increment bound for $\delta_t > 0$:
$\mathcal{H}(x_1) - \mathcal{H}(x_0)
\le \delta_t \cdot \left(\frac{y_1 + y_0}{2}\right)^\top \left(\frac{u_1 + u_0}{2}\right)$. -/
theorem quadHamiltonian_sub_le_of_discretePHStep (hPH : IsCoEnergyPHStructure H J R G P S N)
    {δt : ℝ} (hδ : 0 < δt) {x₀ x₁ : n → ℝ} {u₀ u₁ y₀ y₁ : m → ℝ}
    (hstep : SatisfiesDiscretePHStep H J R G P S N δt x₀ x₁ u₀ u₁ y₀ y₁) :
    quadHamiltonian H x₁ - quadHamiltonian H x₀ ≤
      δt * (((1 / 2 : ℝ) • (y₁ + y₀)) ⬝ᵥ ((1 / 2 : ℝ) • (u₁ + u₀))) := by
  have hineq := mul_le_mul_of_nonneg_left (discretePH_dissipation_ineq hPH hstep) hδ.le
  rwa [← mul_assoc, mul_one_div_cancel hδ.ne', one_mul] at hineq

/-- Unforced discrete-time Lyapunov monotonicity across a single implicit-midpoint step with
$\delta_t > 0$ and zero input ($u_0 = u_1 = 0$):
$\mathcal{H}(x_1) \le \mathcal{H}(x_0)$. -/
theorem quadHamiltonian_le_of_discretePHStep_unforced (hPH : IsCoEnergyPHStructure H J R G P S N)
    {δt : ℝ} (hδ : 0 < δt) {x₀ x₁ : n → ℝ} {y₀ y₁ : m → ℝ}
    (hstep : SatisfiesDiscretePHStep H J R G P S N δt x₀ x₁ 0 0 y₀ y₁) :
    quadHamiltonian H x₁ ≤ quadHamiltonian H x₀ := by
  have hineq := quadHamiltonian_sub_le_of_discretePHStep hPH hδ hstep
  simp only [add_zero, smul_zero, dotProduct_zero, mul_zero] at hineq
  linarith

/-- Unforced discrete-time Lyapunov monotonicity along a constant-step trajectory with
$\delta_t > 0$ and identically zero input:
$\mathcal{H}(x_K) \le \mathcal{H}(x_0)$ for every $K \in \mathbb{N}$. -/
theorem quadHamiltonian_le_of_discretePH_unforced (hPH : IsCoEnergyPHStructure H J R G P S N)
    {δt : ℝ} (hδ : 0 < δt) {x : ℕ → n → ℝ} {y : ℕ → m → ℝ}
    (htraj : SatisfiesDiscretePH H J R G P S N δt x (fun _ ↦ 0) y) (K : ℕ) :
    quadHamiltonian H (x K) ≤ quadHamiltonian H (x 0) := by
  induction K with
  | zero => exact le_rfl
  | succ K ih =>
    exact (quadHamiltonian_le_of_discretePHStep_unforced hPH hδ (htraj K)).trans ih

/-- Pointwise discrete dissipation inequality along a variable-step discrete-time port-Hamiltonian
trajectory. -/
theorem varStepDiscretePH_dissipation_ineq (hPH : IsCoEnergyPHStructure H J R G P S N)
    {δ : ℕ → ℝ} {x : ℕ → n → ℝ} {u y : ℕ → m → ℝ}
    (htraj : SatisfiesVarStepDiscretePH H J R G P S N δ x u y) (i : ℕ) :
    (1 / δ i) * (quadHamiltonian H (x (i + 1)) - quadHamiltonian H (x i)) ≤
      ((1 / 2 : ℝ) • (y (i + 1) + y i)) ⬝ᵥ ((1 / 2 : ℝ) • (u (i + 1) + u i)) :=
  discretePH_dissipation_ineq hPH (htraj i)

/-- Telescoped discrete passivity across $K$ variable time steps $\delta_i > 0$:
$\mathcal{H}(x_K) - \mathcal{H}(x_0) \le \sum_{i=0}^{K-1} \delta_i
\left(\frac{y_{i+1} + y_i}{2}\right)^\top \left(\frac{u_{i+1} + u_i}{2}\right)$. -/
theorem quadHamiltonian_sub_le_sum_of_varStepDiscretePH (hPH : IsCoEnergyPHStructure H J R G P S N)
    {δ : ℕ → ℝ} (hδ : ∀ i : ℕ, 0 < δ i) {x : ℕ → n → ℝ} {u y : ℕ → m → ℝ}
    (htraj : SatisfiesVarStepDiscretePH H J R G P S N δ x u y) (K : ℕ) :
    quadHamiltonian H (x K) - quadHamiltonian H (x 0) ≤
      ∑ i ∈ Finset.range K,
        δ i * (((1 / 2 : ℝ) • (y (i + 1) + y i)) ⬝ᵥ ((1 / 2 : ℝ) • (u (i + 1) + u i))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    linarith [quadHamiltonian_sub_le_of_discretePHStep hPH (hδ K) (htraj K)]

end DiscretePassivity
end DiscreteTimePH

/-! ### 2. SISO $n = 6$ Mass-Spring-Damper benchmark (`sec:msd`) -/

section MassSpringDamper

/-- Six-dimensional Hamiltonian Hessian matrix $\widehat{H}$ of the three-mass, three-spring,
three-damper port-Hamiltonian system. -/
noncomputable def msdHamiltonianMat (m₁ m₂ m₃ k₁ k₂ k₃ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![k₁, 0, -k₁, 0, 0, 0],
      ![0, 1 / m₁, 0, 0, 0, 0],
      ![-k₁, 0, k₁ + k₂, 0, -k₂, 0],
      ![0, 0, 0, 1 / m₂, 0, 0],
      ![0, 0, -k₂, 0, k₂ + k₃, 0],
      ![0, 0, 0, 0, 0, 1 / m₃]]

theorem msdHamiltonianMat_def (m₁ m₂ m₃ k₁ k₂ k₃ : ℝ) :
    msdHamiltonianMat m₁ m₂ m₃ k₁ k₂ k₃ =
      Matrix.of
        ![![k₁, 0, -k₁, 0, 0, 0],
          ![0, 1 / m₁, 0, 0, 0, 0],
          ![-k₁, 0, k₁ + k₂, 0, -k₂, 0],
          ![0, 0, 0, 1 / m₂, 0, 0],
          ![0, 0, -k₂, 0, k₂ + k₃, 0],
          ![0, 0, 0, 0, 0, 1 / m₃]] := by rfl

/-- Six-dimensional skew-symmetric interconnection matrix $\widehat{J}$ of the Mass-Spring-Damper
port-Hamiltonian system. -/
noncomputable def msdSkewMat (m₁ m₂ m₃ k₁ k₂ k₃ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![0, k₁ / m₁, 0, -k₁ / m₂, 0, 0],
      ![-k₁ / m₁, 0, k₁ / m₁, 0, 0, 0],
      ![0, -k₁ / m₁, 0, (k₁ + k₂) / m₂, 0, -k₂ / m₃],
      ![k₁ / m₂, 0, -(k₁ + k₂) / m₂, 0, k₂ / m₂, 0],
      ![0, 0, 0, -k₂ / m₂, 0, (k₂ + k₃) / m₃],
      ![0, 0, k₂ / m₃, 0, -(k₂ + k₃) / m₃, 0]]

theorem msdSkewMat_def (m₁ m₂ m₃ k₁ k₂ k₃ : ℝ) :
    msdSkewMat m₁ m₂ m₃ k₁ k₂ k₃ =
      Matrix.of
        ![![0, k₁ / m₁, 0, -k₁ / m₂, 0, 0],
          ![-k₁ / m₁, 0, k₁ / m₁, 0, 0, 0],
          ![0, -k₁ / m₁, 0, (k₁ + k₂) / m₂, 0, -k₂ / m₃],
          ![k₁ / m₂, 0, -(k₁ + k₂) / m₂, 0, k₂ / m₂, 0],
          ![0, 0, 0, -k₂ / m₂, 0, (k₂ + k₃) / m₃],
          ![0, 0, k₂ / m₃, 0, -(k₂ + k₃) / m₃, 0]] := by rfl

/-- Six-dimensional diagonal dissipation matrix
$\widehat{R} = \mathrm{diag}(0, c_1/m_1^2, 0, c_2/m_2^2, 0, c_3/m_3^2)$. -/
noncomputable def msdDissipationMat (m₁ m₂ m₃ c₁ c₂ c₃ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  diagonal ![0, c₁ / m₁ ^ 2, 0, c₂ / m₂ ^ 2, 0, c₃ / m₃ ^ 2]

theorem msdDissipationMat_def (m₁ m₂ m₃ c₁ c₂ c₃ : ℝ) :
    msdDissipationMat m₁ m₂ m₃ c₁ c₂ c₃ =
      diagonal ![0, c₁ / m₁ ^ 2, 0, c₂ / m₂ ^ 2, 0, c₃ / m₃ ^ 2] := by rfl

/-- Single-input port matrix $\widehat{G} \in \mathbb{R}^{6 \times 1}$ with
$\widehat{G}^\top = \begin{bmatrix} 0 & 1/m_1 & 0 & 0 & 0 & 0 \end{bmatrix}$. -/
noncomputable def msdInputMat (m₁ : ℝ) : Matrix (Fin 6) (Fin 1) ℝ :=
  Matrix.of ![![0], ![1 / m₁], ![0], ![0], ![0], ![0]]

theorem msdInputMat_def (m₁ : ℝ) :
    msdInputMat m₁ = Matrix.of ![![0], ![1 / m₁], ![0], ![0], ![0], ![0]] := by rfl

/-- Explicit transpose $\widehat{G}^\top = \begin{bmatrix} 0 & 1/m_1 & 0 & 0 & 0 & 0 \end{bmatrix}$
of `msdInputMat`. -/
theorem transpose_msdInputMat (m₁ : ℝ) :
    (msdInputMat m₁)ᵀ = Matrix.of ![![0, 1 / m₁, 0, 0, 0, 0]] := by
  ext i j; fin_cases i; fin_cases j <;> rfl

/-- Sum-of-squares decomposition of the Mass-Spring-Damper quadratic form:
$$x^\top \widehat{H} x = k_1 (x_0 - x_2)^2 + k_2 (x_2 - x_4)^2 + k_3 x_4^2
+ \frac{x_1^2}{m_1} + \frac{x_3^2}{m_2} + \frac{x_5^2}{m_3}.$$ -/
theorem dotProduct_mulVec_msdHamiltonianMat (m₁ m₂ m₃ k₁ k₂ k₃ : ℝ) (x : Fin 6 → ℝ) :
    x ⬝ᵥ (msdHamiltonianMat m₁ m₂ m₃ k₁ k₂ k₃ *ᵥ x) =
      k₁ * (x 0 - x 2) ^ 2 + k₂ * (x 2 - x 4) ^ 2 + k₃ * (x 4) ^ 2 +
        (x 1) ^ 2 / m₁ + (x 3) ^ 2 / m₂ + (x 5) ^ 2 / m₃ := by
  simp only [msdHamiltonianMat_def, dotProduct, mulVec, Fin.sum_univ_six, Fin.isValue,
    of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Positive definiteness of `msdHamiltonianMat` for all $m_1, m_2, m_3 > 0$ and
$k_1, k_2, k_3 > 0$. -/
theorem posDef_msdHamiltonianMat {m₁ m₂ m₃ k₁ k₂ k₃ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    (msdHamiltonianMat m₁ m₂ m₃ k₁ k₂ k₃).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [msdHamiltonianMat_def]
  · simp only [star_trivial, dotProduct_mulVec_msdHamiltonianMat]
    have ht1 : 0 ≤ k₁ * (x 0 - x 2) ^ 2 := mul_nonneg hk₁.le (sq_nonneg _)
    have ht2 : 0 ≤ k₂ * (x 2 - x 4) ^ 2 := mul_nonneg hk₂.le (sq_nonneg _)
    have ht3 : 0 ≤ k₃ * (x 4) ^ 2 := mul_nonneg hk₃.le (sq_nonneg _)
    have ht4 : 0 ≤ (x 1) ^ 2 / m₁ := div_nonneg (sq_nonneg _) hm₁.le
    have ht5 : 0 ≤ (x 3) ^ 2 / m₂ := div_nonneg (sq_nonneg _) hm₂.le
    have ht6 : 0 ≤ (x 5) ^ 2 / m₃ := div_nonneg (sq_nonneg _) hm₃.le
    by_contra hle
    push Not at hle
    have hx4 : x 4 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : k₃ * (x 4) ^ 2 = 0)).resolve_left hk₃.ne')
    have hx2 : x 2 = 0 := by
      have h24 : x 2 - x 4 = 0 := sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (by linarith : k₂ * (x 2 - x 4) ^ 2 = 0)).resolve_left hk₂.ne')
      linarith
    have hx0 : x 0 = 0 := by
      have h02 : x 0 - x 2 = 0 := sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (by linarith : k₁ * (x 0 - x 2) ^ 2 = 0)).resolve_left hk₁.ne')
      linarith
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp (by linarith : (x 1) ^ 2 / m₁ = 0)).resolve_right hm₁.ne')
    have hx3 : x 3 = 0 := sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp (by linarith : (x 3) ^ 2 / m₂ = 0)).resolve_right hm₂.ne')
    have hx5 : x 5 = 0 := sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp (by linarith : (x 5) ^ 2 / m₃ = 0)).resolve_right hm₃.ne')
    exact hx (by ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4, hx5])

/-- Skew-symmetry $\widehat{J}^\top = -\widehat{J}$ of `msdSkewMat`. -/
theorem skewSymm_msdSkewMat (m₁ m₂ m₃ k₁ k₂ k₃ : ℝ) :
    (msdSkewMat m₁ m₂ m₃ k₁ k₂ k₃)ᵀ = -msdSkewMat m₁ m₂ m₃ k₁ k₂ k₃ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [msdSkewMat_def] <;> ring

/-- Positive semidefiniteness $\widehat{R} \succeq 0$ of `msdDissipationMat` for $c_1, c_2, c_3
\ge 0$. -/
theorem posSemidef_msdDissipationMat (m₁ m₂ m₃ : ℝ) {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    (msdDissipationMat m₁ m₂ m₃ c₁ c₂ c₃).PosSemidef := by
  rw [msdDissipationMat_def]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  fin_cases i <;> simp [div_nonneg, hc₁, hc₂, hc₃, sq_nonneg]

/-- Full co-energy port-Hamiltonian structure of the six-state SISO Mass-Spring-Damper system for
all $m_1, m_2, m_3 > 0$, $k_1, k_2, k_3 > 0$, and $c_1, c_2, c_3 \ge 0$. -/
theorem isCoEnergyPHStructure_msd {m₁ m₂ m₃ k₁ k₂ k₃ c₁ c₂ c₃ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    IsCoEnergyPHStructure
      (msdHamiltonianMat m₁ m₂ m₃ k₁ k₂ k₃)
      (msdSkewMat m₁ m₂ m₃ k₁ k₂ k₃)
      (msdDissipationMat m₁ m₂ m₃ c₁ c₂ c₃)
      (msdInputMat m₁) 0 0 0 := by
  rw [isCoEnergyPHStructure_iff]
  refine ⟨posDef_msdHamiltonianMat hm₁ hm₂ hm₃ hk₁ hk₂ hk₃,
    skewSymm_msdSkewMat m₁ m₂ m₃ k₁ k₂ k₃, by simp, ?_⟩
  have hR := posSemidef_msdDissipationMat m₁ m₂ m₃ hc₁ hc₂ hc₃
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
      (isSymm_of_posSemidef hR).eq]
    simp only [transpose_zero]
  · simp only [star_trivial]
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    conv_rhs => rw [hz]
    simp only [transpose_zero, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      zero_mulVec, add_zero, sum_elim_dotProduct, dotProduct_zero]
    simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (z ∘ Sum.inl)

/-- Instantiation of `isCoEnergyPHStructure_msd` at the numerical benchmark parameters
$m_1 = m_2 = m_3 = 4$, $k_1 = k_2 = k_3 = 4$, and $c_1 = c_2 = c_3 = 1$. -/
theorem isCoEnergyPHStructure_msd_benchmark :
    IsCoEnergyPHStructure
      (msdHamiltonianMat 4 4 4 4 4 4)
      (msdSkewMat 4 4 4 4 4 4)
      (msdDissipationMat 4 4 4 1 1 1)
      (msdInputMat 4) 0 0 0 :=
  isCoEnergyPHStructure_msd (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Invertibility of the implicit-midpoint matrix at $\delta_t = 1 / 25$ for the $n = 6$
Mass-Spring-Damper benchmark. -/
theorem isUnit_midpoint_msd_benchmark :
    IsUnit ((1 / (1 / 25 : ℝ)) • msdHamiltonianMat 4 4 4 4 4 4 -
      (1 / 2 : ℝ) • (msdSkewMat 4 4 4 4 4 4 - msdDissipationMat 4 4 4 1 1 1)) :=
  isUnit_midpoint_pencil
    isCoEnergyPHStructure_msd_benchmark.posDef_H
    isCoEnergyPHStructure_msd_benchmark.skewSymm_J
    isCoEnergyPHStructure_msd_benchmark.posSemidef_R
    (by norm_num)

/-- SISO Mass-Spring-Damper training input $u(t) = \exp(-t / 2)\sin(t^2)$. -/
noncomputable def msdTrainingInput (t : ℝ) : Fin 1 → ℝ :=
  ![Real.exp (-t / 2) * Real.sin (t ^ 2)]

theorem msdTrainingInput_def (t : ℝ) :
    msdTrainingInput t = ![Real.exp (-t / 2) * Real.sin (t ^ 2)] := by rfl

/-- MIMO two-input Mass-Spring-Damper input matrix $\widehat{G}_{\mathrm{MIMO}} \in \mathbb{R}^{6
\times 2}$ applying $u_1$ to $m_1$ and $u_2$ to $m_2$. -/
noncomputable def msdMIMOInputMat (m₁ m₂ : ℝ) : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![1 / m₁, 0], ![0, 0], ![0, 1 / m₂], ![0, 0], ![0, 0]]

theorem msdMIMOInputMat_def (m₁ m₂ : ℝ) :
    msdMIMOInputMat m₁ m₂ =
      Matrix.of ![![0, 0], ![1 / m₁, 0], ![0, 0], ![0, 1 / m₂], ![0, 0], ![0, 0]] := by rfl

/-- MIMO Mass-Spring-Damper training input
$u_1(t) = \exp(-t / 2)\sin(t^2)$, $u_2(t) = \exp(-t / 2)\cos(t^2)$. -/
noncomputable def msdMIMOTrainingInput (t : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-t / 2) * Real.sin (t ^ 2), Real.exp (-t / 2) * Real.cos (t ^ 2)]

theorem msdMIMOTrainingInput_def (t : ℝ) :
    msdMIMOTrainingInput t =
      ![Real.exp (-t / 2) * Real.sin (t ^ 2), Real.exp (-t / 2) * Real.cos (t ^ 2)] := by rfl

/-- Full co-energy port-Hamiltonian structure for the two-input MIMO Mass-Spring-Damper realization
with $m_1, m_2, m_3 > 0$, $k_1, k_2, k_3 > 0$, and $c_1, c_2, c_3 \ge 0$. -/
theorem isCoEnergyPHStructure_msd_mimo {m₁ m₂ m₃ k₁ k₂ k₃ c₁ c₂ c₃ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) :
    IsCoEnergyPHStructure
      (msdHamiltonianMat m₁ m₂ m₃ k₁ k₂ k₃)
      (msdSkewMat m₁ m₂ m₃ k₁ k₂ k₃)
      (msdDissipationMat m₁ m₂ m₃ c₁ c₂ c₃)
      (msdMIMOInputMat m₁ m₂) 0 0 0 := by
  rw [isCoEnergyPHStructure_iff]
  refine ⟨posDef_msdHamiltonianMat hm₁ hm₂ hm₃ hk₁ hk₂ hk₃,
    skewSymm_msdSkewMat m₁ m₂ m₃ k₁ k₂ k₃, by simp, ?_⟩
  have hR := posSemidef_msdDissipationMat m₁ m₂ m₃ hc₁ hc₂ hc₃
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
      (isSymm_of_posSemidef hR).eq]
    simp only [transpose_zero]
  · simp only [star_trivial]
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    conv_rhs => rw [hz]
    simp only [transpose_zero, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      zero_mulVec, add_zero, sum_elim_dotProduct, dotProduct_zero]
    simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (z ∘ Sum.inl)

end MassSpringDamper

/-! ### 3. Concrete non-degenerate `Fin 2` witnesses -/

section DiscreteWitnesses

private lemma isCoEnergyPHStructure_witness_zero_block :
    IsCoEnergyPHStructure (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 0 := by
  rw [isCoEnergyPHStructure_iff]
  refine ⟨Matrix.PosDef.one, by simp, by simp, ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [fromBlocks_transpose]
  · simp only [star_trivial]
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    conv_rhs => rw [hz]
    simp only [transpose_zero, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      one_mulVec, zero_mulVec, add_zero, sum_elim_dotProduct, dotProduct_zero]
    exact dotProduct_self_star_nonneg (z ∘ Sum.inl)

/-- Positive `[Nontrivial]` `Fin 2` witness for `SatisfiesDiscretePHStep` at $\delta_t = 1$ with
distinct states $x_0 \ne x_1$ and nonzero input and output. -/
theorem satisfiesDiscretePHStep_witness_fin_two :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    SatisfiesDiscretePHStep (1 : Matrix (Fin 2) (Fin 2) ℝ) J 1 1 0 0 0 1
      ![2, 0] ![0, -2] ![0, 0] ![0, -4] ![2, 0] ![0, -2] := by
  dsimp only
  rw [satisfiesDiscretePHStep_iff]
  constructor <;> (ext i; fin_cases i <;>
    simp [one_mulVec, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num)

/-- Negative `[Nontrivial]` `Fin 2` witness refuting `SatisfiesDiscretePHStep` at $\delta_t = 1$. -/
theorem not_satisfiesDiscretePHStep_witness_fin_two :
    ¬ SatisfiesDiscretePHStep (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 1 0 0 0 1
      ![1, 0] ![1, 0] ![0, 0] ![0, 0] ![0, 0] ![0, 0] := by
  rw [satisfiesDiscretePHStep_iff]
  rintro ⟨h1, _⟩
  have h0 := congrFun h1 0
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0

/-- Concrete non-degenerate `Fin 2` constant-step trajectory witness for `SatisfiesDiscretePH`
with $H = R = I_2$, $J = G = P = S = N = 0$, $\delta_t = 1$, and decaying state
$x_i = (1 / 3)^i [1, 0]^\top$. -/
theorem satisfiesDiscretePH_witness_fin_two :
    let x : ℕ → Fin 2 → ℝ := fun i ↦ (1 / 3 : ℝ) ^ i • (![1, 0] : Fin 2 → ℝ)
    let u : ℕ → Fin 2 → ℝ := fun _ ↦ 0
    let y : ℕ → Fin 2 → ℝ := fun _ ↦ 0
    let Z : Matrix (Fin 2) (Fin 2) ℝ := 0
    IsCoEnergyPHStructure (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 Z Z Z Z ∧
      SatisfiesDiscretePH (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 Z Z Z Z 1 x u y ∧
      x 0 ≠ x 1 := by
  dsimp only
  refine ⟨isCoEnergyPHStructure_witness_zero_block, fun i ↦ ?_, ?_⟩
  · rw [satisfiesDiscretePHStep_iff]
    refine ⟨?_, by simp⟩
    simp only [one_mulVec, zero_sub, neg_mulVec, zero_mulVec, add_zero]
    ext j
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, pow_succ]
    ring
  · intro h
    have h0 := congrFun h 0
    simp only [pow_zero, pow_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    norm_num at h0

/-- Concrete non-degenerate `Fin 2` variable-step trajectory witness for
`SatisfiesVarStepDiscretePH` with non-constant positive step sizes $\delta_i = i + 1$ and
recursively defined decaying state trajectory. -/
theorem satisfiesVarStepDiscretePH_witness_fin_two :
    let δ : ℕ → ℝ := fun i ↦ (i : ℝ) + 1
    let x : ℕ → Fin 2 → ℝ :=
      Nat.rec ![1, 0] fun i acc ↦ ((2 - ((i : ℝ) + 1)) / (2 + ((i : ℝ) + 1))) • acc
    let u : ℕ → Fin 2 → ℝ := fun _ ↦ 0
    let y : ℕ → Fin 2 → ℝ := fun _ ↦ 0
    let Z : Matrix (Fin 2) (Fin 2) ℝ := 0
    IsCoEnergyPHStructure (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 Z Z Z Z ∧
      SatisfiesVarStepDiscretePH (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 Z Z Z Z δ x u y ∧
      (∀ i : ℕ, 0 < δ i) ∧ δ 0 ≠ δ 1 ∧ x 0 ≠ x 1 := by
  dsimp only
  refine ⟨isCoEnergyPHStructure_witness_zero_block, fun i ↦ ?_, fun i ↦ by positivity,
    by norm_num, ?_⟩
  · rw [satisfiesDiscretePHStep_iff]
    refine ⟨?_, by simp⟩
    simp only [one_mulVec, zero_sub, neg_mulVec, zero_mulVec, add_zero]
    ext j
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    set d : ℝ := (i : ℝ) + 1
    have hd : d ≠ 0 := by positivity
    have hd2 : 2 + d ≠ 0 := by positivity
    generalize Nat.rec (motive := fun _ ↦ Fin 2 → ℝ) ![1, 0]
      (fun i acc ↦ ((2 - ((i : ℝ) + 1)) / (2 + ((i : ℝ) + 1))) • acc) i j = v
    field_simp
    ring
  · intro h
    have h0 := congrFun h 0
    simp only [Nat.rec_zero, Matrix.cons_val_zero] at h0
    norm_num at h0

end DiscreteWitnesses

end Papers.arxiv_2204_13474
