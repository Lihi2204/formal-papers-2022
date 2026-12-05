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

public import PaperLib.Geometry.Riemannian.WeightedStiefel
public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian

/-!
# Continuous-Time Linear Time-Invariant Port-Hamiltonian Systems

Formalizes Section 1 (`eqn:LTI`, `eqn:Hamiltonian`, `eqn:dissipationInequality`,
`eqn:weightedFrobeniusNorm`) and the continuous-time part of Section 2.2 (`def:ltiPH`,
`eqn:pHsystem`, `eq:pHSystem`, `eq:pHSystem2`) of Riccardo Morandin, Jonas Nicodemus, and
Benjamin Unger, *Port-Hamiltonian dynamic mode decomposition* (`arXiv:2204.13474v2`):

1. **Section 1 — Weighted Frobenius seminorm bridges, quadratic Hamiltonian, and LTI dynamics**:
   - Trace and Gram-weight Frobenius identities for `WeightedStiefel.weightedFrobNorm`, including
     `WeightedStiefel.weightedFrobNorm (T * Tᵀ) E = ‖Tᵀ * E‖`.
   - Quadratic Hamiltonian `Papers.arxiv_2204_13474.quadHamiltonian`, positive semidefinite
     nonnegativity, positive definite strict positivity and definiteness, Fréchet derivative, and
     chain-rule time derivative along differentiable state curves.
   - Continuous-time LTI realization predicate `Papers.arxiv_2204_13474.SatisfiesLTISystem`.
2. **Section 2.2 — Continuous-time descriptor and co-energy LTI port-Hamiltonian systems**:
   - Descriptor LTI port-Hamiltonian structure `Papers.arxiv_2204_13474.IsDescriptorLtiPH` and
     state-output equation `Papers.arxiv_2204_13474.SatisfiesDescriptorPH`, nonsingularity
     `IsUnit E` and `IsUnit Q`, and transposed identity `Qᵀ * E = H` from `H.PosDef` and
     `H = Eᵀ * Q`.
   - Exact equivalence between `fromBlocks A B (-C) (-D) = J - R` and the partitioned
     representation `(J₀, R₀, G, P, S, N)` (`eq:pHSystem`), with explicit block projections.
   - Co-energy structure `Papers.arxiv_2204_13474.IsCoEnergyPHStructure`, bridge to
     `Dynamics.IsLinearPortHamiltonian`, congruence invariance, exact equivalence between `(2.5)`
     and `(2.6)` (`eq:pHSystem2`), instantaneous and integral Willems dissipation inequalities,
     unforced Lyapunov monotonicity (`u = 0`), power-conserving skew-symmetric interconnection,
     converse port-Hamiltonian realization for a prescribed quadratic Hamiltonian, and
     `Fin 2` structural and trajectory witnesses.

## Main declarations

- **Section 1**: `Papers.arxiv_2204_13474.weightedFrobNorm_eq_sqrt_trace`,
  `Papers.arxiv_2204_13474.weightedFrobNormSq_mul_transpose_self`,
  `Papers.arxiv_2204_13474.weightedFrobNorm_mul_transpose_self`,
  `Papers.arxiv_2204_13474.quadHamiltonian` (`_nonneg`, `_pos_of_ne_zero`, `_pos_iff`,
  `_eq_zero_iff`, `hasFDerivAt_quadHamiltonian`, `hasDerivAt_quadHamiltonian`), and
  `Papers.arxiv_2204_13474.SatisfiesLTISystem`.
- **Section 2.2 (Continuous-time)**: `Papers.arxiv_2204_13474.IsDescriptorLtiPH`
  (`.transpose_mul_eq`, `.isUnit_E`, `.isUnit_Q`, `_iff_exists_blocks`),
  `Papers.arxiv_2204_13474.SatisfiesDescriptorPH` (`_iff_eq`, `_iff_satisfiesLTISystem`,
  `_iff_block_eq`), `Papers.arxiv_2204_13474.descriptor_block_projections`,
  `Papers.arxiv_2204_13474.fromBlocks_eq_sub_iff_exists_blocks`,
  `Papers.arxiv_2204_13474.IsCoEnergyPHStructure` (`.isLinearPortHamiltonian`,
  `_congruence`, `_of_descriptor`, `_interconnect`),
  `Papers.arxiv_2204_13474.SatisfiesCoEnergyPH`,
  `Papers.arxiv_2204_13474.descriptor_block_eq_iff_coEnergy_eq`,
  `Papers.arxiv_2204_13474.descriptorPH_power_balance`,
  `Papers.arxiv_2204_13474.descriptorPH_dissipation_ineq`,
  `Papers.arxiv_2204_13474.quadHamiltonian_sub_le_integral_of_descriptorPH`,
  `Papers.arxiv_2204_13474.quadHamiltonian_le_of_descriptorPH_unforced`,
  `Papers.arxiv_2204_13474.coEnergyPH_power_balance`,
  `Papers.arxiv_2204_13474.coEnergyPH_dissipation_ineq`,
  `Papers.arxiv_2204_13474.quadHamiltonian_sub_le_integral_of_coEnergyPH`,
  `Papers.arxiv_2204_13474.quadHamiltonian_le_of_coEnergyPH_unforced`,
  `Papers.arxiv_2204_13474.power_conserving_feedback_supply_eq_zero`,
  `Papers.arxiv_2204_13474.quadHamiltonian_add_le_of_coEnergyPH_interconnect`,
  `Papers.arxiv_2204_13474.satisfiesCoEnergyPH_of_satisfiesLTISystem`, and
  `Papers.arxiv_2204_13474.exists_isCoEnergyPHStructure_of_dissipation_ineq`.
- **Witnesses**: `Papers.arxiv_2204_13474.isDescriptorLtiPH_witness_fin_two`,
  `Papers.arxiv_2204_13474.not_isDescriptorLtiPH_witness_fin_two`,
  `Papers.arxiv_2204_13474.isCoEnergyPHStructure_witness_fin_two`,
  `Papers.arxiv_2204_13474.not_isCoEnergyPHStructure_witness_fin_two`,
  `Papers.arxiv_2204_13474.satisfiesLTISystem_trajectory_witness_fin_two`,
  `Papers.arxiv_2204_13474.satisfiesDescriptorPH_trajectory_witness_fin_two`, and
  `Papers.arxiv_2204_13474.satisfiesCoEnergyPH_trajectory_witness_fin_two`.

## Source correspondence (`MorNU22.tex`)

- `\label{eqn:LTI}` (lines 130–136): `Papers.arxiv_2204_13474.SatisfiesLTISystem`.
- `\label{eqn:Hamiltonian}` (lines 140–142): `Papers.arxiv_2204_13474.quadHamiltonian` and
  positivity, definiteness, and derivative lemmas.
- `\label{eqn:dissipationInequality}` & passivity/Lyapunov/interconnection properties
  (lines 145–150, 259–260): descriptor and co-energy power balances, dissipation inequalities,
  integral passivity, unforced Lyapunov monotonicity, skew-symmetric interconnection
  (`isCoEnergyPHStructure_interconnect`, `quadHamiltonian_add_le_of_coEnergyPH_interconnect`),
  and converse realization (`exists_isCoEnergyPHStructure_of_dissipation_ineq`).
- `\label{eqn:weightedFrobeniusNorm}` (lines 186–188):
  `weightedFrobNorm_eq_sqrt_trace`, `weightedFrobNormSq_mul_transpose_self`,
  `weightedFrobNorm_mul_transpose_self`.
- `\label{def:ltiPH}`, `\label{eqn:pHsystem}` (lines 245–257): `IsDescriptorLtiPH`,
  `SatisfiesDescriptorPH`, and nonsingularity/transposed factorization lemmas.
- `\label{eq:pHSystem}`, `\label{eq:pHOutput}` (lines 263–276):
  `descriptor_block_projections`, `fromBlocks_eq_sub_iff_exists_blocks`,
  `isDescriptorLtiPH_iff_exists_blocks`, `satisfiesDescriptorPH_iff_block_eq`.
- `\label{eq:pHSystem2}`, `\label{eq:pHOutput2}` (lines 279–299):
  `IsCoEnergyPHStructure`, `SatisfiesCoEnergyPH`, `isCoEnergyPHStructure_congruence`,
  `isCoEnergyPHStructure_of_descriptor`, `descriptor_block_eq_iff_coEnergy_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_13474

open Matrix MeasureTheory intervalIntegral
open scoped Matrix

/-! ### 1. Weighted Frobenius seminorm bridges, quadratic Hamiltonian, and LTI realization -/

section WeightedFrobBridges
variable {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]

/-- Trace formula $\|A\|_\Omega = \sqrt{\mathrm{tr}(A^\top \Omega A)}$ for the $\Omega$-weighted
Frobenius seminorm. -/
theorem weightedFrobNorm_eq_sqrt_trace (Ω : Matrix n n ℝ) (A : Matrix n k ℝ) :
    WeightedStiefel.weightedFrobNorm Ω A = √((Aᵀ * Ω * A).trace) := by
  rw [WeightedStiefel.weightedFrobNorm_def, WeightedStiefel.weightedFrobNormSq_def,
    WeightedStiefel.weightedFrobInner_def]

open scoped Matrix.Norms.Frobenius in
/-- Squared Gram-weighted Frobenius identity $\|E\|_{T T^\top}^2 = \|T^\top E\|_F^2$. -/
theorem weightedFrobNormSq_mul_transpose_self (T : Matrix n m ℝ) (E : Matrix n k ℝ) :
    WeightedStiefel.weightedFrobNormSq (T * Tᵀ) E = ‖Tᵀ * E‖ ^ 2 := by
  have hT : T * Tᵀ = (Tᵀ)ᵀ * Tᵀ := by rw [Matrix.transpose_transpose]
  rw [hT, WeightedStiefel.weightedFrobNormSq_transpose_mul_self]

open scoped Matrix.Norms.Frobenius in
/-- Gram-weighted Frobenius identity $\|E\|_{T T^\top} = \|T^\top E\|_F$. -/
theorem weightedFrobNorm_mul_transpose_self (T : Matrix n m ℝ) (E : Matrix n k ℝ) :
    WeightedStiefel.weightedFrobNorm (T * Tᵀ) E = ‖Tᵀ * E‖ := by
  have hT : T * Tᵀ = (Tᵀ)ᵀ * Tᵀ := by rw [Matrix.transpose_transpose]
  rw [hT, WeightedStiefel.weightedFrobNorm_transpose_mul_self]

end WeightedFrobBridges

section QuadHamiltonianAndLTI
variable {n : Type*} [Fintype n]

/-- Quadratic Hamiltonian energy functional $\mathcal{H}(x) = \frac{1}{2} x^\top H x$. -/
noncomputable def quadHamiltonian (H : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x))

theorem quadHamiltonian_def (H : Matrix n n ℝ) (x : n → ℝ) :
    quadHamiltonian H x = (1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x)) := by rfl

@[grind =] theorem quadHamiltonian_apply (H : Matrix n n ℝ) (x : n → ℝ) :
    quadHamiltonian H x = (1 / 2 : ℝ) * (x ⬝ᵥ (H *ᵥ x)) := by rfl

@[simp, grind =] theorem quadHamiltonian_zero (H : Matrix n n ℝ) :
    quadHamiltonian H 0 = 0 := by simp [quadHamiltonian_def]

@[simp] theorem quadHamiltonian_zero_left (x : n → ℝ) :
    quadHamiltonian (0 : Matrix n n ℝ) x = 0 := by simp [quadHamiltonian_def]

@[simp] theorem quadHamiltonian_neg (H : Matrix n n ℝ) (x : n → ℝ) :
    quadHamiltonian H (-x) = quadHamiltonian H x := by
  simp only [quadHamiltonian_def, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

@[simp] theorem quadHamiltonian_smul (H : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) :
    quadHamiltonian H (c • x) = c ^ 2 * quadHamiltonian H x := by
  simp only [quadHamiltonian_def, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

/-- Nonnegativity $0 \le \mathcal{H}(x)$ of `quadHamiltonian H` for $H \succeq 0$. -/
theorem quadHamiltonian_nonneg {H : Matrix n n ℝ} (hH : H.PosSemidef) (x : n → ℝ) :
    0 ≤ quadHamiltonian H x := by
  rw [quadHamiltonian_def]
  exact mul_nonneg (by norm_num) (by simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg x)

/-- Strict positivity $0 < \mathcal{H}(x)$ of `quadHamiltonian H` for $H \succ 0$ and $x \ne 0$. -/
theorem quadHamiltonian_pos_of_ne_zero {H : Matrix n n ℝ} (hH : H.PosDef) {x : n → ℝ}
    (hx : x ≠ 0) : 0 < quadHamiltonian H x := by
  rw [quadHamiltonian_def]
  exact mul_pos (by norm_num) (by simpa only [star_trivial] using hH.dotProduct_mulVec_pos hx)

/-- Strict positivity characterization $0 < \mathcal{H}(x) \iff x \ne 0$ under $H \succ 0$. -/
theorem quadHamiltonian_pos_iff {H : Matrix n n ℝ} (hH : H.PosDef) {x : n → ℝ} :
    0 < quadHamiltonian H x ↔ x ≠ 0 :=
  ⟨fun hpos hx ↦ lt_irrefl (0 : ℝ) (by rwa [hx, quadHamiltonian_zero] at hpos),
    quadHamiltonian_pos_of_ne_zero hH⟩

/-- Definiteness characterization $\mathcal{H}(x) = 0 \iff x = 0$ under $H \succ 0$. -/
theorem quadHamiltonian_eq_zero_iff {H : Matrix n n ℝ} (hH : H.PosDef) {x : n → ℝ} :
    quadHamiltonian H x = 0 ↔ x = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (quadHamiltonian_pos_of_ne_zero hH hne).ne' h0,
    fun hx ↦ hx ▸ quadHamiltonian_zero H⟩

/-- Fréchet derivative of `quadHamiltonian H` for symmetric $H$ is
`Dynamics.dotProductCLM (H *ᵥ x)`. -/
theorem hasFDerivAt_quadHamiltonian {H : Matrix n n ℝ} (hH : H.IsSymm) (x : n → ℝ) :
    HasFDerivAt (quadHamiltonian H) (Dynamics.dotProductCLM (H *ᵥ x)) x :=
  Dynamics.hasFDerivAt_quadraticForm hH.eq x

/-- Chain-rule time derivative $\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{H}(x(t))
= x(t)^\top H \dot{x}(t)$ along a differentiable curve $x : \mathbb{R} \to (n \to \mathbb{R})$. -/
theorem hasDerivAt_quadHamiltonian {H : Matrix n n ℝ} (hH : H.IsSymm)
    {x : ℝ → n → ℝ} {v : n → ℝ} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ quadHamiltonian H (x s)) (x t ⬝ᵥ (H *ᵥ v)) t := by
  have hsym : (H *ᵥ x t) ⬝ᵥ v = x t ⬝ᵥ (H *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH.eq]
  rw [← hsym]
  exact Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM hx
    (hasFDerivAt_quadHamiltonian hH (x t))

/-- Pointwise state-output relation $\dot{x} = A x + B u$ and $y = C x + D u$ of an LTI system. -/
def SatisfiesLTISystem {m p : Type*} [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (x x' : n → ℝ) (u : m → ℝ) (y : p → ℝ) : Prop :=
  x' = A *ᵥ x + B *ᵥ u ∧ y = C *ᵥ x + D *ᵥ u

theorem satisfiesLTISystem_def {m p : Type*} [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (x x' : n → ℝ) (u : m → ℝ) (y : p → ℝ) :
    SatisfiesLTISystem A B C D x x' u y ↔ x' = A *ᵥ x + B *ᵥ u ∧ y = C *ᵥ x + D *ᵥ u := Iff.rfl

@[simp, grind =] theorem satisfiesLTISystem_iff {m p : Type*} [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {x x' : n → ℝ} {u : m → ℝ} {y : p → ℝ} :
    SatisfiesLTISystem A B C D x x' u y ↔ x' = A *ᵥ x + B *ᵥ u ∧ y = C *ᵥ x + D *ᵥ u := Iff.rfl

end QuadHamiltonianAndLTI

/-! ### 2. Continuous-time descriptor and co-energy LTI port-Hamiltonian systems -/

section ContinuousTimePH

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

/-- Structural predicate for a continuous-time descriptor LTI port-Hamiltonian system:
$H \succ 0$, $H = E^\top Q$, $\mathcal{J}^\top = -\mathcal{J}$, $\mathcal{R} \succeq 0$, and
$\begin{bmatrix} A & B \\ -C & -D \end{bmatrix} = \mathcal{J} - \mathcal{R}$. -/
def IsDescriptorLtiPH {n m : Type*} [Fintype n]
    (H E Q A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (J R : Matrix (n ⊕ m) (n ⊕ m) ℝ) : Prop :=
  H.PosDef ∧ H = Eᵀ * Q ∧ Jᵀ = -J ∧ R.PosSemidef ∧ fromBlocks A B (-C) (-D) = J - R

theorem isDescriptorLtiPH_def {n m : Type*} [Fintype n]
    (H E Q A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (J R : Matrix (n ⊕ m) (n ⊕ m) ℝ) :
    IsDescriptorLtiPH H E Q A B C D J R ↔
      H.PosDef ∧ H = Eᵀ * Q ∧ Jᵀ = -J ∧ R.PosSemidef ∧ fromBlocks A B (-C) (-D) = J - R := Iff.rfl

@[simp, grind =] theorem isDescriptorLtiPH_iff {n m : Type*} [Fintype n]
    {H E Q A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R : Matrix (n ⊕ m) (n ⊕ m) ℝ} :
    IsDescriptorLtiPH H E Q A B C D J R ↔
      H.PosDef ∧ H = Eᵀ * Q ∧ Jᵀ = -J ∧ R.PosSemidef ∧ fromBlocks A B (-C) (-D) = J - R := Iff.rfl

/-- Descriptor port-Hamiltonian state-output relation
$\begin{bmatrix} A & B \\ C & D \end{bmatrix} \begin{bmatrix} Q x \\ u \end{bmatrix}
= \begin{bmatrix} E \dot{x} \\ y \end{bmatrix}$. -/
def SatisfiesDescriptorPH {n m : Type*} [Fintype n] [Fintype m]
    (E Q A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (x x' : n → ℝ) (u y : m → ℝ) : Prop :=
  fromBlocks A B C D *ᵥ Sum.elim (Q *ᵥ x) u = Sum.elim (E *ᵥ x') y

theorem satisfiesDescriptorPH_def {n m : Type*} [Fintype n] [Fintype m]
    (E Q A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (x x' : n → ℝ) (u y : m → ℝ) :
    SatisfiesDescriptorPH E Q A B C D x x' u y ↔
      fromBlocks A B C D *ᵥ Sum.elim (Q *ᵥ x) u = Sum.elim (E *ᵥ x') y := Iff.rfl

@[simp, grind =] theorem satisfiesDescriptorPH_iff {n m : Type*} [Fintype n] [Fintype m]
    {E Q A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {x x' : n → ℝ} {u y : m → ℝ} :
    SatisfiesDescriptorPH E Q A B C D x x' u y ↔
      fromBlocks A B C D *ᵥ Sum.elim (Q *ᵥ x) u = Sum.elim (E *ᵥ x') y := Iff.rfl

/-- Componentwise characterization of `SatisfiesDescriptorPH`:
$E \dot{x} = A Q x + B u$ and $y = C Q x + D u$. -/
theorem satisfiesDescriptorPH_iff_eq {n m : Type*} [Fintype n] [Fintype m]
    {E Q A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {x x' : n → ℝ} {u y : m → ℝ} :
    SatisfiesDescriptorPH E Q A B C D x x' u y ↔
      E *ᵥ x' = A *ᵥ (Q *ᵥ x) + B *ᵥ u ∧ y = C *ᵥ (Q *ᵥ x) + D *ᵥ u := by
  rw [satisfiesDescriptorPH_iff, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact ⟨fun h ↦ ⟨(congrArg (· ∘ Sum.inl) h).symm, (congrArg (· ∘ Sum.inr) h).symm⟩,
    fun ⟨h1, h2⟩ ↦ by ext (i | j); exacts [(congrFun h1 i).symm, (congrFun h2 j).symm]⟩

/-- Transposed factorization identity: if $H \succ 0$ and $H = E^\top Q$, then $Q^\top E = H$. -/
theorem transpose_mul_eq_of_posDef_eq_transpose_mul {n : Type*} [Fintype n]
    {H E Q : Matrix n n ℝ} (hH : H.PosDef) (hfac : H = Eᵀ * Q) : Qᵀ * E = H := by
  have hsym : Hᵀ = H := isSymm_of_posSemidef hH.posSemidef
  calc Qᵀ * E = (Eᵀ * Q)ᵀ := by rw [transpose_mul, transpose_transpose]
    _ = H := by rw [← hfac, hsym]

/-- Nonsingularity of $E$ from $H = E^\top Q$ with $H \succ 0$. -/
theorem isUnit_left_of_posDef_eq_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {H E Q : Matrix n n ℝ} (hH : H.PosDef) (hfac : H = Eᵀ * Q) : IsUnit E := by
  have hdet : E.det * Q.det ≠ 0 := by
    have hHne : H.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
    rwa [hfac, det_mul, det_transpose] at hHne
  exact (Matrix.isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hdet).1)

/-- Nonsingularity of $Q$ from $H = E^\top Q$ with $H \succ 0$. -/
theorem isUnit_right_of_posDef_eq_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {H E Q : Matrix n n ℝ} (hH : H.PosDef) (hfac : H = Eᵀ * Q) : IsUnit Q := by
  have hdet : E.det * Q.det ≠ 0 := by
    have hHne : H.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
    rwa [hfac, det_mul, det_transpose] at hHne
  exact (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hdet).2)

/-- In any descriptor LTI port-Hamiltonian system, $Q^\top E = H$. -/
theorem IsDescriptorLtiPH.transpose_mul_eq {n m : Type*} [Fintype n]
    {H E Q A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R : Matrix (n ⊕ m) (n ⊕ m) ℝ} (h : IsDescriptorLtiPH H E Q A B C D J R) : Qᵀ * E = H :=
  transpose_mul_eq_of_posDef_eq_transpose_mul h.1 h.2.1

/-- In any descriptor LTI port-Hamiltonian system, $E$ is invertible. -/
theorem IsDescriptorLtiPH.isUnit_E {n m : Type*} [Fintype n] [DecidableEq n]
    {H E Q A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R : Matrix (n ⊕ m) (n ⊕ m) ℝ} (h : IsDescriptorLtiPH H E Q A B C D J R) : IsUnit E :=
  isUnit_left_of_posDef_eq_transpose_mul h.1 h.2.1

/-- In any descriptor LTI port-Hamiltonian system, $Q$ is invertible. -/
theorem IsDescriptorLtiPH.isUnit_Q {n m : Type*} [Fintype n] [DecidableEq n]
    {H E Q A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R : Matrix (n ⊕ m) (n ⊕ m) ℝ} (h : IsDescriptorLtiPH H E Q A B C D J R) : IsUnit Q :=
  isUnit_right_of_posDef_eq_transpose_mul h.1 h.2.1

/-- Equivalence between `SatisfiesDescriptorPH` and `SatisfiesLTISystem` with matrices
$(E^{-1} A Q, E^{-1} B, C Q, D)$ whenever $E$ is nonsingular. -/
theorem satisfiesDescriptorPH_iff_satisfiesLTISystem {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {E Q A : Matrix n n ℝ} (hE : IsUnit E)
    (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (x x' : n → ℝ) (u y : m → ℝ) :
    SatisfiesDescriptorPH E Q A B C D x x' u y ↔
      SatisfiesLTISystem (E⁻¹ * A * Q) (E⁻¹ * B) (C * Q) D x x' u y := by
  have hEdet : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hE
  rw [satisfiesDescriptorPH_iff_eq, satisfiesLTISystem_iff]
  refine and_congr ?_ (by simp only [mulVec_mulVec])
  constructor
  · intro hx'
    calc x' = (E⁻¹ * E) *ᵥ x' := by rw [Matrix.nonsing_inv_mul E hEdet, one_mulVec]
      _ = E⁻¹ *ᵥ (A *ᵥ (Q *ᵥ x) + B *ᵥ u) := by rw [← mulVec_mulVec, hx']
      _ = (E⁻¹ * A * Q) *ᵥ x + (E⁻¹ * B) *ᵥ u := by
          simp only [mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
  · intro hx'
    calc E *ᵥ x' = E *ᵥ ((E⁻¹ * A * Q) *ᵥ x + (E⁻¹ * B) *ᵥ u) := by rw [hx']
      _ = (E * E⁻¹) *ᵥ (A *ᵥ (Q *ᵥ x) + B *ᵥ u) := by
          simp only [mulVec_add, mulVec_mulVec, Matrix.mul_assoc]
      _ = A *ᵥ (Q *ᵥ x) + B *ᵥ u := by rw [Matrix.mul_nonsing_inv E hEdet, one_mulVec]

/-- Uniqueness of the skew-symmetric / symmetric splitting $M = J - R$: if $J^\top = -J$ and $R$
is symmetric, then $J = \mathrm{skew}(M)$ and $R = -\mathrm{sym}(M)$. -/
theorem eq_skewPart_and_neg_symPart_of_sub {k : Type*} {M J R : Matrix k k ℝ}
    (hJ : Jᵀ = -J) (hR : R.IsSymm) (hM : M = J - R) :
    J = Matrix.skewPart M ∧ R = -Matrix.symPart M := by
  subst hM
  rw [Matrix.skewPart_sub, (Matrix.skewPart_eq_self_iff J).mpr hJ,
    (Matrix.skewPart_eq_zero_iff R).mpr hR, sub_zero,
    Matrix.symPart_sub, (Matrix.symPart_eq_zero_iff J).mpr hJ,
    (Matrix.symPart_eq_self_iff R).mpr hR, zero_sub, neg_neg]
  exact ⟨rfl, rfl⟩

/-- Explicit block projections extracting $(J_0, R_0, G, P, S, N)$ from
$\mathcal{J}^\top = -\mathcal{J}$, $\mathcal{R} \succeq 0$, and
$\begin{bmatrix} A & B \\ -C & -D \end{bmatrix} = \mathcal{J} - \mathcal{R}$. -/
theorem descriptor_block_projections {n m : Type*}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R : Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hJ : Jᵀ = -J) (hR : R.PosSemidef) (hsys : fromBlocks A B (-C) (-D) = J - R) :
    let J₀ := J.toBlocks₁₁
    let R₀ := R.toBlocks₁₁
    let G := J.toBlocks₁₂
    let P := R.toBlocks₁₂
    let S := R.toBlocks₂₂
    let N := J.toBlocks₂₂
    J₀ᵀ = -J₀ ∧ Nᵀ = -N ∧ (fromBlocks R₀ P Pᵀ S).PosSemidef ∧
      J = fromBlocks J₀ G (-Gᵀ) N ∧ R = fromBlocks R₀ P Pᵀ S ∧
      A = J₀ - R₀ ∧ B = G - P ∧ C = (G + P)ᵀ ∧ D = S - N := by
  dsimp only
  have hRsym : Rᵀ = R := isSymm_of_posSemidef hR
  have hJ11 : (J.toBlocks₁₁)ᵀ = -J.toBlocks₁₁ := by
    ext i j; exact congrFun (congrFun hJ (Sum.inl i)) (Sum.inl j)
  have hJ22 : (J.toBlocks₂₂)ᵀ = -J.toBlocks₂₂ := by
    ext i j; exact congrFun (congrFun hJ (Sum.inr i)) (Sum.inr j)
  have hJ21 : J.toBlocks₂₁ = -(J.toBlocks₁₂)ᵀ := by
    ext i j
    change J (Sum.inr i) (Sum.inl j) = -J (Sum.inl j) (Sum.inr i)
    simpa only [transpose_apply, Matrix.neg_apply] using
      congrFun (congrFun hJ (Sum.inl j)) (Sum.inr i)
  have hR21 : R.toBlocks₂₁ = (R.toBlocks₁₂)ᵀ := by
    ext i j
    change R (Sum.inr i) (Sum.inl j) = R (Sum.inl j) (Sum.inr i)
    simpa only [transpose_apply] using congrFun (congrFun hRsym (Sum.inl j)) (Sum.inr i)
  have hJeq : J = fromBlocks J.toBlocks₁₁ J.toBlocks₁₂ (-(J.toBlocks₁₂)ᵀ) J.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks J, hJ21]
  have hReq : R = fromBlocks R.toBlocks₁₁ R.toBlocks₁₂ (R.toBlocks₁₂)ᵀ R.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks R, hR21]
  have hsub : fromBlocks A B (-C) (-D) =
      fromBlocks (J.toBlocks₁₁ - R.toBlocks₁₁) (J.toBlocks₁₂ - R.toBlocks₁₂)
        (-(J.toBlocks₁₂)ᵀ - (R.toBlocks₁₂)ᵀ) (J.toBlocks₂₂ - R.toBlocks₂₂) := by
    rw [hsys]
    conv_lhs => rw [hJeq, hReq]
    exact fromBlocks_sub_eq _ _ _ _ _ _ _ _
  obtain ⟨hA, hB, hCneg, hDneg⟩ := fromBlocks_inj.mp hsub
  have hC : C = (J.toBlocks₁₂ + R.toBlocks₁₂)ᵀ := by
    calc C = -(-C) := (neg_neg C).symm
      _ = -(-(J.toBlocks₁₂)ᵀ - (R.toBlocks₁₂)ᵀ) := by rw [hCneg]
      _ = (J.toBlocks₁₂ + R.toBlocks₁₂)ᵀ := by rw [transpose_add]; abel
  have hD : D = R.toBlocks₂₂ - J.toBlocks₂₂ := by
    calc D = -(-D) := (neg_neg D).symm
      _ = -(J.toBlocks₂₂ - R.toBlocks₂₂) := by rw [hDneg]
      _ = R.toBlocks₂₂ - J.toBlocks₂₂ := neg_sub _ _
  exact ⟨hJ11, hJ22, hReq ▸ hR, hJeq, hReq, hA, hB, hC, hD⟩

/-- Exact equivalence between the block port-Hamiltonian decomposition
$\begin{bmatrix} A & B \\ -C & -D \end{bmatrix} = \mathcal{J} - \mathcal{R}$ and the partitioned
representation $(J_0, R_0, G, P, S, N)$. -/
theorem fromBlocks_eq_sub_iff_exists_blocks {n m : Type*}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R : Matrix (n ⊕ m) (n ⊕ m) ℝ} :
    (Jᵀ = -J ∧ R.PosSemidef ∧ fromBlocks A B (-C) (-D) = J - R) ↔
      ∃ (J₀ R₀ : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ),
        J₀ᵀ = -J₀ ∧ Nᵀ = -N ∧ (fromBlocks R₀ P Pᵀ S).PosSemidef ∧
          J = fromBlocks J₀ G (-Gᵀ) N ∧ R = fromBlocks R₀ P Pᵀ S ∧
          A = J₀ - R₀ ∧ B = G - P ∧ C = (G + P)ᵀ ∧ D = S - N := by
  refine ⟨fun ⟨hJ, hR, hsys⟩ ↦ ⟨J.toBlocks₁₁, R.toBlocks₁₁, J.toBlocks₁₂, R.toBlocks₁₂,
    R.toBlocks₂₂, J.toBlocks₂₂, descriptor_block_projections hJ hR hsys⟩, ?_⟩
  rintro ⟨J₀, R₀, G, P, S, N, hJ₀, hN, hRblk, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, hRblk, ?_⟩
  · rw [fromBlocks_transpose, fromBlocks_neg, hJ₀, hN, transpose_neg, transpose_transpose, neg_neg]
  · rw [fromBlocks_sub_eq, transpose_add]
    congr 1 <;> abel

/-- Partitioned characterization of `IsDescriptorLtiPH` in terms of $(J_0, R_0, G, P, S, N)$. -/
theorem isDescriptorLtiPH_iff_exists_blocks {n m : Type*} [Fintype n]
    {H E Q A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R : Matrix (n ⊕ m) (n ⊕ m) ℝ} :
    IsDescriptorLtiPH H E Q A B C D J R ↔
      H.PosDef ∧ H = Eᵀ * Q ∧
        ∃ (J₀ R₀ : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ),
          J₀ᵀ = -J₀ ∧ Nᵀ = -N ∧ (fromBlocks R₀ P Pᵀ S).PosSemidef ∧
            J = fromBlocks J₀ G (-Gᵀ) N ∧ R = fromBlocks R₀ P Pᵀ S ∧
            A = J₀ - R₀ ∧ B = G - P ∧ C = (G + P)ᵀ ∧ D = S - N := by
  rw [isDescriptorLtiPH_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ fromBlocks_eq_sub_iff_exists_blocks

/-- Equivalence of block descriptor dynamics `SatisfiesDescriptorPH` and the partitioned
state-output equations for $(J_0, R_0, G, P, S, N)$. -/
theorem satisfiesDescriptorPH_iff_block_eq {n m : Type*} [Fintype n] [Fintype m]
    (E Q J₀ R₀ : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (x x' : n → ℝ) (u y : m → ℝ) :
    SatisfiesDescriptorPH E Q (J₀ - R₀) (G - P) (G + P)ᵀ (S - N) x x' u y ↔
      (E *ᵥ x' = (J₀ - R₀) *ᵥ (Q *ᵥ x) + (G - P) *ᵥ u ∧
        y = (G + P)ᵀ *ᵥ (Q *ᵥ x) + (S - N) *ᵥ u) :=
  satisfiesDescriptorPH_iff_eq

/-- Structural predicate for a port-Hamiltonian system in co-energy coordinates
$(H, J, R, G, P, S, N)$: positive definite $H \succ 0$, skew-symmetric block interconnection
matrix $\begin{bmatrix} J & G \\ -G^\top & N \end{bmatrix}$, and positive semidefinite block
passivity matrix $\begin{bmatrix} R & P \\ P^\top & S \end{bmatrix} \succeq 0$. -/
def IsCoEnergyPHStructure {n m : Type*}
    (H J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) : Prop :=
  H.PosDef ∧ (fromBlocks J G (-Gᵀ) N)ᵀ = -fromBlocks J G (-Gᵀ) N ∧
    (fromBlocks R P Pᵀ S).PosSemidef

theorem isCoEnergyPHStructure_def {n m : Type*}
    (H J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ) :
    IsCoEnergyPHStructure H J R G P S N ↔
      H.PosDef ∧ (fromBlocks J G (-Gᵀ) N)ᵀ = -fromBlocks J G (-Gᵀ) N ∧
        (fromBlocks R P Pᵀ S).PosSemidef := Iff.rfl

@[simp, grind =] theorem isCoEnergyPHStructure_iff {n m : Type*}
    {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ} :
    IsCoEnergyPHStructure H J R G P S N ↔
      H.PosDef ∧ Jᵀ = -J ∧ Nᵀ = -N ∧ (fromBlocks R P Pᵀ S).PosSemidef := by
  rw [isCoEnergyPHStructure_def]
  refine and_congr_right fun _ ↦ ?_
  rw [fromBlocks_transpose, fromBlocks_neg, transpose_neg, transpose_transpose, neg_neg,
    fromBlocks_inj]
  simp only [true_and, and_assoc]

section CoEnergyProjections
variable {n m : Type*} {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}

/-- Positive definiteness of $H$ from `IsCoEnergyPHStructure`. -/
theorem IsCoEnergyPHStructure.posDef_H (h : IsCoEnergyPHStructure H J R G P S N) : H.PosDef := h.1

/-- Skew-symmetry $J^\top = -J$ from `IsCoEnergyPHStructure`. -/
theorem IsCoEnergyPHStructure.skewSymm_J (h : IsCoEnergyPHStructure H J R G P S N) : Jᵀ = -J :=
  (isCoEnergyPHStructure_iff.mp h).2.1

/-- Skew-symmetry $N^\top = -N$ from `IsCoEnergyPHStructure`. -/
theorem IsCoEnergyPHStructure.skewSymm_N (h : IsCoEnergyPHStructure H J R G P S N) : Nᵀ = -N :=
  (isCoEnergyPHStructure_iff.mp h).2.2.1

/-- Positive semidefiniteness of $\begin{bmatrix} R & P \\ P^\top & S \end{bmatrix}$. -/
theorem IsCoEnergyPHStructure.posSemidef_block (h : IsCoEnergyPHStructure H J R G P S N) :
    (fromBlocks R P Pᵀ S).PosSemidef := h.2.2

/-- Automatic positive semidefiniteness $R \succeq 0$ of the `(1, 1)` dissipation block. -/
theorem IsCoEnergyPHStructure.posSemidef_R (h : IsCoEnergyPHStructure H J R G P S N) :
    R.PosSemidef := by
  have hsub : (fromBlocks R P Pᵀ S).submatrix Sum.inl Sum.inl = R := by ext i j; rfl
  exact hsub ▸ h.2.2.submatrix Sum.inl

/-- Automatic positive semidefiniteness $S \succeq 0$ of the `(2, 2)` dissipation block. -/
theorem IsCoEnergyPHStructure.posSemidef_S (h : IsCoEnergyPHStructure H J R G P S N) :
    S.PosSemidef := by
  have hsub : (fromBlocks R P Pᵀ S).submatrix Sum.inr Sum.inr = S := by ext i j; rfl
  exact hsub ▸ h.2.2.submatrix Sum.inr

/-- Bridge from `IsCoEnergyPHStructure` to `Dynamics.IsLinearPortHamiltonian J R H`. -/
theorem IsCoEnergyPHStructure.isLinearPortHamiltonian (h : IsCoEnergyPHStructure H J R G P S N) :
    Dynamics.IsLinearPortHamiltonian J R H := by
  rw [Dynamics.isLinearPortHamiltonian_iff]
  exact ⟨h.skewSymm_J, h.posSemidef_R, h.posDef_H⟩

end CoEnergyProjections

/-- Continuous-time state-output equation in co-energy coordinates:
$H \dot{x} = (J - R) x + (G - P) u$ and $y = (G + P)^\top x + (S - N) u$. -/
def SatisfiesCoEnergyPH {n m : Type*} [Fintype n] [Fintype m]
    (H J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (x x' : n → ℝ) (u y : m → ℝ) : Prop :=
  H *ᵥ x' = (J - R) *ᵥ x + (G - P) *ᵥ u ∧ y = (G + P)ᵀ *ᵥ x + (S - N) *ᵥ u

theorem satisfiesCoEnergyPH_def {n m : Type*} [Fintype n] [Fintype m]
    (H J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (x x' : n → ℝ) (u y : m → ℝ) :
    SatisfiesCoEnergyPH H J R G P S N x x' u y ↔
      H *ᵥ x' = (J - R) *ᵥ x + (G - P) *ᵥ u ∧ y = (G + P)ᵀ *ᵥ x + (S - N) *ᵥ u := Iff.rfl

@[simp, grind =] theorem satisfiesCoEnergyPH_iff {n m : Type*} [Fintype n] [Fintype m]
    {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    {x x' : n → ℝ} {u y : m → ℝ} :
    SatisfiesCoEnergyPH H J R G P S N x x' u y ↔
      H *ᵥ x' = (J - R) *ᵥ x + (G - P) *ᵥ u ∧ y = (G + P)ᵀ *ᵥ x + (S - N) *ᵥ u := Iff.rfl

private lemma posSemidef_fromBlocks_congruence_left {n r m : Type*} [Fintype n] [Finite r]
    [Finite m] {R : Matrix n n ℝ} {P : Matrix n m ℝ} {S : Matrix m m ℝ}
    (hRblk : (fromBlocks R P Pᵀ S).PosSemidef) (V : Matrix n r ℝ) :
    (fromBlocks (Vᵀ * R * V) (Vᵀ * P) (Vᵀ * P)ᵀ S).PosSemidef := by
  let _ := Fintype.ofFinite r
  let _ := Fintype.ofFinite m
  have hRsym : Rᵀ = R := isSymm_of_posSemidef (by
    have hs : (fromBlocks R P Pᵀ S).submatrix Sum.inl Sum.inl = R := by ext i j; rfl
    exact hs ▸ hRblk.submatrix Sum.inl)
  have hSsym : Sᵀ = S := isSymm_of_posSemidef (by
    have hs : (fromBlocks R P Pᵀ S).submatrix Sum.inr Sum.inr = S := by ext i j; rfl
    exact hs ▸ hRblk.submatrix Sum.inr)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
      transpose_transpose, hSsym]
    congr 1
    simp only [transpose_mul, transpose_transpose, hRsym, Matrix.mul_assoc]
  · simp only [star_trivial]
    set v : r → ℝ := z ∘ Sum.inl
    set w : m → ℝ := z ∘ Sum.inr
    have hz : z = Sum.elim v w := by ext (i | j) <;> rfl
    have heq : z ⬝ᵥ (fromBlocks (Vᵀ * R * V) (Vᵀ * P) (Vᵀ * P)ᵀ S *ᵥ z) =
        Sum.elim (V *ᵥ v) w ⬝ᵥ (fromBlocks R P Pᵀ S *ᵥ Sum.elim (V *ᵥ v) w) := by
      conv_lhs => rw [hz]
      simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sum_elim_dotProduct,
        dotProduct_add, transpose_mul, transpose_transpose, mulVec_mulVec, dotProduct_mulVec,
        ← vecMul_vecMul, vecMul_transpose]
    rw [heq]
    simpa only [star_trivial] using hRblk.dotProduct_mulVec_nonneg (Sum.elim (V *ᵥ v) w)

/-- Congruence transformation of a co-energy port-Hamiltonian structure along a full-column-rank
basis $V \in \mathbb{R}^{n \times r}$ preserves `IsCoEnergyPHStructure`. -/
theorem isCoEnergyPHStructure_congruence {n r m : Type*} [Fintype n] [Fintype r] [Finite m]
    {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (h : IsCoEnergyPHStructure H J R G P S N)
    {V : Matrix n r ℝ} (hV : Function.Injective V.mulVec) :
    IsCoEnergyPHStructure (Vᵀ * H * V) (Vᵀ * J * V) (Vᵀ * R * V)
      (Vᵀ * G) (Vᵀ * P) S N := by
  rw [isCoEnergyPHStructure_iff]
  exact ⟨Dynamics.congruence_posDef h.posDef_H hV, Dynamics.congruence_skewSymm h.skewSymm_J V,
    h.skewSymm_N, posSemidef_fromBlocks_congruence_left h.posSemidef_block V⟩

/-- Co-energy congruence transformation from descriptor blocks $(J_0, R_0, G, P, S, N)$ via $Q$:
setting $\widehat{J} = Q^\top J_0 Q$, $\widehat{R} = Q^\top R_0 Q$, $\widehat{G} = Q^\top G$,
$\widehat{P} = Q^\top P$, $\widehat{S} = S$, $\widehat{N} = N$ yields `IsCoEnergyPHStructure`. -/
theorem isCoEnergyPHStructure_of_descriptor {n m : Type*} [Fintype n] [Finite m]
    {H J₀ R₀ : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ} (Q : Matrix n n ℝ)
    (hH : H.PosDef) (hJ₀ : J₀ᵀ = -J₀) (hN : Nᵀ = -N)
    (hRblk : (fromBlocks R₀ P Pᵀ S).PosSemidef) :
    IsCoEnergyPHStructure H (Qᵀ * J₀ * Q) (Qᵀ * R₀ * Q) (Qᵀ * G) (Qᵀ * P) S N := by
  rw [isCoEnergyPHStructure_iff]
  exact ⟨hH, Dynamics.congruence_skewSymm hJ₀ Q, hN,
    posSemidef_fromBlocks_congruence_left hRblk Q⟩

/-- Exact equivalence of partitioned descriptor dynamics and co-energy port-Hamiltonian dynamics
under $H \succ 0$ and $H = E^\top Q$. -/
theorem descriptor_block_eq_iff_coEnergy_eq {n m : Type*} [Fintype n] [Fintype m]
    {H E Q : Matrix n n ℝ} (hH : H.PosDef) (hfac : H = Eᵀ * Q)
    (J₀ R₀ : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ)
    (x x' : n → ℝ) (u y : m → ℝ) :
    (E *ᵥ x' = (J₀ - R₀) *ᵥ (Q *ᵥ x) + (G - P) *ᵥ u ∧
      y = (G + P)ᵀ *ᵥ (Q *ᵥ x) + (S - N) *ᵥ u) ↔
    (H *ᵥ x' = (Qᵀ * J₀ * Q - Qᵀ * R₀ * Q) *ᵥ x + (Qᵀ * G - Qᵀ * P) *ᵥ u ∧
      y = (Qᵀ * G + Qᵀ * P)ᵀ *ᵥ x + (S - N) *ᵥ u) := by
  have hQTE : Qᵀ * E = H := transpose_mul_eq_of_posDef_eq_transpose_mul hH hfac
  have hQT_inj : Function.Injective (Qᵀ).mulVec := by
    classical
    have hQu : IsUnit Q := isUnit_right_of_posDef_eq_transpose_mul hH hfac
    have hQTu : IsUnit Qᵀ :=
      (Matrix.isUnit_iff_isUnit_det Qᵀ).mpr (by rw [det_transpose]; exact hQu.map detMonoidHom)
    exact Matrix.mulVec_injective_of_isUnit hQTu
  have hout_eq : (Qᵀ * G + Qᵀ * P)ᵀ *ᵥ x = (G + P)ᵀ *ᵥ (Q *ᵥ x) := by
    rw [← Matrix.mul_add, transpose_mul, transpose_transpose, mulVec_mulVec]
  have hstate_rhs :
      (Qᵀ * J₀ * Q - Qᵀ * R₀ * Q) *ᵥ x + (Qᵀ * G - Qᵀ * P) *ᵥ u =
        Qᵀ *ᵥ ((J₀ - R₀) *ᵥ (Q *ᵥ x) + (G - P) *ᵥ u) := by
    have h1 : Qᵀ * J₀ * Q - Qᵀ * R₀ * Q = Qᵀ * (J₀ - R₀) * Q := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    have h2 : Qᵀ * G - Qᵀ * P = Qᵀ * (G - P) := (Matrix.mul_sub Qᵀ G P).symm
    rw [h1, h2, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [hout_eq, hstate_rhs, ← hQTE, ← mulVec_mulVec, hQT_inj.eq_iff]

private lemma continuousOn_mulVec_comp {α k l : Type*} [TopologicalSpace α] [Fintype l]
    (M : Matrix k l ℝ) {f : α → l → ℝ} {s : Set α} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ M *ᵥ f t) s := by
  simpa only [Function.comp_def, Dynamics.mulVecCLM_apply] using
    (Dynamics.mulVecCLM M).continuous.comp_continuousOn hf

private lemma quadHamiltonian_sub_le_integral_of_balance {n m k : Type*}
    [Fintype n] [Fintype m] [Fintype k]
    {H : Matrix n n ℝ} (hH : H.IsSymm) {W : Matrix k k ℝ} (hW : W.PosSemidef)
    {x x' : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {z : ℝ → k → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hx : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x (x' t) t)
    (hbal : ∀ t ∈ Set.Icc t₀ t₁, x t ⬝ᵥ (H *ᵥ x' t) = y t ⬝ᵥ u t - z t ⬝ᵥ (W *ᵥ z t))
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) (hy : ContinuousOn y (Set.Icc t₀ t₁))
    (hz : ContinuousOn z (Set.Icc t₀ t₁)) :
    quadHamiltonian H (x t₁) - quadHamiltonian H (x t₀) ≤ ∫ t in t₀..t₁, y t ⬝ᵥ u t := by
  have hsup : IntervalIntegrable (fun t ↦ y t ⬝ᵥ u t) volume t₀ t₁ :=
    (Dynamics.continuousOn_dotProduct hy hu).intervalIntegrable_of_Icc ht
  have hdiss : IntervalIntegrable (fun t ↦ z t ⬝ᵥ (W *ᵥ z t)) volume t₀ t₁ :=
    (Dynamics.continuousOn_dotProduct hz
      (continuousOn_mulVec_comp W hz)).intervalIntegrable_of_Icc ht
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun s ↦ quadHamiltonian H (x s)) (y t ⬝ᵥ u t - z t ⬝ᵥ (W *ᵥ z t)) t :=
    fun t ht' ↦ by
      rw [Set.uIcc_of_le ht] at ht'
      rw [← hbal t ht']
      exact hasDerivAt_quadHamiltonian hH (hx t ht')
  have hint : quadHamiltonian H (x t₁) - quadHamiltonian H (x t₀) =
      (∫ t in t₀..t₁, y t ⬝ᵥ u t) - ∫ t in t₀..t₁, z t ⬝ᵥ (W *ᵥ z t) := by
    rw [← integral_sub hsup hdiss]
    exact (integral_eq_sub_of_hasDerivAt hderiv (hsup.sub hdiss)).symm
  have hnn : 0 ≤ ∫ t in t₀..t₁, z t ⬝ᵥ (W *ᵥ z t) :=
    integral_nonneg ht fun t _ ↦ by simpa only [star_trivial] using hW.dotProduct_mulVec_nonneg _
  linarith

/-- Exact instantaneous power-balance identity for a descriptor LTI port-Hamiltonian system:
$x^\top H \dot{x} = y^\top u - \begin{bmatrix} Q x \\ u \end{bmatrix}^\top \mathcal{R}
\begin{bmatrix} Q x \\ u \end{bmatrix}$. -/
theorem descriptorPH_power_balance {n m : Type*} [Fintype n] [Fintype m]
    {H E Q A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hPH : IsDescriptorLtiPH H E Q A B C D J R)
    {x x' : n → ℝ} {u y : m → ℝ} (hsol : SatisfiesDescriptorPH E Q A B C D x x' u y) :
    x ⬝ᵥ (H *ᵥ x') = y ⬝ᵥ u - Sum.elim (Q *ᵥ x) u ⬝ᵥ (R *ᵥ Sum.elim (Q *ᵥ x) u) := by
  obtain ⟨hEx', hy⟩ := satisfiesDescriptorPH_iff_eq.mp hsol
  have hxH : x ⬝ᵥ (H *ᵥ x') = (Q *ᵥ x) ⬝ᵥ (E *ᵥ x') := by
    rw [← hPH.transpose_mul_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  set z : n ⊕ m → ℝ := Sum.elim (Q *ᵥ x) u
  have hblk_z : fromBlocks A B (-C) (-D) *ᵥ z = Sum.elim (E *ᵥ x') (-y) := by
    simp only [z, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, hEx']
    congr 1; rw [hy]; abel
  have hz_dot : z ⬝ᵥ (fromBlocks A B (-C) (-D) *ᵥ z) = x ⬝ᵥ (H *ᵥ x') - y ⬝ᵥ u := by
    rw [hblk_z, sum_elim_dotProduct, hxH, dotProduct_neg, dotProduct_comm u y]; ring
  have hz_JR : z ⬝ᵥ (fromBlocks A B (-C) (-D) *ᵥ z) = -(z ⬝ᵥ (R *ᵥ z)) := by
    rw [hPH.2.2.2.2, sub_mulVec, dotProduct_sub, dotProduct_mulVec_skew_eq_zero hPH.2.2.1, zero_sub]
  linarith

/-- Instantaneous dissipation inequality $x^\top H \dot{x} \le y^\top u$ for any descriptor LTI
port-Hamiltonian state-output quadruple. -/
theorem descriptorPH_dissipation_ineq {n m : Type*} [Fintype n] [Fintype m]
    {H E Q A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hPH : IsDescriptorLtiPH H E Q A B C D J R)
    {x x' : n → ℝ} {u y : m → ℝ} (hsol : SatisfiesDescriptorPH E Q A B C D x x' u y) :
    x ⬝ᵥ (H *ᵥ x') ≤ y ⬝ᵥ u := by
  rw [descriptorPH_power_balance hPH hsol]
  have hnn : 0 ≤ Sum.elim (Q *ᵥ x) u ⬝ᵥ (R *ᵥ Sum.elim (Q *ᵥ x) u) := by
    simpa only [star_trivial] using hPH.2.2.2.1.dotProduct_mulVec_nonneg _
  linarith

/-- Along a differentiable state trajectory of a descriptor LTI port-Hamiltonian system,
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{H}(x(t)) = x(t)^\top H \dot{x}(t) \le y(t)^\top u(t)$. -/
theorem hasDerivAt_quadHamiltonian_and_dissipation_of_descriptorPH
    {n m : Type*} [Fintype n] [Fintype m]
    {H E Q A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hPH : IsDescriptorLtiPH H E Q A B C D J R)
    {x x' : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (x' t) t)
    (hsol : SatisfiesDescriptorPH E Q A B C D (x t) (x' t) (u t) (y t)) :
    HasDerivAt (fun s ↦ quadHamiltonian H (x s)) (x t ⬝ᵥ (H *ᵥ x' t)) t ∧
      x t ⬝ᵥ (H *ᵥ x' t) ≤ y t ⬝ᵥ u t :=
  ⟨hasDerivAt_quadHamiltonian (isSymm_of_posSemidef hPH.1.posSemidef) hx,
    descriptorPH_dissipation_ineq hPH hsol⟩

/-- Integral passivity $\mathcal{H}(x(t_1)) - \mathcal{H}(x(t_0)) \le \int_{t_0}^{t_1} y(t)^\top
u(t)\,\mathrm{d}t$ for a descriptor LTI port-Hamiltonian trajectory on $[t_0, t_1]$. -/
theorem quadHamiltonian_sub_le_integral_of_descriptorPH
    {n m : Type*} [Fintype n] [Fintype m]
    {H E Q A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hPH : IsDescriptorLtiPH H E Q A B C D J R)
    {x x' : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hx : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x (x' t) t)
    (hsol : ∀ t ∈ Set.Icc t₀ t₁, SatisfiesDescriptorPH E Q A B C D (x t) (x' t) (u t) (y t))
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) (hy : ContinuousOn y (Set.Icc t₀ t₁)) :
    quadHamiltonian H (x t₁) - quadHamiltonian H (x t₀) ≤ ∫ t in t₀..t₁, y t ⬝ᵥ u t := by
  have hx_c : ContinuousOn x (Set.Icc t₀ t₁) :=
    fun t ht' ↦ (hx t ht').continuousAt.continuousWithinAt
  have hz_c : ContinuousOn (fun t ↦ Sum.elim (Q *ᵥ x t) (u t)) (Set.Icc t₀ t₁) := by
    rw [continuousOn_pi]; rintro (i | j)
    · exact (continuous_apply i).comp_continuousOn (continuousOn_mulVec_comp Q hx_c)
    · exact (continuous_apply j).comp_continuousOn hu
  exact quadHamiltonian_sub_le_integral_of_balance (isSymm_of_posSemidef hPH.1.posSemidef)
    hPH.2.2.2.1 ht hx (fun t ht' ↦ descriptorPH_power_balance hPH (hsol t ht')) hu hy hz_c

/-- Unforced Lyapunov monotonicity along a descriptor LTI port-Hamiltonian trajectory:
when $u(t) = 0$ on $[t_0, t_1]$ with $t_0 \le t_1$,
  $\mathcal{H}(x(t_1)) \le \mathcal{H}(x(t_0))$. -/
theorem quadHamiltonian_le_of_descriptorPH_unforced
    {n m : Type*} [Fintype n] [Fintype m]
    {H E Q A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {J R : Matrix (n ⊕ m) (n ⊕ m) ℝ} (hPH : IsDescriptorLtiPH H E Q A B C D J R)
    {x x' : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hx : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x (x' t) t)
    (hsol : ∀ t ∈ Set.Icc t₀ t₁, SatisfiesDescriptorPH E Q A B C D (x t) (x' t) (u t) (y t))
    (hu0 : ∀ t ∈ Set.Icc t₀ t₁, u t = 0) :
    quadHamiltonian H (x t₁) ≤ quadHamiltonian H (x t₀) := by
  have hx_c : ContinuousOn x (Set.Icc t₀ t₁) :=
    fun t ht' ↦ (hx t ht').continuousAt.continuousWithinAt
  have hu_c : ContinuousOn u (Set.Icc t₀ t₁) := continuousOn_const.congr hu0
  have hy_c : ContinuousOn y (Set.Icc t₀ t₁) := by
    refine ((continuousOn_mulVec_comp (C * Q) hx_c).add
      (continuousOn_mulVec_comp D hu_c)).congr fun t ht' ↦ ?_
    rw [(satisfiesDescriptorPH_iff_eq.mp (hsol t ht')).2, mulVec_mulVec]; rfl
  have hint := quadHamiltonian_sub_le_integral_of_descriptorPH hPH ht hx hsol hu_c hy_c
  have hzero : ∫ t in t₀..t₁, y t ⬝ᵥ u t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht' ↦ by
      rw [Set.uIcc_of_le ht] at ht'
      simp [hu0 t ht']), intervalIntegral.integral_zero]
  linarith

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

/-- Exact instantaneous power-balance identity for a co-energy port-Hamiltonian system:
$x^\top H \dot{x} = y^\top u - \begin{bmatrix} x \\ u \end{bmatrix}^\top
\begin{bmatrix} R & P \\ P^\top & S \end{bmatrix} \begin{bmatrix} x \\ u \end{bmatrix}$. -/
theorem coEnergyPH_power_balance {n m : Type*} [Fintype n] [Fintype m]
    {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hJ : Jᵀ = -J) (hN : Nᵀ = -N) {x x' : n → ℝ} {u y : m → ℝ}
    (hsol : SatisfiesCoEnergyPH H J R G P S N x x' u y) :
    x ⬝ᵥ (H *ᵥ x') = y ⬝ᵥ u - Sum.elim x u ⬝ᵥ (fromBlocks R P Pᵀ S *ᵥ Sum.elim x u) :=
  coEnergy_algebraic_balance hJ hN hsol.1 hsol.2

/-- Instantaneous dissipation inequality $x^\top H \dot{x} \le y^\top u$ for any co-energy
port-Hamiltonian state-output quadruple. -/
theorem coEnergyPH_dissipation_ineq {n m : Type*} [Fintype n] [Fintype m]
    {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hPH : IsCoEnergyPHStructure H J R G P S N) {x x' : n → ℝ} {u y : m → ℝ}
    (hsol : SatisfiesCoEnergyPH H J R G P S N x x' u y) :
    x ⬝ᵥ (H *ᵥ x') ≤ y ⬝ᵥ u := by
  rw [coEnergyPH_power_balance hPH.skewSymm_J hPH.skewSymm_N hsol]
  have hnn : 0 ≤ Sum.elim x u ⬝ᵥ (fromBlocks R P Pᵀ S *ᵥ Sum.elim x u) := by
    simpa only [star_trivial] using hPH.posSemidef_block.dotProduct_mulVec_nonneg _
  linarith

/-- Along a differentiable state trajectory of a co-energy port-Hamiltonian system,
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{H}(x(t)) = x(t)^\top H \dot{x}(t) \le y(t)^\top u(t)$. -/
theorem hasDerivAt_quadHamiltonian_and_dissipation_of_coEnergyPH
    {n m : Type*} [Fintype n] [Fintype m]
    {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hPH : IsCoEnergyPHStructure H J R G P S N)
    {x x' : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (x' t) t)
    (hsol : SatisfiesCoEnergyPH H J R G P S N (x t) (x' t) (u t) (y t)) :
    HasDerivAt (fun s ↦ quadHamiltonian H (x s)) (x t ⬝ᵥ (H *ᵥ x' t)) t ∧
      x t ⬝ᵥ (H *ᵥ x' t) ≤ y t ⬝ᵥ u t :=
  ⟨hasDerivAt_quadHamiltonian (isSymm_of_posSemidef hPH.posDef_H.posSemidef) hx,
    coEnergyPH_dissipation_ineq hPH hsol⟩

/-- Integral passivity $\mathcal{H}(x(t_1)) - \mathcal{H}(x(t_0)) \le \int_{t_0}^{t_1} y(t)^\top
u(t)\,\mathrm{d}t$ for a co-energy port-Hamiltonian trajectory on $[t_0, t_1]$. -/
theorem quadHamiltonian_sub_le_integral_of_coEnergyPH
    {n m : Type*} [Fintype n] [Fintype m]
    {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hPH : IsCoEnergyPHStructure H J R G P S N)
    {x x' : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hx : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x (x' t) t)
    (hsol : ∀ t ∈ Set.Icc t₀ t₁, SatisfiesCoEnergyPH H J R G P S N (x t) (x' t) (u t) (y t))
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) (hy : ContinuousOn y (Set.Icc t₀ t₁)) :
    quadHamiltonian H (x t₁) - quadHamiltonian H (x t₀) ≤ ∫ t in t₀..t₁, y t ⬝ᵥ u t := by
  have hx_c : ContinuousOn x (Set.Icc t₀ t₁) :=
    fun t ht' ↦ (hx t ht').continuousAt.continuousWithinAt
  have hz_c : ContinuousOn (fun t ↦ Sum.elim (x t) (u t)) (Set.Icc t₀ t₁) := by
    rw [continuousOn_pi]; rintro (i | j)
    · exact (continuous_apply i).comp_continuousOn hx_c
    · exact (continuous_apply j).comp_continuousOn hu
  exact quadHamiltonian_sub_le_integral_of_balance
    (isSymm_of_posSemidef hPH.posDef_H.posSemidef) hPH.posSemidef_block ht hx
    (fun t ht' ↦ coEnergyPH_power_balance hPH.skewSymm_J hPH.skewSymm_N (hsol t ht')) hu hy hz_c

/-- Unforced Lyapunov monotonicity along a co-energy port-Hamiltonian trajectory:
when $u(t) = 0$ on $[t_0, t_1]$ with $t_0 \le t_1$,
  $\mathcal{H}(x(t_1)) \le \mathcal{H}(x(t_0))$. -/
theorem quadHamiltonian_le_of_coEnergyPH_unforced
    {n m : Type*} [Fintype n] [Fintype m]
    {H J R : Matrix n n ℝ} {G P : Matrix n m ℝ} {S N : Matrix m m ℝ}
    (hPH : IsCoEnergyPHStructure H J R G P S N)
    {x x' : ℝ → n → ℝ} {u y : ℝ → m → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hx : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x (x' t) t)
    (hsol : ∀ t ∈ Set.Icc t₀ t₁, SatisfiesCoEnergyPH H J R G P S N (x t) (x' t) (u t) (y t))
    (hu0 : ∀ t ∈ Set.Icc t₀ t₁, u t = 0) :
    quadHamiltonian H (x t₁) ≤ quadHamiltonian H (x t₀) := by
  have hx_c : ContinuousOn x (Set.Icc t₀ t₁) :=
    fun t ht' ↦ (hx t ht').continuousAt.continuousWithinAt
  have hu_c : ContinuousOn u (Set.Icc t₀ t₁) := continuousOn_const.congr hu0
  have hy_c : ContinuousOn y (Set.Icc t₀ t₁) := by
    refine ((continuousOn_mulVec_comp (G + P)ᵀ hx_c).add
      (continuousOn_mulVec_comp (S - N) hu_c)).congr fun t ht' ↦ (hsol t ht').2
  have hint := quadHamiltonian_sub_le_integral_of_coEnergyPH hPH ht hx hsol hu_c hy_c
  have hzero : ∫ t in t₀..t₁, y t ⬝ᵥ u t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht' ↦ by
      rw [Set.uIcc_of_le ht] at ht'
      simp [hu0 t ht']), intervalIntegral.integral_zero]
  linarith

/-- Skew-symmetric interconnection of two co-energy port-Hamiltonian structures via a coupling
block $K \in \mathbb{R}^{n_1 \times n_2}$ preserves `IsCoEnergyPHStructure`. -/
theorem isCoEnergyPHStructure_interconnect {n₁ n₂ m₁ m₂ : Type*} [Finite n₁] [Finite n₂]
    [Finite m₁] [Finite m₂]
    {H₁ J₁ R₁ : Matrix n₁ n₁ ℝ} {G₁ P₁ : Matrix n₁ m₁ ℝ} {S₁ N₁ : Matrix m₁ m₁ ℝ}
    {H₂ J₂ R₂ : Matrix n₂ n₂ ℝ} {G₂ P₂ : Matrix n₂ m₂ ℝ} {S₂ N₂ : Matrix m₂ m₂ ℝ}
    (hPH₁ : IsCoEnergyPHStructure H₁ J₁ R₁ G₁ P₁ S₁ N₁)
    (hPH₂ : IsCoEnergyPHStructure H₂ J₂ R₂ G₂ P₂ S₂ N₂)
    (K : Matrix n₁ n₂ ℝ) :
    IsCoEnergyPHStructure
      (fromBlocks H₁ 0 0 H₂) (fromBlocks J₁ K (-Kᵀ) J₂) (fromBlocks R₁ 0 0 R₂)
      (fromBlocks G₁ 0 0 G₂) (fromBlocks P₁ 0 0 P₂) (fromBlocks S₁ 0 0 S₂)
      (fromBlocks N₁ 0 0 N₂) := by
  let _ := Fintype.ofFinite n₁; let _ := Fintype.ofFinite n₂
  let _ := Fintype.ofFinite m₁; let _ := Fintype.ofFinite m₂
  rw [isCoEnergyPHStructure_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
        transpose_zero, transpose_zero, (isSymm_of_posSemidef hPH₁.posDef_H.posSemidef).eq,
        (isSymm_of_posSemidef hPH₂.posDef_H.posSemidef).eq]
    · simp only [star_trivial]
      set v₁ : n₁ → ℝ := z ∘ Sum.inl; set v₂ : n₂ → ℝ := z ∘ Sum.inr
      have hz' : z = Sum.elim v₁ v₂ := by ext (i | j) <;> rfl
      have hquad : z ⬝ᵥ (fromBlocks H₁ 0 0 H₂ *ᵥ z) =
          v₁ ⬝ᵥ (H₁ *ᵥ v₁) + v₂ ⬝ᵥ (H₂ *ᵥ v₂) := by
        conv_lhs => rw [hz']
        simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
          zero_add, sum_elim_dotProduct]
      rw [hquad]
      have h1nn : 0 ≤ v₁ ⬝ᵥ (H₁ *ᵥ v₁) := by
        simpa only [star_trivial] using hPH₁.posDef_H.posSemidef.dotProduct_mulVec_nonneg v₁
      have h2nn : 0 ≤ v₂ ⬝ᵥ (H₂ *ᵥ v₂) := by
        simpa only [star_trivial] using hPH₂.posDef_H.posSemidef.dotProduct_mulVec_nonneg v₂
      by_cases hv₁ : v₁ = 0
      · have hv₂ : v₂ ≠ 0 := fun h0 ↦ hz (by rw [hz', hv₁, h0]; ext (i | j) <;> rfl)
        linarith [show 0 < v₂ ⬝ᵥ (H₂ *ᵥ v₂) by
          simpa only [star_trivial] using hPH₂.posDef_H.dotProduct_mulVec_pos hv₂]
      · linarith [show 0 < v₁ ⬝ᵥ (H₁ *ᵥ v₁) by
          simpa only [star_trivial] using hPH₁.posDef_H.dotProduct_mulVec_pos hv₁]
  · rw [fromBlocks_transpose, fromBlocks_neg, hPH₁.skewSymm_J, hPH₂.skewSymm_J,
      transpose_neg, transpose_transpose, neg_neg]
  · simp [fromBlocks_transpose, fromBlocks_neg, hPH₁.skewSymm_N, hPH₂.skewSymm_N]
  · have hRblk : (fromBlocks R₁ 0 0 R₂)ᵀ = fromBlocks R₁ 0 0 R₂ := by
      rw [fromBlocks_transpose, transpose_zero, transpose_zero,
        isSymm_of_posSemidef hPH₁.posSemidef_R, isSymm_of_posSemidef hPH₂.posSemidef_R]
    have hSblk : (fromBlocks S₁ 0 0 S₂)ᵀ = fromBlocks S₁ 0 0 S₂ := by
      rw [fromBlocks_transpose, transpose_zero, transpose_zero,
        isSymm_of_posSemidef hPH₁.posSemidef_S, isSymm_of_posSemidef hPH₂.posSemidef_S]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
        transpose_transpose, hRblk, hSblk]
    · simp only [star_trivial]
      set x₁ : n₁ → ℝ := (z ∘ Sum.inl) ∘ Sum.inl; set x₂ : n₂ → ℝ := (z ∘ Sum.inl) ∘ Sum.inr
      set u₁ : m₁ → ℝ := (z ∘ Sum.inr) ∘ Sum.inl; set u₂ : m₂ → ℝ := (z ∘ Sum.inr) ∘ Sum.inr
      have hz' : z = Sum.elim (Sum.elim x₁ x₂) (Sum.elim u₁ u₂) := by
        ext ((i | j) | (i | j)) <;> rfl
      have hquad :
          z ⬝ᵥ (fromBlocks (fromBlocks R₁ 0 0 R₂) (fromBlocks P₁ 0 0 P₂)
            (fromBlocks P₁ 0 0 P₂)ᵀ (fromBlocks S₁ 0 0 S₂) *ᵥ z) =
          Sum.elim x₁ u₁ ⬝ᵥ (fromBlocks R₁ P₁ P₁ᵀ S₁ *ᵥ Sum.elim x₁ u₁) +
            Sum.elim x₂ u₂ ⬝ᵥ (fromBlocks R₂ P₂ P₂ᵀ S₂ *ᵥ Sum.elim x₂ u₂) := by
        conv_lhs => rw [hz']
        simp only [fromBlocks_transpose, transpose_zero, fromBlocks_mulVec, Sum.elim_comp_inl,
          Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, dotProduct_add, sum_elim_dotProduct]
        ring
      rw [hquad]
      have h1nn : 0 ≤ Sum.elim x₁ u₁ ⬝ᵥ (fromBlocks R₁ P₁ P₁ᵀ S₁ *ᵥ Sum.elim x₁ u₁) := by
        simpa only [star_trivial] using hPH₁.posSemidef_block.dotProduct_mulVec_nonneg _
      have h2nn : 0 ≤ Sum.elim x₂ u₂ ⬝ᵥ (fromBlocks R₂ P₂ P₂ᵀ S₂ *ᵥ Sum.elim x₂ u₂) := by
        simpa only [star_trivial] using hPH₂.posSemidef_block.dotProduct_mulVec_nonneg _
      linarith

/-- Instantaneous power conservation $y_1^\top u_1 + y_2^\top u_2 = 0$ under the
skew-symmetric feedback interconnection $u_1 = -y_2$, $u_2 = y_1$. -/
theorem power_conserving_feedback_supply_eq_zero {m : Type*} [Fintype m]
    {u₁ u₂ y₁ y₂ : m → ℝ} (hu₁ : u₁ = -y₂) (hu₂ : u₂ = y₁) :
    y₁ ⬝ᵥ u₁ + y₂ ⬝ᵥ u₂ = 0 := by
  rw [hu₁, hu₂, dotProduct_neg, dotProduct_comm y₂ y₁]; ring

/-- Total Hamiltonian monotonicity along two co-energy port-Hamiltonian systems coupled via
power-conserving skew-symmetric feedback $u_1(t) = -y_2(t)$, $u_2(t) = y_1(t)$ on $[t_0, t_1]$:
$\mathcal{H}_1(x_1(t_1)) + \mathcal{H}_2(x_2(t_1)) \le
\mathcal{H}_1(x_1(t_0)) + \mathcal{H}_2(x_2(t_0))$. -/
theorem quadHamiltonian_add_le_of_coEnergyPH_interconnect
    {n₁ n₂ m : Type*} [Fintype n₁] [Fintype n₂] [Fintype m]
    {H₁ J₁ R₁ : Matrix n₁ n₁ ℝ} {G₁ P₁ : Matrix n₁ m ℝ} {S₁ N₁ : Matrix m m ℝ}
    {H₂ J₂ R₂ : Matrix n₂ n₂ ℝ} {G₂ P₂ : Matrix n₂ m ℝ} {S₂ N₂ : Matrix m m ℝ}
    (hPH₁ : IsCoEnergyPHStructure H₁ J₁ R₁ G₁ P₁ S₁ N₁)
    (hPH₂ : IsCoEnergyPHStructure H₂ J₂ R₂ G₂ P₂ S₂ N₂)
    {x₁ x₁' : ℝ → n₁ → ℝ} {x₂ x₂' : ℝ → n₂ → ℝ}
    {u₁ u₂ y₁ y₂ : ℝ → m → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hx₁ : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x₁ (x₁' t) t)
    (hx₂ : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x₂ (x₂' t) t)
    (hsol₁ : ∀ t ∈ Set.Icc t₀ t₁,
      SatisfiesCoEnergyPH H₁ J₁ R₁ G₁ P₁ S₁ N₁ (x₁ t) (x₁' t) (u₁ t) (y₁ t))
    (hsol₂ : ∀ t ∈ Set.Icc t₀ t₁,
      SatisfiesCoEnergyPH H₂ J₂ R₂ G₂ P₂ S₂ N₂ (x₂ t) (x₂' t) (u₂ t) (y₂ t))
    (hu₁ : ContinuousOn u₁ (Set.Icc t₀ t₁)) (hu₂ : ContinuousOn u₂ (Set.Icc t₀ t₁))
    (hcoup : ∀ t ∈ Set.Icc t₀ t₁, u₁ t = -y₂ t ∧ u₂ t = y₁ t) :
    quadHamiltonian H₁ (x₁ t₁) + quadHamiltonian H₂ (x₂ t₁) ≤
      quadHamiltonian H₁ (x₁ t₀) + quadHamiltonian H₂ (x₂ t₀) := by
  have hy₁ : ContinuousOn y₁ (Set.Icc t₀ t₁) := hu₂.congr fun t ht' ↦ (hcoup t ht').2.symm
  have hy₂ : ContinuousOn y₂ (Set.Icc t₀ t₁) :=
    hu₁.neg.congr fun t ht' ↦ by rw [Pi.neg_apply, (hcoup t ht').1, neg_neg]
  have h1 := quadHamiltonian_sub_le_integral_of_coEnergyPH hPH₁ ht hx₁ hsol₁ hu₁ hy₁
  have h2 := quadHamiltonian_sub_le_integral_of_coEnergyPH hPH₂ ht hx₂ hsol₂ hu₂ hy₂
  have hint1 : IntervalIntegrable (fun t ↦ y₁ t ⬝ᵥ u₁ t) volume t₀ t₁ :=
    (Dynamics.continuousOn_dotProduct hy₁ hu₁).intervalIntegrable_of_Icc ht
  have hint2 : IntervalIntegrable (fun t ↦ y₂ t ⬝ᵥ u₂ t) volume t₀ t₁ :=
    (Dynamics.continuousOn_dotProduct hy₂ hu₂).intervalIntegrable_of_Icc ht
  have hsum_int :
      (∫ t in t₀..t₁, y₁ t ⬝ᵥ u₁ t) + ∫ t in t₀..t₁, y₂ t ⬝ᵥ u₂ t = 0 := by
    rw [← intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht' ↦ by
        rw [Set.uIcc_of_le ht] at ht'
        exact power_conserving_feedback_supply_eq_zero (hcoup t ht').1 (hcoup t ht').2),
      intervalIntegral.integral_zero]
  linarith

/-- Instantaneous dissipative feedback supply bound $y_1^\top u_1 + y_2^\top u_2 \le 0$ under
damped skew-symmetric interconnection $u_1 = -y_2 - K_1 y_1$, $u_2 = y_1 - K_2 y_2$ with
$K_1, K_2 \succeq 0$. -/
theorem dissipative_feedback_supply_nonpos {m : Type*} [Fintype m]
    {K₁ K₂ : Matrix m m ℝ} (hK₁ : K₁.PosSemidef) (hK₂ : K₂.PosSemidef)
    {u₁ u₂ y₁ y₂ : m → ℝ}
    (hu₁ : u₁ = -y₂ - K₁ *ᵥ y₁) (hu₂ : u₂ = y₁ - K₂ *ᵥ y₂) :
    y₁ ⬝ᵥ u₁ + y₂ ⬝ᵥ u₂ ≤ 0 := by
  have h1 : y₁ ⬝ᵥ u₁ + y₂ ⬝ᵥ u₂ =
      -(y₁ ⬝ᵥ (K₁ *ᵥ y₁)) - y₂ ⬝ᵥ (K₂ *ᵥ y₂) := by
    rw [hu₁, hu₂, dotProduct_sub, dotProduct_sub, dotProduct_neg, dotProduct_comm y₂ y₁]; ring
  have hk1 : 0 ≤ y₁ ⬝ᵥ (K₁ *ᵥ y₁) := by
    simpa only [star_trivial] using hK₁.dotProduct_mulVec_nonneg y₁
  have hk2 : 0 ≤ y₂ ⬝ᵥ (K₂ *ᵥ y₂) := by
    simpa only [star_trivial] using hK₂.dotProduct_mulVec_nonneg y₂
  linarith

/-- Total Hamiltonian monotonicity along two co-energy port-Hamiltonian systems coupled via any
dissipative interconnection $y_1(t)^\top u_1(t) + y_2(t)^\top u_2(t) \le 0$ on $[t_0, t_1]$. -/
theorem quadHamiltonian_add_le_of_coEnergyPH_dissipative_interconnect
    {n₁ n₂ m : Type*} [Fintype n₁] [Fintype n₂] [Fintype m]
    {H₁ J₁ R₁ : Matrix n₁ n₁ ℝ} {G₁ P₁ : Matrix n₁ m ℝ} {S₁ N₁ : Matrix m m ℝ}
    {H₂ J₂ R₂ : Matrix n₂ n₂ ℝ} {G₂ P₂ : Matrix n₂ m ℝ} {S₂ N₂ : Matrix m m ℝ}
    (hPH₁ : IsCoEnergyPHStructure H₁ J₁ R₁ G₁ P₁ S₁ N₁)
    (hPH₂ : IsCoEnergyPHStructure H₂ J₂ R₂ G₂ P₂ S₂ N₂)
    {x₁ x₁' : ℝ → n₁ → ℝ} {x₂ x₂' : ℝ → n₂ → ℝ}
    {u₁ u₂ y₁ y₂ : ℝ → m → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hx₁ : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x₁ (x₁' t) t)
    (hx₂ : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt x₂ (x₂' t) t)
    (hsol₁ : ∀ t ∈ Set.Icc t₀ t₁,
      SatisfiesCoEnergyPH H₁ J₁ R₁ G₁ P₁ S₁ N₁ (x₁ t) (x₁' t) (u₁ t) (y₁ t))
    (hsol₂ : ∀ t ∈ Set.Icc t₀ t₁,
      SatisfiesCoEnergyPH H₂ J₂ R₂ G₂ P₂ S₂ N₂ (x₂ t) (x₂' t) (u₂ t) (y₂ t))
    (hu₁ : ContinuousOn u₁ (Set.Icc t₀ t₁)) (hu₂ : ContinuousOn u₂ (Set.Icc t₀ t₁))
    (hy₁ : ContinuousOn y₁ (Set.Icc t₀ t₁)) (hy₂ : ContinuousOn y₂ (Set.Icc t₀ t₁))
    (hdiss : ∀ t ∈ Set.Icc t₀ t₁, y₁ t ⬝ᵥ u₁ t + y₂ t ⬝ᵥ u₂ t ≤ 0) :
    quadHamiltonian H₁ (x₁ t₁) + quadHamiltonian H₂ (x₂ t₁) ≤
      quadHamiltonian H₁ (x₁ t₀) + quadHamiltonian H₂ (x₂ t₀) := by
  have h1 := quadHamiltonian_sub_le_integral_of_coEnergyPH hPH₁ ht hx₁ hsol₁ hu₁ hy₁
  have h2 := quadHamiltonian_sub_le_integral_of_coEnergyPH hPH₂ ht hx₂ hsol₂ hu₂ hy₂
  have hint1 : IntervalIntegrable (fun t ↦ y₁ t ⬝ᵥ u₁ t) volume t₀ t₁ :=
    (Dynamics.continuousOn_dotProduct hy₁ hu₁).intervalIntegrable_of_Icc ht
  have hint2 : IntervalIntegrable (fun t ↦ y₂ t ⬝ᵥ u₂ t) volume t₀ t₁ :=
    (Dynamics.continuousOn_dotProduct hy₂ hu₂).intervalIntegrable_of_Icc ht
  have hsum_int :
      (∫ t in t₀..t₁, y₁ t ⬝ᵥ u₁ t) + ∫ t in t₀..t₁, y₂ t ⬝ᵥ u₂ t ≤ 0 := by
    have hneg : 0 ≤ ∫ t in t₀..t₁, -(y₁ t ⬝ᵥ u₁ t + y₂ t ⬝ᵥ u₂ t) :=
      intervalIntegral.integral_nonneg ht fun t ht' ↦ neg_nonneg.mpr (hdiss t ht')
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add hint1 hint2] at hneg
    linarith
  linarith

/-- If $H A = J - R$, $H B = G - P$, $C = (G + P)^\top$, and $D = S - N$, then any LTI
state-output quadruple satisfying `SatisfiesLTISystem A B C D x x' u y` satisfies
`SatisfiesCoEnergyPH H J R G P S N x x' u y`. -/
theorem satisfiesCoEnergyPH_of_satisfiesLTISystem {n m : Type*} [Fintype n] [Fintype m]
    {H J R A : Matrix n n ℝ} {G P B : Matrix n m ℝ} {C : Matrix m n ℝ} {S N D : Matrix m m ℝ}
    (hA : H * A = J - R) (hB : H * B = G - P) (hC : C = (G + P)ᵀ) (hD : D = S - N)
    {x x' : n → ℝ} {u y : m → ℝ} (hsol : SatisfiesLTISystem A B C D x x' u y) :
    SatisfiesCoEnergyPH H J R G P S N x x' u y := by
  rw [satisfiesCoEnergyPH_iff]; rw [satisfiesLTISystem_iff] at hsol
  refine ⟨?_, ?_⟩
  · calc H *ᵥ x' = H *ᵥ (A *ᵥ x + B *ᵥ u) := by rw [hsol.1]
      _ = (H * A) *ᵥ x + (H * B) *ᵥ u := by rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
      _ = (J - R) *ᵥ x + (G - P) *ᵥ u := by rw [hA, hB]
  · rw [hsol.2, hC, hD]

/-- Converse port-Hamiltonian realization for a prescribed quadratic Hamiltonian
$\mathcal{H}(x) = \frac{1}{2} x^\top H x$ with $H \succ 0$: if the LTI system $(A, B, C, D)$
satisfies the pointwise dissipation inequality
$x^\top H (A x + B u) \le (C x + D u)^\top u$ for all $(x, u)$, then there exist co-energy
port-Hamiltonian matrices $(J, R, G, P, S, N)$ satisfying `IsCoEnergyPHStructure H J R G P S N`
and $H A = J - R$, $H B = G - P$, $C = (G + P)^\top$, $D = S - N$. -/
theorem exists_isCoEnergyPHStructure_of_dissipation_ineq {n m : Type*} [Fintype n] [Fintype m]
    {H : Matrix n n ℝ} (hH : H.PosDef)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (hdiss : ∀ (x : n → ℝ) (u : m → ℝ),
      x ⬝ᵥ (H *ᵥ (A *ᵥ x + B *ᵥ u)) ≤ (C *ᵥ x + D *ᵥ u) ⬝ᵥ u) :
    ∃ (J R : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ),
      IsCoEnergyPHStructure H J R G P S N ∧
        H * A = J - R ∧ H * B = G - P ∧ C = (G + P)ᵀ ∧ D = S - N := by
  let J : Matrix n n ℝ := Matrix.skewPart (H * A)
  let R : Matrix n n ℝ := -Matrix.symPart (H * A)
  let G : Matrix n m ℝ := (1 / 2 : ℝ) • (H * B + Cᵀ)
  let P : Matrix n m ℝ := (1 / 2 : ℝ) • (Cᵀ - H * B)
  let S : Matrix m m ℝ := Matrix.symPart D
  let N : Matrix m m ℝ := -Matrix.skewPart D
  have hJ : Jᵀ = -J := by ext i j; simp [J, Matrix.skewPart_apply]; ring
  have hN : Nᵀ = -N := by ext i j; simp [N, Matrix.skewPart_apply]; ring
  have hRsym : Rᵀ = R := by ext i j; simp [R, Matrix.symPart_apply]; ring
  have hSsym : Sᵀ = S := by ext i j; simp [S, Matrix.symPart_apply]; ring
  have hHA : H * A = J - R := by
    ext i j; simp [J, R, Matrix.skewPart_apply, Matrix.symPart_apply]; ring
  have hHB : H * B = G - P := by ext i j; simp [G, P]; ring
  have hC : C = (G + P)ᵀ := by ext i j; simp [G, P]; ring
  have hD : D = S - N := by
    ext i j; simp [S, N, Matrix.symPart_apply, Matrix.skewPart_apply]; ring
  refine ⟨J, R, G, P, S, N, ?_, hHA, hHB, hC, hD⟩
  rw [isCoEnergyPHStructure_iff]
  refine ⟨hH, hJ, hN, ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
      transpose_transpose, hRsym, hSsym]
  · simp only [star_trivial]
    set x : n → ℝ := z ∘ Sum.inl; set u : m → ℝ := z ∘ Sum.inr
    have hz : z = Sum.elim x u := by ext (i | j) <;> rfl
    have hxR : x ⬝ᵥ (R *ᵥ x) = -(x ⬝ᵥ ((H * A) *ᵥ x)) := by
      have h1 : x ⬝ᵥ ((H * A) *ᵥ x) = x ⬝ᵥ (J *ᵥ x) - x ⬝ᵥ (R *ᵥ x) := by
        rw [hHA, sub_mulVec, dotProduct_sub]
      rw [dotProduct_mulVec_skew_eq_zero hJ x] at h1; linarith
    have huS : u ⬝ᵥ (S *ᵥ u) = (D *ᵥ u) ⬝ᵥ u := by
      have h1 : u ⬝ᵥ (D *ᵥ u) = u ⬝ᵥ (S *ᵥ u) - u ⬝ᵥ (N *ᵥ u) := by
        rw [hD, sub_mulVec, dotProduct_sub]
      rw [dotProduct_mulVec_skew_eq_zero hN u, dotProduct_comm u (D *ᵥ u)] at h1; linarith
    have h2P : (2 : ℝ) * (x ⬝ᵥ (P *ᵥ u)) = x ⬝ᵥ ((Cᵀ - H * B) *ᵥ u) := by
      simp only [P, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
    have hcross : x ⬝ᵥ (P *ᵥ u) + u ⬝ᵥ (Pᵀ *ᵥ x) =
        (C *ᵥ x) ⬝ᵥ u - x ⬝ᵥ ((H * B) *ᵥ u) := by
      have hPx : u ⬝ᵥ (Pᵀ *ᵥ x) = x ⬝ᵥ (P *ᵥ u) := by
        rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose]
      rw [hPx, ← two_mul, h2P, sub_mulVec, dotProduct_sub, dotProduct_mulVec, vecMul_transpose]
    have hquad : z ⬝ᵥ (fromBlocks R P Pᵀ S *ᵥ z) =
        (C *ᵥ x + D *ᵥ u) ⬝ᵥ u - x ⬝ᵥ (H *ᵥ (A *ᵥ x + B *ᵥ u)) := by
      conv_lhs => rw [hz]
      rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sum_elim_dotProduct]
      simp only [dotProduct_add, add_dotProduct, hxR, huS, mulVec_add, mulVec_mulVec]
      linarith [hcross]
    rw [hquad]; linarith [hdiss x u]

end ContinuousTimePH

/-! ### 3. Concrete `Fin 2` structural and trajectory witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` `Fin 2` witness for `IsDescriptorLtiPH` with nontrivial descriptor
factorization $H = E^\top Q$ ($E = 2 I_2$, $Q = \frac{1}{2} I_2$). -/
theorem isDescriptorLtiPH_witness_fin_two :
    let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 2]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1 / 2]
    let J₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    let J : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks J₀ 1 (-1) 0
    let R : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks 1 0 0 1
    IsDescriptorLtiPH 1 E Q (J₀ - 1) 1 1 1 J R := by
  dsimp only
  let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 2]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1 / 2]
  let J₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  have hfac : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Eᵀ * Q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Q]
  have hJ₀ : J₀ᵀ = -J₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [J₀]
  have hJ : (fromBlocks J₀ (1 : Matrix (Fin 2) (Fin 2) ℝ) (-1) (0 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ =
      -fromBlocks J₀ (1 : Matrix (Fin 2) (Fin 2) ℝ) (-1) (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [fromBlocks_transpose, fromBlocks_neg, hJ₀]; simp
  have hR : (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [fromBlocks_one]; exact Matrix.PosDef.one.posSemidef
  refine ⟨Matrix.PosDef.one, hfac, hJ, hR, ?_⟩; rw [fromBlocks_sub_eq]; simp

/-- Negative `[Nontrivial]` `Fin 2` witness refuting `IsDescriptorLtiPH` when $H$ is indefinite. -/
theorem not_isDescriptorLtiPH_witness_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
    let J : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := 0
    let R : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := 0
    ¬ IsDescriptorLtiPH H 1 H 0 0 0 0 J R := by
  dsimp only; intro h
  have hpos := h.1.dotProduct_mulVec_pos (x := ![0, 1]) (fun h0 ↦ by simpa using congrFun h0 1)
  norm_num [dotProduct, mulVec, diagonal, Fin.sum_univ_two] at hpos

/-- Positive `[Nontrivial]` `Fin 2` witness for `IsCoEnergyPHStructure` with nonzero off-diagonal
passivity coupling $P = \frac{1}{2} I_2$ and skew feedthrough $N \ne 0$. -/
theorem isCoEnergyPHStructure_witness_fin_two :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    IsCoEnergyPHStructure (1 : Matrix (Fin 2) (Fin 2) ℝ) J 1 1 P 1 J := by
  dsimp only
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
  let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have hJ : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  rw [isCoEnergyPHStructure_iff]; refine ⟨Matrix.PosDef.one, hJ, hJ, ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; simp [fromBlocks_transpose]
  · simp only [star_trivial]
    set v := z ∘ Sum.inl; set w := z ∘ Sum.inr
    have hz : z = Sum.elim v w := by ext (i | j) <;> rfl
    have hquad : z ⬝ᵥ (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) P Pᵀ 1 *ᵥ z) =
        (v 0 + (1 / 2 : ℝ) * w 0) ^ 2 + (3 / 4 : ℝ) * (w 0) ^ 2 +
          (v 1 + (1 / 2 : ℝ) * w 1) ^ 2 + (3 / 4 : ℝ) * (w 1) ^ 2 := by
      conv_lhs => rw [hz]
      rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sum_elim_dotProduct]
      simp only [P, transpose_smul, transpose_one, one_mulVec, smul_mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hquad]; positivity

/-- Negative `[Nontrivial]` `Fin 2` witness refuting `IsCoEnergyPHStructure`: even with $R = I_2
\succeq 0$ and $S = I_2 \succeq 0$, oversized coupling $P = 2 I_2$ violates block passivity. -/
theorem not_isCoEnergyPHStructure_witness_fin_two :
    let P : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    ¬ IsCoEnergyPHStructure (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 0 P 1 0 := by
  dsimp only; intro h
  let z : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 0] ![-1, 0]
  have hnn : 0 ≤ z ⬝ᵥ (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1)
      (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ) 1 *ᵥ z) := by
    simpa only [star_trivial] using h.posSemidef_block.dotProduct_mulVec_nonneg z
  have hval : z ⬝ᵥ (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) ((2 : ℝ) • 1)
      (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ) 1 *ᵥ z) = -2 := by
    dsimp only [z]
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sum_elim_dotProduct]
    simp only [transpose_smul, transpose_one, one_mulVec, smul_mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  linarith

private lemma hasDerivAt_exp_neg_fin_two (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s) • (![1, 0] : Fin 2 → ℝ))
      ((-Real.exp (-t)) • (![1, 0] : Fin 2 → ℝ)) t := by
  simpa [mul_comm] using ((hasDerivAt_neg t).exp).smul_const (![1, 0] : Fin 2 → ℝ)

private lemma posSemidef_fromBlocks_one_zero_fin_two :
    (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (0 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose]
  · simp only [star_trivial]
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    conv_rhs => rw [hz]
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec,
      zero_mulVec, add_zero, sum_elim_dotProduct, dotProduct_zero]
    exact dotProduct_self_star_nonneg (z ∘ Sum.inl)

/-- Concrete non-degenerate `Fin 2` differentiable trajectory witness for `SatisfiesLTISystem`
with $x(t) = e^{-t} [1, 0]^\top$, $A = -I_2$, $B = 0$, $C = 0$, $D = 0$. -/
theorem satisfiesLTISystem_trajectory_witness_fin_two :
    let x : ℝ → Fin 2 → ℝ := fun t ↦ Real.exp (-t) • (![1, 0] : Fin 2 → ℝ)
    let x' : ℝ → Fin 2 → ℝ := fun t ↦ (-Real.exp (-t)) • (![1, 0] : Fin 2 → ℝ)
    let u : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let y : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    x 0 ≠ 0 ∧ ∀ t : ℝ, HasDerivAt x (x' t) t ∧
      SatisfiesLTISystem (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 0 (x t) (x' t) (u t) (y t) := by
  dsimp only
  refine ⟨fun h0 ↦ by simpa using congrFun h0 0, fun t ↦ ⟨hasDerivAt_exp_neg_fin_two t, ?_⟩⟩
  rw [satisfiesLTISystem_iff]; refine ⟨?_, by simp⟩
  ext i; fin_cases i <;> simp [neg_mulVec, one_mulVec]

/-- Concrete non-degenerate `Fin 2` differentiable trajectory witness for `SatisfiesDescriptorPH`
with $H = E = Q = I_2$, $J = 0$, $R = I_2$, $G = P = S = N = 0$, and $x(t) = e^{-t} [1, 0]^\top$. -/
theorem satisfiesDescriptorPH_trajectory_witness_fin_two :
    let x : ℝ → Fin 2 → ℝ := fun t ↦ Real.exp (-t) • (![1, 0] : Fin 2 → ℝ)
    let x' : ℝ → Fin 2 → ℝ := fun t ↦ (-Real.exp (-t)) • (![1, 0] : Fin 2 → ℝ)
    let u : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let y : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let Z : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks 1 0 0 0
    IsDescriptorLtiPH (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 (-1) Z Z Z 0 R ∧
    ∀ t : ℝ, HasDerivAt x (x' t) t ∧
      SatisfiesDescriptorPH (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-1) Z Z Z
        (x t) (x' t) (u t) (y t) := by
  dsimp only
  refine ⟨⟨Matrix.PosDef.one, by simp, by simp, posSemidef_fromBlocks_one_zero_fin_two,
    by rw [← fromBlocks_zero, fromBlocks_sub_eq]; simp⟩,
    fun t ↦ ⟨hasDerivAt_exp_neg_fin_two t, ?_⟩⟩
  rw [satisfiesDescriptorPH_iff_eq]; refine ⟨?_, by simp⟩
  ext i; fin_cases i <;> simp [neg_mulVec, one_mulVec]

/-- Concrete non-degenerate `Fin 2` differentiable trajectory witness for `SatisfiesCoEnergyPH`
with $H = I_2$, $J = 0$, $R = I_2$, $G = P = S = N = 0$, and $x(t) = e^{-t} [1, 0]^\top$. -/
theorem satisfiesCoEnergyPH_trajectory_witness_fin_two :
    let x : ℝ → Fin 2 → ℝ := fun t ↦ Real.exp (-t) • (![1, 0] : Fin 2 → ℝ)
    let x' : ℝ → Fin 2 → ℝ := fun t ↦ (-Real.exp (-t)) • (![1, 0] : Fin 2 → ℝ)
    let u : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let y : ℝ → Fin 2 → ℝ := fun _ ↦ 0
    let Z : Matrix (Fin 2) (Fin 2) ℝ := 0
    IsCoEnergyPHStructure (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 Z Z Z Z ∧
    ∀ t : ℝ, HasDerivAt x (x' t) t ∧
      SatisfiesCoEnergyPH (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 Z Z Z Z
        (x t) (x' t) (u t) (y t) := by
  dsimp only
  refine ⟨?_, fun t ↦ ⟨hasDerivAt_exp_neg_fin_two t, ?_⟩⟩
  · rw [isCoEnergyPHStructure_iff]
    refine ⟨Matrix.PosDef.one, by simp, by simp, ?_⟩
    simpa only [transpose_zero] using posSemidef_fromBlocks_one_zero_fin_two
  · rw [satisfiesCoEnergyPH_iff]; refine ⟨?_, by simp⟩
    ext i; fin_cases i <;> simp [neg_mulVec, one_mulVec]

end Witnesses

end Papers.arxiv_2204_13474
