module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.CemAuxProjection

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# CEM-GMsFEM Constrained Minimization, Saddle-Point Equivalence, and Multiscale Space

Formalizes global and localized constrained energy minimization problems (`\eqref{eq:min1_glo}`,
`\eqref{eq:min1}`), their saddle-point variational formulations (`\eqref{eq:var1_glo}`,
`\eqref{eq:var1}`), existence, uniqueness, and exact equivalence under reciprocal mass exchange
`IsSymmetricExchange Q`, the localized multiscale finite element space $\mathbf{V}_{\mathrm{ms}}$
(`\eqref{vms}`), linear independence and dimension $\sum_j L_j$, and a genuine-carrier
counterexample showing that minimization and saddle-point formulations diverge without reciprocal
symmetry (`arXiv:2205.11294v1`, Section 4.3 ) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_11294.IsGlobalCemMinimizer`,
  `Papers.arxiv_2205_11294.IsGlobalCemSaddlePoint`,
  `Papers.arxiv_2205_11294.IsLocalCemMinimizer`,
  `Papers.arxiv_2205_11294.IsLocalCemSaddlePoint`: global and oversampled localized constrained
  energy minimization and saddle-point variational predicates.
- `Papers.arxiv_2205_11294.existsUnique_globalCemMinimizer`,
  `Papers.arxiv_2205_11294.isGlobalCemMinimizer_iff_exists_saddlePoint`,
  `Papers.arxiv_2205_11294.existsUnique_globalCemSaddlePoint`,
  `Papers.arxiv_2205_11294.existsUnique_localCemMinimizer`,
  `Papers.arxiv_2205_11294.isLocalCemMinimizer_iff_exists_saddlePoint`,
  `Papers.arxiv_2205_11294.existsUnique_localCemSaddlePoint`: global and localized well-posedness
  and exact minimization/variational equivalence under `IsSymmetricExchange Q`.
- `Papers.arxiv_2205_11294.localCemBasisFun`, `Papers.arxiv_2205_11294.globalCemBasisFun`,
  `Papers.arxiv_2205_11294.multiscaleSubmodule`,
  `Papers.arxiv_2205_11294.linearIndependent_globalCemBasisFun`,
  `Papers.arxiv_2205_11294.finrank_multiscaleSubmodule`: localized multiscale basis functions,
  $\mathbf{V}_{\mathrm{ms}}$, linear independence, and dimension formula.
- `Papers.arxiv_2205_11294.exists_counterexample_cem_min_ne_var_of_asymmetric`: genuine-carrier
  counterexample with non-symmetric exchange where `\eqref{eq:min1}` has a unique minimizer that
  fails `\eqref{eq:var1}`.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`),
  Section 4.3: `\eqref{eq:min1_glo}`, `\eqref{eq:var1_glo}`, `\eqref{eq:min1}`,
  `\eqref{eq:var1}`, and `\eqref{vms}`.

## Formalization notes

- `Papers/arxiv_2205_11294/README.md` (`## Formalization Notes`): (1) `\eqref{eq:min1}` writes
  single-continuum $V_0(K_{j,m})$ in place of coupled $\mathbf{V}_0(K_{j,m})$ (corrected in
  `IsLocalCemMinimizer`); (2) `\eqref{eq:min1}` and `\eqref{eq:var1}` omit the reciprocal exchange
  symmetry hypothesis `IsSymmetricExchange Q` (witnessed by
  `exists_counterexample_cem_min_ne_var_of_asymmetric`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Global and Localized Constrained Minimization and Saddle-Point Predicates -/

section Predicates

variable {d N B : ℕ} {a b : Fin d → ℝ}
variable {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
variable {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}
variable (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
variable (G : CartesianBoxGrid d a b)
variable (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
variable (L_aux : G.CellIndex → ℕ)
variable (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j))

/-- Global constrained energy minimization problem `\eqref{eq:min1_glo}` on $\mathbf{V}$. -/
def IsGlobalCemMinimizer (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (FiniteElement.openBox a b)) : Prop :=
  IsPhiOrthogonal hκ G samples weights L_aux φ j k ψ ∧
    ∀ w : MultiContinuumSpace N (FiniteElement.openBox a b),
      IsPhiOrthogonal hκ G samples weights L_aux φ j k w →
        sampleGlobalEnergyForm hκ hQ samples weights ψ ψ ≤
          sampleGlobalEnergyForm hκ hQ samples weights w w

/-- Characterization of `IsGlobalCemMinimizer`. -/
@[simp, grind =]
theorem isGlobalCemMinimizer_iff (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (FiniteElement.openBox a b)) :
    IsGlobalCemMinimizer hκ hQ G samples weights L_aux φ j k ψ ↔
      IsPhiOrthogonal hκ G samples weights L_aux φ j k ψ ∧
        ∀ w : MultiContinuumSpace N (FiniteElement.openBox a b),
          IsPhiOrthogonal hκ G samples weights L_aux φ j k w →
            sampleGlobalEnergyForm hκ hQ samples weights ψ ψ ≤
              sampleGlobalEnergyForm hκ hQ samples weights w w := Iff.rfl

/-- Global saddle-point variational problem `\eqref{eq:var1_glo}` on
$\mathbf{V} \times \mathbf{V}_{\mathrm{aux}}$. -/
def IsGlobalCemSaddlePoint (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (FiniteElement.openBox a b)) (μ : globalAuxSubmodule G φ) : Prop :=
  (∀ v : MultiContinuumSpace N (FiniteElement.openBox a b),
      sampleGlobalEnergyForm hκ hQ samples weights ψ v +
        sampleGlobalMassForm hκ G samples weights
          (multiContinuumValueL N (FiniteElement.openBox a b) v) μ.1 = 0) ∧
    ∀ ν ∈ globalAuxSubmodule G φ, sampleGlobalMassForm hκ G samples weights
      (multiContinuumValueL N (FiniteElement.openBox a b) ψ - globalAuxBasisL2 G φ j k) ν = 0

/-- Characterization of `IsGlobalCemSaddlePoint`. -/
@[simp, grind =]
theorem isGlobalCemSaddlePoint_iff (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (FiniteElement.openBox a b)) (μ : globalAuxSubmodule G φ) :
    IsGlobalCemSaddlePoint hκ hQ G samples weights L_aux φ j k ψ μ ↔
      (∀ v : MultiContinuumSpace N (FiniteElement.openBox a b),
          sampleGlobalEnergyForm hκ hQ samples weights ψ v +
            sampleGlobalMassForm hκ G samples weights
              (multiContinuumValueL N (FiniteElement.openBox a b) v) μ.1 = 0) ∧
        ∀ ν ∈ globalAuxSubmodule G φ, sampleGlobalMassForm hκ G samples weights
          (multiContinuumValueL N (FiniteElement.openBox a b) ψ - globalAuxBasisL2 G φ j k) ν =
          0 := Iff.rfl

/-- Localized constrained energy minimization problem `\eqref{eq:min1}` on the coupled oversampled
space $\mathbf{V}_0(K_{j,m})$ (correcting the single-continuum $V_0(K_{j,m})$ notation typo in
`\eqref{eq:min1}`; see `Papers/arxiv_2205_11294/README.md`, `## Formalization Notes`). -/
def IsLocalCemMinimizer (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (G.oversampledBox j m)) : Prop :=
  IsPhiOrthogonal hκ G samples weights L_aux φ j k
      (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) ψ) ∧
    ∀ w : MultiContinuumSpace N (G.oversampledBox j m),
      IsPhiOrthogonal hκ G samples weights L_aux φ j k
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) w) →
        sampleGlobalEnergyForm hκ hQ samples weights
            (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) ψ)
            (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) ψ) ≤
          sampleGlobalEnergyForm hκ hQ samples weights
            (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) w)
            (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) w)

/-- Characterization of `IsLocalCemMinimizer`. -/
@[simp, grind =]
theorem isLocalCemMinimizer_iff (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (G.oversampledBox j m)) :
    IsLocalCemMinimizer hκ hQ G samples weights L_aux φ m j k ψ ↔
      IsPhiOrthogonal hκ G samples weights L_aux φ j k
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) ψ) ∧
        ∀ w : MultiContinuumSpace N (G.oversampledBox j m),
          IsPhiOrthogonal hκ G samples weights L_aux φ j k
              (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) w) →
            sampleGlobalEnergyForm hκ hQ samples weights
                (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) ψ)
                (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) ψ) ≤
              sampleGlobalEnergyForm hκ hQ samples weights
                (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) w)
                (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) w) := Iff.rfl

/-- Localized saddle-point variational problem `\eqref{eq:var1}` on
$\mathbf{V}_0(K_{j,m}) \times \mathbf{V}_{\mathrm{aux}}(K_{j,m})$. -/
def IsLocalCemSaddlePoint (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (G.oversampledBox j m)) (μ : oversampledAuxSubmodule G φ m j) :
    Prop :=
  (∀ v : MultiContinuumSpace N (G.oversampledBox j m),
      sampleGlobalEnergyForm hκ hQ samples weights
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) ψ)
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) v) +
        sampleGlobalMassForm hκ G samples weights (multiContinuumValueL N
          (FiniteElement.openBox a b) (extendMultiContinuumByZeroL
            (G.oversampledBox_le_openBox j m) v)) μ.1 = 0) ∧
    ∀ ν ∈ oversampledAuxSubmodule G φ m j, sampleGlobalMassForm hκ G samples weights
      (multiContinuumValueL N (FiniteElement.openBox a b) (extendMultiContinuumByZeroL
        (G.oversampledBox_le_openBox j m) ψ) - globalAuxBasisL2 G φ j k) ν = 0

/-- Characterization of `IsLocalCemSaddlePoint`. -/
@[simp, grind =]
theorem isLocalCemSaddlePoint_iff (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (G.oversampledBox j m)) (μ : oversampledAuxSubmodule G φ m j) :
    IsLocalCemSaddlePoint hκ hQ G samples weights L_aux φ m j k ψ μ ↔
      (∀ v : MultiContinuumSpace N (G.oversampledBox j m),
          sampleGlobalEnergyForm hκ hQ samples weights
              (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) ψ)
              (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) v) +
            sampleGlobalMassForm hκ G samples weights (multiContinuumValueL N
              (FiniteElement.openBox a b) (extendMultiContinuumByZeroL
                (G.oversampledBox_le_openBox j m) v)) μ.1 = 0) ∧
        ∀ ν ∈ oversampledAuxSubmodule G φ m j, sampleGlobalMassForm hκ G samples weights
          (multiContinuumValueL N (FiniteElement.openBox a b) (extendMultiContinuumByZeroL
            (G.oversampledBox_le_openBox j m) ψ) - globalAuxBasisL2 G φ j k) ν = 0 := Iff.rfl

end Predicates

/-! ### 2. Abstract Hilbert Constrained Minimization and Saddle-Point Equivalence -/

section AbstractHilbertSaddlePoint

private def symBilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (A + A.flip)

@[simp]
private theorem symBilin_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) : symBilin A x y = (1 / 2 : ℝ) * (A x y + A y x) := by
  simp [symBilin, smul_apply, add_apply, ContinuousLinearMap.flip_apply, mul_add]

private theorem symBilin_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (x : E) : symBilin A x x = A x x := by
  simp; ring

private theorem symBilin_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) : symBilin A x y = symBilin A y x := by
  simp only [symBilin_apply, add_comm]

private theorem isCoercive_symBilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E →L[ℝ] ℝ} (hA : IsCoercive A) : IsCoercive (symBilin A) := by
  rcases hA with ⟨c, hc, hle⟩
  exact ⟨c, hc, fun x ↦ by rw [symBilin_self]; exact hle x⟩

private theorem bilin_add_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (hA_symm : ∀ x y, A x y = A y x) (x y : E) :
    A (x + y) (x + y) = A x x + 2 * A x y + A y y := by
  simp only [map_add, add_apply, hA_symm y x]; ring

private theorem is_constrained_min_iff_ker_ortho {E Λ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (hA_symm : ∀ x y, A x y = A y x) (hA_nn : ∀ x, 0 ≤ A x x)
    (T : E →L[ℝ] Λ) {target : Λ} {ψ : E} (hψ : T ψ = target) :
    (∀ w : E, T w = target → A ψ ψ ≤ A w w) ↔ ∀ z : E, T z = 0 → A ψ z = 0 := by
  constructor
  · intro hmin z hz
    let t : ℝ := -(A ψ z) / (A z z + 1)
    have hden : 0 < A z z + 1 := by linarith [hA_nn z]
    have hle := hmin (ψ + t • z) (by rw [map_add, map_smul, hz, smul_zero, add_zero, hψ])
    rw [bilin_add_self A hA_symm] at hle
    simp only [map_smul, smul_apply, smul_eq_mul] at hle
    have hbound : 2 * (t * A ψ z) + t * (t * A z z) ≤ 2 * (t * A ψ z) + t ^ 2 * (A z z + 1) := by
      nlinarith [sq_nonneg t]
    have hval : 2 * (t * A ψ z) + t ^ 2 * (A z z + 1) = -((A ψ z) ^ 2 / (A z z + 1)) := by
      dsimp only [t]; field_simp [hden.ne']; ring
    have hsq : (A ψ z) ^ 2 / (A z z + 1) ≤ 0 := by linarith
    have hsq0 : (A ψ z) ^ 2 ≤ 0 := by
      nlinarith [div_mul_cancel₀ ((A ψ z) ^ 2) hden.ne', hden]
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  · intro hker w hw
    have hAz := hker (w - ψ) (by rw [map_sub, hw, hψ, sub_self])
    have hexp : A w w = A ψ ψ + 2 * A ψ (w - ψ) + A (w - ψ) (w - ψ) := by
      simpa [add_sub_cancel] using bilin_add_self A hA_symm ψ (w - ψ)
    rw [hexp, hAz, mul_zero, add_zero]; linarith [hA_nn (w - ψ)]

private theorem existsUnique_constrained_min {E Λ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [T2Space Λ]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (hA_symm : ∀ x y, A x y = A y x) (hA_co : IsCoercive A)
    (T : E →L[ℝ] Λ) (hT_surj : Function.Surjective T) (target : Λ) :
    ∃! ψ : E, T ψ = target ∧ ∀ w : E, T w = target → A ψ ψ ≤ A w w := by
  obtain ⟨ψ₀, hψ₀⟩ := hT_surj target
  let K : Submodule ℝ E := LinearMap.ker T.toLinearMap
  have : CompleteSpace K := (isClosed_eq T.continuous continuous_const).completeSpace_coe
  let A_K : K →L[ℝ] K →L[ℝ] ℝ := A.bilinearComp K.subtypeL K.subtypeL
  have hAK_co : IsCoercive A_K := by
    rcases hA_co with ⟨c, hc, hle⟩
    exact ⟨c, hc, fun z ↦ by simpa [A_K, Submodule.norm_coe] using hle z.1⟩
  obtain ⟨u, hu, _⟩ := hAK_co.existsUnique_forall_eq (-(A ψ₀).comp K.subtypeL)
  let ψ : E := ψ₀ + u.1
  have hTψ : T ψ = target := by rw [map_add, hψ₀, show T u.1 = 0 from u.2, add_zero]
  have hker : ∀ z : E, T z = 0 → A ψ z = 0 := fun z hz ↦ by
    have hzu := hu ⟨z, hz⟩
    simp only [A_K, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      neg_apply, Submodule.subtypeL_apply] at hzu
    rw [map_add, add_apply]; linarith
  refine ⟨ψ, ⟨hTψ, (is_constrained_min_iff_ker_ortho A hA_symm hA_co.apply_self_nonneg T hTψ).mpr
    hker⟩, fun ψ' ⟨hTψ', hmin'⟩ ↦ ?_⟩
  rcases hA_co with ⟨c, hc, hle⟩
  have hAz := hker (ψ' - ψ) (by rw [map_sub, hTψ', hTψ, sub_self])
  have hexp : A ψ' ψ' = A ψ ψ + 2 * A ψ (ψ' - ψ) + A (ψ' - ψ) (ψ' - ψ) := by
    simpa [add_sub_cancel] using bilin_add_self A hA_symm ψ (ψ' - ψ)
  have hle0 : A (ψ' - ψ) (ψ' - ψ) ≤ 0 := by linarith [hmin' ψ hTψ, hexp, hAz]
  have hnorm0 : ‖ψ' - ψ‖ = 0 := by
    by_contra hne
    have hn : 0 < ‖ψ' - ψ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    linarith [hle (ψ' - ψ), mul_pos (mul_pos hc hn) hn]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private theorem ker_ortho_iff_existsUnique_multiplier {E Λ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [FiniteDimensional ℝ Λ] [CompleteSpace Λ]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (R : Λ →L[ℝ] Λ →L[ℝ] ℝ) (hR_co : IsCoercive R)
    (T : E →L[ℝ] Λ) (hT_surj : Function.Surjective T) (ψ : E) :
    (∀ z : E, T z = 0 → A ψ z = 0) ↔ ∃! μ : Λ, ∀ v : E, A ψ v + R (T v) μ = 0 := by
  constructor
  · intro hker
    let b := Module.finBasis ℝ Λ
    let S : Λ →L[ℝ] E := (b.constr ℝ fun i ↦ Function.surjInv hT_surj (b i)).toContinuousLinearMap
    have hTS : ∀ x : Λ, T (S x) = x := by
      have hcomp : T.toLinearMap.comp S.toLinearMap = LinearMap.id :=
        b.ext fun i ↦ by
          simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_coe, id_eq]
          have hS : S (b i) = Function.surjInv hT_surj (b i) :=
            Module.Basis.constr_basis b ℝ (fun i ↦ Function.surjInv hT_surj (b i)) i
          rw [hS, Function.surjInv_eq hT_surj]
      exact fun x ↦ LinearMap.congr_fun hcomp x
    have hRflip_co : IsCoercive R.flip := by
      rcases hR_co with ⟨c, hc, hle⟩
      exact ⟨c, hc, fun x ↦ by simpa [ContinuousLinearMap.flip_apply] using hle x⟩
    obtain ⟨μ, hμ, hμ_uniq⟩ := hRflip_co.existsUnique_forall_eq (-(A ψ).comp S)
    refine ⟨μ, fun v ↦ ?_, fun μ' hμ' ↦ hμ_uniq μ' fun y ↦ ?_⟩
    · have hAv := hker (v - S (T v)) (by rw [map_sub, hTS, sub_self])
      rw [map_sub, sub_eq_zero] at hAv
      have hmy := hμ (T v)
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, neg_apply] at hmy
      linarith
    · have hy := hμ' (S y); rw [hTS] at hy
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, neg_apply]
      linarith
  · rintro ⟨μ, hμ, _⟩ z hz
    have hzv := hμ z; rw [hz, map_zero, zero_apply, add_zero] at hzv; exact hzv

private theorem constrained_min_iff_exists_saddlePoint {E Λ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [FiniteDimensional ℝ Λ] [CompleteSpace Λ]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (hA_symm : ∀ x y, A x y = A y x) (hA_nn : ∀ x, 0 ≤ A x x)
    (R : Λ →L[ℝ] Λ →L[ℝ] ℝ) (hR_co : IsCoercive R) (T : E →L[ℝ] Λ)
    (hT_surj : Function.Surjective T) (target : Λ) (ψ : E) :
    (T ψ = target ∧ ∀ w : E, T w = target → A ψ ψ ≤ A w w) ↔
      ∃ μ : Λ, (∀ v : E, A ψ v + R (T v) μ = 0) ∧ T ψ = target := by
  constructor
  · rintro ⟨hTψ, hmin⟩
    obtain ⟨μ, hμ, _⟩ := (ker_ortho_iff_existsUnique_multiplier A R hR_co T hT_surj ψ).mp
      ((is_constrained_min_iff_ker_ortho A hA_symm hA_nn T hTψ).mp hmin)
    exact ⟨μ, hμ, hTψ⟩
  · rintro ⟨μ, hvar, hTψ⟩
    exact ⟨hTψ, (is_constrained_min_iff_ker_ortho A hA_symm hA_nn T hTψ).mpr fun z hz ↦ by
      have hzv := hvar z; rw [hz, map_zero, zero_apply, add_zero] at hzv; exact hzv⟩

private theorem existsUnique_constrained_saddlePoint {E Λ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ] [FiniteDimensional ℝ Λ] [CompleteSpace Λ]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (hA_symm : ∀ x y, A x y = A y x) (hA_co : IsCoercive A)
    (R : Λ →L[ℝ] Λ →L[ℝ] ℝ) (hR_co : IsCoercive R) (T : E →L[ℝ] Λ)
    (hT_surj : Function.Surjective T) (target : Λ) :
    ∃! p : E × Λ, (∀ v : E, A p.1 v + R (T v) p.2 = 0) ∧ T p.1 = target := by
  obtain ⟨ψ, ⟨hTψ, hmin⟩, hψ_u⟩ := existsUnique_constrained_min A hA_symm hA_co T hT_surj target
  obtain ⟨μ, hμ, hμ_u⟩ := (ker_ortho_iff_existsUnique_multiplier A R hR_co T hT_surj ψ).mp
    ((is_constrained_min_iff_ker_ortho A hA_symm hA_co.apply_self_nonneg T hTψ).mp hmin)
  refine ⟨⟨ψ, μ⟩, ⟨hμ, hTψ⟩, fun ⟨ψ', μ'⟩ ⟨hvar', hTψ'⟩ ↦ ?_⟩
  have hψ' : ψ' = ψ := hψ_u ψ' ((constrained_min_iff_exists_saddlePoint A hA_symm
    hA_co.apply_self_nonneg R hR_co T hT_surj target ψ').mpr ⟨μ', hvar', hTψ'⟩)
  subst hψ'
  exact Prod.ext rfl (hμ_u μ' hvar')

end AbstractHilbertSaddlePoint

/-! ### 3. Global and Localized Existence, Uniqueness, and Equivalence -/

section ExistenceAndEquivalence

variable {d N B : ℕ} {a b : Fin d → ℝ}
variable {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
variable {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

private theorem globalAuxBasisL2_mem_global (G : CartesianBoxGrid d a b)
    {L_aux : G.CellIndex → ℕ}
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j))
    (j : G.CellIndex) (k : Fin (L_aux j)) :
    globalAuxBasisL2 G φ j k ∈ globalAuxSubmodule G φ := by
  rw [globalAuxSubmodule_def]; exact Submodule.subset_span ⟨j, k, rfl⟩

private theorem globalAuxBasisL2_mem_oversampled (G : CartesianBoxGrid d a b)
    {L_aux : G.CellIndex → ℕ}
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j))
    (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j)) :
    globalAuxBasisL2 G φ j k ∈ oversampledAuxSubmodule G φ m j := by
  rw [oversampledAuxSubmodule_def]
  exact Submodule.subset_span ⟨j, G.mem_oversampledIndices_self j m, k, rfl⟩

private def globalAuxProjL (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    {L_aux : G.CellIndex → ℕ}
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j))
    (hortho : ∀ j k l,
      sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j l) = if k = l then 1 else 0) :
    MultiContinuumSpace N (FiniteElement.openBox a b) →L[ℝ] globalAuxSubmodule G φ :=
  ((globalAuxProj hκ G samples weights L_aux φ).comp
    (multiContinuumValueL N (FiniteElement.openBox a b))).codRestrict (globalAuxSubmodule G φ)
    fun _ ↦ globalAuxProj_mem hκ G samples weights hortho _

private def globalAuxMassSub (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    {L_aux : G.CellIndex → ℕ}
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j)) :
    globalAuxSubmodule G φ →L[ℝ] globalAuxSubmodule G φ →L[ℝ] ℝ :=
  (sampleGlobalMassForm hκ G samples weights).bilinearComp
    (globalAuxSubmodule G φ).subtypeL (globalAuxSubmodule G φ).subtypeL

private theorem isCoercive_globalAuxMassSub (hd : 0 < d) (hB : 0 < B)
    (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b))
    {weights : Fin B → ℝ} (hw : ∀ s, 0 < weights s) {L_aux : G.CellIndex → ℕ}
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j)) :
    IsCoercive (globalAuxMassSub hκ G samples weights φ) := by
  rcases isCoercive_sampleGlobalMassForm hd hB hκ G samples hw with ⟨c, hc, hle⟩
  exact ⟨c, hc, fun ν ↦ by simpa [globalAuxMassSub, Submodule.norm_coe] using hle ν.1⟩

private theorem globalAuxMassSub_proj (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    {L_aux : G.CellIndex → ℕ}
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j))
    (hortho : ∀ j k l,
      sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j l) = if k = l then 1 else 0)
    (v : MultiContinuumSpace N (FiniteElement.openBox a b)) (μ : globalAuxSubmodule G φ) :
    sampleGlobalMassForm hκ G samples weights
        (multiContinuumValueL N (FiniteElement.openBox a b) v) μ.1 =
      globalAuxMassSub hκ G samples weights φ
        (globalAuxProjL hκ G samples weights φ hortho v) μ := by
  have h0 := sampleGlobalMassForm_sub_globalAuxProj_eq_zero hκ G samples weights hortho
    (multiContinuumValueL N (FiniteElement.openBox a b) v) μ.2
  rw [map_sub, sub_apply, sub_eq_zero] at h0; exact h0

private def localEnergyForm (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (m : ℕ) (j : G.CellIndex) :
    MultiContinuumSpace N (G.oversampledBox j m) →L[ℝ]
      MultiContinuumSpace N (G.oversampledBox j m) →L[ℝ] ℝ :=
  (sampleGlobalEnergyForm hκ hQ samples weights).bilinearComp
    (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m))
    (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m))

private theorem localEnergyForm_apply (hκ : IsConductivityFamily κ κ_min κ_max)
    (hQ : IsExchangeFamily Q β_min β_max) (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    (m : ℕ) (j : G.CellIndex) (x y : MultiContinuumSpace N (G.oversampledBox j m)) :
    localEnergyForm hκ hQ G samples weights m j x y =
      sampleGlobalEnergyForm hκ hQ samples weights
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) x)
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) y) := rfl

private theorem isCoercive_localEnergyForm (hd : 0 < d) (hB : 0 < B)
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b))
    {weights : Fin B → ℝ} (hw : ∀ s, 0 < weights s) (m : ℕ) (j : G.CellIndex) :
    IsCoercive (localEnergyForm hκ hQ G samples weights m j) := by
  rcases isCoercive_sampleGlobalEnergyForm hd hB hκ hQ hQ_symm (fun r ↦ (G.lt_bounds r).le)
    samples hw with ⟨c, hc, hle⟩
  exact ⟨c, hc, fun w ↦ by
    have hw_norm : ‖extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) w‖ = ‖w‖ :=
      norm_extendMultiContinuumByZeroL _ w
    have hloc : localEnergyForm hκ hQ G samples weights m j w w =
        sampleGlobalEnergyForm hκ hQ samples weights
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) w)
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) w) := rfl
    rw [hloc, ← hw_norm]; exact hle _⟩

private def oversampledAuxProjL (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    {L_aux : G.CellIndex → ℕ}
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j))
    (hortho : ∀ j k l,
      sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j l) = if k = l then 1 else 0)
    (m : ℕ) (j : G.CellIndex) :
    MultiContinuumSpace N (G.oversampledBox j m) →L[ℝ] oversampledAuxSubmodule G φ m j :=
  ((oversampledAuxProj hκ G samples weights L_aux φ m j).comp
    ((multiContinuumValueL N (FiniteElement.openBox a b)).comp
      (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m)))).codRestrict
    (oversampledAuxSubmodule G φ m j)
    fun _ ↦ oversampledAuxProj_mem hκ G samples weights hortho m j _

private def oversampledAuxMassSub (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    {L_aux : G.CellIndex → ℕ}
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j))
    (m : ℕ) (j : G.CellIndex) :
    oversampledAuxSubmodule G φ m j →L[ℝ] oversampledAuxSubmodule G φ m j →L[ℝ] ℝ :=
  (sampleGlobalMassForm hκ G samples weights).bilinearComp
    (oversampledAuxSubmodule G φ m j).subtypeL (oversampledAuxSubmodule G φ m j).subtypeL

private theorem isCoercive_oversampledAuxMassSub (hd : 0 < d) (hB : 0 < B)
    (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b))
    {weights : Fin B → ℝ} (hw : ∀ s, 0 < weights s) {L_aux : G.CellIndex → ℕ}
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j))
    (m : ℕ) (j : G.CellIndex) :
    IsCoercive (oversampledAuxMassSub hκ G samples weights φ m j) := by
  rcases isCoercive_sampleGlobalMassForm hd hB hκ G samples hw with ⟨c, hc, hle⟩
  exact ⟨c, hc, fun ν ↦ by simpa [oversampledAuxMassSub, Submodule.norm_coe] using hle ν.1⟩

private theorem oversampledAuxMassSub_proj (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    {L_aux : G.CellIndex → ℕ}
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j))
    (hortho : ∀ j k l,
      sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j l) = if k = l then 1 else 0)
    (m : ℕ) (j : G.CellIndex) (v : MultiContinuumSpace N (G.oversampledBox j m))
    (μ : oversampledAuxSubmodule G φ m j) :
    sampleGlobalMassForm hκ G samples weights (multiContinuumValueL N (FiniteElement.openBox a b)
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) v)) μ.1 =
      oversampledAuxMassSub hκ G samples weights φ m j
        (oversampledAuxProjL hκ G samples weights φ hortho m j v) μ := by
  have h0 := sampleGlobalMassForm_sub_oversampledAuxProj_eq_zero hκ G samples weights hortho m j
    (multiContinuumValueL N (FiniteElement.openBox a b)
      (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) v)) μ.2
  rw [map_sub, sub_apply, sub_eq_zero] at h0; exact h0

private theorem oversampledAuxProjL_eq_target_iff (hd : 0 < d) (hB : 0 < B)
    (hκ : IsConductivityFamily κ κ_min κ_max) (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b))
    {weights : Fin B → ℝ} (hw : ∀ s, 0 < weights s) {L_aux : G.CellIndex → ℕ}
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j))
    (hortho : ∀ j k l,
      sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j l) = if k = l then 1 else 0)
    (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (G.oversampledBox j m)) :
    oversampledAuxProjL hκ G samples weights φ hortho m j ψ =
        ⟨globalAuxBasisL2 G φ j k, globalAuxBasisL2_mem_oversampled G φ m j k⟩ ↔
      IsPhiOrthogonal hκ G samples weights L_aux φ j k
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) ψ) := by
  let tgt : oversampledAuxSubmodule G φ m j :=
    ⟨globalAuxBasisL2 G φ j k, globalAuxBasisL2_mem_oversampled G φ m j k⟩
  rw [← oversampled_aux_ortho_iff_isPhiOrthogonal hκ G samples weights hortho m j k ψ]
  constructor
  · intro heq ν hν
    have h0 := sampleGlobalMassForm_sub_oversampledAuxProj_eq_zero hκ G samples weights hortho m j
      (multiContinuumValueL N (FiniteElement.openBox a b)
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) ψ)) hν
    have h1 : oversampledAuxProj hκ G samples weights L_aux φ m j (multiContinuumValueL N
        (FiniteElement.openBox a b) (extendMultiContinuumByZeroL
          (G.oversampledBox_le_openBox j m) ψ)) = globalAuxBasisL2 G φ j k :=
      congrArg Subtype.val heq
    rwa [h1] at h0
  · intro hν
    rcases isCoercive_oversampledAuxMassSub hd hB hκ G samples hw φ m j with ⟨c, hc, hle⟩
    let δ : oversampledAuxSubmodule G φ m j :=
      oversampledAuxProjL hκ G samples weights φ hortho m j ψ - tgt
    have h0 := hν δ.1 δ.2
    have hproj := oversampledAuxMassSub_proj hκ G samples weights φ hortho m j ψ δ
    have hR0 : sampleGlobalMassForm hκ G samples weights δ.1 δ.1 = 0 := by
      rw [map_sub, sub_apply] at h0
      have hδ1 : δ.1 = (oversampledAuxProjL hκ G samples weights φ hortho m j ψ).1 -
          globalAuxBasisL2 G φ j k := rfl
      have hlin : sampleGlobalMassForm hκ G samples weights
            ((oversampledAuxProjL hκ G samples weights φ hortho m j ψ).1 -
              globalAuxBasisL2 G φ j k) δ.1 =
          sampleGlobalMassForm hκ G samples weights
            (oversampledAuxProjL hκ G samples weights φ hortho m j ψ).1 δ.1 -
          sampleGlobalMassForm hκ G samples weights (globalAuxBasisL2 G φ j k) δ.1 := by
        rw [map_sub, sub_apply]
      have h1 : sampleGlobalMassForm hκ G samples weights
          (oversampledAuxProjL hκ G samples weights φ hortho m j ψ).1 δ.1 =
          oversampledAuxMassSub hκ G samples weights φ m j
            (oversampledAuxProjL hκ G samples weights φ hortho m j ψ) δ := rfl
      calc sampleGlobalMassForm hκ G samples weights δ.1 δ.1
          = sampleGlobalMassForm hκ G samples weights
              ((oversampledAuxProjL hκ G samples weights φ hortho m j ψ).1 -
                globalAuxBasisL2 G φ j k) δ.1 := by rw [hδ1]
        _ = sampleGlobalMassForm hκ G samples weights
              (oversampledAuxProjL hκ G samples weights φ hortho m j ψ).1 δ.1 -
            sampleGlobalMassForm hκ G samples weights (globalAuxBasisL2 G φ j k) δ.1 := hlin
        _ = oversampledAuxMassSub hκ G samples weights φ m j
              (oversampledAuxProjL hκ G samples weights φ hortho m j ψ) δ -
            sampleGlobalMassForm hκ G samples weights (globalAuxBasisL2 G φ j k) δ.1 := by rw [h1]
        _ = 0 := by rw [← hproj]; exact h0
    have hcδ : c * ‖δ‖ * ‖δ‖ ≤ sampleGlobalMassForm hκ G samples weights δ.1 δ.1 := hle δ
    rw [hR0] at hcδ
    have hnorm0 : ‖δ‖ = 0 := by
      by_contra hne
      have hn : 0 < ‖δ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      linarith [mul_pos (mul_pos hc hn) hn]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Linear independence of the $R$-orthonormal auxiliary modes `globalAuxBasisL2`. -/
theorem linearIndependent_globalAuxBasisL2 (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid d a b)
    (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b)) (weights : Fin B → ℝ)
    {L_aux : G.CellIndex → ℕ}
    (φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j))
    (hortho : ∀ j k l,
      sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j l) = if k = l then 1 else 0) :
    LinearIndependent ℝ
      (fun p : (Σ j : G.CellIndex, Fin (L_aux j)) ↦ globalAuxBasisL2 G φ p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have hp := congrArg (fun v ↦ sampleGlobalMassForm hκ G samples weights v
    (globalAuxBasisL2 G φ p.1 p.2)) hc
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    map_zero, zero_apply] at hp
  rw [Finset.sum_eq_single p (fun q _ hqp ↦ by
      rw [sampleGlobalMassForm_globalAuxBasisL2 hκ G samples weights hortho q.1 q.2 p.1 p.2,
        ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h) hqp, mul_zero])
    (fun hp' ↦ absurd (Finset.mem_univ p) hp'),
    sampleGlobalMassForm_globalAuxBasisL2 hκ G samples weights hortho p.1 p.2 p.1 p.2,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one] at hp
  exact hp

section WithSymmetricExchange

variable (hd : 0 < d) (hB : 0 < B)
variable (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
variable (hQ_symm : IsSymmetricExchange Q) (G : CartesianBoxGrid d a b)
variable (samples : Fin B → MultiContinuumSpace N (FiniteElement.openBox a b))
variable {weights : Fin B → ℝ} (hw : ∀ s, 0 < weights s) {L_aux : G.CellIndex → ℕ}
variable {φ : ∀ j : G.CellIndex, Fin (L_aux j) → LocalContinuumSpace N (G.cellBox j)}
variable (hortho : ∀ j k l,
  sampleLocalMassH1Form hκ G j samples weights (φ j k) (φ j l) = if k = l then 1 else 0)
include hd hB hQ_symm hw hortho

omit hd hB hQ_symm hw in
private theorem isGlobalCemSaddlePoint_iff_abstract (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (FiniteElement.openBox a b)) (μ : globalAuxSubmodule G φ) :
    IsGlobalCemSaddlePoint hκ hQ G samples weights L_aux φ j k ψ μ ↔
      (∀ v, sampleGlobalEnergyForm hκ hQ samples weights ψ v +
          globalAuxMassSub hκ G samples weights φ
            (globalAuxProjL hκ G samples weights φ hortho v) μ = 0) ∧
        globalAuxProjL hκ G samples weights φ hortho ψ =
          ⟨globalAuxBasisL2 G φ j k, globalAuxBasisL2_mem_global G φ j k⟩ := by
  rw [isGlobalCemSaddlePoint_iff]
  refine and_congr (forall_congr' fun v ↦ by rw [globalAuxMassSub_proj]) ?_
  exact ⟨fun h ↦ Subtype.ext ((isPhiOrthogonal_iff_globalAuxProj_eq hκ G samples weights hortho
      j k ψ).mp ((isPhiOrthogonal_iff_forall_aux hκ G samples weights hortho j k ψ).mpr h)),
    fun h ↦ (isPhiOrthogonal_iff_forall_aux hκ G samples weights hortho j k ψ).mp
      ((isPhiOrthogonal_iff_globalAuxProj_eq hκ G samples weights hortho j k ψ).mpr
        (congrArg Subtype.val h))⟩

omit hQ_symm in
private theorem isLocalCemSaddlePoint_iff_abstract (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (G.oversampledBox j m))
    (μ : oversampledAuxSubmodule G φ m j) :
    IsLocalCemSaddlePoint hκ hQ G samples weights L_aux φ m j k ψ μ ↔
      (∀ v, localEnergyForm hκ hQ G samples weights m j ψ v +
          oversampledAuxMassSub hκ G samples weights φ m j
            (oversampledAuxProjL hκ G samples weights φ hortho m j v) μ = 0) ∧
        oversampledAuxProjL hκ G samples weights φ hortho m j ψ =
          ⟨globalAuxBasisL2 G φ j k, globalAuxBasisL2_mem_oversampled G φ m j k⟩ := by
  rw [isLocalCemSaddlePoint_iff]
  refine and_congr (forall_congr' fun v ↦ iff_of_eq (congrArg (· = 0)
    (congrArg₂ (· + ·) rfl (oversampledAuxMassSub_proj hκ G samples weights φ hortho m j v μ)))) ?_
  exact (oversampled_aux_ortho_iff_isPhiOrthogonal hκ G samples weights hortho m j k ψ).trans
    (oversampledAuxProjL_eq_target_iff hd hB hκ G samples hw φ hortho m j k ψ).symm

/-- Existence and uniqueness of the global CEM constrained energy minimizer
(`\eqref{eq:min1_glo}`) under `IsSymmetricExchange Q`. -/
theorem existsUnique_globalCemMinimizer (j : G.CellIndex) (k : Fin (L_aux j)) :
    ∃! ψ : MultiContinuumSpace N (FiniteElement.openBox a b),
      IsGlobalCemMinimizer hκ hQ G samples weights L_aux φ j k ψ := by
  let tgt : globalAuxSubmodule G φ :=
    ⟨globalAuxBasisL2 G φ j k, globalAuxBasisL2_mem_global G φ j k⟩
  have hT_iff (w : MultiContinuumSpace N (FiniteElement.openBox a b)) :
      globalAuxProjL hκ G samples weights φ hortho w = tgt ↔
        IsPhiOrthogonal hκ G samples weights L_aux φ j k w :=
    ⟨fun h ↦ (isPhiOrthogonal_iff_globalAuxProj_eq hκ G samples weights hortho j k w).mpr
        (congrArg Subtype.val h),
      fun h ↦ Subtype.ext
        ((isPhiOrthogonal_iff_globalAuxProj_eq hκ G samples weights hortho j k w).mp h)⟩
  simp_rw [isGlobalCemMinimizer_iff, ← hT_iff]
  exact existsUnique_constrained_min
    (E := MultiContinuumSpace N (FiniteElement.openBox a b))
    (Λ := globalAuxSubmodule G φ)
    (sampleGlobalEnergyForm hκ hQ samples weights)
    (sampleGlobalEnergyForm_symm hκ hQ hQ_symm samples weights)
    (isCoercive_sampleGlobalEnergyForm hd hB hκ hQ hQ_symm (fun r ↦ (G.lt_bounds r).le) samples hw)
    (globalAuxProjL hκ G samples weights φ hortho)
    (globalAuxProj_comp_valueL_surjective hκ G samples weights hortho) tgt

/-- Exact equivalence between global constrained energy minimization (`\eqref{eq:min1_glo}`) and
the global saddle-point variational formulation (`\eqref{eq:var1_glo}`) under
`IsSymmetricExchange Q`. -/
theorem isGlobalCemMinimizer_iff_exists_saddlePoint (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (FiniteElement.openBox a b)) :
    IsGlobalCemMinimizer hκ hQ G samples weights L_aux φ j k ψ ↔
      ∃ μ : globalAuxSubmodule G φ,
        IsGlobalCemSaddlePoint hκ hQ G samples weights L_aux φ j k ψ μ := by
  let tgt : globalAuxSubmodule G φ :=
    ⟨globalAuxBasisL2 G φ j k, globalAuxBasisL2_mem_global G φ j k⟩
  have hT_iff (w : MultiContinuumSpace N (FiniteElement.openBox a b)) :
      globalAuxProjL hκ G samples weights φ hortho w = tgt ↔
        IsPhiOrthogonal hκ G samples weights L_aux φ j k w :=
    ⟨fun h ↦ (isPhiOrthogonal_iff_globalAuxProj_eq hκ G samples weights hortho j k w).mpr
        (congrArg Subtype.val h),
      fun h ↦ Subtype.ext
        ((isPhiOrthogonal_iff_globalAuxProj_eq hκ G samples weights hortho j k w).mp h)⟩
  have hA_co := isCoercive_sampleGlobalEnergyForm hd hB hκ hQ hQ_symm
    (fun r ↦ (G.lt_bounds r).le) samples hw
  simp_rw [isGlobalCemMinimizer_iff, ← hT_iff,
    isGlobalCemSaddlePoint_iff_abstract hκ hQ G samples hortho j k]
  exact constrained_min_iff_exists_saddlePoint
    (E := MultiContinuumSpace N (FiniteElement.openBox a b))
    (Λ := globalAuxSubmodule G φ)
    (sampleGlobalEnergyForm hκ hQ samples weights)
    (sampleGlobalEnergyForm_symm hκ hQ hQ_symm samples weights) hA_co.apply_self_nonneg
    (globalAuxMassSub hκ G samples weights φ) (isCoercive_globalAuxMassSub hd hB hκ G samples hw φ)
    (globalAuxProjL hκ G samples weights φ hortho)
    (globalAuxProj_comp_valueL_surjective hκ G samples weights hortho) tgt ψ

/-- Existence and uniqueness of the global saddle-point pair `(ψ, μ)` solving `\eqref{eq:var1_glo}`
under `IsSymmetricExchange Q`. -/
theorem existsUnique_globalCemSaddlePoint (j : G.CellIndex) (k : Fin (L_aux j)) :
    ∃! p : MultiContinuumSpace N (FiniteElement.openBox a b) × globalAuxSubmodule G φ,
      IsGlobalCemSaddlePoint hκ hQ G samples weights L_aux φ j k p.1 p.2 := by
  simp_rw [isGlobalCemSaddlePoint_iff_abstract hκ hQ G samples hortho j k]
  exact existsUnique_constrained_saddlePoint
    (E := MultiContinuumSpace N (FiniteElement.openBox a b))
    (Λ := globalAuxSubmodule G φ)
    (sampleGlobalEnergyForm hκ hQ samples weights)
    (sampleGlobalEnergyForm_symm hκ hQ hQ_symm samples weights)
    (isCoercive_sampleGlobalEnergyForm hd hB hκ hQ hQ_symm (fun r ↦ (G.lt_bounds r).le) samples hw)
    (globalAuxMassSub hκ G samples weights φ) (isCoercive_globalAuxMassSub hd hB hκ G samples hw φ)
    (globalAuxProjL hκ G samples weights φ hortho)
    (globalAuxProj_comp_valueL_surjective hκ G samples weights hortho)
    ⟨globalAuxBasisL2 G φ j k, globalAuxBasisL2_mem_global G φ j k⟩

/-- Existence and uniqueness of the localized CEM constrained energy minimizer (`\eqref{eq:min1}`)
under `IsSymmetricExchange Q`. -/
theorem existsUnique_localCemMinimizer (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j)) :
    ∃! ψ : MultiContinuumSpace N (G.oversampledBox j m),
      IsLocalCemMinimizer hκ hQ G samples weights L_aux φ m j k ψ := by
  let tgt : oversampledAuxSubmodule G φ m j :=
    ⟨globalAuxBasisL2 G φ j k, globalAuxBasisL2_mem_oversampled G φ m j k⟩
  have hT_iff (w) : oversampledAuxProjL hκ G samples weights φ hortho m j w = tgt ↔
      IsPhiOrthogonal hκ G samples weights L_aux φ j k
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) w) :=
    oversampledAuxProjL_eq_target_iff hd hB hκ G samples hw φ hortho m j k w
  simp_rw [isLocalCemMinimizer_iff, ← hT_iff]
  exact existsUnique_constrained_min
    (E := MultiContinuumSpace N (G.oversampledBox j m))
    (Λ := oversampledAuxSubmodule G φ m j)
    (localEnergyForm hκ hQ G samples weights m j)
    (fun x y ↦ sampleGlobalEnergyForm_symm hκ hQ hQ_symm samples weights _ _)
    (isCoercive_localEnergyForm hd hB hκ hQ hQ_symm G samples hw m j)
    (oversampledAuxProjL hκ G samples weights φ hortho m j)
    (oversampledAuxProj_comp_extend_valueL_surjective hκ G samples weights hortho m j) tgt

/-- Exact equivalence between localized constrained energy minimization (`\eqref{eq:min1}`) and the
localized saddle-point variational formulation (`\eqref{eq:var1}`) under `IsSymmetricExchange Q`. -/
theorem isLocalCemMinimizer_iff_exists_saddlePoint (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j))
    (ψ : MultiContinuumSpace N (G.oversampledBox j m)) :
    IsLocalCemMinimizer hκ hQ G samples weights L_aux φ m j k ψ ↔
      ∃ μ : oversampledAuxSubmodule G φ m j,
        IsLocalCemSaddlePoint hκ hQ G samples weights L_aux φ m j k ψ μ := by
  let tgt : oversampledAuxSubmodule G φ m j :=
    ⟨globalAuxBasisL2 G φ j k, globalAuxBasisL2_mem_oversampled G φ m j k⟩
  have hT_iff (w) : oversampledAuxProjL hκ G samples weights φ hortho m j w = tgt ↔
      IsPhiOrthogonal hκ G samples weights L_aux φ j k
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m) w) :=
    oversampledAuxProjL_eq_target_iff hd hB hκ G samples hw φ hortho m j k w
  simp_rw [isLocalCemMinimizer_iff, ← hT_iff,
    isLocalCemSaddlePoint_iff_abstract hd hB hκ hQ G samples hw hortho m j k]
  exact constrained_min_iff_exists_saddlePoint
    (E := MultiContinuumSpace N (G.oversampledBox j m))
    (Λ := oversampledAuxSubmodule G φ m j)
    (localEnergyForm hκ hQ G samples weights m j)
    (fun x y ↦ sampleGlobalEnergyForm_symm hκ hQ hQ_symm samples weights _ _)
    (isCoercive_localEnergyForm hd hB hκ hQ hQ_symm G samples hw m j).apply_self_nonneg
    (oversampledAuxMassSub hκ G samples weights φ m j)
    (isCoercive_oversampledAuxMassSub hd hB hκ G samples hw φ m j)
    (oversampledAuxProjL hκ G samples weights φ hortho m j)
    (oversampledAuxProj_comp_extend_valueL_surjective hκ G samples weights hortho m j) tgt ψ

/-- Existence and uniqueness of the localized saddle-point pair `(ψ, μ)` solving `\eqref{eq:var1}`
under `IsSymmetricExchange Q`. -/
theorem existsUnique_localCemSaddlePoint (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j)) :
    ∃! p : MultiContinuumSpace N (G.oversampledBox j m) × oversampledAuxSubmodule G φ m j,
      IsLocalCemSaddlePoint hκ hQ G samples weights L_aux φ m j k p.1 p.2 := by
  simp_rw [isLocalCemSaddlePoint_iff_abstract hd hB hκ hQ G samples hw hortho m j k]
  exact existsUnique_constrained_saddlePoint
    (E := MultiContinuumSpace N (G.oversampledBox j m))
    (Λ := oversampledAuxSubmodule G φ m j)
    (localEnergyForm hκ hQ G samples weights m j)
    (fun x y ↦ sampleGlobalEnergyForm_symm hκ hQ hQ_symm samples weights _ _)
    (isCoercive_localEnergyForm hd hB hκ hQ hQ_symm G samples hw m j)
    (oversampledAuxMassSub hκ G samples weights φ m j)
    (isCoercive_oversampledAuxMassSub hd hB hκ G samples hw φ m j)
    (oversampledAuxProjL hκ G samples weights φ hortho m j)
    (oversampledAuxProj_comp_extend_valueL_surjective hκ G samples weights hortho m j)
    ⟨globalAuxBasisL2 G φ j k, globalAuxBasisL2_mem_oversampled G φ m j k⟩

/-! ### 4. Localized Multiscale Basis, Space $\mathbf{V}_{\mathrm{ms}}$, and Dimension -/

/-- Localized CEM multiscale basis function $\psi_{k,\mathrm{ms}}^{(j)} \in \mathbf{V}_0(K_{j,m})$
defined as the unique solution to `\eqref{eq:min1}`. -/
def localCemBasisFun (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j)) :
    MultiContinuumSpace N (G.oversampledBox j m) :=
  Classical.choose (existsUnique_localCemMinimizer hd hB hκ hQ hQ_symm G samples hw hortho m j k)

/-- Definitional unfolding of `localCemBasisFun`. -/
theorem localCemBasisFun_def (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j)) :
    localCemBasisFun hd hB hκ hQ hQ_symm G samples hw hortho m j k = Classical.choose
      (existsUnique_localCemMinimizer hd hB hκ hQ hQ_symm G samples hw hortho m j k) := by rfl

/-- Minimality characterization of `localCemBasisFun`. -/
theorem localCemBasisFun_isLocalCemMinimizer (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j)) :
    IsLocalCemMinimizer hκ hQ G samples weights L_aux φ m j k
      (localCemBasisFun hd hB hκ hQ hQ_symm G samples hw hortho m j k) :=
  (Classical.choose_spec
    (existsUnique_localCemMinimizer hd hB hκ hQ hQ_symm G samples hw hortho m j k)).1

/-- Saddle-point property of `localCemBasisFun` (`\eqref{eq:var1}`). -/
theorem localCemBasisFun_isLocalCemSaddlePoint (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j)) :
    ∃ μ : oversampledAuxSubmodule G φ m j,
      IsLocalCemSaddlePoint hκ hQ G samples weights L_aux φ m j k
        (localCemBasisFun hd hB hκ hQ hQ_symm G samples hw hortho m j k) μ :=
  (isLocalCemMinimizer_iff_exists_saddlePoint hd hB hκ hQ hQ_symm G samples hw hortho m j k _).mp
    (localCemBasisFun_isLocalCemMinimizer hd hB hκ hQ hQ_symm G samples hw hortho m j k)

/-- Global zero-extension $E_{j,m}\psi_{k,\mathrm{ms}}^{(j)} \in \mathbf{V}$ of the localized
CEM multiscale basis function. -/
def globalCemBasisFun (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j)) :
    MultiContinuumSpace N (FiniteElement.openBox a b) :=
  extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m)
    (localCemBasisFun hd hB hκ hQ hQ_symm G samples hw hortho m j k)

/-- Definitional unfolding of `globalCemBasisFun`. -/
theorem globalCemBasisFun_def (m : ℕ) (j : G.CellIndex) (k : Fin (L_aux j)) :
    globalCemBasisFun hd hB hκ hQ hQ_symm G samples hw hortho m j k =
      extendMultiContinuumByZeroL (G.oversampledBox_le_openBox j m)
        (localCemBasisFun hd hB hκ hQ hQ_symm G samples hw hortho m j k) := by rfl

/-- Projection identity $\pi(\mathrm{val}(\psi_{k,\mathrm{ms}}^{(j)})) = \phi_k^{(j)}$. -/
theorem globalAuxProj_multiContinuumValueL_globalCemBasisFun (m : ℕ) (j : G.CellIndex)
    (k : Fin (L_aux j)) :
    globalAuxProj hκ G samples weights L_aux φ
        (multiContinuumValueL N (FiniteElement.openBox a b)
          (globalCemBasisFun hd hB hκ hQ hQ_symm G samples hw hortho m j k)) =
      globalAuxBasisL2 G φ j k := by
  rw [globalCemBasisFun_def]
  exact (isPhiOrthogonal_iff_globalAuxProj_eq hκ G samples weights hortho j k _).mp
    (localCemBasisFun_isLocalCemMinimizer hd hB hκ hQ hQ_symm G samples hw hortho m j k).1

/-- Multiscale finite element space $\mathbf{V}_{\mathrm{ms}} \le \mathbf{V}$ (`\eqref{vms}`). -/
def multiscaleSubmodule (m : ℕ) :
    Submodule ℝ (MultiContinuumSpace N (FiniteElement.openBox a b)) :=
  Submodule.span ℝ {v | ∃ j k, v = globalCemBasisFun hd hB hκ hQ hQ_symm G samples hw hortho m j k}

/-- Definitional unfolding of `multiscaleSubmodule`. -/
theorem multiscaleSubmodule_def (m : ℕ) :
    multiscaleSubmodule hd hB hκ hQ hQ_symm G samples hw hortho m =
      Submodule.span ℝ {v | ∃ j k, v =
        globalCemBasisFun hd hB hκ hQ hQ_symm G samples hw hortho m j k} := by rfl

private theorem multiscale_set_eq_range (m : ℕ) :
    {v | ∃ j k, v = globalCemBasisFun hd hB hκ hQ hQ_symm G samples hw hortho m j k} =
      Set.range (fun p : (Σ j : G.CellIndex, Fin (L_aux j)) ↦
        globalCemBasisFun hd hB hκ hQ hQ_symm G samples hw hortho m p.1 p.2) := by
  ext v; simp [eq_comm]

/-- Finite-dimensionality of `multiscaleSubmodule`. -/
instance instFiniteDimensionalMultiscaleSubmodule (m : ℕ) :
    FiniteDimensional ℝ (multiscaleSubmodule hd hB hκ hQ hQ_symm G samples hw hortho m) := by
  rw [multiscaleSubmodule_def, multiscale_set_eq_range]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Completeness of `multiscaleSubmodule`. -/
instance instCompleteSpaceMultiscaleSubmodule (m : ℕ) :
    CompleteSpace (multiscaleSubmodule hd hB hκ hQ hQ_symm G samples hw hortho m) :=
  (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe

/-- Linear independence of the localized multiscale basis `{globalCemBasisFun}`. -/
theorem linearIndependent_globalCemBasisFun (m : ℕ) :
    LinearIndependent ℝ (fun p : (Σ j : G.CellIndex, Fin (L_aux j)) ↦
      globalCemBasisFun hd hB hκ hQ hQ_symm G samples hw hortho m p.1 p.2) := by
  let P : MultiContinuumSpace N (FiniteElement.openBox a b) →ₗ[ℝ]
      MultiContinuumL2 N (FiniteElement.openBox a b) :=
    ((globalAuxProj hκ G samples weights L_aux φ).comp
      (multiContinuumValueL N (FiniteElement.openBox a b))).toLinearMap
  have hcomp : P ∘ (fun p : (Σ j : G.CellIndex, Fin (L_aux j)) ↦
      globalCemBasisFun hd hB hκ hQ hQ_symm G samples hw hortho m p.1 p.2) =
      fun p ↦ globalAuxBasisL2 G φ p.1 p.2 :=
    funext fun p ↦ globalAuxProj_multiContinuumValueL_globalCemBasisFun hd hB hκ hQ hQ_symm G
      samples hw hortho m p.1 p.2
  exact LinearIndependent.of_comp P
    (hcomp.symm ▸ linearIndependent_globalAuxBasisL2 hκ G samples weights φ hortho)

/-- Dimension formula $\dim(\mathbf{V}_{\mathrm{ms}}) = \sum_{j=1}^{N_c} L_j$. -/
theorem finrank_multiscaleSubmodule (m : ℕ) :
    Module.finrank ℝ (multiscaleSubmodule hd hB hκ hQ hQ_symm G samples hw hortho m) =
      ∑ j : G.CellIndex, L_aux j := by
  rw [multiscaleSubmodule_def, multiscale_set_eq_range,
    finrank_span_eq_card (linearIndependent_globalCemBasisFun hd hB hκ hQ hQ_symm G samples hw
      hortho m), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun j _ ↦ Fintype.card_fin (L_aux j)

end WithSymmetricExchange

end ExistenceAndEquivalence

/-! ### 5. Asymmetric Exchange Counterexample (`\eqref{eq:min1}` vs `\eqref{eq:var1}`) -/

section AsymmetricCounterexample

private theorem asymm_isConductivity :
    IsConductivityFamily (d := 2) (N := 2) (fun _ _ _ ↦ 10) 10 10 :=
  isConductivityFamily_iff.mpr ⟨by norm_num, fun _ ↦ measurable_const,
    fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩

private theorem asymm_isExchange :
    IsExchangeFamily (d := 2) (N := 2)
      (fun i l _ _ _ ↦ if i = 0 ∧ l = 1 then (1 : ℝ) else 2) 1 2 :=
  isExchangeFamily_iff.mpr ⟨zero_lt_one, fun _ _ ↦ measurable_const,
    fun i l _ _ _ ↦ by split_ifs <;> norm_num⟩

private theorem asymm_not_symmetric :
    ¬ IsSymmetricExchange (d := 2) (N := 2)
      (fun i l _ _ _ ↦ if i = 0 ∧ l = 1 then (1 : ℝ) else 2) := by
  intro hs; have h := isSymmetricExchange_iff.mp hs 0 1 0 0 0; simp at h

private theorem asymm_localEnergy_coercive
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 10 10) (hQ : IsExchangeFamily Q 1 2)
    (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1)) :
    IsCoercive (localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell) := by
  refine ⟨19 / 4, by norm_num, fun p ↦ ?_⟩
  let q := extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) p
  have hslab : ∀ x ∈ (FiniteElement.openBox (0 : Fin 2 → ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2))),
      x 0 ∈ Icc (0 : ℝ) 1 := fun x hx ↦ by
    have h := (FiniteElement.mem_openBox_iff.mp hx) 0; exact ⟨h.1.le, h.2.le⟩
  have hpoinc := norm_multiContinuumValueL_sq_le_of_subset_slab zero_le_one hslab q
  rw [sub_zero, one_pow, one_mul] at hpoinc
  have hnorm := norm_multiContinuumSpace_sq q
  have hgard := coupledRichardsForm_garding hκ hQ (by decide : 1 ≤ 2)
    (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) (samples 0) q
  rw [show (((2 : ℕ) : ℝ) - 1) * (2 - 1) / 2 = 1 / 2 by norm_num] at hgard
  have hnorm_q : ‖q‖ = ‖p‖ := norm_extendMultiContinuumByZeroL _ p
  have hval : localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell p p =
      coupledRichardsForm hκ hQ (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) (samples 0) q q := by
    let F : Fin 1 → ℝ := fun s ↦ steadySampleWeight s *
      coupledRichardsForm hκ hQ (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) (samples s) q q
    have hsum : ∑ s : Fin 1, F s = F 0 := Fin.sum_univ_one F
    have h0 : F 0 = coupledRichardsForm hκ hQ (FiniteElement.openBox (0 : Fin 2 → ℝ) 1)
        (samples 0) q q :=
      (congrArg (· * _) (steadySampleWeight_apply 0)).trans (one_mul _)
    exact (sampleGlobalEnergyForm_apply hκ hQ samples steadySampleWeight q q).trans
      (hsum.trans h0)
  have hsq : (19 / 4 : ℝ) * ‖p‖ * ‖p‖ = (19 / 4 : ℝ) * ‖q‖ ^ 2 := by rw [hnorm_q]; ring
  linarith [hpoinc, hnorm, hgard, hval, hsq]

private theorem asymm_mass_eq_zero_of_val0_zero
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {κ_min κ_max : ℝ}
    (hκ : IsConductivityFamily κ κ_min κ_max)
    (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    {φ : ∀ j : G.CellIndex, Fin 1 → LocalContinuumSpace 2 (G.cellBox j)}
    (hφ1 : ∀ j, φ j 0 1 = 0)
    {v : MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1)}
    (hv0 : multiContinuumValueL 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) v 0 = 0)
    (w : G.CellIndex) :
    sampleGlobalMassForm hκ G samples steadySampleWeight
      (multiContinuumValueL 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) v)
      (globalAuxBasisL2 G φ w 0) = 0 := by
  rw [sampleGlobalMassForm_apply, Fin.sum_univ_one, steadySampleWeight_apply, one_mul,
    globalCoupledWeightL2Form_apply, Fin.sum_univ_two]
  have hφ1' : globalAuxBasisL2 G φ w 0 1 = 0 := by
    rw [globalAuxBasisL2_def, extendMultiContinuumL2ByZeroL_apply, localMultiContinuumValueL_apply,
      hφ1 w, show TauCeti.W1p.value (0 : TauCeti.W1p volume (G.cellBox w) 2) = 0 from by
        rw [← TauCeti.W1p.valueL_apply, map_zero], map_zero]
  have hcoe0 : (TauCeti.W1p.value ((v 0 : RichardsSpace (FiniteElement.openBox (0 : Fin 2 → ℝ) 1)) :
        TauCeti.W1p volume (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (FiniteElement.openBox (0 : Fin 2 → ℝ) 1)] 0 := by
    rw [← multiContinuumValueL_apply v 0, hv0]; exact Lp.coeFn_zero ℝ 2 _
  have hcoe1 : ((globalAuxBasisL2 G φ w 0 1 : Lp ℝ 2 (volume.restrict
      (FiniteElement.openBox (0 : Fin 2 → ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2))))) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (FiniteElement.openBox (0 : Fin 2 → ℝ) 1)] 0 := by
    rw [hφ1']; exact Lp.coeFn_zero ℝ 2 _
  have hint0 : ∫ x in FiniteElement.openBox (0 : Fin 2 → ℝ) 1,
      tildeConductivity κ G 0 x (TauCeti.W1p.value (samples 0 0).1 x) *
        (multiContinuumValueL 2 _ v 0 x) * (globalAuxBasisL2 G φ w 0 0 x) = 0 :=
    integral_eq_zero_of_ae (hcoe0.mono fun x hx ↦ by
      dsimp only; rw [multiContinuumValueL_apply, hx, Pi.zero_apply, mul_zero, zero_mul])
  have hint1 : ∫ x in FiniteElement.openBox (0 : Fin 2 → ℝ) 1,
      tildeConductivity κ G 1 x (TauCeti.W1p.value (samples 0 1).1 x) *
        (multiContinuumValueL 2 _ v 1 x) * (globalAuxBasisL2 G φ w 0 1 x) = 0 :=
    integral_eq_zero_of_ae (hcoe1.mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.zero_apply, mul_zero])
  rw [hint0, hint1, add_zero]

private lemma asymm_bilin_smul_self {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] X →L[ℝ] ℝ) (c : ℝ) (x : X) :
    B (c • x) (c • x) = c * (c * B x x) := by
  rw [B.map_smul₂ c x (c • x), smul_eq_mul, map_smul, smul_eq_mul]

private lemma inv_sqrt_mul_self_eq_one {r : ℝ} (hr : 0 < r) :
    (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * r) = 1 := by
  calc (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * r)
      = (Real.sqrt r * Real.sqrt r)⁻¹ * r := by rw [mul_inv, mul_assoc]
    _ = r⁻¹ * r := by rw [Real.mul_self_sqrt hr.le]
    _ = 1 := inv_mul_cancel₀ hr.ne'

private def asymm_u0 (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1) (j : G.CellIndex) :
    LocalContinuumSpace 2 (G.cellBox j) :=
  let w0 := (TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := G.cellBox j) (p := 2)
    (G.cellBox_nonempty j)).choose
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then w0.1 else 0

private theorem asymm_u0_one (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1) (j : G.CellIndex) :
    asymm_u0 G j 1 = 0 := by simp [asymm_u0]

private theorem asymm_u0_ne_zero (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1) (j : G.CellIndex) :
    localMultiContinuumValueL (asymm_u0 G j) ≠ 0 := fun h0 ↦
  (TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := G.cellBox j) (p := 2)
    (G.cellBox_nonempty j)).choose_spec (by simpa [asymm_u0] using congrArg (fun v ↦ v 0) h0)

private theorem asymm_u0_mass_pos (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hκ : IsConductivityFamily κ 10 10)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (j : G.CellIndex) :
    0 < sampleLocalMassH1Form hκ G j samples steadySampleWeight
      (asymm_u0 G j) (asymm_u0 G j) := by
  obtain ⟨cR, hcR_pos, hcR⟩ :=
    isCoercive_sampleLocalMassForm (by decide : 0 < 2) Nat.one_pos hκ G j samples
      steadySampleWeight_pos
  have hnorm_pos : 0 < ‖localMultiContinuumValueL (asymm_u0 G j)‖ :=
    norm_pos_iff.mpr (asymm_u0_ne_zero G j)
  have hle := hcR (localMultiContinuumValueL (asymm_u0 G j))
  have heq : sampleLocalMassForm hκ G j samples steadySampleWeight
      (localMultiContinuumValueL (asymm_u0 G j)) (localMultiContinuumValueL (asymm_u0 G j)) =
      sampleLocalMassH1Form hκ G j samples steadySampleWeight (asymm_u0 G j) (asymm_u0 G j) := by
    simp only [sampleLocalMassH1Form_apply, sampleLocalMassForm_apply,
      localCoupledWeightForm_apply, localCoupledWeightL2Form_apply,
      localSpectralWeightForm_apply, localMultiContinuumValueL_apply]
  nlinarith [mul_pos (mul_pos hcR_pos hnorm_pos) hnorm_pos]

private def asymm_phi (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hκ : IsConductivityFamily κ 10 10)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (j : G.CellIndex) (_ : Fin 1) : LocalContinuumSpace 2 (G.cellBox j) :=
  (Real.sqrt (sampleLocalMassH1Form hκ G j samples steadySampleWeight
    (asymm_u0 G j) (asymm_u0 G j)))⁻¹ • asymm_u0 G j

private theorem asymm_phi_one (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hκ : IsConductivityFamily κ 10 10)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (j : G.CellIndex) : asymm_phi G hκ samples j 0 1 = 0 := by
  simp [asymm_phi, asymm_u0_one]

private theorem asymm_phi_ortho (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hκ : IsConductivityFamily κ 10 10)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (j : G.CellIndex) (k l : Fin 1) :
    sampleLocalMassH1Form hκ G j samples steadySampleWeight
      (asymm_phi G hκ samples j k) (asymm_phi G hκ samples j l) = if k = l then 1 else 0 := by
  have hk : k = 0 := Subsingleton.elim k 0
  have hl : l = 0 := Subsingleton.elim l 0
  have h00 : sampleLocalMassH1Form hκ G j samples steadySampleWeight
      (asymm_phi G hκ samples j 0) (asymm_phi G hκ samples j 0) = 1 :=
    (asymm_bilin_smul_self (sampleLocalMassH1Form hκ G j samples steadySampleWeight) _
      (asymm_u0 G j)).trans (inv_sqrt_mul_self_eq_one (asymm_u0_mass_pos G hκ samples j))
  have hite : (1 : ℝ) = if k = l then 1 else 0 :=
    (ite_eq_left_iff.mpr fun h ↦ absurd (hk.trans hl.symm) h).symm
  exact ((congrArg₂ (fun a b ↦ sampleLocalMassH1Form hκ G j samples steadySampleWeight a b)
    (congrArg (asymm_phi G hκ samples j) hk)
    (congrArg (asymm_phi G hκ samples j) hl)).trans h00).trans hite

private def asymm_S (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hκ : IsConductivityFamily κ 10 10)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (j : G.CellIndex) : Submodule ℝ (LocalContinuumSpace 2 (G.cellBox j)) :=
  Submodule.span ℝ {asymm_phi G hκ samples j 0}

private instance asymm_S_finiteDim (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hκ : IsConductivityFamily κ 10 10)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (j : G.CellIndex) : FiniteDimensional ℝ (asymm_S G hκ samples j) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)

private def asymm_eigval (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 10 10) (hQ : IsExchangeFamily Q 1 2)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (j : G.CellIndex) (_ : Fin 1) : ℝ :=
  sampleLocalEnergyForm hκ hQ G j samples steadySampleWeight
    (asymm_phi G hκ samples j 0) (asymm_phi G hκ samples j 0)

private theorem asymm_exists_orthonormalBasis
    (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 10 10) (hQ : IsExchangeFamily Q 1 2)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1)) :
    ∃ (S : ∀ j : G.CellIndex, Submodule ℝ (LocalContinuumSpace 2 (G.cellBox j)))
      (_ : ∀ j, FiniteDimensional ℝ (S j))
      (eigval : G.CellIndex → Fin 1 → ℝ)
      (φ : ∀ j : G.CellIndex, Fin 1 → LocalContinuumSpace 2 (G.cellBox j)),
      (∀ j, φ j 0 1 = 0) ∧
      (∀ j k l, sampleLocalMassH1Form hκ G j samples steadySampleWeight (φ j k) (φ j l) =
        if k = l then 1 else 0) ∧
      IsOrthonormalLocalBasis hκ hQ G samples steadySampleWeight S (fun _ ↦ 1) eigval φ := by
  refine ⟨asymm_S G hκ samples, fun j ↦ asymm_S_finiteDim G hκ samples j,
    asymm_eigval G hκ hQ samples, asymm_phi G hκ samples, asymm_phi_one G hκ samples,
    asymm_phi_ortho G hκ samples, ?_⟩
  refine (isOrthonormalLocalBasis_iff hκ hQ G samples steadySampleWeight (asymm_S G hκ samples)
    (fun _ ↦ 1) (asymm_eigval G hκ hQ samples) (asymm_phi G hκ samples)).mpr
    ⟨asymm_phi_ortho G hκ samples, fun j k ↦ ?_⟩
  have hk : k = 0 := Subsingleton.elim k 0
  rw [hk]
  have h11 : sampleLocalMassH1Form hκ G j samples steadySampleWeight
      (asymm_phi G hκ samples j 0) (asymm_phi G hκ samples j 0) = 1 := by
    simpa using asymm_phi_ortho G hκ samples j 0 0
  refine (isLocalSpectralEigenpair_iff hκ hQ G j samples steadySampleWeight
    (asymm_S G hκ samples j) _ _).mpr ⟨Submodule.subset_span rfl, h11, fun v hv ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp only [asymm_eigval, map_smul, smul_eq_mul, h11, mul_one]; rw [mul_comm]

private theorem asymm_existsUnique_localCemMinimizer
    (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 10 10) (hQ : IsExchangeFamily Q 1 2)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (φ : ∀ j : G.CellIndex, Fin 1 → LocalContinuumSpace 2 (G.cellBox j))
    (hortho : ∀ j k l, sampleLocalMassH1Form hκ G j samples steadySampleWeight (φ j k) (φ j l) =
      if k = l then 1 else 0) :
    ∃! ψ_min : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0),
      IsLocalCemMinimizer hκ hQ G samples steadySampleWeight (fun _ ↦ 1) φ 0
        G.originCell 0 ψ_min := by
  let A := localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell
  let T := oversampledAuxProjL hκ G samples steadySampleWeight φ hortho 0 G.originCell
  let tgt : oversampledAuxSubmodule G φ 0 G.originCell :=
    ⟨globalAuxBasisL2 G φ G.originCell 0, globalAuxBasisL2_mem_oversampled G φ 0 G.originCell 0⟩
  have hT_iff (w) : T w = tgt ↔ IsPhiOrthogonal hκ G samples steadySampleWeight (fun _ ↦ 1) φ
      G.originCell 0 (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) w) :=
    oversampledAuxProjL_eq_target_iff (by decide) Nat.one_pos hκ G samples steadySampleWeight_pos
      φ hortho 0 G.originCell 0 w
  have hmin_iff (w) : IsLocalCemMinimizer hκ hQ G samples steadySampleWeight (fun _ ↦ 1) φ 0
      G.originCell 0 w ↔ T w = tgt ∧ ∀ u, T u = tgt → symBilin A w w ≤ symBilin A u u := by
    rw [isLocalCemMinimizer_iff hκ hQ G samples steadySampleWeight (fun _ ↦ 1) φ 0 G.originCell 0 w]
    refine and_congr (hT_iff w).symm (forall_congr' fun u ↦ imp_congr (hT_iff u).symm ?_)
    exact ⟨fun h ↦ by simp only [symBilin_self]; exact h,
      fun h ↦ by simp only [symBilin_self] at h; exact h⟩
  simp_rw [hmin_iff]
  exact existsUnique_constrained_min
    (E := MultiContinuumSpace 2 (G.oversampledBox G.originCell 0))
    (Λ := oversampledAuxSubmodule G φ 0 G.originCell)
    (symBilin A) (symBilin_symm A)
    (isCoercive_symBilin (asymm_localEnergy_coercive hκ hQ G samples)) T
    (oversampledAuxProj_comp_extend_valueL_surjective hκ G samples steadySampleWeight hortho 0
      G.originCell) tgt

private theorem asymm_hz_val_zero
    (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 10 10)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (φ : ∀ j : G.CellIndex, Fin 1 → LocalContinuumSpace 2 (G.cellBox j))
    (hφ1 : ∀ j, φ j 0 1 = 0)
    (z : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0)) (hz0 : z 0 = 0) :
    ∀ ν ∈ oversampledAuxSubmodule G φ 0 G.originCell,
      sampleGlobalMassForm hκ G samples steadySampleWeight (multiContinuumValueL 2
        (FiniteElement.openBox (0 : Fin 2 → ℝ) 1)
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) z)) ν = 0 := by
  intro ν hν
  obtain ⟨c, rfl⟩ := (mem_oversampledAuxSubmodule_iff G φ 0 G.originCell).mp hν
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun k' _ ↦ mul_eq_zero_of_right _ ?_
  have hk' : k' = 0 := Subsingleton.elim k' 0
  rw [hk']
  refine asymm_mass_eq_zero_of_val0_zero hκ G samples hφ1 ?_ w
  rw [multiContinuumValueL_apply_eq_valueL, extendMultiContinuumByZeroL_apply, hz0]
  exact (congrArg TauCeti.W1p0.valueL (map_zero _)).trans (map_zero _)

private lemma localEnergyForm_steady_sub_flip
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 10 10) (hQ : IsExchangeFamily Q 1 2)
    (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (x y : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0)) :
    localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell x y -
      localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell y x =
      coupledRichardsForm hκ hQ (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) (samples 0)
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) x)
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) y) -
        coupledRichardsForm hκ hQ (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) (samples 0)
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) y)
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) x) := by
  simp only [localEnergyForm_apply, sampleGlobalEnergyForm_apply, Fin.sum_univ_one,
    steadySampleWeight_apply, one_mul]

private theorem asymm_oversampledAuxProjL_z_zero
    (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 10 10)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (φ : ∀ j : G.CellIndex, Fin 1 → LocalContinuumSpace 2 (G.cellBox j))
    (hφ1 : ∀ j, φ j 0 1 = 0)
    (hortho : ∀ j k l, sampleLocalMassH1Form hκ G j samples steadySampleWeight (φ j k) (φ j l) =
      if k = l then 1 else 0)
    (z : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0)) (hz0 : z 0 = 0) :
    oversampledAuxProjL hκ G samples steadySampleWeight φ hortho 0 G.originCell z = 0 := by
  refine Subtype.ext ((oversampledAuxProj_apply hκ G samples steadySampleWeight (fun _ ↦ 1) φ 0
    G.originCell _).trans (Finset.sum_eq_zero fun w hw ↦ ?_))
  have hloc : localAuxProj hκ G samples steadySampleWeight (fun _ ↦ 1) φ w
      (restrictMultiContinuumL2L (G.cellBox_le_openBox w) (multiContinuumValueL 2 _
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) z))) = 0 := by
    rw [localAuxProj_apply, Fin.sum_univ_one]
    have hs := asymm_hz_val_zero G hκ samples φ hφ1 z hz0 (globalAuxBasisL2 G φ w 0)
      (by rw [oversampledAuxSubmodule_def]; exact Submodule.subset_span ⟨w, hw, 0, rfl⟩)
    rw [globalAuxBasisL2_def, sampleGlobalMassForm_extendMultiContinuumL2ByZeroL_right] at hs
    rw [hs, zero_div, zero_smul]
  have hloc' : localAuxProj hκ G samples steadySampleWeight (fun _ ↦ 1) φ w
      (restrictMultiContinuumL2L (G.cellBox_le_openBox w)
        (((multiContinuumValueL 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1)).comp
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0))) z)) = 0 :=
    hloc
  exact (congrArg (extendMultiContinuumL2ByZeroL (G.cellBox_le_openBox w)) hloc').trans (map_zero _)

private theorem asymm_flip_eq_zero
    (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 10 10) (hQ : IsExchangeFamily Q 1 2)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (φ : ∀ j : G.CellIndex, Fin 1 → LocalContinuumSpace 2 (G.cellBox j))
    (hφ1 : ∀ j, φ j 0 1 = 0)
    (hortho : ∀ j k l, sampleLocalMassH1Form hκ G j samples steadySampleWeight (φ j k) (φ j l) =
      if k = l then 1 else 0)
    (ψ_min : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0))
    (hsym_ker : ∀ z : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0),
      oversampledAuxProjL hκ G samples steadySampleWeight φ hortho 0 G.originCell z = 0 →
      symBilin (localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell) ψ_min z = 0)
    (μ : oversampledAuxSubmodule G φ 0 G.originCell)
    (hsp1 : ∀ v : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0),
      sampleGlobalEnergyForm hκ hQ samples steadySampleWeight
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) ψ_min)
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) v) +
        sampleGlobalMassForm hκ G samples steadySampleWeight (multiContinuumValueL 2
          (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) (extendMultiContinuumByZeroL
            (G.oversampledBox_le_openBox G.originCell 0) v)) μ.1 = 0)
    (z : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0)) (hz0 : z 0 = 0) :
    coupledRichardsForm hκ hQ (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) (samples 0)
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) ψ_min)
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) z) -
      coupledRichardsForm hκ hQ (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) (samples 0)
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) z)
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) ψ_min) = 0 := by
  have hTz : oversampledAuxProjL hκ G samples steadySampleWeight φ hortho 0 G.originCell z = 0 :=
    asymm_oversampledAuxProjL_z_zero G hκ samples φ hφ1 hortho z hz0
  have hmass0 : sampleGlobalMassForm hκ G samples steadySampleWeight (multiContinuumValueL 2
      (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) (extendMultiContinuumByZeroL
        (G.oversampledBox_le_openBox G.originCell 0) z)) μ.1 = 0 :=
    asymm_hz_val_zero G hκ samples φ hφ1 z hz0 μ.1 μ.2
  have hA1 : localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell ψ_min z = 0 :=
    (localEnergyForm_apply hκ hQ G samples steadySampleWeight 0 G.originCell ψ_min z).trans
      ((add_zero _).symm.trans ((congrArg (_ + ·) hmass0.symm).trans (hsp1 z)))
  have hA2 : localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell z ψ_min = 0 := by
    have hs := (symBilin_apply (localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell)
      ψ_min z).symm.trans (hsym_ker z hTz)
    have hs' := (congrArg (fun r ↦ (1 / 2 : ℝ) * (r +
      localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell z ψ_min)) hA1.symm).trans hs
    rw [zero_add, mul_eq_zero] at hs'
    exact hs'.resolve_left (by norm_num)
  have hsub0 : localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell ψ_min z -
      localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell z ψ_min = 0 := by
    rw [hA1, hA2, sub_self]
  exact (localEnergyForm_steady_sub_flip hκ hQ G samples ψ_min z).symm.trans hsub0

private lemma asymm_inner_of_flip_zero
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 10 10) (hQ : IsExchangeFamily Q 1 2)
    (hQ01 : ∀ x s₁ s₂, Q 0 1 x s₁ s₂ = 1) (hQ10 : ∀ x s₁ s₂, Q 1 0 x s₁ s₂ = 2)
    (u p z : MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (hz0 : z 0 = 0)
    (hflip : coupledRichardsForm hκ hQ (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) u p z -
      coupledRichardsForm hκ hQ (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) u z p = 0) :
    ⟪TauCeti.W1p.value (p 0).1, TauCeti.W1p.value (z 1).1⟫_ℝ = 0 := by
  have hform := coupledRichardsForm_sub_flip_fin_two hκ hQ
    (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) u p z
  have hval_z0 : TauCeti.W1p.value (z 0).1 = 0 := by
    rw [hz0, Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
  have hval_z0_ae : (TauCeti.W1p.value (z 0).1 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (FiniteElement.openBox (0 : Fin 2 → ℝ) 1)] 0 := by
    rw [hval_z0]; exact Lp.coeFn_zero ℝ 2 _
  have hint_eq : (∫ x in FiniteElement.openBox (0 : Fin 2 → ℝ) 1,
      (Q 0 1 x (TauCeti.W1p.value (u 0).1 x) (TauCeti.W1p.value (u 1).1 x) -
        Q 1 0 x (TauCeti.W1p.value (u 1).1 x) (TauCeti.W1p.value (u 0).1 x)) *
      (TauCeti.W1p.value (p 0).1 x * TauCeti.W1p.value (z 1).1 x -
        TauCeti.W1p.value (p 1).1 x * TauCeti.W1p.value (z 0).1 x)) =
      -(∫ x in FiniteElement.openBox (0 : Fin 2 → ℝ) 1,
        TauCeti.W1p.value (p 0).1 x * TauCeti.W1p.value (z 1).1 x) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hval_z0_ae] with x hx
    rw [hQ01, hQ10, hx, Pi.zero_apply]
    ring
  have hneg0 : ∫ x in FiniteElement.openBox (0 : Fin 2 → ℝ) 1,
      TauCeti.W1p.value (p 0).1 x * TauCeti.W1p.value (z 1).1 x = 0 :=
    neg_eq_zero.mp (hint_eq.symm.trans (hform.symm.trans hflip))
  rw [L2.inner_def]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).trans hneg0

private theorem asymm_inner_zero
    (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 10 10) (hQ : IsExchangeFamily Q 1 2)
    (hQ01 : ∀ x s₁ s₂, Q 0 1 x s₁ s₂ = 1) (hQ10 : ∀ x s₁ s₂, Q 1 0 x s₁ s₂ = 2)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (φ : ∀ j : G.CellIndex, Fin 1 → LocalContinuumSpace 2 (G.cellBox j))
    (hφ1 : ∀ j, φ j 0 1 = 0)
    (hortho : ∀ j k l, sampleLocalMassH1Form hκ G j samples steadySampleWeight (φ j k) (φ j l) =
      if k = l then 1 else 0)
    (ψ_min : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0))
    (hsym_ker : ∀ z : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0),
      oversampledAuxProjL hκ G samples steadySampleWeight φ hortho 0 G.originCell z = 0 →
      symBilin (localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell) ψ_min z = 0)
    (μ : oversampledAuxSubmodule G φ 0 G.originCell)
    (hsp1 : ∀ v : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0),
      sampleGlobalEnergyForm hκ hQ samples steadySampleWeight
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) ψ_min)
          (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) v) +
        sampleGlobalMassForm hκ G samples steadySampleWeight (multiContinuumValueL 2
          (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) (extendMultiContinuumByZeroL
            (G.oversampledBox_le_openBox G.originCell 0) v)) μ.1 = 0)
    (z₁ : RichardsSpace (G.oversampledBox G.originCell 0)) :
    ⟪TauCeti.W1p.value (ψ_min 0).1, TauCeti.W1p0.valueL z₁⟫_ℝ = 0 := by
  let hle := G.oversampledBox_le_openBox G.originCell 0
  obtain ⟨z, hz0, hz1⟩ : ∃ z : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0),
      z 0 = 0 ∧ z 1 = z₁ :=
    ⟨WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else z₁, by simp, by simp⟩
  have hflip := asymm_flip_eq_zero G hκ hQ samples φ hφ1 hortho ψ_min hsym_ker μ hsp1 z hz0
  have hz0_ext : extendMultiContinuumByZeroL hle z 0 = 0 :=
    (extendMultiContinuumByZeroL_apply hle z 0).trans
      ((congrArg (TauCeti.W1p0.extendByZeroL _) hz0).trans (map_zero _))
  have hinter_eq := asymm_inner_of_flip_zero hκ hQ hQ01 hQ10 (samples 0)
    (extendMultiContinuumByZeroL hle ψ_min) (extendMultiContinuumByZeroL hle z) hz0_ext hflip
  let E := TauCeti.extendByZeroLpₗᵢ (F := ℝ) ℝ (p := (2 : ℝ≥0∞))
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (G.oversampledBox G.originCell 0).isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hle)
  have h1 : TauCeti.W1p.value (extendMultiContinuumByZeroL hle ψ_min 0).1 =
      E (TauCeti.W1p.value (ψ_min 0).1) := by
    rw [extendMultiContinuumByZeroL_apply]; exact TauCeti.W1p0.value_extendByZeroL hle (ψ_min 0)
  have h2 : TauCeti.W1p.value (extendMultiContinuumByZeroL hle z 1).1 =
      E (TauCeti.W1p.value z₁.1) := by
    rw [extendMultiContinuumByZeroL_apply, hz1]; exact TauCeti.W1p0.value_extendByZeroL hle z₁
  calc ⟪TauCeti.W1p.value (ψ_min 0).1, TauCeti.W1p0.valueL z₁⟫_ℝ
      = ⟪TauCeti.W1p.value (ψ_min 0).1, TauCeti.W1p.value z₁.1⟫_ℝ := by
        rw [TauCeti.W1p0.valueL_apply]
    _ = ⟪E (TauCeti.W1p.value (ψ_min 0).1), E (TauCeti.W1p.value z₁.1)⟫_ℝ :=
        (LinearIsometry.inner_map_map E _ _).symm
    _ = ⟪TauCeti.W1p.value (extendMultiContinuumByZeroL hle ψ_min 0).1,
          TauCeti.W1p.value (extendMultiContinuumByZeroL hle z 1).1⟫_ℝ :=
        congrArg₂ (⟪·, ·⟫_ℝ) h1.symm h2.symm
    _ = 0 := hinter_eq

private theorem asymm_no_localCemSaddlePoint
    (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    {κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hκ : IsConductivityFamily κ 10 10) (hQ : IsExchangeFamily Q 1 2)
    (hQ01 : ∀ x s₁ s₂, Q 0 1 x s₁ s₂ = 1) (hQ10 : ∀ x s₁ s₂, Q 1 0 x s₁ s₂ = 2)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
    (φ : ∀ j : G.CellIndex, Fin 1 → LocalContinuumSpace 2 (G.cellBox j))
    (hφ1 : ∀ j, φ j 0 1 = 0)
    (hortho : ∀ j k l, sampleLocalMassH1Form hκ G j samples steadySampleWeight (φ j k) (φ j l) =
      if k = l then 1 else 0)
    (ψ_min : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0))
    (hmin : IsLocalCemMinimizer hκ hQ G samples steadySampleWeight (fun _ ↦ 1) φ 0
      G.originCell 0 ψ_min) :
    ¬ ∃ μ : oversampledAuxSubmodule G φ 0 G.originCell,
      IsLocalCemSaddlePoint hκ hQ G samples steadySampleWeight (fun _ ↦ 1) φ 0
        G.originCell 0 ψ_min μ := by
  rintro ⟨μ, hsp⟩
  let A := localEnergyForm hκ hQ G samples steadySampleWeight 0 G.originCell
  let T := oversampledAuxProjL hκ G samples steadySampleWeight φ hortho 0 G.originCell
  let tgt : oversampledAuxSubmodule G φ 0 G.originCell :=
    ⟨globalAuxBasisL2 G φ G.originCell 0, globalAuxBasisL2_mem_oversampled G φ 0 G.originCell 0⟩
  have hT_iff (w) : T w = tgt ↔ IsPhiOrthogonal hκ G samples steadySampleWeight (fun _ ↦ 1) φ
      G.originCell 0 (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) w) :=
    oversampledAuxProjL_eq_target_iff (by decide) Nat.one_pos hκ G samples steadySampleWeight_pos
      φ hortho 0 G.originCell 0 w
  have hsym_ker : ∀ z, T z = 0 → symBilin A ψ_min z = 0 :=
    (is_constrained_min_iff_ker_ortho (symBilin A) (symBilin_symm A)
      (isCoercive_symBilin (asymm_localEnergy_coercive hκ hQ G samples)).apply_self_nonneg T
      ((hT_iff ψ_min).mpr hmin.1)).mp fun w hw' ↦ by
      have hw := hmin.2 w ((hT_iff w).mp hw')
      simp only [symBilin_self]; exact hw
  have hψ0_zero : TauCeti.W1p.value (ψ_min 0).1 = 0 := by
    let u := TauCeti.W1p.value (ψ_min 0).1
    have hclosed : IsClosed {w : Lp ℝ 2 (volume.restrict
        (G.oversampledBox G.originCell 0 : Set (EuclideanSpace ℝ (Fin 2)))) | ⟪u, w⟫_ℝ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hsub : Set.range (TauCeti.W1p0.valueL (mu := volume)
        (Omega := G.oversampledBox G.originCell 0) (p := 2)) ⊆ {w | ⟪u, w⟫_ℝ = 0} := by
      rintro _ ⟨z₁, rfl⟩
      exact asymm_inner_zero G hκ hQ hQ01 hQ10 samples φ hφ1 hortho ψ_min hsym_ker μ hsp.1 z₁
    exact inner_self_eq_zero.mp (((TauCeti.W1p0.denseRange_valueL_two (mu := volume)
      (Omega := G.oversampledBox G.originCell 0)).closure_range ▸
      hclosed.closure_subset_iff.mpr hsub) (Set.mem_univ u))
  have hzero_R := asymm_mass_eq_zero_of_val0_zero hκ G samples hφ1 (v :=
    extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) ψ_min) (by
    rw [multiContinuumValueL_apply, extendMultiContinuumByZeroL_apply,
      TauCeti.W1p0.value_extendByZeroL, hψ0_zero]
    exact map_zero _) G.originCell
  have hone_R : sampleGlobalMassForm hκ G samples steadySampleWeight
      (multiContinuumValueL 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1)
        (extendMultiContinuumByZeroL (G.oversampledBox_le_openBox G.originCell 0) ψ_min))
      (globalAuxBasisL2 G φ G.originCell 0) = 1 := by
    simpa only [↓reduceIte] using
      (isPhiOrthogonal_iff hκ G samples steadySampleWeight (fun _ ↦ 1) φ G.originCell 0
        _).mp hmin.1 G.originCell 0
  exact one_ne_zero (hone_R.symm.trans hzero_R)

private theorem exists_counterexample_cem_min_ne_var_of_grid
    (G : CartesianBoxGrid 2 (0 : Fin 2 → ℝ) 1)
    (κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (hκ : IsConductivityFamily κ 10 10) (hQ : IsExchangeFamily Q 1 2)
    (hQ_ns : ¬ IsSymmetricExchange Q)
    (hQ01 : ∀ x s₁ s₂, Q 0 1 x s₁ s₂ = 1) (hQ10 : ∀ x s₁ s₂, Q 1 0 x s₁ s₂ = 2)
    (samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1)) :
    ∃ (hκ' : IsConductivityFamily κ 10 10) (hQ' : IsExchangeFamily Q 1 2)
      (S : ∀ j : G.CellIndex, Submodule ℝ (LocalContinuumSpace 2 (G.cellBox j)))
      (_ : ∀ j, FiniteDimensional ℝ (S j))
      (eigval : G.CellIndex → Fin 1 → ℝ)
      (φ : ∀ j : G.CellIndex, Fin 1 → LocalContinuumSpace 2 (G.cellBox j)),
      ¬ IsSymmetricExchange Q ∧
      IsOrthonormalLocalBasis hκ' hQ' G samples steadySampleWeight S (fun _ ↦ 1) eigval φ ∧
      (∃! ψ_min : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0),
        IsLocalCemMinimizer hκ' hQ' G samples steadySampleWeight (fun _ ↦ 1) φ 0
          G.originCell 0 ψ_min) ∧
      ∀ ψ_min : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0),
        IsLocalCemMinimizer hκ' hQ' G samples steadySampleWeight (fun _ ↦ 1) φ 0
          G.originCell 0 ψ_min →
        ¬ ∃ μ : oversampledAuxSubmodule G φ 0 G.originCell,
          IsLocalCemSaddlePoint hκ' hQ' G samples steadySampleWeight (fun _ ↦ 1) φ 0
            G.originCell 0 ψ_min μ := by
  obtain ⟨S, hfin, eigval, φ, hφ1, hortho, hbasis⟩ :=
    asymm_exists_orthonormalBasis G hκ hQ samples
  exact ⟨hκ, hQ, S, hfin, eigval, φ, hQ_ns, hbasis,
    asymm_existsUnique_localCemMinimizer G hκ hQ samples φ hortho,
    fun ψ_min hmin ↦ asymm_no_localCemSaddlePoint G hκ hQ hQ01 hQ10 samples φ hφ1 hortho
      ψ_min hmin⟩

/-- Genuine-carrier counterexample showing that without reciprocal exchange symmetry
`IsSymmetricExchange Q`, the localized minimization problem `\eqref{eq:min1}` still admits a unique
minimizer $\psi_{\min}$, yet no Lagrange multiplier $\mu$ exists solving the saddle-point equations
`\eqref{eq:var1}` (witnessing missing symmetry in `Papers/arxiv_2205_11294/README.md`,
`## Formalization Notes`). -/
theorem exists_counterexample_cem_min_ne_var_of_asymmetric :
    let hab : ∀ r : Fin 2, (0 : Fin 2 → ℝ) r < (1 : Fin 2 → ℝ) r := fun _ ↦ zero_lt_one
    let G := uniformCartesianBoxGrid hab (fun _ : Fin 2 ↦ 1) (fun _ ↦ Nat.one_pos)
    let κ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ _ ↦ 10
    let Q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ :=
      fun i l _ _ _ ↦ if i = 0 ∧ l = 1 then 1 else 2
    let samples : Fin 1 → MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) :=
      fun _ ↦ 0
    ∃ (hκ : IsConductivityFamily κ 10 10) (hQ : IsExchangeFamily Q 1 2)
      (S : ∀ j : G.CellIndex, Submodule ℝ (LocalContinuumSpace 2 (G.cellBox j)))
      (_ : ∀ j, FiniteDimensional ℝ (S j))
      (eigval : G.CellIndex → Fin 1 → ℝ)
      (φ : ∀ j : G.CellIndex, Fin 1 → LocalContinuumSpace 2 (G.cellBox j)),
      ¬ IsSymmetricExchange Q ∧
      IsOrthonormalLocalBasis hκ hQ G samples steadySampleWeight S (fun _ ↦ 1) eigval φ ∧
      (∃! ψ_min : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0),
        IsLocalCemMinimizer hκ hQ G samples steadySampleWeight (fun _ ↦ 1) φ 0
          G.originCell 0 ψ_min) ∧
      ∀ ψ_min : MultiContinuumSpace 2 (G.oversampledBox G.originCell 0),
        IsLocalCemMinimizer hκ hQ G samples steadySampleWeight (fun _ ↦ 1) φ 0
          G.originCell 0 ψ_min →
        ¬ ∃ μ : oversampledAuxSubmodule G φ 0 G.originCell,
          IsLocalCemSaddlePoint hκ hQ G samples steadySampleWeight (fun _ ↦ 1) φ 0
            G.originCell 0 ψ_min μ := by
  intro hab G κ Q samples
  exact exists_counterexample_cem_min_ne_var_of_grid G κ Q asymm_isConductivity asymm_isExchange
    asymm_not_symmetric (fun _ _ _ ↦ by simp [Q]) (fun _ _ _ ↦ by simp [Q]) samples

end AsymmetricCounterexample

end Papers.arxiv_2205_11294
