module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami, "Multidimensional population modeling with transition structures",
arXiv:2209.12514 (2022), https://arxiv.org/abs/2209.12514, Applicationes Mathematicae 49(2)
(2022) 165-174. Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.LinearAlgebra.Matrix.AlgebraicPositivity
public import PaperLib.LinearAlgebra.Matrix.BlockDiagonal
public import PaperLib.LinearAlgebra.Matrix.KolmogorovMatrix
public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Multidimensional Population Model Equations and Spectral Definitions (`arXiv:2209.12514`)

Formalization of the age-structured multiregional population PDE model with fast migration
(Section 1.1) and the foundational matrix/vector positivity, spectral, and reducibility definitions
(Section 2) from Amartya Goswami, *Multidimensional population modeling with transition structures*
(`main.tex`, `arXiv:2209.12514`).

## Main declarations

* **Section 1.1 population model**:
  - `Papers.arxiv_2209_12514.mortalityMatrix`: age-dependent diagonal mortality matrix
    `M(a) = diag[μ_i(a)]`.
  - `Papers.arxiv_2209_12514.fertilityMatrix`: age-dependent diagonal fertility matrix
    `B(a) = diag[β_i(a)]`.
  - `Papers.arxiv_2209_12514.kolmogorovOfRates`: Kolmogorov transition matrix `C = [c_{ij}]` built
    from inter-patch transition rates `c_{ij}` (`i ≠ j`) with conservative diagonal
    `c_{jj} = -∑_{i ≠ j} c_{ij}` (proving `(kolmogorovOfRates r).IsKolmogorov`).
  - `Papers.arxiv_2209_12514.IsAgeStructuredPopulationSolution`: exact coupled age-time PDE
    `u_t = -u_a - M(a) u + ε⁻¹ C u`, integral birth boundary condition
    `u(0, t) = ∫_0^∞ B(s) u(s, t) ds`, and initial condition `u(a, 0) = φ(a)`.
  - `Papers.arxiv_2209_12514.IsMigrationTrajectory`: pure fast-migration ODE
    `u'(t) = ε⁻¹ C u(t)` with initial distribution `u(0) = u₀`.
* **Section 2 matrix, spectral, and reducibility definitions**:
  - `Papers.arxiv_2209_12514.IsNonnegVec`, `Papers.arxiv_2209_12514.IsPosVec` (alongside
    `Matrix.IsEntrywiseNonneg` and `Matrix.IsEntrywisePos`).
  - `Papers.arxiv_2209_12514.norm_le_perronRoot_of_mem_spectrum`,
    `Papers.arxiv_2209_12514.exists_mem_spectrum_norm_eq_perronRoot`,
    `Papers.arxiv_2209_12514.perronRoot_eq_sSup_norm_spectrum`: characterization of
    `Matrix.perronRoot` as the maximum modulus `Sp(A) = max {|λ| : λ ∈ σ(A)}` of complex
    eigenvalues (Definition 2.2).
  - `Papers.arxiv_2209_12514.isReducible_iff_fromBlocks`,
    `Papers.arxiv_2209_12514.isIrreducible_iff_not_fromBlocks`: equivalences between
    `Matrix.IsBlockReducible` / `Matrix.IsBlockIrreducible` and simultaneous permutation
    similarity to `Matrix.fromBlocks B D 0 T` with nonempty square blocks `B` and `T`
    (Definition 2.4).

## Source correspondence

* Section 1.1 (`main.tex`, lines 104–113):
  `mortalityMatrix`, `fertilityMatrix`, `kolmogorovOfRates`, `isKolmogorov_kolmogorovOfRates`,
  `IsAgeStructuredPopulationSolution`, `IsMigrationTrajectory`.
* Section 2 definitions (`main.tex`, lines 121–135):
  `Matrix.IsEntrywiseNonneg`, `Matrix.IsEntrywisePos`, `IsNonnegVec`, `IsPosVec`,
  `Matrix.perronRoot`, `norm_le_perronRoot_of_mem_spectrum`,
  `exists_mem_spectrum_norm_eq_perronRoot`, `perronRoot_eq_sSup_norm_spectrum`,
  `Matrix.spectralBound`, `Matrix.IsSimpleEigenvalue`, `Matrix.IsDominantEigenvalue`,
  `Matrix.IsBlockReducible`, `Matrix.IsBlockIrreducible`, `isReducible_iff_fromBlocks`,
  `isIrreducible_iff_not_fromBlocks`.

## Formalization notes

None in the definitions themselves; in Section 1.1 (`main.tex`, line 104), the diagonal formula
for `C` is printed with a dummy summation index slip `$c_{ii} := -\sum_{i=1}^n c_{ji}$` for
`$-\sum_{j \neq i} c_{ji}$`, clarified throughout Section 2 as zero column sums
(`∑ i, C i j = 0`), and `B(a) := [\beta_i(a)]_{1 \le i \le n}` denotes the diagonal fertility
matrix `diag[\beta_i(a)]`. See `Papers/arxiv_2209_12514/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators

namespace Papers.arxiv_2209_12514

/-! ### 1. Multiregional age-structured population model (Section 1.1) -/

section ModelMatrices

variable {ι : Type*}

/-- The age-dependent diagonal **mortality matrix** `M(a) = diag[μ_i(a)]_{i ∈ ι}`. -/
def mortalityMatrix [DecidableEq ι] (μ : ℝ → ι → ℝ) (a : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (μ a)

/-- Definitional expansion of `Papers.arxiv_2209_12514.mortalityMatrix`. -/
theorem mortalityMatrix_def [DecidableEq ι] (μ : ℝ → ι → ℝ) (a : ℝ) :
    mortalityMatrix μ a = Matrix.diagonal (μ a) := rfl

@[simp, grind =]
theorem mortalityMatrix_apply_eq [DecidableEq ι] (μ : ℝ → ι → ℝ) (a : ℝ) (i : ι) :
    mortalityMatrix μ a i i = μ a i := by
  simp [mortalityMatrix_def]

@[simp, grind =]
theorem mortalityMatrix_apply_ne [DecidableEq ι] (μ : ℝ → ι → ℝ) (a : ℝ) {i j : ι} (hij : i ≠ j) :
    mortalityMatrix μ a i j = 0 := by
  simp [mortalityMatrix_def, hij]

/-- Action of `mortalityMatrix μ a` on a population vector `v`. -/
@[simp, grind =]
theorem mortalityMatrix_mulVec [Fintype ι] [DecidableEq ι] (μ : ℝ → ι → ℝ) (a : ℝ) (v : ι → ℝ) :
    mortalityMatrix μ a *ᵥ v = fun i ↦ μ a i * v i := by
  ext i
  simp [mortalityMatrix_def, Matrix.mulVec_diagonal]

/-- The age-dependent diagonal **fertility matrix** `B(a) = diag[β_i(a)]_{i ∈ ι}`. -/
def fertilityMatrix [DecidableEq ι] (β : ℝ → ι → ℝ) (a : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (β a)

/-- Definitional expansion of `Papers.arxiv_2209_12514.fertilityMatrix`. -/
theorem fertilityMatrix_def [DecidableEq ι] (β : ℝ → ι → ℝ) (a : ℝ) :
    fertilityMatrix β a = Matrix.diagonal (β a) := rfl

@[simp, grind =]
theorem fertilityMatrix_apply_eq [DecidableEq ι] (β : ℝ → ι → ℝ) (a : ℝ) (i : ι) :
    fertilityMatrix β a i i = β a i := by
  simp [fertilityMatrix_def]

@[simp, grind =]
theorem fertilityMatrix_apply_ne [DecidableEq ι] (β : ℝ → ι → ℝ) (a : ℝ) {i j : ι} (hij : i ≠ j) :
    fertilityMatrix β a i j = 0 := by
  simp [fertilityMatrix_def, hij]

/-- Action of `fertilityMatrix β a` on a population vector `v`. -/
@[simp, grind =]
theorem fertilityMatrix_mulVec [Fintype ι] [DecidableEq ι] (β : ℝ → ι → ℝ) (a : ℝ) (v : ι → ℝ) :
    fertilityMatrix β a *ᵥ v = fun i ↦ β a i * v i := by
  ext i
  simp [fertilityMatrix_def, Matrix.mulVec_diagonal]

/-- Conservative **Kolmogorov transition matrix** constructed from off-diagonal inter-patch
transition rates `r i j` (from patch `j` to patch `i`, `i ≠ j`), with diagonal entries
`c_{jj} = -∑_{i ≠ j} r i j` ensuring zero column sums. -/
def kolmogorovOfRates [Fintype ι] [DecidableEq ι] (r : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then -∑ k ∈ Finset.univ.erase j, r k j else r i j

/-- Definitional expansion of `Papers.arxiv_2209_12514.kolmogorovOfRates`. -/
theorem kolmogorovOfRates_def [Fintype ι] [DecidableEq ι] (r : ι → ι → ℝ) :
    kolmogorovOfRates r =
      Matrix.of fun i j ↦ if i = j then -∑ k ∈ Finset.univ.erase j, r k j else r i j := rfl

@[simp, grind =]
theorem kolmogorovOfRates_apply_ne [Fintype ι] [DecidableEq ι] (r : ι → ι → ℝ) {i j : ι}
    (hij : i ≠ j) : kolmogorovOfRates r i j = r i j := by
  simp [kolmogorovOfRates_def, hij]

@[simp, grind =]
theorem kolmogorovOfRates_apply_self [Fintype ι] [DecidableEq ι] (r : ι → ι → ℝ) (j : ι) :
    kolmogorovOfRates r j j = -∑ k ∈ Finset.univ.erase j, r k j := by
  simp [kolmogorovOfRates_def]

/-- Any nonnegative off-diagonal rate matrix `r` yields a Kolmogorov matrix `kolmogorovOfRates r`.
-/
theorem isKolmogorov_kolmogorovOfRates [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ}
    (hr : ∀ i j, i ≠ j → 0 ≤ r i j) : (kolmogorovOfRates r).IsKolmogorov := by
  refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · simpa [hij] using hr i j hij
  · rw [← Finset.add_sum_erase Finset.univ (fun i ↦ kolmogorovOfRates r i j) (Finset.mem_univ j),
      kolmogorovOfRates_apply_self]
    have hsum : ∑ i ∈ Finset.univ.erase j, kolmogorovOfRates r i j =
        ∑ i ∈ Finset.univ.erase j, r i j :=
      Finset.sum_congr rfl fun i hi ↦
        kolmogorovOfRates_apply_ne r (Finset.ne_of_mem_erase hi)
    rw [hsum, neg_add_cancel]

end ModelMatrices

section ModelEquations

variable {ι : Type*} [Fintype ι]

/-- Solution predicate for the **age-structured multiregional population PDE with fast migration**:
for `ε > 0`, `u(a, t)` satisfies
1. `∂_t u(a, t) = -∂_a u(a, t) - M(a) u(a, t) + ε⁻¹ C u(a, t)` for all `a, t ≥ 0`;
2. the renewal boundary condition `u(0, t) = ∫_0^∞ B(s) u(s, t) ds` for all `t ≥ 0`;
3. the initial age distribution `u(a, 0) = φ(a)` for all `a ≥ 0`. -/
def IsAgeStructuredPopulationSolution (M B : ℝ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ) (ε : ℝ)
    (φ : ℝ → ι → ℝ) (u : ℝ → ℝ → ι → ℝ) : Prop :=
  0 < ε ∧
    (∀ a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ∃ u_a : ι → ℝ,
      HasDerivAt (fun α ↦ u α t) u_a a ∧
      HasDerivAt (fun τ ↦ u a τ) (-u_a - M a *ᵥ u a t + ε⁻¹ • (C *ᵥ u a t)) t) ∧
    (∀ t ≥ (0 : ℝ),
      IntegrableOn (fun s ↦ B s *ᵥ u s t) (Set.Ici 0) ∧
      u 0 t = ∫ s in Set.Ici (0 : ℝ), B s *ᵥ u s t) ∧
    (∀ a ≥ (0 : ℝ), u a 0 = φ a)

/-- Definitional expansion of `IsAgeStructuredPopulationSolution`. -/
theorem isAgeStructuredPopulationSolution_def (M B : ℝ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ)
    (ε : ℝ) (φ : ℝ → ι → ℝ) (u : ℝ → ℝ → ι → ℝ) :
    IsAgeStructuredPopulationSolution M B C ε φ u ↔
      0 < ε ∧
        (∀ a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ∃ u_a : ι → ℝ,
          HasDerivAt (fun α ↦ u α t) u_a a ∧
          HasDerivAt (fun τ ↦ u a τ) (-u_a - M a *ᵥ u a t + ε⁻¹ • (C *ᵥ u a t)) t) ∧
        (∀ t ≥ (0 : ℝ),
          IntegrableOn (fun s ↦ B s *ᵥ u s t) (Set.Ici 0) ∧
          u 0 t = ∫ s in Set.Ici (0 : ℝ), B s *ᵥ u s t) ∧
        (∀ a ≥ (0 : ℝ), u a 0 = φ a) := Iff.rfl

/-- Characterization of `IsAgeStructuredPopulationSolution`. -/
@[simp, grind =]
theorem isAgeStructuredPopulationSolution_iff {M B : ℝ → Matrix ι ι ℝ} {C : Matrix ι ι ℝ}
    {ε : ℝ} {φ : ℝ → ι → ℝ} {u : ℝ → ℝ → ι → ℝ} :
    IsAgeStructuredPopulationSolution M B C ε φ u ↔
      0 < ε ∧
        (∀ a ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ∃ u_a : ι → ℝ,
          HasDerivAt (fun α ↦ u α t) u_a a ∧
          HasDerivAt (fun τ ↦ u a τ) (-u_a - M a *ᵥ u a t + ε⁻¹ • (C *ᵥ u a t)) t) ∧
        (∀ t ≥ (0 : ℝ),
          IntegrableOn (fun s ↦ B s *ᵥ u s t) (Set.Ici 0) ∧
          u 0 t = ∫ s in Set.Ici (0 : ℝ), B s *ᵥ u s t) ∧
        (∀ a ≥ (0 : ℝ), u a 0 = φ a) := Iff.rfl

/-- Solution predicate for the **pure fast-migration ODE** (disregarding demographic birth, death,
and aging processes): `0 < ε`, `u'(t) = ε⁻¹ C u(t)` for all `t : ℝ`, and `u(0) = u₀`. -/
def IsMigrationTrajectory (C : Matrix ι ι ℝ) (ε : ℝ) (u₀ : ι → ℝ) (u : ℝ → ι → ℝ) : Prop :=
  0 < ε ∧ (∀ t : ℝ, HasDerivAt u (ε⁻¹ • (C *ᵥ u t)) t) ∧ u 0 = u₀

/-- Definitional expansion of `IsMigrationTrajectory`. -/
theorem isMigrationTrajectory_def (C : Matrix ι ι ℝ) (ε : ℝ) (u₀ : ι → ℝ) (u : ℝ → ι → ℝ) :
    IsMigrationTrajectory C ε u₀ u ↔
      0 < ε ∧ (∀ t : ℝ, HasDerivAt u (ε⁻¹ • (C *ᵥ u t)) t) ∧ u 0 = u₀ := Iff.rfl

/-- Characterization of `IsMigrationTrajectory`. -/
@[simp, grind =]
theorem isMigrationTrajectory_iff {C : Matrix ι ι ℝ} {ε : ℝ} {u₀ : ι → ℝ} {u : ℝ → ι → ℝ} :
    IsMigrationTrajectory C ε u₀ u ↔
      0 < ε ∧ (∀ t : ℝ, HasDerivAt u (ε⁻¹ • (C *ᵥ u t)) t) ∧ u 0 = u₀ := Iff.rfl

end ModelEquations

/-! ### 2. Matrix/vector positivity and block-reducibility definitions (Section 2) -/

section PositivityAndReducibility

/-- Entrywise **nonnegativity** of a real vector (`k ≥ 0`): `0 ≤ k i` for all coordinates `i`. -/
def IsNonnegVec {ι : Type*} (k : ι → ℝ) : Prop :=
  ∀ i, 0 ≤ k i

/-- Definitional expansion of `IsNonnegVec`. -/
theorem isNonnegVec_def {ι : Type*} (k : ι → ℝ) : IsNonnegVec k ↔ ∀ i, 0 ≤ k i := Iff.rfl

/-- Characterization of `IsNonnegVec`. -/
@[simp, grind =]
theorem isNonnegVec_iff {ι : Type*} {k : ι → ℝ} : IsNonnegVec k ↔ ∀ i, 0 ≤ k i := Iff.rfl

/-- Entrywise **strict positivity** of a real vector (`k > 0`): `0 < k i` for all coordinates `i`.
-/
def IsPosVec {ι : Type*} (k : ι → ℝ) : Prop :=
  ∀ i, 0 < k i

/-- Definitional expansion of `IsPosVec`. -/
theorem isPosVec_def {ι : Type*} (k : ι → ℝ) : IsPosVec k ↔ ∀ i, 0 < k i := Iff.rfl

/-- Characterization of `IsPosVec`. -/
@[simp, grind =]
theorem isPosVec_iff {ι : Type*} {k : ι → ℝ} : IsPosVec k ↔ ∀ i, 0 < k i := Iff.rfl

/-- Every entrywise strictly positive vector is entrywise nonnegative. -/
theorem IsPosVec.isNonnegVec {ι : Type*} {k : ι → ℝ} (hk : IsPosVec k) : IsNonnegVec k :=
  fun i ↦ (hk i).le

/-- Every entrywise strictly positive vector on a nonempty index type is nonzero. -/
theorem IsPosVec.ne_zero {ι : Type*} [Nonempty ι] {k : ι → ℝ} (hk : IsPosVec k) : k ≠ 0 := by
  intro h0
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (hk i).ne' (congrFun h0 i)

/-- Every complex eigenvalue `μ ∈ σ(A)` of a real square matrix `A` satisfies
`‖μ‖ ≤ A.perronRoot`. -/
theorem norm_le_perronRoot_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖μ‖ ≤ A.perronRoot := by
  have hle : (‖μ‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le μ hμ le_rfl
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)] at hle
  exact hle

/-- For every real square matrix `A` on a nonempty finite index type, `A.perronRoot` is attained
as the modulus `‖μ‖` of some complex eigenvalue `μ ∈ σ(A)`. -/
theorem exists_mem_spectrum_norm_eq_perronRoot {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) : ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), ‖μ‖ = A.perronRoot := by
  have hspec_ne : (spectrum ℂ (A.map Complex.ofReal)).Nonempty := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (A.map Complex.ofReal).charpoly
      (by simp [Fintype.card_ne_zero])
    exact ⟨z, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz⟩
  have hspec_fin : (spectrum ℂ (A.map Complex.ofReal)).Finite := by
    have hsub : spectrum ℂ (A.map Complex.ofReal) ⊆
        ((A.map Complex.ofReal).charpoly.roots.toFinset : Set ℂ) := by
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    exact ((A.map Complex.ofReal).charpoly.roots.toFinset.finite_toSet).subset hsub
  have himg_ne : ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ (A.map Complex.ofReal)).Nonempty :=
    hspec_ne.image _
  have himg_fin : ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ (A.map Complex.ofReal)).Finite :=
    hspec_fin.image _
  obtain ⟨μ, hμ, hnorm⟩ := himg_ne.csSup_mem himg_fin
  refine ⟨μ, hμ, le_antisymm (norm_le_perronRoot_of_mem_spectrum hμ) ?_⟩
  have hsr : spectralRadius ℂ (A.map Complex.ofReal) ≤ (‖μ‖₊ : ENNReal) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    have hzle : ‖z‖ ≤ ‖μ‖ := (le_csSup himg_fin.bddAbove ⟨z, hz, rfl⟩).trans_eq hnorm.symm
    exact_mod_cast hzle
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsr
  exact hsr

/-- Characterization of `A.perronRoot` as the spectral radius `Sp(A) := max {|λ| : λ ∈ σ(A)}`
(Definition 2.2 of `arXiv:2209.12514`). -/
theorem perronRoot_eq_sSup_norm_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) :
    A.perronRoot = sSup ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ (A.map Complex.ofReal)) := by
  obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_norm_eq_perronRoot A
  have himg_ne : ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ (A.map Complex.ofReal)).Nonempty :=
    ⟨‖μ‖, μ, hμ, rfl⟩
  refine le_antisymm ?_ (csSup_le himg_ne fun r ⟨z, hz, hr⟩ ↦
    hr ▸ norm_le_perronRoot_of_mem_spectrum hz)
  have hbdd : BddAbove ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ (A.map Complex.ofReal)) :=
    ⟨A.perronRoot, fun r ⟨z, hz, hr⟩ ↦ hr ▸ norm_le_perronRoot_of_mem_spectrum hz⟩
  exact hnorm ▸ le_csSup hbdd ⟨μ, hμ, rfl⟩

/-- Equivalence between `Matrix.IsBlockReducible` and permutation similarity to a nontrivial
upper-block-triangular matrix: there exist nonempty index types `κ₁, κ₂`, a permutation
`e : κ₁ ⊕ κ₂ ≃ ι`, and matrices `B, D, T` with `A.submatrix e e = Matrix.fromBlocks B D 0 T`. -/
theorem isReducible_iff_fromBlocks.{u} {ι : Type u} [Fintype ι] (A : Matrix ι ι ℝ) :
    A.IsBlockReducible ↔
      ∃ (κ₁ κ₂ : Type u), Nonempty κ₁ ∧ Nonempty κ₂ ∧
        ∃ (e : κ₁ ⊕ κ₂ ≃ ι) (B : Matrix κ₁ κ₁ ℝ) (D : Matrix κ₁ κ₂ ℝ) (T : Matrix κ₂ κ₂ ℝ),
          A.submatrix e e = Matrix.fromBlocks B D 0 T :=
  Matrix.isBlockReducible_iff_exists_equiv_fromBlocks

/-- Equivalence between `Matrix.IsBlockIrreducible` and non-reducibility to
`Matrix.fromBlocks B D 0 T` with nonempty square blocks `B` and `T`
(Definition 2.4 of `arXiv:2209.12514`). -/
theorem isIrreducible_iff_not_fromBlocks.{u} {ι : Type u} [Fintype ι] (A : Matrix ι ι ℝ) :
    A.IsBlockIrreducible ↔
      Nonempty ι ∧ ¬ ∃ (κ₁ κ₂ : Type u), Nonempty κ₁ ∧ Nonempty κ₂ ∧
        ∃ (e : κ₁ ⊕ κ₂ ≃ ι) (B : Matrix κ₁ κ₁ ℝ) (D : Matrix κ₁ κ₂ ℝ) (T : Matrix κ₂ κ₂ ℝ),
          A.submatrix e e = Matrix.fromBlocks B D 0 T := by
  rw [Matrix.isBlockIrreducible_iff, Matrix.isBlockReducible_iff_exists_equiv_fromBlocks]

end PositivityAndReducibility

end Papers.arxiv_2209_12514
