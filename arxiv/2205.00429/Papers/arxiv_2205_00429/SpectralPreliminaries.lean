module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Miretti, Renato L. G. Cavalcante,
   Slawomir Stanczak, Martin Schubert, Ronald Boehnke, Wen Xu, "Closed-form max-min power
   control for some cellular and cell-free massive MIMO networks", arXiv:2205.00429 (v2),
   https://arxiv.org/abs/2205.00429. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Optimization.MonotoneOperator.ConditionalEigenvalue
public import PaperLib.Optimization.MonotoneOperator.StandardInterference

import PaperLib.LinearAlgebra.Matrix.SmallGain
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Preliminaries on Standard Interference Mappings and Spectral Radius Bounds

Formalizes the mathematical preliminaries of Section I-B of Miretti, Cavalcante, Stańczak,
Schubert, Böhnke, and Xu (`arXiv:2205.00429v2`, `powercontrol_vtc22.tex:105-136`):

1. **Positive orthant and fixed-point set**:
   - `Papers.arxiv_2205_00429.posOrthant`: the strictly positive orthant `ℝ_{++}^ι`.
   - `Papers.arxiv_2205_00429.fixSet`: the fixed-point set `Fix(T)` on the nonnegative orthant,
     together with fixed-point uniqueness (`subsingleton_fixSet`) and the implication from
     positive concavity to standard interference (`positiveConcave_isStandardInterference`).
2. **Conditional eigenvalue problem**:
   - `Papers.arxiv_2205_00429.existsUnique_conditionalEigenvalue`: existence and uniqueness of a
     positive pair `(lam, x)` satisfying `T x = lam • x` and `n x = 1` for a continuous standard
     interference function `T` and monotone norm `n`.
3. **Spectral radius bounds**:
   - `Papers.arxiv_2205_00429.perronRoot_le_of_mulVec_le`: if `M` is entrywise nonnegative,
     `x ∈ posOrthant ι`, and `M *ᵥ x ≤ lam • x`, then `M.perronRoot ≤ lam` (proved following
     the Perron–Frobenius eigenvector and cone-domination argument).
   - `Papers.arxiv_2205_00429.perronRoot_eq_of_mulVec_eq` and
     `Papers.arxiv_2205_00429.perronRoot_lt_of_mulVec_lt`: equality and strict inequality
     refinements for positive eigenpairs and strict superharmonic vectors.

## Main declarations

* `Papers.arxiv_2205_00429.posOrthant`, `Papers.arxiv_2205_00429.fixSet`,
  `Papers.arxiv_2205_00429.subsingleton_fixSet`,
  `Papers.arxiv_2205_00429.positiveConcave_isStandardInterference`.
* `Papers.arxiv_2205_00429.existsUnique_conditionalEigenvalue`.
* `Papers.arxiv_2205_00429.perronRoot_le_of_mulVec_le`,
  `Papers.arxiv_2205_00429.perronRoot_eq_of_mulVec_eq`,
  `Papers.arxiv_2205_00429.perronRoot_lt_of_mulVec_lt`.

## Source correspondence

Formalizes Section I-B of `arXiv:2205.00429v2` (`powercontrol_vtc22.tex:105-136`):

* `powercontrol_vtc22.tex:106-111`: `posOrthant`, `fixSet`, `subsingleton_fixSet`,
  `positiveConcave_isStandardInterference` (backed by `Optimization.IsMonotoneNorm`,
  `Optimization.IsStandardInterference`, and `Optimization.IsPositiveConcave`).
* `\label{eq:P0}` (`powercontrol_vtc22.tex:112-119`): `existsUnique_conditionalEigenvalue`.
* `\label{fact.spec_bound}` (`powercontrol_vtc22.tex:128-136`): `perronRoot_le_of_mulVec_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_00429

open scoped Matrix

/-! ### 1. Positive orthant and fixed-point set -/

section OrthantAndFixedPoints

variable {ι : Type*}

/-- The strictly positive orthant `{x : ι → ℝ | ∀ i, 0 < x i}`. -/
def posOrthant (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, 0 < x i}

/-- Definitional expansion of `posOrthant`. -/
theorem posOrthant_def (ι : Type*) : posOrthant ι = {x : ι → ℝ | ∀ i, 0 < x i} := rfl

@[simp, grind =]
theorem mem_posOrthant_iff {x : ι → ℝ} : x ∈ posOrthant ι ↔ ∀ i, 0 < x i := Iff.rfl

/-- Every vector in the strictly positive orthant belongs to the nonnegative orthant. -/
theorem posOrthant_subset_nonnegOrthant (ι : Type*) :
    posOrthant ι ⊆ OrthantMonotone.nonnegOrthant ι :=
  fun _ hx i ↦ (hx i).le

/-- The fixed-point set `Fix(T) := {x ∈ ℝ_+^ι | T x = x}` of a mapping on `ι → ℝ`. -/
def fixSet (T : (ι → ℝ) → (ι → ℝ)) : Set (ι → ℝ) :=
  {x | x ∈ OrthantMonotone.nonnegOrthant ι ∧ T x = x}

/-- Definitional expansion of `fixSet`. -/
theorem fixSet_def (T : (ι → ℝ) → (ι → ℝ)) :
    fixSet T = {x : ι → ℝ | x ∈ OrthantMonotone.nonnegOrthant ι ∧ T x = x} := rfl

@[simp, grind =]
theorem mem_fixSet_iff {T : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} :
    x ∈ fixSet T ↔ x ∈ OrthantMonotone.nonnegOrthant ι ∧ T x = x := Iff.rfl

/-- Every standard interference function on a nonempty finite index type has at most one fixed
point on the nonnegative orthant. -/
theorem subsingleton_fixSet [Fintype ι] [Nonempty ι] {T : (ι → ℝ) → (ι → ℝ)}
    (hT : Optimization.IsStandardInterference T) : (fixSet T).Subsingleton :=
  fun _ hx _ hy ↦ hT.fixedPoint_unique hx.1 hy.1 hx.2 hy.2

/-- Every positive concave mapping on the nonnegative orthant of a nonempty finite index type is a
standard interference function. -/
theorem positiveConcave_isStandardInterference [Fintype ι] [Nonempty ι] {T : (ι → ℝ) → (ι → ℝ)}
    (hT : Optimization.IsPositiveConcave T) : Optimization.IsStandardInterference T :=
  hT.isStandardInterference

end OrthantAndFixedPoints

/-! ### 2. Conditional eigenvalue problem and spectral radius bounds -/

section ConditionalEigenvalueAndSpectrum

variable {ι : Type*}

/-- Conditional eigenvalue existence and uniqueness: for any continuous standard interference
function `T` on the nonnegative orthant of `ι → ℝ` (`ι` finite and nonempty) and any monotone
norm `n`, there exists a unique pair `(lam, x)` with `0 < lam`, `x ∈ posOrthant ι`,
`T x = lam • x`, and `n x = 1`. -/
theorem existsUnique_conditionalEigenvalue [Fintype ι] [Nonempty ι]
    {T : (ι → ℝ) → (ι → ℝ)} (hT : Optimization.IsStandardInterference T)
    (hcont : ContinuousOn T (OrthantMonotone.nonnegOrthant ι))
    {n : Seminorm ℝ (ι → ℝ)} (hn : Optimization.IsMonotoneNorm n) :
    ∃! p : ℝ × (ι → ℝ),
      0 < p.1 ∧ p.2 ∈ posOrthant ι ∧ T p.2 = p.1 • p.2 ∧ n p.2 = 1 :=
  Optimization.existsUnique_conditional_eigenvalue hT hcont hn

/-- Spectral radius upper bound for entrywise nonnegative matrices: if `M` is entrywise
nonnegative and `(lam, x)` with `x ∈ posOrthant ι` satisfies `∀ i, (M *ᵥ x) i ≤ lam * x i`, then
`M.perronRoot ≤ lam`.

Proved via Perron–Frobenius (`Matrix.exists_mulVec_eq_smul_of_nonneg`) to obtain a nonnegative
nonzero eigenvector `v` for `M.perronRoot`, followed by comparing `v` against `c • x` where
`c = max_i (v i / x i)`. -/
theorem perronRoot_le_of_mulVec_le [Fintype ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {lam : ℝ} {x : ι → ℝ} (hx : x ∈ posOrthant ι)
    (hMx : ∀ i, (M *ᵥ x) i ≤ lam * x i) : M.perronRoot ≤ lam := by
  obtain ⟨r, hr_nn, hspec, v, hv_nn, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hM
  have hr_eq : M.perronRoot = r := by
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr_nn]
  rw [hr_eq]
  set c : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i / x i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ v i / x i)
  have hle_c : ∀ j, v j ≤ c * x j := fun j ↦
    (div_le_iff₀ (hx j)).mp (Finset.le_sup' (fun k ↦ v k / x k) (Finset.mem_univ j))
  have hc_pos : 0 < c := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
    have hvj₀ : 0 < v j₀ := (hv_nn j₀).lt_of_ne' hj₀
    exact (div_pos hvj₀ (hx j₀)).trans_le
      (Finset.le_sup' (fun k ↦ v k / x k) (Finset.mem_univ j₀))
  have hvi₀_eq : v i₀ = c * x i₀ := (div_eq_iff (hx i₀).ne').mp hi₀.symm
  have hvi₀_pos : 0 < v i₀ := by rw [hvi₀_eq]; exact mul_pos hc_pos (hx i₀)
  have hMv_le : (M *ᵥ v) i₀ ≤ (M *ᵥ (c • x)) i₀ := by
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle_c j) (hM i₀ j)
  have hchain : r * v i₀ ≤ lam * v i₀ := by
    calc r * v i₀ = (M *ᵥ v) i₀ := by
          simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hMv i₀).symm
      _ ≤ (M *ᵥ (c • x)) i₀ := hMv_le
      _ = c * (M *ᵥ x) i₀ := by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      _ ≤ c * (lam * x i₀) := mul_le_mul_of_nonneg_left (hMx i₀) hc_pos.le
      _ = lam * (c * x i₀) := by ring
      _ = lam * v i₀ := by rw [← hvi₀_eq]
  exact le_of_mul_le_mul_right hchain hvi₀_pos

/-- Positive eigenpair spectral radius identity: if `M` is entrywise nonnegative,
`x ∈ posOrthant ι`, and `M *ᵥ x = lam • x`, then `M.perronRoot = lam`. -/
theorem perronRoot_eq_of_mulVec_eq [Fintype ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {lam : ℝ} {x : ι → ℝ} (hx : x ∈ posOrthant ι)
    (hMx : M *ᵥ x = lam • x) : M.perronRoot = lam := by
  have hle : M.perronRoot ≤ lam :=
    perronRoot_le_of_mulVec_le hM hx fun i ↦ by
      simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hMx i).le
  have hx_ne : x ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact fun h0 ↦ (hx i₀).ne' (congrFun h0 i₀)
  have hge_enn : ENNReal.ofReal lam ≤ spectralRadius ℂ (M.map Complex.ofReal) :=
    Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hM (fun i ↦ (hx i).le) hx_ne hMx.ge
  have hge : lam ≤ M.perronRoot := by
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hge_enn
    exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg M)).mp hge_enn
  exact le_antisymm hle hge

/-- Strict spectral radius bound: if `M` is entrywise nonnegative, `0 < lam`, `x ∈ posOrthant ι`,
and `∀ i, (M *ᵥ x) i < lam * x i`, then `M.perronRoot < lam`. -/
theorem perronRoot_lt_of_mulVec_lt [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {lam : ℝ} (hlam : 0 < lam) {x : ι → ℝ} (hx : x ∈ posOrthant ι)
    (hMx : ∀ i, (M *ᵥ x) i < lam * x i) : M.perronRoot < lam :=
  Matrix.perronRoot_lt_of_exists_pos_mulVec_lt hM hlam hx hMx

end ConditionalEigenvalueAndSpectrum

end Papers.arxiv_2205_00429
