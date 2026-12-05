module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farrukh Mukhamedov, Otabek Khakimov, Izzat
   Qaralleh, "On $\exp(Der(E))$ of nilpotent evolution algebras", arXiv:2207.02684,
   https://arxiv.org/abs/2207.02684. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Papers.arxiv_2207_02684.Preliminaries
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Normed.Operator.Exponential

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `‖·‖_γ` Banach Algebra Norm and Exponential Automorphisms

Formalization of the analytic foundations from Section 4 of
*On $\exp(\mathrm{Der}(E))$ of nilpotent evolution algebras* (`arXiv:2207.02684`) by Farrukh
Mukhamedov, Otabek Khakimov, and Izzat Qaralleh, in Lean with standard axioms.

## Main declarations

- **The `‖·‖_γ` algebra norm (Theorem 4.1)**:
  `gammaConst`, `gammaConst_def`, `gammaConst_nonneg`, `gammaConst_pos_iff`,
  `gammaConst_pos_of_rank`, `gammaNorm`, `gammaNorm_def`, `gammaNorm_nonneg`, `gammaNorm_zero`,
  `gammaNorm_neg`, `gammaNorm_add_le`, `gammaNorm_smul`, `gammaNorm_mul_le`,
  `gammaNorm_eq_zero_iff`, `gammaRingSeminorm`, `gammaRingNorm`, `GammaNormed`,
  `GammaNormed.toE`, `GammaNormed.toAlgEquiv`, `gammaNormed_norm_mul_le`, `gammaCLM`
- **One-dimensional nilpotent degeneracy witness**:
  `gammaConst_eq_zero_of_isNilpotent_fin_one`,
  `isNilpotent_ofMatrix_zero_fin_one`, `gammaNorm_ofMatrix_zero_fin_one_eq_zero`
- **Exponentials of derivations as automorphisms**:
  `exp_apply_mul_of_derivation_nonAssoc`, `expAut`, `expAut_zero`, `expAut_add_smul`,
  `expAut_neg`, `expAut_symm_eq`, `expAut_add_of_commute`, `rowMatrix_expAut`,
  `toMatrix_expAut`, `gammaNormed_exp_eq_expAut`, `expAut_apply_eq_gammaNormed`,
  `expDerSet`, `expDerSet_def`, `mem_expDerSet_iff`, `one_mem_expDerSet`, `inv_mem_expDerSet`,
  `autCongr_expAut`, `mem_expDerSet_autCongr_iff`, `expAut_eq_one_add_of_sq_eq_zero`
- **Differential equation framework (Example 1)**:
  `hasDerivAt_expAut_smul_gammaNormed`, `hasDerivAt_equivFun_expAut_smul`,
  `eq_expAut_smul_of_hasDerivWithinAt_gammaNormed`

## Source correspondence

- `main.tex` (`arXiv:2207.02684`, Section 4):
  - `\eqref{FF2}` and `\eqref{normx}`: `gammaConst`, `gammaNorm`.
  - Theorem 4.1 (Banach algebra structure under `‖·‖_γ`, requiring `A ≠ 0` for definiteness):
    `gammaRingSeminorm`, `gammaRingNorm`, `GammaNormed`, `gammaNormed_norm_mul_le`.
  - Exponential of derivations and `\exp(\mathrm{Der}(E))`:
    `exp_apply_mul_of_derivation_nonAssoc`, `expAut`, `rowMatrix_expAut`, `expDerSet`.
  - Conjugation invariance used in Theorem 4.2: `autCongr_expAut`, `mem_expDerSet_autCongr_iff`.
  - Example 1 (`\eqref{dif_eq}`): `hasDerivAt_expAut_smul_gammaNormed`,
    `eq_expAut_smul_of_hasDerivWithinAt_gammaNormed`.

## Formalization Notes

- Theorem 4.1 omits the non-vanishing hypothesis `A ≠ 0`: when `A = 0` (which holds for every
  nilpotent `1`-dimensional evolution algebra, even of maximal nilindex `2`), `γ = 0` and
  `‖·‖_γ` vanishes identically (`gammaConst_eq_zero_of_isNilpotent_fin_one`,
  `gammaNorm_ofMatrix_zero_fin_one_eq_zero`), so it is a ring seminorm rather than a norm.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2207_02684

/-! ### 1. The `‖·‖_γ` algebra norm (Theorem 4.1) -/

section GammaNorm

private lemma finset_sup'_mul_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    s.sup' hs (fun i ↦ a * f i) = a * s.sup' hs f := by
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) ha
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
    rw [hmax]
    exact Finset.le_sup' (fun j ↦ a * f j) hi₀

private lemma finset_sup'_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ s.sup' hs f := by
  obtain ⟨i₀, hi₀⟩ := hs
  exact le_trans (hf i₀ hi₀) (Finset.le_sup' f hi₀)

private lemma finset_sup'_eq_zero_iff {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : s.sup' hs f = 0 ↔ ∀ i ∈ s, f i = 0 := by
  constructor
  · intro h0 i hi
    exact le_antisymm (h0 ▸ Finset.le_sup' f hi) (hf i hi)
  · intro hz
    refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ (hz i hi).le)
      (finset_sup'_nonneg s hs f hf)

/-- The column-sum constant `γ = sup_j ∑_i ‖a_{ij}‖` of an `n`-dimensional evolution algebra with
basis `b : Module.Basis (Fin n) 𝕜 E` (and `0` when `n = 0`). -/
noncomputable def gammaConst {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun j : Fin n ↦ ∑ i : Fin n, ‖EvolutionAlgebra.structureMatrix b i j‖)
  else 0

/-- Definitional unfolding of `gammaConst`. -/
theorem gammaConst_def {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) :
    gammaConst b =
      if h : 0 < n then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
          (fun j : Fin n ↦ ∑ i : Fin n, ‖EvolutionAlgebra.structureMatrix b i j‖)
      else 0 := rfl

/-- `gammaConst b` is always nonnegative. -/
theorem gammaConst_nonneg {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) :
    0 ≤ gammaConst b := by
  rw [gammaConst_def]
  split_ifs with hn
  · exact finset_sup'_nonneg _ _ _ fun j _ ↦ Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  · exact le_rfl

/-- Every column `L¹`-norm of `structureMatrix b` is bounded by `gammaConst b`. -/
theorem sum_norm_structureMatrix_le_gammaConst {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) (j : Fin n) :
    ∑ i : Fin n, ‖EvolutionAlgebra.structureMatrix b i j‖ ≤ gammaConst b := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j
  rw [gammaConst_def, dite_eq_left hn]
  exact Finset.le_sup'
    (fun k : Fin n ↦ ∑ i : Fin n, ‖EvolutionAlgebra.structureMatrix b i k‖) (Finset.mem_univ j)

/-- `gammaConst b = 0` if and only if `structureMatrix b = 0`. -/
theorem gammaConst_eq_zero_iff {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) :
    gammaConst b = 0 ↔ EvolutionAlgebra.structureMatrix b = 0 := by
  by_cases hn : 0 < n
  · rw [gammaConst_def, dite_eq_left hn,
      finset_sup'_eq_zero_iff Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _
        (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
    constructor
    · intro h
      ext i j
      have hj : ∑ l : Fin n, ‖EvolutionAlgebra.structureMatrix b l j‖ = 0 := h j (Finset.mem_univ j)
      have hi : ‖EvolutionAlgebra.structureMatrix b i j‖ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)).mp hj i (Finset.mem_univ i)
      exact norm_eq_zero.mp hi
    · intro hA j _
      exact Finset.sum_eq_zero fun i _ ↦ by
        simpa [EvolutionAlgebra.structureMatrix_apply] using congrFun (congrFun hA i) j
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [gammaConst_def, Nat.lt_irrefl, ↓reduceDIte, true_iff]
    ext i
    exact Fin.elim0 i

/-- `0 < gammaConst b ↔ EvolutionAlgebra.structureMatrix b ≠ 0`. -/
theorem gammaConst_pos_iff {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) :
    0 < gammaConst b ↔ EvolutionAlgebra.structureMatrix b ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (gammaConst_nonneg b), ne_comm, ne_eq, ne_eq,
    gammaConst_eq_zero_iff b]

/-- For `2 ≤ n`, if `structureMatrix b` has rank `n - 1`, then `0 < gammaConst b`. -/
theorem gammaConst_pos_of_rank {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E)
    (hn : 2 ≤ n) (hrank : (EvolutionAlgebra.structureMatrix b).rank = n - 1) :
    0 < gammaConst b :=
  (gammaConst_pos_iff b).mpr (structureMatrix_ne_zero_of_rank_eq b hn hrank)

/-- The `‖·‖_γ` functional `γ * max_i ‖x_i‖` attached to a basis `b : Module.Basis (Fin n) 𝕜 E`
(taking `0` when `n = 0`). -/
noncomputable def gammaNorm {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) (x : E) : ℝ :=
  gammaConst b *
    (if h : 0 < n then
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ‖b.repr x i‖)
    else 0)

/-- Definitional unfolding of `gammaNorm`. -/
theorem gammaNorm_def {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) (x : E) :
    gammaNorm b x = gammaConst b *
      (if h : 0 < n then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ‖b.repr x i‖)
      else 0) := rfl

/-- `gammaNorm b x` is nonnegative. -/
theorem gammaNorm_nonneg {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) (x : E) :
    0 ≤ gammaNorm b x := by
  rw [gammaNorm_def]
  refine mul_nonneg (gammaConst_nonneg b) ?_
  split_ifs with hn
  · exact finset_sup'_nonneg _ _ _ fun i _ ↦ norm_nonneg _
  · exact le_rfl

/-- `gammaNorm b 0 = 0`. -/
@[simp] theorem gammaNorm_zero {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) :
    gammaNorm b 0 = 0 := by
  rw [gammaNorm_def]
  split_ifs with hn
  · have hsup : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦ ‖b.repr (0 : E) i‖) = 0 :=
      (finset_sup'_eq_zero_iff _ _ _ fun _ _ ↦ norm_nonneg _).mpr fun i _ ↦ by simp
    rw [hsup, mul_zero]
  · rw [mul_zero]

/-- `gammaNorm b (-x) = gammaNorm b x`. -/
@[simp] theorem gammaNorm_neg {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) (x : E) :
    gammaNorm b (-x) = gammaNorm b x := by
  simp only [gammaNorm_def, map_neg, Finsupp.neg_apply, norm_neg]

/-- Triangle inequality for `gammaNorm`. -/
theorem gammaNorm_add_le {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) (x y : E) :
    gammaNorm b (x + y) ≤ gammaNorm b x + gammaNorm b y := by
  rw [gammaNorm_def, gammaNorm_def, gammaNorm_def]
  split_ifs with hn
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun i _ ↦ ?_) (gammaConst_nonneg b)
    simp only [map_add, Finsupp.add_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact Finset.le_sup' (fun j : Fin n ↦ ‖b.repr x j‖) (Finset.mem_univ i)
    · exact Finset.le_sup' (fun j : Fin n ↦ ‖b.repr y j‖) (Finset.mem_univ i)
  · simp

/-- Homogeneity of `gammaNorm` under scalar multiplication. -/
@[simp] theorem gammaNorm_smul {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) (c : 𝕜) (x : E) :
    gammaNorm b (c • x) = ‖c‖ * gammaNorm b x := by
  rw [gammaNorm_def, gammaNorm_def]
  split_ifs with hn
  · have hcoord : (fun i : Fin n ↦ ‖b.repr (c • x) i‖) =
        (fun i : Fin n ↦ ‖c‖ * ‖b.repr x i‖) := funext fun i ↦ by
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
    have hsup : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ‖b.repr (c • x) i‖) =
        ‖c‖ * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ‖b.repr x i‖) := by
      rw [hcoord]
      exact finset_sup'_mul_nonneg Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i : Fin n ↦ ‖b.repr x i‖) (norm_nonneg c)
    rw [hsup]
    ring
  · ring

/-- Coordinate bound `γ * ‖x_i‖ ≤ ‖x‖_γ` for each index `i : Fin n`. -/
theorem gammaConst_mul_norm_repr_le_gammaNorm {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) (x : E) (i : Fin n) :
    gammaConst b * ‖b.repr x i‖ ≤ gammaNorm b x := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
  rw [gammaNorm_def, dite_eq_left hn]
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun k : Fin n ↦ ‖b.repr x k‖) (Finset.mem_univ i)) (gammaConst_nonneg b)

/-- Submultiplicativity of `‖·‖_γ` with respect to a natural basis. -/
theorem gammaNorm_mul_le {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    (b : Module.Basis (Fin n) 𝕜 E) (hb : EvolutionAlgebra.IsNaturalBasis b) (x y : E) :
    gammaNorm b (x * y) ≤ gammaNorm b x * gammaNorm b y := by
  rw [gammaNorm_def, gammaNorm_def, gammaNorm_def]
  split_ifs with hn
  · set Mx : ℝ :=
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ‖b.repr x i‖)
    set My : ℝ :=
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ‖b.repr y i‖)
    have hMx : 0 ≤ Mx := finset_sup'_nonneg _ _ _ fun _ _ ↦ norm_nonneg _
    have hMy : 0 ≤ My := finset_sup'_nonneg _ _ _ fun _ _ ↦ norm_nonneg _
    have hcoord : ∀ j : Fin n, ‖b.repr (x * y) j‖ ≤ gammaConst b * (Mx * My) := by
      intro j
      have hmul : b.repr (x * y) j =
          ∑ i : Fin n, (b.repr x i * b.repr y i) * EvolutionAlgebra.structureMatrix b i j := by
        rw [hb.mul_eq_sum_repr, map_sum]
        change Finsupp.applyAddHom j
            (∑ i ∈ (b.repr x).support,
              b.repr ((b.repr x i * b.repr y i) • (b i * b i))) = _
        rw [map_sum, Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [EvolutionAlgebra.structureMatrix_apply]
        · intro i _ hi
          simp [show b.repr x i = 0 from Finsupp.notMem_support_iff.mp hi]
      rw [hmul]
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ i : Fin n, ‖(b.repr x i * b.repr y i) * EvolutionAlgebra.structureMatrix b i j‖
            = ∑ i : Fin n, ‖b.repr x i‖ * ‖b.repr y i‖ *
                ‖EvolutionAlgebra.structureMatrix b i j‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_mul, norm_mul]
        _ ≤ ∑ i : Fin n, (Mx * My) * ‖EvolutionAlgebra.structureMatrix b i j‖ := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              exact mul_le_mul
                (Finset.le_sup' (fun k : Fin n ↦ ‖b.repr x k‖) (Finset.mem_univ i))
                (Finset.le_sup' (fun k : Fin n ↦ ‖b.repr y k‖) (Finset.mem_univ i))
                (norm_nonneg _) hMx
        _ = (∑ i : Fin n, ‖EvolutionAlgebra.structureMatrix b i j‖) * (Mx * My) := by
              rw [← Finset.mul_sum, mul_comm]
        _ ≤ gammaConst b * (Mx * My) :=
              mul_le_mul_of_nonneg_right (sum_norm_structureMatrix_le_gammaConst b j)
                (mul_nonneg hMx hMy)
    have hsup : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ ‖b.repr (x * y) j‖) ≤ gammaConst b * (Mx * My) :=
      Finset.sup'_le _ _ fun j _ ↦ hcoord j
    calc
      gammaConst b * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun j : Fin n ↦ ‖b.repr (x * y) j‖)
          ≤ gammaConst b * (gammaConst b * (Mx * My)) :=
            mul_le_mul_of_nonneg_left hsup (gammaConst_nonneg b)
      _ = (gammaConst b * Mx) * (gammaConst b * My) := by ring
  · simp

/-- When `structureMatrix b ≠ 0`, `gammaNorm b` is definite: `gammaNorm b x = 0 ↔ x = 0`. -/
theorem gammaNorm_eq_zero_iff {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E)
    (hA : EvolutionAlgebra.structureMatrix b ≠ 0) (x : E) :
    gammaNorm b x = 0 ↔ x = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    apply hA
    ext i
    exact Fin.elim0 i
  have hγ : 0 < gammaConst b := (gammaConst_pos_iff b).mpr hA
  rw [gammaNorm_def, dite_eq_left hn, mul_eq_zero, or_iff_right hγ.ne',
    finset_sup'_eq_zero_iff Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _ (fun _ _ ↦ norm_nonneg _)]
  constructor
  · intro hx
    apply b.repr.injective
    ext i
    simpa using norm_eq_zero.mp (hx i (Finset.mem_univ i))
  · rintro rfl i _
    simp

/-- The `‖·‖_γ` ring seminorm on an evolution algebra with natural basis `b`. -/
noncomputable def gammaRingSeminorm {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    (b : Module.Basis (Fin n) 𝕜 E) (hb : EvolutionAlgebra.IsNaturalBasis b) :
    RingSeminorm E where
  toFun := gammaNorm b
  map_zero' := gammaNorm_zero b
  add_le' := gammaNorm_add_le b
  neg' := gammaNorm_neg b
  mul_le' := gammaNorm_mul_le b hb

/-- Evaluation of `(gammaRingSeminorm b hb).toFun`. -/
@[simp, grind =] theorem gammaRingSeminorm_toFun {n : ℕ} {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] (b : Module.Basis (Fin n) 𝕜 E)
    (hb : EvolutionAlgebra.IsNaturalBasis b) (x : E) :
    (gammaRingSeminorm b hb).toFun x = gammaNorm b x := rfl

/-- Evaluation of `(gammaRingSeminorm b hb).toAddGroupSeminorm`. -/
@[simp, grind =] theorem gammaRingSeminorm_toAddGroupSeminorm {n : ℕ} {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] (b : Module.Basis (Fin n) 𝕜 E)
    (hb : EvolutionAlgebra.IsNaturalBasis b) (x : E) :
    (gammaRingSeminorm b hb).toAddGroupSeminorm x = gammaNorm b x := rfl

/-- When `structureMatrix b ≠ 0`, `‖·‖_γ` is a `RingNorm` on `E` (Theorem 4.1). -/
noncomputable def gammaRingNorm {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    (b : Module.Basis (Fin n) 𝕜 E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : EvolutionAlgebra.structureMatrix b ≠ 0) : RingNorm E where
  __ := gammaRingSeminorm b hb
  eq_zero_of_map_eq_zero' x hx := (gammaNorm_eq_zero_iff b hA x).mp hx

/-- Evaluation of `(gammaRingNorm b hb hA).toFun`. -/
@[simp, grind =] theorem gammaRingNorm_toFun {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    (b : Module.Basis (Fin n) 𝕜 E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : EvolutionAlgebra.structureMatrix b ≠ 0) (x : E) :
    (gammaRingNorm b hb hA).toFun x = gammaNorm b x := rfl

/-- Evaluation of `(gammaRingNorm b hb hA).toAddGroupNorm`. -/
@[simp, grind =] theorem gammaRingNorm_toAddGroupNorm {n : ℕ} {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] (b : Module.Basis (Fin n) 𝕜 E)
    (hb : EvolutionAlgebra.IsNaturalBasis b) (hA : EvolutionAlgebra.structureMatrix b ≠ 0)
    (x : E) :
    (gammaRingNorm b hb hA).toAddGroupNorm x = gammaNorm b x := rfl

/-- Type synonym equipping `E` with the Banach algebra norm `‖·‖_γ` (for `structureMatrix b ≠ 0`).
-/
def GammaNormed {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNonAssocRing E]
    [Module 𝕜 E] (_b : Module.Basis (Fin n) 𝕜 E)
    (_hA : EvolutionAlgebra.structureMatrix _b ≠ 0) : Type _ :=
  E

namespace GammaNormed

section Instances
variable {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NonUnitalNonAssocRing E]
  [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) (hA : EvolutionAlgebra.structureMatrix b ≠ 0)

/-- Non-unital non-associative ring structure on `GammaNormed b hA` inherited from `E`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (GammaNormed b hA) :=
  inferInstanceAs (NonUnitalNonAssocRing E)

/-- `𝕜`-module structure on `GammaNormed b hA` inherited from `E`. -/
instance instModule : Module 𝕜 (GammaNormed b hA) :=
  inferInstanceAs (Module 𝕜 E)

/-- Left scalar-multiplication compatibility on `GammaNormed b hA`. -/
instance instIsScalarTower [IsScalarTower 𝕜 E E] :
    IsScalarTower 𝕜 (GammaNormed b hA) (GammaNormed b hA) :=
  inferInstanceAs (IsScalarTower 𝕜 E E)

/-- Right scalar-multiplication commutativity on `GammaNormed b hA`. -/
instance instSMulCommClass [SMulCommClass 𝕜 E E] :
    SMulCommClass 𝕜 (GammaNormed b hA) (GammaNormed b hA) :=
  inferInstanceAs (SMulCommClass 𝕜 E E)

/-- The `‖·‖_γ` norm on `GammaNormed b hA`. -/
noncomputable instance instNorm : Norm (GammaNormed b hA) := ⟨gammaNorm b⟩

/-- Normed vector space core axioms for `gammaNorm b` on `GammaNormed b hA`. -/
theorem gammaNormedCore : NormedSpace.Core 𝕜 (GammaNormed b hA) where
  norm_nonneg x := gammaNorm_nonneg b x
  norm_smul c x := gammaNorm_smul b c x
  norm_triangle x y := gammaNorm_add_le b x y
  norm_eq_zero_iff x := gammaNorm_eq_zero_iff b hA x

/-- Normed additive commutative group structure on `GammaNormed b hA` induced by `gammaNorm b`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (GammaNormed b hA) :=
  NormedAddCommGroup.ofCore (gammaNormedCore b hA)

/-- Normed `𝕜`-vector space structure on `GammaNormed b hA`. -/
noncomputable instance instNormedSpace : NormedSpace 𝕜 (GammaNormed b hA) :=
  NormedSpace.ofCore (gammaNormedCore b hA)

/-- The canonical `𝕜`-linear equivalence `GammaNormed b hA ≃ₗ[𝕜] E`. -/
def toE : GammaNormed b hA ≃ₗ[𝕜] E := LinearEquiv.refl 𝕜 E

/-- Application of `GammaNormed.toE`. -/
@[simp, grind =] theorem toE_apply (x : GammaNormed b hA) : (toE b hA x : E) = x := rfl

/-- Inverse application of `GammaNormed.toE`. -/
@[simp, grind =] theorem toE_symm_apply (x : E) : ((toE b hA).symm x : GammaNormed b hA) = x := rfl

/-- The canonical non-unital `𝕜`-algebra isomorphism `GammaNormed b hA ≃ₙₐ[𝕜] E`. -/
def toAlgEquiv : GammaNormed b hA ≃ₙₐ[𝕜] E :=
  { toE b hA with
    map_mul' := fun _ _ ↦ rfl }

/-- Application of `GammaNormed.toAlgEquiv`. -/
@[simp, grind =] theorem toAlgEquiv_apply (x : GammaNormed b hA) :
    (toAlgEquiv b hA x : E) = x := rfl

/-- Inverse application of `GammaNormed.toAlgEquiv`. -/
@[simp, grind =] theorem toAlgEquiv_symm_apply (x : E) :
    ((toAlgEquiv b hA).symm x : GammaNormed b hA) = x := rfl

/-- The norm on `GammaNormed b hA` is `gammaNorm b`. -/
@[simp, grind =] theorem norm_eq_gammaNorm (x : GammaNormed b hA) :
    ‖x‖ = gammaNorm b (toE b hA x) := rfl

/-- Over a complete nontrivially normed field `𝕜`, `GammaNormed b hA` is complete. -/
instance instCompleteSpace [CompleteSpace 𝕜] : CompleteSpace (GammaNormed b hA) :=
  have : FiniteDimensional 𝕜 (GammaNormed b hA) :=
    (b.map (toE b hA).symm).finiteDimensional_of_finite
  FiniteDimensional.completeSpace 𝕜 (GammaNormed b hA)

/-- Multiplication on `GammaNormed b hA` is jointly continuous. -/
instance instContinuousMul [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] :
    ContinuousMul (GammaNormed b hA) := by
  have hγ : 0 < gammaConst b := lt_of_le_of_ne (gammaConst_nonneg b)
    (Ne.symm fun h0 ↦ hA ((gammaConst_eq_zero_iff b).mp h0))
  let C : ℝ :=
    (gammaConst b)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, gammaNorm b (b i * b j)
  have hbound : ∀ x y : GammaNormed b hA, ‖x * y‖ ≤ C * ‖x‖ * ‖y‖ := by
    intro x y
    let x' : E := toE b hA x
    let y' : E := toE b hA y
    have hmul : (x' * y') = ∑ i : Fin n, ∑ j : Fin n,
        (b.repr x' i * b.repr y' j) • (b i * b j) := by
      conv_lhs => rw [← b.sum_repr x', ← b.sum_repr y']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hsum_le : ∀ (s : Finset (Fin n)) (f : Fin n → E),
        gammaNorm b (∑ i ∈ s, f i) ≤ ∑ i ∈ s, gammaNorm b (f i) := by
      classical
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        exact (gammaNorm_add_le b _ _).trans (add_le_add le_rfl ih)
    simp only [norm_eq_gammaNorm, toE_apply]
    change gammaNorm b (x' * y') ≤ C * gammaNorm b x' * gammaNorm b y'
    rw [hmul]
    calc
      gammaNorm b (∑ i : Fin n, ∑ j : Fin n, (b.repr x' i * b.repr y' j) • (b i * b j))
          ≤ ∑ i : Fin n, gammaNorm b (∑ j : Fin n,
              (b.repr x' i * b.repr y' j) • (b i * b j)) := hsum_le _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            gammaNorm b ((b.repr x' i * b.repr y' j) • (b i * b j)) :=
          Finset.sum_le_sum fun i _ ↦ hsum_le _ _
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (‖b.repr x' i‖ * ‖b.repr y' j‖) * gammaNorm b (b i * b j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [gammaNorm_smul, norm_mul]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            (((gammaConst b)⁻¹ * gammaNorm b x') * ((gammaConst b)⁻¹ * gammaNorm b y')) *
              gammaNorm b (b i * b j) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (gammaNorm_nonneg b _)
          have hxi : ‖b.repr x' i‖ ≤ (gammaConst b)⁻¹ * gammaNorm b x' := by
            rw [inv_mul_eq_div, le_div_iff₀ hγ, mul_comm]
            exact gammaConst_mul_norm_repr_le_gammaNorm b x' i
          have hyj : ‖b.repr y' j‖ ≤ (gammaConst b)⁻¹ * gammaNorm b y' := by
            rw [inv_mul_eq_div, le_div_iff₀ hγ, mul_comm]
            exact gammaConst_mul_norm_repr_le_gammaNorm b y' j
          refine mul_le_mul hxi hyj (norm_nonneg _)
            (mul_nonneg (inv_nonneg.mpr (gammaConst_nonneg b)) (gammaNorm_nonneg b x'))
      _ = C * gammaNorm b x' * gammaNorm b y' := by
          simp only [← Finset.mul_sum, C]
          ring
  have hbil : IsBoundedBilinearMap 𝕜 (fun p : GammaNormed b hA × GammaNormed b hA ↦ p.1 * p.2) :=
    { add_left := fun x₁ x₂ y ↦ add_mul x₁ x₂ y
      smul_left := fun c x y ↦ smul_mul_assoc c x y
      add_right := fun x y₁ y₂ ↦ mul_add x y₁ y₂
      smul_right := fun c x y ↦ mul_smul_comm c x y
      bound := ⟨max C 1, by positivity, fun x y ↦ (hbound x y).trans <| by
        gcongr
        exact le_max_left C 1⟩ }
  exact ⟨hbil.continuous⟩

end Instances

end GammaNormed

/-- Submultiplicativity of the norm in `GammaNormed b hA` when `b` is a natural basis. -/
theorem gammaNormed_norm_mul_le {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    (b : Module.Basis (Fin n) 𝕜 E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : EvolutionAlgebra.structureMatrix b ≠ 0) (x y : GammaNormed b hA) :
    ‖x * y‖ ≤ ‖x‖ * ‖y‖ :=
  gammaNorm_mul_le b hb (GammaNormed.toE b hA x) (GammaNormed.toE b hA y)

/-- Continuous linear endomorphism on `GammaNormed b hA` induced by `f : E →ₗ[𝕜] E`. -/
noncomputable def gammaCLM {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E)
    (hA : EvolutionAlgebra.structureMatrix b ≠ 0) (f : E →ₗ[𝕜] E) :
    GammaNormed b hA →L[𝕜] GammaNormed b hA :=
  let f' : GammaNormed b hA →ₗ[𝕜] GammaNormed b hA :=
    (GammaNormed.toE b hA).symm.toLinearMap.comp (f.comp (GammaNormed.toE b hA).toLinearMap)
  have hγ : 0 < gammaConst b := lt_of_le_of_ne (gammaConst_nonneg b)
    (Ne.symm fun h0 ↦ hA ((gammaConst_eq_zero_iff b).mp h0))
  f'.mkContinuous ((gammaConst b)⁻¹ * ∑ i : Fin n, gammaNorm b (f (b i))) fun x ↦ by
    let x' : E := GammaNormed.toE b hA x
    have hfx : f' x = ∑ i : Fin n, b.repr x' i • (GammaNormed.toE b hA).symm (f (b i)) := by
      change (GammaNormed.toE b hA).symm (f x') = _
      conv_lhs => rw [← b.sum_repr x']
      simp only [map_sum, map_smul]
    have hsum_le : ∀ (s : Finset (Fin n)) (g : Fin n → GammaNormed b hA),
        ‖∑ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖g i‖ := fun s g ↦ norm_sum_le s g
    rw [hfx]
    refine (hsum_le Finset.univ _).trans ?_
    calc
      ∑ i : Fin n, ‖b.repr x' i • (GammaNormed.toE b hA).symm (f (b i))‖
          = ∑ i : Fin n, ‖b.repr x' i‖ * gammaNorm b (f (b i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul]
            rfl
      _ ≤ ∑ i : Fin n, ((gammaConst b)⁻¹ * ‖x‖) * gammaNorm b (f (b i)) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (gammaNorm_nonneg b _)
            rw [inv_mul_eq_div, le_div_iff₀ hγ, mul_comm]
            exact gammaConst_mul_norm_repr_le_gammaNorm b x' i
      _ = ((gammaConst b)⁻¹ * ∑ i : Fin n, gammaNorm b (f (b i))) * ‖x‖ := by
            rw [← Finset.mul_sum]
            ring

/-- Evaluation of `gammaCLM b hA f`. -/
@[simp, grind =] theorem gammaCLM_apply {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E)
    (hA : EvolutionAlgebra.structureMatrix b ≠ 0) (f : E →ₗ[𝕜] E) (x : GammaNormed b hA) :
    gammaCLM b hA f x = (GammaNormed.toE b hA).symm (f (GammaNormed.toE b hA x)) := rfl

/-- `gammaCLM b hA` preserves addition. -/
@[simp] theorem gammaCLM_add {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E)
    (hA : EvolutionAlgebra.structureMatrix b ≠ 0) (f g : E →ₗ[𝕜] E) :
    gammaCLM b hA (f + g) = gammaCLM b hA f + gammaCLM b hA g := by
  ext x
  change (GammaNormed.toE b hA).symm ((f + g) (GammaNormed.toE b hA x)) =
    (GammaNormed.toE b hA).symm (f (GammaNormed.toE b hA x)) +
      (GammaNormed.toE b hA).symm (g (GammaNormed.toE b hA x))
  exact congrArg (GammaNormed.toE b hA).symm (LinearMap.add_apply f g (GammaNormed.toE b hA x))

/-- `gammaCLM b hA` preserves negation. -/
@[simp] theorem gammaCLM_neg {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E)
    (hA : EvolutionAlgebra.structureMatrix b ≠ 0) (f : E →ₗ[𝕜] E) :
    gammaCLM b hA (-f) = -gammaCLM b hA f := by
  ext x
  change (GammaNormed.toE b hA).symm ((-f) (GammaNormed.toE b hA x)) =
    -(GammaNormed.toE b hA).symm (f (GammaNormed.toE b hA x))
  exact congrArg (GammaNormed.toE b hA).symm (LinearMap.neg_apply f (GammaNormed.toE b hA x))

/-- `gammaCLM b hA` preserves scalar multiplication. -/
@[simp] theorem gammaCLM_smul {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E)
    (hA : EvolutionAlgebra.structureMatrix b ≠ 0) (c : 𝕜) (f : E →ₗ[𝕜] E) :
    gammaCLM b hA (c • f) = c • gammaCLM b hA f := by
  ext x
  change (GammaNormed.toE b hA).symm ((c • f) (GammaNormed.toE b hA x)) =
    c • (GammaNormed.toE b hA).symm (f (GammaNormed.toE b hA x))
  exact congrArg (GammaNormed.toE b hA).symm (LinearMap.smul_apply c f (GammaNormed.toE b hA x))

/-- In dimension `n = 1`, any nilpotent evolution algebra has `structureMatrix b = 0`,
`gammaConst b = 0`, and identically zero `gammaNorm b`. -/
theorem gammaConst_eq_zero_of_isNilpotent_fin_one {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    (b : Module.Basis (Fin 1) 𝕜 E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hnil : NonAssocAlgebra.IsNilpotent 𝕜 E) :
    EvolutionAlgebra.structureMatrix b = 0 ∧ gammaConst b = 0 ∧ ∀ x : E, gammaNorm b x = 0 := by
  have hbot : NonAssocAlgebra.lowerPower 𝕜 E 2 = ⊥ := by
    have h := EvolutionAlgebra.lowerPower_eq_bot_of_isNilpotent b hb hnil (by simp)
    simpa using h
  rw [NonAssocAlgebra.lowerPower_two] at hbot
  have hmul0 : b 0 * b 0 = 0 :=
    (Submodule.mem_bot 𝕜).mp (hbot ▸ NonAssocAlgebra.mul_mem_squareSubmodule (b 0) (b 0))
  have hA0 : EvolutionAlgebra.structureMatrix b = 0 := by
    ext i j
    rcases Subsingleton.elim i 0 with rfl
    rcases Subsingleton.elim j 0 with rfl
    simp [EvolutionAlgebra.structureMatrix_apply, hmul0]
  have hγ0 : gammaConst b = 0 := (gammaConst_eq_zero_iff b).mpr hA0
  refine ⟨hA0, hγ0, fun x ↦ ?_⟩
  rw [gammaNorm_def, hγ0, zero_mul]

/-- The 1-dimensional zero evolution algebra `OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ)` is
nilpotent of index `2` with `rank = 0 = 1 - 1`. -/
theorem isNilpotent_ofMatrix_zero_fin_one :
    NonAssocAlgebra.IsNilpotent ℝ (EvolutionAlgebra.OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      NonAssocAlgebra.IsNilpotentOfIndex ℝ
        (EvolutionAlgebra.OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ)) 2 ∧
      (EvolutionAlgebra.structureMatrix
        (EvolutionAlgebra.stdBasis (0 : Matrix (Fin 1) (Fin 1) ℝ))).rank = 1 - 1 := by
  have hbot2 : NonAssocAlgebra.lowerPower ℝ
      (EvolutionAlgebra.OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ)) 2 = ⊥ := by
    refine le_bot_iff.mp ?_
    rw [NonAssocAlgebra.lowerPower_two, NonAssocAlgebra.squareSubmodule_def,
      NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _
    rw [Submodule.mem_bot]
    funext j
    simp [EvolutionAlgebra.ofMatrix_zero_apply]
  have hnil : NonAssocAlgebra.IsNilpotent ℝ
      (EvolutionAlgebra.OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ)) := ⟨2, by omega, hbot2⟩
  have hne1 : NonAssocAlgebra.lowerPower ℝ
      (EvolutionAlgebra.OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ)) 1 ≠ ⊥ := by
    rw [NonAssocAlgebra.lowerPower_one]
    intro htop
    have h0 : EvolutionAlgebra.stdBasis (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 0 :=
      (Submodule.mem_bot ℝ).mp (htop ▸ Submodule.mem_top)
    exact (EvolutionAlgebra.stdBasis _).ne_zero 0 h0
  refine ⟨hnil, ⟨by omega, hbot2, by simpa using hne1⟩, ?_⟩
  simp

/-- Counterexample showing the necessity of `structureMatrix b ≠ 0` for definiteness of
`gammaNorm`: on `OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ)`, `gammaNorm` vanishes identically and in
particular at the nonzero element `stdBasis 0 0`. -/
theorem gammaNorm_ofMatrix_zero_fin_one_eq_zero :
    gammaConst (EvolutionAlgebra.stdBasis (0 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 ∧
      (∀ x : EvolutionAlgebra.OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ),
        gammaNorm (EvolutionAlgebra.stdBasis (0 : Matrix (Fin 1) (Fin 1) ℝ)) x = 0) ∧
      (EvolutionAlgebra.stdBasis (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 ≠ 0 ∧
        gammaNorm (EvolutionAlgebra.stdBasis (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (EvolutionAlgebra.stdBasis (0 : Matrix (Fin 1) (Fin 1) ℝ) 0) = 0) := by
  have h := gammaConst_eq_zero_of_isNilpotent_fin_one
    (EvolutionAlgebra.stdBasis (0 : Matrix (Fin 1) (Fin 1) ℝ))
    (EvolutionAlgebra.isNaturalBasis_stdBasis _) isNilpotent_ofMatrix_zero_fin_one.1
  exact ⟨h.2.1, h.2.2, (EvolutionAlgebra.stdBasis _).ne_zero 0, h.2.2 _⟩

end GammaNorm

/-! ### 2. Exponentials of bounded and finite-dimensional derivations -/

section DerivationExp

private lemma exists_mul_bound_of_continuousMul {𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B]
    [Mul B] [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [ContinuousMul B] :
    ∃ C : ℝ, ∀ x y : B, ‖x * y‖ ≤ C * ‖x‖ * ‖y‖ := by
  have hcont : ContinuousAt (fun p : B × B ↦ p.1 * p.2) (0, 0) :=
    continuous_mul.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont 1 one_pos
  have h0_left : ∀ z : B, (0 : B) * z = 0 := fun z ↦ by
    simpa using smul_mul_assoc (0 : 𝕜) (0 : B) z
  have h0_right : ∀ z : B, z * (0 : B) = 0 := fun z ↦ by
    simpa using mul_smul_comm (0 : 𝕜) z (0 : B)
  refine ⟨4 / δ ^ 2, fun x y ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; rw [h0_left, norm_zero]; positivity
  by_cases hy : y = 0
  · subst hy; rw [h0_right, norm_zero]; positivity
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let r : ℝ := 2 * ‖x‖ / δ
  let s : ℝ := 2 * ‖y‖ / δ
  have hrpos : 0 < r := by positivity
  have hspos : 0 < s := by positivity
  let a : B := ((r : 𝕜)⁻¹) • x
  let b : B := ((s : 𝕜)⁻¹) • y
  have ha_norm : ‖a‖ < δ := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hrpos]
    have hval : r⁻¹ * ‖x‖ = δ / 2 := by simp only [r]; field_simp
    linarith
  have hb_norm : ‖b‖ < δ := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hspos]
    have hval : s⁻¹ * ‖y‖ = δ / 2 := by simp only [s]; field_simp
    linarith
  have hab : ‖a * b‖ < 1 := by
    have hdist : dist (a, b) (0, 0) < δ := by
      change max (dist a 0) (dist b 0) < δ
      simp only [dist_zero_right]
      exact max_lt ha_norm hb_norm
    have hb1 : dist (a * b) ((0 : B) * (0 : B)) < 1 := hball hdist
    rwa [h0_left, dist_zero_right] at hb1
  have hxy : x * y = ((r : 𝕜) * (s : 𝕜)) • (a * b) := by
    simp only [a, b, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (r : 𝕜) * (s : 𝕜) * ((s : 𝕜)⁻¹ * (r : 𝕜)⁻¹) = 1 := by
      have hr0 : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hrpos.ne'
      have hs0 : (s : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hspos.ne'
      field_simp
    rw [hmul, one_smul]
  rw [hxy, norm_smul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_pos hrpos, abs_of_pos hspos]
  calc
    r * s * ‖a * b‖ ≤ r * s * 1 := mul_le_mul_of_nonneg_left hab.le (by positivity)
    _ = 4 / δ ^ 2 * ‖x‖ * ‖y‖ := by simp only [r, s]; ring

/-- **Exponential of a bounded derivation is multiplicative in any complete normed non-associative
algebra**: if `D : B →L[𝕜] B` satisfies `D (x * y) = D x * y + x * D y`, then
`NormedSpace.exp D (x * y) = NormedSpace.exp D x * NormedSpace.exp D y`. -/
theorem exp_apply_mul_of_derivation_nonAssoc {𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] [Mul B] [LeftDistribClass B] [RightDistribClass B] [IsScalarTower 𝕜 B B]
    [SMulCommClass 𝕜 B B] [ContinuousMul B] [CompleteSpace B] (D : B →L[𝕜] B)
    (hD : ∀ x y : B, D (x * y) = D x * y + x * D y) (x y : B) :
    NormedSpace.exp D (x * y) = NormedSpace.exp D x * NormedSpace.exp D y := by
  obtain ⟨C, hC⟩ := exists_mul_bound_of_continuousMul (𝕜 := 𝕜) (B := B)
  let mulLin : B →ₗ[𝕜] B →ₗ[𝕜] B :=
    LinearMap.mk₂ 𝕜 (· * ·) add_mul smul_mul_assoc mul_add mul_smul_comm
  let M : B →L[𝕜] B →L[𝕜] B := LinearMap.mkContinuousOfExistsBound₂ mulLin ⟨C, hC⟩
  have hM : ∀ a b : B, M a b = a * b := fun _ _ ↦ rfl
  have hE (t : 𝕜) (z : B) :
      HasDerivAt (fun s : 𝕜 ↦ NormedSpace.exp (s • D) z)
        (NormedSpace.exp (t • D) (D z)) t := by
    simpa [ContinuousLinearMap.mul_def] using
      (hasDerivAt_exp_smul_const D t).clm_apply (hasDerivAt_const t z)
  have hcomm (t : 𝕜) (z : B) :
      D (NormedSpace.exp (t • D) z) = NormedSpace.exp (t • D) (D z) := by
    have hc := congrArg (fun S : B →L[𝕜] B ↦ S z) (((Commute.refl D).smul_right t).exp_right)
    simpa [ContinuousLinearMap.mul_def] using hc
  let G : 𝕜 → B := fun t ↦ NormedSpace.exp (t • -D)
    (NormedSpace.exp (t • D) x * NormedSpace.exp (t • D) y)
  have hG (t : 𝕜) : HasDerivAt G 0 t := by
    have hm : HasDerivAt (fun s : 𝕜 ↦ NormedSpace.exp (s • D) x * NormedSpace.exp (s • D) y)
        (NormedSpace.exp (t • D) x * NormedSpace.exp (t • D) (D y) +
          NormedSpace.exp (t • D) (D x) * NormedSpace.exp (t • D) y) t := by
      simpa only [hM] using M.hasDerivAt_of_bilinear (fun _ ↦ hE t x) (fun _ ↦ hE t y)
    convert (hasDerivAt_exp_smul_const (-D) t).clm_apply hm using 1
    simp [ContinuousLinearMap.mul_def, hD, hcomm, add_comm]
    abel
  have hG10 : G 1 = G 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hG t).differentiableAt) (fun t ↦ (hG t).deriv) 1 0
  have hinv : NormedSpace.exp D * NormedSpace.exp (-D) = 1 := by
    let _ : NormedAlgebra ℚ (B →L[𝕜] B) := NormedAlgebra.restrictScalars ℚ 𝕜 _
    rw [← NormedSpace.exp_add_of_commute (Commute.refl D).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  simp only [G, one_smul, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hG10
  have hfinal := congrArg (fun z : B ↦ NormedSpace.exp D z) hG10
  change NormedSpace.exp D (NormedSpace.exp (-D) (NormedSpace.exp D x * NormedSpace.exp D y)) =
    NormedSpace.exp D (x * y) at hfinal
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hinv,
    one_apply_eq_self] at hfinal
  exact hfinal.symm

private lemma toLinearMap_pow_clm {𝕜 B : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B] (T : B →L[𝕜] B) (k : ℕ) :
    ((T ^ k : B →L[𝕜] B) : B →ₗ[𝕜] B) = (T : B →ₗ[𝕜] B) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def, Module.End.mul_eq_comp]
    ext x
    simp [ih]

private lemma rowMatrix_exp_clm {n : ℕ} {𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] [CompleteSpace B] (b : Module.Basis (Fin n) 𝕜 B) (T : B →L[𝕜] B) :
    rowMatrix b (NormedSpace.exp T).toLinearMap =
      NormedSpace.exp (rowMatrix b T.toLinearMap) := by
  have : FiniteDimensional 𝕜 B := b.finiteDimensional_of_finite
  ext i j
  let _ : NormedAlgebra ℚ (B →L[𝕜] B) := NormedAlgebra.restrictScalars ℚ 𝕜 _
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (T ^ k : B →L[𝕜] B))
      (NormedSpace.exp T) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) T
  let φ : (B →L[𝕜] B) →ₗ[𝕜] 𝕜 :=
    { toFun := fun S ↦ b.repr (S (b i)) j
      map_add' := fun S₁ S₂ ↦ by simp
      map_smul' := fun c S ↦ by simp }
  have hcont : Continuous φ :=
    (LinearMap.continuous_of_finiteDimensional (b.coord j)).comp
      (ContinuousLinearMap.apply 𝕜 B (b i)).continuous
  have hφ : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((rowMatrix b T.toLinearMap) ^ k) i j)
      (rowMatrix b (NormedSpace.exp T).toLinearMap i j) := by
    have hmap := hsum.map φ.toAddMonoidHom hcont
    rw [rowMatrix_apply]
    have htarget : φ.toAddMonoidHom (NormedSpace.exp T) =
        b.repr ((NormedSpace.exp T).toLinearMap (b i)) j := rfl
    rw [← htarget]
    refine hmap.congr_fun fun k ↦ ?_
    change _ = φ ((k.factorial⁻¹ : ℚ) • (T ^ k : B →L[𝕜] B))
    rw [map_inv_natCast_smul φ ℚ 𝕜, ← rowMatrix_pow, ← toLinearMap_pow_clm, rowMatrix_apply,
      Rat.smul_def, smul_eq_mul, Rat.cast_inv, Rat.cast_natCast]
    rfl
  exact hφ.unique (Matrix.exp_series_hasSum_exp_apply (rowMatrix b T.toLinearMap) i j)

private lemma toMatrix_exp_clm {n : ℕ} {𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] [CompleteSpace B] (b : Module.Basis (Fin n) 𝕜 B) (T : B →L[𝕜] B) :
    LinearMap.toMatrix b b (NormedSpace.exp T).toLinearMap =
      NormedSpace.exp (LinearMap.toMatrix b b T.toLinearMap) := by
  apply Matrix.transpose_injective
  rw [← rowMatrix_def, ← Matrix.exp_transpose, ← rowMatrix_def]
  exact rowMatrix_exp_clm b T

private def CoordNormed {n : ℕ} {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    (_b : Module.Basis (Fin n) 𝕜 E) : Type _ := Fin n → 𝕜

private noncomputable instance instNormedAddCommGroupCoordNormed {n : ℕ} {𝕜 E : Type*}
    [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) :
    NormedAddCommGroup (CoordNormed b) := inferInstanceAs (NormedAddCommGroup (Fin n → 𝕜))

private noncomputable instance instNormedSpaceCoordNormed {n : ℕ} {𝕜 E : Type*}
    [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) :
    NormedSpace 𝕜 (CoordNormed b) := inferInstanceAs (NormedSpace 𝕜 (Fin n → 𝕜))

private def coordToVec {n : ℕ} {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    {b : Module.Basis (Fin n) 𝕜 E} (x : CoordNormed b) : Fin n → 𝕜 := x

private noncomputable instance instMulCoordNormed {n : ℕ} {𝕜 E : Type*}
    [RCLike 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) :
    Mul (CoordNormed b) where
  mul x y := b.equivFun (b.equivFun.symm (coordToVec x) * b.equivFun.symm (coordToVec y))

private instance instLeftDistribClassCoordNormed {n : ℕ} {𝕜 E : Type*}
    [RCLike 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) :
    LeftDistribClass (CoordNormed b) where
  left_distrib x y z := by
    change b.equivFun (b.equivFun.symm (coordToVec x) *
        b.equivFun.symm (coordToVec y + coordToVec z)) =
      b.equivFun (b.equivFun.symm (coordToVec x) * b.equivFun.symm (coordToVec y)) +
        b.equivFun (b.equivFun.symm (coordToVec x) * b.equivFun.symm (coordToVec z))
    rw [map_add, mul_add, map_add]

private instance instRightDistribClassCoordNormed {n : ℕ} {𝕜 E : Type*}
    [RCLike 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) :
    RightDistribClass (CoordNormed b) where
  right_distrib x y z := by
    change b.equivFun (b.equivFun.symm (coordToVec x + coordToVec y) *
        b.equivFun.symm (coordToVec z)) =
      b.equivFun (b.equivFun.symm (coordToVec x) * b.equivFun.symm (coordToVec z)) +
        b.equivFun (b.equivFun.symm (coordToVec y) * b.equivFun.symm (coordToVec z))
    rw [map_add, add_mul, map_add]

private instance instIsScalarTowerCoordNormed {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E]
    (b : Module.Basis (Fin n) 𝕜 E) : IsScalarTower 𝕜 (CoordNormed b) (CoordNormed b) where
  smul_assoc c x y := by
    change b.equivFun (b.equivFun.symm (c • coordToVec x) *
        b.equivFun.symm (coordToVec y)) =
      c • b.equivFun (b.equivFun.symm (coordToVec x) * b.equivFun.symm (coordToVec y))
    rw [map_smul, smul_mul_assoc, map_smul]

private instance instSMulCommClassCoordNormed {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [SMulCommClass 𝕜 E E]
    (b : Module.Basis (Fin n) 𝕜 E) : SMulCommClass 𝕜 (CoordNormed b) (CoordNormed b) where
  smul_comm c x y := by
    change c • b.equivFun (b.equivFun.symm (coordToVec x) * b.equivFun.symm (coordToVec y)) =
      b.equivFun (b.equivFun.symm (coordToVec x) * b.equivFun.symm (c • coordToVec y))
    rw [map_smul, mul_smul_comm, map_smul]

private noncomputable def coordNormedEquiv {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) :
    CoordNormed b ≃ₗ[𝕜] E := b.equivFun.symm

private lemma coordNormedEquiv_mul {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E)
    (x y : CoordNormed b) :
    coordNormedEquiv b (x * y) = coordNormedEquiv b x * coordNormedEquiv b y :=
  b.equivFun.left_inv _

private instance instCompleteSpaceCoordNormed {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) :
    CompleteSpace (CoordNormed b) := inferInstanceAs (CompleteSpace (Fin n → 𝕜))

private instance instFiniteDimensionalCoordNormed {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E) :
    FiniteDimensional 𝕜 (CoordNormed b) := inferInstanceAs (FiniteDimensional 𝕜 (Fin n → 𝕜))

private instance instContinuousMulCoordNormed {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    (b : Module.Basis (Fin n) 𝕜 E) : ContinuousMul (CoordNormed b) := by
  let C : ℝ := ∑ i : Fin n, ∑ j : Fin n, ‖(b.equivFun (b i * b j) : CoordNormed b)‖
  have hbound : ∀ x y : CoordNormed b, ‖x * y‖ ≤ C * ‖x‖ * ‖y‖ := by
    intro x y
    have hmul : x * y =
        ∑ i : Fin n, ∑ j : Fin n, (x i * y j) • (b.equivFun (b i * b j) : CoordNormed b) := by
      change b.equivFun (b.equivFun.symm (coordToVec x) * b.equivFun.symm (coordToVec y)) = _
      have hx : b.equivFun.symm (coordToVec x) = ∑ i : Fin n, x i • b i :=
        b.equivFun_symm_apply (coordToVec x)
      have hy : b.equivFun.symm (coordToVec y) = ∑ j : Fin n, y j • b j :=
        b.equivFun_symm_apply (coordToVec y)
      rw [hx, hy, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_smul]
    rw [hmul]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i : Fin n, ‖∑ j : Fin n, (x i * y j) • (b.equivFun (b i * b j) : CoordNormed b)‖
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              ‖(x i * y j) • (b.equivFun (b i * b j) : CoordNormed b)‖ :=
            Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (‖x i‖ * ‖y j‖) * ‖(b.equivFun (b i * b j) : CoordNormed b)‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, norm_mul]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            (‖x‖ * ‖y‖) * ‖(b.equivFun (b i * b j) : CoordNormed b)‖ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul (norm_le_pi_norm (coordToVec x) i)
              (norm_le_pi_norm (coordToVec y) j) (norm_nonneg _) (norm_nonneg _)
      _ = C * ‖x‖ * ‖y‖ := by simp only [← Finset.mul_sum, C]; ring
  have hbil : IsBoundedBilinearMap 𝕜 (fun p : CoordNormed b × CoordNormed b ↦ p.1 * p.2) :=
    { add_left := fun x₁ x₂ y ↦ add_mul x₁ x₂ y
      smul_left := fun c x y ↦ smul_mul_assoc c x y
      add_right := fun x y₁ y₂ ↦ mul_add x y₁ y₂
      smul_right := fun c x y ↦ mul_smul_comm c x y
      bound := ⟨max C 1, by positivity, fun x y ↦ (hbound x y).trans <| by
        gcongr; exact le_max_left C 1⟩ }
  exact ⟨hbil.continuous⟩

private lemma matrix_exp_toLin_is_aut {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    (b : Module.Basis (Fin n) 𝕜 E) (D : TauCeti.derivationLieAlgebra 𝕜 E) :
    let f : E →ₗ[𝕜] E :=
      Matrix.toLin b b (NormedSpace.exp (LinearMap.toMatrix b b (D : E →ₗ[𝕜] E)))
    let g : E →ₗ[𝕜] E :=
      Matrix.toLin b b (NormedSpace.exp (-LinearMap.toMatrix b b (D : E →ₗ[𝕜] E)))
    (∀ x : E, g (f x) = x) ∧ (∀ x : E, f (g x) = x) ∧
      (∀ x y : E, f (x * y) = f x * f y) := by
  intro f g
  have hf_inv : g.comp f = LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b g f, LinearMap.toMatrix_id,
      LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin]
    exact Matrix.exp_neg_mul_exp (LinearMap.toMatrix b b (D : E →ₗ[𝕜] E))
  have hg_inv : f.comp g = LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b f g, LinearMap.toMatrix_id,
      LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin]
    exact Matrix.exp_mul_exp_neg (LinearMap.toMatrix b b (D : E →ₗ[𝕜] E))
  refine ⟨fun x ↦ congrArg (fun L : E →ₗ[𝕜] E ↦ L x) hf_inv,
    fun x ↦ congrArg (fun L : E →ₗ[𝕜] E ↦ L x) hg_inv, ?_⟩
  let e : CoordNormed b ≃ₗ[𝕜] E := coordNormedEquiv b
  let D₀ : CoordNormed b →L[𝕜] CoordNormed b :=
    (e.symm.toLinearMap.comp ((D : E →ₗ[𝕜] E).comp e.toLinearMap)).toContinuousLinearMap
  let b' : Module.Basis (Fin n) 𝕜 (CoordNormed b) := b.map e.symm
  have he_mul : ∀ u v : CoordNormed b, e (u * v) = e u * e v := coordNormedEquiv_mul b
  have hD₀_der : ∀ u v : CoordNormed b, D₀ (u * v) = D₀ u * v + u * D₀ v := by
    intro u v
    apply e.injective
    have hD0_apply : ∀ w : CoordNormed b, e (D₀ w) = (D : E →ₗ[𝕜] E) (e w) := fun w ↦ by
      change e (e.symm ((D : E →ₗ[𝕜] E) (e w))) = _
      exact e.apply_symm_apply _
    rw [map_add, hD0_apply, he_mul, he_mul, he_mul, hD0_apply, hD0_apply]
    exact TauCeti.derivationLieAlgebra.leibniz D (e u) (e v)
  have hmat_D₀ : LinearMap.toMatrix b' b' D₀.toLinearMap =
      LinearMap.toMatrix b b (D : E →ₗ[𝕜] E) := by
    ext i j; simp [b', D₀, LinearMap.toMatrix_apply]
  have hexp_mat : LinearMap.toMatrix b' b' (NormedSpace.exp D₀).toLinearMap =
      NormedSpace.exp (LinearMap.toMatrix b b (D : E →ₗ[𝕜] E)) := by
    rw [toMatrix_exp_clm b' D₀, hmat_D₀]
  have hf_eq : ∀ u : CoordNormed b, f (e u) = e (NormedSpace.exp D₀ u) := by
    intro u
    have hcomp : e.symm.toLinearMap.comp (f.comp e.toLinearMap) =
        (NormedSpace.exp D₀).toLinearMap := by
      apply (LinearMap.toMatrix b' b').injective
      rw [hexp_mat]
      have hmat_f : LinearMap.toMatrix b' b' (e.symm.toLinearMap.comp (f.comp e.toLinearMap)) =
          LinearMap.toMatrix b b f := by
        ext i j; simp [b', LinearMap.toMatrix_apply]
      rw [hmat_f]
      exact LinearMap.toMatrix_toLin b b _
    have h1 := congrArg (fun L : CoordNormed b →ₗ[𝕜] CoordNormed b ↦ e (L u)) hcomp
    simpa [e.apply_symm_apply] using h1
  intro x y
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := e.surjective y
  rw [← he_mul u v, hf_eq (u * v),
    exp_apply_mul_of_derivation_nonAssoc D₀ hD₀_der u v, he_mul, hf_eq u, hf_eq v]

/-- **Exponential automorphism of a derivation**: for any finite-dimensional non-associative
`𝕜`-algebra `E` (`𝕜 = ℝ` or `ℂ`) and any derivation `D : TauCeti.derivationLieAlgebra 𝕜 E`,
`expAut 𝕜 D : E ≃ₙₐ[𝕜] E` is the algebra automorphism `exp(D)`. -/
@[no_expose] noncomputable def expAut (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E]
    [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E]
    (D : TauCeti.derivationLieAlgebra 𝕜 E) : E ≃ₙₐ[𝕜] E :=
  let b := Module.finBasis 𝕜 E
  let M := LinearMap.toMatrix b b (D : E →ₗ[𝕜] E)
  let f : E →ₗ[𝕜] E := Matrix.toLin b b (NormedSpace.exp M)
  let g : E →ₗ[𝕜] E := Matrix.toLin b b (NormedSpace.exp (-M))
  have h := matrix_exp_toLin_is_aut b D
  { toFun := f
    invFun := g
    left_inv := h.1
    right_inv := h.2.1
    map_add' := f.map_add
    map_smul' := f.map_smul
    map_mul' := h.2.2 }

/-- The matrix of `expAut 𝕜 D` in any basis `b : Module.Basis (Fin n) 𝕜 E` is
`NormedSpace.exp (LinearMap.toMatrix b b (D : E →ₗ[𝕜] E))`. -/
theorem toMatrix_expAut {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E]
    [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E]
    (b : Module.Basis (Fin n) 𝕜 E) (D : TauCeti.derivationLieAlgebra 𝕜 E) :
    LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 D)).toLinearMap =
      NormedSpace.exp (LinearMap.toMatrix b b (D : E →ₗ[𝕜] E)) := by
  let b₀ := Module.finBasis 𝕜 E
  let e : CoordNormed b₀ ≃ₗ[𝕜] E := coordNormedEquiv b₀
  let D₀ : CoordNormed b₀ →L[𝕜] CoordNormed b₀ :=
    (e.symm.toLinearMap.comp ((D : E →ₗ[𝕜] E).comp e.toLinearMap)).toContinuousLinearMap
  let b₀' : Module.Basis (Fin (Module.finrank 𝕜 E)) 𝕜 (CoordNormed b₀) := b₀.map e.symm
  let b' : Module.Basis (Fin n) 𝕜 (CoordNormed b₀) := b.map e.symm
  have hD₀_mat₀ : LinearMap.toMatrix b₀' b₀' D₀.toLinearMap =
      LinearMap.toMatrix b₀ b₀ (D : E →ₗ[𝕜] E) := by
    ext i j; simp [b₀', D₀, LinearMap.toMatrix_apply]
  have hD₀_mat : LinearMap.toMatrix b' b' D₀.toLinearMap =
      LinearMap.toMatrix b b (D : E →ₗ[𝕜] E) := by
    ext i j; simp [b', D₀, LinearMap.toMatrix_apply]
  have hconj : e.symm.toLinearMap.comp
      ((NonAssocAlgebra.toLinearEquiv (expAut 𝕜 D)).toLinearMap.comp e.toLinearMap) =
      (NormedSpace.exp D₀).toLinearMap := by
    apply (LinearMap.toMatrix b₀' b₀').injective
    rw [toMatrix_exp_clm b₀' D₀, hD₀_mat₀]
    have hexp_b₀ :
        LinearMap.toMatrix b₀ b₀ (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 D)).toLinearMap =
          NormedSpace.exp (LinearMap.toMatrix b₀ b₀ (D : E →ₗ[𝕜] E)) := by
      change LinearMap.toMatrix b₀ b₀
        (Matrix.toLin b₀ b₀ (NormedSpace.exp (LinearMap.toMatrix b₀ b₀ (D : E →ₗ[𝕜] E)))) = _
      exact LinearMap.toMatrix_toLin b₀ b₀ _
    rw [← hexp_b₀]
    ext i j; simp [b₀', LinearMap.toMatrix_apply]
  have hmat_eq : LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 D)).toLinearMap =
      LinearMap.toMatrix b' b' (NormedSpace.exp D₀).toLinearMap := by
    rw [← hconj]; ext i j; simp [b', LinearMap.toMatrix_apply]
  rw [hmat_eq, toMatrix_exp_clm b' D₀, hD₀_mat]

/-- The row matrix of `expAut 𝕜 D` in any basis `b : Module.Basis (Fin n) 𝕜 E` is
`NormedSpace.exp (rowMatrix b (D : E →ₗ[𝕜] E))`. -/
theorem rowMatrix_expAut {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E]
    [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E]
    (b : Module.Basis (Fin n) 𝕜 E) (D : TauCeti.derivationLieAlgebra 𝕜 E) :
    rowMatrix b (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 D)).toLinearMap =
      NormedSpace.exp (rowMatrix b (D : E →ₗ[𝕜] E)) := by
  rw [rowMatrix_def, toMatrix_expAut b D, ← Matrix.exp_transpose, ← rowMatrix_def]

/-- Coordinate expansion of `expAut 𝕜 D (b i)` in terms of `NormedSpace.exp (rowMatrix b D)`. -/
theorem expAut_repr_basis {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E]
    [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E]
    (b : Module.Basis (Fin n) 𝕜 E) (D : TauCeti.derivationLieAlgebra 𝕜 E) (i j : Fin n) :
    b.repr (expAut 𝕜 D (b i)) j = NormedSpace.exp (rowMatrix b (D : E →ₗ[𝕜] E)) i j := by
  have h := congrFun (congrFun (rowMatrix_expAut b D) i) j
  simpa [rowMatrix_apply] using h

/-- Expansion of `expAut 𝕜 D (b i)` along a basis `b`. -/
theorem expAut_basis {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E]
    [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E]
    (b : Module.Basis (Fin n) 𝕜 E) (D : TauCeti.derivationLieAlgebra 𝕜 E) (i : Fin n) :
    expAut 𝕜 D (b i) = ∑ j : Fin n, NormedSpace.exp (rowMatrix b (D : E →ₗ[𝕜] E)) i j • b j := by
  rw [← rowMatrix_expAut b D]
  exact rowMatrix_basis b (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 D)).toLinearMap i

/-- Agreement of `expAut 𝕜 D` with the operator exponential in the `‖·‖_γ` Banach algebra
`GammaNormed b hA`. -/
theorem gammaNormed_exp_eq_expAut {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E]
    [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E]
    (b : Module.Basis (Fin n) 𝕜 E) (hA : EvolutionAlgebra.structureMatrix b ≠ 0)
    (D : TauCeti.derivationLieAlgebra 𝕜 E) (x : GammaNormed b hA) :
    GammaNormed.toE b hA (NormedSpace.exp (gammaCLM b hA (D : E →ₗ[𝕜] E)) x) =
      expAut 𝕜 D (GammaNormed.toE b hA x) := by
  let b' : Module.Basis (Fin n) 𝕜 (GammaNormed b hA) :=
    b.map (GammaNormed.toE b hA).symm
  have hrow : rowMatrix b' (NormedSpace.exp (gammaCLM b hA (D : E →ₗ[𝕜] E))).toLinearMap =
      rowMatrix b (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 D)).toLinearMap := by
    rw [rowMatrix_exp_clm b' _, rowMatrix_expAut b D]
    congr 1
  have hlin : ((GammaNormed.toE b hA).toLinearMap.comp
        ((NormedSpace.exp (gammaCLM b hA (D : E →ₗ[𝕜] E))).toLinearMap.comp
          (GammaNormed.toE b hA).symm.toLinearMap)) =
      (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 D)).toLinearMap := by
    apply rowMatrix_injective b
    rw [← hrow]
    ext i j
    simp only [rowMatrix_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, b',
      Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm]
  have hx := congrArg (fun L : E →ₗ[𝕜] E ↦ L (GammaNormed.toE b hA x)) hlin
  change GammaNormed.toE b hA (NormedSpace.exp (gammaCLM b hA (D : E →ₗ[𝕜] E))
      ((GammaNormed.toE b hA).symm (GammaNormed.toE b hA x))) =
    expAut 𝕜 D (GammaNormed.toE b hA x) at hx
  simpa only [(GammaNormed.toE b hA).symm_apply_apply] using hx

/-- Symmetric form of `gammaNormed_exp_eq_expAut`. -/
theorem expAut_apply_eq_gammaNormed {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [FiniteDimensional 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E)
    (hA : EvolutionAlgebra.structureMatrix b ≠ 0)
    (D : TauCeti.derivationLieAlgebra 𝕜 E) (x : E) :
    (GammaNormed.toE b hA).symm (expAut 𝕜 D x) =
      NormedSpace.exp (gammaCLM b hA (D : E →ₗ[𝕜] E)) ((GammaNormed.toE b hA).symm x) := by
  apply (GammaNormed.toE b hA).injective
  rw [(GammaNormed.toE b hA).apply_symm_apply, gammaNormed_exp_eq_expAut,
    (GammaNormed.toE b hA).apply_symm_apply]

/-- `expAut 𝕜 0 = 1`. -/
@[simp] theorem expAut_zero {𝕜 E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E] :
    expAut 𝕜 (0 : TauCeti.derivationLieAlgebra 𝕜 E) = 1 := by
  ext x
  let b := Module.finBasis 𝕜 E
  have hlin : (NonAssocAlgebra.toLinearEquiv
      (expAut 𝕜 (0 : TauCeti.derivationLieAlgebra 𝕜 E))).toLinearMap = LinearMap.id := by
    apply rowMatrix_injective b
    rw [rowMatrix_expAut, rowMatrix_id]
    simp [rowMatrix_zero]
  simpa using congrArg (fun L : E →ₗ[𝕜] E ↦ L x) hlin

/-- Additivity along one-parameter families:
`expAut 𝕜 ((s + t) • D) = expAut 𝕜 (s • D) * expAut 𝕜 (t • D)`. -/
theorem expAut_add_smul {𝕜 E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E]
    (D : TauCeti.derivationLieAlgebra 𝕜 E) (s t : 𝕜) :
    expAut 𝕜 ((s + t) • D) = expAut 𝕜 (s • D) * expAut 𝕜 (t • D) := by
  ext x
  let b := Module.finBasis 𝕜 E
  have hlin : (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 ((s + t) • D))).toLinearMap =
      (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 (s • D))).toLinearMap.comp
        (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 (t • D))).toLinearMap := by
    apply rowMatrix_injective b
    rw [rowMatrix_expAut, rowMatrix_comp, rowMatrix_expAut, rowMatrix_expAut]
    have hsmul : rowMatrix b (((s + t) • D : TauCeti.derivationLieAlgebra 𝕜 E) : E →ₗ[𝕜] E) =
        s • rowMatrix b (D : E →ₗ[𝕜] E) + t • rowMatrix b (D : E →ₗ[𝕜] E) := by
      change rowMatrix b ((s + t) • (D : E →ₗ[𝕜] E)) = _
      rw [add_smul, rowMatrix_add, rowMatrix_smul, rowMatrix_smul]
    have hcomm : Commute (t • rowMatrix b (D : E →ₗ[𝕜] E)) (s • rowMatrix b (D : E →ₗ[𝕜] E)) :=
      ((Commute.refl _).smul_left t).smul_right s
    rw [hsmul, add_comm, Matrix.exp_add_of_commute _ _ hcomm]
    have h1 : rowMatrix b ((t • D : TauCeti.derivationLieAlgebra 𝕜 E) : E →ₗ[𝕜] E) =
        t • rowMatrix b (D : E →ₗ[𝕜] E) := by
      change rowMatrix b (t • (D : E →ₗ[𝕜] E)) = _
      exact rowMatrix_smul b t (D : E →ₗ[𝕜] E)
    have h2 : rowMatrix b ((s • D : TauCeti.derivationLieAlgebra 𝕜 E) : E →ₗ[𝕜] E) =
        s • rowMatrix b (D : E →ₗ[𝕜] E) := by
      change rowMatrix b (s • (D : E →ₗ[𝕜] E)) = _
      exact rowMatrix_smul b s (D : E →ₗ[𝕜] E)
    rw [h1, h2]
  simpa [NonUnitalAlgEquiv.mul_apply] using congrArg (fun L : E →ₗ[𝕜] E ↦ L x) hlin

/-- `expAut 𝕜 (-D) = (expAut 𝕜 D)⁻¹`. -/
@[simp] theorem expAut_neg {𝕜 E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E]
    (D : TauCeti.derivationLieAlgebra 𝕜 E) :
    expAut 𝕜 (-D) = (expAut 𝕜 D)⁻¹ := by
  rw [eq_comm, inv_eq_iff_mul_eq_one]
  calc
    expAut 𝕜 D * expAut 𝕜 (-D) = expAut 𝕜 ((1 : 𝕜) • D) * expAut 𝕜 ((-1 : 𝕜) • D) := by simp
    _ = expAut 𝕜 (((1 : 𝕜) + (-1 : 𝕜)) • D) := (expAut_add_smul D 1 (-1)).symm
    _ = 1 := by simp

/-- `(expAut 𝕜 D).symm = expAut 𝕜 (-D)`. -/
theorem expAut_symm_eq {𝕜 E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E]
    (D : TauCeti.derivationLieAlgebra 𝕜 E) :
    (expAut 𝕜 D).symm = expAut 𝕜 (-D) :=
  (expAut_neg D).symm

/-- Additivity for commuting derivations: if `⁅D₁, D₂⁆ = 0`, then
`expAut 𝕜 (D₁ + D₂) = expAut 𝕜 D₁ * expAut 𝕜 D₂`. -/
theorem expAut_add_of_commute {𝕜 E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E]
    {D₁ D₂ : TauCeti.derivationLieAlgebra 𝕜 E} (hcomm : ⁅D₁, D₂⁆ = 0) :
    expAut 𝕜 (D₁ + D₂) = expAut 𝕜 D₁ * expAut 𝕜 D₂ := by
  ext x
  let b := Module.finBasis 𝕜 E
  have hcomp : (D₁ : E →ₗ[𝕜] E).comp (D₂ : E →ₗ[𝕜] E) =
      (D₂ : E →ₗ[𝕜] E).comp (D₁ : E →ₗ[𝕜] E) := by
    have h0 : ((⁅D₁, D₂⁆ : TauCeti.derivationLieAlgebra 𝕜 E) : E →ₗ[𝕜] E) = 0 :=
      congrArg (fun D : TauCeti.derivationLieAlgebra 𝕜 E ↦ (D : E →ₗ[𝕜] E)) hcomm
    ext z
    have hz := congrArg (fun L : E →ₗ[𝕜] E ↦ L z) h0
    change (D₁ : E →ₗ[𝕜] E) ((D₂ : E →ₗ[𝕜] E) z) -
      (D₂ : E →ₗ[𝕜] E) ((D₁ : E →ₗ[𝕜] E) z) = 0 at hz
    exact sub_eq_zero.mp hz
  have hmat_comm : Commute (rowMatrix b (D₂ : E →ₗ[𝕜] E)) (rowMatrix b (D₁ : E →ₗ[𝕜] E)) := by
    change rowMatrix b (D₂ : E →ₗ[𝕜] E) * rowMatrix b (D₁ : E →ₗ[𝕜] E) =
      rowMatrix b (D₁ : E →ₗ[𝕜] E) * rowMatrix b (D₂ : E →ₗ[𝕜] E)
    rw [← rowMatrix_comp, ← rowMatrix_comp, hcomp]
  have hlin : (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 (D₁ + D₂))).toLinearMap =
      (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 D₁)).toLinearMap.comp
        (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 D₂)).toLinearMap := by
    apply rowMatrix_injective b
    rw [rowMatrix_expAut, rowMatrix_comp, rowMatrix_expAut, rowMatrix_expAut]
    have hadd : rowMatrix b (((D₁ + D₂ : TauCeti.derivationLieAlgebra 𝕜 E) : E →ₗ[𝕜] E)) =
        rowMatrix b (D₁ : E →ₗ[𝕜] E) + rowMatrix b (D₂ : E →ₗ[𝕜] E) := by
      change rowMatrix b ((D₁ : E →ₗ[𝕜] E) + (D₂ : E →ₗ[𝕜] E)) = _
      exact rowMatrix_add b _ _
    rw [hadd, add_comm]
    exact Matrix.exp_add_of_commute _ _ hmat_comm
  simpa [NonUnitalAlgEquiv.mul_apply] using congrArg (fun L : E →ₗ[𝕜] E ↦ L x) hlin

/-- When `D ^ 2 = 0`, `expAut 𝕜 D x = x + D x`. -/
theorem expAut_eq_one_add_of_sq_eq_zero {𝕜 E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E]
    [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E]
    (D : TauCeti.derivationLieAlgebra 𝕜 E)
    (hsq : (D : E →ₗ[𝕜] E) ^ 2 = 0) (x : E) :
    expAut 𝕜 D x = x + (D : E →ₗ[𝕜] E) x := by
  let b := Module.finBasis 𝕜 E
  have hmat2 : (rowMatrix b (D : E →ₗ[𝕜] E)) ^ 2 = 0 := by
    rw [← rowMatrix_pow, hsq, rowMatrix_zero]
  have hpow : ∀ m : ℕ, 2 ≤ m → (rowMatrix b (D : E →ₗ[𝕜] E)) ^ m = 0 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_add, hmat2, mul_zero]
  have hexp_mat : NormedSpace.exp (rowMatrix b (D : E →ₗ[𝕜] E)) =
      1 + rowMatrix b (D : E →ₗ[𝕜] E) := by
    ext i j
    have hsum := Matrix.exp_series_hasSum_exp_apply (rowMatrix b (D : E →ₗ[𝕜] E)) i j
    have hfin : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
          ((rowMatrix b (D : E →ₗ[𝕜] E)) ^ k) i j)
        ((1 + rowMatrix b (D : E →ₗ[𝕜] E)) i j) := by
      have h01 : (∑ k ∈ Finset.range 2, (k.factorial⁻¹ : ℚ) •
          ((rowMatrix b (D : E →ₗ[𝕜] E)) ^ k) i j) =
          (1 + rowMatrix b (D : E →ₗ[𝕜] E)) i j := by
        simp [Finset.sum_range_succ]
      rw [← h01]
      refine hasSum_sum_of_ne_finset_zero (s := Finset.range 2) fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk2 : 2 ≤ k := by omega
      simp [hpow k hk2]
    exact hsum.unique hfin
  have hlin : (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 D)).toLinearMap =
      LinearMap.id + (D : E →ₗ[𝕜] E) := by
    apply rowMatrix_injective b
    rw [rowMatrix_expAut, hexp_mat, rowMatrix_add, rowMatrix_id]
  simpa using congrArg (fun L : E →ₗ[𝕜] E ↦ L x) hlin

/-- The subset `exp(Der(E)) ⊆ Aut(E)` of exponentials of derivations. -/
noncomputable def expDerSet (𝕜 E : Type*) [RCLike 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E] : Set (E ≃ₙₐ[𝕜] E) :=
  Set.range (expAut 𝕜 (E := E))

/-- Definitional unfolding of `expDerSet`. -/
theorem expDerSet_def (𝕜 E : Type*) [RCLike 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E] :
    expDerSet 𝕜 E = Set.range (expAut 𝕜 (E := E)) := rfl

/-- Membership characterization for `expDerSet`. -/
@[simp, grind =] theorem mem_expDerSet_iff {𝕜 E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E]
    [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E]
    (φ : E ≃ₙₐ[𝕜] E) :
    φ ∈ expDerSet 𝕜 E ↔ ∃ D : TauCeti.derivationLieAlgebra 𝕜 E, expAut 𝕜 D = φ := Iff.rfl

/-- The identity automorphism lies in `expDerSet 𝕜 E`. -/
theorem one_mem_expDerSet (𝕜 E : Type*) [RCLike 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E] :
    (1 : E ≃ₙₐ[𝕜] E) ∈ expDerSet 𝕜 E := ⟨0, expAut_zero⟩

/-- `expDerSet 𝕜 E` is closed under inversion. -/
theorem inv_mem_expDerSet {𝕜 E : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E] [Module 𝕜 E]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E] [FiniteDimensional 𝕜 E]
    {φ : E ≃ₙₐ[𝕜] E} (hφ : φ ∈ expDerSet 𝕜 E) : φ⁻¹ ∈ expDerSet 𝕜 E := by
  obtain ⟨D, rfl⟩ := hφ; exact ⟨-D, expAut_neg D⟩

/-- Conjugating `expAut 𝕜 D` by an isomorphism `e : E₁ ≃ₙₐ[𝕜] E₂` equals `expAut 𝕜` of the
conjugated derivation. -/
theorem autCongr_expAut {𝕜 E₁ E₂ : Type*} [RCLike 𝕜] [NonUnitalNonAssocRing E₁] [Module 𝕜 E₁]
    [IsScalarTower 𝕜 E₁ E₁] [SMulCommClass 𝕜 E₁ E₁] [FiniteDimensional 𝕜 E₁]
    [NonUnitalNonAssocRing E₂] [Module 𝕜 E₂] [IsScalarTower 𝕜 E₂ E₂] [SMulCommClass 𝕜 E₂ E₂]
    [FiniteDimensional 𝕜 E₂] (e : E₁ ≃ₙₐ[𝕜] E₂) (D : TauCeti.derivationLieAlgebra 𝕜 E₁) :
    NonUnitalAlgEquiv.autCongr e (expAut 𝕜 D) =
      expAut 𝕜 (TauCeti.derivationLieAlgebraCongr (NonAssocAlgebra.toLinearEquiv e)
        (fun x y ↦ map_mul e x y) D) := by
  ext y
  let b₁ := Module.finBasis 𝕜 E₁
  let b₂ := b₁.map (NonAssocAlgebra.toLinearEquiv e)
  let D' := TauCeti.derivationLieAlgebraCongr (NonAssocAlgebra.toLinearEquiv e)
    (fun x y ↦ map_mul e x y) D
  have hrow_D : rowMatrix b₂ (D' : E₂ →ₗ[𝕜] E₂) = rowMatrix b₁ (D : E₁ →ₗ[𝕜] E₁) := by
    ext i j
    rw [rowMatrix_apply, rowMatrix_apply]
    simp only [b₂, Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply]
    have hD' : (D' : E₂ →ₗ[𝕜] E₂) (NonAssocAlgebra.toLinearEquiv e (b₁ i)) =
        NonAssocAlgebra.toLinearEquiv e ((D : E₁ →ₗ[𝕜] E₁) (b₁ i)) := by
      have hc := TauCeti.derivationLieAlgebraCongr_apply (NonAssocAlgebra.toLinearEquiv e)
        (fun x y ↦ map_mul e x y) D (NonAssocAlgebra.toLinearEquiv e (b₁ i))
      simpa using hc
    rw [hD', LinearEquiv.symm_apply_apply]
  have hlin : (NonAssocAlgebra.toLinearEquiv
        (NonUnitalAlgEquiv.autCongr e (expAut 𝕜 D))).toLinearMap =
      (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 D')).toLinearMap := by
    apply rowMatrix_injective b₂
    rw [rowMatrix_expAut b₂ D', hrow_D, ← rowMatrix_expAut b₁ D]
    ext i j; simp [b₂, rowMatrix_apply]
  simpa using congrArg (fun L : E₂ →ₗ[𝕜] E₂ ↦ L y) hlin

/-- Conjugation by an isomorphism `e : E₁ ≃ₙₐ[𝕜] E₂` preserves membership in `expDerSet`. -/
theorem mem_expDerSet_autCongr_iff {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E₁] [Module 𝕜 E₁] [IsScalarTower 𝕜 E₁ E₁] [SMulCommClass 𝕜 E₁ E₁]
    [FiniteDimensional 𝕜 E₁] [NonUnitalNonAssocRing E₂] [Module 𝕜 E₂]
    [IsScalarTower 𝕜 E₂ E₂] [SMulCommClass 𝕜 E₂ E₂] [FiniteDimensional 𝕜 E₂]
    (e : E₁ ≃ₙₐ[𝕜] E₂) (φ : E₁ ≃ₙₐ[𝕜] E₁) :
    NonUnitalAlgEquiv.autCongr e φ ∈ expDerSet 𝕜 E₂ ↔ φ ∈ expDerSet 𝕜 E₁ := by
  let c := TauCeti.derivationLieAlgebraCongr (NonAssocAlgebra.toLinearEquiv e)
    (fun x y ↦ map_mul e x y)
  constructor
  · rintro ⟨D', hD'⟩
    refine ⟨c.symm D', ?_⟩
    apply (NonUnitalAlgEquiv.autCongr e).injective
    rw [autCongr_expAut, c.apply_symm_apply, hD']
  · rintro ⟨D, rfl⟩; exact ⟨c D, (autCongr_expAut e D).symm⟩

end DerivationExp

/-! ### 3. Differential equation framework -/

section Example1ODE

/-- **ODE solution in `GammaNormed`**: `t ↦ expAut ℝ (t • D) x₀` solves the linear differential
equation `ẋ = D x` with respect to the `‖·‖_γ` Banach algebra norm. -/
theorem hasDerivAt_expAut_smul_gammaNormed {n : ℕ} {E : Type*} [NonUnitalNonAssocRing E]
    [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [FiniteDimensional ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (hA : EvolutionAlgebra.structureMatrix b ≠ 0)
    (D : TauCeti.derivationLieAlgebra ℝ E) (x₀ : E) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (GammaNormed.toE b hA).symm ((expAut ℝ (s • D)) x₀))
      ((GammaNormed.toE b hA).symm ((D : E →ₗ[ℝ] E) ((expAut ℝ (t • D)) x₀))) t := by
  let T : GammaNormed b hA →L[ℝ] GammaNormed b hA := gammaCLM b hA (D : E →ₗ[ℝ] E)
  let y₀ : GammaNormed b hA := (GammaNormed.toE b hA).symm x₀
  have hexp : ∀ s : ℝ, (GammaNormed.toE b hA).symm ((expAut ℝ (s • D)) x₀) =
      NormedSpace.exp (s • T) y₀ := by
    intro s; rw [expAut_apply_eq_gammaNormed b hA (s • D) x₀]; rfl
  simp_rw [hexp]
  have hderiv : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • T) y₀)
      (T (NormedSpace.exp (t • T) y₀)) t := by
    simpa [ContinuousLinearMap.mul_def] using
      (hasDerivAt_exp_smul_const' T t).clm_apply (hasDerivAt_const t y₀)
  convert hderiv using 1
  rw [← hexp t]; rfl

/-- **Coordinate ODE solution for `expAut`**: along any finite basis `b`,
`s ↦ b.equivFun ((expAut 𝕜 (s • D)) x₀)` has derivative `b.equivFun (D ((expAut 𝕜 (t • D)) x₀))`.
-/
theorem hasDerivAt_equivFun_expAut_smul {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [FiniteDimensional 𝕜 E] (b : Module.Basis (Fin n) 𝕜 E)
    (D : TauCeti.derivationLieAlgebra 𝕜 E) (x₀ : E) (t : 𝕜) :
    HasDerivAt (fun s : 𝕜 ↦ (b.equivFun ((expAut 𝕜 (s • D)) x₀) : Fin n → 𝕜))
      (b.equivFun ((D : E →ₗ[𝕜] E) ((expAut 𝕜 (t • D)) x₀))) t := by
  let e : CoordNormed b ≃ₗ[𝕜] E := coordNormedEquiv b
  let T : CoordNormed b →L[𝕜] CoordNormed b :=
    (e.symm.toLinearMap.comp ((D : E →ₗ[𝕜] E).comp e.toLinearMap)).toContinuousLinearMap
  let y₀ : CoordNormed b := b.equivFun x₀
  let b' : Module.Basis (Fin n) 𝕜 (CoordNormed b) := b.map e.symm
  have hexp : ∀ s : 𝕜, (b.equivFun ((expAut 𝕜 (s • D)) x₀) : CoordNormed b) =
      NormedSpace.exp (s • T) y₀ := by
    intro s
    have hrow : rowMatrix b' (NormedSpace.exp (s • T)).toLinearMap =
        rowMatrix b (NonAssocAlgebra.toLinearEquiv (expAut 𝕜 (s • D))).toLinearMap := by
      rw [rowMatrix_exp_clm b' (s • T), rowMatrix_expAut b (s • D)]
      congr 1
      ext i j
      rw [rowMatrix_apply, rowMatrix_apply]
      simp only [b', T, Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
        LinearEquiv.symm_symm, ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
        LinearEquiv.coe_coe, e.apply_symm_apply]
      rw [map_smul, e.apply_symm_apply]; rfl
    have hlin : (NormedSpace.exp (s • T)).toLinearMap =
        e.symm.toLinearMap.comp
          ((NonAssocAlgebra.toLinearEquiv (expAut 𝕜 (s • D))).toLinearMap.comp e.toLinearMap) := by
      apply rowMatrix_injective b'
      rw [hrow]
      ext i j
      simp only [rowMatrix_apply, b', Module.Basis.map_apply, Module.Basis.map_repr,
        LinearEquiv.trans_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
        LinearEquiv.coe_coe, e.apply_symm_apply]
    have hy := congrArg (fun L : CoordNormed b →ₗ[𝕜] CoordNormed b ↦ L y₀) hlin
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hy
    have he_y0 : e y₀ = x₀ := b.equivFun.left_inv x₀
    rw [he_y0] at hy
    exact hy.symm
  simp_rw [hexp]
  have hderiv : HasDerivAt (fun s : 𝕜 ↦ NormedSpace.exp (s • T) y₀)
      (T (NormedSpace.exp (t • T) y₀)) t := by
    simpa [ContinuousLinearMap.mul_def] using
      (hasDerivAt_exp_smul_const' T t).clm_apply (hasDerivAt_const t y₀)
  have hT : T (NormedSpace.exp (t • T) y₀) =
      b.equivFun ((D : E →ₗ[𝕜] E) ((expAut 𝕜 (t • D)) x₀)) := by
    rw [← hexp t]
    change e.symm ((D : E →ₗ[𝕜] E) (e (b.equivFun ((expAut 𝕜 (t • D)) x₀)))) = _
    rw [show e (b.equivFun ((expAut 𝕜 (t • D)) x₀)) = (expAut 𝕜 (t • D)) x₀ from
      b.equivFun.left_inv _]
    rfl
  exact hT ▸ hderiv

/-- **ODE uniqueness in `GammaNormed`**: any continuous curve `x : ℝ → GammaNormed b hA` on
`[0, ∞)` satisfying `ẋ = D x` on `[0, ∞)` is given by `x t = expAut ℝ (t • D) (x 0)`. -/
theorem eq_expAut_smul_of_hasDerivWithinAt_gammaNormed {n : ℕ} {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
    [FiniteDimensional ℝ E] (b : Module.Basis (Fin n) ℝ E)
    (hA : EvolutionAlgebra.structureMatrix b ≠ 0) (D : TauCeti.derivationLieAlgebra ℝ E)
    {x : ℝ → GammaNormed b hA} (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x ((GammaNormed.toE b hA).symm ((D : E →ₗ[ℝ] E)
        (GammaNormed.toE b hA (x t)))) (Set.Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    GammaNormed.toE b hA (x t) = expAut ℝ (t • D) (GammaNormed.toE b hA (x 0)) := by
  let T : GammaNormed b hA →L[ℝ] GammaNormed b hA := gammaCLM b hA (D : E →ₗ[ℝ] E)
  have hsol := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt (A := T)
    hx_cont hx_deriv ht
  have hcongr := congrArg (GammaNormed.toE b hA) hsol
  rw [hcongr]
  change GammaNormed.toE b hA (NormedSpace.exp (gammaCLM b hA ((t • D :
    TauCeti.derivationLieAlgebra ℝ E) : E →ₗ[ℝ] E)) (x 0)) = _
  rw [gammaNormed_exp_eq_expAut]

end Example1ODE

end Papers.arxiv_2207_02684
