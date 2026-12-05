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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Papers.arxiv_2207_02684.ExpDer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal Subgroup Structure and Quotients of `exp(Der(E))`

Formalization of Theorem 4.2, Proposition 4.5, Corollary 4.6, and Proposition 4.7 from *On
$\exp(\mathrm{Der}(E))$ of nilpotent evolution
algebras* (`arXiv:2207.02684`) by Farrukh Mukhamedov, Otabek Khakimov, and Izzat Qaralleh, in
Lean with standard axioms.

## Main declarations

- **Normal subgroup `exp(Der(E)) ◁ Aut(E)` (Theorem 4.2)**: `expDerSubgroupCaseOne`,
  `expDerSubgroupCaseOne_normal`, `expDerMatCaseTwo_mul`, `expDerSubgroupCaseTwoReal`,
  `expDerSubgroupCaseTwoReal_normal`, `not_mul_mem_expDerSet_caseTwo_complex_counterexample`
- **Matrix subgroups `H₁`, `H₂`, `H'₁`, `H'₂` in `GL₂(𝕜)`**: `upperTwistedMat`, `upperTwistedGL`,
  `AutCornerSubgroup`, `AutCornerTorsionSubgroup`, `ExpCornerUnipotentSubgroup`,
  `ExpCornerRealSubgroup`
- **Isomorphisms (Proposition 4.5 & Corollary 4.6)**: `autMulEquivCornerTorsion`,
  `autMulEquivCorner`, `oddRoot`, `odd_two_pow_sub_one`, `autMulEquivH1Real`, `autMulEquivH2Real`,
  `not_nonempty_autMulEquivH2_complex_counterexample`,
  `expDerSubgroupCaseOne_mulEquiv_H1Prime`, `expDerSubgroupCaseTwoReal_mulEquiv_H2Prime`
- **Quotients (Proposition 4.7)**: `rootsOfUnitySubgroup`,
  `quotientExpDer_mulEquiv_rootsOfUnity`, `expRangeSubgroupReal`,
  `quotientExpDer_mulEquiv_unitsModExpReal`

## Source correspondence & errata

- Theorem 4.2 (`\eqref{eq33}`–`\eqref{eq36}`): holds over `ℝ, ℂ` in Case (i) (`I_A ≠ ∅`) and over
  `ℝ` in Case (ii) (`I_A = ∅`); `\eqref{eq34}` has typographical exponents (`e^{2\alpha_k}`,
  `3\alpha_k`) and closure fails over `ℂ` in Case (ii) for `n ≥ 3`.
- Proposition 4.5 & Corollary 4.6: hold over `ℝ` via
  the odd-index root `μ_n = 1/(2^{n-1}-1)`; over `ℂ` (`n = 3, I_A = ∅`), `Aut(E)` has a central
  element of order `3` while `H₂` has trivial center (`Aut(E) ≇ H₂`).
- Proposition 4.7: `Aut(E) / exp(Der(E)) ≃* G` (Case i) and `Aut(E) / exp(Der(E)) ≃* ℝˣ / exp(ℝ)`
  (Case ii over `ℝ`).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2207_02684

/-! ### 1. Normal subgroup `exp(Der(E)) ◁ Aut(E)` (Theorem 4.2) -/

section NormalSubgroup

/-- **Theorem 4.2, Case (i)** (`I_A ≠ ∅`, over any `RCLike` field `ℝ` or `ℂ`):
`exp(Der(E))` as a subgroup of `Aut(E)`. -/
noncomputable def expDerSubgroupCaseOne {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [FiniteDimensional 𝕜 E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) 𝕜 E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty) :
    Subgroup (E ≃ₙₐ[𝕜] E) where
  carrier := expDerSet 𝕜 E
  one_mem' := one_mem_expDerSet 𝕜 E
  inv_mem' hφ := inv_mem_expDerSet hφ
  mul_mem' {φ₁ φ₂} hφ₁ hφ₂ := by
    rw [mem_expDerSet_iff_caseOne hn b hb hA hne] at hφ₁ hφ₂ ⊢
    obtain ⟨β₁, h1⟩ := hφ₁
    obtain ⟨β₂, h2⟩ := hφ₂
    refine ⟨β₂ + β₁, ?_⟩
    rw [autRowMatrix_mul, h1, h2, expDerMatCaseOne_mul hn]

/-- **Theorem 4.2, Case (i)** (`I_A ≠ ∅`): `exp(Der(E))` is a normal subgroup of `Aut(E)`. -/
theorem expDerSubgroupCaseOne_normal {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [FiniteDimensional 𝕜 E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) 𝕜 E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty) :
    (expDerSubgroupCaseOne hn b hb hA hne).Normal where
  conj_mem φ hφ ψ := by
    change NonUnitalAlgEquiv.autCongr ψ φ ∈ expDerSet 𝕜 E
    exact (mem_expDerSet_autCongr_iff ψ φ).mpr hφ

/-- Product formula for Case (ii) exponential normal-form matrices (`\eqref{eq33}`):
`expDerMatCaseTwo A α₂ β₂ * expDerMatCaseTwo A α₁ β₁ =
  expDerMatCaseTwo A (α₁ + α₂) (exp(α₂) * β₁ + β₂ * exp(2^{n-1} α₁))`. -/
theorem expDerMatCaseTwo_mul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝕜) (α₁ β₁ α₂ β₂ : 𝕜) :
    expDerMatCaseTwo A α₂ β₂ * expDerMatCaseTwo A α₁ β₁ =
      expDerMatCaseTwo A (α₁ + α₂)
        (NormedSpace.exp α₂ * β₁ + β₂ * NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α₁)) := by
  ext i j
  rw [Matrix.mul_apply, expDerMatCaseTwo_apply]
  split_ifs with hij h0n hlast
  · subst hij
    rw [Finset.sum_eq_single i]
    · rw [expDerMatCaseTwo_diag, expDerMatCaseTwo_diag, ← NormedSpace.exp_add_of_commute
        (Commute.all _ _)]
      congr 1; ring
    · intro l _ hli
      by_cases hln : l.val = n - 1
      · by_cases hin : i.val = n - 1
        · exact absurd (Fin.ext (by omega)) hli
        · have h0 : expDerMatCaseTwo A α₁ β₁ l i = 0 := by
            simp [expDerMatCaseTwo_apply, hli, hin]
          rw [h0, mul_zero]
      · have h0 : expDerMatCaseTwo A α₂ β₂ i l = 0 := by
          simp [expDerMatCaseTwo_apply, hli.symm, hln]
        rw [h0, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0n.1
    have hjn : j = ⟨n - 1, by omega⟩ := Fin.ext h0n.2
    have h0_ne_last : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [hi0, hjn, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)⟩)]
    have hrest : (∑ l ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨n - 1, by omega⟩,
        expDerMatCaseTwo A α₂ β₂ ⟨0, by omega⟩ l *
          expDerMatCaseTwo A α₁ β₁ l ⟨n - 1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hln : l.val ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
      have hl0 : (⟨0, by omega⟩ : Fin n) ≠ l :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
      have h0 : expDerMatCaseTwo A α₂ β₂ ⟨0, by omega⟩ l = 0 := by
        simp [expDerMatCaseTwo_apply, hl0, hln]
      rw [h0, zero_mul]
    rw [hrest, add_zero, expDerMatCaseTwo_diag, expDerMatCaseTwo_topRight hn,
      expDerMatCaseTwo_topRight hn, expDerMatCaseTwo_diag]
    dsimp; simp only [Nat.cast_one, one_mul]
  · have hjn : j = ⟨n - 1, by omega⟩ := Fin.ext hlast.2.2
    simp only [hjn]
    have hi_ne_last : i ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨hi_ne_last.symm, Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)⟩)]
    have hrest : (∑ l ∈ (Finset.univ.erase i).erase ⟨n - 1, by omega⟩,
        expDerMatCaseTwo A α₂ β₂ i l * expDerMatCaseTwo A α₁ β₁ l ⟨n - 1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hln : l.val ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
      have hil : i ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
      have h0 : expDerMatCaseTwo A α₂ β₂ i l = 0 := by simp [expDerMatCaseTwo_apply, hil, hln]
      rw [h0, zero_mul]
    rw [hrest, add_zero, expDerMatCaseTwo_diag, expDerMatCaseTwo_lastCol A α₁ β₁ hlast.1 hlast.2.1,
      expDerMatCaseTwo_lastCol A α₂ β₂ hlast.1 hlast.2.1, expDerMatCaseTwo_diag]
    have hmul_i : NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α₂) *
        NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α₁) =
        NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * (α₁ + α₂)) := by
      rw [← NormedSpace.exp_add_of_commute (Commute.all _ _)]; congr 1; ring
    have hmul_n : NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α₂) *
        NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α₁) =
        NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * (α₁ + α₂)) := by
      rw [← NormedSpace.exp_add_of_commute (Commute.all _ _)]; congr 1; ring
    dsimp
    calc NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α₂) *
            ((NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α₁) -
              NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α₁)) *
              A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩) +
          (NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α₂) -
            NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α₂)) *
            A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ *
            NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α₁)
        = (NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α₂) *
            NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * α₁) -
          NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α₂) *
            NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * α₁)) *
            A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ := by ring
      _ = (NormedSpace.exp (((2 ^ i.val : ℕ) : 𝕜) * (α₁ + α₂)) -
            NormedSpace.exp (((2 ^ (n - 1) : ℕ) : 𝕜) * (α₁ + α₂))) *
            A ⟨i.val - 1, by omega⟩ ⟨n - 1, by omega⟩ := by rw [hmul_i, hmul_n]
  · have hjn : j.val ≠ n - 1 := by
      intro hjn
      by_cases hi0 : i.val = 0
      · exact h0n ⟨hi0, hjn⟩
      · by_cases hi2 : i.val + 1 < n
        · exact hlast ⟨by omega, hi2, hjn⟩
        · exact hij (Fin.ext (by have := i.isLt; omega))
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : l = j
    · subst hlj
      have h0 : expDerMatCaseTwo A α₂ β₂ i l = 0 := by simp [expDerMatCaseTwo_apply, hij, hjn]
      rw [h0, zero_mul]
    · have h0 : expDerMatCaseTwo A α₁ β₁ l j = 0 := by simp [expDerMatCaseTwo_apply, hlj, hjn]
      rw [h0, mul_zero]

/-- **Theorem 4.2, Case (ii) over `ℝ`** (`I_A = ∅`): `exp(Der(E))` as a subgroup of `Aut(E)`. -/
noncomputable def expDerSubgroupCaseTwoReal {n : ℕ} {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
    [FiniteDimensional ℝ E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) ℝ E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅) :
    Subgroup (E ≃ₙₐ[ℝ] E) where
  carrier := expDerSet ℝ E
  one_mem' := one_mem_expDerSet ℝ E
  inv_mem' hφ := inv_mem_expDerSet hφ
  mul_mem' {φ₁ φ₂} hφ₁ hφ₂ := by
    rw [mem_expDerSet_iff_caseTwo_real hn b hb hA hemp] at hφ₁ hφ₂ ⊢
    obtain ⟨α₁, β₁, h1⟩ := hφ₁
    obtain ⟨α₂, β₂, h2⟩ := hφ₂
    refine ⟨α₁ + α₂,
      NormedSpace.exp α₂ * β₁ + β₂ * NormedSpace.exp (((2 ^ (n - 1) : ℕ) : ℝ) * α₁), ?_⟩
    rw [autRowMatrix_mul, h1, h2, expDerMatCaseTwo_mul hn]

/-- **Theorem 4.2, Case (ii) over `ℝ`**: `exp(Der(E))` is a normal subgroup of `Aut(E)`. -/
theorem expDerSubgroupCaseTwoReal_normal {n : ℕ} {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
    [FiniteDimensional ℝ E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) ℝ E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅) :
    (expDerSubgroupCaseTwoReal hn b hb hA hemp).Normal where
  conj_mem φ hφ ψ := by
    change NonUnitalAlgEquiv.autCongr ψ φ ∈ expDerSet ℝ E
    exact (mem_expDerSet_autCongr_iff ψ φ).mpr hφ

/-- **Complex counterexample to Theorem 4.2**: for the 3-dimensional complex nilpotent evolution
algebra with `a_{12} = a_{23} = 1` and `a_{13} = 0` (`I_A = ∅`, `rank A = 2`), the derivations
`d₁ = d(π i / 3, 1)` and `d₂ = d(π i / 3, 0)` satisfy `exp(d₁) * exp(d₂) ∉ exp(Der(E))`, so
`exp(Der(E))` is not a subgroup of `Aut(E)` over `ℂ`. -/
theorem not_mul_mem_expDerSet_caseTwo_complex_counterexample :
    let A₃ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦
        if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) then 1 else 0
    have : FiniteDimensional ℂ (EvolutionAlgebra.OfMatrix A₃) :=
      (EvolutionAlgebra.stdBasis A₃).finiteDimensional_of_finite
    ∃ φ₁ φ₂ : EvolutionAlgebra.OfMatrix A₃ ≃ₙₐ[ℂ] EvolutionAlgebra.OfMatrix A₃,
      φ₁ ∈ expDerSet ℂ (EvolutionAlgebra.OfMatrix A₃) ∧
      φ₂ ∈ expDerSet ℂ (EvolutionAlgebra.OfMatrix A₃) ∧
      φ₁ * φ₂ ∉ expDerSet ℂ (EvolutionAlgebra.OfMatrix A₃) := by
  intro A₃
  have hfd : FiniteDimensional ℂ (EvolutionAlgebra.OfMatrix A₃) :=
    (EvolutionAlgebra.stdBasis A₃).finiteDimensional_of_finite
  have hnorm : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix
      (EvolutionAlgebra.stdBasis A₃)) := by
    rw [EvolutionAlgebra.structureMatrix_stdBasis]
    exact ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [A₃],
      fun i hi ↦ by fin_cases i <;> [simp [A₃]; simp [A₃]; exact absurd hi (by decide)]⟩
  have hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix
      (EvolutionAlgebra.stdBasis A₃)) = ∅ := by
    rw [EvolutionAlgebra.structureMatrix_stdBasis]
    ext ⟨i, j⟩
    simp only [mem_offSuperdiagSupport_iff, Finset.notMem_empty, iff_false]
    fin_cases i <;> fin_cases j <;> simp [A₃]
  let α₁ : ℂ := ((Real.pi : ℂ) * Complex.I) / 3
  let φ₁ := expAut ℂ (derivationEquivCaseTwo (by omega) (EvolutionAlgebra.stdBasis A₃)
    (EvolutionAlgebra.isNaturalBasis_stdBasis A₃) hnorm hemp (α₁, 1))
  let φ₂ := expAut ℂ (derivationEquivCaseTwo (by omega) (EvolutionAlgebra.stdBasis A₃)
    (EvolutionAlgebra.isNaturalBasis_stdBasis A₃) hnorm hemp (α₁, 0))
  refine ⟨φ₁, φ₂, ⟨_, rfl⟩, ⟨_, rfl⟩, fun hprod ↦ ?_⟩
  rw [mem_expDerSet_iff_caseTwo_rclike (by omega) (EvolutionAlgebra.stdBasis A₃)
    (EvolutionAlgebra.isNaturalBasis_stdBasis A₃) hnorm hemp] at hprod
  obtain ⟨α, β, hαβ⟩ := hprod
  have hrow1 : autRowMatrix (EvolutionAlgebra.stdBasis A₃) φ₁ =
      expDerMatCaseTwo A₃ α₁ (expDerScaleFactor 3 α₁ * 1) := by
    simpa [φ₁, EvolutionAlgebra.structureMatrix_stdBasis] using
      autRowMatrix_expAut_derivationEquivCaseTwo (by omega) (EvolutionAlgebra.stdBasis A₃)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₃) hnorm hemp α₁ 1
  have hrow2 : autRowMatrix (EvolutionAlgebra.stdBasis A₃) φ₂ =
      expDerMatCaseTwo A₃ α₁ (expDerScaleFactor 3 α₁ * 0) := by
    simpa [φ₂, EvolutionAlgebra.structureMatrix_stdBasis] using
      autRowMatrix_expAut_derivationEquivCaseTwo (by omega) (EvolutionAlgebra.stdBasis A₃)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₃) hnorm hemp α₁ 0
  rw [autRowMatrix_mul, hrow1, hrow2, expDerMatCaseTwo_mul (by omega),
    EvolutionAlgebra.structureMatrix_stdBasis] at hαβ
  have h00 := congrFun (congrFun hαβ 0) 0
  have h02 := congrFun (congrFun hαβ 0) 2
  have h02_ne : (0 : Fin 3) ≠ (2 : Fin 3) := by decide
  simp only [expDerMatCaseTwo_apply, pow_zero, Nat.cast_one, one_mul, Fin.val_zero, Fin.val_two,
    ↓reduceIte, h02_ne, and_self, mul_zero, zero_mul, add_zero, mul_one] at h00 h02
  have h2α₁ : α₁ + α₁ = (2 * (Real.pi : ℂ) * Complex.I) / 3 := by dsimp [α₁]; ring
  have hexp_eq : NormedSpace.exp (((2 ^ 2 : ℕ) : ℂ) * α) = NormedSpace.exp α := by
    have h4 : NormedSpace.exp (((2 ^ 2 : ℕ) : ℂ) * α) = (NormedSpace.exp α) ^ 4 := by
      rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_nat_mul]; congr 1
    rw [h4, h00.symm, h2α₁, ← Complex.exp_eq_exp_ℂ, ← Complex.exp_nat_mul]
    have harg : ((4 : ℕ) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I) / 3) =
        (2 * (Real.pi : ℂ) * Complex.I) / 3 + 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hsf : expDerScaleFactor 3 α = 0 := by
    by_cases hα0 : α = 0
    · subst hα0; rw [NormedSpace.exp_zero, h2α₁] at h00
      have hcexp : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) / 3) = 1 := by
        rw [Complex.exp_eq_exp_ℂ]; exact h00
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hcexp
      have hre : 2 * Real.pi / 3 = (m : ℝ) * (2 * Real.pi) := by
        have h1 := congrArg Complex.im hm; simpa using h1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hm_eq : ((2 : ℕ) : ℝ) = ((6 * m : ℤ) : ℝ) := by
        push_cast; exact mul_right_cancel₀ hpi (by linarith)
      have hm_int : (2 : ℤ) = 6 * m := Int.cast_injective (α := ℝ) hm_eq
      omega
    · rw [expDerScaleFactor_of_ne_zero 3 hα0, show 3 - 1 = 2 by omega, hexp_eq, sub_self, zero_div]
  rw [hsf, zero_mul] at h02
  have h1_ne : expDerScaleFactor 3 α₁ ≠ 0 := by
    intro hsf1
    have hmul := expDerScaleFactor_mul_denom (by omega : 2 ≤ 3) α₁
    rw [hsf1, zero_mul, eq_comm, sub_eq_zero, ← Complex.exp_eq_exp_ℂ] at hmul
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hmul
    have hre : 4 * (Real.pi / 3) = Real.pi / 3 + (m : ℝ) * (2 * Real.pi) := by
      have h1 := congrArg Complex.im hm; simpa [α₁] using h1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hm_eq : ((1 : ℕ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
      push_cast; exact mul_right_cancel₀ hpi (by linarith)
    have hm_int : (1 : ℤ) = 2 * m := Int.cast_injective (α := ℝ) hm_eq
    omega
  exact mul_ne_zero (by rw [← Complex.exp_eq_exp_ℂ]; exact Complex.exp_ne_zero _) h1_ne h02

end NormalSubgroup

/-! ### 2. `2 × 2` matrix subgroups `H₁`, `H₂`, `H'₁`, `H'₂` in `GL₂(𝕜)` -/

section CornerSubgroups

/-- Upper-triangular `2 × 2` matrix `[[a, b], [0, c]]`. -/
def upperTwistedMat {𝕜 : Type*} [Zero 𝕜] (a b c : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then a else if i = 0 ∧ j = 1 then b else if i = 1 ∧ j = 1 then c else 0

/-- Definitional unfolding of `upperTwistedMat`. -/
theorem upperTwistedMat_def {𝕜 : Type*} [Zero 𝕜] (a b c : 𝕜) :
    upperTwistedMat a b c = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then a else if i = 0 ∧ j = 1 then b else if i = 1 ∧ j = 1 then c else 0 :=
  rfl

/-- Entrywise evaluation of `upperTwistedMat`. -/
@[simp, grind =] theorem upperTwistedMat_apply {𝕜 : Type*} [Zero 𝕜] (a b c : 𝕜) (i j : Fin 2) :
    upperTwistedMat a b c i j =
      if i = 0 ∧ j = 0 then a else if i = 0 ∧ j = 1 then b else if i = 1 ∧ j = 1 then c else 0 :=
  rfl

/-- `upperTwistedMat 1 0 1 = 1`. -/
@[simp] theorem upperTwistedMat_one {𝕜 : Type*} [Zero 𝕜] [One 𝕜] :
    upperTwistedMat (1 : 𝕜) 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplication of upper-triangular `2 × 2` matrices:
`upperTwistedMat a₁ b₁ c₁ * upperTwistedMat a₂ b₂ c₂ =
  upperTwistedMat (a₁ * a₂) (a₁ * b₂ + b₁ * c₂) (c₁ * c₂)`. -/
theorem upperTwistedMat_mul {𝕜 : Type*} [NonUnitalNonAssocSemiring 𝕜] (a₁ b₁ c₁ a₂ b₂ c₂ : 𝕜) :
    upperTwistedMat a₁ b₁ c₁ * upperTwistedMat a₂ b₂ c₂ =
      upperTwistedMat (a₁ * a₂) (a₁ * b₂ + b₁ * c₂) (c₁ * c₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Invertible `2 × 2` matrix `[[a, b], [0, c]]` in `GL₂(𝕜)` for `ha : a ≠ 0` and `hc : c ≠ 0`. -/
noncomputable def upperTwistedGL {𝕜 : Type*} [Field 𝕜] (a b c : 𝕜) (ha : a ≠ 0) (hc : c ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) 𝕜 where
  val := upperTwistedMat a b c
  inv := upperTwistedMat a⁻¹ (-a⁻¹ * b * c⁻¹) c⁻¹
  val_inv := by
    rw [upperTwistedMat_mul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hc, ← upperTwistedMat_one]
    congr 1; field_simp; ring
  inv_val := by
    rw [upperTwistedMat_mul, inv_mul_cancel₀ ha, inv_mul_cancel₀ hc, ← upperTwistedMat_one]
    congr 1; field_simp; ring

/-- Coercion of `upperTwistedGL` to a matrix is `upperTwistedMat`. -/
@[simp] theorem upperTwistedGL_val {𝕜 : Type*} [Field 𝕜] (a b c : 𝕜) (ha : a ≠ 0) (hc : c ≠ 0) :
    (upperTwistedGL a b c ha hc : Matrix (Fin 2) (Fin 2) 𝕜) = upperTwistedMat a b c := rfl

/-- The subgroup of `GL₂(𝕜)` consisting of matrices `[[a, b], [0, a ^ m]]` with `a ≠ 0`
(giving `H₂` for `m = 2` and `H₃` for `m = 2 ^ (n - 1)`). -/
def AutCornerSubgroup (𝕜 : Type*) [Field 𝕜] (m : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) 𝕜) where
  carrier := {g | g.1 1 0 = 0 ∧ g.1 1 1 = (g.1 0 0) ^ m}
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h₁.1, h₂.1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h₁.1, h₂.1, h₁.2, h₂.2, mul_pow]
  inv_mem' {g} hg := by
    have hdet : g.1.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
    have hdet_eq : g.1.det = g.1 0 0 * g.1 1 1 := by simp [Matrix.det_fin_two, hg.1]
    have ha : g.1 0 0 ≠ 0 := left_ne_zero_of_mul (hdet_eq ▸ hdet)
    have h10 : g.inv 1 0 = 0 := by
      have hmul := congrFun (congrFun g.inv_val 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hg.1, mul_zero, add_zero,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at hmul
      exact mul_eq_zero.mp hmul |>.resolve_right ha
    have h00 : g.inv 0 0 = (g.1 0 0)⁻¹ := by
      have hmul := congrFun (congrFun g.inv_val 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hg.1, mul_zero, add_zero,
        Matrix.one_apply_eq] at hmul
      exact inv_eq_of_mul_eq_one_left hmul |>.symm
    have h11 : g.inv 1 1 = (g.1 1 1)⁻¹ := by
      have hmul := congrFun (congrFun g.inv_val 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, zero_mul, zero_add,
        Matrix.one_apply_eq] at hmul
      exact inv_eq_of_mul_eq_one_left hmul |>.symm
    refine ⟨h10, ?_⟩
    change g.inv 1 1 = (g.inv 0 0) ^ m
    rw [h11, h00, hg.2, inv_pow]

/-- Membership characterization for `AutCornerSubgroup`. -/
@[simp] theorem mem_AutCornerSubgroup_iff {𝕜 : Type*} [Field 𝕜] (m : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin 2) 𝕜) :
    g ∈ AutCornerSubgroup 𝕜 m ↔ g.1 1 0 = 0 ∧ g.1 1 1 = (g.1 0 0) ^ m := Iff.rfl

/-- The subgroup `H₁` (for `m = 2`) and `H₃,η` (for `m = 2 ^ (n - 1)`) of matrices
`[[a, b], [0, a ^ m]]` in `GL₂(𝕜)` satisfying `a ^ η = 1`. -/
def AutCornerTorsionSubgroup (𝕜 : Type*) [Field 𝕜] (m η : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) 𝕜) where
  carrier := {g | g ∈ AutCornerSubgroup 𝕜 m ∧ (g.1 0 0) ^ η = 1}
  one_mem' := ⟨(AutCornerSubgroup 𝕜 m).one_mem, by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨(AutCornerSubgroup 𝕜 m).mul_mem h₁.1 h₂.1, ?_⟩
    have h10 : g₂.1 1 0 = 0 := ((mem_AutCornerSubgroup_iff m g₂).mp h₂.1).1
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10, mul_pow, h₁.2, h₂.2]
  inv_mem' {g} hg := by
    refine ⟨(AutCornerSubgroup 𝕜 m).inv_mem hg.1, ?_⟩
    have hg10 : g.1 1 0 = 0 := ((mem_AutCornerSubgroup_iff m g).mp hg.1).1
    have hmul := congrFun (congrFun g.inv_val 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg10, mul_zero, add_zero,
      Matrix.one_apply_eq] at hmul
    have h00 : g.inv 0 0 = (g.1 0 0)⁻¹ := inv_eq_of_mul_eq_one_left hmul |>.symm
    change (g.inv 0 0) ^ η = 1
    rw [h00, inv_pow, hg.2, inv_one]

/-- Membership characterization for `AutCornerTorsionSubgroup`. -/
@[simp] theorem mem_AutCornerTorsionSubgroup_iff {𝕜 : Type*} [Field 𝕜] (m η : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin 2) 𝕜) :
    g ∈ AutCornerTorsionSubgroup 𝕜 m η ↔
      g ∈ AutCornerSubgroup 𝕜 m ∧ (g.1 0 0) ^ η = 1 := Iff.rfl

/-- The unipotent subgroup `H'₁` of matrices `[[1, β], [0, 1]]` in `GL₂(𝕜)`. -/
def ExpCornerUnipotentSubgroup (𝕜 : Type*) [Field 𝕜] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) 𝕜) where
  carrier := {g | g ∈ AutCornerSubgroup 𝕜 2 ∧ g.1 0 0 = 1}
  one_mem' := ⟨(AutCornerSubgroup 𝕜 2).one_mem, by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨(AutCornerSubgroup 𝕜 2).mul_mem h₁.1 h₂.1, ?_⟩
    have h10 : g₂.1 1 0 = 0 := ((mem_AutCornerSubgroup_iff 2 g₂).mp h₂.1).1
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h₁.2, h₂.2]
  inv_mem' {g} hg := by
    refine ⟨(AutCornerSubgroup 𝕜 2).inv_mem hg.1, ?_⟩
    have hg10 : g.1 1 0 = 0 := ((mem_AutCornerSubgroup_iff 2 g).mp hg.1).1
    have hmul := congrFun (congrFun g.inv_val 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg10, mul_zero, add_zero,
      Matrix.one_apply_eq] at hmul
    have h00 : g.inv 0 0 = (g.1 0 0)⁻¹ := inv_eq_of_mul_eq_one_left hmul |>.symm
    change g.inv 0 0 = 1
    rw [h00, hg.2, inv_one]

/-- Membership characterization for `ExpCornerUnipotentSubgroup`. -/
@[simp] theorem mem_ExpCornerUnipotentSubgroup_iff {𝕜 : Type*} [Field 𝕜]
    (g : Matrix.GeneralLinearGroup (Fin 2) 𝕜) :
    g ∈ ExpCornerUnipotentSubgroup 𝕜 ↔ g ∈ AutCornerSubgroup 𝕜 2 ∧ g.1 0 0 = 1 := Iff.rfl

/-- The subgroup `H'₂` of matrices `[[exp α, β], [0, exp (2 α)]]` in `GL₂(ℝ)`. -/
def ExpCornerRealSubgroup :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) where
  carrier := {g | g ∈ AutCornerSubgroup ℝ 2 ∧ ∃ α : ℝ, g.1 0 0 = Real.exp α}
  one_mem' := ⟨(AutCornerSubgroup ℝ 2).one_mem, ⟨0, by simp⟩⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    refine ⟨(AutCornerSubgroup ℝ 2).mul_mem h₁.1 h₂.1, ?_⟩
    have h10 : g₂.1 1 0 = 0 := ((mem_AutCornerSubgroup_iff 2 g₂).mp h₂.1).1
    obtain ⟨α₁, hα₁⟩ := h₁.2
    obtain ⟨α₂, hα₂⟩ := h₂.2
    refine ⟨α₁ + α₂, ?_⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10, hα₁, hα₂, Real.exp_add]
  inv_mem' {g} hg := by
    refine ⟨(AutCornerSubgroup ℝ 2).inv_mem hg.1, ?_⟩
    have hg10 : g.1 1 0 = 0 := ((mem_AutCornerSubgroup_iff 2 g).mp hg.1).1
    obtain ⟨α, hα⟩ := hg.2
    refine ⟨-α, ?_⟩
    have hmul := congrFun (congrFun g.inv_val 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg10, mul_zero, add_zero,
      Matrix.one_apply_eq] at hmul
    have h00 : g.inv 0 0 = (g.1 0 0)⁻¹ := inv_eq_of_mul_eq_one_left hmul |>.symm
    change g.inv 0 0 = Real.exp (-α)
    rw [h00, hα, Real.exp_neg]

/-- Membership characterization for `ExpCornerRealSubgroup`. -/
@[simp] theorem mem_ExpCornerRealSubgroup_iff
    (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    g ∈ ExpCornerRealSubgroup ↔
      g ∈ AutCornerSubgroup ℝ 2 ∧ ∃ α : ℝ, g.1 0 0 = Real.exp α := Iff.rfl

end CornerSubgroups

/-! ### 3. Group isomorphisms for `Aut(E)` and `exp(Der(E))` (Proposition 4.5 & Corollary 4.6) -/

section Isomorphisms

/-- Construct an element of `AutCornerSubgroup K m` from `(α, β)` with `α ≠ 0`. -/
noncomputable def autCornerOfParams {K : Type*} [Field K] (m : ℕ)
    (α β : K) (hα : α ≠ 0) : AutCornerSubgroup K m :=
  ⟨upperTwistedGL α β (α ^ m) hα (pow_ne_zero m hα), by
    rw [mem_AutCornerSubgroup_iff]; simp [upperTwistedMat_apply]⟩

/-- Underlying `GL₂(K)` element of `autCornerOfParams`. -/
theorem autCornerOfParams_val {K : Type*} [Field K] (m : ℕ)
    (α β : K) (hα : α ≠ 0) :
    (autCornerOfParams m α β hα).1 = upperTwistedGL α β (α ^ m) hα (pow_ne_zero m hα) := rfl

/-- Matrix entry evaluation of `autCornerOfParams`. -/
@[simp] theorem autCornerOfParams_apply {K : Type*} [Field K] (m : ℕ)
    (α β : K) (hα : α ≠ 0) :
    (autCornerOfParams m α β hα).1.1 = upperTwistedMat α β (α ^ m) := rfl

/-- Multiplication law for `autCornerOfParams`. -/
lemma autCornerOfParams_mul {K : Type*} [Field K] (m : ℕ)
    (α₁ β₁ α₂ β₂ : K) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    autCornerOfParams m α₁ β₁ hα₁ * autCornerOfParams m α₂ β₂ hα₂ =
      autCornerOfParams m (α₁ * α₂) (α₁ * β₂ + β₁ * α₂ ^ m) (mul_ne_zero hα₁ hα₂) := by
  ext i j
  change (upperTwistedMat α₁ β₁ (α₁ ^ m) * upperTwistedMat α₂ β₂ (α₂ ^ m)) i j =
    upperTwistedMat (α₁ * α₂) (α₁ * β₂ + β₁ * α₂ ^ m) ((α₁ * α₂) ^ m) i j
  rw [upperTwistedMat_mul, mul_pow]

/-- Every element of `AutCornerSubgroup K m` equals `autCornerOfParams m α β hα`. -/
lemma autCornerSubgroup_eq_autCornerOfParams {K : Type*} [Field K] (m : ℕ)
    (g : AutCornerSubgroup K m) :
    ∃ (α β : K) (hα : α ≠ 0), g = autCornerOfParams m α β hα := by
  have hg := (mem_AutCornerSubgroup_iff m g.1).mp g.2
  have hdet : g.1.1.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g.1
  have hdet_eq : g.1.1.det = g.1.1 0 0 * g.1.1 1 1 := by
    simp [Matrix.det_fin_two, hg.1]
  have ha : g.1.1 0 0 ≠ 0 := left_ne_zero_of_mul (hdet_eq ▸ hdet)
  refine ⟨g.1.1 0 0, g.1.1 0 1, ha, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [autCornerOfParams, hg.1, hg.2]

/-- Extract the `(0, 0)` and `(0, n - 1)` entries of `autRowMatrix b φ` into `H₃`. -/
noncomputable def autCornerRaw {n : ℕ} {K E : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (φ : E ≃ₙₐ[K] E) : AutCornerSubgroup K (2 ^ (n - 1)) :=
  autCornerOfParams (2 ^ (n - 1))
    (autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩)
    (autRowMatrix b φ ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
    (by
      by_cases hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty
      · obtain ⟨α, _, hα, hrow⟩ := (aut_iff_caseOne hn b hb hA hne).1 φ
        have h00 : autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ = α := by
          rw [hrow]; simp [autoMatCaseOne_apply]
        rw [h00]; intro h0
        rw [h0, zero_pow (Nat.ne_of_gt (etaGcd_pos hne))] at hα
        exact zero_ne_one hα
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        obtain ⟨α, _, hα, hrow⟩ := (aut_iff_caseTwo hn b hb hA hne).1 φ
        have h00 : autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ = α := by
          rw [hrow]; simp [autoMatCaseTwo_apply]
        rwa [h00])

/-- Matrix entry evaluation of `autCornerRaw`. -/
@[simp] theorem autCornerRaw_apply {n : ℕ} {K E : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (φ : E ≃ₙₐ[K] E) :
    (autCornerRaw hn b hb hA φ).1.1 =
      upperTwistedMat (autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩)
        (autRowMatrix b φ ⟨0, by omega⟩ ⟨n - 1, by omega⟩)
        ((autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (2 ^ (n - 1))) := rfl

/-- `autCornerRaw` is an anti-homomorphism because `autRowMatrix` reverses multiplication. -/
lemma autCornerRaw_mul {n : ℕ} {K E : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (φ ψ : E ≃ₙₐ[K] E) :
    autCornerRaw hn b hb hA (φ * ψ) = autCornerRaw hn b hb hA ψ * autCornerRaw hn b hb hA φ := by
  have h0_ne_last : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hdiag : ∀ χ : E ≃ₙₐ[K] E, ∀ i : Fin n,
      autRowMatrix b χ i i = (autRowMatrix b χ ⟨0, by omega⟩ ⟨0, by omega⟩) ^ (2 ^ i.val) := by
    intro χ i
    by_cases hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty
    · obtain ⟨α, β, _, hrow⟩ := (aut_iff_caseOne hn b hb hA hne).1 χ
      rw [hrow]; simp [autoMatCaseOne_apply]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      obtain ⟨α, β, _, hrow⟩ := (aut_iff_caseTwo hn b hb hA hne).1 χ
      rw [hrow]; simp [autoMatCaseTwo_apply]
  have hrow0 : ∀ χ : E ≃ₙₐ[K] E, ∀ l : Fin n, l ≠ ⟨0, by omega⟩ → l ≠ ⟨n - 1, by omega⟩ →
      autRowMatrix b χ ⟨0, by omega⟩ l = 0 := by
    intro χ l hl0 hln
    by_cases hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty
    · obtain ⟨α, β, _, hrow⟩ := (aut_iff_caseOne hn b hb hA hne).1 χ
      have hn' : l.val ≠ n - 1 := fun h ↦ hln (Fin.ext h)
      rw [hrow]; simp [autoMatCaseOne_apply, hl0.symm, hn']
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      obtain ⟨α, β, _, hrow⟩ := (aut_iff_caseTwo hn b hb hA hne).1 χ
      have hn' : l.val ≠ n - 1 := fun h ↦ hln (Fin.ext h)
      rw [hrow]; simp [autoMatCaseTwo_apply, hl0.symm, hn']
  rw [autCornerRaw, autCornerRaw, autCornerRaw, autCornerOfParams_mul]
  congr 1
  · rw [autRowMatrix_mul, Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · intro l _ hl0
      by_cases hln : l = ⟨n - 1, by omega⟩
      · subst hln
        have h0 : autRowMatrix b φ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
          by_cases hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty
          · obtain ⟨α, β, _, hrow⟩ := (aut_iff_caseOne hn b hb hA hne).1 φ
            rw [hrow]; simp [autoMatCaseOne_apply, h0_ne_last.symm, show n - 1 ≠ 0 by omega]; omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            obtain ⟨α, β, _, hrow⟩ := (aut_iff_caseTwo hn b hb hA hne).1 φ
            rw [hrow]; simp [autoMatCaseTwo_apply, h0_ne_last.symm, show n - 1 ≠ 0 by omega]
        rw [h0, mul_zero]
      · rw [hrow0 ψ l hl0 hln, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · rw [autRowMatrix_mul, Matrix.mul_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)⟩)]
    have hrest : (∑ l ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨n - 1, by omega⟩,
        autRowMatrix b ψ ⟨0, by omega⟩ l * autRowMatrix b φ l ⟨n - 1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hln : l ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hl).1
      have hl0 : l ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      rw [hrow0 ψ l hl0 hln, zero_mul]
    rw [hrest, add_zero, hdiag φ ⟨n - 1, by omega⟩]

/-- `autCornerRaw` is injective on `E ≃ₙₐ[K] E`. -/
lemma autCornerRaw_injective {n : ℕ} {K E : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b)) :
    Function.Injective (autCornerRaw hn b hb hA) := by
  intro φ ψ h
  have h00 : autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ =
      autRowMatrix b ψ ⟨0, by omega⟩ ⟨0, by omega⟩ := congrArg (fun x ↦ x.1.1 0 0) h
  have h0n : autRowMatrix b φ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
      autRowMatrix b ψ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := congrArg (fun x ↦ x.1.1 0 1) h
  apply autRowMatrix_injective b
  by_cases hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty
  · obtain ⟨α₁, β₁, _, h1⟩ := (aut_iff_caseOne hn b hb hA hne).1 φ
    obtain ⟨α₂, β₂, _, h2⟩ := (aut_iff_caseOne hn b hb hA hne).1 ψ
    have hα : α₁ = α₂ := by
      have e1 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨0, by omega⟩
      have e2 := congrFun (congrFun h2 ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [autoMatCaseOne_apply, pow_zero, pow_one, ↓reduceIte] at e1 e2
      rw [← e1, ← e2, h00]
    have hβ : β₁ = β₂ := by
      have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h' ↦ by
        have := congrArg Fin.val h'; dsimp at this; omega
      have e1 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨n - 1, by omega⟩
      have e2 := congrFun (congrFun h2 ⟨0, by omega⟩) ⟨n - 1, by omega⟩
      simp only [autoMatCaseOne_apply, h0_ne, ↓reduceIte, and_self] at e1 e2
      rw [← e1, ← e2, h0n]
    rw [h1, h2, hα, hβ]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨α₁, β₁, _, h1⟩ := (aut_iff_caseTwo hn b hb hA hne).1 φ
    obtain ⟨α₂, β₂, _, h2⟩ := (aut_iff_caseTwo hn b hb hA hne).1 ψ
    have hα : α₁ = α₂ := by
      have e1 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨0, by omega⟩
      have e2 := congrFun (congrFun h2 ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [autoMatCaseTwo_apply, pow_zero, pow_one, ↓reduceIte] at e1 e2
      rw [← e1, ← e2, h00]
    have hβ : β₁ = β₂ := by
      have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h' ↦ by
        have := congrArg Fin.val h'; dsimp at this; omega
      have e1 := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨n - 1, by omega⟩
      have e2 := congrFun (congrFun h2 ⟨0, by omega⟩) ⟨n - 1, by omega⟩
      simp only [autoMatCaseTwo_apply, h0_ne, ↓reduceIte, and_self] at e1 e2
      rw [← e1, ← e2, h0n]
    rw [h1, h2, hα, hβ]

/-- `autCornerRaw` maps the identity automorphism to `1`. -/
lemma autCornerRaw_one {n : ℕ} {K E : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b)) :
    autCornerRaw hn b hb hA 1 = 1 := by
  have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h' ↦ by
    have := congrArg Fin.val h'; dsimp at this; omega
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [autCornerRaw, autCornerOfParams, upperTwistedMat_apply, h0_ne.symm]

/-- **Corner extraction isomorphism in Case (i) (`I_A ≠ ∅`)**: `Aut(E) ≃* H₃,η`. -/
noncomputable def autMulEquivCornerTorsion {n : ℕ} {K E : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty) :
    (E ≃ₙₐ[K] E) ≃*
      AutCornerTorsionSubgroup K (2 ^ (n - 1)) (etaGcd (EvolutionAlgebra.structureMatrix b)) :=
  MulEquiv.ofBijective
    ({ toFun := fun φ ↦
        ⟨(autCornerRaw hn b hb hA φ)⁻¹, by
          rw [mem_AutCornerTorsionSubgroup_iff]
          refine ⟨((autCornerRaw hn b hb hA φ)⁻¹).2, ?_⟩
          have hpow : ((autCornerRaw hn b hb hA φ).1.1 0 0) ^
              etaGcd (EvolutionAlgebra.structureMatrix b) = 1 := by
            obtain ⟨α, _, hα, hrow⟩ := (aut_iff_caseOne hn b hb hA hne).1 φ
            have h00 : (autCornerRaw hn b hb hA φ).1.1 0 0 = α := by
              change autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ = α
              rw [hrow]; simp [autoMatCaseOne_apply]
            rwa [h00]
          have hinv00 : ((autCornerRaw hn b hb hA φ)⁻¹.1.1 0 0) =
              ((autCornerRaw hn b hb hA φ).1.1 0 0)⁻¹ := by
            have hmul := congrFun (congrFun (autCornerRaw hn b hb hA φ).1.val_inv 0) 0
            have h10 : (autCornerRaw hn b hb hA φ)⁻¹.1.1 1 0 = 0 :=
              ((mem_AutCornerSubgroup_iff _ _).mp (autCornerRaw hn b hb hA φ)⁻¹.2).1
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at hmul
            change (autCornerRaw hn b hb hA φ).1.1 0 0 *
              (autCornerRaw hn b hb hA φ)⁻¹.1.1 0 0 +
              (autCornerRaw hn b hb hA φ).1.1 0 1 *
              (autCornerRaw hn b hb hA φ)⁻¹.1.1 1 0 = 1 at hmul
            rw [h10, mul_zero, add_zero] at hmul
            exact (inv_eq_of_mul_eq_one_right hmul).symm
          change ((autCornerRaw hn b hb hA φ)⁻¹.1.1 0 0) ^
            etaGcd (EvolutionAlgebra.structureMatrix b) = 1
          rw [hinv00, inv_pow, hpow, inv_one]⟩
       map_one' := Subtype.ext (by simp [autCornerRaw_one])
       map_mul' := fun φ ψ ↦ Subtype.ext (by
         change ((autCornerRaw hn b hb hA (φ * ψ))⁻¹).1 =
           (((autCornerRaw hn b hb hA φ)⁻¹ * (autCornerRaw hn b hb hA ψ)⁻¹)).1
         rw [autCornerRaw_mul hn b hb hA φ ψ, mul_inv_rev]) } :
      (E ≃ₙₐ[K] E) →*
        AutCornerTorsionSubgroup K (2 ^ (n - 1)) (etaGcd (EvolutionAlgebra.structureMatrix b)))
    ⟨fun φ ψ h ↦ by
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk] at h
      have hval : ((autCornerRaw hn b hb hA φ)⁻¹).1 = ((autCornerRaw hn b hb hA ψ)⁻¹).1 :=
        congrArg (fun x ↦ x.1) h
      exact autCornerRaw_injective hn b hb hA (inv_injective (Subtype.ext hval)),
     fun g ↦ by
      let g₀ : AutCornerSubgroup K (2 ^ (n - 1)) :=
        ⟨g⁻¹.1, ((mem_AutCornerTorsionSubgroup_iff _ _ _).mp g⁻¹.2).1⟩
      obtain ⟨α, β, hα, hg⟩ := autCornerSubgroup_eq_autCornerOfParams (2 ^ (n - 1)) g₀
      have hα_eta : α ^ etaGcd (EvolutionAlgebra.structureMatrix b) = 1 := by
        have h00 : g₀.1.1 0 0 = α := by
          rw [hg]; simp [autCornerOfParams, upperTwistedMat_apply]
        rw [← h00]; exact ((mem_AutCornerTorsionSubgroup_iff _ _ _).mp g⁻¹.2).2
      refine ⟨autOfCaseOne hn b hb hA hne α β hα_eta, ?_⟩
      apply Subtype.ext
      have hraw : (autCornerRaw hn b hb hA (autOfCaseOne hn b hb hA hne α β hα_eta)).1 =
          g⁻¹.1 := by
        have hgeq : g₀.1 = (autCornerOfParams (2 ^ (n - 1)) α β hα).1 := congrArg Subtype.val hg
        change (autCornerRaw hn b hb hA (autOfCaseOne hn b hb hA hne α β hα_eta)).1 = g₀.1
        rw [hgeq]; ext i j
        have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h' ↦ by
          have := congrArg Fin.val h'; dsimp at this; omega
        simp only [autCornerRaw, autCornerOfParams, upperTwistedGL_val]
        rw [autRowMatrix_autOfCaseOne]
        fin_cases i <;> fin_cases j <;> simp [autoMatCaseOne_apply, h0_ne]
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
      change ((autCornerRaw hn b hb hA (autOfCaseOne hn b hb hA hne α β hα_eta)).1)⁻¹ = g.1
      exact (congrArg Inv.inv hraw).trans (inv_inv g.1)⟩

/-- Underlying `H₃` element of `autMulEquivCornerTorsion`. -/
@[simp] theorem autMulEquivCornerTorsion_val {n : ℕ} {K E : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty)
    (φ : E ≃ₙₐ[K] E) :
    (autMulEquivCornerTorsion hn b hb hA hne φ).1 = (autCornerRaw hn b hb hA φ)⁻¹ := rfl

/-- **Corner extraction isomorphism in Case (ii) (`I_A = ∅`)**: `Aut(E) ≃* H₃`. -/
noncomputable def autMulEquivCorner {n : ℕ} {K E : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅) :
    (E ≃ₙₐ[K] E) ≃* AutCornerSubgroup K (2 ^ (n - 1)) :=
  MulEquiv.ofBijective
    ({ toFun := fun φ ↦ (autCornerRaw hn b hb hA φ)⁻¹
       map_one' := by rw [autCornerRaw_one, inv_one]
       map_mul' := fun φ ψ ↦ by rw [autCornerRaw_mul hn b hb hA φ ψ, mul_inv_rev] } :
      (E ≃ₙₐ[K] E) →* AutCornerSubgroup K (2 ^ (n - 1)))
    ⟨fun φ ψ h ↦ autCornerRaw_injective hn b hb hA (inv_injective h), fun g ↦ by
      obtain ⟨α, β, hα, hg⟩ := autCornerSubgroup_eq_autCornerOfParams (2 ^ (n - 1)) g⁻¹
      refine ⟨autOfCaseTwo hn b hb hA hemp α β hα, ?_⟩
      have hraw : autCornerRaw hn b hb hA (autOfCaseTwo hn b hb hA hemp α β hα) = g⁻¹ := by
        rw [hg]; ext i j
        have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h' ↦ by
          have := congrArg Fin.val h'; dsimp at this; omega
        simp only [autCornerRaw, autCornerOfParams, upperTwistedGL_val]
        rw [autRowMatrix_autOfCaseTwo]
        fin_cases i <;> fin_cases j <;> simp [autoMatCaseTwo_apply, h0_ne]
      simp [hraw]⟩

/-- Evaluation of `autMulEquivCorner` as `(autCornerRaw hn b hb hA φ)⁻¹`. -/
@[simp] theorem autMulEquivCorner_apply {n : ℕ} {K E : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅)
    (φ : E ≃ₙₐ[K] E) :
    autMulEquivCorner hn b hb hA hemp φ = (autCornerRaw hn b hb hA φ)⁻¹ := rfl

/-- Signed real `m`-th root `x ↦ sign(x) |x|^{1/m}` (inverse of `x ↦ x^m` for odd `m`). -/
noncomputable def oddRoot (m : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((m : ℝ)⁻¹) else -((-x) ^ ((m : ℝ)⁻¹))

/-- `(oddRoot m x) ^ m = x` when `m` is odd. -/
lemma oddRoot_pow {m : ℕ} (hm : Odd m) (x : ℝ) : (oddRoot m x) ^ m = x := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.pos.ne'
  rw [oddRoot]
  split_ifs with hx
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ hm_ne, Real.rpow_one]
  · have hnx : 0 ≤ -x := by linarith
    rw [neg_pow, hm.neg_one_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnx, inv_mul_cancel₀ hm_ne,
      Real.rpow_one]
    ring

/-- `oddRoot m (x ^ m) = x` when `m` is odd. -/
lemma pow_oddRoot {m : ℕ} (hm : Odd m) (x : ℝ) : oddRoot m (x ^ m) = x :=
  (Odd.strictMono_pow hm).injective (oddRoot_pow hm (x ^ m))

/-- `oddRoot m` is multiplicative when `m` is odd. -/
lemma oddRoot_mul {m : ℕ} (hm : Odd m) (x y : ℝ) :
    oddRoot m (x * y) = oddRoot m x * oddRoot m y :=
  (Odd.strictMono_pow hm).injective (by
    rw [mul_pow, oddRoot_pow hm, oddRoot_pow hm, oddRoot_pow hm])

/-- `oddRoot m x = 0 ↔ x = 0` when `m` is odd. -/
lemma oddRoot_eq_zero_iff {m : ℕ} (hm : Odd m) (x : ℝ) : oddRoot m x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by rw [← oddRoot_pow hm x, h, zero_pow hm.pos.ne'],
   fun h ↦ by
     subst h
     simp [oddRoot, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hm.pos.ne'))]⟩

/-- `oddRoot m 1 = 1` when `m` is odd. -/
lemma oddRoot_one {m : ℕ} (hm : Odd m) : oddRoot m 1 = 1 :=
  (Odd.strictMono_pow hm).injective (by rw [oddRoot_pow hm, one_pow])

/-- `2 ^ (n - 1) - 1` is odd whenever `2 ≤ n`. -/
lemma odd_two_pow_sub_one {n : ℕ} (hn : 2 ≤ n) : Odd (2 ^ (n - 1) - 1) :=
  Nat.Even.sub_odd Nat.one_le_two_pow (even_two.pow_of_ne_zero (by omega)) odd_one

/-- Power-root group isomorphism `H₂ ≃* H₃` over `ℝ`. -/
noncomputable def autCornerEquivReal {n : ℕ} (hn : 2 ≤ n) :
    AutCornerSubgroup ℝ 2 ≃* AutCornerSubgroup ℝ (2 ^ (n - 1)) where
  toFun g :=
    let a := g.1.1 0 0
    let b := g.1.1 0 1
    let m := 2 ^ (n - 1) - 1
    have hg := (mem_AutCornerSubgroup_iff 2 g.1).mp g.2
    have ha : a ≠ 0 := by
      have hdet : g.1.1.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g.1
      have hdet_eq : g.1.1.det = g.1.1 0 0 * g.1.1 1 1 := by simp [Matrix.det_fin_two, hg.1]
      exact left_ne_zero_of_mul (hdet_eq ▸ hdet)
    have hα : oddRoot m a ≠ 0 :=
      fun h0 ↦ ha ((oddRoot_eq_zero_iff (odd_two_pow_sub_one hn) a).mp h0)
    autCornerOfParams (2 ^ (n - 1)) (oddRoot m a) (oddRoot m a * a⁻¹ * b) hα
  invFun h :=
    let α := h.1.1 0 0
    let β := h.1.1 0 1
    let m := 2 ^ (n - 1) - 1
    have hh := (mem_AutCornerSubgroup_iff (2 ^ (n - 1)) h.1).mp h.2
    have hα : α ≠ 0 := by
      have hdet : h.1.1.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero h.1
      have hdet_eq : h.1.1.det = h.1.1 0 0 * h.1.1 1 1 := by simp [Matrix.det_fin_two, hh.1]
      exact left_ne_zero_of_mul (hdet_eq ▸ hdet)
    autCornerOfParams 2 (α ^ m) (α ^ m * α⁻¹ * β) (pow_ne_zero m hα)
  left_inv g := by
    obtain ⟨a, b, ha, rfl⟩ := autCornerSubgroup_eq_autCornerOfParams 2 g
    have hm : Odd (2 ^ (n - 1) - 1) := odd_two_pow_sub_one hn
    have hroot_ne : oddRoot (2 ^ (n - 1) - 1) a ≠ 0 :=
      fun h0 ↦ ha ((oddRoot_eq_zero_iff hm a).mp h0)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [autCornerOfParams, upperTwistedMat_apply, oddRoot_pow hm]
    field_simp
  right_inv h := by
    obtain ⟨α, β, hα, rfl⟩ := autCornerSubgroup_eq_autCornerOfParams (2 ^ (n - 1)) h
    have hm : Odd (2 ^ (n - 1) - 1) := odd_two_pow_sub_one hn
    ext i j
    fin_cases i <;> fin_cases j <;> simp [autCornerOfParams, upperTwistedMat_apply, pow_oddRoot hm]
    field_simp
  map_mul' g₁ g₂ := by
    obtain ⟨a₁, b₁, ha₁, rfl⟩ := autCornerSubgroup_eq_autCornerOfParams 2 g₁
    obtain ⟨a₂, b₂, ha₂, rfl⟩ := autCornerSubgroup_eq_autCornerOfParams 2 g₂
    have hm : Odd (2 ^ (n - 1) - 1) := odd_two_pow_sub_one hn
    have hm1 : 2 ^ (n - 1) = (2 ^ (n - 1) - 1) + 1 := by
      have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow; omega
    have hval : ∀ (a b : ℝ) (ha : a ≠ 0), (autCornerOfParams 2 a b ha).1.1 0 0 = a ∧
        (autCornerOfParams 2 a b ha).1.1 0 1 = b := fun a b ha ↦ by
      simp [autCornerOfParams, upperTwistedMat_apply]
    rw [autCornerOfParams_mul]
    dsimp only
    simp only [hval]
    rw [autCornerOfParams_mul]
    congr 1
    · exact oddRoot_mul hm a₁ a₂
    · have hpow : (oddRoot (2 ^ (n - 1) - 1) a₂) ^ (2 ^ (n - 1)) =
          a₂ * oddRoot (2 ^ (n - 1) - 1) a₂ := by
        conv_lhs => arg 2; rw [hm1]
        rw [pow_succ, oddRoot_pow hm a₂, mul_comm]
      rw [oddRoot_mul hm a₁ a₂, hpow]
      field_simp

/-- Matrix entry evaluation of `autCornerEquivReal`. -/
@[simp] theorem autCornerEquivReal_val {n : ℕ} (hn : 2 ≤ n) (g : AutCornerSubgroup ℝ 2) :
    (autCornerEquivReal hn g).1.1 =
      upperTwistedMat (oddRoot (2 ^ (n - 1) - 1) (g.1.1 0 0))
        (oddRoot (2 ^ (n - 1) - 1) (g.1.1 0 0) * (g.1.1 0 0)⁻¹ * g.1.1 0 1)
        ((oddRoot (2 ^ (n - 1) - 1) (g.1.1 0 0)) ^ (2 ^ (n - 1))) := rfl

/-- Parametric evaluation of `autCornerEquivReal`. -/
@[simp] lemma autCornerEquivReal_apply {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) (ha : a ≠ 0) :
    autCornerEquivReal hn (autCornerOfParams 2 a b ha) =
      autCornerOfParams (2 ^ (n - 1)) (oddRoot (2 ^ (n - 1) - 1) a)
        (oddRoot (2 ^ (n - 1) - 1) a * a⁻¹ * b)
        (fun h0 ↦ ha ((oddRoot_eq_zero_iff (odd_two_pow_sub_one hn) a).mp h0)) := by
  ext i j
  simp only [autCornerEquivReal, MulEquiv.coe_mk, Equiv.coe_fn_mk, autCornerOfParams,
    upperTwistedGL_val, upperTwistedMat_apply]
  simp

/-- Parametric evaluation of `(autCornerEquivReal hn).symm`. -/
@[simp] lemma autCornerEquivReal_symm_apply {n : ℕ} (hn : 2 ≤ n) (α β : ℝ) (hα : α ≠ 0) :
    (autCornerEquivReal hn).symm (autCornerOfParams (2 ^ (n - 1)) α β hα) =
      autCornerOfParams 2 (α ^ (2 ^ (n - 1) - 1)) (α ^ (2 ^ (n - 1) - 1) * α⁻¹ * β)
        (pow_ne_zero (2 ^ (n - 1) - 1) hα) := by
  ext i j
  simp only [autCornerEquivReal, MulEquiv.symm_mk, autCornerOfParams,
    upperTwistedGL_val, upperTwistedMat_apply]
  simp

/-- Power-root group isomorphism `H₁ ≃* H₃,η` over `ℝ`. -/
noncomputable def autCornerTorsionEquivReal {n : ℕ} (hn : 2 ≤ n) (η : ℕ) :
    AutCornerTorsionSubgroup ℝ 2 η ≃* AutCornerTorsionSubgroup ℝ (2 ^ (n - 1)) η where
  toFun g :=
    ⟨autCornerEquivReal hn ⟨g.1, g.2.1⟩, by
      rw [mem_AutCornerTorsionSubgroup_iff]
      refine ⟨(autCornerEquivReal hn ⟨g.1, g.2.1⟩).2, ?_⟩
      have hm : Odd (2 ^ (n - 1) - 1) := odd_two_pow_sub_one hn
      obtain ⟨a, b, ha, hg⟩ := autCornerSubgroup_eq_autCornerOfParams 2 ⟨g.1, g.2.1⟩
      have hg0 : g.1.1 0 0 = a := by
        have := congrArg (fun x ↦ x.1.1 0 0) hg
        simpa [autCornerOfParams, upperTwistedMat_apply] using this
      have h00 : (autCornerEquivReal hn ⟨g.1, g.2.1⟩).1.1 0 0 =
          oddRoot (2 ^ (n - 1) - 1) (g.1.1 0 0) := by
        rw [hg, autCornerEquivReal_apply, hg0]
        simp [autCornerOfParams, upperTwistedMat_apply]
      calc ((autCornerEquivReal hn ⟨g.1, g.2.1⟩).1.1 0 0) ^ η
        _ = (oddRoot (2 ^ (n - 1) - 1) (g.1.1 0 0)) ^ η := by rw [h00]
        _ = oddRoot (2 ^ (n - 1) - 1) ((g.1.1 0 0) ^ η) := by
            apply (Odd.strictMono_pow hm).injective
            dsimp only
            rw [← pow_mul, mul_comm η, pow_mul, oddRoot_pow hm, oddRoot_pow hm]
        _ = 1 := by rw [g.2.2, oddRoot_one hm]⟩
  invFun h :=
    ⟨(autCornerEquivReal hn).symm ⟨h.1, h.2.1⟩, by
      rw [mem_AutCornerTorsionSubgroup_iff]
      refine ⟨((autCornerEquivReal hn).symm ⟨h.1, h.2.1⟩).2, ?_⟩
      obtain ⟨α, β, hα, hh⟩ := autCornerSubgroup_eq_autCornerOfParams (2 ^ (n - 1)) ⟨h.1, h.2.1⟩
      have hh0 : h.1.1 0 0 = α := by
        have := congrArg (fun x ↦ x.1.1 0 0) hh
        simpa [autCornerOfParams, upperTwistedMat_apply] using this
      have h00 : ((autCornerEquivReal hn).symm ⟨h.1, h.2.1⟩).1.1 0 0 =
          (h.1.1 0 0) ^ (2 ^ (n - 1) - 1) := by
        rw [hh, autCornerEquivReal_symm_apply, hh0]
        simp [autCornerOfParams, upperTwistedMat_apply]
      calc (((autCornerEquivReal hn).symm ⟨h.1, h.2.1⟩).1.1 0 0) ^ η
        _ = ((h.1.1 0 0) ^ (2 ^ (n - 1) - 1)) ^ η := by rw [h00]
        _ = ((h.1.1 0 0) ^ η) ^ (2 ^ (n - 1) - 1) := by rw [← pow_mul, mul_comm _ η, pow_mul]
        _ = 1 := by rw [h.2.2, one_pow]⟩
  left_inv g := Subtype.ext
    (show ((autCornerEquivReal hn).symm ((autCornerEquivReal hn) ⟨g.1, g.2.1⟩)).1 = g.1 from
      congrArg Subtype.val ((autCornerEquivReal hn).symm_apply_apply ⟨g.1, g.2.1⟩))
  right_inv h := Subtype.ext
    (show ((autCornerEquivReal hn) ((autCornerEquivReal hn).symm ⟨h.1, h.2.1⟩)).1 = h.1 from
      congrArg Subtype.val ((autCornerEquivReal hn).apply_symm_apply ⟨h.1, h.2.1⟩))
  map_mul' g₁ g₂ := Subtype.ext
    (show ((autCornerEquivReal hn) (⟨g₁.1, g₁.2.1⟩ * ⟨g₂.1, g₂.2.1⟩)).1 =
        ((autCornerEquivReal hn) ⟨g₁.1, g₁.2.1⟩ * (autCornerEquivReal hn) ⟨g₂.1, g₂.2.1⟩).1 from
      congrArg Subtype.val
        (map_mul (autCornerEquivReal hn) (⟨g₁.1, g₁.2.1⟩ : AutCornerSubgroup ℝ 2)
          (⟨g₂.1, g₂.2.1⟩ : AutCornerSubgroup ℝ 2)))

/-- **Proposition 4.5(i) over `ℝ`**: when `I_A ≠ ∅`, `Aut(E) ≃* H₁`. -/
noncomputable def autMulEquivH1Real {n : ℕ} {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) ℝ E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty) :
    (E ≃ₙₐ[ℝ] E) ≃*
      AutCornerTorsionSubgroup ℝ 2 (etaGcd (EvolutionAlgebra.structureMatrix b)) :=
  (autMulEquivCornerTorsion hn b hb hA hne).trans
    (autCornerTorsionEquivReal hn (etaGcd (EvolutionAlgebra.structureMatrix b))).symm

/-- **Proposition 4.5(ii) over `ℝ`**: when `I_A = ∅`, `Aut(E) ≃* H₂`. -/
noncomputable def autMulEquivH2Real {n : ℕ} {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) ℝ E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅) :
    (E ≃ₙₐ[ℝ] E) ≃* AutCornerSubgroup ℝ 2 :=
  (autMulEquivCorner hn b hb hA hemp).trans (autCornerEquivReal hn).symm

end Isomorphisms

end Papers.arxiv_2207_02684
