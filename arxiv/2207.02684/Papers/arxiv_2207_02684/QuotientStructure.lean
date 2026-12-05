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

public import Papers.arxiv_2207_02684.GroupStructure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Complex Center Counterexamples, `exp(Der(E))` Isomorphisms, and Quotients

Continuation of `Papers.arxiv_2207_02684.GroupStructure` covering:
- Complex-field center counterexamples to Proposition 4.5 in both
  Case (i) (`I_A ≠ ∅`, `n = 5`, `η = 6`) and Case (ii) (`I_A = ∅`, `n = 3`);
- Corollary 4.6: `exp(Der(E)) ≃* H'₁` (over `ℝ, ℂ`) and
  `exp(Der(E)) ≃* H'₂` (over `ℝ`);
- Proposition 4.7 (Section 4): `Aut(E) / exp(Der(E)) ≃* G` (and `G / {1}`) in Case (i) and
  `Aut(E) / exp(Der(E)) ≃* ℝˣ / exp(ℝ)` in Case (ii) over `ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2207_02684

/-! ### 1. Complex counterexamples to Proposition 4.5 and Corollary 4.6 -/

section ComplexAutIsoCounterexamples

/-- **Complex counterexample to Proposition 4.5(i)**: for the 5-dimensional complex nilpotent
evolution algebra with `a_{0,1} = a_{1,2} = a_{2,3} = a_{3,4} = a_{0,3} = 1` (`I_A = {(0, 3)}`,
`η = 2^3 - 2^1 = 6`), `Aut(E)` has a nontrivial central element of order `3` (with
`α = e^{2πi/3}`, `β = 0`, since `α^6 = 1` and `α^{16} = α`), whereas `H₁` over `ℂ` has trivial
center, so `Aut(E)` is not isomorphic to `H₁`. -/
theorem not_nonempty_autMulEquivH1_complex_counterexample :
    let A₅ : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.of fun i j ↦
        if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) ∨
            (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 4) ∨
            (i.val = 0 ∧ j.val = 3) then 1 else 0
    IsEmpty ((EvolutionAlgebra.OfMatrix A₅ ≃ₙₐ[ℂ] EvolutionAlgebra.OfMatrix A₅) ≃*
      AutCornerTorsionSubgroup ℂ 2 (etaGcd (EvolutionAlgebra.structureMatrix
        (EvolutionAlgebra.stdBasis A₅)))) := by
  intro A₅
  refine ⟨fun e ↦ ?_⟩
  have hnorm : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix
      (EvolutionAlgebra.stdBasis A₅)) := by
    rw [EvolutionAlgebra.structureMatrix_stdBasis]
    exact ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [A₅],
      fun i hi ↦ by
        fin_cases i <;>
          [simp [A₅]; simp [A₅]; simp [A₅]; simp [A₅]; exact absurd hi (by decide)]⟩
  have hsupp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix
      (EvolutionAlgebra.stdBasis A₅)) = {(⟨0, by omega⟩, ⟨3, by omega⟩)} := by
    rw [EvolutionAlgebra.structureMatrix_stdBasis]
    ext ⟨i, j⟩
    simp only [mem_offSuperdiagSupport_iff, Finset.mem_singleton, Prod.mk.injEq]
    fin_cases i <;> fin_cases j <;> simp [A₅]
  have hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix
      (EvolutionAlgebra.stdBasis A₅))).Nonempty :=
        ⟨_, by rw [hsupp]; exact Finset.mem_singleton_self _⟩
  have heta : etaGcd (EvolutionAlgebra.structureMatrix (EvolutionAlgebra.stdBasis A₅)) = 6 := by
    rw [etaGcd_eq_gcd, hsupp, Finset.gcd_singleton]
    decide
  let ω : ℂ := Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) / 3)
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hω_ne_one : ω ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have hre : 2 * Real.pi / 3 = (m : ℝ) * (2 * Real.pi) := by
      have h1' := congrArg Complex.im hm; simpa using h1'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hm_eq : ((2 : ℕ) : ℝ) = ((6 * m : ℤ) : ℝ) := by
      push_cast; exact mul_right_cancel₀ hpi (by linarith)
    have hm_int : (2 : ℤ) = 6 * m := Int.cast_injective (α := ℝ) hm_eq
    omega
  have hω_cubed : ω ^ 3 = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I) / 3) =
        2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hω_eta : ω ^ etaGcd (EvolutionAlgebra.structureMatrix (EvolutionAlgebra.stdBasis A₅)) =
    1 := by
    rw [heta]
    calc ω ^ 6 = (ω ^ 3) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hω_cubed]
      _ = 1 := one_pow 2
  let z : EvolutionAlgebra.OfMatrix A₅ ≃ₙₐ[ℂ] EvolutionAlgebra.OfMatrix A₅ :=
    autOfCaseOne (by omega) (EvolutionAlgebra.stdBasis A₅)
      (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne ω 0 hω_eta
  have hz_ne_one : z ≠ 1 := by
    intro h1
    have hrow := congrArg (autRowMatrix (EvolutionAlgebra.stdBasis A₅)) h1
    rw [autRowMatrix_autOfCaseOne, autRowMatrix_one] at hrow
    have h00 := congrFun (congrFun hrow 0) 0
    simp only [autoMatCaseOne_apply, Fin.val_zero, pow_zero, pow_one, ↓reduceIte,
      Matrix.one_apply_eq] at h00
    exact hω_ne_one h00
  have hz_center : ∀ ψ : EvolutionAlgebra.OfMatrix A₅ ≃ₙₐ[ℂ] EvolutionAlgebra.OfMatrix A₅,
      z * ψ = ψ * z := by
    intro ψ
    apply (autMulEquivCornerTorsion (by omega) (EvolutionAlgebra.stdBasis A₅)
      (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne).injective
    rw [map_mul, map_mul]
    apply Subtype.ext
    have h0_ne : (⟨0, by omega⟩ : Fin 5) ≠ ⟨4, by omega⟩ := by decide
    have hz_eq : (⟨((autMulEquivCornerTorsion (by omega) (EvolutionAlgebra.stdBasis A₅)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne) z).1,
       ((autMulEquivCornerTorsion (by omega) (EvolutionAlgebra.stdBasis A₅)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne) z).2.1⟩ :
        AutCornerSubgroup ℂ 16) = (autCornerOfParams 16 ω 0 hω_ne)⁻¹ := by
      apply Subtype.ext
      have hsub : autCornerRaw (by omega) (EvolutionAlgebra.stdBasis A₅)
          (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm z =
          autCornerOfParams 16 ω 0 hω_ne := by
        ext i j
        rw [autCornerRaw_apply, autCornerOfParams_apply, autRowMatrix_autOfCaseOne]
        fin_cases i <;> fin_cases j <;> simp [autoMatCaseOne_apply, upperTwistedMat_apply]
      rw [autMulEquivCornerTorsion_val, hsub]
    obtain ⟨α, β, hα, hψ⟩ := autCornerSubgroup_eq_autCornerOfParams 16
      ⟨((autMulEquivCornerTorsion (by omega) (EvolutionAlgebra.stdBasis A₅)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne) ψ).1,
       ((autMulEquivCornerTorsion (by omega) (EvolutionAlgebra.stdBasis A₅)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne) ψ).2.1⟩
    have hcomm_sub : (⟨((autMulEquivCornerTorsion (by omega) (EvolutionAlgebra.stdBasis A₅)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne) z).1,
       ((autMulEquivCornerTorsion (by omega) (EvolutionAlgebra.stdBasis A₅)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne) z).2.1⟩ :
        AutCornerSubgroup ℂ 16) *
      ⟨((autMulEquivCornerTorsion (by omega) (EvolutionAlgebra.stdBasis A₅)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne) ψ).1,
       ((autMulEquivCornerTorsion (by omega) (EvolutionAlgebra.stdBasis A₅)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne) ψ).2.1⟩ =
      ⟨((autMulEquivCornerTorsion (by omega) (EvolutionAlgebra.stdBasis A₅)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne) ψ).1,
       ((autMulEquivCornerTorsion (by omega) (EvolutionAlgebra.stdBasis A₅)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne) ψ).2.1⟩ *
      ⟨((autMulEquivCornerTorsion (by omega) (EvolutionAlgebra.stdBasis A₅)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne) z).1,
       ((autMulEquivCornerTorsion (by omega) (EvolutionAlgebra.stdBasis A₅)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₅) hnorm hne) z).2.1⟩ := by
      rw [hz_eq, hψ, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq,
        autCornerOfParams_mul, autCornerOfParams_mul]
      congr 1
      · ring
      · have hω16 : ω ^ 16 = ω := by
          calc ω ^ 16 = (ω ^ 3) ^ 5 * ω := by ring
            _ = 1 ^ 5 * ω := by rw [hω_cubed]
            _ = ω := by ring
        rw [hω16]; ring
    exact congrArg (fun x : AutCornerSubgroup ℂ 16 ↦ x.1) hcomm_sub
  have hez_ne_one : e z ≠ 1 := fun h1 ↦ hz_ne_one (e.injective (h1.trans (map_one e).symm))
  obtain ⟨a, b, ha, hez⟩ := autCornerSubgroup_eq_autCornerOfParams 2 ⟨(e z).1, (e z).2.1⟩
  let g₁ : AutCornerTorsionSubgroup ℂ 2 (etaGcd (EvolutionAlgebra.structureMatrix
      (EvolutionAlgebra.stdBasis A₅))) :=
    ⟨(autCornerOfParams (K := ℂ) 2 1 1 one_ne_zero).1, by
      rw [mem_AutCornerTorsionSubgroup_iff]
      exact ⟨(autCornerOfParams (K := ℂ) 2 1 1 one_ne_zero).2, by
        rw [autCornerOfParams_apply]; simp [upperTwistedMat_apply]⟩⟩
  have hcomm1 := congrArg (fun x ↦ x.1) (congrArg e (hz_center (e.symm g₁)))
  rw [map_mul, map_mul, e.apply_symm_apply] at hcomm1
  have hcomm1' : autCornerOfParams 2 a b ha * autCornerOfParams 2 1 1 one_ne_zero =
      autCornerOfParams 2 1 1 one_ne_zero * autCornerOfParams 2 a b ha := by
    apply Subtype.ext
    have hez1 : (e z).1 = (autCornerOfParams 2 a b ha).1 := congrArg Subtype.val hez
    have hg1 : g₁.1 = (autCornerOfParams (K := ℂ) 2 1 1 one_ne_zero).1 := rfl
    simpa only [Subgroup.coe_mul, hez1, hg1] using hcomm1
  rw [autCornerOfParams_mul, autCornerOfParams_mul] at hcomm1'
  have ha_eq_a2 : a = a ^ 2 := by
    have h01 := congrArg (fun x ↦ x.1.1 0 1) hcomm1'
    change a * 1 + b * 1 ^ 2 = 1 * b + 1 * a ^ 2 at h01
    linear_combination h01
  have ha1 : a = 1 := by
    have hfac : a * (a - 1) = 0 := by linear_combination -ha_eq_a2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ha)
  let g₂ : AutCornerTorsionSubgroup ℂ 2 (etaGcd (EvolutionAlgebra.structureMatrix
      (EvolutionAlgebra.stdBasis A₅))) :=
    ⟨(autCornerOfParams (K := ℂ) 2 (-1) 0 (by norm_num)).1, by
      rw [mem_AutCornerTorsionSubgroup_iff]
      refine ⟨(autCornerOfParams (K := ℂ) 2 (-1) 0 (by norm_num)).2, ?_⟩
      rw [heta, autCornerOfParams_apply]
      simp [upperTwistedMat_apply]
      norm_num⟩
  have hcomm2 := congrArg (fun x ↦ x.1) (congrArg e (hz_center (e.symm g₂)))
  rw [map_mul, map_mul, e.apply_symm_apply] at hcomm2
  have hcomm2' : autCornerOfParams 2 a b ha * autCornerOfParams 2 (-1) 0 (by norm_num) =
      autCornerOfParams 2 (-1) 0 (by norm_num) * autCornerOfParams 2 a b ha := by
    apply Subtype.ext
    have hez1 : (e z).1 = (autCornerOfParams 2 a b ha).1 := congrArg Subtype.val hez
    have hg2 : g₂.1 = (autCornerOfParams (K := ℂ) 2 (-1) 0 (by norm_num)).1 := rfl
    simpa only [Subgroup.coe_mul, hez1, hg2] using hcomm2
  rw [autCornerOfParams_mul, autCornerOfParams_mul] at hcomm2'
  have hb0 : b = 0 := by
    have h01 := congrArg (fun x ↦ x.1.1 0 1) hcomm2'
    change a * 0 + b * (-1 : ℂ) ^ 2 = -1 * b + 0 * a ^ 2 at h01
    have h2b : (2 : ℂ) * b = 0 := by linear_combination h01
    exact (mul_eq_zero.mp h2b).resolve_left (by norm_num)
  subst ha1 hb0
  apply hez_ne_one
  apply Subtype.ext
  have hez_eq : (e z).1 = (autCornerOfParams (K := ℂ) 2 1 0 ha).1 := congrArg Subtype.val hez
  rw [hez_eq]
  ext i j
  rw [autCornerOfParams_apply]
  fin_cases i <;> fin_cases j <;> simp [upperTwistedMat_apply]

/-- **Complex counterexample to Proposition 4.5(ii)**: for the 3-dimensional complex nilpotent
evolution algebra with `a_{12} = a_{23} = 1` and `a_{13} = 0` (`I_A = ∅`, `rank A = 2`), `Aut(E)`
has a nontrivial central element of order `3` (with `α = e^{2πi/3}`, `β = 0`), whereas `H₂` over
`ℂ` has trivial center (`Subgroup.center (AutCornerSubgroup ℂ 2) = ⊥`), so `Aut(E)` is not
isomorphic to `H₂`. -/
theorem not_nonempty_autMulEquivH2_complex_counterexample :
    let A₃ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦
        if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) then 1 else 0
    IsEmpty ((EvolutionAlgebra.OfMatrix A₃ ≃ₙₐ[ℂ] EvolutionAlgebra.OfMatrix A₃) ≃*
      AutCornerSubgroup ℂ 2) := by
  intro A₃
  refine ⟨fun e ↦ ?_⟩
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
  let ω : ℂ := Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) / 3)
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hω_ne_one : ω ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have hre : 2 * Real.pi / 3 = (m : ℝ) * (2 * Real.pi) := by
      have h1' := congrArg Complex.im hm; simpa using h1'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hm_eq : ((2 : ℕ) : ℝ) = ((6 * m : ℤ) : ℝ) := by
      push_cast; exact mul_right_cancel₀ hpi (by linarith)
    have hm_int : (2 : ℤ) = 6 * m := Int.cast_injective (α := ℝ) hm_eq
    omega
  have hω_cubed : ω ^ 3 = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I) / 3) =
        2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  let z : EvolutionAlgebra.OfMatrix A₃ ≃ₙₐ[ℂ] EvolutionAlgebra.OfMatrix A₃ :=
    autOfCaseTwo (by omega) (EvolutionAlgebra.stdBasis A₃)
      (EvolutionAlgebra.isNaturalBasis_stdBasis A₃) hnorm hemp ω 0 hω_ne
  have hz_ne_one : z ≠ 1 := by
    intro h1
    have hrow := congrArg (autRowMatrix (EvolutionAlgebra.stdBasis A₃)) h1
    rw [autRowMatrix_autOfCaseTwo, autRowMatrix_one] at hrow
    have h00 := congrFun (congrFun hrow 0) 0
    simp only [autoMatCaseTwo_apply, Fin.val_zero, pow_zero, pow_one, ↓reduceIte,
      Matrix.one_apply_eq] at h00
    exact hω_ne_one h00
  have hz_center : ∀ ψ : EvolutionAlgebra.OfMatrix A₃ ≃ₙₐ[ℂ] EvolutionAlgebra.OfMatrix A₃,
      z * ψ = ψ * z := by
    intro ψ
    apply (autMulEquivCorner (by omega) (EvolutionAlgebra.stdBasis A₃)
      (EvolutionAlgebra.isNaturalBasis_stdBasis A₃) hnorm hemp).injective
    rw [map_mul, map_mul]
    have hz_eq : (autMulEquivCorner (by omega) (EvolutionAlgebra.stdBasis A₃)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₃) hnorm hemp) z =
        (autCornerOfParams 4 ω 0 hω_ne)⁻¹ := by
      rw [autMulEquivCorner_apply]
      refine congrArg Inv.inv (Subtype.ext ?_)
      ext i j
      rw [autCornerRaw_apply, autCornerOfParams_apply, autRowMatrix_autOfCaseTwo]
      fin_cases i <;> fin_cases j <;> simp [autoMatCaseTwo_apply, upperTwistedMat_apply]
    obtain ⟨α, β, hα, hψ⟩ := autCornerSubgroup_eq_autCornerOfParams 4
      ((autMulEquivCorner (by omega) (EvolutionAlgebra.stdBasis A₃)
        (EvolutionAlgebra.isNaturalBasis_stdBasis A₃) hnorm hemp) ψ)
    rw [hz_eq, hψ, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq,
      autCornerOfParams_mul, autCornerOfParams_mul]
    congr 1
    · ring
    · have hω4 : ω ^ 4 = ω := by calc ω ^ 4 = ω ^ 3 * ω := by ring
        _ = 1 * ω := by rw [hω_cubed]
        _ = ω := one_mul ω
      rw [hω4]; ring
  have hez_ne_one : e z ≠ 1 := fun h1 ↦ hz_ne_one (e.injective (h1.trans (map_one e).symm))
  obtain ⟨a, b, ha, hez⟩ := autCornerSubgroup_eq_autCornerOfParams 2 (e z)
  have hcomm1 := congrArg e (hz_center (e.symm (autCornerOfParams 2 1 1 one_ne_zero)))
  rw [map_mul, map_mul, e.apply_symm_apply, hez, autCornerOfParams_mul,
    autCornerOfParams_mul] at hcomm1
  have ha_eq_a2 : a = a ^ 2 := by
    have h01 := congrArg (fun x ↦ x.1.1 0 1) hcomm1
    change a * 1 + b * 1 ^ 2 = 1 * b + 1 * a ^ 2 at h01
    linear_combination h01
  have ha1 : a = 1 := by
    have hfac : a * (a - 1) = 0 := by linear_combination -ha_eq_a2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ha)
  have hcomm2 := congrArg e (hz_center (e.symm (autCornerOfParams 2 2 0 (by norm_num))))
  rw [map_mul, map_mul, e.apply_symm_apply, hez, autCornerOfParams_mul,
    autCornerOfParams_mul] at hcomm2
  have hb0 : b = 0 := by
    have h01 := congrArg (fun x ↦ x.1.1 0 1) hcomm2
    change a * 0 + b * 2 ^ 2 = 2 * b + 0 * a ^ 2 at h01
    have h2b : (2 : ℂ) * b = 0 := by linear_combination h01
    exact (mul_eq_zero.mp h2b).resolve_left (by norm_num)
  apply hez_ne_one
  simp only [hez, ha1, hb0]
  ext i j
  rw [autCornerOfParams_apply]
  fin_cases i <;> fin_cases j <;> simp [upperTwistedMat_apply]

/-- `autoPhi A 1 r = 0` whenever `1 ≤ r` and `r + 1 < n`. -/
lemma autoPhi_one_eq_zero {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (r : ℕ) (hr : 1 ≤ r ∧ r + 1 < n) :
    autoPhi A (1 : K) r = 0 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rw [autoPhi_eq A (1 : K) hr]
    simp only [one_pow, sub_self, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' := Finset.mem_Ico.mp hk
    rw [ih k hk'.2 ⟨hk'.1, by omega⟩, mul_zero]

/-- **Corollary 4.6(i)** (`\label{cor_exp}`, over any `RCLike` field `ℝ` or `ℂ`):
when `I_A ≠ ∅`, `exp(Der(E)) ≃* H'₁`. -/
noncomputable def expDerSubgroupCaseOne_mulEquiv_H1Prime {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [FiniteDimensional 𝕜 E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) 𝕜 E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty) :
    expDerSubgroupCaseOne hn b hb hA hne ≃* ExpCornerUnipotentSubgroup 𝕜 :=
  MulEquiv.ofBijective
    ({ toFun := fun φ ↦
        ⟨(autCornerRaw hn b hb hA φ.1)⁻¹.1, by
          obtain ⟨β, hrow⟩ := (mem_expDerSet_iff_caseOne hn b hb hA hne φ.1).mp φ.2
          rw [mem_ExpCornerUnipotentSubgroup_iff]
          have h10 : (autCornerRaw hn b hb hA φ.1)⁻¹.1.1 1 0 = 0 :=
            ((mem_AutCornerSubgroup_iff _ _).mp (autCornerRaw hn b hb hA φ.1)⁻¹.2).1
          have h00_raw : (autCornerRaw hn b hb hA φ.1).1.1 0 0 = 1 := by
            change autRowMatrix b φ.1 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1
            rw [hrow]; simp [expDerMatCaseOne_apply]
          have h00 : (autCornerRaw hn b hb hA φ.1)⁻¹.1.1 0 0 = 1 := by
            have hmul := congrFun (congrFun (autCornerRaw hn b hb hA φ.1).1.val_inv 0) 0
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at hmul
            change (autCornerRaw hn b hb hA φ.1).1.1 0 0 *
              (autCornerRaw hn b hb hA φ.1)⁻¹.1.1 0 0 +
              (autCornerRaw hn b hb hA φ.1).1.1 0 1 *
              (autCornerRaw hn b hb hA φ.1)⁻¹.1.1 1 0 = 1 at hmul
            rw [h00_raw, h10, one_mul, mul_zero, add_zero] at hmul
            exact hmul
          refine ⟨⟨h10, ?_⟩, h00⟩
          have h11 := ((mem_AutCornerSubgroup_iff _ _).mp (autCornerRaw hn b hb hA φ.1)⁻¹.2).2
          rw [h11, h00, one_pow, one_pow]⟩
       map_one' := Subtype.ext (by simp [autCornerRaw_one])
       map_mul' := fun φ ψ ↦ Subtype.ext (by
         change (autCornerRaw hn b hb hA (φ.1 * ψ.1))⁻¹.1 =
           ((autCornerRaw hn b hb hA φ.1)⁻¹ * (autCornerRaw hn b hb hA ψ.1)⁻¹).1
         rw [autCornerRaw_mul hn b hb hA φ.1 ψ.1, mul_inv_rev]) } :
      expDerSubgroupCaseOne hn b hb hA hne →* ExpCornerUnipotentSubgroup 𝕜)
    ⟨fun φ ψ h ↦ by
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk] at h
      have hval : ((autCornerRaw hn b hb hA φ.1)⁻¹).1 = ((autCornerRaw hn b hb hA ψ.1)⁻¹).1 :=
        congrArg (fun x ↦ x.1) h
      exact Subtype.ext (autCornerRaw_injective hn b hb hA (inv_injective (Subtype.ext hval))),
     fun g ↦ by
      let g₀ : AutCornerSubgroup 𝕜 2 := ⟨g.1, ((mem_ExpCornerUnipotentSubgroup_iff g.1).mp g.2).1⟩
      obtain ⟨α, β, hα, hg⟩ := autCornerSubgroup_eq_autCornerOfParams 2 g₀⁻¹
      have hα1 : α = 1 := by
        have h00 : (g₀⁻¹).1.1 0 0 = α := by
          rw [hg, autCornerOfParams_apply]; simp [upperTwistedMat_apply]
        rw [← h00]
        exact ((mem_ExpCornerUnipotentSubgroup_iff (g₀⁻¹).1).mp
          ((ExpCornerUnipotentSubgroup 𝕜).inv_mem g.2)).2
      subst hα1
      have h1_eta : (1 : 𝕜) ^ etaGcd (EvolutionAlgebra.structureMatrix b) = 1 := one_pow _
      refine ⟨⟨autOfCaseOne hn b hb hA hne 1 β h1_eta, by
        change autOfCaseOne hn b hb hA hne 1 β h1_eta ∈ expDerSet 𝕜 E
        rw [mem_expDerSet_iff_caseOne hn b hb hA hne]
        refine ⟨β, ?_⟩
        rw [autRowMatrix_autOfCaseOne]
        ext i j
        simp only [autoMatCaseOne_apply, expDerMatCaseOne_apply, one_pow]
        split_ifs with h1 h2 h3
        · rfl
        · rfl
        · exact autoPhi_one_eq_zero _ _ (by omega)
        · rfl⟩, Subtype.ext ?_⟩
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
      have hraw : (autCornerRaw hn b hb hA (autOfCaseOne hn b hb hA hne 1 β h1_eta)).1 =
          g.1⁻¹ := by
        have hginv : g.1⁻¹ = (autCornerOfParams 2 1 β hα).1 := congrArg Subtype.val hg
        rw [hginv]
        ext i j
        rw [autCornerRaw_apply, autCornerOfParams_apply, autRowMatrix_autOfCaseOne]
        have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h' ↦ by
          have := congrArg Fin.val h'; dsimp at this; omega
        fin_cases i <;> fin_cases j <;> simp [autoMatCaseOne_apply, h0_ne, upperTwistedMat_apply]
      change ((autCornerRaw hn b hb hA (autOfCaseOne hn b hb hA hne 1 β h1_eta)).1)⁻¹ = g.1
      rw [hraw, inv_inv]⟩

/-- **Corollary 4.6(ii) over `ℝ`**: when `I_A = ∅`,
`exp(Der(E)) ≃* H'₂`. -/
noncomputable def expDerSubgroupCaseTwoReal_mulEquiv_H2Prime {n : ℕ} {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
    [FiniteDimensional ℝ E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) ℝ E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅) :
    expDerSubgroupCaseTwoReal hn b hb hA hemp ≃* ExpCornerRealSubgroup :=
  MulEquiv.ofBijective
    ({ toFun := fun φ ↦
        ⟨(autMulEquivH2Real hn b hb hA hemp φ.1).1, by
          rw [mem_ExpCornerRealSubgroup_iff]
          refine ⟨(autMulEquivH2Real hn b hb hA hemp φ.1).2, ?_⟩
          obtain ⟨α, β, hrow⟩ := (mem_expDerSet_iff_caseTwo_real hn b hb hA hemp φ.1).mp φ.2
          have hinv00 : (autCornerRaw hn b hb hA φ.1)⁻¹.1.1 0 0 =
              (autRowMatrix b φ.1 ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹ := by
            have hmul := congrFun (congrFun (autCornerRaw hn b hb hA φ.1).1.val_inv 0) 0
            have h10 : (autCornerRaw hn b hb hA φ.1)⁻¹.1.1 1 0 = 0 :=
              ((mem_AutCornerSubgroup_iff _ _).mp (autCornerRaw hn b hb hA φ.1)⁻¹.2).1
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at hmul
            change autRowMatrix b φ.1 ⟨0, by omega⟩ ⟨0, by omega⟩ *
              (autCornerRaw hn b hb hA φ.1)⁻¹.1.1 0 0 +
              autRowMatrix b φ.1 ⟨0, by omega⟩ ⟨n - 1, by omega⟩ *
              (autCornerRaw hn b hb hA φ.1)⁻¹.1.1 1 0 = 1 at hmul
            rw [h10, mul_zero, add_zero] at hmul
            exact (inv_eq_of_mul_eq_one_right hmul).symm
          obtain ⟨a₀, b₀, ha₀, hraw⟩ :=
            autCornerSubgroup_eq_autCornerOfParams (2 ^ (n - 1)) (autCornerRaw hn b hb hA φ.1)⁻¹
          have hraw0 : (autCornerRaw hn b hb hA φ.1)⁻¹.1.1 0 0 = a₀ := by
            have := congrArg (fun x ↦ x.1.1 0 0) hraw
            rw [autCornerOfParams_apply] at this
            simpa [upperTwistedMat_apply] using this
          have hcorner_eq : autMulEquivH2Real hn b hb hA hemp φ.1 =
              (autCornerEquivReal hn).symm (autCornerRaw hn b hb hA φ.1)⁻¹ := rfl
          have h00 : (autMulEquivH2Real hn b hb hA hemp φ.1).1.1 0 0 =
              ((autRowMatrix b φ.1 ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹) ^ (2 ^ (n - 1) - 1) := by
            rw [hcorner_eq, hraw, autCornerEquivReal_symm_apply, autCornerOfParams_apply]
            simp only [upperTwistedMat_apply, and_self, ↓reduceIte]
            rw [← hraw0, hinv00]
          rw [h00, hrow]
          simp only [expDerMatCaseTwo_apply, pow_zero, Nat.cast_one, one_mul, ↓reduceIte,
            ← Real.exp_eq_exp_ℝ]
          refine ⟨-(((2 ^ (n - 1) - 1 : ℕ) : ℝ) * α), ?_⟩
          rw [← Real.exp_neg, ← Real.exp_nat_mul, mul_neg]⟩
       map_one' := Subtype.ext (by simp)
       map_mul' := fun φ ψ ↦ Subtype.ext (by
         change (autMulEquivH2Real hn b hb hA hemp (φ.1 * ψ.1)).1 =
           (autMulEquivH2Real hn b hb hA hemp φ.1 * autMulEquivH2Real hn b hb hA hemp ψ.1).1
         rw [map_mul]) } :
      expDerSubgroupCaseTwoReal hn b hb hA hemp →* ExpCornerRealSubgroup)
    ⟨fun φ ψ h ↦ by
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk] at h
      have hval : (autMulEquivH2Real hn b hb hA hemp φ.1).1 =
          (autMulEquivH2Real hn b hb hA hemp ψ.1).1 := congrArg (fun x ↦ x.1) h
      exact Subtype.ext ((autMulEquivH2Real hn b hb hA hemp).injective (Subtype.ext hval)),
     fun g ↦ by
      let φ := (autMulEquivH2Real hn b hb hA hemp).symm
        ⟨g.1, ((mem_ExpCornerRealSubgroup_iff g.1).mp g.2).1⟩
      obtain ⟨γ, hγ⟩ := ((mem_ExpCornerRealSubgroup_iff g.1).mp g.2).2
      have hm : Odd (2 ^ (n - 1) - 1) := odd_two_pow_sub_one hn
      have hm_ne : ((2 ^ (n - 1) - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.pos.ne'
      have hodd_exp : oddRoot (2 ^ (n - 1) - 1) (Real.exp γ) =
          Real.exp (γ / ((2 ^ (n - 1) - 1 : ℕ) : ℝ)) := by
        apply (Odd.strictMono_pow hm).injective
        dsimp only
        rw [oddRoot_pow hm, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm_ne]
      have hraw_eq : (autCornerRaw hn b hb hA φ)⁻¹ =
          autCornerEquivReal hn ⟨g.1, ((mem_ExpCornerRealSubgroup_iff g.1).mp g.2).1⟩ := by
        have happly := (autMulEquivH2Real hn b hb hA hemp).apply_symm_apply
          ⟨g.1, ((mem_ExpCornerRealSubgroup_iff g.1).mp g.2).1⟩
        exact (autCornerEquivReal hn).symm.injective
          (happly.trans ((autCornerEquivReal hn).symm_apply_apply _).symm)
      have h00_inv : ((autCornerRaw hn b hb hA φ)⁻¹).1.1 0 0 =
          Real.exp (γ / ((2 ^ (n - 1) - 1 : ℕ) : ℝ)) := by
        rw [hraw_eq, autCornerEquivReal_val]
        simp [upperTwistedMat_apply, hγ, hodd_exp]
      have h00_raw : autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ =
          Real.exp (-(γ / ((2 ^ (n - 1) - 1 : ℕ) : ℝ))) := by
        have hmul := congrFun (congrFun (autCornerRaw hn b hb hA φ).1.val_inv 0) 0
        have h10 : (autCornerRaw hn b hb hA φ)⁻¹.1.1 1 0 = 0 :=
          ((mem_AutCornerSubgroup_iff _ _).mp (autCornerRaw hn b hb hA φ)⁻¹.2).1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at hmul
        change (autCornerRaw hn b hb hA φ).1.1 0 0 *
          (autCornerRaw hn b hb hA φ)⁻¹.1.1 0 0 +
          (autCornerRaw hn b hb hA φ).1.1 0 1 *
          (autCornerRaw hn b hb hA φ)⁻¹.1.1 1 0 = 1 at hmul
        rw [h00_inv, h10, mul_zero, add_zero] at hmul
        change autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ *
          Real.exp (γ / ((2 ^ (n - 1) - 1 : ℕ) : ℝ)) = 1 at hmul
        exact (eq_inv_of_mul_eq_one_left hmul).trans (Real.exp_neg _).symm
      refine ⟨⟨φ, ?_⟩, Subtype.ext ?_⟩
      · change φ ∈ expDerSet ℝ E
        rw [mem_expDerSet_iff_caseTwo_real hn b hb hA hemp]
        obtain ⟨α₀, β₀, _, hrow⟩ := (aut_iff_caseTwo hn b hb hA hemp).1 φ
        have hα₀ : α₀ = Real.exp (-(γ / ((2 ^ (n - 1) - 1 : ℕ) : ℝ))) := by
          have e0 := congrFun (congrFun hrow ⟨0, by omega⟩) ⟨0, by omega⟩
          simp only [autoMatCaseTwo_apply, pow_zero, pow_one, ↓reduceIte] at e0
          rw [← e0, h00_raw]
        refine ⟨-(γ / ((2 ^ (n - 1) - 1 : ℕ) : ℝ)), β₀, ?_⟩
        rw [hrow, hα₀]; ext i j
        simp only [autoMatCaseTwo_apply, expDerMatCaseTwo_apply, ← Real.exp_eq_exp_ℝ,
          ← Real.exp_nat_mul]
        split_ifs <;> ring
      · dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
        exact congrArg Subtype.val ((autMulEquivH2Real hn b hb hA hemp).apply_symm_apply
          ⟨g.1, ((mem_ExpCornerRealSubgroup_iff g.1).mp g.2).1⟩)⟩

end ComplexAutIsoCounterexamples

/-! ### 2. Quotient group `Aut(E) / exp(Der(E))` (Proposition 4.7) -/

section Quotients

/-- The subgroup `G = { u ∈ 𝕜ˣ | u ^ η = 1 }` of `η`-th roots of unity in `𝕜ˣ`. -/
def rootsOfUnitySubgroup (𝕜 : Type*) [Field 𝕜] (η : ℕ) : Subgroup 𝕜ˣ where
  carrier := {u | (u : 𝕜) ^ η = 1}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    have hu' : (u : 𝕜) ^ η = 1 := hu
    have hv' : (v : 𝕜) ^ η = 1 := hv
    change ((u * v : 𝕜ˣ) : 𝕜) ^ η = 1; simp [mul_pow, hu', hv']
  inv_mem' {u} hu := by
    have hu' : (u : 𝕜) ^ η = 1 := hu
    change ((u⁻¹ : 𝕜ˣ) : 𝕜) ^ η = 1; simp [inv_pow, hu']

/-- Membership characterization for `rootsOfUnitySubgroup`. -/
@[simp] theorem mem_rootsOfUnitySubgroup_iff {𝕜 : Type*} [Field 𝕜] (η : ℕ) (u : 𝕜ˣ) :
    u ∈ rootsOfUnitySubgroup 𝕜 η ↔ (u : 𝕜) ^ η = 1 := Iff.rfl

/-- Homomorphism extracting the `(0, 0)` diagonal unit of `autRowMatrix b φ`. -/
noncomputable def topLeftUnitHom {n : ℕ} {K E : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (hn : 2 ≤ n) (b : Module.Basis (Fin n) K E) (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b)) :
    (E ≃ₙₐ[K] E) →* Kˣ where
  toFun φ :=
    Units.mk0 (autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩) (by
      by_cases hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty
      · obtain ⟨α, _, hα, hrow⟩ := (aut_iff_caseOne hn b hb hA hne).1 φ
        have e0 : autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ = α := by
          rw [hrow]; simp [autoMatCaseOne_apply]
        rw [e0]; intro h0
        rw [h0, zero_pow (Nat.ne_of_gt (etaGcd_pos hne))] at hα
        exact zero_ne_one hα
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        obtain ⟨α, _, hα, hrow⟩ := (aut_iff_caseTwo hn b hb hA hne).1 φ
        have e0 : autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ = α := by
          rw [hrow]; simp [autoMatCaseTwo_apply]
        rwa [e0])
  map_one' := Units.ext (by simp)
  map_mul' φ ψ := Units.ext (by
    have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h' ↦ by
      have := congrArg Fin.val h'; dsimp at this; omega
    have hrow0 : ∀ l : Fin n, l ≠ ⟨0, by omega⟩ →
        autRowMatrix b ψ ⟨0, by omega⟩ l * autRowMatrix b φ l ⟨0, by omega⟩ = 0 := by
      intro l hl0
      by_cases hln : l.val = n - 1
      · have hlast : l = ⟨n - 1, by omega⟩ := Fin.ext hln
        have h0 : autRowMatrix b φ ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
          by_cases hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty
          · obtain ⟨α, β, _, h1⟩ := (aut_iff_caseOne hn b hb hA hne).1 φ
            rw [h1]; simp [autoMatCaseOne_apply, h0_ne.symm, show n - 1 ≠ 0 by omega,
              show 0 ≠ n - 1 by omega]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            obtain ⟨α, β, _, h1⟩ := (aut_iff_caseTwo hn b hb hA hne).1 φ
            rw [h1]; simp [autoMatCaseTwo_apply, h0_ne.symm, show n - 1 ≠ 0 by omega,
              show 0 ≠ n - 1 by omega]
        rw [hlast, h0, mul_zero]
      · have h0 : autRowMatrix b ψ ⟨0, by omega⟩ l = 0 := by
          by_cases hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty
          · obtain ⟨α, β, _, h2⟩ := (aut_iff_caseOne hn b hb hA hne).1 ψ
            rw [h2]; simp [autoMatCaseOne_apply, hl0.symm, hln]
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            obtain ⟨α, β, _, h2⟩ := (aut_iff_caseTwo hn b hb hA hne).1 ψ
            rw [h2]; simp [autoMatCaseTwo_apply, hl0.symm, hln]
        rw [h0, zero_mul]
    change autRowMatrix b (φ * ψ) ⟨0, by omega⟩ ⟨0, by omega⟩ =
      autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ *
        autRowMatrix b ψ ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [autRowMatrix_mul, Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · exact mul_comm _ _
    · intro l _ hl0; exact hrow0 l hl0
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim)

/-- **Proposition 4.7(i)**: when `I_A ≠ ∅`, `Aut(E) / exp(Der(E)) ≃* G`, where `G` is the group
of `η`-th roots of unity. -/
noncomputable def quotientExpDer_mulEquiv_rootsOfUnity {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [FiniteDimensional 𝕜 E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) 𝕜 E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty) :
    have := expDerSubgroupCaseOne_normal hn b hb hA hne
    ((E ≃ₙₐ[𝕜] E) ⧸ expDerSubgroupCaseOne hn b hb hA hne) ≃*
      rootsOfUnitySubgroup 𝕜 (etaGcd (EvolutionAlgebra.structureMatrix b)) := by
  have : (expDerSubgroupCaseOne hn b hb hA hne).Normal :=
    expDerSubgroupCaseOne_normal hn b hb hA hne
  let η := etaGcd (EvolutionAlgebra.structureMatrix b)
  let π : (E ≃ₙₐ[𝕜] E) →* rootsOfUnitySubgroup 𝕜 η :=
    (topLeftUnitHom hn b hb hA).codRestrict (rootsOfUnitySubgroup 𝕜 η) fun φ ↦ by
      obtain ⟨α, _, hα, hrow⟩ := (aut_iff_caseOne hn b hb hA hne).1 φ
      have e0 : autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ = α := by
        rw [hrow]; simp [autoMatCaseOne_apply]
      change (autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩) ^ η = 1; rwa [e0]
  have hker : π.ker = expDerSubgroupCaseOne hn b hb hA hne := by
    ext φ
    simp only [MonoidHom.mem_ker, Subtype.ext_iff, Units.ext_iff, OneMemClass.coe_one,
      Units.val_one, π, topLeftUnitHom]
    change autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 ↔ φ ∈ expDerSet 𝕜 E
    rw [mem_expDerSet_iff_caseOne hn b hb hA hne]
    refine ⟨fun h00 ↦ ?_, fun ⟨β, hrow⟩ ↦ by rw [hrow]; simp [expDerMatCaseOne_apply]⟩
    obtain ⟨α, β, _, hrow⟩ := (aut_iff_caseOne hn b hb hA hne).1 φ
    have hα1 : α = 1 := by
      have e0 := congrFun (congrFun hrow ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [autoMatCaseOne_apply, pow_zero, pow_one, ↓reduceIte] at e0; rw [← e0, h00]
    subst hα1; refine ⟨β, ?_⟩; rw [hrow]; ext i j
    simp only [autoMatCaseOne_apply, expDerMatCaseOne_apply, one_pow]
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · exact autoPhi_one_eq_zero _ _ (by omega)
    · rfl
  have hsurj : Function.Surjective π := fun u ↦ by
    have hu : ((u : 𝕜ˣ) : 𝕜) ^ etaGcd (EvolutionAlgebra.structureMatrix b) = 1 := u.2
    refine ⟨autOfCaseOne hn b hb hA hne ((u : 𝕜ˣ) : 𝕜) 0 hu, Subtype.ext (Units.ext ?_)⟩
    change autRowMatrix b (autOfCaseOne hn b hb hA hne ((u : 𝕜ˣ) : 𝕜) 0 hu)
      ⟨0, by omega⟩ ⟨0, by omega⟩ = ((u : 𝕜ˣ) : 𝕜)
    rw [autRowMatrix_autOfCaseOne]; simp [autoMatCaseOne_apply]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hsurj)

/-- **Proposition 4.7(i)** in literal `G / {1}` form:
`Aut(E) / exp(Der(E)) ≃* G / ⊥`. -/
noncomputable def quotientExpDer_mulEquiv_rootsOfUnity_quotientBot {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NonUnitalNonAssocRing E] [Module 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [FiniteDimensional 𝕜 E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) 𝕜 E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty) :
    have := expDerSubgroupCaseOne_normal hn b hb hA hne
    ((E ≃ₙₐ[𝕜] E) ⧸ expDerSubgroupCaseOne hn b hb hA hne) ≃*
      (rootsOfUnitySubgroup 𝕜 (etaGcd (EvolutionAlgebra.structureMatrix b)) ⧸
        (⊥ : Subgroup (rootsOfUnitySubgroup 𝕜 (etaGcd (EvolutionAlgebra.structureMatrix b))))) := by
  have : (expDerSubgroupCaseOne hn b hb hA hne).Normal :=
    expDerSubgroupCaseOne_normal hn b hb hA hne
  exact (quotientExpDer_mulEquiv_rootsOfUnity hn b hb hA hne).trans
    (QuotientGroup.quotientBot
      (G := rootsOfUnitySubgroup 𝕜 (etaGcd (EvolutionAlgebra.structureMatrix b)))).symm

/-- The subgroup `exp(ℝ) = { u ∈ ℝˣ | ∃ α : ℝ, (u : ℝ) = Real.exp α }` of `ℝˣ`. -/
def expRangeSubgroupReal : Subgroup ℝˣ where
  carrier := {u | ∃ α : ℝ, (u : ℝ) = Real.exp α}
  one_mem' := ⟨0, by simp⟩
  mul_mem' {u v} := fun ⟨α, hα⟩ ⟨β, hβ⟩ ↦ ⟨α + β, by simp [hα, hβ, Real.exp_add]⟩
  inv_mem' {u} := fun ⟨α, hα⟩ ↦ ⟨-α, by simp [hα, Real.exp_neg]⟩

/-- Membership characterization for `expRangeSubgroupReal`. -/
@[simp] theorem mem_expRangeSubgroupReal_iff (u : ℝˣ) :
    u ∈ expRangeSubgroupReal ↔ ∃ α : ℝ, (u : ℝ) = Real.exp α := Iff.rfl

/-- **Proposition 4.7(ii) over `ℝ`**: when `I_A = ∅`,
`Aut(E) / exp(Der(E)) ≃* ℝˣ / exp(ℝ)`. -/
noncomputable def quotientExpDer_mulEquiv_unitsModExpReal {n : ℕ} {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℝ E] [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]
    [FiniteDimensional ℝ E] (hn : 2 ≤ n) (b : Module.Basis (Fin n) ℝ E)
    (hb : EvolutionAlgebra.IsNaturalBasis b)
    (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
    (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅) :
    have := expDerSubgroupCaseTwoReal_normal hn b hb hA hemp
    ((E ≃ₙₐ[ℝ] E) ⧸ expDerSubgroupCaseTwoReal hn b hb hA hemp) ≃*
      (ℝˣ ⧸ expRangeSubgroupReal) := by
  have : (expDerSubgroupCaseTwoReal hn b hb hA hemp).Normal :=
    expDerSubgroupCaseTwoReal_normal hn b hb hA hemp
  let π : (E ≃ₙₐ[ℝ] E) →* (ℝˣ ⧸ expRangeSubgroupReal) :=
    (QuotientGroup.mk' expRangeSubgroupReal).comp (topLeftUnitHom hn b hb hA)
  have hker : π.ker = expDerSubgroupCaseTwoReal hn b hb hA hemp := by
    ext φ
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, mem_expRangeSubgroupReal_iff, π, topLeftUnitHom]
    change (∃ α : ℝ, autRowMatrix b φ ⟨0, by omega⟩ ⟨0, by omega⟩ = Real.exp α) ↔
      φ ∈ expDerSet ℝ E
    rw [mem_expDerSet_iff_caseTwo_real hn b hb hA hemp]
    refine ⟨fun ⟨α, h00⟩ ↦ ?_, fun ⟨α, β, hrow⟩ ↦ ⟨α, by
      rw [hrow]; simp [expDerMatCaseTwo_apply, Real.exp_eq_exp_ℝ]⟩⟩
    obtain ⟨α₀, β₀, _, hrow⟩ := (aut_iff_caseTwo hn b hb hA hemp).1 φ
    have hα₀ : α₀ = Real.exp α := by
      have e0 := congrFun (congrFun hrow ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [autoMatCaseTwo_apply, pow_zero, pow_one, ↓reduceIte] at e0; rw [← e0, h00]
    refine ⟨α, β₀, ?_⟩; rw [hrow, hα₀]; ext i j
    simp only [autoMatCaseTwo_apply, expDerMatCaseTwo_apply, ← Real.exp_eq_exp_ℝ,
      ← Real.exp_nat_mul]
    split_ifs <;> ring
  have hsurj : Function.Surjective π := fun q ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨autOfCaseTwo hn b hb hA hemp (u : ℝ) 0 u.ne_zero, ?_⟩
    simp only [π, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    congr 1; apply Units.ext
    change autRowMatrix b (autOfCaseTwo hn b hb hA hemp (u : ℝ) 0 u.ne_zero)
      ⟨0, by omega⟩ ⟨0, by omega⟩ = (u : ℝ)
    rw [autRowMatrix_autOfCaseTwo]; simp [autoMatCaseTwo_apply]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hsurj)

end Quotients

end Papers.arxiv_2207_02684
