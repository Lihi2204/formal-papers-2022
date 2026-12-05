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

public import Papers.arxiv_2207_02684.Automorphisms
public import Papers.arxiv_2207_02684.Derivations
public import Papers.arxiv_2207_02684.ExpDer
public import Papers.arxiv_2207_02684.GroupStructure
public import Papers.arxiv_2207_02684.NormedAlgebra
public import Papers.arxiv_2207_02684.Preliminaries
public import Papers.arxiv_2207_02684.QuotientStructure

/-!
# On $\exp(\mathrm{Der}(E))$ of Nilpotent Evolution Algebras (`arXiv:2207.02684`)

Root re-export module for the Lean 4 formalization of:
*Farrukh Mukhamedov, Otabek Khakimov, and Izzat Qaralleh*,
"On $\exp(\mathrm{Der}(E))$ of nilpotent evolution algebras", `arXiv:2207.02684` (v1),
under standard Lean axioms.

## Submodules

- `Papers.arxiv_2207_02684.Preliminaries`: lower central series (`E^k`, `\eqref{E^k}`),
  rank-`n - 1` nilpotency characterization (`Theorem 2.1`),
  triangular/normalized natural bases (`\eqref{evolalg}`), off-superdiagonal support `I_A`
  (`\eqref{A_a_ijneq0}`), and `η = gcd(2^{j - i} - 1)` (`\eqref{eta}`).
- `Papers.arxiv_2207_02684.Derivations`: classification of `Der(E)` in Case (i) (`I_A ≠ ∅`)
  and Case (ii) (`I_A = ∅`) (`Theorem 3.1`).
- `Papers.arxiv_2207_02684.Automorphisms`: classification of `Aut(E)` in Case (i) (`I_A ≠ ∅`)
  and Case (ii) (`I_A = ∅`) (`Theorem 3.2`).
- `Papers.arxiv_2207_02684.NormedAlgebra`: algebra norm `‖·‖_γ` (`Theorem 4.1`,
  `\eqref{FF2}`, `\eqref{normx}`), exponential map `exp : Der(E) → Aut(E)`, and ODE uniqueness
  `ẋ = d(x) ⟹ x(t) = exp(t d)(x(0))`.
- `Papers.arxiv_2207_02684.ExpDer`: explicit matrix description of `exp(Der(E))` in Case (i)
  and Case (ii) (`Proposition 4.4`), complex counterexample in Case (ii),
  and coordinate trajectories for `ẋ = D x` (`Example 1`).
- `Papers.arxiv_2207_02684.GroupStructure`: normal subgroup structure of `exp(Der(E)) ⊴ Aut(E)`
  (`Theorem 4.2`, `\eqref{eq33}`–`\eqref{eq36}`), group isomorphisms `Aut(E) ≃* H₁, H₂` over `ℝ`
  (`Proposition 4.5`), and complex counterexample to Theorem 4.2.
- `Papers.arxiv_2207_02684.QuotientStructure`: complex counterexamples to Proposition 4.5
  (`Aut(E) ≇ H₁, H₂`), `exp(Der(E)) ≃* H₁', H₂'` (`Corollary 4.6`), and
  quotient group isomorphisms `Aut(E) / exp(Der(E)) ≃* G` and `Aut(E) / exp(Der(E)) ≃* ℝˣ / {e^α}`
  (`Proposition 4.7`, Section 4).
-/

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2207_02684

public section

/-- **Intended-domain witness for Case (i) (`I_A ≠ ∅`)**: the `4`-dimensional real nilpotent
evolution algebra with `a_{0,1} = a_{1,2} = a_{2,3} = a_{0,2} = 1` satisfies all standing
hypotheses (`IsNaturalBasis`, `IsNilpotent`, `finrank E² = n - 1 = 3`,
`IsNormalizedMaxNilpMatrix`, and `(offSuperdiagSupport A).Nonempty` with `η = 2`), so
`expDerSubgroupCaseOne`, `autMulEquivH1Real`, `expDerSubgroupCaseOne_mulEquiv_H1Prime`, and
`quotientExpDer_mulEquiv_rootsOfUnity` are jointly inhabited. -/
theorem nonvacuity_caseOne_dim4 :
    let A₄ : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j ↦
        if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) ∨
            (i.val = 2 ∧ j.val = 3) ∨ (i.val = 0 ∧ j.val = 2) then 1 else 0
    let b := EvolutionAlgebra.stdBasis A₄
    have : FiniteDimensional ℝ (EvolutionAlgebra.OfMatrix A₄) := b.finiteDimensional_of_finite
    ∃ (hb : EvolutionAlgebra.IsNaturalBasis b)
      (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
      (hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty),
      NonAssocAlgebra.IsNilpotent ℝ (EvolutionAlgebra.OfMatrix A₄) ∧
      Module.finrank ℝ (NonAssocAlgebra.squareSubmodule ℝ (EvolutionAlgebra.OfMatrix A₄)) = 3 ∧
      etaGcd (EvolutionAlgebra.structureMatrix b) = 2 ∧
      (expDerSubgroupCaseOne (by omega) b hb hA hne).Normal ∧
      Nonempty ((EvolutionAlgebra.OfMatrix A₄ ≃ₙₐ[ℝ] EvolutionAlgebra.OfMatrix A₄) ≃*
        AutCornerTorsionSubgroup ℝ 2 (etaGcd (EvolutionAlgebra.structureMatrix b))) := by
  intro A₄ b hfd
  have hb : EvolutionAlgebra.IsNaturalBasis b := EvolutionAlgebra.isNaturalBasis_stdBasis A₄
  have hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b) := by
    rw [EvolutionAlgebra.structureMatrix_stdBasis]
    exact ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [A₄],
      fun i hi ↦ by fin_cases i <;> [simp [A₄]; simp [A₄]; simp [A₄]; exact absurd hi (by decide)]⟩
  have hne : (offSuperdiagSupport (EvolutionAlgebra.structureMatrix b)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by
      rw [mem_offSuperdiagSupport_iff, EvolutionAlgebra.structureMatrix_stdBasis]
      exact ⟨by decide, by decide, by simp [A₄]⟩⟩
  refine ⟨hb, hA, hne,
    (isNilpotent_iff_exists_strictlyUpperTriangular_fin b hb).mpr ⟨b, hb, hA.1⟩, ?_, ?_,
    expDerSubgroupCaseOne_normal (by omega) b hb hA hne,
    ⟨autMulEquivH1Real (by omega) b hb hA hne⟩⟩
  · rw [finrank_squareSubmodule_eq_rank_structureMatrix b hb]
    simpa using (isUpperMaxNilpMatrix_iff_strictlyUpperTriangular_and_rank (by omega)
      (EvolutionAlgebra.structureMatrix b)).mp
        ⟨hA.1, fun i hi ↦ by rw [hA.2 i hi]; exact one_ne_zero⟩ |>.2
  · have hsupp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) =
        {(⟨0, by omega⟩, ⟨2, by omega⟩)} := by
      ext ⟨i, j⟩; simp only [mem_offSuperdiagSupport_iff, Finset.mem_singleton, Prod.mk.injEq]
      rw [EvolutionAlgebra.structureMatrix_stdBasis]; fin_cases i <;> fin_cases j <;> simp [A₄]
    rw [etaGcd_eq_gcd, hsupp, Finset.gcd_singleton]; decide

/-- **Intended-domain witness for Case (ii) (`I_A = ∅`)**: the `3`-dimensional real nilpotent
evolution algebra with `a_{0,1} = a_{1,2} = 1` and `a_{0,2} = 0` satisfies all standing hypotheses
(`IsNaturalBasis`, `IsNilpotent`, `finrank E² = n - 1 = 2`, `IsNormalizedMaxNilpMatrix`, and
`offSuperdiagSupport A = ∅`), so `expDerSubgroupCaseTwoReal`, `autMulEquivH2Real`,
`expDerSubgroupCaseTwoReal_mulEquiv_H2Prime`, and `quotientExpDer_mulEquiv_unitsModExpReal` are
jointly inhabited. -/
theorem nonvacuity_caseTwo_dim3 :
    let A₃ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) then 1 else 0
    let b := EvolutionAlgebra.stdBasis A₃
    have : FiniteDimensional ℝ (EvolutionAlgebra.OfMatrix A₃) := b.finiteDimensional_of_finite
    ∃ (hb : EvolutionAlgebra.IsNaturalBasis b)
      (hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b))
      (hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅),
      NonAssocAlgebra.IsNilpotent ℝ (EvolutionAlgebra.OfMatrix A₃) ∧
      Module.finrank ℝ (NonAssocAlgebra.squareSubmodule ℝ (EvolutionAlgebra.OfMatrix A₃)) = 2 ∧
      (expDerSubgroupCaseTwoReal (by omega) b hb hA hemp).Normal ∧
      Nonempty ((EvolutionAlgebra.OfMatrix A₃ ≃ₙₐ[ℝ] EvolutionAlgebra.OfMatrix A₃) ≃*
        AutCornerSubgroup ℝ 2) := by
  intro A₃ b hfd
  have hb : EvolutionAlgebra.IsNaturalBasis b := EvolutionAlgebra.isNaturalBasis_stdBasis A₃
  have hA : IsNormalizedMaxNilpMatrix (EvolutionAlgebra.structureMatrix b) := by
    rw [EvolutionAlgebra.structureMatrix_stdBasis]
    exact ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [A₃],
      fun i hi ↦ by fin_cases i <;> [simp [A₃]; simp [A₃]; exact absurd hi (by decide)]⟩
  have hemp : offSuperdiagSupport (EvolutionAlgebra.structureMatrix b) = ∅ := by
    rw [EvolutionAlgebra.structureMatrix_stdBasis]; ext ⟨i, j⟩
    simp only [mem_offSuperdiagSupport_iff, Finset.notMem_empty, iff_false]
    fin_cases i <;> fin_cases j <;> simp [A₃]
  refine ⟨hb, hA, hemp,
    (isNilpotent_iff_exists_strictlyUpperTriangular_fin b hb).mpr ⟨b, hb, hA.1⟩, ?_,
    expDerSubgroupCaseTwoReal_normal (by omega) b hb hA hemp,
    ⟨autMulEquivH2Real (by omega) b hb hA hemp⟩⟩
  rw [finrank_squareSubmodule_eq_rank_structureMatrix b hb]
  simpa using (isUpperMaxNilpMatrix_iff_strictlyUpperTriangular_and_rank (by omega)
    (EvolutionAlgebra.structureMatrix b)).mp
      ⟨hA.1, fun i hi ↦ by rw [hA.2 i hi]; exact one_ne_zero⟩ |>.2

end

end Papers.arxiv_2207_02684
