module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gereon Koßmann, Lennart Binkowski, Lauritz
   van Luijk, Timo Ziegler, René Schwonnek, "Deep-Circuit QAOA", arXiv:2210.12406 (v3),
   https://arxiv.org/abs/2210.12406, DOI: https://doi.org/10.22331/q-2025-10-13-1882. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.UnitaryGeneration
public import Papers.arxiv_2210_12406.Landscape

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Universality, Critical Points, and Absence of Local Minima in Deep-Circuit QAOA

Asymptotic landscape theory for *Deep-Circuit QAOA* (`arXiv:2210.12406v3`, `main.tex`,
Sections III.2–III.4): universality of QAOA gate sets, equivalence between group-level and
Lie-algebraic universality, Altafini's controllability proof for severing classical objectives,
openness, density, and Lebesgue-null complement of universal problem instances, finite-depth
ground-state reachability, characterization of critical points as eigenstates (and computational
basis states for severing objectives), equivalence of local and global minima on the
accessible-state space, strict descent directions away from ground states, uniqueness of the
minimizer for severing objectives, and concrete two-qubit witnesses.

## Main declarations

- **Universality & four-way equivalence**: `IsUniversal`, `isSevering_iff_isStronglyRegular`,
  `supportGraph_mixerHamReal`, `generatedLieAlgebra_eq_su_of_isSevering`,
  `finiteDepthGroup_eq_top_of_generatedLieAlgebra_eq_su`,
  `isUniversal_of_generatedLieAlgebra_eq_su`, `asymptoticLieAlgebra_eq_su_of_isUniversal`,
  `generatedLieAlgebra_eq_su_of_asymptoticLieAlgebra_eq_su`,
  `isUniversal_iff_asymptoticLieAlgebra_eq_su`, `isUniversal_iff_generatedLieAlgebra_eq_su`,
  `isUniversal_iff_finiteDepthGroup_eq_top`.
- **Genericity & finite-depth ground-state reachability**: `isUniversal_of_isSevering`,
  `asymptoticLieAlgebra_eq_su_of_isSevering`, `isOpen_setOf_asymptoticLieAlgebra_eq_su`,
  `dense_setOf_asymptoticLieAlgebra_eq_su`,
  `volume_compl_setOf_asymptoticLieAlgebra_eq_su_eq_zero`, `isOpen_setOf_isUniversal`,
  `dense_setOf_isUniversal`, `volume_compl_setOf_isUniversal_eq_zero`,
  `exists_isSevering_dist_lt`, `exists_qaoaCircuit_groundState_of_isUniversal`,
  `exists_qaoaCircuit_groundState_of_isSevering`.
- **Critical points, local vs. global minima, and saddle points**:
  `isCriticalPoint_iff_isEigenstate_of_isUniversal`,
  `isCriticalPoint_iff_exists_compBasisState_of_isSevering`,
  `isGlobalMinOnAccessible_iff_isGroundState_of_isUniversal`,
  `isLocalMinOnAccessible_iff_isGroundState_of_isUniversal`,
  `isLocalMinOnAccessible_iff_isGlobalMinOnAccessible_of_isUniversal`,
  `isSaddlePoint_of_isEigenstate_of_nonExtremal`, `exists_neg_dirDeriv_of_not_isGroundState`,
  `exists_strict_decrease_of_not_isGroundState`, `existsUnique_minObjValue_of_isSevering`,
  `isLocalMinOnAccessible_iff_eq_compBasisState_min_of_isSevering`,
  `existsUnique_localAndGlobalMin_of_isSevering`.
- **Two-qubit non-vacuity witness**: `severingWitnessTwo`, `isSevering_severingWitnessTwo`,
  `isUniversal_severingWitnessTwo`, `asymptoticLieAlgebra_severingWitnessTwo`,
  `isLocalAndGlobalMin_severingWitnessTwo`, `isSaddlePoint_severingWitnessTwo`.

## Source correspondence

`arXiv:2210.12406v3` (`main.tex`): Section III.2 (Theorem 1 and controllability proof),
Section III.3 (Proposition 2, Corollary 3), and Section III.4 (Corollary 4, Proposition 5,
Corollary 6).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12406

open Filter Topology
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Universality, Severing Objectives, and Four-Way Equivalence -/

section Universality
variable {N : ℕ}

/-- The QAOA generators associated with $f$ are *universal* if the asymptotic circuit group
$G(B, C)$ equals the full special unitary group $\mathrm{SU}(2^N)$. -/
def IsUniversal (f : BitString N → ℝ) : Prop := asymptoticGroup f = ⊤
theorem isUniversal_def (f : BitString N → ℝ) : IsUniversal f = (asymptoticGroup f = ⊤) := by rfl
@[simp, grind =] theorem isUniversal_iff {f : BitString N → ℝ} :
    IsUniversal f ↔ asymptoticGroup f = ⊤ := by rfl

/-- Under universality, the accessible-state space from any pure initial state coincides with the
full set of pure states. -/
theorem accessibleStates_eq_setOf_isPureState_of_isUniversal {f : BitString N → ℝ}
    {Ψ₀ : Matrix (BitString N) (BitString N) ℂ} (hf : IsUniversal f) (hΨ₀ : IsPureState Ψ₀) :
    accessibleStates f Ψ₀ = {ω | IsPureState ω} :=
  accessibleStates_eq_setOf_isPureState_of_asymptoticGroup_eq_top (isUniversal_iff.mp hf) hΨ₀

/-- Equivalence between the severing condition on a classical objective $f$ and Altafini's strong
regularity condition on its diagonal spectrum. -/
theorem isSevering_iff_isStronglyRegular {f : BitString N → ℝ} :
    IsSevering f ↔ LieAlgebra.Unitary.IsStronglyRegular f := by
  rw [isSevering_iff, LieAlgebra.Unitary.isStronglyRegular_iff]

/-- The support graph of the real mixer matrix `mixerHamReal N` in the computational basis is the
$N$-dimensional Boolean hypercube graph `SimpleGraph.hypercubeGraph N`. -/
theorem supportGraph_mixerHamReal (N : ℕ) :
    LieAlgebra.Unitary.supportGraph (mixerHamReal N) = SimpleGraph.hypercubeGraph N := by
  ext z z'
  rw [LieAlgebra.Unitary.supportGraph_adj_of_transpose_eq (mixerHamReal_transpose N),
    SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one, mixerHamReal_apply]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨fun hEq ↦ by simp [hEq] at h, by simp [h]⟩⟩
  by_contra hne; simp [hne] at h

private lemma generatedLieAlgebra_eq_diag_symm_span (f : BitString N → ℝ) :
    generatedLieAlgebra f = LieSubalgebra.lieSpan ℝ (Matrix (BitString N) (BitString N) ℂ)
      {Complex.I • LieAlgebra.Unitary.tracelessProj (Matrix.diagonal fun z ↦ (f z : ℂ)),
       Complex.I • (mixerHamReal N).map (algebraMap ℝ ℂ)} := by
  rw [generatedLieAlgebra_def, qaoaGeneratorSet_def, Set.pair_comm, phaseSep_def,
    objectiveHam_def, mixerHam_eq_map_real]

/-- If $f$ is severing, the Lie algebra generated by $\{i B, i C\}$ equals
$\mathfrak{su}(2^N)$. -/
theorem generatedLieAlgebra_eq_su_of_isSevering {f : BitString N → ℝ} (hf : IsSevering f) :
    generatedLieAlgebra f = LieAlgebra.Unitary.su (BitString N) := by
  rw [generatedLieAlgebra_eq_diag_symm_span]
  exact LieAlgebra.Unitary.lieSpan_diag_symm_eq_su (isSevering_iff_isStronglyRegular.mp hf)
    (mixerHamReal_transpose N) (mixerHamReal_diag N)
    ((supportGraph_mixerHamReal N).symm ▸ SimpleGraph.connected_hypercubeGraph N)

/-- If $\{i B, i C\}$ generates $\mathfrak{su}(2^N)$, the finite-depth QAOA circuit group already
equals the full special unitary group $\mathrm{SU}(2^N)$. -/
theorem finiteDepthGroup_eq_top_of_generatedLieAlgebra_eq_su {f : BitString N → ℝ}
    (h : generatedLieAlgebra f = LieAlgebra.Unitary.su (BitString N)) :
    finiteDepthGroup f = ⊤ := by
  rw [finiteDepthGroup_def]
  exact Matrix.oneParamSubgroupClosure_eq_top_of_lieSpan_eq_su (qaoaGeneratorSet_subset_su f)
    (generatedLieAlgebra_def f ▸ h)

/-- If $\{i B, i C\}$ generates $\mathfrak{su}(2^N)$, the QAOA gate set is universal. -/
theorem isUniversal_of_generatedLieAlgebra_eq_su {f : BitString N → ℝ}
    (h : generatedLieAlgebra f = LieAlgebra.Unitary.su (BitString N)) : IsUniversal f := by
  rw [isUniversal_iff, asymptoticGroup_def, finiteDepthGroup_def]
  exact Matrix.topologicalClosure_oneParamSubgroupClosure_eq_top_of_lieSpan_eq_su
    (qaoaGeneratorSet_subset_su f) (generatedLieAlgebra_def f ▸ h)

/-- If the QAOA gate set is universal, its asymptotic Lie algebra $\mathfrak{g}(B, C)$ equals
$\mathfrak{su}(2^N)$. -/
theorem asymptoticLieAlgebra_eq_su_of_isUniversal {f : BitString N → ℝ} (hf : IsUniversal f) :
    asymptoticLieAlgebra f = LieAlgebra.Unitary.su (BitString N) := by
  ext A
  rw [asymptoticLieAlgebra_def, Matrix.mem_specialUnitaryLieAlgebra_iff, isUniversal_iff.mp hf]
  simp

private lemma su_bitString_zero_eq_bot : LieAlgebra.Unitary.su (BitString 0) = ⊥ := by
  ext A; rw [LieSubalgebra.mem_bot]
  refine ⟨fun hA ↦ ?_, fun h ↦ h ▸ (LieAlgebra.Unitary.su (BitString 0)).zero_mem⟩
  have htr := LieAlgebra.Unitary.trace_eq_zero_of_mem_su hA
  rw [Matrix.trace, Fintype.sum_subsingleton _ (default : BitString 0), Matrix.diag_apply] at htr
  ext x y; rw [Subsingleton.elim x default, Subsingleton.elim y default, htr, Matrix.zero_apply]

/-- If the asymptotic Lie algebra $\mathfrak{g}(B, C)$ equals $\mathfrak{su}(2^N)$, then the
generated Lie algebra $\mathrm{Lie}(\{i B, i C\})$ already equals $\mathfrak{su}(2^N)$. -/
theorem generatedLieAlgebra_eq_su_of_asymptoticLieAlgebra_eq_su {f : BitString N → ℝ}
    (h : asymptoticLieAlgebra f = LieAlgebra.Unitary.su (BitString N)) :
    generatedLieAlgebra f = LieAlgebra.Unitary.su (BitString N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [su_bitString_zero_eq_bot] at h ⊢
    exact le_bot_iff.mp (h ▸ generatedLieAlgebra_le_asymptoticLieAlgebra f)
  · let suN := LieAlgebra.Unitary.su (BitString N)
    let I : LieIdeal ℝ suN :=
      { carrier := {x : suN | (x : Matrix (BitString N) (BitString N) ℂ) ∈ generatedLieAlgebra f}
        add_mem' := fun hx hy ↦ (generatedLieAlgebra f).add_mem hx hy
        zero_mem' := (generatedLieAlgebra f).zero_mem
        smul_mem' := fun r _ hx ↦ (generatedLieAlgebra f).smul_mem r hx
        lie_mem := fun {x y} hy ↦ by
          have hx_asym : (x : Matrix (BitString N) (BitString N) ℂ) ∈ asymptoticLieAlgebra f :=
            h.symm ▸ x.2
          obtain ⟨hx_su, hxG⟩ :=
            Matrix.mem_specialUnitaryLieAlgebra_iff.mp (asymptoticLieAlgebra_def f ▸ hx_asym)
          rw [asymptoticGroup_def, finiteDepthGroup_def] at hxG
          rw [generatedLieAlgebra_def] at hy ⊢
          exact Matrix.lie_mem_lieSpan_of_mem_specialUnitaryLieAlgebra
            (qaoaGeneratorSet_subset_su f)
            (Matrix.mem_specialUnitaryLieAlgebra_iff.mpr ⟨hx_su, hxG⟩) hy }
    have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ by
      let i₀ : Fin N := ⟨0, hN⟩; let z₀ : BitString N := fun _ ↦ false
      let b : suN := ⟨Complex.I • mixerHam N, I_smul_mixerHam_mem_su N⟩
      have hb_mem : b ∈ I := by
        change Complex.I • mixerHam N ∈ generatedLieAlgebra f
        rw [generatedLieAlgebra_def, qaoaGeneratorSet_def]
        exact LieSubalgebra.subset_lieSpan (Set.mem_insert _ _)
      have hb_zero : b = 0 := (LieSubmodule.mem_bot _).mp (hbot ▸ hb_mem)
      have hentry := congrFun (congrFun (congrArg Subtype.val hb_zero) z₀)
        (QuantumInformation.bitFlip i₀ z₀)
      have hdist : hammingDist z₀ (QuantumInformation.bitFlip i₀ z₀) = 1 :=
        (hammingDist_eq_one_iff_exists_bitFlip z₀ _).mpr ⟨i₀, rfl⟩
      simp [b, mixerHam_apply, hdist] at hentry
    have hI_top := (LieAlgebra.Unitary.lieIdeal_su_eq_bot_or_top I).resolve_left hI_ne_bot
    refine le_antisymm ((generatedLieAlgebra_le_asymptoticLieAlgebra f).trans (le_of_eq h)) ?_
    intro A hA; exact show (⟨A, hA⟩ : suN) ∈ I from hI_top.symm ▸ trivial

/-- Universality of $G(B, C)$ is equivalent to $\mathfrak{g}(B, C) = \mathfrak{su}(2^N)$. -/
theorem isUniversal_iff_asymptoticLieAlgebra_eq_su {f : BitString N → ℝ} :
    IsUniversal f ↔ asymptoticLieAlgebra f = LieAlgebra.Unitary.su (BitString N) :=
  ⟨asymptoticLieAlgebra_eq_su_of_isUniversal, fun h ↦
    isUniversal_of_generatedLieAlgebra_eq_su
      (generatedLieAlgebra_eq_su_of_asymptoticLieAlgebra_eq_su h)⟩

/-- Universality of $G(B, C)$ is equivalent to
$\mathrm{Lie}(\{i B, i C\}) = \mathfrak{su}(2^N)$. -/
theorem isUniversal_iff_generatedLieAlgebra_eq_su {f : BitString N → ℝ} :
    IsUniversal f ↔ generatedLieAlgebra f = LieAlgebra.Unitary.su (BitString N) :=
  ⟨fun h ↦ generatedLieAlgebra_eq_su_of_asymptoticLieAlgebra_eq_su
      (asymptoticLieAlgebra_eq_su_of_isUniversal h), isUniversal_of_generatedLieAlgebra_eq_su⟩

/-- Universality of the closure $G(B, C)$ is equivalent to finite-depth universality
$\bigcup_p G_p = \mathrm{SU}(2^N)$. -/
theorem isUniversal_iff_finiteDepthGroup_eq_top {f : BitString N → ℝ} :
    IsUniversal f ↔ finiteDepthGroup f = ⊤ :=
  ⟨fun h ↦ finiteDepthGroup_eq_top_of_generatedLieAlgebra_eq_su
      (isUniversal_iff_generatedLieAlgebra_eq_su.mp h),
    fun h ↦ isUniversal_iff.mpr <| by
      rw [asymptoticGroup_def, h]; exact top_le_iff.mp (Subgroup.le_topologicalClosure ⊤)⟩

end Universality

/-! ### Generic Universality and Finite-Depth Ground-State Reachability -/

section GenericityAndReachability
variable {N : ℕ}

/-- Every severing classical objective function $f$ yields universal QAOA generators. -/
theorem isUniversal_of_isSevering {f : BitString N → ℝ} (hf : IsSevering f) : IsUniversal f :=
  isUniversal_of_generatedLieAlgebra_eq_su (generatedLieAlgebra_eq_su_of_isSevering hf)

/-- Every severing classical objective function $f$ has asymptotic Lie algebra
$\mathfrak{g}(B, C) = \mathfrak{su}(2^N)$. -/
theorem asymptoticLieAlgebra_eq_su_of_isSevering {f : BitString N → ℝ} (hf : IsSevering f) :
    asymptoticLieAlgebra f = LieAlgebra.Unitary.su (BitString N) :=
  asymptoticLieAlgebra_eq_su_of_isUniversal (isUniversal_of_isSevering hf)

/-- For a severing objective $f$ and pure initial state $\Psi_0$, the accessible-state space
coincides with all pure states. -/
theorem accessibleStates_eq_setOf_isPureState_of_isSevering {f : BitString N → ℝ}
    {Ψ₀ : Matrix (BitString N) (BitString N) ℂ} (hf : IsSevering f) (hΨ₀ : IsPureState Ψ₀) :
    accessibleStates f Ψ₀ = {ω | IsPureState ω} :=
  accessibleStates_eq_setOf_isPureState_of_isUniversal (isUniversal_of_isSevering hf) hΨ₀

private lemma setOf_asymptoticLieAlgebra_eq_su_eq_lieSpan (N : ℕ) :
    {f : BitString N → ℝ | asymptoticLieAlgebra f = LieAlgebra.Unitary.su (BitString N)} =
      {f : BitString N → ℝ |
        LieSubalgebra.lieSpan ℝ (Matrix (BitString N) (BitString N) ℂ)
          {Complex.I • LieAlgebra.Unitary.tracelessProj (Matrix.diagonal fun z ↦ (f z : ℂ)),
           Complex.I • (mixerHamReal N).map (algebraMap ℝ ℂ)} =
        LieAlgebra.Unitary.su (BitString N)} := by
  ext f; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← isUniversal_iff_asymptoticLieAlgebra_eq_su,
    isUniversal_iff_generatedLieAlgebra_eq_su, generatedLieAlgebra_eq_diag_symm_span]

private lemma setOf_isUniversal_eq_asymptoticLieAlgebra_eq_su (N : ℕ) :
    {f : BitString N → ℝ | IsUniversal f} =
      {f : BitString N → ℝ | asymptoticLieAlgebra f = LieAlgebra.Unitary.su (BitString N)} := by
  ext f; exact isUniversal_iff_asymptoticLieAlgebra_eq_su

/-- The set of classical objective functions $f$ with $\mathfrak{g}(B, C) = \mathfrak{su}(2^N)$ is
open in $\mathbb{R}^{\{0, 1\}^N}$. -/
theorem isOpen_setOf_asymptoticLieAlgebra_eq_su (N : ℕ) :
    IsOpen {f : BitString N → ℝ |
      asymptoticLieAlgebra f = LieAlgebra.Unitary.su (BitString N)} := by
  rw [setOf_asymptoticLieAlgebra_eq_su_eq_lieSpan]
  exact LieAlgebra.Unitary.isOpen_setOf_lieSpan_diag_symm_eq_su (mixerHamReal N)
    (mixerHamReal_transpose N) (mixerHamReal_diag N)

/-- The set of classical objective functions $f$ with $\mathfrak{g}(B, C) = \mathfrak{su}(2^N)$ is
dense in $\mathbb{R}^{\{0, 1\}^N}$. -/
theorem dense_setOf_asymptoticLieAlgebra_eq_su (N : ℕ) :
    Dense {f : BitString N → ℝ |
      asymptoticLieAlgebra f = LieAlgebra.Unitary.su (BitString N)} := by
  rw [setOf_asymptoticLieAlgebra_eq_su_eq_lieSpan]
  exact LieAlgebra.Unitary.dense_setOf_lieSpan_diag_symm_eq_su
    (mixerHamReal_transpose N) (mixerHamReal_diag N)
    ((supportGraph_mixerHamReal N).symm ▸ SimpleGraph.connected_hypercubeGraph N)

/-- The set of classical objective functions $f$ failing to satisfy
$\mathfrak{g}(B, C) = \mathfrak{su}(2^N)$ has Lebesgue measure zero. -/
theorem volume_compl_setOf_asymptoticLieAlgebra_eq_su_eq_zero (N : ℕ) :
    MeasureTheory.volume {f : BitString N → ℝ |
      asymptoticLieAlgebra f = LieAlgebra.Unitary.su (BitString N)}ᶜ = 0 := by
  rw [setOf_asymptoticLieAlgebra_eq_su_eq_lieSpan]
  exact LieAlgebra.Unitary.volume_compl_setOf_lieSpan_diag_symm_eq_su_eq_zero
    (mixerHamReal_transpose N) (mixerHamReal_diag N)
    ((supportGraph_mixerHamReal N).symm ▸ SimpleGraph.connected_hypercubeGraph N)

/-- The set of universal classical objective functions $f$ is open in
$\mathbb{R}^{\{0, 1\}^N}$. -/
theorem isOpen_setOf_isUniversal (N : ℕ) : IsOpen {f : BitString N → ℝ | IsUniversal f} := by
  rw [setOf_isUniversal_eq_asymptoticLieAlgebra_eq_su]
  exact isOpen_setOf_asymptoticLieAlgebra_eq_su N

/-- The set of universal classical objective functions $f$ is dense in
$\mathbb{R}^{\{0, 1\}^N}$. -/
theorem dense_setOf_isUniversal (N : ℕ) : Dense {f : BitString N → ℝ | IsUniversal f} := by
  rw [setOf_isUniversal_eq_asymptoticLieAlgebra_eq_su]
  exact dense_setOf_asymptoticLieAlgebra_eq_su N

/-- The complement of the set of universal classical objective functions has Lebesgue measure
zero. -/
theorem volume_compl_setOf_isUniversal_eq_zero (N : ℕ) :
    MeasureTheory.volume {f : BitString N → ℝ | IsUniversal f}ᶜ = 0 := by
  rw [setOf_isUniversal_eq_asymptoticLieAlgebra_eq_su]
  exact volume_compl_setOf_asymptoticLieAlgebra_eq_su_eq_zero N

/-- Arbitrarily small perturbations restore both the severing property and QAOA universality for
any classical objective function $f$. -/
theorem exists_isSevering_dist_lt (f : BitString N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : BitString N → ℝ, IsSevering g ∧ IsUniversal g ∧ dist g f < ε := by
  have hd : Dense {g : BitString N → ℝ | IsSevering g} := by
    simpa only [isSevering_iff_isStronglyRegular] using
      (LieAlgebra.Unitary.dense_setOf_isStronglyRegular (V := BitString N))
  obtain ⟨g, hg_ball, hg_sev⟩ := Metric.dense_iff.mp hd f ε hε
  exact ⟨g, hg_sev, isUniversal_of_isSevering hg_sev, Metric.mem_ball.mp hg_ball⟩

/-- Under universality, every pure initial state $\Psi_0$ can be mapped exactly to a ground state
of $H$ by a finite-depth QAOA circuit $V(\vec{\beta}, \vec{\gamma})$. -/
theorem exists_qaoaCircuit_groundState_of_isUniversal {f : BitString N → ℝ}
    {Ψ₀ : Matrix (BitString N) (BitString N) ℂ} (hf : IsUniversal f) (hΨ₀ : IsPureState Ψ₀) :
    ∃ (p : ℕ) (β γ : Fin p → ℝ), IsGroundState f (stateAction (qaoaCircuit f β γ) Ψ₀) := by
  obtain ⟨z₀, hz₀⟩ := exists_eq_minObjValue f
  obtain ⟨U, hU⟩ := exists_specialUnitary_stateAction_eq hΨ₀ (isPureState_compBasisState z₀)
  have hU_mem : U ∈ finiteDepthGroup f :=
    (isUniversal_iff_finiteDepthGroup_eq_top.mp hf).symm ▸ Subgroup.mem_top U
  obtain ⟨p, β, γ, rfl⟩ := (mem_finiteDepthGroup_iff_exists_qaoaCircuit f).mp hU_mem
  exact ⟨p, β, γ, hU.symm ▸ (isGroundState_compBasisState_iff f z₀).mpr hz₀⟩

/-- For a severing objective $f$, every pure initial state $\Psi_0$ can be mapped exactly to a
ground state of $H$ by a finite-depth QAOA circuit. -/
theorem exists_qaoaCircuit_groundState_of_isSevering {f : BitString N → ℝ}
    {Ψ₀ : Matrix (BitString N) (BitString N) ℂ} (hf : IsSevering f) (hΨ₀ : IsPureState Ψ₀) :
    ∃ (p : ℕ) (β γ : Fin p → ℝ), IsGroundState f (stateAction (qaoaCircuit f β γ) Ψ₀) :=
  exists_qaoaCircuit_groundState_of_isUniversal (isUniversal_of_isSevering hf) hΨ₀

/-- Under universality, the standard initial state $|+\rangle\langle +|$ reaches a ground state of
$H$ in finitely many QAOA steps. -/
theorem exists_qaoaCircuit_groundState_plusState_of_isUniversal {f : BitString N → ℝ}
    (hf : IsUniversal f) : ∃ (p : ℕ) (β γ : Fin p → ℝ),
      IsGroundState f (stateAction (qaoaCircuit f β γ) (plusState N)) :=
  exists_qaoaCircuit_groundState_of_isUniversal hf (isPureState_plusState N)

/-- For a severing objective $f$, the standard initial state $|+\rangle\langle +|$ reaches a
ground state of $H$ in finitely many QAOA steps. -/
theorem exists_qaoaCircuit_groundState_plusState_of_isSevering {f : BitString N → ℝ}
    (hf : IsSevering f) : ∃ (p : ℕ) (β γ : Fin p → ℝ),
      IsGroundState f (stateAction (qaoaCircuit f β γ) (plusState N)) :=
  exists_qaoaCircuit_groundState_of_isSevering hf (isPureState_plusState N)

end GenericityAndReachability

/-! ### Classification of Critical Points -/

section CriticalPoints
variable {N : ℕ}

private lemma eq_zero_of_re_trace_conjTranspose_mul_eq_zero {V : Type*} [Fintype V]
    {K : Matrix V V ℂ} (h : ((Kᴴ * K).trace).re = 0) : K = 0 := by
  have hsum : ∑ i : V, ∑ j : V, Complex.normSq (K j i) = 0 := by
    rw [Matrix.trace, Complex.re_sum] at h
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans h
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  ext j i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ Complex.normSq_nonneg (K y x)).mp hsum i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
    Complex.normSq_nonneg (K y i)).mp hi j (Finset.mem_univ j)

private lemma conjTranspose_commutator_mem_su {V : Type*} [Fintype V] [DecidableEq V]
    {ω H : Matrix V V ℂ} (hω : ω.IsHermitian) (hH : H.IsHermitian) :
    (ω * H - H * ω)ᴴ ∈ LieAlgebra.Unitary.su V := by
  have hK : (ω * H - H * ω)ᴴ = -(ω * H - H * ω) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hω.eq, hH.eq, neg_sub]
  rw [LieAlgebra.Unitary.mem_su]
  refine ⟨by rw [Matrix.conjTranspose_conjTranspose, hK, neg_neg], ?_⟩
  rw [hK, Matrix.trace_neg, Matrix.trace_sub, Matrix.trace_mul_comm ω H, sub_self, neg_zero]

/-- Under universality, the critical points of $F$ on $\Omega$ are precisely the eigenstates of
$H$. -/
theorem isCriticalPoint_iff_isEigenstate_of_isUniversal {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} (hf : IsUniversal f) (hΨ₀ : IsPureState Ψ₀) :
    IsCriticalPoint f Ψ₀ ω ↔ IsEigenstate f ω := by
  have hΩ := accessibleStates_eq_setOf_isPureState_of_isUniversal hf hΨ₀
  have hLie := asymptoticLieAlgebra_eq_su_of_isUniversal hf
  refine ⟨fun hcrit ↦ ?_, fun heig ↦ ?_⟩
  · obtain ⟨hω_acc, hderiv⟩ := isCriticalPoint_iff.mp hcrit
    have hω_pure : IsPureState ω := by rwa [hΩ, Set.mem_ofPred_eq] at hω_acc
    set K : Matrix (BitString N) (BitString N) ℂ := ω * objectiveHam f - objectiveHam f * ω
    have hA_su := conjTranspose_commutator_mem_su hω_pure.isHermitian (objectiveHam_isHermitian f)
    have h0 := hderiv Kᴴ (hLie.symm ▸ hA_su)
    rw [dirDeriv_one_eq_re_trace_comm] at h0
    exact (isEigenstate_iff f).mpr ⟨hω_pure,
      sub_eq_zero.mp (eq_zero_of_re_trace_conjTranspose_mul_eq_zero h0)⟩
  · obtain ⟨hω_pure, hcomm⟩ := (isEigenstate_iff f).mp heig
    refine isCriticalPoint_iff.mpr ⟨by rwa [hΩ, Set.mem_ofPred_eq], fun A _ ↦ ?_⟩
    rw [dirDeriv_one_eq_re_trace_comm, sub_eq_zero.mpr hcomm, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re]

/-- If $f$ is severing, the critical points of $F$ on $\Omega$ are precisely the computational
basis states $|z\rangle\langle z|$. -/
theorem isCriticalPoint_iff_exists_compBasisState_of_isSevering {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} (hf : IsSevering f) (hΨ₀ : IsPureState Ψ₀) :
    IsCriticalPoint f Ψ₀ ω ↔ ∃ z : BitString N, ω = compBasisState z := by
  rw [isCriticalPoint_iff_isEigenstate_of_isUniversal (isUniversal_of_isSevering hf) hΨ₀,
    isEigenstate_iff_exists_compBasisState_of_injective (isSevering_iff.mp hf).1]

end CriticalPoints

/-! ### Absence of Spurious Local Minima, Saddle Points, and Descent Directions -/

section MinimaAndSaddlePoints
variable {N : ℕ}

private def rankTwoBasisGen (ψ : EuclideanSpace ℂ (BitString N)) (z : BitString N) :
    Matrix (BitString N) (BitString N) ℂ :=
  Matrix.of fun x y ↦
    (QuantumInformation.ket z).ofLp x * star (ψ.ofLp y) -
      ψ.ofLp x * star ((QuantumInformation.ket z).ofLp y)

private lemma rankTwoBasisGen_mem_su {ψ : EuclideanSpace ℂ (BitString N)} {z : BitString N}
    (hψz : ψ.ofLp z = 0) : rankTwoBasisGen ψ z ∈ LieAlgebra.Unitary.su (BitString N) := by
  rw [LieAlgebra.Unitary.mem_su]; refine ⟨?_, ?_⟩
  · ext x y
    by_cases hxz : x = z <;> by_cases hyz : y = z <;>
      simp [rankTwoBasisGen, Matrix.conjTranspose_apply, hxz, hyz]
  · rw [Matrix.trace]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxz : x = z <;> [subst hxz; skip] <;> simp [rankTwoBasisGen, Matrix.diag_apply, *]

private lemma toEuclideanLin_rankTwoBasisGen {ψ : EuclideanSpace ℂ (BitString N)}
    (hψ : ‖ψ‖ = 1) {z : BitString N} (hψz : ψ.ofLp z = 0) :
    Matrix.toEuclideanLin (rankTwoBasisGen ψ z) ψ = QuantumInformation.ket z := by
  have hsum : ∑ y : BitString N, star (ψ.ofLp y) * ψ.ofLp y = (1 : ℂ) := by
    simpa [Matrix.trace, mul_comm, hψ] using trace_pureStateMatrix ψ
  apply WithLp.ofLp_injective 2; ext x
  change (rankTwoBasisGen ψ z *ᵥ ψ.ofLp) x = (QuantumInformation.ket z).ofLp x
  simp only [Matrix.mulVec, dotProduct, rankTwoBasisGen, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib]
  have hsecond : ∑ y : BitString N,
      ψ.ofLp x * star ((QuantumInformation.ket z).ofLp y) * ψ.ofLp y = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by by_cases hyz : y = z <;> [subst hyz; skip] <;> simp [*]
  have hfirst : ∑ y : BitString N,
      (QuantumInformation.ket z).ofLp x * star (ψ.ofLp y) * ψ.ofLp y =
        (QuantumInformation.ket z).ofLp x := by
    rw [show (∑ y : BitString N, (QuantumInformation.ket z).ofLp x * star (ψ.ofLp y) * ψ.ofLp y) =
        (QuantumInformation.ket z).ofLp x * ∑ y : BitString N, star (ψ.ofLp y) * ψ.ofLp y by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum, mul_one]
  rw [hfirst, hsecond, sub_zero]

private lemma dirDeriv_two_rankTwoBasisGen (f : BitString N → ℝ)
    {ψ : EuclideanSpace ℂ (BitString N)} {lam : ℝ} (hψ : ‖ψ‖ = 1)
    (heig : objectiveHam f *ᵥ ψ.ofLp = (lam : ℂ) • ψ.ofLp)
    {z : BitString N} (hψz : ψ.ofLp z = 0) :
    dirDeriv f 2 (rankTwoBasisGen ψ z) (pureStateMatrix ψ) = 2 * (f z - lam) := by
  rw [dirDeriv_two_pureState_of_eigenvector f
      (LieAlgebra.Unitary.su_le_u _ (rankTwoBasisGen_mem_su hψz)) heig,
    toEuclideanLin_rankTwoBasisGen hψ hψz, ← compBasisState_def, objectiveFun_compBasisState,
    show ‖QuantumInformation.ket z‖ = 1 by simp [QuantumInformation.ket_def], one_pow, mul_one]

private lemma eigenvector_apply_eq_zero_of_ne {f : BitString N → ℝ}
    {ψ : EuclideanSpace ℂ (BitString N)} {lam : ℝ}
    (heig : objectiveHam f *ᵥ ψ.ofLp = (lam : ℂ) • ψ.ofLp)
    {z : BitString N} (hz : f z ≠ lam) : ψ.ofLp z = 0 := by
  have h := congrFun heig z
  simp only [objectiveHam_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
  have hsub : ((f z - lam : ℝ) : ℂ) * ψ.ofLp z = 0 := by
    rw [Complex.ofReal_sub, sub_mul, h, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hz))

private lemma objectiveFun_pureStateMatrix_of_eigenvector {f : BitString N → ℝ}
    {ψ : EuclideanSpace ℂ (BitString N)} {lam : ℝ} (hψ : ‖ψ‖ = 1)
    (heig : objectiveHam f *ᵥ ψ.ofLp = (lam : ℂ) • ψ.ofLp) :
    objectiveFun f (pureStateMatrix ψ) = lam := by
  rw [objectiveFun_def, trace_pureStateMatrix_mul,
    show Matrix.toEuclideanLin (objectiveHam f) ψ = (lam : ℂ) • ψ from
      WithLp.ofLp_injective 2 heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  simp

private lemma exists_neg_dirDeriv_two_of_isEigenstate_not_isGroundState {f : BitString N → ℝ}
    {ω : Matrix (BitString N) (BitString N) ℂ} (hf : IsUniversal f)
    (heig_state : IsEigenstate f ω) (hnot : ¬IsGroundState f ω) :
    ∃ A ∈ asymptoticLieAlgebra f, dirDeriv f 2 A ω < 0 := by
  obtain ⟨ψ, lam, hψ, rfl, heig⟩ := (isEigenstate_iff_exists_eigenvector f).mp heig_state
  have hlam : objectiveFun f (pureStateMatrix ψ) = lam :=
    objectiveFun_pureStateMatrix_of_eigenvector hψ heig
  have hpure : IsPureState (pureStateMatrix ψ) := isPureState_iff.mpr ⟨ψ, hψ, rfl⟩
  have hlt : minObjValue f < lam := lt_of_le_of_ne
    (hlam ▸ minObjValue_le_objectiveFun f hpure.isDensityMatrix)
    (fun hEq ↦ hnot ((isGroundState_iff f).mpr ⟨hpure, hlam.trans hEq.symm⟩))
  obtain ⟨z₀, hz₀⟩ := exists_eq_minObjValue f
  have hψz₀ : ψ.ofLp z₀ = 0 := eigenvector_apply_eq_zero_of_ne heig (hz₀.symm ▸ hlt.ne)
  refine ⟨rankTwoBasisGen ψ z₀,
    (asymptoticLieAlgebra_eq_su_of_isUniversal hf).symm ▸ rankTwoBasisGen_mem_su hψz₀, ?_⟩
  rw [dirDeriv_two_rankTwoBasisGen f hψ heig hψz₀, hz₀]; linarith

/-- Under universality, the global minimizers of $F$ on $\Omega$ are precisely the ground states
of $H$. -/
theorem isGlobalMinOnAccessible_iff_isGroundState_of_isUniversal {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} (hf : IsUniversal f) (hΨ₀ : IsPureState Ψ₀) :
    IsGlobalMinOnAccessible f Ψ₀ ω ↔ IsGroundState f ω := by
  have hΩ := accessibleStates_eq_setOf_isPureState_of_isUniversal hf hΨ₀
  refine ⟨fun hmin ↦ ?_, fun hgs ↦ ?_⟩
  · obtain ⟨hω_acc, hω_min⟩ := isGlobalMinOnAccessible_iff.mp hmin
    have hω_pure : IsPureState ω := by rwa [hΩ, Set.mem_ofPred_eq] at hω_acc
    obtain ⟨z₀, hz₀⟩ := exists_eq_minObjValue f
    have hcz : compBasisState z₀ ∈ accessibleStates f Ψ₀ := by
      rw [hΩ, Set.mem_ofPred_eq]; exact isPureState_compBasisState z₀
    have hle : objectiveFun f ω ≤ minObjValue f := by
      simpa only [objectiveFun_compBasisState, hz₀] using isMinOn_iff.mp hω_min _ hcz
    exact (isGroundState_iff f).mpr
      ⟨hω_pure, le_antisymm hle (minObjValue_le_objectiveFun f hω_pure.isDensityMatrix)⟩
  · obtain ⟨hω_pure, hω_val⟩ := (isGroundState_iff f).mp hgs
    refine isGlobalMinOnAccessible_iff.mpr
      ⟨by rwa [hΩ, Set.mem_ofPred_eq], isMinOn_iff.mpr fun σ hσ ↦ ?_⟩
    have hσ_pure : IsPureState σ := by rwa [hΩ, Set.mem_ofPred_eq] at hσ
    rw [hω_val]; exact minObjValue_le_objectiveFun f hσ_pure.isDensityMatrix

/-- Under universality, the local minimizers of $F$ on $\Omega$ are precisely the ground states
of $H$: there are no spurious non-global local minima. -/
theorem isLocalMinOnAccessible_iff_isGroundState_of_isUniversal {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} (hf : IsUniversal f) (hΨ₀ : IsPureState Ψ₀) :
    IsLocalMinOnAccessible f Ψ₀ ω ↔ IsGroundState f ω := by
  refine ⟨fun hloc ↦ ?_, fun hgs ↦
    ((isGlobalMinOnAccessible_iff_isGroundState_of_isUniversal hf hΨ₀).mpr
      hgs).isLocalMinOnAccessible⟩
  obtain ⟨hcrit, hsec⟩ := isLocalMinOnAccessible_implies_critical_and_secondDeriv_nonneg hloc
  have heig := (isCriticalPoint_iff_isEigenstate_of_isUniversal hf hΨ₀).mp hcrit
  by_contra hnot
  obtain ⟨A, hA, hneg⟩ := exists_neg_dirDeriv_two_of_isEigenstate_not_isGroundState hf heig hnot
  linarith [hsec A hA]

/-- Under universality, every local minimizer of $F$ on $\Omega$ is already a global minimizer on
$\Omega$. -/
theorem isLocalMinOnAccessible_iff_isGlobalMinOnAccessible_of_isUniversal {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} (hf : IsUniversal f) (hΨ₀ : IsPureState Ψ₀) :
    IsLocalMinOnAccessible f Ψ₀ ω ↔ IsGlobalMinOnAccessible f Ψ₀ ω :=
  (isLocalMinOnAccessible_iff_isGroundState_of_isUniversal hf hΨ₀).trans
    (isGlobalMinOnAccessible_iff_isGroundState_of_isUniversal hf hΨ₀).symm

/-- Under universality, every eigenstate $\omega$ of $H$ whose objective value lies strictly
between `minObjValue f` and `maxObjValue f` is a saddle point of $F$ on $\Omega$. -/
theorem isSaddlePoint_of_isEigenstate_of_nonExtremal {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} (hf : IsUniversal f) (hΨ₀ : IsPureState Ψ₀)
    (heig : IsEigenstate f ω) (hgt : minObjValue f < objectiveFun f ω)
    (hlt : objectiveFun f ω < maxObjValue f) : IsSaddlePoint f Ψ₀ ω := by
  have hLie := asymptoticLieAlgebra_eq_su_of_isUniversal hf
  have hcrit := (isCriticalPoint_iff_isEigenstate_of_isUniversal hf hΨ₀).mpr heig
  obtain ⟨ψ, lam, hψ, rfl, hψ_eig⟩ := (isEigenstate_iff_exists_eigenvector f).mp heig
  rw [objectiveFun_pureStateMatrix_of_eigenvector hψ hψ_eig] at hgt hlt
  obtain ⟨z₀, hz₀⟩ := exists_eq_minObjValue f
  obtain ⟨z₁, hz₁⟩ := exists_eq_maxObjValue f
  have hψz₀ : ψ.ofLp z₀ = 0 := eigenvector_apply_eq_zero_of_ne hψ_eig (hz₀.symm ▸ hgt.ne)
  have hψz₁ : ψ.ofLp z₁ = 0 := eigenvector_apply_eq_zero_of_ne hψ_eig (hz₁.symm ▸ hlt.ne')
  refine isSaddlePoint_iff.mpr ⟨hcrit,
    ⟨rankTwoBasisGen ψ z₀, hLie.symm ▸ rankTwoBasisGen_mem_su hψz₀, ?_⟩,
    ⟨rankTwoBasisGen ψ z₁, hLie.symm ▸ rankTwoBasisGen_mem_su hψz₁, ?_⟩⟩
  · rw [dirDeriv_two_rankTwoBasisGen f hψ hψ_eig hψz₀, hz₀]; linarith
  · rw [dirDeriv_two_rankTwoBasisGen f hψ hψ_eig hψz₁, hz₁]; linarith

/-- Under universality, at any accessible state $\omega \in \Omega$ that is not a ground state of
$H$, there exists a Lie direction $A \in \mathfrak{g}(B, C)$ with strictly negative first or
second directional derivative. -/
theorem exists_neg_dirDeriv_of_not_isGroundState {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} (hf : IsUniversal f) (hΨ₀ : IsPureState Ψ₀)
    (hω : ω ∈ accessibleStates f Ψ₀) (hnot : ¬IsGroundState f ω) :
    (∃ A ∈ asymptoticLieAlgebra f, dirDeriv f 1 A ω < 0) ∨
      (∃ A ∈ asymptoticLieAlgebra f, dirDeriv f 2 A ω < 0) := by
  by_cases hcrit : IsCriticalPoint f Ψ₀ ω
  · exact Or.inr (exists_neg_dirDeriv_two_of_isEigenstate_not_isGroundState hf
      ((isCriticalPoint_iff_isEigenstate_of_isUniversal hf hΨ₀).mp hcrit) hnot)
  · left
    have hex : ∃ A ∈ asymptoticLieAlgebra f, dirDeriv f 1 A ω ≠ 0 := by
      by_contra hall; push Not at hall; exact hcrit (isCriticalPoint_iff.mpr ⟨hω, hall⟩)
    obtain ⟨A, hA, hne⟩ := hex
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact ⟨A, hA, hneg⟩
    · refine ⟨-A, (asymptoticLieAlgebra f).neg_mem hA, ?_⟩
      rw [dirDeriv_one_eq_re_trace_comm, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re,
        ← dirDeriv_one_eq_re_trace_comm]; linarith

private lemma strict_decrease_of_neg_first_deriv {g : ℝ → ℝ} {d : ℝ}
    (hd1 : HasDerivAt g d 0) (hneg : d < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < g 0 := by
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] 0) (𝓝 d) := by
    simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul] using hd1.tendsto_slope_zero_right
  filter_upwards [hslope.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with t ht htpos
  have hmul := mul_neg_of_pos_of_neg (Set.mem_Ioi.mp htpos) ht
  rw [← mul_assoc, mul_inv_cancel₀ (Set.mem_Ioi.mp htpos).ne', one_mul] at hmul; linarith

private lemma strict_decrease_of_zero_first_neg_second_deriv {g : ℝ → ℝ}
    (hg1 : Differentiable ℝ g) (hd0 : deriv g 0 = 0)
    (hg2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0) (hneg : deriv (deriv g) 0 < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < g 0 := by
  have hderiv_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv g t < 0 :=
    (strict_decrease_of_neg_first_deriv hg2 hneg).mono fun _ ht ↦ by linarith
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hderiv_neg
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun t ⟨ht_ball, ht_pos⟩ ↦ ?_⟩
  have ht0 : 0 < t := Set.mem_Ioi.mp ht_pos
  have htδ : t < δ := by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht0] using ht_ball
  obtain ⟨c, hcIoo, hcmvt⟩ := exists_deriv_eq_slope g ht0 hg1.continuous.continuousOn
    (fun x _ ↦ (hg1 x).differentiableWithinAt)
  have hc_neg : deriv g c < 0 := hsub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hcIoo.1]
    exact hcIoo.2.trans htδ, hcIoo.1⟩
  rw [hcmvt, sub_zero, div_lt_iff₀ ht0, zero_mul] at hc_neg
  exact Set.mem_ofPred_eq.mpr (by linarith)

private lemma strict_decrease_of_dirDeriv_one_lt_zero (f : BitString N → ℝ)
    {A ω : Matrix (BitString N) (BitString N) ℂ} (h1 : dirDeriv f 1 A ω < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      objectiveFun f (NormedSpace.exp (t • A) * ω * NormedSpace.exp ((-t) • A)) <
        objectiveFun f ω := by
  let g : ℝ → ℝ := fun t ↦
    objectiveFun f (NormedSpace.exp (t • A) * ω * NormedSpace.exp ((-t) • A))
  have hg0 : g 0 = objectiveFun f ω := by simp [g, NormedSpace.exp_zero]
  have hd1 := hasDerivAt_objectiveFun_exp_conj f A ω 0
  have hd1_neg : deriv g 0 < 0 := by simpa only [dirDeriv_def, iteratedDeriv_one, g] using h1
  exact (strict_decrease_of_neg_first_deriv (g := g) hd1 (hd1.deriv ▸ hd1_neg)).mono fun t ht ↦ by
    simpa only [g, hg0] using ht

/-- Under universality, from every accessible state $\omega \in \Omega$ that is not a ground state
of $H$, there exists a Lie direction $A \in \mathfrak{g}(B, C)$ along which the one-parameter flow
$t \mapsto F(e^{tA} \omega e^{-tA})$ strictly decreases for all sufficiently small $t > 0$. -/
theorem exists_strict_decrease_of_not_isGroundState {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} (hf : IsUniversal f) (hΨ₀ : IsPureState Ψ₀)
    (hω : ω ∈ accessibleStates f Ψ₀) (hnot : ¬IsGroundState f ω) :
    ∃ A ∈ asymptoticLieAlgebra f, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      objectiveFun f (NormedSpace.exp (t • A) * ω * NormedSpace.exp ((-t) • A)) <
        objectiveFun f ω := by
  rcases exists_neg_dirDeriv_of_not_isGroundState hf hΨ₀ hω hnot with
    ⟨A, hA, h1⟩ | ⟨A, hA, h2⟩
  · exact ⟨A, hA, strict_decrease_of_dirDeriv_one_lt_zero f h1⟩
  · rcases lt_trichotomy (dirDeriv f 1 A ω) 0 with hneg | hzero | hpos
    · exact ⟨A, hA, strict_decrease_of_dirDeriv_one_lt_zero f hneg⟩
    · refine ⟨A, hA, ?_⟩
      let g : ℝ → ℝ := fun t ↦
        objectiveFun f (NormedSpace.exp (t • A) * ω * NormedSpace.exp ((-t) • A))
      have hg0 : g 0 = objectiveFun f ω := by simp [g, NormedSpace.exp_zero]
      have hg1 : Differentiable ℝ g :=
        fun t ↦ (hasDerivAt_objectiveFun_exp_conj f A ω t).differentiableAt
      have hd0 : deriv g 0 = 0 := by simpa only [dirDeriv_def, iteratedDeriv_one, g] using hzero
      have hd_eq : deriv g = fun t ↦ objectiveFun f
          (NormedSpace.exp (t • A) * (A * ω - ω * A) * NormedSpace.exp ((-t) • A)) :=
        funext fun t ↦ (hasDerivAt_objectiveFun_exp_conj f A ω t).deriv
      have hg2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := by
        have h := hasDerivAt_objectiveFun_exp_conj f A (A * ω - ω * A) 0
        rw [hd_eq]; exact h.deriv ▸ h
      have hneg2 : deriv (deriv g) 0 < 0 := by
        simpa only [dirDeriv_def, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero, g]
          using h2
      exact (strict_decrease_of_zero_first_neg_second_deriv hg1 hd0 hg2 hneg2).mono fun t ht ↦ by
        simpa only [g, hg0] using ht
    · refine ⟨-A, (asymptoticLieAlgebra f).neg_mem hA,
        strict_decrease_of_dirDeriv_one_lt_zero f ?_⟩
      rw [dirDeriv_one_eq_re_trace_comm, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re,
        ← dirDeriv_one_eq_re_trace_comm]; linarith

/-- Every severing classical objective function $f$ attains its minimum `minObjValue f` at a
unique bit string $z_0 \in \{0, 1\}^N$. -/
theorem existsUnique_minObjValue_of_isSevering {f : BitString N → ℝ} (hf : IsSevering f) :
    ∃! z₀ : BitString N, f z₀ = minObjValue f := by
  obtain ⟨z₀, hz₀⟩ := exists_eq_minObjValue f
  exact ⟨z₀, hz₀, fun z hz ↦ (isSevering_iff.mp hf).1 (hz.trans hz₀.symm)⟩

private lemma isGroundState_iff_eq_compBasisState_min_of_isSevering {f : BitString N → ℝ}
    {ω : Matrix (BitString N) (BitString N) ℂ} {z₀ : BitString N}
    (hf : IsSevering f) (hz₀ : f z₀ = minObjValue f) :
    IsGroundState f ω ↔ ω = compBasisState z₀ := by
  refine ⟨fun hgs ↦ ?_, fun hEq ↦ hEq ▸ (isGroundState_compBasisState_iff f z₀).mpr hz₀⟩
  obtain ⟨z, rfl⟩ :=
    (isEigenstate_iff_exists_compBasisState_of_injective (isSevering_iff.mp hf).1).mp
      hgs.isEigenstate
  have hfz : f z = minObjValue f := (isGroundState_compBasisState_iff f z).mp hgs
  rw [(isSevering_iff.mp hf).1 (hfz.trans hz₀.symm)]

/-- If $f$ is severing and $z_0$ is its unique classical minimizer, then $|z_0\rangle\langle z_0|$
is the unique local minimizer of $F$ on $\Omega$. -/
theorem isLocalMinOnAccessible_iff_eq_compBasisState_min_of_isSevering {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} {z₀ : BitString N}
    (hf : IsSevering f) (hΨ₀ : IsPureState Ψ₀) (hz₀ : f z₀ = minObjValue f) :
    IsLocalMinOnAccessible f Ψ₀ ω ↔ ω = compBasisState z₀ :=
  (isLocalMinOnAccessible_iff_isGroundState_of_isUniversal (isUniversal_of_isSevering hf)
    hΨ₀).trans (isGroundState_iff_eq_compBasisState_min_of_isSevering hf hz₀)

/-- If $f$ is severing and $z_0$ is its unique classical minimizer, then $|z_0\rangle\langle z_0|$
is the unique global minimizer of $F$ on $\Omega$. -/
theorem isGlobalMinOnAccessible_iff_eq_compBasisState_min_of_isSevering {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ} {z₀ : BitString N}
    (hf : IsSevering f) (hΨ₀ : IsPureState Ψ₀) (hz₀ : f z₀ = minObjValue f) :
    IsGlobalMinOnAccessible f Ψ₀ ω ↔ ω = compBasisState z₀ :=
  (isGlobalMinOnAccessible_iff_isGroundState_of_isUniversal (isUniversal_of_isSevering hf)
    hΨ₀).trans (isGroundState_iff_eq_compBasisState_min_of_isSevering hf hz₀)

/-- If $f$ is severing and $\Psi_0$ is a pure initial state, $F$ admits a unique state on $\Omega$
that is simultaneously a local and global minimizer. -/
theorem existsUnique_localAndGlobalMin_of_isSevering {f : BitString N → ℝ}
    {Ψ₀ : Matrix (BitString N) (BitString N) ℂ} (hf : IsSevering f) (hΨ₀ : IsPureState Ψ₀) :
    ∃! ω : Matrix (BitString N) (BitString N) ℂ,
      IsLocalMinOnAccessible f Ψ₀ ω ∧ IsGlobalMinOnAccessible f Ψ₀ ω := by
  obtain ⟨z₀, hz₀⟩ := exists_eq_minObjValue f
  refine ⟨compBasisState z₀,
    ⟨(isLocalMinOnAccessible_iff_eq_compBasisState_min_of_isSevering hf hΨ₀ hz₀).mpr rfl,
     (isGlobalMinOnAccessible_iff_eq_compBasisState_min_of_isSevering hf hΨ₀ hz₀).mpr rfl⟩,
    fun ω ⟨hloc, _⟩ ↦
      (isLocalMinOnAccessible_iff_eq_compBasisState_min_of_isSevering hf hΨ₀ hz₀).mp hloc⟩

end MinimaAndSaddlePoints

/-! ### Two-Qubit Non-Vacuity Witness -/

section TwoQubitWitness

private def witnessValInt (a b : Bool) : ℤ :=
  (2 : ℤ) ^ (2 * a.toNat + b.toNat) - 1

private lemma witnessValInt_inj :
    ∀ a0 a1 b0 b1 : Bool, witnessValInt a0 a1 = witnessValInt b0 b1 → a0 = b0 ∧ a1 = b1 := by
  decide

private lemma witnessValInt_diff_inj :
    ∀ a0 a1 b0 b1 c0 c1 d0 d1 : Bool,
      ¬(a0 = b0 ∧ a1 = b1) → ¬(c0 = d0 ∧ c1 = d1) →
      witnessValInt a0 a1 - witnessValInt b0 b1 = witnessValInt c0 c1 - witnessValInt d0 d1 →
      (a0 = c0 ∧ a1 = c1) ∧ (b0 = d0 ∧ b1 = d1) := by
  decide

private lemma bitString_two_eq_iff {z z' : BitString 2} :
    z = z' ↔ z 0 = z' 0 ∧ z 1 = z' 1 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
   fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩

/-- Concrete severing classical objective on two qubits (`BitString 2`), given by
$f(z) = 2^{2 z_0 + z_1} - 1$ and taking values $0, 1, 3, 7$ on the four bit strings. -/
def severingWitnessTwo (z : BitString 2) : ℝ :=
  (2 : ℝ) ^ (2 * (z 0).toNat + (z 1).toNat) - 1

theorem severingWitnessTwo_def (z : BitString 2) :
    severingWitnessTwo z = (2 : ℝ) ^ (2 * (z 0).toNat + (z 1).toNat) - 1 := by rfl

@[simp, grind =]
theorem severingWitnessTwo_apply (z : BitString 2) :
    severingWitnessTwo z = (2 : ℝ) ^ (2 * (z 0).toNat + (z 1).toNat) - 1 := by rfl

private lemma severingWitnessTwo_eq_intCast (z : BitString 2) :
    severingWitnessTwo z = (witnessValInt (z 0) (z 1) : ℝ) := by
  rw [severingWitnessTwo_def, witnessValInt]; push_cast; rfl

/-- `severingWitnessTwo` is a severing objective function on `BitString 2`. -/
theorem isSevering_severingWitnessTwo : IsSevering severingWitnessTwo := by
  rw [isSevering_iff]
  refine ⟨fun z z' h ↦ ?_, fun z z' t t' hzz htt hdiff ↦ ?_⟩
  · rw [severingWitnessTwo_eq_intCast, severingWitnessTwo_eq_intCast, Int.cast_inj] at h
    exact bitString_two_eq_iff.mpr (witnessValInt_inj (z 0) (z 1) (z' 0) (z' 1) h)
  · rw [severingWitnessTwo_eq_intCast, severingWitnessTwo_eq_intCast,
      severingWitnessTwo_eq_intCast, severingWitnessTwo_eq_intCast,
      ← Int.cast_sub, ← Int.cast_sub, Int.cast_inj] at hdiff
    have h1 : ¬(z 0 = z' 0 ∧ z 1 = z' 1) := mt bitString_two_eq_iff.mpr hzz
    have h2 : ¬(t 0 = t' 0 ∧ t 1 = t' 1) := mt bitString_two_eq_iff.mpr htt
    obtain ⟨hzt, hzt'⟩ :=
      witnessValInt_diff_inj (z 0) (z 1) (z' 0) (z' 1) (t 0) (t 1) (t' 0) (t' 1) h1 h2 hdiff
    exact ⟨bitString_two_eq_iff.mpr hzt, bitString_two_eq_iff.mpr hzt'⟩

/-- `severingWitnessTwo` generates universal two-qubit QAOA circuits
($G(B, C) = \mathrm{SU}(4)$). -/
theorem isUniversal_severingWitnessTwo : IsUniversal severingWitnessTwo :=
  isUniversal_of_isSevering isSevering_severingWitnessTwo

/-- The asymptotic Lie algebra of `severingWitnessTwo` equals $\mathfrak{su}(4)$. -/
theorem asymptoticLieAlgebra_severingWitnessTwo :
    asymptoticLieAlgebra severingWitnessTwo = LieAlgebra.Unitary.su (BitString 2) :=
  asymptoticLieAlgebra_eq_su_of_isSevering isSevering_severingWitnessTwo

/-- The global minimum value of `severingWitnessTwo` is $0$. -/
theorem minObjValue_severingWitnessTwo : minObjValue severingWitnessTwo = 0 := by
  refine le_antisymm (by simpa using minObjValue_le severingWitnessTwo (fun _ ↦ false)) ?_
  rw [minObjValue_def, Finset.le_inf'_iff]; intro z _
  rw [severingWitnessTwo_def]; cases z 0 <;> cases z 1 <;> norm_num

/-- The global maximum value of `severingWitnessTwo` is $7$. -/
theorem maxObjValue_severingWitnessTwo : maxObjValue severingWitnessTwo = 7 := by
  refine le_antisymm ?_ ?_
  · rw [maxObjValue_def, Finset.sup'_le_iff]; intro z _
    rw [severingWitnessTwo_def]; cases z 0 <;> cases z 1 <;> norm_num
  · have h7 := le_maxObjValue severingWitnessTwo (fun _ ↦ true)
    norm_num [severingWitnessTwo_apply] at h7; exact h7

/-- Starting from the two-qubit uniform superposition $|+\rangle\langle +|$, the ground state
$|00\rangle\langle 00|$ is both a local and a global minimizer of `severingWitnessTwo`. -/
theorem isLocalAndGlobalMin_severingWitnessTwo :
    IsLocalMinOnAccessible severingWitnessTwo (plusState 2)
      (compBasisState (fun _ : Fin 2 ↦ false)) ∧
    IsGlobalMinOnAccessible severingWitnessTwo (plusState 2)
      (compBasisState (fun _ : Fin 2 ↦ false)) := by
  have hz₀ : severingWitnessTwo (fun _ : Fin 2 ↦ false) = minObjValue severingWitnessTwo := by
    simp [minObjValue_severingWitnessTwo]
  exact ⟨(isLocalMinOnAccessible_iff_eq_compBasisState_min_of_isSevering
      isSevering_severingWitnessTwo (isPureState_plusState 2) hz₀).mpr rfl,
    (isGlobalMinOnAccessible_iff_eq_compBasisState_min_of_isSevering
      isSevering_severingWitnessTwo (isPureState_plusState 2) hz₀).mpr rfl⟩

/-- Starting from $|+\rangle\langle +|$, the intermediate computational basis state
$|01\rangle\langle 01|$ (with objective value $1 \in (0, 7)$) is a saddle point of
`severingWitnessTwo`. -/
theorem isSaddlePoint_severingWitnessTwo :
    IsSaddlePoint severingWitnessTwo (plusState 2) (compBasisState ![false, true]) := by
  refine isSaddlePoint_of_isEigenstate_of_nonExtremal isUniversal_severingWitnessTwo
    (isPureState_plusState 2) (isEigenstate_compBasisState severingWitnessTwo ![false, true])
    ?_ ?_
  · rw [objectiveFun_compBasisState, minObjValue_severingWitnessTwo]
    norm_num [severingWitnessTwo_apply]
  · rw [objectiveFun_compBasisState, maxObjValue_severingWitnessTwo]
    norm_num [severingWitnessTwo_apply]

end TwoQubitWitness

end Papers.arxiv_2210_12406

end
