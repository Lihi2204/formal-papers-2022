module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. A. Pechersky, E. L. Presman, A. A.
   Yambartsev, "Sojourn times of Markov symmetric processes in continuous time",
   arXiv:2212.01975, https://arxiv.org/abs/2212.01975. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.JumpChain
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Shared Definitions for `arxiv-2212.01975`

Core mathematical definitions and `@[simp]` / `_def` evaluation APIs for Pechersky, Presman, and
Yambartsev, *"Sojourn times of Markov symmetric processes in continuous time"* (`arXiv:2212.01975`):

* Discrete state space `Fin N` (representing `{1, ..., N}`) and scaled grid `scaledState`.
* Birth-death transition rates `birthDeathRate`, Markov generator matrix `birthDeathQ`, generator
  action `birthDeathGen`, and scaled generator `scaledGen`.
* Stationary distribution `stationaryProb` / `stationaryMeasure` and embedded chain transition
  matrix `embeddedProbMatrix` with stationary distribution `embeddedStationaryProb`.
* Fleming nonlinear semigroup `flemingSemigroupN`, discrete Hamiltonian `flemingGeneratorN`,
  limiting Hamiltonian `hamiltonian`, boundary operator `hamiltonianBdry`, probe space `C1Zero`.
* Legendre dual `lagrangian`, closed-form formulas `lagrangianReal` / `lagrangianPaperIntegrand`,
  and path action functional `rateFunctional`.

## Source correspondence

* Section 2 (`\label{1.3}`), `\reff{3.1}`, `\reff{1.2}`: `birthDeathRate`, `birthDeathQ`,
  `birthDeathGen`.
* Section 2.1 (`\label{stat.dist}`): `stationaryProb`, `stationaryMeasure`.
* Section 2.2 (`\label{s3.1}`): `embeddedProbMatrix`, `embeddedStationaryProb`.
* Section 3 (`\reff{g4.1}`): `scaledState`, `scaledGrid`, `scaledGen`.
* Section 5.1 (`\reff{10.1}`, `\reff{11.2}`, `\reff{11.3}`): `flemingSemigroupN`,
  `flemingGeneratorN`, `hamiltonian`, `hamiltonianBdry`, `C1Zero`, `limitingOp`.
* Section 5.4 & 5.5 (`\reff{Lxu}`, `\reff{RF}`): `lagrangian`, `lagrangianReal`,
  `lagrangianPaperIntegrand`, `rateFunctional`.

## Formalization Notes

Appendix 1 boundary/viscosity adjustments are proved in `FlemingViscosity.lean` and documented
in `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2212_01975

/-! ### 1. State space and scaled grid -/

/-- Natural state label `m.1 + 1 ∈ {1, ..., N}` corresponding to `m : Fin N`. -/
def stateNum {N : ℕ} (m : Fin N) : ℕ := m.1 + 1

/-- Definitional expansion of `stateNum`. -/
theorem stateNum_def {N : ℕ} (m : Fin N) : stateNum m = m.1 + 1 := by rfl

/-- Evaluation of `stateNum`. -/
@[simp]
theorem stateNum_apply {N : ℕ} (m : Fin N) : stateNum m = m.1 + 1 := by rfl

/-- Positivity of `stateNum`. -/
theorem stateNum_pos {N : ℕ} (m : Fin N) : 0 < stateNum m := by
  rw [stateNum_def]; exact Nat.succ_pos m.1

/-- Upper bound `stateNum m ≤ N`. -/
theorem stateNum_le {N : ℕ} (m : Fin N) : stateNum m ≤ N := by
  rw [stateNum_def]; exact m.isLt

/-- Scaled state `(m.1 + 1) / N ∈ (0, 1]` for `m : Fin N`. -/
def scaledState {N : ℕ} (m : Fin N) : ℝ := ((m.1 + 1 : ℕ) : ℝ) / N

/-- Definitional expansion of `scaledState`. -/
theorem scaledState_def {N : ℕ} (m : Fin N) :
    scaledState m = ((m.1 + 1 : ℕ) : ℝ) / N := by rfl

/-- Evaluation of `scaledState`. -/
@[simp]
theorem scaledState_apply {N : ℕ} (m : Fin N) :
    scaledState m = ((m.1 + 1 : ℕ) : ℝ) / N := by rfl

/-- Strict positivity of `scaledState` when `1 ≤ N`. -/
theorem scaledState_pos {N : ℕ} (hN : 1 ≤ N) (m : Fin N) : 0 < scaledState m := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
  exact div_pos (Nat.cast_pos.mpr (Nat.succ_pos m.1)) hNpos

/-- Upper bound `scaledState m ≤ 1`. -/
theorem scaledState_le_one {N : ℕ} (m : Fin N) : scaledState m ≤ 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le m.1) m.isLt)
  rw [scaledState_apply, div_le_one hNpos]
  exact_mod_cast m.isLt

/-- Every scaled state lies in `[0, 1]`. -/
theorem scaledState_mem_Icc {N : ℕ} (hN : 1 ≤ N) (m : Fin N) :
    scaledState m ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(scaledState_pos hN m).le, scaledState_le_one m⟩

/-- Injectivity of `scaledState` on `Fin N`. -/
theorem scaledState_injective {N : ℕ} : Function.Injective (scaledState (N := N)) := by
  intro i j hij
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i.1) i.isLt)
  simp only [scaledState_apply] at hij
  have hcast : ((i.1 + 1 : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) :=
    (div_left_inj₀ hNpos.ne').mp hij
  exact Fin.ext (Nat.succ.inj (Nat.cast_injective hcast))

/-- The finite scaled grid `\mathfrak{N}^N = {1/N, 2/N, ..., 1} ⊂ [0, 1]`. -/
def scaledGrid (N : ℕ) : Set ℝ := Set.range (scaledState (N := N))

/-- Definitional expansion of `scaledGrid`. -/
theorem scaledGrid_def (N : ℕ) : scaledGrid N = Set.range (scaledState (N := N)) := by rfl

/-- Membership characterization for `scaledGrid`. -/
@[simp]
theorem mem_scaledGrid_iff {N : ℕ} {x : ℝ} :
    x ∈ scaledGrid N ↔ ∃ m : Fin N, scaledState m = x := by rw [scaledGrid_def]; rfl

/-- Every element of `scaledGrid N` lies in `[0, 1]`. -/
theorem scaledGrid_subset_Icc (N : ℕ) : scaledGrid N ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro x hx
  obtain ⟨m, rfl⟩ := mem_scaledGrid_iff.mp hx
  exact scaledState_mem_Icc (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le m.1) m.isLt)) m

/-! ### 2. Birth-death rates and continuous-time Markov generator `Q^N` -/

/-- Transition rate `λ_{m, j}` from state `m.1 + 1` to `j.1 + 1` (`\reff{1.2}`). -/
def birthDeathRate (N : ℕ) (lam : ℝ) (i j : Fin N) : ℝ :=
  if j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 then lam * ((i.1 + 1 : ℕ) : ℝ) else 0

/-- Definitional expansion of `birthDeathRate`. -/
theorem birthDeathRate_def (N : ℕ) (lam : ℝ) (i j : Fin N) :
    birthDeathRate N lam i j =
      if j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 then lam * ((i.1 + 1 : ℕ) : ℝ) else 0 := by rfl

/-- Evaluation of `birthDeathRate`. -/
@[simp]
theorem birthDeathRate_apply (N : ℕ) (lam : ℝ) (i j : Fin N) :
    birthDeathRate N lam i j =
      if j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 then lam * ((i.1 + 1 : ℕ) : ℝ) else 0 := by rfl

/-- Nonnegativity of `birthDeathRate` when `0 ≤ lam`. -/
theorem birthDeathRate_nonneg {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (i j : Fin N) :
    0 ≤ birthDeathRate N lam i j := by
  rw [birthDeathRate_apply]
  split_ifs
  · positivity
  · exact le_rfl

/-- `HasNonnegOffDiag` for `birthDeathRate` when `0 ≤ lam`. -/
theorem hasNonnegOffDiag_birthDeathRate {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ProbabilityTheory.HasNonnegOffDiag (birthDeathRate N lam) :=
  fun i j _ ↦ birthDeathRate_nonneg hlam i j

/-- Markov generator matrix `Q^N` of the symmetric-rate birth-death process on `{1, ..., N}`. -/
def birthDeathQ (N : ℕ) (lam : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ProbabilityTheory.jumpRateMatrix (birthDeathRate N lam)

/-- Definitional expansion of `birthDeathQ`. -/
theorem birthDeathQ_def (N : ℕ) (lam : ℝ) :
    birthDeathQ N lam = ProbabilityTheory.jumpRateMatrix (birthDeathRate N lam) := by rfl

/-- Off-diagonal entry of `birthDeathQ`. -/
theorem birthDeathQ_apply_ne {N : ℕ} (lam : ℝ) {i j : Fin N} (hij : i ≠ j) :
    birthDeathQ N lam i j = birthDeathRate N lam i j := by
  rw [birthDeathQ_def, ProbabilityTheory.jumpRateMatrix_of_ne _ hij]

/-- Diagonal entry of `birthDeathQ`. -/
theorem birthDeathQ_apply_diag {N : ℕ} (lam : ℝ) (i : Fin N) :
    birthDeathQ N lam i i = -∑ j ∈ Finset.univ.erase i, birthDeathRate N lam i j := by
  rw [birthDeathQ_def, ProbabilityTheory.jumpRateMatrix_diag]

/-- `birthDeathQ N lam` is a Markov generator whenever `0 ≤ lam`. -/
theorem isMarkovGenerator_birthDeathQ {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    (birthDeathQ N lam).IsMarkovGenerator := by
  rw [birthDeathQ_def]
  exact (Matrix.isMarkovGenerator_jumpRateMatrix_iff (birthDeathRate N lam)).mpr
    (hasNonnegOffDiag_birthDeathRate hlam)

private lemma ite_or_succ_eq (a b : ℕ) (x : ℝ) :
    (if b = a + 1 ∨ a = b + 1 then x else 0) =
      (if b = a + 1 then x else 0) + (if a = b + 1 then x else 0) := by
  by_cases h1 : b = a + 1
  · subst h1
    have h2 : ¬a = (a + 1) + 1 := by omega
    simp [h2]
  · by_cases h2 : a = b + 1
    · subst h2
      simp [h1]
    · simp [h1, h2]

/-- Explicit formula for the departure rate of `birthDeathQ N lam` (`R_m` in Section 2.2). -/
theorem departureRate_birthDeathQ (N : ℕ) (lam : ℝ) (i : Fin N) :
    Matrix.departureRate (birthDeathQ N lam) i =
      (if i.1 + 1 < N then lam * ((i.1 + 1 : ℕ) : ℝ) else 0) +
        (if 0 < i.1 then lam * ((i.1 + 1 : ℕ) : ℝ) else 0) := by
  rw [Matrix.departureRate_def]
  have hsum : ∑ j ∈ Finset.univ.erase i, birthDeathQ N lam i j =
      ∑ j : Fin N,
        (if j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 then lam * ((i.1 + 1 : ℕ) : ℝ) else 0) := by
    let g : Fin N → ℝ := fun j ↦
      if j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 then lam * ((i.1 + 1 : ℕ) : ℝ) else 0
    have hdiag : g i = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
    calc ∑ j ∈ Finset.univ.erase i, birthDeathQ N lam i j
        = ∑ j ∈ Finset.univ.erase i, g j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [birthDeathQ_apply_ne lam (Finset.ne_of_mem_erase hj).symm, birthDeathRate_apply]
      _ = g i + ∑ j ∈ Finset.univ.erase i, g j := by rw [hdiag, zero_add]
      _ = ∑ j : Fin N, g j := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
  rw [hsum]
  simp_rw [ite_or_succ_eq i.1 _ _, Finset.sum_add_distrib]
  congr 1
  · by_cases hi : i.1 + 1 < N
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
      · simp
      · intro j _ hne
        exact ite_eq_right_iff.mpr fun hval ↦ absurd (Fin.ext hval) hne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hval ↦ absurd (hval ▸ j.isLt) hi
  · by_cases hi : 0 < i.1
    · have hlt : i.1 - 1 < N := lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Finset.sum_eq_single ⟨i.1 - 1, hlt⟩]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h
      · intro j _ hne
        exact ite_eq_right_iff.mpr fun hval ↦ False.elim (hne (Fin.ext (by dsimp; omega)))
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hval ↦ absurd (by omega) hi

/-- Uniform upper bound `departureRate (birthDeathQ N lam) i ≤ 2 * lam * N` when `0 ≤ lam`. -/
theorem departureRate_birthDeathQ_le {N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (i : Fin N) :
    Matrix.departureRate (birthDeathQ N lam) i ≤ 2 * lam * N := by
  rw [departureRate_birthDeathQ]
  have h1 : (if i.1 + 1 < N then lam * ((i.1 + 1 : ℕ) : ℝ) else 0) ≤ lam * N := by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) hlam
    · exact mul_nonneg hlam (Nat.cast_nonneg N)
  have h2 : (if 0 < i.1 then lam * ((i.1 + 1 : ℕ) : ℝ) else 0) ≤ lam * N := by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) hlam
    · exact mul_nonneg hlam (Nat.cast_nonneg N)
  linarith

/-- Generator operator `G^N f` of `\reff{3.1}`. -/
def birthDeathGen (N : ℕ) (lam : ℝ) (f : Fin N → ℝ) (i : Fin N) : ℝ :=
  (birthDeathQ N lam *ᵥ f) i

/-- Definitional expansion of `birthDeathGen`. -/
theorem birthDeathGen_def (N : ℕ) (lam : ℝ) (f : Fin N → ℝ) (i : Fin N) :
    birthDeathGen N lam f i = (birthDeathQ N lam *ᵥ f) i := by rfl

/-- Explicit jump-difference formula `\reff{3.1}` for `birthDeathGen`. -/
theorem birthDeathGen_apply (N : ℕ) (lam : ℝ) (f : Fin N → ℝ) (i : Fin N) :
    birthDeathGen N lam f i =
      (if hup : i.1 + 1 < N then
        lam * ((i.1 + 1 : ℕ) : ℝ) * (f ⟨i.1 + 1, hup⟩ - f i) else 0) +
      (if _hdn : 0 < i.1 then
        lam * ((i.1 + 1 : ℕ) : ℝ) *
          (f ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ - f i) else 0) := by
  rw [birthDeathGen_def, birthDeathQ_def, ProbabilityTheory.jumpRateMatrix_mulVec_apply,
    ProbabilityTheory.jumpGenerator_eq_sum_erase]
  let g : Fin N → ℝ := fun j ↦
    (if j.1 = i.1 + 1 then lam * ((i.1 + 1 : ℕ) : ℝ) * (f j - f i) else 0) +
      (if i.1 = j.1 + 1 then lam * ((i.1 + 1 : ℕ) : ℝ) * (f j - f i) else 0)
  have hdiag : g i = 0 := by simp [g]
  have hsum : ∑ j ∈ Finset.univ.erase i, birthDeathRate N lam i j * (f j - f i) =
      ∑ j : Fin N, g j := by
    calc ∑ j ∈ Finset.univ.erase i, birthDeathRate N lam i j * (f j - f i)
        = ∑ j ∈ Finset.univ.erase i, g j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [birthDeathRate_apply, ite_or_succ_eq i.1 j.1 _, add_mul]
          dsimp only [g]
          simp only [ite_mul, zero_mul]
      _ = g i + ∑ j ∈ Finset.univ.erase i, g j := by rw [hdiag, zero_add]
      _ = ∑ j : Fin N, g j := Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)
  rw [hsum]
  simp only [g, Finset.sum_add_distrib]
  congr 1
  · by_cases hi : i.1 + 1 < N
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
      · simp
      · intro j _ hne
        exact ite_eq_right_iff.mpr fun hval ↦ absurd (Fin.ext hval) hne
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hi, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hval ↦ absurd (hval ▸ j.isLt) hi
  · by_cases hi : 0 < i.1
    · have hlt : i.1 - 1 < N := lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
      simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i.1 - 1, hlt⟩]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h
      · intro j _ hne
        exact ite_eq_right_iff.mpr fun hval ↦ False.elim (hne (Fin.ext (by dsimp; omega)))
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hi, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hval ↦ absurd (by omega) hi

/-- Scaled generator `g^N f` acting on functions `f : ℝ → ℝ` at `m : Fin N` (`\reff{g4.1}`). -/
def scaledGen (N : ℕ) (lam : ℝ) (f : ℝ → ℝ) (m : Fin N) : ℝ :=
  birthDeathGen N lam (fun k ↦ f (scaledState k)) m

/-- Definitional expansion of `scaledGen`. -/
theorem scaledGen_def (N : ℕ) (lam : ℝ) (f : ℝ → ℝ) (m : Fin N) :
    scaledGen N lam f m = birthDeathGen N lam (fun k ↦ f (scaledState k)) m := by rfl

/-- Evaluation of `scaledGen` via `birthDeathGen`. -/
@[simp]
theorem scaledGen_apply (N : ℕ) (lam : ℝ) (f : ℝ → ℝ) (m : Fin N) :
    scaledGen N lam f m = birthDeathGen N lam (fun k ↦ f (scaledState k)) m := by rfl

/-- Explicit scaled generator formula `\reff{g4.1}` on `scaledState m`. -/
theorem scaledGen_eq (N : ℕ) (lam : ℝ) (f : ℝ → ℝ) (m : Fin N) :
    scaledGen N lam f m =
      (if scaledState m < 1 then
        lam * N * scaledState m * (f (scaledState m + 1 / N) - f (scaledState m)) else 0) +
      (if 1 / (N : ℝ) < scaledState m then
        lam * N * scaledState m * (f (scaledState m - 1 / N) - f (scaledState m)) else 0) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le m.1) m.isLt)
  have hmN : lam * ((m.1 + 1 : ℕ) : ℝ) = lam * N * scaledState m := by
    rw [scaledState_apply]; field_simp [hNpos.ne']
  have hup_iff : m.1 + 1 < N ↔ scaledState m < 1 := by
    rw [scaledState_apply, div_lt_one hNpos]; norm_cast
  have hdn_iff : 0 < m.1 ↔ 1 / (N : ℝ) < scaledState m := by
    rw [scaledState_apply, div_lt_div_iff_of_pos_right hNpos]; norm_cast; omega
  rw [scaledGen_apply, birthDeathGen_apply]
  congr 1
  · by_cases hup : m.1 + 1 < N
    · have hup' : scaledState m < 1 := hup_iff.mp hup
      have hsc : scaledState ⟨m.1 + 1, hup⟩ = scaledState m + 1 / N := by
        simp only [scaledState_apply]; push_cast; ring
      simp only [hup, hup', ↓reduceDIte, ↓reduceIte, hsc, hmN]
    · have hup' : ¬ scaledState m < 1 := mt hup_iff.mpr hup
      simp only [hup, hup', ↓reduceDIte, ↓reduceIte]
  · by_cases hdn : 0 < m.1
    · have hdn' : 1 / (N : ℝ) < scaledState m := hdn_iff.mp hdn
      have hsc : scaledState ⟨m.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ =
          scaledState m - 1 / N := by
        simp only [scaledState_apply, Nat.sub_add_cancel hdn]; push_cast; ring
      simp only [hdn, hdn', ↓reduceDIte, ↓reduceIte, hsc, hmN]
    · have hdn' : ¬ 1 / (N : ℝ) < scaledState m := mt hdn_iff.mpr hdn
      simp only [hdn, hdn', ↓reduceDIte, ↓reduceIte]

/-! ### 3. Stationary distribution `π^N` and embedded Markov chain -/

/-- Stationary probability weight `\pi^N(m) = (1 / (m.1 + 1)) / H_N` (`\reff{stat.dist}`). -/
def stationaryProb (N : ℕ) (m : Fin N) : ℝ :=
  (1 / ((m.1 + 1 : ℕ) : ℝ)) / (harmonic N : ℝ)

/-- Definitional expansion of `stationaryProb`. -/
theorem stationaryProb_def (N : ℕ) (m : Fin N) :
    stationaryProb N m = (1 / ((m.1 + 1 : ℕ) : ℝ)) / (harmonic N : ℝ) := by rfl

/-- Evaluation of `stationaryProb`. -/
@[simp]
theorem stationaryProb_apply (N : ℕ) (m : Fin N) :
    stationaryProb N m = (1 / ((m.1 + 1 : ℕ) : ℝ)) / (harmonic N : ℝ) := by rfl

/-- Stationary probability measure `\pi^N` on `Fin N`. -/
def stationaryMeasure (N : ℕ) : Measure (Fin N) :=
  ∑ m : Fin N, ENNReal.ofReal (stationaryProb N m) • Measure.dirac m

/-- Definitional expansion of `stationaryMeasure`. -/
theorem stationaryMeasure_def (N : ℕ) :
    stationaryMeasure N =
      ∑ m : Fin N, ENNReal.ofReal (stationaryProb N m) • Measure.dirac m := by rfl

/-- Singleton mass of `stationaryMeasure N` at `m : Fin N`. -/
@[simp]
theorem stationaryMeasure_singleton (N : ℕ) (m : Fin N) :
    stationaryMeasure N {m} = ENNReal.ofReal (stationaryProb N m) := by
  rw [stationaryMeasure_def]
  let eval : Measure (Fin N) →+ ℝ≥0∞ :=
    { toFun := fun μ ↦ μ {m}
      map_zero' := by simp
      map_add' := fun μ ν ↦ by simp }
  change eval (∑ b : Fin N, ENNReal.ofReal (stationaryProb N b) • Measure.dirac b) = _
  rw [map_sum]
  rw [Finset.sum_eq_single m]
  · simp [eval, smul_apply]
  · intro b _ hb
    simp [eval, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton m), hb.symm]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- Transition matrix of the discrete-time embedded Markov chain `\wh{X}^N` (Section 2.2). -/
def embeddedProbMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun i j ↦
  if i.1 = 0 ∧ j.1 = 1 then 1
  else if i.1 + 1 = N ∧ j.1 + 2 = N then 1
  else if 0 < i.1 ∧ i.1 + 1 < N ∧ (j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) then 1 / 2
  else if N = 1 ∧ i.1 = 0 ∧ j.1 = 0 then 1
  else 0

/-- Definitional expansion of `embeddedProbMatrix`. -/
theorem embeddedProbMatrix_def (N : ℕ) :
    embeddedProbMatrix N = fun i j ↦
      if i.1 = 0 ∧ j.1 = 1 then 1
      else if i.1 + 1 = N ∧ j.1 + 2 = N then 1
      else if 0 < i.1 ∧ i.1 + 1 < N ∧ (j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) then 1 / 2
      else if N = 1 ∧ i.1 = 0 ∧ j.1 = 0 then 1
      else 0 := by rfl

/-- Entrywise evaluation of `embeddedProbMatrix`. -/
@[simp]
theorem embeddedProbMatrix_apply (N : ℕ) (i j : Fin N) :
    embeddedProbMatrix N i j =
      if i.1 = 0 ∧ j.1 = 1 then 1
      else if i.1 + 1 = N ∧ j.1 + 2 = N then 1
      else if 0 < i.1 ∧ i.1 + 1 < N ∧ (j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) then 1 / 2
      else if N = 1 ∧ i.1 = 0 ∧ j.1 = 0 then 1
      else 0 := by rfl

/-- Stationary distribution `\wh{\pi}^N` of the embedded chain `\wh{X}^N` (Section 2.2). -/
def embeddedStationaryProb (N : ℕ) (m : Fin N) : ℝ :=
  if N ≤ 1 then 1
  else if m.1 = 0 ∨ m.1 + 1 = N then 1 / (2 * ((N : ℝ) - 1))
  else 1 / ((N : ℝ) - 1)

/-- Definitional expansion of `embeddedStationaryProb`. -/
theorem embeddedStationaryProb_def (N : ℕ) (m : Fin N) :
    embeddedStationaryProb N m =
      if N ≤ 1 then 1
      else if m.1 = 0 ∨ m.1 + 1 = N then 1 / (2 * ((N : ℝ) - 1))
      else 1 / ((N : ℝ) - 1) := by rfl

/-- Evaluation of `embeddedStationaryProb`. -/
@[simp]
theorem embeddedStationaryProb_apply (N : ℕ) (m : Fin N) :
    embeddedStationaryProb N m =
      if N ≤ 1 then 1
      else if m.1 = 0 ∨ m.1 + 1 = N then 1 / (2 * ((N : ℝ) - 1))
      else 1 / ((N : ℝ) - 1) := by rfl

/-! ### 4. Fleming semigroup, nonlinear Hamiltonian, and test function spaces -/

/-- Discrete Fleming semigroup `V_t^N f` acting on initial state `m₀ : Fin N` (`\reff{10.1}`). -/
def flemingSemigroupN (N : ℕ) (lam : ℝ) (t : ℝ≥0) (f : ℝ → ℝ) (m₀ : Fin N) : ℝ :=
  (1 / (N : ℝ)) * Real.log
    (∑ j : Fin N, NormedSpace.exp ((t : ℝ) • birthDeathQ N lam) m₀ j *
      Real.exp ((N : ℝ) * f (scaledState j)))

/-- Definitional expansion of `flemingSemigroupN`. -/
theorem flemingSemigroupN_def (N : ℕ) (lam : ℝ) (t : ℝ≥0) (f : ℝ → ℝ) (m₀ : Fin N) :
    flemingSemigroupN N lam t f m₀ =
      (1 / (N : ℝ)) * Real.log
        (∑ j : Fin N, NormedSpace.exp ((t : ℝ) • birthDeathQ N lam) m₀ j *
          Real.exp ((N : ℝ) * f (scaledState j))) := by rfl

/-- Discrete nonlinear Fleming generator `\mathcal{H}^N f(m)` (`\reff{11.1}`, Section 5.1). -/
def flemingGeneratorN (N : ℕ) (lam : ℝ) (f : ℝ → ℝ) (m : Fin N) : ℝ :=
  (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * f (scaledState m)) *
    birthDeathGen N lam (fun k ↦ Real.exp ((N : ℝ) * f (scaledState k))) m

/-- Definitional expansion of `flemingGeneratorN`. -/
theorem flemingGeneratorN_def (N : ℕ) (lam : ℝ) (f : ℝ → ℝ) (m : Fin N) :
    flemingGeneratorN N lam f m =
      (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * f (scaledState m)) *
        birthDeathGen N lam (fun k ↦ Real.exp ((N : ℝ) * f (scaledState k))) m := by rfl

/-- Explicit exponential-difference formula for `flemingGeneratorN` (Section 5.1). -/
theorem flemingGeneratorN_eq (N : ℕ) (lam : ℝ) (f : ℝ → ℝ) (m : Fin N) :
    flemingGeneratorN N lam f m =
      (if hup : m.1 + 1 < N then
        lam * scaledState m *
          (Real.exp ((N : ℝ) * (f (scaledState ⟨m.1 + 1, hup⟩) - f (scaledState m))) - 1)
      else 0) +
      (if _hdn : 0 < m.1 then
        lam * scaledState m *
          (Real.exp ((N : ℝ) *
            (f (scaledState ⟨m.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩) -
              f (scaledState m))) - 1)
      else 0) := by
  rw [flemingGeneratorN_def, birthDeathGen_apply]
  have hterm : ∀ k : Fin N,
      (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * f (scaledState m)) *
        (lam * ((m.1 + 1 : ℕ) : ℝ) *
          (Real.exp ((N : ℝ) * f (scaledState k)) - Real.exp ((N : ℝ) * f (scaledState m)))) =
      lam * scaledState m * (Real.exp ((N : ℝ) * (f (scaledState k) - f (scaledState m))) - 1) := by
    intro k
    have hexp : Real.exp (-(N : ℝ) * f (scaledState m)) *
        (Real.exp ((N : ℝ) * f (scaledState k)) - Real.exp ((N : ℝ) * f (scaledState m))) =
        Real.exp ((N : ℝ) * (f (scaledState k) - f (scaledState m))) - 1 := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 1
      · ring_nf
      · ring_nf; simp
    rw [scaledState_apply]
    calc (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * f (scaledState m)) *
          (lam * ((m.1 + 1 : ℕ) : ℝ) *
            (Real.exp ((N : ℝ) * f (scaledState k)) - Real.exp ((N : ℝ) * f (scaledState m))))
        = lam * (((m.1 + 1 : ℕ) : ℝ) / N) *
            (Real.exp (-(N : ℝ) * f (scaledState m)) *
              (Real.exp ((N : ℝ) * f (scaledState k)) -
                Real.exp ((N : ℝ) * f (scaledState m)))) := by ring
      _ = lam * (((m.1 + 1 : ℕ) : ℝ) / N) *
            (Real.exp ((N : ℝ) * (f (scaledState k) - f (scaledState m))) - 1) := by
          rw [hexp]
  rw [mul_add]
  congr 1
  · split_ifs with hup
    · exact hterm ⟨m.1 + 1, hup⟩
    · simp
  · split_ifs with hdn
    · exact hterm ⟨m.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩
    · simp

/-- Limiting Hamiltonian `H(\gamma, \kappa) = \lambda \gamma (e^\kappa + e^{-\kappa} - 2)`
(`\reff{11.2}`). -/
def hamiltonian (lam gamma kappa : ℝ) : ℝ :=
  lam * gamma * (Real.exp kappa + Real.exp (-kappa) - 2)

/-- Definitional expansion of `hamiltonian`. -/
theorem hamiltonian_def (lam gamma kappa : ℝ) :
    hamiltonian lam gamma kappa =
      lam * gamma * (Real.exp kappa + Real.exp (-kappa) - 2) := by rfl

/-- Evaluation of `hamiltonian`. -/
theorem hamiltonian_apply (lam gamma kappa : ℝ) :
    hamiltonian lam gamma kappa =
      lam * gamma * (Real.exp kappa + Real.exp (-kappa) - 2) := by rfl

/-- Nonnegativity of `hamiltonian` for `0 ≤ lam` and `0 ≤ gamma`. -/
theorem hamiltonian_nonneg {lam gamma : ℝ} (hlam : 0 ≤ lam) (hgamma : 0 ≤ gamma) (kappa : ℝ) :
    0 ≤ hamiltonian lam gamma kappa := by
  rw [hamiltonian_apply]
  have hdiff : Real.exp kappa + Real.exp (-kappa) - 2 =
      (Real.exp kappa - 1) ^ 2 / Real.exp kappa := by
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos kappa).ne']
    ring
  rw [hdiff]
  exact mul_nonneg (mul_nonneg hlam hgamma) (div_nonneg (sq_nonneg _) (Real.exp_pos kappa).le)

/-- Vanishing of `hamiltonian` at `\kappa = 0`. -/
@[simp]
theorem hamiltonian_zero_right (lam gamma : ℝ) : hamiltonian lam gamma 0 = 0 := by
  rw [hamiltonian_apply, neg_zero, Real.exp_zero]; ring

/-- Vanishing of `hamiltonian` at `\gamma = 0`. -/
@[simp]
theorem hamiltonian_zero_left (lam kappa : ℝ) : hamiltonian lam 0 kappa = 0 := by
  simp [hamiltonian_apply]

/-- Boundary-corrected Hamiltonian agreeing with `\lim_N H^N f(1) = \lambda (e^{-f'(1)} - 1)`
at `gamma = 1` and `hamiltonian` on `[0, 1)`. -/
def hamiltonianBdry (lam gamma kappa : ℝ) : ℝ :=
  if gamma = 1 then lam * (Real.exp (-kappa) - 1) else hamiltonian lam gamma kappa

/-- Definitional expansion of `hamiltonianBdry`. -/
theorem hamiltonianBdry_def (lam gamma kappa : ℝ) :
    hamiltonianBdry lam gamma kappa =
      if gamma = 1 then lam * (Real.exp (-kappa) - 1) else hamiltonian lam gamma kappa := by rfl

/-- Evaluation of `hamiltonianBdry` at `gamma = 1`. -/
@[simp]
theorem hamiltonianBdry_one (lam kappa : ℝ) :
    hamiltonianBdry lam 1 kappa = lam * (Real.exp (-kappa) - 1) := by
  rw [hamiltonianBdry_def]; simp

/-- Evaluation of `hamiltonianBdry` away from `gamma = 1`. -/
theorem hamiltonianBdry_of_ne_one {lam gamma : ℝ} (h : gamma ≠ 1) (kappa : ℝ) :
    hamiltonianBdry lam gamma kappa = hamiltonian lam gamma kappa := by
  rw [hamiltonianBdry_def, ite_eq_right_iff]
  intro heq; exact absurd heq h

/-- Probe space `\mathbf{C}_1^0[0,1]`: `C^1` on `[0,1]` with `derivWithin f [0, 1] 1 = 0`
(Section 5.1). -/
def C1Zero (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f (Set.Icc 0 1) ∧ derivWithin f (Set.Icc 0 1) 1 = 0

/-- Definitional expansion of `C1Zero`. -/
theorem C1Zero_def (f : ℝ → ℝ) :
    C1Zero f ↔ ContDiffOn ℝ 1 f (Set.Icc 0 1) ∧ derivWithin f (Set.Icc 0 1) 1 = 0 := Iff.rfl

/-- Constructor for `C1Zero` from global `ContDiff ℝ 1` (or `DifferentiableAt ℝ f 1`) with
`deriv f 1 = 0`. -/
theorem C1Zero_of_deriv_eq_zero {f : ℝ → ℝ} (hC1 : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hd1 : DifferentiableAt ℝ f 1) (hz : deriv f 1 = 0) : C1Zero f :=
  ⟨hC1, by
    rw [hd1.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one _ ⟨zero_le_one, le_rfl⟩), hz]⟩

/-- Limiting nonlinear operator `\mathcal{H} f(\gamma) = H(\gamma, f'(\gamma))` using the
within-derivative on `[0, 1]` (`\reff{11.3}`). -/
def limitingOp (lam : ℝ) (f : ℝ → ℝ) (gamma : ℝ) : ℝ :=
  hamiltonian lam gamma (derivWithin f (Set.Icc 0 1) gamma)

/-- Definitional expansion of `limitingOp`. -/
theorem limitingOp_def (lam : ℝ) (f : ℝ → ℝ) (gamma : ℝ) :
    limitingOp lam f gamma =
      hamiltonian lam gamma (derivWithin f (Set.Icc 0 1) gamma) := by rfl

/-- Evaluation of `limitingOp`. -/
@[simp]
theorem limitingOp_apply (lam : ℝ) (f : ℝ → ℝ) (gamma : ℝ) :
    limitingOp lam f gamma =
      hamiltonian lam gamma (derivWithin f (Set.Icc 0 1) gamma) := by rfl

/-! ### 5. Lagrangian and rate functional -/

/-- Legendre-Fenchel transform `L(\gamma, v) = \sup_\kappa (\kappa v - H(\gamma, \kappa))`
valued in `ℝ≥0∞` (`\reff{Lxu}`). -/
def lagrangian (lam gamma v : ℝ) : ℝ≥0∞ :=
  ⨆ kappa : ℝ, ENNReal.ofReal (kappa * v - hamiltonian lam gamma kappa)

/-- Definitional expansion of `lagrangian`. -/
theorem lagrangian_def (lam gamma v : ℝ) :
    lagrangian lam gamma v =
      ⨆ kappa : ℝ, ENNReal.ofReal (kappa * v - hamiltonian lam gamma kappa) := by rfl

/-- Closed-form real Lagrangian matching `\reff{RF}` for `lam > 0, gamma > 0` (and `0` at `0`). -/
def lagrangianReal (lam gamma v : ℝ) : ℝ :=
  v * Real.arsinh (v / (2 * lam * gamma)) -
    Real.sqrt (v ^ 2 + (2 * lam * gamma) ^ 2) + 2 * lam * gamma

/-- Definitional expansion of `lagrangianReal`. -/
theorem lagrangianReal_def (lam gamma v : ℝ) :
    lagrangianReal lam gamma v =
      v * Real.arsinh (v / (2 * lam * gamma)) -
        Real.sqrt (v ^ 2 + (2 * lam * gamma) ^ 2) + 2 * lam * gamma := by rfl

/-- Literal integrand displayed in `\reff{RF}`. -/
def lagrangianPaperIntegrand (lam gamma v : ℝ) : ℝ :=
  v * Real.log (v / (2 * lam * gamma) + Real.sqrt ((v / (2 * lam * gamma)) ^ 2 + 1)) -
    v + 2 * lam * gamma -
      (2 * lam * gamma) ^ 2 / (v + Real.sqrt (v ^ 2 + (2 * lam * gamma) ^ 2))

/-- Definitional expansion of `lagrangianPaperIntegrand`. -/
theorem lagrangianPaperIntegrand_def (lam gamma v : ℝ) :
    lagrangianPaperIntegrand lam gamma v =
      v * Real.log (v / (2 * lam * gamma) + Real.sqrt ((v / (2 * lam * gamma)) ^ 2 + 1)) -
        v + 2 * lam * gamma -
          (2 * lam * gamma) ^ 2 / (v + Real.sqrt (v ^ 2 + (2 * lam * gamma) ^ 2)) := by rfl

/-- Algebraic identity showing `lagrangianPaperIntegrand` equals `lagrangianReal` whenever
`0 < lam * gamma`. -/
theorem lagrangianPaperIntegrand_eq_lagrangianReal {lam gamma : ℝ} (hpos : 0 < lam * gamma)
    (v : ℝ) :
    lagrangianPaperIntegrand lam gamma v = lagrangianReal lam gamma v := by
  have ha : 0 < 2 * lam * gamma := by linarith
  have harc : Real.arsinh (v / (2 * lam * gamma)) =
      Real.log (v / (2 * lam * gamma) + Real.sqrt ((v / (2 * lam * gamma)) ^ 2 + 1)) := by
    rw [Real.arsinh]
    congr 2; ring_nf
  have hsq_pos : 0 < v + Real.sqrt (v ^ 2 + (2 * lam * gamma) ^ 2) := by
    have hlt : |v| < Real.sqrt (v ^ 2 + (2 * lam * gamma) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg v) (by linarith [sq_pos_of_pos ha])
    linarith [neg_abs_le v]
  have hrat : (2 * lam * gamma) ^ 2 / (v + Real.sqrt (v ^ 2 + (2 * lam * gamma) ^ 2)) =
      Real.sqrt (v ^ 2 + (2 * lam * gamma) ^ 2) - v := by
    rw [div_eq_iff hsq_pos.ne']
    have hsq : Real.sqrt (v ^ 2 + (2 * lam * gamma) ^ 2) ^ 2 = v ^ 2 + (2 * lam * gamma) ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith [hsq]
  rw [lagrangianPaperIntegrand_def, lagrangianReal_def, harc, hrat]
  ring

/-- Path large-deviation rate functional `I(\gamma) \in [0, \infty]` on `[0, T]`: equal to
`\int_{(0, T]} L(\gamma(t), \dot{\gamma}(t)) \, dt` for `[0, 1]`-valued absolutely continuous
paths and `\infty` otherwise (`\reff{16.1}`, `\reff{21.03.23-1}`). -/
def rateFunctional (lam T : ℝ) (gamma : ℝ → ℝ) : ℝ≥0∞ :=
  let _ := Classical.propDecidable
  if AbsolutelyContinuousOnInterval gamma 0 T ∧
      ∀ t ∈ Set.Icc 0 T, gamma t ∈ Set.Icc (0 : ℝ) 1
  then ∫⁻ t in Set.Ioc 0 T, lagrangian lam (gamma t) (deriv gamma t)
  else ∞

/-- Definitional expansion of `rateFunctional`. -/
theorem rateFunctional_def (lam T : ℝ) (gamma : ℝ → ℝ) :
    rateFunctional lam T gamma =
      let _ := Classical.propDecidable
      if AbsolutelyContinuousOnInterval gamma 0 T ∧
          ∀ t ∈ Set.Icc 0 T, gamma t ∈ Set.Icc (0 : ℝ) 1
      then ∫⁻ t in Set.Ioc 0 T, lagrangian lam (gamma t) (deriv gamma t)
      else ∞ := by rfl

end Papers.arxiv_2212_01975

end
