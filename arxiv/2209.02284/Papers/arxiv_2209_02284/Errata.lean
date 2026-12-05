module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Tan, Dimos V. Dimarogonas,
   "Compatibility checking of multiple control barrier functions for input constrained systems",
   arXiv:2209.02284 (v1), https://arxiv.org/abs/2209.02284. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02284.Verification

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Formalization Notes Counterexamples

This module formalizes compiling Lean 4 counterexamples on genuine control-affine carriers
satisfying all standing assumptions of Xiao Tan and Dimos V. Dimarogonas, "Compatibility checking
of multiple control barrier functions for input constrained systems" (`arXiv:2209.02284v1`), under
standard Lean axioms:

1. **Natural-number lattice indices in eq. (8) vs. Proposition 2** (`main.tex` lines 331--333,
   360--366): `candLatticeNat` restricts lattice offsets to `ℕ`, leaving negative-offset points
   such as `![-1] ∈ [-1, 1]` uncovered by `⋃ p ∈ candLatticeNat err1Set 1, nCube p 1`, whereas the
   `ℤ`-indexed lattice `candLattice` / `gridPoints` covers all of `err1Set`.
2. **Quantifier order in Definitions 1 and 2** (`main.tex` eq. (3), lines 240--243, and eq. (5),
   lines 261--264): `AreLiterallyCompatibleCBFs` and `AreLiterallyRobustlyCompatibleCBFs` allow
   the control input `u ∈ U` to depend on the barrier index `i`, whereas simultaneous compatibility
   (`cbfAdmissibleSet ≠ ∅`) fails at `0 ∈ safeSet err2Barrier` for a 2D box system with `N = 4`
   barriers.
3. **Non-compact set difference `B(x, r) \ B(x, ρ)` in Algorithm 2 Line 12** (`main.tex` line 460):
   passing `nCube 0 1 \ nCube 0 0` directly to `gridPoints` produces the active center
   `![1 / 2] ∈ literalActiveCenters ... 1`, which lies outside
   `checkingKernel err3SafeSet 1 (1 / 2)`.
4. **Zero-denominator singularity in eq. (11) and gradient bound in Example 2** (`main.tex`
   lines 420 and 642):
   - When `LA = 0` and `Lb = 0`, the real formula `2 * c / (LA * ‖u*‖ + Lb)` evaluates to `0`
     even for `c > 0`, whereas `expandRadius 0 0 c ‖u*‖ = ⊤` in `WithTop ℝ`.
   - In Example 2, `|∂_{x₁} b₁(-2.2, -2.8)| = 15.668 > 13`, so `‖∇b₁(v)‖_∞ ≤ 13` fails on
     `[-2.2, 2.2] × [-2.8, 2.8]`.
-/

@[expose] public section

open Filter Metric Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2209_02284

/-! ## 1. Erratum 1: Natural-Number Lattice in Eq. (8) vs. Proposition 2 -/

section Erratum1

/-- Smooth scalar barrier function `h(x) = 1 - x₀²` whose safe set is `[-1, 1]`. -/
def err1Barrier : Fin 1 → (Fin 1 → ℝ) → ℝ :=
  fun _ x ↦ 1 - x 0 ^ 2

/-- Compact nonempty 1D interval `[-1, 1]` in `Fin 1 → ℝ`. -/
def err1Set : Set (Fin 1 → ℝ) :=
  {x | x 0 ∈ Icc (-1) 1}

/-- Left endpoint `![-1]` of `err1Set`. -/
def err1Point : Fin 1 → ℝ :=
  ![-1]

/-- `err1Set` coincides with the safe set of `err1Barrier`. -/
theorem err1Set_eq_safeSet : err1Set = safeSet err1Barrier := by
  ext x
  simp only [err1Set, mem_ofPred_eq, mem_Icc, mem_safeSet_iff, Fin.forall_fin_one, err1Barrier,
    sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]

private lemma err1Set_eq_pi :
    err1Set = univ.pi (fun _ : Fin 1 ↦ Icc (-1 : ℝ) 1) := by
  ext x
  simp only [err1Set, mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_one]

/-- `err1Set` is compact. -/
theorem isCompact_err1Set : IsCompact err1Set := by
  rw [err1Set_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `err1Set` is nonempty. -/
theorem nonempty_err1Set : err1Set.Nonempty :=
  ⟨err1Point, by simp [err1Set, err1Point]⟩

/-- `err1Point` belongs to `err1Set`. -/
theorem err1Point_mem_err1Set : err1Point ∈ err1Set := by
  simp [err1Set, err1Point]

private lemma image_apply_zero_err1Set :
    (fun x : Fin 1 → ℝ ↦ x 0) '' err1Set = Icc (-1 : ℝ) 1 := by
  ext t
  refine ⟨?_, fun ht ↦ ⟨![t], ht, rfl⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact hx

/-- Lower coordinate bound `coordMin err1Set 0 = -1`. -/
theorem coordMin_err1Set : coordMin err1Set 0 = -1 := by
  rw [coordMin_eq_sInf nonempty_err1Set 0, image_apply_zero_err1Set]
  exact csInf_Icc (by norm_num)

/-- Upper coordinate bound `coordMax err1Set 0 = 1`. -/
theorem coordMax_err1Set : coordMax err1Set 0 = 1 := by
  rw [coordMax_eq_sSup nonempty_err1Set 0, image_apply_zero_err1Set]
  exact csSup_Icc (by norm_num)

/-- Bounding box center of `err1Set` is `0`. -/
theorem boundingCenter_err1Set : boundingCenter err1Set = 0 := by
  ext i
  fin_cases i
  simp [boundingCenter_apply, coordMin_err1Set, coordMax_err1Set]

/-- Under the literal `ℕ`-indexed lattice `candLatticeNat`, `err1Point` is not covered by any
`1`-cube centered in `candLatticeNat err1Set 1`. -/
theorem err1Point_notMem_candLatticeNat_iUnion :
    err1Point ∉ ⋃ p ∈ candLatticeNat err1Set 1, nCube p 1 := by
  simp only [mem_iUnion, exists_prop]
  rintro ⟨p, hp_cand, hp_cube⟩
  rcases mem_candLatticeNat_iff.mp hp_cand with ⟨_, hp_lat, _⟩
  rcases mem_latticePointsNat_iff.mp hp_lat with ⟨a, ha⟩
  have hp0 : p 0 = (a 0 : ℝ) := by
    have h := ha 0
    rw [boundingCenter_err1Set] at h
    simpa using h
  have habs : |err1Point 0 - p 0| ≤ (1 : ℝ) / 2 :=
    (mem_nCube_iff_abs_sub_le zero_le_one).mp hp_cube 0
  have ha0 : (0 : ℝ) ≤ (a 0 : ℝ) := Nat.cast_nonneg (a 0)
  have hpt0 : err1Point 0 = -1 := rfl
  rw [hpt0, hp0, abs_of_nonpos (by linarith)] at habs
  linarith

/-- Proposition 2 (`S ⊆ ⋃ p ∈ P, B(p, r)`) fails for `err1Set` and `r = 1` when `P_lattice` is
indexed by `ℕ` (`candLatticeNat`). -/
theorem not_err1Set_subset_candLatticeNat_iUnion :
    ¬ (err1Set ⊆ ⋃ p ∈ candLatticeNat err1Set 1, nCube p 1) :=
  fun hsub ↦ err1Point_notMem_candLatticeNat_iUnion (hsub err1Point_mem_err1Set)

/-- Under the `ℤ`-indexed lattice (`gridPoints` / `candLattice`), `err1Set` is covered by the
sampled `1`-cubes. -/
theorem err1Set_subset_gridPoints_iUnion :
    err1Set ⊆ ⋃ p ∈ gridPoints err1Set 1, nCube p 1 :=
  subset_iUnion_nCube_gridPoints isCompact_err1Set zero_lt_one

end Erratum1

/-! ## 2. Erratum 2: Quantifier Order in Definitions 1 and 2 -/

section Erratum2

/-- Constant drift field `f(x) = (-1, -1)` for the 2D unit-square counterexample. -/
def err2Drift : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun _ ↦ ![-1, -1]

/-- Constant input matrix `g(x) = [1; -1]` for the 2D unit-square counterexample. -/
def err2InputMat : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ :=
  fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else -1

/-- Four affine CBFs defining the unit square `[0, 1] × [0, 1]`. -/
def err2Barrier : Fin 4 → (Fin 2 → ℝ) → ℝ :=
  ![fun x ↦ x 0, fun x ↦ x 1, fun x ↦ 1 - x 0, fun x ↦ 1 - x 1]

/-- Compact convex scalar input constraint set `[-2, 2]` in `Fin 1 → ℝ`. -/
def err2InputSet : Set (Fin 1 → ℝ) :=
  {u | u 0 ∈ Icc (-2) 2}

/-- Open neighborhood `(-1/2, 3/2) × (-1/2, 3/2)` containing `safeSet err2Barrier`. -/
def err2Domain : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Ioo (-1 / 2) (3 / 2) ∧ x 1 ∈ Ioo (-1 / 2) (3 / 2)}

/-- `safeSet err2Barrier` is the unit square `[0, 1] × [0, 1]`. -/
theorem safeSet_err2Barrier_eq :
    safeSet err2Barrier = {x | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1} := by
  ext x
  simp only [mem_safeSet_iff, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, err2Barrier, IsEmpty.forall_iff, and_true, mem_ofPred_eq, mem_Icc,
    sub_nonneg]
  tauto

private lemma safeSet_err2Barrier_eq_pi :
    safeSet err2Barrier = univ.pi (fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := by
  ext x
  rw [safeSet_err2Barrier_eq, mem_univ_pi]
  simp only [mem_ofPred_eq, Fin.forall_fin_two]

/-- `safeSet err2Barrier` is compact. -/
theorem isCompact_safeSet_err2Barrier : IsCompact (safeSet err2Barrier) := by
  rw [safeSet_err2Barrier_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `safeSet err2Barrier` is nonempty (it contains `0`). -/
theorem nonempty_safeSet_err2Barrier : (safeSet err2Barrier).Nonempty :=
  ⟨0, by simp [safeSet_err2Barrier_eq]⟩

private lemma err2InputSet_eq_pi :
    err2InputSet = univ.pi (fun _ : Fin 1 ↦ Icc (-2 : ℝ) 2) := by
  ext u
  simp only [err2InputSet, mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_one]

/-- `err2InputSet` is convex. -/
theorem convex_err2InputSet : Convex ℝ err2InputSet := by
  rw [err2InputSet_eq_pi]
  exact convex_pi fun _ _ ↦ convex_Icc _ _

/-- `err2InputSet` is compact. -/
theorem isCompact_err2InputSet : IsCompact err2InputSet := by
  rw [err2InputSet_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `err2InputSet` is nonempty. -/
theorem nonempty_err2InputSet : err2InputSet.Nonempty :=
  ⟨0, by simp [err2InputSet]⟩

private lemma fderiv_coord0 (x : Fin 2 → ℝ) :
    fderiv ℝ (fun y : Fin 2 → ℝ ↦ y 0) x =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.fderiv

private lemma fderiv_coord1 (x : Fin 2 → ℝ) :
    fderiv ℝ (fun y : Fin 2 → ℝ ↦ y 1) x =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.fderiv

private lemma fderiv_one_sub_coord0 (x : Fin 2 → ℝ) :
    fderiv ℝ (fun y : Fin 2 → ℝ ↦ 1 - y 0) x =
      -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.const_sub 1).fderiv

private lemma fderiv_one_sub_coord1 (x : Fin 2 → ℝ) :
    fderiv ℝ (fun y : Fin 2 → ℝ ↦ 1 - y 1) x =
      -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.const_sub 1).fderiv

private lemma err2_lie_vals (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    (lieDerivF err2Drift (err2Barrier 0) x + (lieDerivG err2InputMat (err2Barrier 0) x) ⬝ᵥ u =
      u 0 - 1) ∧
    (lieDerivF err2Drift (err2Barrier 1) x + (lieDerivG err2InputMat (err2Barrier 1) x) ⬝ᵥ u =
      -u 0 - 1) ∧
    (lieDerivF err2Drift (err2Barrier 2) x + (lieDerivG err2InputMat (err2Barrier 2) x) ⬝ᵥ u =
      1 - u 0) ∧
    (lieDerivF err2Drift (err2Barrier 3) x + (lieDerivG err2InputMat (err2Barrier 3) x) ⬝ᵥ u =
      1 + u 0) := by
  have hb0 : err2Barrier 0 = fun y ↦ y 0 := rfl
  have hb1 : err2Barrier 1 = fun y ↦ y 1 := rfl
  have hb2 : err2Barrier 2 = fun y ↦ 1 - y 0 := rfl
  have hb3 : err2Barrier 3 = fun y ↦ 1 - y 1 := rfl
  rw [hb0, hb1, hb2, hb3]
  simp only [lieDerivF_apply, lieDerivG_apply, dotProduct, Fin.sum_univ_one,
    fderiv_coord0, fderiv_coord1, fderiv_one_sub_coord0, fderiv_one_sub_coord1,
    neg_apply, ContinuousLinearMap.proj_apply, err2Drift, err2InputMat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.succ_ne_self]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Under the literal quantifier order `∀ x ∈ D, ∀ i, ∃ u ∈ U, ... ≥ η` of eq. (5), the four
barriers are literally robustly compatible with robustness level `η = 1 / 2`. -/
theorem err2_areLiterallyRobustlyCompatibleCBFs :
    AreLiterallyRobustlyCompatibleCBFs err2Drift err2InputMat err2Barrier err2InputSet (1 / 2) := by
  refine ⟨by norm_num, err2Domain, fun _ ↦ id, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_Ioo.preimage (continuous_apply 0)).inter
      (isOpen_Ioo.preimage (continuous_apply 1))
  · intro x hx
    rw [safeSet_err2Barrier_eq] at hx
    exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
      ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
  · intro _
    exact ⟨isExtendedClassK_id, LipschitzWith.id.locallyLipschitz.locallyLipschitzOn⟩
  · intro x hx i
    have hx0 : -1 / 2 < x 0 ∧ x 0 < 3 / 2 := hx.1
    have hx1 : -1 / 2 < x 1 ∧ x 1 < 3 / 2 := hx.2
    have hplus : (![2] : Fin 1 → ℝ) ∈ err2InputSet := by simp [err2InputSet]
    have hminus : (![-2] : Fin 1 → ℝ) ∈ err2InputSet := by simp [err2InputSet]
    have hp0 : (![2] : Fin 1 → ℝ) 0 = 2 := rfl
    have hm0 : (![-2] : Fin 1 → ℝ) 0 = -2 := rfl
    fin_cases i
    · refine ⟨![2], hplus, ?_⟩
      change 1 / 2 ≤ lieDerivF err2Drift (err2Barrier 0) x +
        (lieDerivG err2InputMat (err2Barrier 0) x) ⬝ᵥ ![2] + id (err2Barrier 0 x)
      have h0 := (err2_lie_vals x ![2]).1
      have hid : id (err2Barrier 0 x) = x 0 := rfl
      rw [h0, hid, hp0]
      linarith
    · refine ⟨![-2], hminus, ?_⟩
      change 1 / 2 ≤ lieDerivF err2Drift (err2Barrier 1) x +
        (lieDerivG err2InputMat (err2Barrier 1) x) ⬝ᵥ ![-2] + id (err2Barrier 1 x)
      have h1 := (err2_lie_vals x ![-2]).2.1
      have hid : id (err2Barrier 1 x) = x 1 := rfl
      rw [h1, hid, hm0]
      linarith
    · refine ⟨![-2], hminus, ?_⟩
      change 1 / 2 ≤ lieDerivF err2Drift (err2Barrier 2) x +
        (lieDerivG err2InputMat (err2Barrier 2) x) ⬝ᵥ ![-2] + id (err2Barrier 2 x)
      have h2 := (err2_lie_vals x ![-2]).2.2.1
      have hid : id (err2Barrier 2 x) = 1 - x 0 := rfl
      rw [h2, hid, hm0]
      linarith
    · refine ⟨![2], hplus, ?_⟩
      change 1 / 2 ≤ lieDerivF err2Drift (err2Barrier 3) x +
        (lieDerivG err2InputMat (err2Barrier 3) x) ⬝ᵥ ![2] + id (err2Barrier 3 x)
      have h3 := (err2_lie_vals x ![2]).2.2.2
      have hid : id (err2Barrier 3 x) = 1 - x 1 := rfl
      rw [h3, hid, hp0]
      linarith

/-- Under the literal quantifier order `∀ x ∈ D, ∀ i, ∃ u ∈ U, ... ≥ 0` of eq. (3), the four
barriers satisfy `AreLiterallyCompatibleCBFs`. -/
theorem err2_areLiterallyCompatibleCBFs :
    AreLiterallyCompatibleCBFs err2Drift err2InputMat err2Barrier err2InputSet := by
  rcases err2_areLiterallyRobustlyCompatibleCBFs with ⟨hη, D, α, hD, hsub, hα, hlit⟩
  exact ⟨D, α, hD, hsub, hα, fun x hx i ↦
    let ⟨u, hu, hineq⟩ := hlit x hx i
    ⟨u, hu, hη.le.trans hineq⟩⟩

/-- At the safe state `0 ∈ safeSet err2Barrier`, no single input `u ∈ err2InputSet` satisfies all
four CBF inequalities simultaneously for any comparison functions `α` vanishing at `0`. -/
theorem err2_cbfAdmissibleSet_zero_eq_empty {α : Fin 4 → ℝ → ℝ} (hα0 : ∀ i, α i 0 = 0) :
    cbfAdmissibleSet err2Drift err2InputMat err2Barrier α err2InputSet 0 = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_cbfAdmissibleSet_iff] at hu
  have h0 := hu.2 0
  have h1 := hu.2 1
  have hlie0 := (err2_lie_vals 0 u).1
  have hlie1 := (err2_lie_vals 0 u).2.1
  have hb0 : err2Barrier 0 0 = 0 := rfl
  have hb1 : err2Barrier 1 0 = 0 := rfl
  rw [hb0, hα0 0] at h0
  rw [hb1, hα0 1] at h1
  linarith

/-- Simultaneous CBF compatibility (`AreCompatibleCBFs`) fails for `err2Barrier`. -/
theorem err2_not_areCompatibleCBFs :
    ¬ AreCompatibleCBFs err2Drift err2InputMat err2Barrier err2InputSet := by
  rintro ⟨α, hα, D, _, hsub, hK⟩
  have h0_mem : (0 : Fin 2 → ℝ) ∈ D := hsub (by simp [safeSet_err2Barrier_eq])
  obtain ⟨u, hu⟩ := hK 0 h0_mem
  rw [err2_cbfAdmissibleSet_zero_eq_empty fun i ↦ (hα i).1.map_zero] at hu
  exact hu

/-- Simultaneous robust CBF compatibility (`AreRobustlyCompatibleCBFs`) fails for `err2Barrier`
at every robustness level `η > 0`. -/
theorem err2_not_areRobustlyCompatibleCBFs {η : ℝ} (_hη : 0 < η) :
    ¬ AreRobustlyCompatibleCBFs err2Drift err2InputMat err2Barrier err2InputSet η :=
  fun hrob ↦ err2_not_areCompatibleCBFs hrob.to_areCompatibleCBFs

end Erratum2

/-! ## 3. Erratum 3: Non-Compact Set-Difference `B(x, r) \ B(x, ρ)` in Algorithm 2 Line 12 -/

section Erratum3

/-- Zero drift field on `Fin 1 → ℝ`. -/
def err3Drift : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
  fun _ ↦ 0

/-- Identity input matrix on `Fin 1 → ℝ`. -/
def err3InputMat : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ 1

/-- Smooth barrier `h(x) = -x₀²` whose safe set is the singleton `{0}`. -/
def err3Barrier : Fin 1 → (Fin 1 → ℝ) → ℝ :=
  fun _ x ↦ -(x 0 ^ 2)

/-- Linear extended class `𝒦` function `α(v) = v`. -/
def err3Alpha : Fin 1 → ℝ → ℝ :=
  fun _ v ↦ v

/-- Compact convex singleton input set `{0}` in `Fin 1 → ℝ`. -/
def err3InputSet : Set (Fin 1 → ℝ) :=
  {0}

/-- Safe set of `err3Barrier`. -/
def err3SafeSet : Set (Fin 1 → ℝ) :=
  safeSet err3Barrier

/-- Center `![1 / 2]` produced in round 1 by the literal set difference `B(0, 1) \ B(0, 0)`. -/
noncomputable def err3Outlier : Fin 1 → ℝ :=
  ![1 / 2]

/-- `err3SafeSet` is the singleton `{0}`. -/
theorem err3SafeSet_eq_singleton : err3SafeSet = {0} := by
  ext x
  simp only [err3SafeSet, mem_safeSet_iff, err3Barrier, Left.nonneg_neg_iff, sq_nonpos_iff,
    mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h i ↦ by simp [h]⟩
  ext i
  fin_cases i
  exact h 0

/-- `err3SafeSet` is compact. -/
theorem isCompact_err3SafeSet : IsCompact err3SafeSet := by
  rw [err3SafeSet_eq_singleton]
  exact isCompact_singleton

/-- `err3SafeSet` is nonempty. -/
theorem nonempty_err3SafeSet : err3SafeSet.Nonempty := by
  rw [err3SafeSet_eq_singleton]
  exact singleton_nonempty 0

private lemma coordMin_err3SafeSet : coordMin err3SafeSet 0 = 0 := by
  rw [coordMin_eq_sInf nonempty_err3SafeSet 0, err3SafeSet_eq_singleton, image_singleton]
  exact csInf_singleton 0

private lemma coordMax_err3SafeSet : coordMax err3SafeSet 0 = 0 := by
  rw [coordMax_eq_sSup nonempty_err3SafeSet 0, err3SafeSet_eq_singleton, image_singleton]
  exact csSup_singleton 0

private lemma boundingCenter_err3SafeSet : boundingCenter err3SafeSet = 0 := by
  ext i
  fin_cases i
  simp [boundingCenter_apply, coordMin_err3SafeSet, coordMax_err3SafeSet]

/-- Every point of `checkingKernel err3SafeSet 1 (1 / 2)` satisfies `|x 0| ≤ 1 / 4`. -/
theorem checkingKernel_err3_subset :
    checkingKernel err3SafeSet 1 (1 / 2) ⊆ {x | |x 0| ≤ 1 / 4} := by
  intro x hx
  have hthick : x ∈ checkingThickBox err3SafeSet 1 (1 / 2) := hx.2
  rw [checkingThickBox_eq_boundBox nonempty_err3SafeSet] at hthick
  have h0 := hthick 0
  rw [coordMin_err3SafeSet, coordMax_err3SafeSet] at h0
  rw [mem_Icc] at h0
  rw [mem_ofPred_eq, abs_le]
  exact ⟨by linarith [h0.1], by linarith [h0.2]⟩

/-- `err3Outlier = ![1 / 2]` lies outside `checkingKernel err3SafeSet 1 (1 / 2)`. -/
theorem err3Outlier_notMem_checkingKernel :
    err3Outlier ∉ checkingKernel err3SafeSet 1 (1 / 2) := by
  intro hmem
  have habs := checkingKernel_err3_subset hmem
  have h0 : err3Outlier 0 = 1 / 2 := rfl
  rw [mem_ofPred_eq, h0, abs_of_pos (by norm_num)] at habs
  linarith

private lemma zero_mem_gridPoints_err3SafeSet :
    (0 : Fin 1 → ℝ) ∈ gridPoints err3SafeSet 1 := by
  refine mem_gridPoints_iff.mpr ⟨mem_candLattice_iff.mpr ⟨nonempty_err3SafeSet, ?_, ?_⟩, ?_⟩
  · rw [boundingCenter_err3SafeSet]
    exact self_mem_latticePoints 0 1
  · rw [mem_boundBox_iff, Fin.forall_fin_one, coordMin_err3SafeSet, coordMax_err3SafeSet]
    simp
  · refine ⟨0, self_mem_nCube 0 zero_le_one, ?_⟩
    rw [err3SafeSet_eq_singleton]
    rfl

private lemma compatMargin_err3_zero :
    compatMargin err3Drift err3InputMat err3Barrier err3Alpha err3InputSet 0 = 0 := by
  have himg :
      (cbfPointwiseMargin err3Drift err3InputMat err3Barrier err3Alpha 0) '' err3InputSet =
        {0} := by
    ext t
    simp only [err3InputSet, image_singleton, mem_singleton_iff, cbfPointwiseMargin_def,
      Finset.univ_unique, Fin.default_eq_zero, Finset.inf'_singleton, Pi.add_apply,
      Matrix.mulVec_zero, Pi.zero_apply, zero_add, cbfVector_apply, lieDerivF_apply, err3Drift,
      map_zero, err3Alpha, err3Barrier, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero]
  rw [compatMargin_def, himg]
  exact csSup_singleton 0

/-- Literal Algorithm 2 Line 12 refinement produces `err3Outlier = ![1 / 2]` in round `1`,
drifting outside `checkingKernel err3SafeSet 1 (1 / 2)`. -/
theorem err3Outlier_mem_literalActiveCenters_one :
    err3Outlier ∈ literalActiveCenters err3Drift err3InputMat err3Barrier err3Alpha
      err3InputSet err3SafeSet 1 (1 / 2) 0 2 1 := by
  rw [literalActiveCenters_succ]
  let S_lit : Set (Fin 1 → ℝ) :=
    nCube (0 : Fin 1 → ℝ) ((1 / 2 : ℝ) ^ 0 * 1) \
      nCube (0 : Fin 1 → ℝ) (expandRadiusReal 0 2
        (compatMargin err3Drift err3InputMat err3Barrier err3Alpha err3InputSet 0)
        ‖optimalInput err3Drift err3InputMat err3Barrier err3Alpha err3InputSet 0‖)
  have hrad0 :
      expandRadius 0 2
        (compatMargin err3Drift err3InputMat err3Barrier err3Alpha err3InputSet 0)
        ‖optimalInput err3Drift err3InputMat err3Barrier err3Alpha err3InputSet 0‖ = (0 : ℝ) := by
    rw [compatMargin_err3_zero, expandRadius_def]
    split_ifs with h0 hpos
    · linarith
    · linarith
    · simp
  have hradReal0 :
      expandRadiusReal 0 2
        (compatMargin err3Drift err3InputMat err3Barrier err3Alpha err3InputSet 0)
        ‖optimalInput err3Drift err3InputMat err3Barrier err3Alpha err3InputSet 0‖ = 0 := by
    rw [compatMargin_err3_zero, expandRadiusReal_def]
    split_ifs <;> ring
  have hfilt : (0 : Fin 1 → ℝ) ∈
      {x ∈ literalActiveCenters err3Drift err3InputMat err3Barrier err3Alpha
          err3InputSet err3SafeSet 1 (1 / 2) 0 2 0 |
        0 ≤ compatMargin err3Drift err3InputMat err3Barrier err3Alpha err3InputSet x ∧
        ¬ (((1 / 2 : ℝ) ^ 0 * 1 : ℝ) : WithTop ℝ) ≤
          expandRadius 0 2
            (compatMargin err3Drift err3InputMat err3Barrier err3Alpha err3InputSet x)
            ‖optimalInput err3Drift err3InputMat err3Barrier err3Alpha err3InputSet x‖} := by
    refine ⟨zero_mem_gridPoints_err3SafeSet, ?_, ?_⟩
    · rw [compatMargin_err3_zero]
    · rw [hrad0]
      norm_num
  refine mem_biUnion hfilt ?_
  have hSlit_eq : S_lit = nCube (0 : Fin 1 → ℝ) 1 \ nCube (0 : Fin 1 → ℝ) 0 := by
    dsimp [S_lit]
    rw [hradReal0, pow_zero, one_mul]
  have hout_Slit : err3Outlier ∈ S_lit := by
    rw [hSlit_eq]
    refine ⟨?_, ?_⟩
    · rw [mem_nCube_iff_abs_sub_le zero_le_one, Fin.forall_fin_one]
      have h0 : err3Outlier 0 = 1 / 2 := rfl
      simp [h0]
    · rw [mem_nCube_iff_abs_sub_le le_rfl, Fin.forall_fin_one]
      intro h0
      have hout0 : err3Outlier 0 = 1 / 2 := rfl
      simp [hout0] at h0
      linarith
  have hSlit_ne : S_lit.Nonempty := ⟨err3Outlier, hout_Slit⟩
  have hSlit_min : coordMin S_lit 0 = -1 / 2 := by
    rw [coordMin_eq_sInf hSlit_ne 0]
    refine le_antisymm ?_ ?_
    · have hneg_mem : (![-1 / 2] : Fin 1 → ℝ) ∈ S_lit := by
        rw [hSlit_eq]
        refine ⟨?_, ?_⟩
        · rw [mem_nCube_iff_abs_sub_le zero_le_one, Fin.forall_fin_one]
          simp only [Matrix.cons_val_zero, Pi.zero_apply, sub_zero, abs_le]
          constructor <;> norm_num
        · rw [mem_nCube_iff_abs_sub_le le_rfl, Fin.forall_fin_one]
          intro h0
          simp only [Matrix.cons_val_zero, Pi.zero_apply, sub_zero, zero_div, abs_le] at h0
          linarith [h0.1]
      have hbdd : BddBelow ((fun y : Fin 1 → ℝ ↦ y 0) '' S_lit) := by
        refine ⟨-1 / 2, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [hSlit_eq] at hy
        have h0 := (mem_nCube_iff_abs_sub_le zero_le_one).mp hy.1 0
        simp only [Pi.zero_apply, sub_zero, abs_le] at h0
        linarith [h0.1]
      exact csInf_le hbdd ⟨![-1 / 2], hneg_mem, rfl⟩
    · refine le_csInf (hSlit_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [hSlit_eq] at hy
      have h0 := (mem_nCube_iff_abs_sub_le zero_le_one).mp hy.1 0
      simp only [Pi.zero_apply, sub_zero, abs_le] at h0
      linarith [h0.1]
  have hSlit_max : coordMax S_lit 0 = 1 / 2 := by
    rw [coordMax_eq_sSup hSlit_ne 0]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hSlit_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [hSlit_eq] at hy
      have h0 := (mem_nCube_iff_abs_sub_le zero_le_one).mp hy.1 0
      simp only [Pi.zero_apply, sub_zero, abs_le] at h0
      linarith [h0.2]
    · have hbdd : BddAbove ((fun y : Fin 1 → ℝ ↦ y 0) '' S_lit) := by
        refine ⟨1 / 2, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [hSlit_eq] at hy
        have h0 := (mem_nCube_iff_abs_sub_le zero_le_one).mp hy.1 0
        simp only [Pi.zero_apply, sub_zero, abs_le] at h0
        linarith [h0.2]
      exact le_csSup hbdd ⟨err3Outlier, hout_Slit, rfl⟩
  have hSlit_center : boundingCenter S_lit = 0 := by
    ext i
    fin_cases i
    change (coordMin S_lit 0 + coordMax S_lit 0) / 2 = 0
    rw [hSlit_min, hSlit_max]
    norm_num
  have hr1 : ((1 / 2 : ℝ) ^ (0 + 1) * 1 : ℝ) = 1 / 2 := by norm_num
  rw [hr1]
  refine mem_gridPoints_iff.mpr ⟨mem_candLattice_iff.mpr ⟨hSlit_ne, ?_, ?_⟩, ?_⟩
  · rw [hSlit_center, mem_latticePoints_iff]
    refine ⟨fun _ ↦ 1, fun i ↦ ?_⟩
    fin_cases i
    have hout0 : err3Outlier 0 = 1 / 2 := rfl
    simp [hout0]
  · rw [mem_boundBox_iff, Fin.forall_fin_one, hSlit_min, hSlit_max]
    have hout0 : err3Outlier 0 = 1 / 2 := rfl
    simp only [hout0, mem_Icc]
    constructor <;> norm_num
  · exact ⟨err3Outlier, self_mem_nCube err3Outlier (by norm_num), hout_Slit⟩

end Erratum3

/-! ## 4. Erratum 4: Zero-Denominator Singularity in Eq. (11) & Gradient Bound in Example 2 -/

section Erratum4

/-! ### 4(a). Zero-denominator singularity in Eq. (11) -/

private lemma eq11_literal_zero_of_zero_lipschitz (c uNorm : ℝ) :
    2 * c / ((0 : ℝ) * uNorm + 0) = 0 := by
  simp

/-- `expandRadiusReal 0 0 c uNorm` evaluates to `0` for every `c` and `uNorm`. -/
theorem expandRadiusReal_zero_lipschitz (c uNorm : ℝ) :
    expandRadiusReal 0 0 c uNorm = 0 := by
  rw [expandRadiusReal_def]
  simp

/-- In `WithTop ℝ`, `expandRadius 0 0 c uNorm = ⊤` whenever `0 < c`, covering all of `S`. -/
theorem expandRadius_zero_lipschitz {c : ℝ} (hc : 0 < c) (uNorm : ℝ) :
    expandRadius 0 0 c uNorm = ⊤ := by
  rw [expandRadius_def]
  simp [hc]

/-- Constant drift field `f(x) = 1` realizing `LA = 0, Lb = 0` with strictly positive margin. -/
def err4Drift : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
  fun _ ↦ 1

/-- Constant input matrix `g(x) = 0` realizing `LA = 0, Lb = 0`. -/
def err4InputMat : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ 0

/-- Affine barrier `h(x) = x₀` on `Fin 1 → ℝ`. -/
def err4Barrier : Fin 1 → (Fin 1 → ℝ) → ℝ :=
  fun _ x ↦ x 0

/-- Zero comparison function `α(v) = 0` giving constant `b(x) = 1`. -/
def err4Alpha : Fin 1 → ℝ → ℝ :=
  fun _ _ ↦ 0

/-- Singleton input set `{0}` in `Fin 1 → ℝ`. -/
def err4InputSet : Set (Fin 1 → ℝ) :=
  {0}

/-- The constant-`A(x)`, constant-`b(x)` system has Lipschitz constants `LA = 0` and `Lb = 0` on
every set `S`, while `compatMargin = 1 > 0` and `expandRadius = ⊤`. -/
theorem err4_constant_system_zero_lipschitz (S : Set (Fin 1 → ℝ)) :
    HasCbfLipschitzBoundsOn err4Drift err4InputMat err4Barrier err4Alpha S 0 0 ∧
      compatMargin err4Drift err4InputMat err4Barrier err4Alpha err4InputSet 0 = 1 ∧
      2 * compatMargin err4Drift err4InputMat err4Barrier err4Alpha err4InputSet 0 /
        (0 * ‖optimalInput err4Drift err4InputMat err4Barrier err4Alpha err4InputSet 0‖ + 0) =
        0 ∧
      expandRadius 0 0
        (compatMargin err4Drift err4InputMat err4Barrier err4Alpha err4InputSet 0)
        ‖optimalInput err4Drift err4InputMat err4Barrier err4Alpha err4InputSet 0‖ = ⊤ := by
  have hA_eq : ∀ x, cbfMatrix err4InputMat err4Barrier x = 0 := fun x ↦ by
    ext i j
    have hz : (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := rfl
    simp [cbfMatrix_apply, lieDerivG_apply, err4InputMat, hz]
  have hb_eq : ∀ x, cbfVector err4Drift err4Barrier err4Alpha x = fun _ ↦ 1 := fun x ↦ by
    ext i
    have hfderiv : fderiv ℝ (err4Barrier i) x = ContinuousLinearMap.proj (0 : Fin 1) :=
      (hasFDerivAt_apply (0 : Fin 1) x).fderiv
    simp [cbfVector_apply, lieDerivF_apply, hfderiv, err4Drift, err4Alpha]
  have hlip : HasCbfLipschitzBoundsOn err4Drift err4InputMat err4Barrier err4Alpha S 0 0 := by
    refine ⟨le_rfl, le_rfl, fun x _ x' _ ↦ ?_, fun x _ x' _ ↦ ?_⟩
    · rw [hA_eq x, hA_eq x', sub_self]
      simp [matrixLinftyNorm_def]
    · rw [hb_eq x, hb_eq x', sub_self, norm_zero, zero_mul]
  have hmargin : compatMargin err4Drift err4InputMat err4Barrier err4Alpha err4InputSet 0 = 1 := by
    have himg :
        (cbfPointwiseMargin err4Drift err4InputMat err4Barrier err4Alpha 0) '' err4InputSet =
          {1} := by
      ext t
      simp [err4InputSet, cbfPointwiseMargin_def, hA_eq, hb_eq]
    rw [compatMargin_def, himg]
    exact csSup_singleton 1
  refine ⟨hlip, hmargin, ?_, ?_⟩
  · rw [hmargin]
    exact eq11_literal_zero_of_zero_lipschitz 1 _
  · rw [hmargin]
    exact expandRadius_zero_lipschitz zero_lt_one _

/-! ### 4(b). Gradient bound `L_{b,∞} = 13` in Example 2 (`main.tex` line 642) -/

/-- Drift vector field `f(x) = (x₁ + x₂, -x₁² / 2)` in Example 2 (`main.tex` eq. (16)). -/
noncomputable def ex2Drift : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun x ↦ ![x 0 + x 1, -(x 0 ^ 2) / 2]

/-- Identity input matrix `g(x) = I₂` in Example 2. -/
def ex2InputMat : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ 1

/-- Positive-definite matrix `Q = [0.5, 0.1; 0.1, 0.3]` in Example 2. -/
noncomputable def ex2Q : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then 1 / 2 else 3 / 10) else 1 / 10

/-- Ellipsoidal barrier functions `h₁(x) = xᵀ Q x - 1` and `h₂(x) = 2 - xᵀ Q x` in Example 2. -/
noncomputable def ex2Barrier : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  ![fun x ↦ (x ⬝ᵥ (ex2Q *ᵥ x)) - 1, fun x ↦ 2 - (x ⬝ᵥ (ex2Q *ᵥ x))]

/-- Linear extended class `𝒦` functions `α₁(v) = v, α₂(v) = v` in Example 2. -/
def ex2Alpha : Fin 2 → ℝ → ℝ :=
  fun _ v ↦ v

/-- Bounding box `Bound(C) = [-2.2, 2.2] × [-2.8, 2.8]` reported in Example 2
(`main.tex` line 601). -/
def ex2BoundBox : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Icc (-11 / 5) (11 / 5) ∧ x 1 ∈ Icc (-14 / 5) (14 / 5)}

/-- Expanded polynomial form of the first component `b₁(x) = L_f h₁(x) + h₁(x)` in Example 2:
`1.5 x₁² + 1.4 x₁ x₂ + 0.5 x₂² - 0.1 x₁³ - 0.3 x₁² x₂ - 1`. -/
noncomputable def ex2B1 (x : Fin 2 → ℝ) : ℝ :=
  3 / 2 * x 0 ^ 2 + 7 / 5 * x 0 * x 1 + 1 / 2 * x 1 ^ 2 -
    1 / 10 * x 0 ^ 3 - 3 / 10 * x 0 ^ 2 * x 1 - 1

/-- Corner point `v = (-2.2, -2.8)` of `ex2BoundBox`. -/
noncomputable def ex2SamplePoint : Fin 2 → ℝ :=
  ![-11 / 5, -14 / 5]

/-- `ex2SamplePoint = (-2.2, -2.8)` lies in `ex2BoundBox = [-2.2, 2.2] × [-2.8, 2.8]`. -/
theorem ex2SamplePoint_mem_ex2BoundBox : ex2SamplePoint ∈ ex2BoundBox := by
  simp only [ex2BoundBox, ex2SamplePoint, mem_ofPred_eq, mem_Icc, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor <;> constructor <;> norm_num

private lemma ex2QuadForm_eq (x : Fin 2 → ℝ) :
    x ⬝ᵥ (ex2Q *ᵥ x) = 1 / 2 * x 0 ^ 2 + 1 / 5 * x 0 * x 1 + 3 / 10 * x 1 ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ex2Q]
  ring

private lemma hasFDerivAt_ex2QuadForm (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y ⬝ᵥ (ex2Q *ᵥ y))
      ((x 0 + 1 / 5 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (1 / 5 * x 0 + 3 / 5 * x 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
  have hx0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hx1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hsq0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2)
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x := by
    simpa [Nat.cast_ofNat] using hx0.pow 2
  have hsq1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
      ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
    simpa [Nat.cast_ofNat] using hx1.pow 2
  have hprod : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 * y 1)
      (x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
        x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
    hx0.mul hx1
  have heq : (fun y : Fin 2 → ℝ ↦ y ⬝ᵥ (ex2Q *ᵥ y)) =
      fun y : Fin 2 → ℝ ↦ 1 / 2 * y 0 ^ 2 + 1 / 5 * (y 0 * y 1) + 3 / 10 * y 1 ^ 2 := by
    ext y
    rw [ex2QuadForm_eq]
    ring
  rw [heq]
  have h1 := hsq0.const_mul (1 / 2 : ℝ)
  have h2 := hprod.const_mul (1 / 5 : ℝ)
  have h3 := hsq1.const_mul (3 / 10 : ℝ)
  convert (h1.add h2).add h3 using 1
  ext v
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- `ex2B1 x` equals the first entry `cbfVector ex2Drift ex2Barrier ex2Alpha x 0` of `b(x)` in
Example 2. -/
theorem ex2B1_eq_cbfVector (x : Fin 2 → ℝ) :
    ex2B1 x = cbfVector ex2Drift ex2Barrier ex2Alpha x 0 := by
  have hb0 : ex2Barrier 0 = fun y ↦ (y ⬝ᵥ (ex2Q *ᵥ y)) - 1 := rfl
  have hfderiv : fderiv ℝ (ex2Barrier 0) x =
      (x 0 + 1 / 5 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (1 / 5 * x 0 + 3 / 5 * x 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
    rw [hb0]
    exact ((hasFDerivAt_ex2QuadForm x).sub_const 1).fderiv
  rw [cbfVector_apply, lieDerivF_apply, hfderiv, hb0]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, ex2Drift, Matrix.cons_val_zero,
    Matrix.cons_val_one, ex2Alpha, ex2QuadForm_eq, ex2B1]
  ring

private noncomputable def ex2B1GradCLM (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (3 * x 0 + 7 / 5 * x 1 - 3 / 10 * x 0 ^ 2 - 3 / 5 * x 0 * x 1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    (7 / 5 * x 0 + x 1 - 3 / 10 * x 0 ^ 2) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1

private lemma hasFDerivAt_ex2B1 (x : Fin 2 → ℝ) :
    HasFDerivAt ex2B1 (ex2B1GradCLM x) x := by
  have hx0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hx1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hsq0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2)
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x := by
    simpa [Nat.cast_ofNat] using hx0.pow 2
  have hcube0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 3)
      ((3 * x 0 ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x := by
    simpa [Nat.cast_ofNat] using hx0.pow 3
  have hsq1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
      ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x := by
    simpa [Nat.cast_ofNat] using hx1.pow 2
  have hx0x1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 * y 1)
      (x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
        x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
    hx0.mul hx1
  have hx0sqx1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 * y 1)
      ((x 0 ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
        (2 * x 0 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x := by
    have hmul := hsq0.mul hx1
    convert hmul using 1
    ext v
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have heq : ex2B1 = fun y : Fin 2 → ℝ ↦
      3 / 2 * y 0 ^ 2 + 7 / 5 * (y 0 * y 1) + 1 / 2 * y 1 ^ 2 -
        1 / 10 * y 0 ^ 3 - 3 / 10 * (y 0 ^ 2 * y 1) - 1 := by
    ext y
    dsimp [ex2B1]
    ring
  rw [heq]
  have h1 := hsq0.const_mul (3 / 2 : ℝ)
  have h2 := hx0x1.const_mul (7 / 5 : ℝ)
  have h3 := hsq1.const_mul (1 / 2 : ℝ)
  have h4 := hcube0.const_mul (1 / 10 : ℝ)
  have h5 := hx0sqx1.const_mul (3 / 10 : ℝ)
  have hcomb := ((((h1.add h2).add h3).sub h4).sub h5).sub_const 1
  convert hcomb using 1
  ext v
  simp only [ex2B1GradCLM, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- At `v = (-2.2, -2.8)`, the partial derivative `∂_{x₁} b₁(v)` equals `-15.668 = -3917 / 250`. -/
theorem ex2B1_partial_x0_at_sample :
    fderiv ℝ ex2B1 ex2SamplePoint (Pi.single 0 1) = -3917 / 250 := by
  rw [(hasFDerivAt_ex2B1 ex2SamplePoint).fderiv]
  dsimp only [ex2B1GradCLM, ex2SamplePoint]
  rw [add_apply, smul_apply, smul_apply]
  simp only [ContinuousLinearMap.proj_apply, Pi.single_eq_same, ne_eq, one_ne_zero,
    not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- At `v = (-2.2, -2.8) ∈ ex2BoundBox`, the operator norm `‖fderiv ℝ ex2B1 v‖` exceeds `13`. -/
theorem ex2B1_grad_norm_gt_13 :
    13 < ‖fderiv ℝ ex2B1 ex2SamplePoint‖ := by
  have he1 : ‖(Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)‖ = 1 := by
    rw [Pi.norm_def]
    simp [Fin.univ_succ]
  have hle : ‖fderiv ℝ ex2B1 ex2SamplePoint (Pi.single 0 1)‖ ≤ ‖fderiv ℝ ex2B1 ex2SamplePoint‖ := by
    simpa [he1] using (fderiv ℝ ex2B1 ex2SamplePoint).le_opNorm (Pi.single 0 1)
  rw [ex2B1_partial_x0_at_sample, Real.norm_eq_abs, abs_of_neg (by norm_num)] at hle
  linarith

/-- The uniform bound `‖∇b₁(v)‖_∞ ≤ 13` claimed in Example 2 (`main.tex` line 642) does not
hold across `[-2.2, 2.2] × [-2.8, 2.8]`. -/
theorem not_ex2B1_grad_bound_13 :
    ¬ ∀ v ∈ ex2BoundBox, ‖fderiv ℝ ex2B1 v‖ ≤ 13 :=
  fun h ↦ not_lt_of_ge (h ex2SamplePoint ex2SamplePoint_mem_ex2BoundBox) ex2B1_grad_norm_gt_13

end Erratum4

end Papers.arxiv_2209_02284
