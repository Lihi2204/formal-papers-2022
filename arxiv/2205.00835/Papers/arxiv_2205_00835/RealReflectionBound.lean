module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tohru Koma, "$\pi$ Flux Phase and
   Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields", arXiv:2205.00835
   (v1), https://arxiv.org/abs/2205.00835. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00835.RealReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Space Reflection Positivity Bound Eq. (5.57) and Eq. (5.52) Orientation Erratum

Completes Section 5 of Tohru Koma, *$\pi$ Flux Phase and Superconductivity for Lattice Fermions
Coupled to Classical Gauge Fields* (`arXiv:2205.00835v1`): reflected gauge fields $\tilde{A}^\pm$,
half-lattice reflection identities, crossing-bond decompositions, `\label{TrexpgraveHbound}` and
Eq. (5.57) for all $L \ge 1, d \ge 1, g \ge 0, \beta \ge 0$, and the Eq. (5.52) counterexample.
-/

public section

namespace Papers.arxiv_2205_00835

open scoped Matrix
open Complex

/-! ### Reflected classical gauge fields $\tilde{A}^-$ and $\tilde{A}^+$ -/

private theorem not_isLeftHalf_iff {L d : ℕ} [NeZero d] {u : Site L d} :
    ¬ IsLeftHalfSite L d u ↔ 0 < zmodCoord L (u 0) := by rw [isLeftHalfSite_iff, not_le]

private theorem isNearestNeighbor_reflectAxisZeroSite_iff {L d : ℕ} [NeZero d] (u v : Site L d) :
    IsNearestNeighbor (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v) ↔
      IsNearestNeighbor u v := by
  have hdir : ∀ a b : Site L d, IsNearestNeighbor a b →
      IsNearestNeighbor (reflectAxisZeroSite L d a) (reflectAxisZeroSite L d b) := fun a b h ↦ by
    rw [isNearestNeighbor_iff] at h ⊢
    rcases h with ⟨i, rfl | rfl⟩ <;> by_cases hi : i = 0
    · subst hi; exact ⟨0, Or.inr (reflectAxisZeroSite_add_unitVec_zero L d _).symm⟩
    · exact ⟨i, Or.inl (reflectAxisZeroSite_add_unitVec_of_pos L d _
        (Fin.pos_iff_ne_zero.mpr hi))⟩
    · subst hi; exact ⟨0, Or.inl (reflectAxisZeroSite_add_unitVec_zero L d _).symm⟩
    · exact ⟨i, Or.inr (reflectAxisZeroSite_add_unitVec_of_pos L d _
        (Fin.pos_iff_ne_zero.mpr hi))⟩
  exact ⟨fun h ↦ by simpa only [reflectAxisZeroSite_involutive] using hdir _ _ h, hdir u v⟩

private def halfSwapGaugeField (L d : ℕ) [NeZero d] (P Q : Site L d → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x, Q x ↔ ¬ P x)
    (tildeA : GaugeField L d) : GaugeField L d where
  toFun u v :=
    if P u ∧ P v then tildeA u v
    else if Q u ∧ Q v then tildeA (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v)
    else 0
  map_swap' u v := by
    by_cases hu : P u <;> by_cases hv : P v <;>
      simp only [hu, hv, and_self, and_false, false_and, ↓reduceIte, hPQ, not_true_eq_false,
        not_false_eq_true, neg_zero] <;> exact tildeA.map_swap _ _
private theorem halfSwapGaugeField_of_not_isNearestNeighbor {L d : ℕ} [NeZero d]
    (P Q : Site L d → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x, Q x ↔ ¬ P x)
    {tildeA : GaugeField L d} (hA : ∀ x y : Site L d, ¬ IsNearestNeighbor x y → tildeA x y = 0)
    {u v : Site L d} (h : ¬ IsNearestNeighbor u v) :
    halfSwapGaugeField L d P Q hPQ tildeA u v = 0 := by
  change (if P u ∧ P v then _ else if Q u ∧ Q v then _ else 0) = 0
  split_ifs <;>
    [exact hA u v h; exact hA _ _ (mt (isNearestNeighbor_reflectAxisZeroSite_iff u v).mp h); rfl]

/-- Left-half reflected gauge field $\tilde{A}^-$ keeping bonds in $\Lambda_-$, reflecting
bonds in $\Lambda_+$ across $\tilde{\Pi}$ with orientation preservation, and zeroing crossing
bonds (`main.tex` Equations (5.51)–(5.53), corrected for Equation (5.52)). -/
def reflectLeftGaugeField (L d : ℕ) [NeZero d] (tildeA : GaugeField L d) : GaugeField L d :=
  halfSwapGaugeField L d (IsLeftHalfSite L d) (fun x ↦ ¬ IsLeftHalfSite L d x) (fun _ ↦ Iff.rfl)
    tildeA
theorem reflectLeftGaugeField_def (L d : ℕ) [NeZero d] (tildeA : GaugeField L d) :
    (reflectLeftGaugeField L d tildeA : Site L d → Site L d → ℝ) = fun u v ↦
      if IsLeftHalfSite L d u ∧ IsLeftHalfSite L d v then tildeA u v
      else if ¬ IsLeftHalfSite L d u ∧ ¬ IsLeftHalfSite L d v then
        tildeA (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v) else 0 := by rfl
theorem reflectLeftGaugeField_apply (L d : ℕ) [NeZero d] (tildeA : GaugeField L d)
    (u v : Site L d) :
    reflectLeftGaugeField L d tildeA u v =
      if IsLeftHalfSite L d u ∧ IsLeftHalfSite L d v then tildeA u v
      else if ¬ IsLeftHalfSite L d u ∧ ¬ IsLeftHalfSite L d v then
        tildeA (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v) else 0 := by rfl
@[simp] theorem reflectLeftGaugeField_left (L d : ℕ) [NeZero d] (tildeA : GaugeField L d)
    {u v : Site L d} (hu : zmodCoord L (u 0) ≤ 0) (hv : zmodCoord L (v 0) ≤ 0) :
    reflectLeftGaugeField L d tildeA u v = tildeA u v := by
  simp [reflectLeftGaugeField_apply, hu, hv]
@[simp] theorem reflectLeftGaugeField_right (L d : ℕ) [NeZero d] (tildeA : GaugeField L d)
    {u v : Site L d} (hu : 0 < zmodCoord L (u 0)) (hv : 0 < zmodCoord L (v 0)) :
    reflectLeftGaugeField L d tildeA u v =
      tildeA (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v) := by
  simp [reflectLeftGaugeField_apply, hu.not_ge, hv.not_ge]
@[simp] theorem reflectLeftGaugeField_cross_left_right (L d : ℕ) [NeZero d]
    (tildeA : GaugeField L d) {u v : Site L d} (hu : zmodCoord L (u 0) ≤ 0)
    (hv : 0 < zmodCoord L (v 0)) : reflectLeftGaugeField L d tildeA u v = 0 := by
  simp [reflectLeftGaugeField_apply, hu, hv.not_ge]
@[simp] theorem reflectLeftGaugeField_cross_right_left (L d : ℕ) [NeZero d]
    (tildeA : GaugeField L d) {u v : Site L d} (hu : 0 < zmodCoord L (u 0))
    (hv : zmodCoord L (v 0) ≤ 0) : reflectLeftGaugeField L d tildeA u v = 0 := by
  simp [reflectLeftGaugeField_apply, hu.not_ge, hv]
theorem reflectLeftGaugeField_right_add_unitVec_zero (L d : ℕ) [NeZero d]
    (tildeA : GaugeField L d) {y : Site L d} (hy : ¬ IsLeftHalfSite L d y)
    (hy1 : ¬ IsLeftHalfSite L d (y + unitVec L d 0)) :
    reflectLeftGaugeField L d tildeA y (y + unitVec L d 0) =
      -tildeA (reflectAxisZeroSite L d (y + unitVec L d 0)) (reflectAxisZeroSite L d y) := by
  rw [reflectLeftGaugeField_right L d tildeA (not_isLeftHalf_iff.mp hy)
    (not_isLeftHalf_iff.mp hy1), tildeA.map_swap]
theorem reflectLeftGaugeField_of_not_isNearestNeighbor {L d : ℕ} [NeZero d]
    {tildeA : GaugeField L d} (hA : ∀ x y : Site L d, ¬ IsNearestNeighbor x y → tildeA x y = 0)
    {u v : Site L d} (h : ¬ IsNearestNeighbor u v) :
    reflectLeftGaugeField L d tildeA u v = 0 :=
  halfSwapGaugeField_of_not_isNearestNeighbor _ _ _ hA h
@[simp] theorem reflectLeftGaugeField_zero (L d : ℕ) [NeZero d] :
    reflectLeftGaugeField L d (0 : GaugeField L d) = 0 := by
  ext u v; rw [reflectLeftGaugeField_apply]; split_ifs <;> simp

/-- Right-half reflected gauge field $\tilde{A}^+$ keeping bonds in $\Lambda_+$, reflecting bonds
in $\Lambda_-$ across $\tilde{\Pi}$ with orientation preservation, and zeroing crossing bonds
(`main.tex` Equation (5.55)). -/
def reflectRightGaugeField (L d : ℕ) [NeZero d] (tildeA : GaugeField L d) : GaugeField L d :=
  halfSwapGaugeField L d (fun x ↦ ¬ IsLeftHalfSite L d x) (IsLeftHalfSite L d)
    (fun _ ↦ not_not.symm) tildeA
theorem reflectRightGaugeField_def (L d : ℕ) [NeZero d] (tildeA : GaugeField L d) :
    (reflectRightGaugeField L d tildeA : Site L d → Site L d → ℝ) = fun u v ↦
      if ¬ IsLeftHalfSite L d u ∧ ¬ IsLeftHalfSite L d v then tildeA u v
      else if IsLeftHalfSite L d u ∧ IsLeftHalfSite L d v then
        tildeA (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v) else 0 := by rfl
theorem reflectRightGaugeField_apply (L d : ℕ) [NeZero d] (tildeA : GaugeField L d)
    (u v : Site L d) :
    reflectRightGaugeField L d tildeA u v =
      if ¬ IsLeftHalfSite L d u ∧ ¬ IsLeftHalfSite L d v then tildeA u v
      else if IsLeftHalfSite L d u ∧ IsLeftHalfSite L d v then
        tildeA (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v) else 0 := by rfl
@[simp] theorem reflectRightGaugeField_right (L d : ℕ) [NeZero d] (tildeA : GaugeField L d)
    {u v : Site L d} (hu : 0 < zmodCoord L (u 0)) (hv : 0 < zmodCoord L (v 0)) :
    reflectRightGaugeField L d tildeA u v = tildeA u v := by
  simp [reflectRightGaugeField_apply, hu.not_ge, hv.not_ge]
@[simp] theorem reflectRightGaugeField_left (L d : ℕ) [NeZero d] (tildeA : GaugeField L d)
    {u v : Site L d} (hu : zmodCoord L (u 0) ≤ 0) (hv : zmodCoord L (v 0) ≤ 0) :
    reflectRightGaugeField L d tildeA u v =
      tildeA (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v) := by
  simp [reflectRightGaugeField_apply, hu, hv]
@[simp] theorem reflectRightGaugeField_cross_left_right (L d : ℕ) [NeZero d]
    (tildeA : GaugeField L d) {u v : Site L d} (hu : zmodCoord L (u 0) ≤ 0)
    (hv : 0 < zmodCoord L (v 0)) : reflectRightGaugeField L d tildeA u v = 0 := by
  simp [reflectRightGaugeField_apply, hu, hv.not_ge]
@[simp] theorem reflectRightGaugeField_cross_right_left (L d : ℕ) [NeZero d]
    (tildeA : GaugeField L d) {u v : Site L d} (hu : 0 < zmodCoord L (u 0))
    (hv : zmodCoord L (v 0) ≤ 0) : reflectRightGaugeField L d tildeA u v = 0 := by
  simp [reflectRightGaugeField_apply, hu.not_ge, hv]
theorem reflectRightGaugeField_of_not_isNearestNeighbor {L d : ℕ} [NeZero d]
    {tildeA : GaugeField L d} (hA : ∀ x y : Site L d, ¬ IsNearestNeighbor x y → tildeA x y = 0)
    {u v : Site L d} (h : ¬ IsNearestNeighbor u v) :
    reflectRightGaugeField L d tildeA u v = 0 :=
  halfSwapGaugeField_of_not_isNearestNeighbor _ _ _ hA h
@[simp] theorem reflectRightGaugeField_zero (L d : ℕ) [NeZero d] :
    reflectRightGaugeField L d (0 : GaugeField L d) = 0 := by
  ext u v; rw [reflectRightGaugeField_apply]; split_ifs <;> simp

/-! ### Action of $\vartheta$ on pairing operators and half-lattice Hamiltonians -/

@[simp] theorem realReflection_cooperPairOp (L d : ℕ) [NeZero L] [NeZero d] (x : Site L d) :
    realReflection L d (cooperPairOp L d x) = cooperPairOp L d (reflectAxisZeroSite L d x) := by
  rw [cooperPairOp_def, realReflection_mul, realReflection_annihilateOp,
    realReflection_annihilateOp, ← cooperPairOp_def]
@[simp] theorem realReflection_majoranaPairOp1 (L d : ℕ) [NeZero L] [NeZero d] (x : Site L d) :
    realReflection L d (majoranaPairOp1 L d x) =
      majoranaPairOp1 L d (reflectAxisZeroSite L d x) := by
  rw [majoranaPairOp1_def, realReflection_add, ← realReflection_conjTranspose,
    realReflection_cooperPairOp, ← majoranaPairOp1_def]
@[simp] theorem realReflection_majoranaPairOp2 (L d : ℕ) [NeZero L] [NeZero d] (x : Site L d) :
    realReflection L d (majoranaPairOp2 L d x) =
      -majoranaPairOp2 L d (reflectAxisZeroSite L d x) := by
  rw [majoranaPairOp2_def, realReflection_smul, Complex.star_def, Complex.conj_I,
    realReflection_sub, ← realReflection_conjTranspose, realReflection_cooperPairOp, neg_smul,
    ← majoranaPairOp2_def]

private theorem isLeftHalfSite_add_unitVec_pos_iff (L d : ℕ) [NeZero d] (x : Site L d)
    {i : Fin d} (hi : 0 < i) :
    IsLeftHalfSite L d (x + unitVec L d i) ↔ IsLeftHalfSite L d x := by
  simp only [isLeftHalfSite_iff, Pi.add_apply, unitVec_apply, ite_eq_right (ne_of_gt hi).symm,
    add_zero]

private theorem zmodCoord_add_unitVec_zero {L d : ℕ} [NeZero L] [NeZero d] {x : Site L d}
    (hne : zmodCoord L (x 0) ≠ (L : ℤ)) :
    zmodCoord L ((x + unitVec L d 0) 0) = zmodCoord L (x 0) + 1 := by
  have hmem := zmodCoord_mem_Icc L (x 0)
  rw [← (by simp [unitVec_apply, intCast_zmodCoord] :
    ((zmodCoord L (x 0) + 1 : ℤ) : ZMod (2 * L)) = (x + unitVec L d 0) 0)]
  exact zmodCoord_intCast_of_mem_Icc L ⟨by linarith [hmem.1], by have := hmem.2; omega⟩

private theorem thetaPhase_axis_zero {L d : ℕ} [NeZero d] (x : Site L d) :
    thetaPhase L d 0 x = if zmodCoord L (x 0) = (L : ℤ) then 1 else 0 :=
  thetaPhase_zero (Nat.pos_of_ne_zero (NeZero.ne d)) x

private theorem thetaPhase_zero_of_same_half {L d : ℕ} [NeZero L] [NeZero d] {x : Site L d}
    (hsame : IsLeftHalfSite L d x ↔ IsLeftHalfSite L d (x + unitVec L d 0)) :
    thetaPhase L d 0 x = 0 ∧
      thetaPhase L d 0 (reflectAxisZeroSite L d (x + unitVec L d 0)) = 0 := by
  have hL : 1 ≤ (L : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hxlo := (zmodCoord_mem_Icc L (x 0)).1
  have hneL : zmodCoord L (x 0) ≠ (L : ℤ) := fun hEq ↦ by
    have h2L : ((2 * L : ℕ) : ZMod (2 * L)) = 0 := ZMod.natCast_self (2 * L)
    have h0 := intCast_zmodCoord L (x 0); rw [hEq, Int.cast_natCast] at h0
    have hcast : ((-(L : ℤ) + 1 : ℤ) : ZMod (2 * L)) = (x + unitVec L d 0) 0 := by
      simp only [Pi.add_apply, unitVec_apply, ↓reduceIte, ← h0]; push_cast at h2L ⊢
      linear_combination -h2L
    have hzc := hcast ▸ zmodCoord_intCast_of_mem_Icc L ⟨le_rfl, by linarith⟩
    exact (by rw [isLeftHalfSite_iff, hEq]; linarith : ¬ IsLeftHalfSite L d x)
      (hsame.mpr (by rw [isLeftHalfSite_iff, hzc]; linarith))
  have hneq : zmodCoord L (reflectAxisZeroSite L d (x + unitVec L d 0) 0) ≠ (L : ℤ) := by
    rw [zmodCoord_reflectAxisZeroSite_zero, zmodCoord_add_unitVec_zero hneL]
    by_cases hxl : IsLeftHalfSite L d x <;>
      [have := (isLeftHalfSite_iff L d x).mp hxl; have := not_isLeftHalf_iff.mp hxl] <;> omega
  exact ⟨by rw [thetaPhase_axis_zero, ite_eq_right hneL],
    by rw [thetaPhase_axis_zero, ite_eq_right hneq]⟩

private theorem conj_exp_mul_I {s : ℂ} (hs : starRingEnd ℂ s = -s) {a₁ b₁ a₂ b₂ : ℝ}
    (h : a₂ * b₂ = -(a₁ * b₁)) :
    starRingEnd ℂ (Complex.exp (s * ((a₁ : ℂ) * (b₁ : ℂ)))) =
      Complex.exp (s * ((a₂ : ℂ) * (b₂ : ℂ))) := by
  rw [← Complex.exp_conj, map_mul, hs, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.conj_ofReal, h, Complex.ofReal_neg, neg_mul, mul_neg]

private theorem realReflection_graveHopTerm0_eq {L d : ℕ} [NeZero L] [NeZero d] (κ : ℝ)
    (σ : Spin) (A₁ A₂ : GaugeField L d) {x : Site L d}
    (hsame : IsLeftHalfSite L d x ↔ IsLeftHalfSite L d (x + unitVec L d 0))
    (hA : A₂ (reflectAxisZeroSite L d (x + unitVec L d 0)) (reflectAxisZeroSite L d x) =
      -A₁ x (x + unitVec L d 0)) :
    realReflection L d (graveHopTerm0 L d κ σ A₁ x) =
      graveHopTerm0 L d κ σ A₂ (reflectAxisZeroSite L d (x + unitVec L d 0)) := by
  let y := reflectAxisZeroSite L d (x + unitVec L d 0)
  have hy_succ := reflectAxisZeroSite_add_unitVec_zero L d x
  have hθ := thetaPhase_zero_of_same_half hsame
  have hneg : spinSublatticeSign L d y σ * A₂ y (y + unitVec L d 0) =
      -(spinSublatticeSign L d x σ * A₁ x (x + unitVec L d 0)) := by
    rw [hy_succ, hA, spinSublatticeSign_def, spinSublatticeSign_def,
      sublatticeSign_reflectAxisZeroSite, sublatticeSign_add_unitVec, neg_neg, mul_neg]
  rw [graveHopTerm0_def, graveHopTerm0_def, hθ.1, hθ.2, zpow_zero, one_smul, one_smul,
    realReflection_smul, realReflection_add, realReflection_smul, realReflection_smul,
    Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, realReflection_mul,
    realReflection_mul, realReflection_createOp, realReflection_createOp,
    realReflection_annihilateOp, realReflection_annihilateOp, ← hy_succ,
    createOp_comm_neg L d (y + unitVec L d 0) y σ σ,
    annihilateOp_comm_neg L d (y + unitVec L d 0) y σ σ, conj_exp_mul_I Complex.conj_I hneg,
    conj_exp_mul_I (by rw [map_neg, Complex.conj_I]) hneg, smul_neg, smul_neg, ← neg_add,
    smul_neg, neg_smul, neg_neg]

private theorem realReflection_graveHopTermPos_eq {L d : ℕ} [NeZero L] [NeZero d] (κ : ℝ)
    (σ : Spin) {i : Fin d} (hi : 0 < i) (A₁ A₂ : GaugeField L d) {x : Site L d}
    (hA : A₂ (reflectAxisZeroSite L d x) (reflectAxisZeroSite L d (x + unitVec L d i)) =
      A₁ x (x + unitVec L d i)) :
    realReflection L d (graveHopTermPos L d κ σ i A₁ x) =
      graveHopTermPos L d κ σ i A₂ (reflectAxisZeroSite L d x) := by
  have hstep := reflectAxisZeroSite_add_unitVec_of_pos L d x hi
  have hneg : spinSublatticeSign L d (reflectAxisZeroSite L d x) σ *
        A₂ (reflectAxisZeroSite L d x) (reflectAxisZeroSite L d x + unitVec L d i) =
      -(spinSublatticeSign L d x σ * A₁ x (x + unitVec L d i)) := by
    rw [← hstep, hA, spinSublatticeSign_def, spinSublatticeSign_def,
      sublatticeSign_reflectAxisZeroSite, neg_mul, neg_mul]
  rw [graveHopTermPos_def, graveHopTermPos_def, realReflection_smul, realReflection_smul,
    realReflection_add, realReflection_smul, realReflection_smul, realReflection_mul,
    realReflection_mul, realReflection_createOp, realReflection_createOp,
    realReflection_annihilateOp, realReflection_annihilateOp,
    transverseHopSign_reflectAxisZeroSite L d x hi]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [conj_exp_mul_I Complex.conj_I hneg, conj_exp_mul_I (by rw [map_neg, Complex.conj_I]) hneg,
    hstep]

private theorem realReflection_graveIntTerm_zero {L d : ℕ} [NeZero L] [NeZero d] (g' : ℝ)
    (x : Site L d) :
    realReflection L d (graveIntTerm L d g' 0 x) =
      graveIntTerm L d g' 0 (reflectAxisZeroSite L d (x + unitVec L d 0)) := by
  set y := reflectAxisZeroSite L d (x + unitVec L d 0)
  rw [graveIntTerm_def, graveIntTerm_def]
  simp only [Fin.val_zero, ↓reduceIte, realReflection_sub, realReflection_pow, realReflection_add,
    realReflection_smul, Complex.star_def, Complex.conj_ofReal, map_neg, map_one,
    realReflection_majoranaPairOp1, realReflection_majoranaPairOp2,
    ← reflectAxisZeroSite_add_unitVec_zero L d x]
  simp only [neg_one_smul, neg_neg]
  rw [show majoranaPairOp1 L d (y + unitVec L d 0) + -majoranaPairOp1 L d y =
      -(majoranaPairOp1 L d y + -majoranaPairOp1 L d (y + unitVec L d 0)) by abel, neg_sq,
    add_comm (-majoranaPairOp2 L d (y + unitVec L d 0)) (majoranaPairOp2 L d y)]

private theorem realReflection_graveIntTerm_pos {L d : ℕ} [NeZero L] [NeZero d] (g' : ℝ)
    {j : Fin d} (hj : 0 < j) (x : Site L d) :
    realReflection L d (graveIntTerm L d g' j x) =
      graveIntTerm L d g' j (reflectAxisZeroSite L d x) := by
  have hjne : (j : ℕ) ≠ 0 := Fin.val_ne_of_ne (ne_of_gt hj)
  rw [graveIntTerm_def, graveIntTerm_def]
  simp only [hjne, ↓reduceIte, realReflection_sub, realReflection_pow, realReflection_add,
    realReflection_smul, Complex.star_def, Complex.conj_ofReal, one_smul,
    realReflection_majoranaPairOp1, realReflection_majoranaPairOp2,
    reflectAxisZeroSite_add_unitVec_of_pos L d x hj, ← neg_add, neg_sq]

private theorem sum_reflect_zero_half_bij {L d : ℕ} [NeZero L] [NeZero d]
    (P Q : Site L d → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x : Site L d, Q (reflectAxisZeroSite L d x) ↔ P x) (f g : Site L d → FockOp L d)
    (hfg : ∀ x, P x → P (x + unitVec L d 0) →
      f x = g (reflectAxisZeroSite L d (x + unitVec L d 0))) :
    ∑ x ∈ Finset.univ.filter (fun x : Site L d ↦ P x ∧ P (x + unitVec L d 0)), f x =
      ∑ y ∈ Finset.univ.filter (fun y : Site L d ↦ Q y ∧ Q (y + unitVec L d 0)), g y := by
  let φ : Site L d → Site L d := fun x ↦ reflectAxisZeroSite L d (x + unitVec L d 0)
  have hinv : ∀ x, φ (φ x) = x := fun x ↦ by
    dsimp only [φ]; rw [reflectAxisZeroSite_add_unitVec_zero, reflectAxisZeroSite_involutive]
  have hmem : ∀ x, (Q (φ x) ∧ Q (φ x + unitVec L d 0)) ↔ (P x ∧ P (x + unitVec L d 0)) :=
    fun x ↦ by dsimp only [φ]; rw [reflectAxisZeroSite_add_unitVec_zero, hPQ, hPQ, and_comm]
  exact Finset.sum_bij (fun x _ ↦ φ x)
    (fun _ hx ↦ by simpa [hmem] using (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ by simpa [hinv] using congrArg φ h)
    (fun y hy ↦ ⟨φ y, by simpa [← hmem, hinv] using (Finset.mem_filter.mp hy).2, hinv y⟩)
    (fun x hx ↦ let h := (Finset.mem_filter.mp hx).2; hfg x h.1 h.2)

private theorem sum_reflect_site_bij {L d : ℕ} [NeZero L] [NeZero d]
    (P Q : Site L d → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x : Site L d, Q (reflectAxisZeroSite L d x) ↔ P x) (f g : Site L d → FockOp L d)
    (hfg : ∀ x : Site L d, P x → f x = g (reflectAxisZeroSite L d x)) :
    ∑ x ∈ Finset.univ.filter P, f x = ∑ y ∈ Finset.univ.filter Q, g y :=
  Finset.sum_bij (fun x _ ↦ reflectAxisZeroSite L d x)
    (fun _ hx ↦ by simpa [hPQ] using (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ reflectAxisZeroSite_injective L d h)
    (fun y hy ↦ ⟨reflectAxisZeroSite L d y, by simpa [← hPQ, reflectAxisZeroSite_involutive] using
      (Finset.mem_filter.mp hy).2, reflectAxisZeroSite_involutive L d y⟩)
    (fun x hx ↦ hfg x (Finset.mem_filter.mp hx).2)

private noncomputable def graveHalfSum (L d : ℕ) [NeZero L] [NeZero d] (P : Site L d → Prop)
    [DecidablePred P] (κ g : ℝ) (A : GaugeField L d) : FockOp L d :=
  let g' := if L = 1 then g / 2 else g
  (∑ σ : Spin,
      ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦ P x ∧ P (x + unitVec L d 0)),
          graveHopTerm0 L d κ σ A x) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ 0 < i),
          ∑ x ∈ Finset.univ.filter P, graveHopTermPos L d κ σ i A x)) +
    ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦ P x ∧ P (x + unitVec L d 0)),
        graveIntTerm L d g' 0 x) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ 0 < j),
        ∑ x ∈ Finset.univ.filter P, graveIntTerm L d g' j x)

private theorem realReflection_graveHalfSum {L d : ℕ} [NeZero L] [NeZero d]
    (P Q : Site L d → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x : Site L d, Q (reflectAxisZeroSite L d x) ↔ P x)
    (hPsame : ∀ x : Site L d, P x → P (x + unitVec L d 0) →
      (IsLeftHalfSite L d x ↔ IsLeftHalfSite L d (x + unitVec L d 0)))
    (κ g : ℝ) (A₁ A₂ : GaugeField L d)
    (hA0 : ∀ x : Site L d, P x → P (x + unitVec L d 0) →
      A₂ (reflectAxisZeroSite L d (x + unitVec L d 0)) (reflectAxisZeroSite L d x) =
        -A₁ x (x + unitVec L d 0))
    (hApos : ∀ (x : Site L d) {i : Fin d}, 0 < i → P x →
      A₂ (reflectAxisZeroSite L d x) (reflectAxisZeroSite L d (x + unitVec L d i)) =
        A₁ x (x + unitVec L d i)) :
    realReflection L d (graveHalfSum L d P κ g A₁) = graveHalfSum L d Q κ g A₂ := by
  dsimp only [graveHalfSum]
  rw [realReflection_add, realReflection_sum, realReflection_add, realReflection_sum,
    realReflection_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun σ _ ↦ ?_) (congrArg₂ (· + ·)
    (sum_reflect_zero_half_bij P Q hPQ _ _ fun x _ _ ↦ realReflection_graveIntTerm_zero _ x)
    (Finset.sum_congr rfl fun j hj ↦ ?_))
  · rw [realReflection_add, realReflection_sum, realReflection_sum]
    exact congrArg₂ (· + ·)
      (sum_reflect_zero_half_bij P Q hPQ _ _ fun x hx hx1 ↦
        realReflection_graveHopTerm0_eq κ σ A₁ A₂ (hPsame x hx hx1) (hA0 x hx hx1))
      (Finset.sum_congr rfl fun i hi ↦ by
        have hip := (Finset.mem_filter.mp hi).2; rw [realReflection_sum]
        exact sum_reflect_site_bij P Q hPQ _ _ fun x hx ↦
          realReflection_graveHopTermPos_eq κ σ hip A₁ A₂ (hApos x hip hx))
  · rw [realReflection_sum]
    exact sum_reflect_site_bij P Q hPQ _ _ fun x _ ↦
      realReflection_graveIntTerm_pos _ (Finset.mem_filter.mp hj).2 x

/-- Real-space reflection of the left half-lattice Hamiltonian
$\vartheta(\grave{H}_-^{(\Lambda)}(\tilde{A})) = \grave{H}_+^{(\Lambda)}(\tilde{A}^-)$
(`main.tex` Equation (5.50)). -/
theorem realReflection_graveLeftHamiltonian (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) :
    realReflection L d (graveLeftHamiltonian L d κ g tildeA) =
      graveRightHamiltonian L d κ g (reflectLeftGaugeField L d tildeA) := by
  have hmem : ∀ {w}, IsLeftHalfSite L d w → 0 < zmodCoord L (reflectAxisZeroSite L d w 0) :=
    fun hw ↦ not_isLeftHalf_iff.mp ((mem_leftHalf_iff_not_reflect L d _).mp hw)
  rw [graveLeftHamiltonian_def, graveRightHamiltonian_def]
  refine realReflection_graveHalfSum _ _ (fun x ↦ (mem_leftHalf_iff_not_reflect L d x).symm)
    (fun _ hx hx1 ↦ ⟨fun _ ↦ hx1, fun _ ↦ hx⟩) κ g tildeA _
    (fun _ hx hx1 ↦ by rw [reflectLeftGaugeField_right L d tildeA (hmem hx1) (hmem hx),
      reflectAxisZeroSite_involutive, reflectAxisZeroSite_involutive, tildeA.map_swap])
    (fun x _ hi hx ↦ by rw [reflectLeftGaugeField_right L d tildeA (hmem hx)
        (hmem ((isLeftHalfSite_add_unitVec_pos_iff L d x hi).mpr hx)),
      reflectAxisZeroSite_involutive, reflectAxisZeroSite_involutive])

/-- Real-space reflection of the right half-lattice Hamiltonian
$\vartheta(\grave{H}_+^{(\Lambda)}(\tilde{A})) = \grave{H}_-^{(\Lambda)}(\tilde{A}^+)$
(`main.tex` Equation (5.55)). -/
theorem realReflection_graveRightHamiltonian (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) :
    realReflection L d (graveRightHamiltonian L d κ g tildeA) =
      graveLeftHamiltonian L d κ g (reflectRightGaugeField L d tildeA) := by
  have hmem : ∀ {y}, ¬ IsLeftHalfSite L d y → zmodCoord L (reflectAxisZeroSite L d y 0) ≤ 0 :=
    fun hy ↦ (isLeftHalfSite_iff L d _).mp
      ((mem_leftHalf_iff_not_reflect L d _).mpr (by simpa using hy))
  rw [graveRightHamiltonian_def, graveLeftHamiltonian_def]
  refine realReflection_graveHalfSum _ _
    (fun x ↦ by rw [mem_leftHalf_iff_not_reflect, reflectAxisZeroSite_involutive])
    (fun _ hx hx1 ↦ ⟨fun h ↦ absurd h hx, fun h ↦ absurd h hx1⟩) κ g tildeA _
    (fun _ hx hx1 ↦ by rw [reflectRightGaugeField_left L d tildeA (hmem hx1) (hmem hx),
      reflectAxisZeroSite_involutive, reflectAxisZeroSite_involutive, tildeA.map_swap])
    (fun x _ hi hx ↦ by rw [reflectRightGaugeField_left L d tildeA (hmem hx)
        (hmem (mt (isLeftHalfSite_add_unitVec_pos_iff L d x hi).mp hx)),
      reflectAxisZeroSite_involutive, reflectAxisZeroSite_involutive])

/-! ### Boundary-crossing mode decompositions and half-lattice gauge invariance -/

private theorem isEvenFockOp_cooperPairOp (L d : ℕ) [NeZero L] (x : Site L d) :
    IsEvenFockOp (cooperPairOp L d x) := by
  rw [cooperPairOp_def]
  exact (isOddFockOp_annihilateOp L d x .down).mul_odd (isOddFockOp_annihilateOp L d x .up)

private theorem inModeAlg_majoranaPairOp1 {L d : ℕ} [NeZero L] {S : Set (Mode L d)}
    {x : Site L d} (hup : (x, Spin.up) ∈ S) (hdn : (x, Spin.down) ∈ S) :
    InModeAlg L d S (majoranaPairOp1 L d x) := by
  rw [majoranaPairOp1_def, cooperPairOp_def]
  have hc := (inModeAlg_annihilateOp hdn).mul (inModeAlg_annihilateOp hup)
  exact hc.conjTranspose.add hc

private theorem inModeAlg_majoranaPairOp2 {L d : ℕ} [NeZero L] {S : Set (Mode L d)}
    {x : Site L d} (hup : (x, Spin.up) ∈ S) (hdn : (x, Spin.down) ∈ S) :
    InModeAlg L d S (majoranaPairOp2 L d x) := by
  rw [majoranaPairOp2_def, cooperPairOp_def]
  have hc := (inModeAlg_annihilateOp hdn).mul (inModeAlg_annihilateOp hup)
  exact (hc.conjTranspose.sub hc).smul I

private theorem isEvenFockOp_majoranaPairOp1 (L d : ℕ) [NeZero L] (x : Site L d) :
    IsEvenFockOp (majoranaPairOp1 L d x) := by
  rw [majoranaPairOp1_def]; have hc := isEvenFockOp_cooperPairOp L d x
  exact hc.conjTranspose.add hc

private theorem isEvenFockOp_majoranaPairOp2 (L d : ℕ) [NeZero L] (x : Site L d) :
    IsEvenFockOp (majoranaPairOp2 L d x) := by
  rw [majoranaPairOp2_def]; have hc := isEvenFockOp_cooperPairOp L d x
  exact (hc.conjTranspose.sub hc).smul I

private theorem commute_site_even {L d : ℕ} [NeZero L] {x y : Site L d} (hne : x ≠ y)
    {A B : FockOp L d} (hA : InModeAlg L d { m : Mode L d | m.1 = x } A) (heA : IsEvenFockOp A)
    (hB : InModeAlg L d { m : Mode L d | m.1 = y } B) : Commute A B :=
  hA.commute_of_isEven_left
    (Set.disjoint_left.mpr fun _ (hx : _ = x) (hy : _ = y) ↦ hne (hx.symm.trans hy)) hB heA

private theorem cross0_props {L d : ℕ} [NeZero L] [NeZero d] {x : Site L d}
    (hx : IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d 0)) :
    reflectAxisZeroSite L d x = x + unitVec L d 0 ∧ thetaPhase L d 0 x = 0 := by
  have hL : 1 ≤ (L : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hx0 := (isLeftHalfSite_iff L d x).mp hx.1
  have hz0 : zmodCoord L (x 0) = 0 := by_contra fun hne ↦ hx.2 ((isLeftHalfSite_iff L d _).mpr
    (by rw [zmodCoord_add_unitVec_zero (by omega)]; omega))
  have hx0z : x 0 = 0 := by
    have h0 := intCast_zmodCoord L (x 0); rw [hz0] at h0; simpa using h0.symm
  exact ⟨by ext j; by_cases hj : j = 0 <;> simp [hj, hx0z, unitVec_apply],
    by rw [thetaPhase_axis_zero, hz0, ite_eq_right (by omega)]⟩

private theorem cross1_props {L d : ℕ} [NeZero L] [NeZero d] {x : Site L d}
    (hx : ¬ IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d 0)) :
    reflectAxisZeroSite L d (x + unitVec L d 0) = x ∧ thetaPhase L d 0 x = 1 := by
  have hx0 := not_isLeftHalf_iff.mp hx.1
  have hzL : zmodCoord L (x 0) = (L : ℤ) := by_contra fun hne ↦ hx.1 <| by
    have := (isLeftHalfSite_iff L d _).mp hx.2; rw [zmodCoord_add_unitVec_zero hne] at this; omega
  have hx0L : x 0 = (L : ZMod (2 * L)) := by
    have h0 := intCast_zmodCoord L (x 0); rw [hzL, Int.cast_natCast] at h0; exact h0.symm
  refine ⟨by
    ext j; by_cases hj : j = 0
    · subst hj; have h2L : ((2 * L : ℕ) : ZMod (2 * L)) = 0 := ZMod.natCast_self (2 * L)
      simp only [reflectAxisZeroSite_zero, Pi.add_apply, unitVec_apply, ↓reduceIte, hx0L]
      push_cast at h2L; linear_combination -h2L
    · simp [hj, unitVec_apply], by rw [thetaPhase_axis_zero, hzL, ite_eq_left rfl]⟩

/-- Boundary-mode reflection decomposition of the plane-crossing hopping Hamiltonian
$\grave{H}_{0,\mathrm{hop}}^{(\Lambda)}(\tilde{A})$ (`main.tex` `\label{tildebarHhopsigma10}`). -/
theorem graveCrossHop_eq_reflection_sum (L d : ℕ) [NeZero L] [NeZero d] (κ : ℝ)
    (tildeA : GaugeField L d) :
    graveCrossHop L d κ tildeA =
      (I * (κ : ℂ)) • ∑ σ : Spin,
        ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
              IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d 0)),
            (Complex.exp (I * (spinSublatticeSign L d x σ * tildeA x (x + unitVec L d 0) : ℂ)) •
                (createOp L d x σ * realReflection L d (createOp L d x σ)) +
              Complex.exp (-I * (spinSublatticeSign L d x σ * tildeA x (x + unitVec L d 0) : ℂ)) •
                (annihilateOp L d x σ * realReflection L d (annihilateOp L d x σ)))) +
          ∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
              ¬ IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d 0)),
            (Complex.exp (I * (spinSublatticeSign L d x σ * tildeA x (x + unitVec L d 0) : ℂ)) •
                (createOp L d (x + unitVec L d 0) σ *
                  realReflection L d (createOp L d (x + unitVec L d 0) σ)) +
              Complex.exp (-I * (spinSublatticeSign L d x σ * tildeA x (x + unitVec L d 0) : ℂ)) •
                (annihilateOp L d (x + unitVec L d 0) σ *
                  realReflection L d (annihilateOp L d (x + unitVec L d 0) σ)))) := by
  rw [graveCrossHop_def, Finset.smul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_add, Finset.smul_sum, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
  · obtain ⟨hrefl, hθ⟩ := cross0_props (Finset.mem_filter.mp hx).2
    rw [graveHopTerm0_def, hθ, zpow_zero, one_smul, realReflection_createOp,
      realReflection_annihilateOp, hrefl]
  · obtain ⟨hrefl, hθ⟩ := cross1_props (Finset.mem_filter.mp hx).2
    rw [graveHopTerm0_def, hθ, zpow_one, realReflection_createOp, realReflection_annihilateOp,
      hrefl, createOp_comm_neg L d x (x + unitVec L d 0) σ σ,
      annihilateOp_comm_neg L d x (x + unitVec L d 0) σ σ, smul_neg, smul_neg, ← neg_add,
      smul_neg, neg_one_smul, neg_neg]

private theorem fock_sub_sq {L d : ℕ} [NeZero L] {a b : FockOp L d} (h : Commute a b) :
    (a + (-1 : ℂ) • b) ^ 2 = a ^ 2 + b ^ 2 - (2 : ℂ) • (a * b) := by
  rw [neg_one_smul, ← sub_eq_add_neg, sq, sub_mul, mul_sub, mul_sub, h.eq, ← sq, ← sq, two_smul]
  abel

/-- Boundary-mode reflection decomposition of $-\beta \grave{H}_{0,\mathrm{int}}^{(\Lambda)}$
for Majorana-pair operators supported on $\Lambda_-$. -/
theorem graveCrossInt_eq_reflection_sum (L d : ℕ) [NeZero L] [NeZero d] (g β : ℝ) :
    (-β : ℝ) • graveCrossInt L d g =
      let g' := if L = 1 then g / 2 else g
      ((β * g' / 2 : ℝ) : ℂ) •
        ((∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
              IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d 0)),
            (majoranaPairOp1 L d x * realReflection L d (majoranaPairOp1 L d x) +
              majoranaPairOp2 L d x * realReflection L d (majoranaPairOp2 L d x))) +
          ∑ x ∈ Finset.univ.filter (fun x : Site L d ↦
              ¬ IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d 0)),
            (majoranaPairOp1 L d (x + unitVec L d 0) *
                realReflection L d (majoranaPairOp1 L d (x + unitVec L d 0)) +
              majoranaPairOp2 L d (x + unitVec L d 0) *
                realReflection L d (majoranaPairOp2 L d (x + unitVec L d 0)))) := by
  have hne : ∀ x : Site L d, x ≠ x + unitVec L d 0 := fun _ ↦
    IsNearestNeighbor.ne ((isNearestNeighbor_iff _ _).mpr ⟨0, Or.inl rfl⟩)
  have hc1 : ∀ x, Commute (majoranaPairOp1 L d x) (majoranaPairOp1 L d (x + unitVec L d 0)) :=
    fun x ↦ commute_site_even (hne x) (inModeAlg_majoranaPairOp1 (S := { m | m.1 = x }) rfl rfl)
      (isEvenFockOp_majoranaPairOp1 L d x) (inModeAlg_majoranaPairOp1 rfl rfl)
  have hc2 : ∀ x, Commute (majoranaPairOp2 L d x) (majoranaPairOp2 L d (x + unitVec L d 0)) :=
    fun x ↦ commute_site_even (hne x) (inModeAlg_majoranaPairOp2 (S := { m | m.1 = x }) rfl rfl)
      (isEvenFockOp_majoranaPairOp2 L d x) (inModeAlg_majoranaPairOp2 rfl rfl)
  have hterm : ∀ (g' : ℝ) (x : Site L d), (-β : ℝ) • graveIntTerm L d g' 0 x =
      ((β * g' / 2 : ℝ) : ℂ) • (majoranaPairOp1 L d x * majoranaPairOp1 L d (x + unitVec L d 0) -
        majoranaPairOp2 L d x * majoranaPairOp2 L d (x + unitVec L d 0)) := fun g' x ↦ by
    rw [graveIntTerm_def]; simp only [Fin.val_zero, ↓reduceIte]
    rw [fock_sub_sq (hc1 x), fock_sub_sq (hc2 x), majoranaPairOp1_sq_eq_majoranaPairOp2_sq L d x,
      majoranaPairOp1_sq_eq_majoranaPairOp2_sq L d (x + unitVec L d 0), sub_sub_sub_cancel_left,
      ← smul_sub, ← neg_sub, smul_neg, ← neg_smul, ← smul_one_smul ℂ (-β : ℝ), smul_smul,
      smul_smul]
    congr 1; rw [Complex.real_smul]; push_cast; ring
  dsimp only; rw [graveCrossInt_def]; dsimp only
  rw [smul_add, Finset.smul_sum, Finset.smul_sum, smul_add, Finset.smul_sum, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
  · obtain ⟨hrefl, _⟩ := cross0_props (Finset.mem_filter.mp hx).2
    rw [hterm, realReflection_majoranaPairOp1, realReflection_majoranaPairOp2, hrefl, mul_neg,
      ← sub_eq_add_neg]
  · obtain ⟨hrefl, _⟩ := cross1_props (Finset.mem_filter.mp hx).2
    rw [hterm, (hc1 x).eq, (hc2 x).eq, realReflection_majoranaPairOp1,
      realReflection_majoranaPairOp2, hrefl, mul_neg, ← sub_eq_add_neg]

private theorem graveCrossHamiltonian_eq_zero_of_cross {L d : ℕ} [NeZero L] [NeZero d]
    (κ g : ℝ) {A : GaugeField L d}
    (h0 : ∀ x, IsLeftHalfSite L d x → ¬ IsLeftHalfSite L d (x + unitVec L d 0) →
      A x (x + unitVec L d 0) = 0)
    (h1 : ∀ x, ¬ IsLeftHalfSite L d x → IsLeftHalfSite L d (x + unitVec L d 0) →
      A x (x + unitVec L d 0) = 0) :
    graveCrossHamiltonian L d κ g A = graveCrossHamiltonian L d κ g 0 := by
  rw [graveCrossHamiltonian_def, graveCrossHamiltonian_def, graveCrossHop_def, graveCrossHop_def]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun x hx ↦ by have hm := (Finset.mem_filter.mp hx).2; rw
      [graveHopTerm0_def, graveHopTerm0_def, h0 x hm.1 hm.2, GaugeField.zero_apply])
    (Finset.sum_congr rfl fun x hx ↦ by have hm := (Finset.mem_filter.mp hx).2; rw
      [graveHopTerm0_def, graveHopTerm0_def, h1 x hm.1 hm.2, GaugeField.zero_apply])

theorem graveCrossHamiltonian_reflectLeft (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) :
    graveCrossHamiltonian L d κ g (reflectLeftGaugeField L d tildeA) =
      graveCrossHamiltonian L d κ g 0 :=
  graveCrossHamiltonian_eq_zero_of_cross κ g
    (fun _ h1 h2 ↦ reflectLeftGaugeField_cross_left_right L d tildeA
      ((isLeftHalfSite_iff L d _).mp h1) (not_isLeftHalf_iff.mp h2))
    (fun _ h1 h2 ↦ reflectLeftGaugeField_cross_right_left L d tildeA
      (not_isLeftHalf_iff.mp h1) ((isLeftHalfSite_iff L d _).mp h2))

theorem graveCrossHamiltonian_reflectRight (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) :
    graveCrossHamiltonian L d κ g (reflectRightGaugeField L d tildeA) =
      graveCrossHamiltonian L d κ g 0 :=
  graveCrossHamiltonian_eq_zero_of_cross κ g
    (fun _ h1 h2 ↦ reflectRightGaugeField_cross_left_right L d tildeA
      ((isLeftHalfSite_iff L d _).mp h1) (not_isLeftHalf_iff.mp h2))
    (fun _ h1 h2 ↦ reflectRightGaugeField_cross_right_left L d tildeA
      (not_isLeftHalf_iff.mp h1) ((isLeftHalfSite_iff L d _).mp h2))

private theorem graveHalfSum_congr_gauge {L d : ℕ} [NeZero L] [NeZero d]
    (P : Site L d → Prop) [DecidablePred P] (κ g : ℝ) {A₁ A₂ : GaugeField L d}
    (h0 : ∀ x, P x → P (x + unitVec L d 0) → A₁ x (x + unitVec L d 0) = A₂ x (x + unitVec L d 0))
    (hpos : ∀ (x : Site L d) {i : Fin d}, 0 < i → P x →
      A₁ x (x + unitVec L d i) = A₂ x (x + unitVec L d i)) :
    graveHalfSum L d P κ g A₁ = graveHalfSum L d P κ g A₂ := by
  dsimp only [graveHalfSum]; congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun x hx ↦ by have hm := (Finset.mem_filter.mp hx).2; rw
      [graveHopTerm0_def, graveHopTerm0_def, h0 x hm.1 hm.2])
    (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun x hx ↦ by rw
      [graveHopTermPos_def, graveHopTermPos_def,
        hpos x (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hx).2])

theorem graveLeftHamiltonian_reflectLeft (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) :
    graveLeftHamiltonian L d κ g (reflectLeftGaugeField L d tildeA) =
      graveLeftHamiltonian L d κ g tildeA := by
  rw [graveLeftHamiltonian_def, graveLeftHamiltonian_def]
  exact graveHalfSum_congr_gauge (IsLeftHalfSite L d) κ g
    (fun _ h1 h2 ↦ reflectLeftGaugeField_left L d tildeA
      ((isLeftHalfSite_iff L d _).mp h1) ((isLeftHalfSite_iff L d _).mp h2))
    (fun x _ hi hx ↦ reflectLeftGaugeField_left L d tildeA ((isLeftHalfSite_iff L d _).mp hx)
      ((isLeftHalfSite_iff L d _).mp ((isLeftHalfSite_add_unitVec_pos_iff L d x hi).mpr hx)))

theorem graveRightHamiltonian_reflectRight (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) :
    graveRightHamiltonian L d κ g (reflectRightGaugeField L d tildeA) =
      graveRightHamiltonian L d κ g tildeA := by
  rw [graveRightHamiltonian_def, graveRightHamiltonian_def]
  exact graveHalfSum_congr_gauge (fun x ↦ ¬ IsLeftHalfSite L d x) κ g
    (fun _ h1 h2 ↦ reflectRightGaugeField_right L d tildeA
      (not_isLeftHalf_iff.mp h1) (not_isLeftHalf_iff.mp h2))
    (fun x _ hi hx ↦ reflectRightGaugeField_right L d tildeA (not_isLeftHalf_iff.mp hx)
      (not_isLeftHalf_iff.mp (mt (isLeftHalfSite_add_unitVec_pos_iff L d x hi).mp hx)))

/-! ### Real-space reflection positivity bounds (`\label{TrexpgraveHbound}`, Eq. (5.57)) -/

private theorem isHermitian_graveHamiltonian (L d : ℕ) [NeZero L] [NeZero d] (κ g : ℝ)
    (tildeA : GaugeField L d) : (graveHamiltonian L d κ g tildeA).IsHermitian := by
  rw [← conj_tildeU1Unitary_acuteHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (isHermitian_acuteHamiltonian L d κ g tildeA).eq, Matrix.mul_assoc]

private theorem trace_exp_conj_tildeU1Unitary {L d : ℕ} [NeZero L] (M : FockOp L d) :
    (NormedSpace.exp ((tildeU1Unitary L d)ᴴ * M * tildeU1Unitary L d)).trace =
      (NormedSpace.exp M).trace := by
  let u : (FockOp L d)ˣ := ⟨tildeU1Unitary L d, (tildeU1Unitary L d)ᴴ,
    tildeU1Unitary_mul_conjTranspose L d, conjTranspose_mul_tildeU1Unitary L d⟩
  change (NormedSpace.exp (↑u⁻¹ * M * ↑u)).trace = (NormedSpace.exp M).trace
  rw [Matrix.exp_units_conj', Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  change (tildeU1Unitary L d * (tildeU1Unitary L d)ᴴ * NormedSpace.exp M).trace = _
  rw [tildeU1Unitary_mul_conjTranspose, Matrix.one_mul]

/-- Invariance of the Gibbs trace under $\tilde{U}_1^{(\Lambda)}$ conjugation. -/
theorem gibbsTrace_graveHamiltonian_eq_acuteHamiltonian (L d : ℕ) [NeZero L] [NeZero d]
    (κ g β : ℝ) (tildeA : GaugeField L d) :
    gibbsTrace β (graveHamiltonian L d κ g tildeA) =
      gibbsTrace β (acuteHamiltonian L d κ g tildeA) := by
  rw [gibbsTrace_def, gibbsTrace_def, ← conj_tildeU1Unitary_acuteHamiltonian,
    ← smul_mul_assoc, ← mul_smul_comm, trace_exp_conj_tildeU1Unitary]

/-- Real-space reflection positivity bound on $\mathrm{Tr}\,\exp(-\beta \grave{H}^{(\Lambda)}
(\tilde{A}))$ (`main.tex` `\label{TrexpgraveHbound}`, Equations (5.54) and (5.56)). -/
theorem gibbsTrace_graveHamiltonian_sq_le (L d : ℕ) [NeZero L] [NeZero d] (κ g β : ℝ)
    (hg : 0 ≤ g) (hβ : 0 ≤ β) (tildeA : GaugeField L d) :
    (gibbsTrace β (graveHamiltonian L d κ g tildeA)) ^ 2 ≤
      gibbsTrace β (graveHamiltonian L d κ g (reflectLeftGaugeField L d tildeA)) *
        gibbsTrace β (graveHamiltonian L d κ g (reflectRightGaugeField L d tildeA)) := by
  let s0 := Finset.univ.filter fun x : Site L d ↦
    IsLeftHalfSite L d x ∧ ¬ IsLeftHalfSite L d (x + unitVec L d 0)
  let s1 := Finset.univ.filter fun x : Site L d ↦
    ¬ IsLeftHalfSite L d x ∧ IsLeftHalfSite L d (x + unitVec L d 0)
  let siteOf : ↥s0 ⊕ ↥s1 → Site L d := Sum.elim (·.1) (fun x ↦ x.1 + unitVec L d 0)
  have hsite : ∀ p, IsLeftHalfSite L d (siteOf p) := fun
    | Sum.inl x => (Finset.mem_filter.mp x.2).2.1 | Sum.inr x => (Finset.mem_filter.mp x.2).2.2
  let g' : ℝ := if L = 1 then g / 2 else g
  let E : (↥s0 ⊕ ↥s1) × Fin 2 → FockOp L d := fun (p, k) ↦
    if k = 0 then majoranaPairOp1 L d (siteOf p) else majoranaPairOp2 L d (siteOf p)
  let φO_of : GaugeField L d → Spin × (↥s0 ⊕ ↥s1) × Bool → ℝ := fun A (σ, p, b) ↦
    let orig := Sum.elim (·.1) (·.1) p
    (if b then 1 else -1) * (spinSublatticeSign L d orig σ * A orig (orig + unitVec L d 0))
  let O : Spin × (↥s0 ⊕ ↥s1) × Bool → FockOp L d := fun (σ, p, b) ↦
    if b then createOp L d (siteOf p) σ else annihilateOp L d (siteOf p) σ
  let X_L := (-β : ℝ) • graveLeftHamiltonian L d κ g tildeA
  let X_R := (-β : ℝ) • graveRightHamiltonian L d κ g tildeA
  have hmain := norm_trace_exp_sq_le_of_fermion_reflection (realReflectMode L d)
    (realReflectMode_involutive L d) (leftHalfModes L d)
    (fun ⟨x, _⟩ ↦ by simpa [mem_leftHalfModes_iff] using mem_leftHalf_iff_not_reflect L d x)
    X_L X_R ((inModeAlg_graveLeftHamiltonian L d κ g tildeA).smul _)
    ((isEvenFockOp_graveLeftHamiltonian L d κ g tildeA).smul _)
    ((inModeAlg_graveRightHamiltonian L d κ g tildeA).smul _)
    ((isEvenFockOp_graveRightHamiltonian L d κ g tildeA).smul _)
    (fun _ ↦ β * g' / 2) (0 : (↥s0 ⊕ ↥s1) × Fin 2 → ℝ) E
    (fun _ ↦ by dsimp only [g']; split_ifs <;> nlinarith)
    (fun ⟨p, _⟩ ↦ by
      have hu := (mem_leftHalfModes_iff L d (siteOf p, .up)).mpr (hsite p)
      have hd := (mem_leftHalfModes_iff L d (siteOf p, .down)).mpr (hsite p)
      dsimp only [E]; split_ifs <;>
        [exact inModeAlg_majoranaPairOp1 hu hd; exact inModeAlg_majoranaPairOp2 hu hd])
    (fun ⟨_, _⟩ ↦ by dsimp only [E]; split_ifs <;>
      [exact isEvenFockOp_majoranaPairOp1 L d _; exact isEvenFockOp_majoranaPairOp2 L d _])
    (β * κ) (φO_of tildeA) O
    (fun ⟨σ, p, b⟩ ↦ by
      have hm := (mem_leftHalfModes_iff L d (siteOf p, σ)).mpr (hsite p)
      cases b <;> [exact inModeAlg_annihilateOp hm; exact inModeAlg_createOp hm])
    (fun ⟨σ, _, b⟩ ↦ by
      cases b <;> [exact isOddFockOp_annihilateOp L d _ σ; exact isOddFockOp_createOp L d _ σ])
  dsimp only at hmain
  have hE_sum : ∑ j : (↥s0 ⊕ ↥s1) × Fin 2,
        ((((fun _ ↦ β * g' / 2) j : ℝ) : ℂ) *
          Complex.exp (I * ((0 : (↥s0 ⊕ ↥s1) × Fin 2 → ℝ) j : ℂ))) •
          (E j * fockReflection L d (realReflectMode L d) (E j)) =
      (-β : ℝ) • graveCrossInt L d g := by
    rw [graveCrossInt_eq_reflection_sum, Fintype.sum_prod_type, Fintype.sum_sum_type, smul_add,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_coe_sort s0, ← Finset.sum_coe_sort s1]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun x _ ↦ ?_) (Finset.sum_congr rfl fun x _ ↦ ?_)
    all_goals rw [Fin.sum_univ_two]; simp [E, g', siteOf, realReflection_def, smul_add]
  have hO_sum : ∀ A : GaugeField L d,
      ∑ r : Spin × (↥s0 ⊕ ↥s1) × Bool,
          ((-I * ((β * κ : ℝ) : ℂ)) * Complex.exp (I * (φO_of A r : ℂ))) •
            (O r * fockReflection L d (realReflectMode L d) (O r)) =
        (-β : ℝ) • graveCrossHop L d κ A := fun A ↦ by
    rw [graveCrossHop_eq_reflection_sum, ← smul_one_smul ℂ (-β : ℝ), smul_smul,
      show ((-β : ℝ) • (1 : ℂ)) * (I * (κ : ℂ)) = (-I * ((β * κ : ℝ) : ℂ)) by
        rw [Complex.real_smul]; push_cast; ring, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type, smul_add, Finset.smul_sum,
      Finset.smul_sum, ← Finset.sum_coe_sort s0, ← Finset.sum_coe_sort s1]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun x _ ↦ ?_) (Finset.sum_congr rfl fun x _ ↦ ?_)
    all_goals rw [Fintype.sum_bool]
    all_goals simp [φO_of, O, siteOf, realReflection_def, smul_add, smul_smul]
  have hC_A := congrArg₂ (· + ·) hE_sum (hO_sum tildeA)
  have hφ0 : φO_of 0 = 0 := by ext ⟨σ, p, b⟩; simp [φO_of, GaugeField.zero_apply]
  have hC_0 := congrArg₂ (· + ·) hE_sum (hφ0 ▸ hO_sum 0)
  rw [add_comm ((-β : ℝ) • graveCrossInt L d g), ← smul_add,
    ← graveCrossHamiltonian_def] at hC_A hC_0
  have htot : X_L + X_R + (-β : ℝ) • graveCrossHamiltonian L d κ g tildeA =
      (-β : ℝ) • graveHamiltonian L d κ g tildeA := by
    dsimp only [X_L, X_R]; rw [← smul_add, ← smul_add, ← graveHamiltonian_decomp]
  have hLtot : X_L + fockReflection L d (realReflectMode L d) X_L +
      (-β : ℝ) • graveCrossHamiltonian L d κ g 0 =
      (-β : ℝ) • graveHamiltonian L d κ g (reflectLeftGaugeField L d tildeA) := by
    dsimp only [X_L]; rw [fockReflection_real_smul, ← realReflection_def,
      realReflection_graveLeftHamiltonian, ← graveLeftHamiltonian_reflectLeft,
      ← graveCrossHamiltonian_reflectLeft, ← smul_add, ← smul_add, ← graveHamiltonian_decomp]
  have hRtot : fockReflection L d (realReflectMode L d) X_R + X_R +
      (-β : ℝ) • graveCrossHamiltonian L d κ g 0 =
      (-β : ℝ) • graveHamiltonian L d κ g (reflectRightGaugeField L d tildeA) := by
    dsimp only [X_R]; rw [fockReflection_real_smul, ← realReflection_def,
      realReflection_graveRightHamiltonian, ← graveRightHamiltonian_reflectRight,
      ← graveCrossHamiltonian_reflectRight, ← smul_add, ← smul_add, ← graveHamiltonian_decomp]
  rw [hC_A, hC_0, htot, hLtot, hRtot,
    ← ofReal_gibbsTrace (isHermitian_graveHamiltonian L d κ g tildeA) β, Complex.norm_real,
    Real.norm_of_nonneg (gibbsTrace_pos (isHermitian_graveHamiltonian L d κ g tildeA) β).le,
    ← gibbsTrace_def, ← gibbsTrace_def] at hmain
  exact hmain

/-- Real-space reflection positivity bound on $\mathrm{Tr}\,\exp(-\beta \acute{H}^{(\Lambda)}
(\tilde{A}))$ (`main.tex` Equation (5.57)). -/
theorem acuteHamiltonian_sq_le_reflect (L d : ℕ) [NeZero L] [NeZero d] (κ g β : ℝ)
    (hg : 0 ≤ g) (hβ : 0 ≤ β) (tildeA : GaugeField L d) :
    (gibbsTrace β (acuteHamiltonian L d κ g tildeA)) ^ 2 ≤
      gibbsTrace β (acuteHamiltonian L d κ g (reflectLeftGaugeField L d tildeA)) *
        gibbsTrace β (acuteHamiltonian L d κ g (reflectRightGaugeField L d tildeA)) := by
  simp_rw [← gibbsTrace_graveHamiltonian_eq_acuteHamiltonian]
  exact gibbsTrace_graveHamiltonian_sq_le L d κ g β hg hβ tildeA

/-! ### Equation (5.52) orientation erratum counterexample -/

private theorem zmod_one_ne_zero {L : ℕ} [NeZero L] : (1 : ZMod (2 * L)) ≠ 0 := fun h ↦ by
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 1 (2 * L)).mp (by simpa using h))
  omega

/-- Literal gauge field from the unflipped axis-$0$ orientation in Equation (5.52) of
`main.tex`, keeping bonds in $\Lambda_-$, taking $\tilde{A}_{\vartheta(y+e_0),\vartheta(y)}$
for $(y, y+e_0)$ inside $\Lambda_+$ (and antisymmetrizing on $(y+e_0, y)$), reflecting remaining
$\Lambda_+$ bonds, and zeroing crossing bonds. -/
def literalEq552LeftGaugeField (L d : ℕ) [NeZero d] (tildeA : GaugeField L d) : GaugeField L d where
  toFun u v :=
    if IsLeftHalfSite L d u ∧ IsLeftHalfSite L d v then tildeA u v
    else if ¬ IsLeftHalfSite L d u ∧ ¬ IsLeftHalfSite L d v then
      if v = u + unitVec L d 0 ∧ u ≠ v + unitVec L d 0 then
        tildeA (reflectAxisZeroSite L d v) (reflectAxisZeroSite L d u)
      else if u = v + unitVec L d 0 ∧ v ≠ u + unitVec L d 0 then
        -tildeA (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v)
      else tildeA (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v) else 0
  map_swap' u v := by
    by_cases hu : IsLeftHalfSite L d u <;> by_cases hv : IsLeftHalfSite L d v <;>
      simp only [hu, hv, and_self, and_false, false_and, ↓reduceIte, not_true_eq_false,
        not_false_eq_true, neg_zero]
    · exact tildeA.map_swap u v
    · by_cases h1 : v = u + unitVec L d 0 ∧ u ≠ v + unitVec L d 0 <;>
        by_cases h2 : u = v + unitVec L d 0 ∧ v ≠ u + unitVec L d 0
      · exact absurd h1.1 h2.2
      · simp only [eq_true h1, eq_false h2, ↓reduceIte]
      · simp only [eq_false h1, eq_true h2, ↓reduceIte, neg_neg]
      · simp only [eq_false h1, eq_false h2, ↓reduceIte]; exact tildeA.map_swap _ _

theorem literalEq552LeftGaugeField_def (L d : ℕ) [NeZero d] (tildeA : GaugeField L d) :
    (literalEq552LeftGaugeField L d tildeA : Site L d → Site L d → ℝ) = fun u v ↦
      if IsLeftHalfSite L d u ∧ IsLeftHalfSite L d v then tildeA u v
      else if ¬ IsLeftHalfSite L d u ∧ ¬ IsLeftHalfSite L d v then
        if v = u + unitVec L d 0 ∧ u ≠ v + unitVec L d 0 then
          tildeA (reflectAxisZeroSite L d v) (reflectAxisZeroSite L d u)
        else if u = v + unitVec L d 0 ∧ v ≠ u + unitVec L d 0 then
          -tildeA (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v)
        else tildeA (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v) else 0 := by rfl

theorem literalEq552LeftGaugeField_apply (L d : ℕ) [NeZero d] (tildeA : GaugeField L d)
    (u v : Site L d) :
    literalEq552LeftGaugeField L d tildeA u v =
      if IsLeftHalfSite L d u ∧ IsLeftHalfSite L d v then tildeA u v
      else if ¬ IsLeftHalfSite L d u ∧ ¬ IsLeftHalfSite L d v then
        if v = u + unitVec L d 0 ∧ u ≠ v + unitVec L d 0 then
          tildeA (reflectAxisZeroSite L d v) (reflectAxisZeroSite L d u)
        else if u = v + unitVec L d 0 ∧ v ≠ u + unitVec L d 0 then
          -tildeA (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v)
        else tildeA (reflectAxisZeroSite L d u) (reflectAxisZeroSite L d v) else 0 := by rfl

theorem literalEq552LeftGaugeField_right_add_unitVec_zero (L d : ℕ) (hL : 2 ≤ L) [NeZero d]
    (tildeA : GaugeField L d) {y : Site L d} (hy : ¬ IsLeftHalfSite L d y)
    (hy1 : ¬ IsLeftHalfSite L d (y + unitVec L d 0)) :
    literalEq552LeftGaugeField L d tildeA y (y + unitVec L d 0) =
      tildeA (reflectAxisZeroSite L d (y + unitVec L d 0)) (reflectAxisZeroSite L d y) := by
  have hne : y ≠ (y + unitVec L d 0) + unitVec L d 0 := fun h ↦ by
    have h0 := congrFun h 0; simp only [Pi.add_apply, unitVec_apply, ↓reduceIte] at h0
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 (2 * L)).mp
      (by simpa using show (2 : ZMod (2 * L)) = 0 by linear_combination -h0)); omega
  rw [literalEq552LeftGaugeField_apply, ite_eq_right fun h ↦ absurd h.1 hy,
    ite_eq_left ⟨hy, hy1⟩, ite_eq_left ⟨rfl, hne⟩]

theorem literalEq552LeftGaugeField_right_add_unitVec_pos (L d : ℕ) [NeZero L] [NeZero d]
    (tildeA : GaugeField L d) {y : Site L d} {i : Fin d} (hi : 0 < i)
    (hy : ¬ IsLeftHalfSite L d y) :
    literalEq552LeftGaugeField L d tildeA y (y + unitVec L d i) =
      tildeA (reflectAxisZeroSite L d y) (reflectAxisZeroSite L d (y + unitVec L d i)) := by
  have hy1 := mt (isLeftHalfSite_add_unitVec_pos_iff L d y hi).mp hy
  have h0i : (y + unitVec L d i) 0 = y 0 := by simp [unitVec_apply, (ne_of_gt hi).symm]
  have hne : ∀ {a b : Site L d}, a 0 = b 0 → a ≠ b + unitVec L d 0 := fun hab h ↦
    zmod_one_ne_zero (L := L) <| by
      have h' := congrFun h 0; simp only [Pi.add_apply, unitVec_apply, ↓reduceIte, hab] at h'
      linear_combination -h'
  rw [literalEq552LeftGaugeField_apply, ite_eq_right fun h ↦ absurd h.1 hy,
    ite_eq_left ⟨hy, hy1⟩, ite_eq_right fun h ↦ hne h0i h.1, ite_eq_right fun h ↦ hne h0i.symm h.1]

private theorem createOp_empty_left {L d : ℕ} [NeZero L] (x : Site L d) (σ : Spin)
    (s : FockState L d) : createOp L d x σ ∅ s = 0 := by
  have hre := congrArg Complex.re (by
    rw [conjTranspose_createOp, ← numberOp_def, numberOp_eq_diagonal, Matrix.diagonal_apply]
    simp : (createOp L d x σ * (createOp L d x σ)ᴴ) ∅ ∅ = 0)
  rw [Matrix.mul_apply, Complex.re_sum, Complex.zero_re] at hre
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre s (Finset.mem_univ s)))

private theorem mul_annihilateOp_entry_empty {L d : ℕ} [NeZero L] (M : FockOp L d)
    (x : Site L d) (σ : Spin) (r : FockState L d) : (M * annihilateOp L d x σ) r ∅ = 0 := by
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun s _ ↦ by
    rw [show annihilateOp L d x σ s ∅ = 0 by
      simpa [← conjTranspose_createOp, Matrix.conjTranspose_apply] using
        congrArg star (createOp_empty_left x σ s), mul_zero]

private theorem cexp_I_pi2_sub {s : ℝ} (hs : s ^ 2 = 1) :
    Complex.exp (I * (s * -(Real.pi / 2) : ℂ)) -
        Complex.exp (I * (s * (Real.pi / 2) : ℂ)) = -2 * I * (s : ℂ) ∧
      Complex.exp (-I * (s * -(Real.pi / 2) : ℂ)) -
        Complex.exp (-I * (s * (Real.pi / 2) : ℂ)) = 2 * I * (s : ℂ) := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
    simp [Complex.exp_neg, mul_comm I, Complex.exp_pi_div_two_mul_I, inv_I] <;> constructor <;> ring

/-- Counterexample to the literal unflipped axis-$0$ orientation in Equation (5.52) of
`main.tex`: for every $L \ge 2$, $d \ge 1$, $\kappa \ne 0$, and $g \in \mathbb{R}$, there exists a
classical gauge field $\tilde{A}$ such that $\vartheta(\grave{H}_-^{(\Lambda)}(\tilde{A})) \ne
\grave{H}_+^{(\Lambda)}(\tilde{A}_{\mathrm{lit}}^-)$. -/
theorem exists_eq_552_literal_counterexample (L d : ℕ) [NeZero L] (hL : 2 ≤ L) [NeZero d]
    {κ : ℝ} (hκ : κ ≠ 0) (g : ℝ) :
    ∃ tildeA : GaugeField L d,
      realReflection L d (graveLeftHamiltonian L d κ g tildeA) ≠
        graveRightHamiltonian L d κ g (literalEq552LeftGaugeField L d tildeA) := by
  let e0 : Site L d := unitVec L d 0
  have he0_ne : -e0 ≠ (0 : Site L d) := fun h ↦
    zmod_one_ne_zero (L := L) (by simpa [e0, unitVec_apply] using congrFun h 0)
  let tildeA : GaugeField L d :=
    { toFun := fun u v ↦ if u = -e0 ∧ v = 0 then Real.pi / 2
        else if u = 0 ∧ v = -e0 then -(Real.pi / 2) else 0
      map_swap' := fun u v ↦ by
        by_cases h1 : u = -e0 ∧ v = 0 <;> by_cases h2 : v = -e0 ∧ u = 0
        · exact absurd (h2.1.symm.trans h1.2) he0_ne
        · rcases h1 with ⟨rfl, rfl⟩; simp [he0_ne, he0_ne.symm]
        · rcases h2 with ⟨rfl, rfl⟩; simp [he0_ne, he0_ne.symm]
        · simp only [eq_false h1, eq_false h2, ↓reduceIte, neg_zero,
            eq_false (fun (h : u = 0 ∧ v = -e0) ↦ h2 ⟨h.2, h.1⟩),
            eq_false (fun (h : v = 0 ∧ u = -e0) ↦ h1 ⟨h.2, h.1⟩)] }
  refine ⟨tildeA, fun heq ↦ ?_⟩; rw [realReflection_graveLeftHamiltonian] at heq
  let A1 := reflectLeftGaugeField L d tildeA; let A2 := literalEq552LeftGaugeField L d tildeA
  have hrefl0 : reflectAxisZeroSite L d e0 = 0 := by
    ext j; by_cases hj : j = 0 <;> simp [hj, e0, unitVec_apply]
  have hrefl1 : reflectAxisZeroSite L d (e0 + e0) = -e0 := by
    ext j; by_cases hj : j = 0 <;> simp [hj, e0, unitVec_apply]
  have h1 : zmodCoord L (e0 0) = 1 := (by simp [e0, unitVec_apply] :
    ((1 : ℤ) : ZMod (2 * L)) = e0 0) ▸ zmodCoord_intCast_of_mem_Icc L ⟨by omega, by omega⟩
  have he0_not_left : ¬ IsLeftHalfSite L d e0 := by rw [isLeftHalfSite_iff, h1]; omega
  have he02_not_left : ¬ IsLeftHalfSite L d (e0 + e0) := by
    rw [isLeftHalfSite_iff, zmodCoord_add_unitVec_zero (by omega), h1]; omega
  have h0_left : IsLeftHalfSite L d 0 := by rw [isLeftHalfSite_iff]; simp [zmodCoord_def]
  have hA_zero : ∀ a b : Site L d, a ≠ 0 → b ≠ 0 → tildeA a b = 0 := fun a b ha hb ↦ by
    change (if a = -e0 ∧ b = 0 then _ else if a = 0 ∧ b = -e0 then _ else 0) = 0
    split_ifs with h1 h2 <;> [exact absurd h1.2 hb; exact absurd h2.1 ha; rfl]
  have hdiff : graveRightHamiltonian L d κ g A1 - graveRightHamiltonian L d κ g A2 =
      ∑ σ : Spin, (graveHopTerm0 L d κ σ A1 e0 - graveHopTerm0 L d κ σ A2 e0) := by
    rw [graveRightHamiltonian_def, graveRightHamiltonian_def, add_sub_add_comm, sub_self,
      add_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_single e0 (fun y hy hne ↦ ?_) fun h ↦ absurd
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0_not_left, he02_not_left⟩) h)
      (Finset.sum_eq_zero fun i hi ↦ ?_)).trans (add_zero _)
    · have hym := (Finset.mem_filter.mp hy).2
      have hne1 : reflectAxisZeroSite L d y ≠ 0 := fun h ↦
        hne (reflectAxisZeroSite_injective L d (h.trans hrefl0.symm))
      have hne2 : reflectAxisZeroSite L d (y + e0) ≠ 0 := fun h ↦ hym.1 <| add_right_cancel
        ((reflectAxisZeroSite_injective L d (h.trans hrefl0.symm)).trans
          (zero_add e0).symm) ▸ h0_left
      rw [graveHopTerm0_def, graveHopTerm0_def,
        reflectLeftGaugeField_right L d tildeA (not_isLeftHalf_iff.mp hym.1)
          (not_isLeftHalf_iff.mp hym.2),
        literalEq552LeftGaugeField_right_add_unitVec_zero L d hL tildeA hym.1 hym.2,
        hA_zero _ _ hne1 hne2, hA_zero _ _ hne2 hne1, sub_self]
    · rw [← Finset.sum_sub_distrib]; refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hiy := (Finset.mem_filter.mp hi).2; have hy' := (Finset.mem_filter.mp hy).2
      rw [graveHopTermPos_def, graveHopTermPos_def,
        reflectLeftGaugeField_right L d tildeA (not_isLeftHalf_iff.mp hy')
          (not_isLeftHalf_iff.mp (mt (isLeftHalfSite_add_unitVec_pos_iff L d y hiy).mp hy')),
        literalEq552LeftGaugeField_right_add_unitVec_pos L d tildeA hiy hy', sub_self]
  have hA1_val : A1 e0 (e0 + e0) = -(Real.pi / 2) := by
    rw [reflectLeftGaugeField_right L d tildeA (not_isLeftHalf_iff.mp he0_not_left)
      (not_isLeftHalf_iff.mp he02_not_left), hrefl0, hrefl1]
    dsimp only [tildeA]; rw [ite_eq_right fun h ↦ he0_ne h.1.symm, ite_eq_left ⟨rfl, rfl⟩]
  have hA2_val : A2 e0 (e0 + e0) = Real.pi / 2 := by
    rw [literalEq552LeftGaugeField_right_add_unitVec_zero L d hL tildeA
      he0_not_left he02_not_left, hrefl0, hrefl1]
    dsimp only [tildeA]; rw [ite_eq_left ⟨rfl, rfl⟩]
  have hθ0 : thetaPhase L d 0 e0 = 0 := by rw [thetaPhase_axis_zero, h1, ite_eq_right (by omega)]
  have hterm : ∀ σ : Spin, graveHopTerm0 L d κ σ A1 e0 - graveHopTerm0 L d κ σ A2 e0 =
      (2 * (κ : ℂ) * (spinSublatticeSign L d e0 σ : ℂ)) •
        (createOp L d e0 σ * createOp L d (e0 + e0) σ -
          annihilateOp L d e0 σ * annihilateOp L d (e0 + e0) σ) := fun σ ↦ by
    obtain ⟨hs1, hs2⟩ := cexp_I_pi2_sub (s := spinSublatticeSign L d e0 σ) (by
      rw [spinSublatticeSign_def, mul_pow, sublatticeSign_sq, spinSign_sq, mul_one])
    have hI : ∀ c z : ℂ, (I * (κ : ℂ)) * (c * I * z) = (-c) * (κ : ℂ) * z := fun c z ↦ by
      linear_combination c * (κ : ℂ) * z * I_sq
    rw [graveHopTerm0_def, graveHopTerm0_def, hθ0, zpow_zero, one_smul, one_smul,
      hA1_val, hA2_val, ← smul_sub, add_sub_add_comm, ← sub_smul, ← sub_smul]
    push_cast; rw [hs1, hs2, smul_add, smul_smul, smul_smul, hI (-2), hI 2, neg_neg,
      neg_mul, neg_mul, neg_smul, ← sub_eq_add_neg, ← smul_sub]
  simp_rw [hterm] at hdiff
  let T : FockOp L d := annihilateOp L d (e0 + e0) .up * annihilateOp L d e0 .up
  have hT0 : (T * (graveRightHamiltonian L d κ g A1 - graveRightHamiltonian L d κ g A2)) ∅ ∅ =
      0 := by rw [sub_eq_zero.mpr heq, Matrix.mul_zero, Matrix.zero_apply]
  have hTeval : (T * ∑ σ : Spin, (2 * (κ : ℂ) * (spinSublatticeSign L d e0 σ : ℂ)) •
      (createOp L d e0 σ * createOp L d (e0 + e0) σ -
        annihilateOp L d e0 σ * annihilateOp L d (e0 + e0) σ)) ∅ ∅ = -2 * (κ : ℂ) := by
    have he0_ne_sum : e0 ≠ e0 + e0 :=
      IsNearestNeighbor.ne ((isNearestNeighbor_iff _ _).mpr ⟨0, Or.inl rfl⟩)
    have hann : ∀ σ, (T * (annihilateOp L d e0 σ * annihilateOp L d (e0 + e0) σ)) ∅ ∅ = 0 :=
      fun σ ↦ by rw [← Matrix.mul_assoc]; exact mul_annihilateOp_entry_empty _ (e0 + e0) σ ∅
    have hdown : (T * (createOp L d e0 .down * createOp L d (e0 + e0) .down)) ∅ ∅ = 0 := by
      dsimp only [T]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (annihilateOp L d e0 .up),
        annihilateOp_mul_createOp_of_ne L d (by simp), Matrix.neg_mul, Matrix.mul_neg,
        Matrix.mul_assoc, annihilateOp_mul_createOp_of_ne L d (by simp), Matrix.mul_neg,
        Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact mul_annihilateOp_entry_empty _ e0 .up ∅
    have hup : (T * (createOp L d e0 .up * createOp L d (e0 + e0) .up)) ∅ ∅ = 1 := by
      have hc : ∀ y : Site L d, annihilateOp L d y .up * createOp L d y .up =
          1 - createOp L d y .up * annihilateOp L d y .up := fun y ↦
        eq_sub_of_add_eq (by simpa using annihilateOp_mul_createOp_add_swap L d y y .up .up)
      have hce : ∀ M : FockOp L d, (createOp L d (e0 + e0) .up * M) ∅ ∅ = 0 := fun M ↦ by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun s _ ↦ by
          rw [createOp_empty_left, zero_mul]
      dsimp only [T]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (annihilateOp L d e0 .up), hc e0,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
        annihilateOp_mul_createOp_of_ne L d (by simp [he0_ne_sum]), Matrix.mul_neg,
        sub_neg_eq_add, Matrix.mul_add, ← Matrix.mul_assoc, hc (e0 + e0), Matrix.add_apply,
        Matrix.sub_apply, Matrix.one_apply_eq, hce, sub_zero]
      simp only [← Matrix.mul_assoc, mul_annihilateOp_entry_empty, add_zero]
    have hsign : spinSublatticeSign L d e0 .up = -1 := by
      rw [spinSublatticeSign_def, show e0 = 0 + unitVec L d 0 by simp [e0],
        sublatticeSign_add_unitVec, sublatticeSign_def, siteCoordSum_def,
        Finset.sum_eq_zero (fun i _ ↦ by simp [zmodCoord_def]), zpow_zero, spinSign_up]; ring
    rw [Matrix.mul_sum, Matrix.sum_apply, sum_spin]
    simp only [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_sub, Matrix.sub_apply,
      smul_eq_mul, hann, sub_zero, hdown, hup, hsign]
    push_cast; ring
  rw [hdiff, hTeval] at hT0
  exact hκ (by exact_mod_cast show (κ : ℂ) = 0 by linear_combination -hT0 / 2)

end Papers.arxiv_2205_00835
