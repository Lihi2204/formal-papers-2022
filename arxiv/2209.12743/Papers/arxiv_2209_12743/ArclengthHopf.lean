module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misha Bialy, "Effective rigidity away from the boundary for centrally-symmetric billiards",
arXiv:2209.12743, https://arxiv.org/abs/2209.12743 (published in Ergodic Theory and Dynamical
Systems, https://doi.org/10.1017/etds.2023.70). Original paper copyright (c) 2022 Misha Bialy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Dynamics.Billiard.JacobiHopf
public import Papers.arxiv_2209_12743.ArclengthSecondVariation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Papers.arxiv_2209_12743.ArclengthSymplectic

/-!
# Positive Jacobi Fields, Arclength E. Hopf Function, and Conjugate-Point Maximality

This module constructs strictly positive discrete Jacobi fields on locally maximizing orbits via
E. Hopf's Riccati slope function, develops the shift invariance, backward Green Riccati slopes,
and E. Hopf slope function $\omega_L$ for the chord-length generating function $L(s, s_1)$, and
proves the connected no-conjugate-points criterion for `IsLocallyMaxOrbitL` with respect to the
$\{s = \mathrm{const}\}$ vertical foliation in Misha Bialy's paper *Effective rigidity away from
the boundary for centrally-symmetric billiards* (`arXiv:2209.12743`).

## Main declarations

- `Papers.arxiv_2209_12743.exists_pos_jacobiField_of_isLocallyMaxOrbit`
- `Papers.arxiv_2209_12743.isLocallyMaxOrbitL_billiardMap_iff`,
  `Papers.arxiv_2209_12743.isLocallyMaxOrbitL_billiardMapInv_iff`,
  `Papers.arxiv_2209_12743.chordJacobiQuadForm_billiardMap`
- `Papers.arxiv_2209_12743.chordGreenSlope_add_L11_neg`,
  `Papers.arxiv_2209_12743.chordGreenSlope_strictMono`,
  `Papers.arxiv_2209_12743.chordHopfOmega`,
  `Papers.arxiv_2209_12743.chordHopfOmega_lt_neg_L11_and_riccati`,
  `Papers.arxiv_2209_12743.exists_pos_chordJacobiField_of_isLocallyMaxOrbitL`
- `Papers.arxiv_2209_12743.isLocallyMaxOrbitL_of_connected_no_arclengthConjugate`
-/

public section

namespace Papers.arxiv_2209_12743

open Filter Function Set Topology
open scoped ContDiff

/-! ### Part 1: Positive Jacobi Fields from Riccati Solutions -/

private lemma orbit_mem_of_invariant (γ : Geometry.SupportConvexCurve) {S : Set (ℝ × ℝ)}
    (hT : ∀ z ∈ S, Dynamics.billiardMap γ.h z ∈ S)
    (hTi : ∀ z ∈ S, Dynamics.billiardMapInv γ.h z ∈ S)
    {z : ℝ × ℝ} (hzP : z ∈ Dynamics.billiardPhaseSpace γ.h) (hzS : z ∈ S) (n : ℤ) :
    Dynamics.billiardOrbit γ.h z n ∈ S := by
  induction n using Int.induction_on with
  | zero => simpa using hzS
  | succ k ih =>
    rw [Dynamics.billiardOrbit_add_one γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hzP]
    exact hT _ ih
  | pred k ih =>
    rw [Dynamics.billiardOrbit_sub_one γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hzP]
    exact hTi _ ih

private lemma exists_pos_sequence_of_riccati {aL aR b om : ℤ → ℝ}
    (hb : ∀ n : ℤ, 0 < b n) (hd : ∀ n : ℤ, om n + aL n < 0)
    (hric : ∀ n : ℤ, om (n + 1) = aR n - b n ^ 2 / (om n + aL n)) :
    ∃ u : ℤ → ℝ, (∀ n : ℤ, 0 < u n) ∧
      ∀ n : ℤ, b (n - 1) * u (n - 1) + (aR (n - 1) + aL n) * u n + b n * u (n + 1) = 0 := by
  let lam : ℤ → ℝ := fun n ↦ -(om n + aL n) / b n
  have hlam : ∀ n : ℤ, 0 < lam n := fun n ↦ div_pos (neg_pos.mpr (hd n)) (hb n)
  let uPos : ℕ → ℝ := fun k ↦ ∏ i ∈ Finset.range k, lam i
  let uNeg : ℕ → ℝ := fun k ↦ (∏ i ∈ Finset.range k, lam (-((i + 1 : ℕ) : ℤ)))⁻¹
  let u : ℤ → ℝ := fun n ↦ if 0 ≤ n then uPos n.toNat else uNeg (-n).toNat
  have hu_pos : ∀ n : ℤ, 0 < u n := fun n ↦ by
    dsimp only [u]; split_ifs
    · exact Finset.prod_pos fun i _ ↦ hlam i
    · exact inv_pos.mpr (Finset.prod_pos fun i _ ↦ hlam _)
  have hu_step : ∀ n : ℤ, u (n + 1) = lam n * u n := fun n ↦ by
    rcases Int.lt_trichotomy n (-1) with hlt | rfl | hgt
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 2 : ℕ) : ℤ) := ⟨(-n - 2).toNat, by omega⟩
      dsimp only [u, uNeg]; split_ifs <;> try omega
      rw [show (-(-((k + 2 : ℕ) : ℤ) + 1)).toNat = k + 1 by omega,
        show (- -((k + 2 : ℕ) : ℤ)).toNat = k + 2 by omega,
        show k + 2 = (k + 1) + 1 from rfl, Finset.prod_range_succ _ (k + 1), mul_inv,
        show -((k + 1 + 1 : ℕ) : ℤ) = -((k + 2 : ℕ) : ℤ) by omega]
      field_simp [(hlam _).ne']
    · dsimp only [u, uPos, uNeg]; split_ifs <;> try omega
      rw [show (-1 + 1 : ℤ).toNat = 0 by omega, show (-(-1 : ℤ)).toNat = 1 by omega,
        Finset.prod_range_zero, Finset.prod_range_one, Nat.zero_add, Nat.cast_one]
      exact (mul_inv_cancel₀ (hlam (-1)).ne').symm
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
      dsimp only [u, uPos]; split_ifs <;> try omega
      rw [show ((k : ℤ) + 1).toNat = k + 1 by omega, Int.toNat_natCast, Finset.prod_range_succ,
        mul_comm]
  refine ⟨u, hu_pos, fun n ↦ ?_⟩
  have hnext : b n * u (n + 1) = -(om n + aL n) * u n := by
    rw [hu_step n]; dsimp only [lam]; field_simp [(hb n).ne']
  have hprev : b (n - 1) * u (n - 1) = (om n - aR (n - 1)) * u n := by
    have hprev_step := (sub_add_cancel n 1 ▸ hu_step (n - 1))
    have hric_prev := (sub_add_cancel n 1 ▸ hric (n - 1))
    have hu_eq : u (n - 1) = u n / lam (n - 1) := eq_div_of_mul_eq (hlam (n - 1)).ne' (by linarith)
    rw [hu_eq, hric_prev]; dsimp only [lam]
    field_simp [(hd (n - 1)).ne, (hb (n - 1)).ne']; ring
  linarith

/-- Every locally maximizing orbit in `Dynamics.locallyMaxSet γ.h` admits a strictly positive
discrete $S$-Jacobi field. -/
theorem exists_pos_jacobiField_of_isLocallyMaxOrbit (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.locallyMaxSet γ.h) :
    ∃ u : ℤ → ℝ, (∀ n : ℤ, 0 < u n) ∧ Dynamics.IsJacobiField γ.h z u := by
  have hz_max := orbit_mem_of_invariant γ
    (fun _ hw ↦ (Dynamics.isLocallyMaxOrbit_billiardMap_iff
      γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos _).mpr hw)
    (fun _ hw ↦ (Dynamics.isLocallyMaxOrbit_billiardMapInv_iff
      γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos _).mpr hw) hz.1 hz
  have hric (n : ℤ) :=
    Dynamics.billiardOrbit_add_one γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz.1 n ▸
      Dynamics.hopfOmega_lt_neg_S11_and_riccati
        γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos (hz_max n)
  obtain ⟨u, hu_pos, hu_eq⟩ := exists_pos_sequence_of_riccati
    (fun n ↦ Dynamics.billiardS12_pos γ.contDiff_h γ.radiusOfCurvature_pos (hz_max n).1)
    (fun n ↦ (hric n).1) (fun n ↦ (hric n).2)
  refine ⟨u, hu_pos, fun n ↦ ?_⟩
  simpa [Dynamics.jacobiOff_apply, Dynamics.jacobiDiag_apply] using hu_eq n

/-! ### Part 2: Shift Invariance and E. Hopf Riccati Machinery for `L` -/

private lemma billiardMap_mem_phaseSpace_iff (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    Dynamics.billiardMap γ.h z ∈ Dynamics.billiardPhaseSpace γ.h ↔
      z ∈ Dynamics.billiardPhaseSpace γ.h := by
  refine ⟨fun hTz ↦ ?_, fun hz ↦ (Dynamics.bijOn_billiardMap
    γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).mapsTo hz⟩
  by_contra hz
  have hno : ¬ ∃ δ ∈ Ioo 0 Real.pi,
      Dynamics.bmMomentumP (γ.h (z.2 + δ)) (deriv γ.h (z.2 + δ)) δ = z.1 :=
    fun ⟨δ, hδ, hp⟩ ↦ hz <| (by ext <;> [simpa [Dynamics.angularToSymplectic_apply] using hp;
      simp [Dynamics.angularToSymplectic_apply]] :
      Dynamics.angularToSymplectic γ.h (z.2 + δ, δ) = z) ▸
      Dynamics.mapsTo_angularToSymplectic γ.contDiff_h γ.radiusOfCurvature_pos hδ
  have hang : Dynamics.angularOfSymplectic γ.h z = (z.2, 0) := by
    rw [Dynamics.angularOfSymplectic_def, dite_eq_right_of_eq_false (eq_false hno)]
  rw [Dynamics.billiardMap_apply, hang, Dynamics.angularToNextSymplectic_apply,
    Dynamics.mem_billiardPhaseSpace_iff] at hTz
  simp [Dynamics.bmMomentumPPrime_apply] at hTz

private lemma billiardMapInv_mem_phaseSpace_iff (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    Dynamics.billiardMapInv γ.h z ∈ Dynamics.billiardPhaseSpace γ.h ↔
      z ∈ Dynamics.billiardPhaseSpace γ.h := by
  refine ⟨fun hTz ↦ ?_, fun hz ↦ (Dynamics.bijOn_billiardMapInv
    γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).mapsTo hz⟩
  by_contra hz
  have hno : ¬ ∃ δ ∈ Ioo 0 Real.pi,
      Dynamics.bmMomentumPPrime (γ.h (z.2 - δ)) (deriv γ.h (z.2 - δ)) δ = z.1 :=
    fun ⟨δ, hδ, hp⟩ ↦ hz <| (by ext <;> [simpa [Dynamics.angularToNextSymplectic_apply] using hp;
      simp [Dynamics.angularToNextSymplectic_apply]] :
      Dynamics.angularToNextSymplectic γ.h (z.2 - δ, δ) = z) ▸
      Dynamics.mapsTo_angularToNextSymplectic γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hδ
  have hang : Dynamics.angularOfNextSymplectic γ.h z = (z.2, 0) := by
    rw [Dynamics.angularOfNextSymplectic_def, dite_eq_right_of_eq_false (eq_false hno)]
  rw [Dynamics.billiardMapInv_apply, hang, Dynamics.angularToSymplectic_apply,
    Dynamics.mem_billiardPhaseSpace_iff] at hTz
  simp [Dynamics.bmMomentumP_apply] at hTz

private lemma isLocallyMaxOrbitL_iff_forall_nonpos (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} :
    IsLocallyMaxOrbitL γ z ↔
      z ∈ Dynamics.billiardPhaseSpace γ.h ∧
        ∀ (M : ℤ) (K : ℕ) (v : Fin K → ℝ), chordJacobiQuadForm γ z M K v ≤ 0 :=
  ⟨fun hz ↦ ⟨hz.1, chordJacobiQuadForm_nonpos_of_isLocallyMaxOrbitL hz⟩,
    fun ⟨hz, hnonpos⟩ ↦ isLocallyMaxOrbitL_of_forall_chordJacobiQuadForm_neg hz
      fun _ _ hK _ hv ↦ chordJacobiQuadForm_neg_of_forall_nonpos hz hnonpos _ hK hv⟩

/-- Index-shift identity for `chordJacobiQuadForm` under `Dynamics.billiardMap`. -/
theorem chordJacobiQuadForm_billiardMap (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) (M : ℤ) (K : ℕ) (v : Fin K → ℝ) :
    chordJacobiQuadForm γ (Dynamics.billiardMap γ.h z) M K v =
      chordJacobiQuadForm γ z (M + 1) K v := by
  simp only [chordJacobiQuadForm_def, chordJacobiDiag_apply, chordJacobiOff_apply,
    Dynamics.billiardOrbit_billiardMap γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [show M + 1 + (i : ℕ) - 1 + 1 = M + 1 + 1 + (i : ℕ) - 1 by ring,
      show M + 1 + (i : ℕ) + 1 = M + 1 + 1 + (i : ℕ) by ring]
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [show M + 1 + (i : ℕ) + 1 = M + 1 + 1 + (i : ℕ) by ring]

/-- Invariance of `IsLocallyMaxOrbitL` under `Dynamics.billiardMap`. -/
theorem isLocallyMaxOrbitL_billiardMap_iff (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    IsLocallyMaxOrbitL γ (Dynamics.billiardMap γ.h z) ↔ IsLocallyMaxOrbitL γ z := by
  rw [isLocallyMaxOrbitL_iff_forall_nonpos, isLocallyMaxOrbitL_iff_forall_nonpos,
    billiardMap_mem_phaseSpace_iff]
  refine and_congr_right fun hz ↦ ?_
  simp_rw [chordJacobiQuadForm_billiardMap γ hz]
  exact ⟨fun h1 M K v ↦ by simpa using h1 (M - 1) K v, fun h1 M K v ↦ h1 (M + 1) K v⟩

/-- Invariance of `IsLocallyMaxOrbitL` under `Dynamics.billiardMapInv`. -/
theorem isLocallyMaxOrbitL_billiardMapInv_iff (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    IsLocallyMaxOrbitL γ (Dynamics.billiardMapInv γ.h z) ↔ IsLocallyMaxOrbitL γ z := by
  by_cases hz : z ∈ Dynamics.billiardPhaseSpace γ.h
  · rw [← isLocallyMaxOrbitL_billiardMap_iff γ (Dynamics.billiardMapInv γ.h z),
      Dynamics.billiardMap_billiardMapInv γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz]
  · have hz' := mt (billiardMapInv_mem_phaseSpace_iff γ z).mp hz
    exact ⟨fun h1 ↦ (hz' h1.1).elim, fun h1 ↦ (hz h1.1).elim⟩

private lemma chordJacobiQuadForm_smul (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ)
    (M : ℤ) (K : ℕ) (c : ℝ) (v : Fin K → ℝ) :
    chordJacobiQuadForm γ z M K (c • v) = c ^ 2 * chordJacobiQuadForm γ z M K v := by
  simp only [chordJacobiQuadForm_def, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> ring

private lemma chordGreenSlope_quadForm_witness (γ : Geometry.SupportConvexCurve) :
    ∀ (k : ℕ) {z : ℝ × ℝ}, z ∈ locallyMaxSetL γ →
      ∃ v : Fin (k + 1) → ℝ, v (Fin.last k) = 1 ∧
        chordJacobiQuadForm γ z (-((k + 1 : ℕ) : ℤ)) (k + 1) v =
          chordGreenSlope γ k z + chordL11 γ z := by
  intro k; induction k with
  | zero =>
    intro z _
    refine ⟨fun _ ↦ 1, rfl, ?_⟩
    rw [chordJacobiQuadForm_one_len, show -((0 + 1 : ℕ) : ℤ) + 1 = 0 by ring, chordJacobiDiag_apply,
      show (0 : ℤ) - 1 = -((1 : ℕ) : ℤ) by ring, Dynamics.billiardOrbit_neg_natCast,
      Dynamics.billiardOrbit_zero, Function.iterate_one, chordGreenSlope_zero]; ring
  | succ k ih =>
    intro z hz
    set z' := Dynamics.billiardMapInv γ.h z
    have hz'_max : z' ∈ locallyMaxSetL γ := (isLocallyMaxOrbitL_billiardMapInv_iff γ z).mpr hz
    obtain ⟨u, hu_last, hu_Q⟩ := ih hz'_max
    have hd_neg : chordGreenSlope γ k z' + chordL11 γ z' < 0 := by
      rw [← hu_Q]
      exact chordJacobiQuadForm_neg_of_forall_nonpos hz'_max.1
        (chordJacobiQuadForm_nonpos_of_isLocallyMaxOrbitL hz'_max)
        (-((k + 1 : ℕ) : ℤ)) (Nat.succ_pos k) fun h0 ↦ by simp [h0] at hu_last
    set d := chordGreenSlope γ k z' + chordL11 γ z'
    set b := chordL12 γ z'
    set t := -b / d
    let v : Fin (k + 2) → ℝ := fun r ↦ if hr : (r : ℕ) < k + 1 then t * u ⟨r, hr⟩ else 1
    refine ⟨v, by simp [v], ?_⟩
    rw [chordJacobiQuadForm_succ_right]
    have hinit : (fun i : Fin (k + 1) ↦ v (Fin.castSucc i)) = t • u := by
      ext i; dsimp only [v]; split_ifs with hr <;> [simp [smul_eq_mul]; exact absurd i.2 hr]
    have hvk : v ⟨k, by omega⟩ = t := by
      dsimp only [v]; split_ifs with hk <;>
        [simp [show (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k from rfl, hu_last]; omega]
    have hshift : chordJacobiQuadForm γ z (-((k + 2 : ℕ) : ℤ)) (k + 1) (t • u) = t ^ 2 * d := by
      have hTz' := Dynamics.billiardMap_billiardMapInv
        γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz.1
      have hQ := chordJacobiQuadForm_billiardMap γ hz'_max.1 (-((k + 2 : ℕ) : ℤ)) (k + 1) u
      rw [hTz', show -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by omega] at hQ
      rw [chordJacobiQuadForm_smul, hQ, hu_Q]
    have hoff : chordJacobiOff γ z (-((k + 2 : ℕ) : ℤ) + 1 + (k : ℤ)) = b := by
      rw [show -((k + 2 : ℕ) : ℤ) + 1 + (k : ℤ) = -((1 : ℕ) : ℤ) by omega,
        chordJacobiOff_apply, Dynamics.billiardOrbit_neg_natCast, Function.iterate_one]
    have hdiag : chordJacobiDiag γ z (-((k + 2 : ℕ) : ℤ) + 2 + (k : ℤ)) =
        chordL22 γ z' + chordL11 γ z := by
      rw [show -((k + 2 : ℕ) : ℤ) + 2 + (k : ℤ) = 0 by omega, chordJacobiDiag_apply,
        show (0 : ℤ) - 1 = -((1 : ℕ) : ℤ) by ring, Dynamics.billiardOrbit_neg_natCast,
        Dynamics.billiardOrbit_zero, Function.iterate_one]
    rw [hinit, hvk, show v (Fin.last (k + 1)) = 1 by simp [v], hshift, hoff, hdiag,
      chordGreenSlope_succ]
    change t ^ 2 * d + 2 * b * t * 1 + (chordL22 γ z' + chordL11 γ z) * 1 ^ 2 =
      chordL22 γ z' - b ^ 2 / d + chordL11 γ z
    dsimp only [t]; field_simp [hd_neg.ne]; ring

/-- Strict negativity `chordGreenSlope γ k z + chordL11 γ z < 0` on `locallyMaxSetL γ`. -/
theorem chordGreenSlope_add_L11_neg (γ : Geometry.SupportConvexCurve) (k : ℕ) {z : ℝ × ℝ}
    (hz : z ∈ locallyMaxSetL γ) :
    chordGreenSlope γ k z + chordL11 γ z < 0 := by
  obtain ⟨v, hv_last, hv_Q⟩ := chordGreenSlope_quadForm_witness γ k hz
  rw [← hv_Q]
  exact chordJacobiQuadForm_neg_of_forall_nonpos hz.1
    (chordJacobiQuadForm_nonpos_of_isLocallyMaxOrbitL hz)
    (-((k + 1 : ℕ) : ℤ)) (Nat.succ_pos k) fun h0 ↦ by simp [h0] at hv_last

/-- Strict monotonicity of `chordGreenSlope γ · z` on `locallyMaxSetL γ`. -/
theorem chordGreenSlope_strictMono (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ locallyMaxSetL γ) :
    StrictMono (fun k : ℕ ↦ chordGreenSlope γ k z) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  induction k generalizing z with
  | zero =>
    have hz' := (isLocallyMaxOrbitL_billiardMapInv_iff γ z).mpr hz
    have hq := div_neg_of_pos_of_neg (sq_pos_of_pos (chordL12_pos γ hz'.1))
      (chordGreenSlope_add_L11_neg γ 0 hz')
    rw [chordGreenSlope_zero, chordGreenSlope_succ]; linarith
  | succ k ih =>
    set z' := Dynamics.billiardMapInv γ.h z
    have hz' : z' ∈ locallyMaxSetL γ := (isLocallyMaxOrbitL_billiardMapInv_iff γ z).mpr hz
    have hd1 := chordGreenSlope_add_L11_neg γ k hz'
    have hd2 := chordGreenSlope_add_L11_neg γ (k + 1) hz'
    have hrhs := div_pos (mul_pos (sq_pos_of_pos (chordL12_pos γ hz'.1))
      (sub_pos.mpr (ih hz'))) (mul_pos_of_neg_of_neg hd1 hd2)
    rw [chordGreenSlope_succ, chordGreenSlope_succ]
    have hdiff : (chordL22 γ z' - chordL12 γ z' ^ 2 /
          (chordGreenSlope γ (k + 1) z' + chordL11 γ z')) -
        (chordL22 γ z' - chordL12 γ z' ^ 2 / (chordGreenSlope γ k z' + chordL11 γ z')) =
        chordL12 γ z' ^ 2 * (chordGreenSlope γ (k + 1) z' - chordGreenSlope γ k z') /
          ((chordGreenSlope γ k z' + chordL11 γ z') *
            (chordGreenSlope γ (k + 1) z' + chordL11 γ z')) := by
      rw [sub_sub_sub_cancel_left, div_sub_div _ _ hd1.ne hd2.ne]; ring
    linarith

/-- E. Hopf Riccati slope function $\omega_L$ for the chord-length generating function `L`,
defined on `locallyMaxSetL γ` as $\sup_{k \in \mathbb{N}} \omega_{L,k}(z)$ and extended by $0$
outside `locallyMaxSetL γ`. -/
@[expose] noncomputable def chordHopfOmega (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) : ℝ :=
  (locallyMaxSetL γ).indicator (fun w ↦ ⨆ k : ℕ, chordGreenSlope γ k w) z

/-- Definitional unfolding of `chordHopfOmega`. -/
theorem chordHopfOmega_def (γ : Geometry.SupportConvexCurve) (z : ℝ × ℝ) :
    chordHopfOmega γ z =
      (locallyMaxSetL γ).indicator (fun w ↦ ⨆ k : ℕ, chordGreenSlope γ k w) z := rfl

/-- Evaluation of `chordHopfOmega` on `locallyMaxSetL γ`. -/
theorem chordHopfOmega_of_mem {γ : Geometry.SupportConvexCurve} {z : ℝ × ℝ}
    (hz : z ∈ locallyMaxSetL γ) :
    chordHopfOmega γ z = ⨆ k : ℕ, chordGreenSlope γ k z := Set.indicator_of_mem hz _

/-- Vanishing of `chordHopfOmega` outside `locallyMaxSetL γ`. -/
theorem chordHopfOmega_of_not_mem {γ : Geometry.SupportConvexCurve} {z : ℝ × ℝ}
    (hz : z ∉ locallyMaxSetL γ) :
    chordHopfOmega γ z = 0 := by simp [chordHopfOmega_def, hz]

private lemma bddAbove_chordGreenSlope (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ locallyMaxSetL γ) :
    BddAbove (range fun k : ℕ ↦ chordGreenSlope γ k z) :=
  ⟨-chordL11 γ z, by rintro _ ⟨k, rfl⟩; linarith [chordGreenSlope_add_L11_neg γ k hz]⟩

private lemma tendsto_chordGreenSlope_chordHopfOmega (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ locallyMaxSetL γ) :
    Tendsto (fun k : ℕ ↦ chordGreenSlope γ k z) atTop (𝓝 (chordHopfOmega γ z)) := by
  rw [chordHopfOmega_of_mem hz]
  exact tendsto_atTop_ciSup (chordGreenSlope_strictMono γ hz).monotone
    (bddAbove_chordGreenSlope γ hz)

/-- Exact Riccati equation and strict denominator negativity for `chordHopfOmega` on
`locallyMaxSetL γ`. -/
theorem chordHopfOmega_lt_neg_L11_and_riccati (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ locallyMaxSetL γ) :
    chordHopfOmega γ z + chordL11 γ z < 0 ∧
      chordHopfOmega γ (Dynamics.billiardMap γ.h z) =
        chordL22 γ z - chordL12 γ z ^ 2 / (chordHopfOmega γ z + chordL11 γ z) := by
  have hTz_max := (isLocallyMaxOrbitL_billiardMap_iff γ z).mpr hz
  have hinv_Tz :=
    Dynamics.billiardMapInv_billiardMap γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz.1
  have hle0 : chordHopfOmega γ z + chordL11 γ z ≤ 0 := by
    have hsup : chordHopfOmega γ z ≤ -chordL11 γ z := by
      rw [chordHopfOmega_of_mem hz]
      exact ciSup_le fun k ↦ by linarith [chordGreenSlope_add_L11_neg γ k hz]
    linarith
  have hstep_Tz (k : ℕ) : chordGreenSlope γ (k + 1) (Dynamics.billiardMap γ.h z) =
      chordL22 γ z - chordL12 γ z ^ 2 / (chordGreenSlope γ k z + chordL11 γ z) := by
    rw [chordGreenSlope_succ, hinv_Tz]
  have hne0 : chordHopfOmega γ z + chordL11 γ z ≠ 0 := by
    intro hzero; set b := chordL12 γ z; have hb_pos := chordL12_pos γ hz.1
    set M := |chordL22 γ z - chordHopfOmega γ (Dynamics.billiardMap γ.h z)| + 1
    have hε_pos : 0 < b ^ 2 / M := div_pos (sq_pos_of_pos hb_pos) (by positivity)
    obtain ⟨k, hk⟩ := ((tendsto_chordGreenSlope_chordHopfOmega γ hz).eventually
      (Ioo_mem_nhds (sub_lt_self _ hε_pos) (lt_add_of_pos_right _ hε_pos))).exists
    have h3 := div_lt_div_of_pos_left (sq_pos_of_pos hb_pos)
      (neg_pos.mpr (chordGreenSlope_add_L11_neg γ k hz))
      (show -(chordGreenSlope γ k z + chordL11 γ z) < b ^ 2 / M by linarith [hk.1, hzero])
    rw [div_div_cancel₀ (sq_pos_of_pos hb_pos).ne', div_neg] at h3
    have habs := le_abs_self (chordHopfOmega γ (Dynamics.billiardMap γ.h z) - chordL22 γ z)
    rw [abs_sub_comm] at habs
    have hval_le : chordGreenSlope γ (k + 1) (Dynamics.billiardMap γ.h z) ≤
        chordHopfOmega γ (Dynamics.billiardMap γ.h z) := by
      rw [chordHopfOmega_of_mem hTz_max]; exact le_ciSup (bddAbove_chordGreenSlope γ hTz_max) _
    have hstep_k := hstep_Tz k
    linarith
  refine ⟨lt_of_le_of_ne hle0 hne0, ?_⟩
  have htend_rhs : Tendsto
      (fun k : ℕ ↦ chordL22 γ z - chordL12 γ z ^ 2 / (chordGreenSlope γ k z + chordL11 γ z))
      atTop (𝓝 (chordL22 γ z - chordL12 γ z ^ 2 / (chordHopfOmega γ z + chordL11 γ z))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div
      ((tendsto_chordGreenSlope_chordHopfOmega γ hz).add_const (chordL11 γ z)) hne0)
  simp_rw [← hstep_Tz] at htend_rhs
  exact tendsto_nhds_unique
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_chordGreenSlope_chordHopfOmega γ hTz_max)) htend_rhs

/-- Every locally maximizing orbit in `locallyMaxSetL γ` admits a strictly positive discrete
$L$-Jacobi field. -/
theorem exists_pos_chordJacobiField_of_isLocallyMaxOrbitL (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ locallyMaxSetL γ) :
    ∃ w : ℤ → ℝ, (∀ n : ℤ, 0 < w n) ∧ IsChordJacobiField γ z w := by
  have hz_max := orbit_mem_of_invariant γ
    (fun _ hw ↦ (isLocallyMaxOrbitL_billiardMap_iff γ _).mpr hw)
    (fun _ hw ↦ (isLocallyMaxOrbitL_billiardMapInv_iff γ _).mpr hw) hz.1 hz
  have hric (n : ℤ) :=
    Dynamics.billiardOrbit_add_one γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz.1 n ▸
      chordHopfOmega_lt_neg_L11_and_riccati γ (hz_max n)
  obtain ⟨w, hw_pos, hw_eq⟩ := exists_pos_sequence_of_riccati
    (fun n ↦ chordL12_pos γ (hz_max n).1) (fun n ↦ (hric n).1) (fun n ↦ (hric n).2)
  exact ⟨w, hw_pos, fun n ↦ by simpa [chordJacobiOff_apply, chordJacobiDiag_apply] using hw_eq n⟩

/-! ### Part 3: Connected No-Arclength-Conjugate-Points Criterion -/

private noncomputable def chordL1H (γ : Geometry.SupportConvexCurve) (a b : ℝ) : ℝ :=
  deriv (fun t ↦ chordLengthGenFunc γ t b) a

private noncomputable def chordL2H (γ : Geometry.SupportConvexCurve) (a b : ℝ) : ℝ :=
  deriv (fun t ↦ chordLengthGenFunc γ a t) b

private lemma isOpen_chordStripH (γ : Geometry.SupportConvexCurve) :
    IsOpen {p : ℝ × ℝ | p.2 - p.1 ∈ Ioo 0 γ.perimeter} :=
  isOpen_Ioo.preimage (continuous_snd.sub continuous_fst)

private lemma contDiffAt_chordL_pair (γ : Geometry.SupportConvexCurve) {p : ℝ × ℝ}
    (hp : p.2 - p.1 ∈ Ioo 0 γ.perimeter) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ chordLengthGenFunc γ q.1 q.2) p :=
  (contDiffOn_chordLengthGenFunc γ p hp).contDiffAt ((isOpen_chordStripH γ).mem_nhds hp)

private lemma linear_pair_fderiv {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a b : ℝ}
    (h1 : fderiv ℝ F p (1, 0) = a) (h2 : fderiv ℝ F p (0, 1) = b) (u : ℝ × ℝ) :
    fderiv ℝ F p u = a * u.1 + b * u.2 := by
  have hu : u = u.1 • (1, 0) + u.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2]; ring

private lemma fderiv_chordL_pair_apply (γ : Geometry.SupportConvexCurve) {z : ℝ × ℝ}
    (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) :
    let p := (arclengthCoord γ z, arclengthCoord γ (Dynamics.billiardMap γ.h z))
    let F1 : ℝ × ℝ → ℝ := fun q ↦ chordL1H γ q.1 q.2
    let F2 : ℝ × ℝ → ℝ := fun q ↦ chordL2H γ q.1 q.2
    DifferentiableAt ℝ F1 p ∧ DifferentiableAt ℝ F2 p ∧
      (∀ u : ℝ × ℝ, fderiv ℝ F1 p u = chordL11 γ z * u.1 + chordL12 γ z * u.2) ∧
      (∀ u : ℝ × ℝ, fderiv ℝ F2 p u = chordL12 γ z * u.1 + chordL22 γ z * u.2) := by
  set p := (arclengthCoord γ z, arclengthCoord γ (Dynamics.billiardMap γ.h z))
  have hp : p.2 - p.1 ∈ Ioo 0 γ.perimeter := by
    simpa [p, arclengthCoord_apply] using (chord_vec_eq_length_smul_unitTangent γ hz).2.2.1
  have hL := contDiffAt_chordL_pair γ (p := p) hp
  have hcd := hL.fderiv_right (m := 1) (by norm_num)
  have hl1 : ∀ a b : ℝ, HasDerivAt (fun t : ℝ ↦ (t, b)) (1, 0) a :=
    fun a b ↦ (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
  have hl2 : ∀ a b : ℝ, HasDerivAt (fun t : ℝ ↦ (a, t)) (0, 1) b :=
    fun a b ↦ (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
  have hev1 : (fun q : ℝ × ℝ ↦ chordL1H γ q.1 q.2) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2) q (1, 0) := by
    filter_upwards [(isOpen_chordStripH γ).mem_nhds hp] with q hq
    exact (((contDiffAt_chordL_pair γ hq).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      q.1 (hl1 q.1 q.2)).deriv
  have hev2 : (fun q : ℝ × ℝ ↦ chordL2H γ q.1 q.2) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2) q (0, 1) := by
    filter_upwards [(isOpen_chordStripH γ).mem_nhds hp] with q hq
    exact (((contDiffAt_chordL_pair γ hq).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      q.2 (hl2 q.1 q.2)).deriv
  have hF1_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ chordL1H γ q.1 q.2) p :=
    ((hcd.clm_apply contDiffAt_const).congr_of_eventuallyEq hev1).differentiableAt one_ne_zero
  have hF2_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ chordL2H γ q.1 q.2) p :=
    ((hcd.clm_apply contDiffAt_const).congr_of_eventuallyEq hev2).differentiableAt one_ne_zero
  have h11 : fderiv ℝ (fun q : ℝ × ℝ ↦ chordL1H γ q.1 q.2) p (1, 0) = chordL11 γ z :=
    (hF1_diff.hasFDerivAt.comp_hasDerivAt p.1 (hl1 p.1 p.2)).unique (by
      simpa [p, chordL1H, Function.comp_def] using
        hasDerivAt_deriv_chordLengthGenFunc_fst_fst_step γ hz)
  have h12 : fderiv ℝ (fun q : ℝ × ℝ ↦ chordL1H γ q.1 q.2) p (0, 1) = chordL12 γ z :=
    (hF1_diff.hasFDerivAt.comp_hasDerivAt p.2 (hl2 p.1 p.2)).unique (by
      simpa [p, chordL1H, Function.comp_def] using
        hasDerivAt_deriv_chordLengthGenFunc_fst_snd_step γ hz)
  have h22 : fderiv ℝ (fun q : ℝ × ℝ ↦ chordL2H γ q.1 q.2) p (0, 1) = chordL22 γ z :=
    (hF2_diff.hasFDerivAt.comp_hasDerivAt p.2 (hl2 p.1 p.2)).unique (by
      simpa [p, chordL2H, Function.comp_def] using
        hasDerivAt_deriv_chordLengthGenFunc_snd_snd_step γ hz)
  have h21 : fderiv ℝ (fun q : ℝ × ℝ ↦ chordL2H γ q.1 q.2) p (1, 0) = chordL12 γ z := by
    rw [← h12, Filter.EventuallyEq.fderiv_eq hev2, Filter.EventuallyEq.fderiv_eq hev1]
    have hdL1 := (hcd.differentiableAt one_ne_zero).hasFDerivAt
    have hf1 : fderiv ℝ (fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2) q (0, 1))
        p (1, 0) = fderiv ℝ (fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2))
        p (1, 0) (0, 1) := by
      simpa using DFunLike.congr_fun (hdL1.clm_apply (hasFDerivAt_const (0, 1) p)).fderiv (1, 0)
    have hf2 : fderiv ℝ (fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2) q (1, 0))
        p (0, 1) = fderiv ℝ (fderiv ℝ (fun r : ℝ × ℝ ↦ chordLengthGenFunc γ r.1 r.2))
        p (0, 1) (1, 0) := by
      simpa using DFunLike.congr_fun (hdL1.clm_apply (hasFDerivAt_const (1, 0) p)).fderiv (0, 1)
    rw [hf1, hf2]; exact hL.isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)
  exact ⟨hF1_diff, hF2_diff, linear_pair_fderiv h11 h12, linear_pair_fderiv h21 h22⟩

private lemma fderiv_arclengthBirkhoffCoord_generating (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) (V : ℝ × ℝ) :
    let w₀ := fderiv ℝ (arclengthCoord γ) z V
    let w₁ := fderiv ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h z)
      (fderiv ℝ (Dynamics.billiardMap γ.h) z V)
    chordL11 γ z * w₀ + chordL12 γ z * w₁ =
        -(fderiv ℝ (arclengthBirkhoffCoord γ) z V).1 ∧
      chordL12 γ z * w₀ + chordL22 γ z * w₁ =
        (fderiv ℝ (arclengthBirkhoffCoord γ) (Dynamics.billiardMap γ.h z)
          (fderiv ℝ (Dynamics.billiardMap γ.h) z V)).1 := by
  have hU := Dynamics.isOpen_billiardPhaseSpace γ.continuous_h
  have hTz : Dynamics.billiardMap γ.h z ∈ Dynamics.billiardPhaseSpace γ.h :=
    (Dynamics.bijOn_billiardMap γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).mapsTo hz
  have hT_diff : DifferentiableAt ℝ (Dynamics.billiardMap γ.h) z :=
    ((Dynamics.contDiffOn_billiardMap γ.contDiff_h γ.radiusOfCurvature_pos).contDiffAt
      (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hpair : HasFDerivAt
      (fun y : ℝ × ℝ ↦ (arclengthCoord γ y, arclengthCoord γ (Dynamics.billiardMap γ.h y)))
      ((fderiv ℝ (arclengthCoord γ) z).prod
        ((fderiv ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h z)).comp
          (fderiv ℝ (Dynamics.billiardMap γ.h) z))) z :=
    (hasFDerivAt_arclengthCoord γ hz).1.hasFDerivAt.prodMk
      ((hasFDerivAt_arclengthCoord γ hTz).1.hasFDerivAt.comp z hT_diff.hasFDerivAt)
  have hang_cd := Dynamics.contDiffOn_angularOfSymplectic γ.contDiff_h γ.radiusOfCurvature_pos
  have hcos : ∀ {y : ℝ × ℝ}, y ∈ Dynamics.billiardPhaseSpace γ.h →
      DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ (arclengthBirkhoffCoord γ x).1) y := fun {y} hy ↦
    Real.differentiableAt_cos.comp y
      ((hang_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero).snd
  have hΦ1 : ∀ {y : ℝ × ℝ} (hy : y ∈ Dynamics.billiardPhaseSpace γ.h) (u : ℝ × ℝ),
      fderiv ℝ (fun x : ℝ × ℝ ↦ (arclengthBirkhoffCoord γ x).1) y u =
        (fderiv ℝ (arclengthBirkhoffCoord γ) y u).1 := fun {y} hy u ↦
    DFunLike.congr_fun ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp y
      ((hcos hy).prodMk (hasFDerivAt_arclengthCoord γ hy).1).hasFDerivAt).fderiv u
  obtain ⟨hF1_diff, hF2_diff, hF1_fd, hF2_fd⟩ := fderiv_chordL_pair_apply γ hz
  have hev1 : (fun y : ℝ × ℝ ↦ chordL1H γ (arclengthCoord γ y)
      (arclengthCoord γ (Dynamics.billiardMap γ.h y))) =ᶠ[𝓝 z]
      fun y ↦ -(arclengthBirkhoffCoord γ y).1 := by
    filter_upwards [hU.mem_nhds hz] with y hy
    simpa [chordL1H, arclengthBirkhoffCoord_apply] using
      (hasDerivAt_chordLengthGenFunc_fst_step γ hy).deriv
  have hev2 : (fun y : ℝ × ℝ ↦ chordL2H γ (arclengthCoord γ y)
      (arclengthCoord γ (Dynamics.billiardMap γ.h y))) =ᶠ[𝓝 z]
      fun y ↦ (arclengthBirkhoffCoord γ (Dynamics.billiardMap γ.h y)).1 := by
    filter_upwards [hU.mem_nhds hz] with y hy
    simpa [chordL2H, arclengthBirkhoffCoord_apply] using
      (hasDerivAt_chordLengthGenFunc_snd_step γ hy).deriv
  have h1V := DFunLike.congr_fun (((hF1_diff.hasFDerivAt.comp z hpair).congr_of_eventuallyEq
    hev1.symm).unique (hcos hz).hasFDerivAt.neg) V
  have h2V := DFunLike.congr_fun (((hF2_diff.hasFDerivAt.comp z hpair).congr_of_eventuallyEq
    hev2.symm).unique ((hcos hTz).hasFDerivAt.comp z hT_diff.hasFDerivAt)) V
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, neg_apply] at h1V h2V
  rw [hF1_fd, hΦ1 hz] at h1V; rw [hF2_fd, hΦ1 hTz] at h2V
  exact ⟨h1V, h2V⟩

private lemma fderiv_iterate_succ_billiardMap (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h) (n : ℕ) (v : ℝ × ℝ) :
    fderiv ℝ ((Dynamics.billiardMap γ.h)^[n + 1]) z v =
      fderiv ℝ (Dynamics.billiardMap γ.h) ((Dynamics.billiardMap γ.h)^[n] z)
        (fderiv ℝ ((Dynamics.billiardMap γ.h)^[n]) z v) := by
  have hopen := Dynamics.isOpen_billiardPhaseSpace γ.continuous_h
  have hcd_n : ContDiffOn ℝ 1 ((Dynamics.billiardMap γ.h)^[n])
      (Dynamics.billiardPhaseSpace γ.h) := by
    simpa using Dynamics.contDiffOn_billiardOrbit
      γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos (n : ℤ)
  have hdiff_n : DifferentiableAt ℝ ((Dynamics.billiardMap γ.h)^[n]) z :=
    (hcd_n.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
  have hzn : (Dynamics.billiardMap γ.h)^[n] z ∈ Dynamics.billiardPhaseSpace γ.h := by
    simpa using Dynamics.billiardOrbit_mem_phaseSpace
      γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz (n : ℤ)
  have hdiff_T : DifferentiableAt ℝ (Dynamics.billiardMap γ.h)
      ((Dynamics.billiardMap γ.h)^[n] z) :=
    ((Dynamics.contDiffOn_billiardMap γ.contDiff_h γ.radiusOfCurvature_pos).contDiffAt
      (hopen.mem_nhds hzn)).differentiableAt one_ne_zero
  rw [Function.iterate_succ', fderiv_comp z hdiff_T hdiff_n, ContinuousLinearMap.comp_apply]

private lemma chordGreenSlope_eq_arclength_tangent_slope (γ : Geometry.SupportConvexCurve)
    {B : Set (ℝ × ℝ)} (hB_sub : B ⊆ Dynamics.billiardPhaseSpace γ.h)
    (hB_inv : ∀ z ∈ B, Dynamics.billiardMap γ.h z ∈ B ∧ Dynamics.billiardMapInv γ.h z ∈ B)
    (hnoconj : HasNoArclengthConjugatePoints γ B) :
    ∀ (k : ℕ) {z : ℝ × ℝ}, z ∈ B →
      chordGreenSlope γ k ((Dynamics.billiardMap γ.h)^[k + 1] z) =
        (fderiv ℝ (arclengthBirkhoffCoord γ) ((Dynamics.billiardMap γ.h)^[k + 1] z)
            (fderiv ℝ ((Dynamics.billiardMap γ.h)^[k + 1]) z (arclengthVerticalVec γ z))).1 /
          fderiv ℝ (arclengthCoord γ) ((Dynamics.billiardMap γ.h)^[k + 1] z)
            (fderiv ℝ ((Dynamics.billiardMap γ.h)^[k + 1]) z (arclengthVerticalVec γ z)) ∧
      chordGreenSlope γ k z + chordL11 γ z ≠ 0 := by
  have horb {z : ℝ × ℝ} (hz : z ∈ B) (n : ℤ) := orbit_mem_of_invariant γ
    (fun _ h ↦ (hB_inv _ h).1) (fun _ h ↦ (hB_inv _ h).2) (hB_sub hz) hz n
  have hright_inv {z : ℝ × ℝ} (hz : z ∈ B) (m : ℕ) :
      (Dynamics.billiardMap γ.h)^[m] ((Dynamics.billiardMapInv γ.h)^[m] z) = z := by
    induction m generalizing z with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih (hB_inv z hz).2,
        Dynamics.billiardMap_billiardMapInv γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos
          (hB_sub hz)]
  have hconj := (hasNoArclengthConjugatePoints_iff_verticalVec hB_sub).mp hnoconj
  have hslope_rel : ∀ (k : ℕ) {z : ℝ × ℝ}, z ∈ B →
      chordGreenSlope γ k ((Dynamics.billiardMap γ.h)^[k + 1] z) =
        (fderiv ℝ (arclengthBirkhoffCoord γ) ((Dynamics.billiardMap γ.h)^[k + 1] z)
            (fderiv ℝ ((Dynamics.billiardMap γ.h)^[k + 1]) z (arclengthVerticalVec γ z))).1 /
          fderiv ℝ (arclengthCoord γ) ((Dynamics.billiardMap γ.h)^[k + 1] z)
            (fderiv ℝ ((Dynamics.billiardMap γ.h)^[k + 1]) z (arclengthVerticalVec γ z)) := by
    intro k; induction k with
    | zero =>
      intro z hz
      simp only [Nat.zero_add, Function.iterate_one, chordGreenSlope_zero,
        Dynamics.billiardMapInv_billiardMap γ.contDiff_h γ.periodic_h
          γ.radiusOfCurvature_pos (hB_sub hz)]
      have hgen := (fderiv_arclengthBirkhoffCoord_generating γ (hB_sub hz)
        (arclengthVerticalVec γ z)).2
      rw [fderiv_arclengthCoord_arclengthVerticalVec, mul_zero, zero_add] at hgen
      rw [← hgen, mul_div_cancel_right₀ _ (by simpa using hconj z hz 1 le_rfl)]
    | succ k ih =>
      intro z hz
      set y := (Dynamics.billiardMap γ.h)^[k + 1] z
      have hyP : y ∈ Dynamics.billiardPhaseSpace γ.h :=
        hB_sub (by simpa only [Dynamics.billiardOrbit_natCast] using horb hz ((k + 1 : ℕ) : ℤ))
      set Vk := fderiv ℝ ((Dynamics.billiardMap γ.h)^[k + 1]) z (arclengthVerticalVec γ z)
      set wk := fderiv ℝ (arclengthCoord γ) y Vk
      have hwk_ne : wk ≠ 0 := hconj z hz (k + 1) (by omega)
      have hstep_v := fderiv_iterate_succ_billiardMap γ (hB_sub hz) (k + 1)
        (arclengthVerticalVec γ z)
      set wnext := fderiv ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h y)
        (fderiv ℝ (Dynamics.billiardMap γ.h) y Vk)
      have hwnext_ne : wnext ≠ 0 := by
        have h1 := hconj z hz (k + 2) (by omega)
        rwa [Function.iterate_succ_apply' _ (k + 1), hstep_v] at h1
      obtain ⟨hgen1, hgen2⟩ := fderiv_arclengthBirkhoffCoord_generating γ hyP Vk
      have hden_eq : chordL12 γ y * wnext = -(chordGreenSlope γ k y + chordL11 γ y) * wk := by
        change chordL11 γ y * wk + chordL12 γ y * wnext =
          -(fderiv ℝ (arclengthBirkhoffCoord γ) y Vk).1 at hgen1
        rw [show (fderiv ℝ (arclengthBirkhoffCoord γ) y Vk).1 = chordGreenSlope γ k y * wk by
          rw [ih hz, div_mul_cancel₀ _ hwk_ne]] at hgen1
        linarith
      have hb_ne := (chordL12_pos γ hyP).ne'
      have hden_ne : chordGreenSlope γ k y + chordL11 γ y ≠ 0 := fun h0 ↦ by
        rw [h0, neg_zero, zero_mul] at hden_eq
        exact hwnext_ne ((mul_eq_zero.mp hden_eq).resolve_left hb_ne)
      have hwnext_eq : wnext = -(chordGreenSlope γ k y + chordL11 γ y) * wk / chordL12 γ y :=
        eq_div_of_mul_eq hb_ne (by linarith)
      rw [Function.iterate_succ_apply' _ (k + 1), chordGreenSlope_succ,
        Dynamics.billiardMapInv_billiardMap γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hyP,
        hstep_v]
      change chordL22 γ y - chordL12 γ y ^ 2 / (chordGreenSlope γ k y + chordL11 γ y) =
        (fderiv ℝ (arclengthBirkhoffCoord γ) (Dynamics.billiardMap γ.h y)
          (fderiv ℝ (Dynamics.billiardMap γ.h) y Vk)).1 / wnext
      rw [← hgen2, add_div, mul_div_cancel_right₀ _ hwnext_ne, hwnext_eq]
      field_simp [hwnext_ne, hden_ne, hb_ne]; ring
  intro k z hz; refine ⟨hslope_rel k hz, fun h0 ↦ ?_⟩
  set y := (Dynamics.billiardMapInv γ.h)^[k + 1] z
  have hyB : y ∈ B := by
    simpa only [Dynamics.billiardOrbit_neg_natCast] using horb hz (-((k + 1 : ℕ) : ℤ))
  have hyz := hright_inv hz (k + 1)
  have hslope_y := hslope_rel k hyB; rw [hyz] at hslope_y
  set Vk := fderiv ℝ ((Dynamics.billiardMap γ.h)^[k + 1]) y (arclengthVerticalVec γ y)
  set wk := fderiv ℝ (arclengthCoord γ) z Vk
  have hwk_ne : wk ≠ 0 := by have h1 := hconj y hyB (k + 1) (by omega); rwa [hyz] at h1
  have hstep_v := fderiv_iterate_succ_billiardMap γ (hB_sub hyB) (k + 1) (arclengthVerticalVec γ y)
  rw [hyz] at hstep_v
  have hnext_ne : fderiv ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h z)
      (fderiv ℝ (Dynamics.billiardMap γ.h) z Vk) ≠ 0 := by
    have h1 := hconj y hyB (k + 2) (by omega)
    rwa [Function.iterate_succ_apply' _ (k + 1), hyz, hstep_v] at h1
  have hgen1 := (fderiv_arclengthBirkhoffCoord_generating γ (hB_sub hz) Vk).1
  change chordL11 γ z * wk + chordL12 γ z * fderiv ℝ (arclengthCoord γ)
      (Dynamics.billiardMap γ.h z) (fderiv ℝ (Dynamics.billiardMap γ.h) z Vk) =
      -(fderiv ℝ (arclengthBirkhoffCoord γ) z Vk).1 at hgen1
  rw [show (fderiv ℝ (arclengthBirkhoffCoord γ) z Vk).1 = chordGreenSlope γ k z * wk by
    rw [hslope_y, div_mul_cancel₀ _ hwk_ne]] at hgen1
  have hzero : chordL12 γ z * fderiv ℝ (arclengthCoord γ) (Dynamics.billiardMap γ.h z)
      (fderiv ℝ (Dynamics.billiardMap γ.h) z Vk) = 0 := by linear_combination -wk * h0 + hgen1
  exact hnext_ne ((mul_eq_zero.mp hzero).resolve_left (chordL12_pos γ (hB_sub hz)).ne')

private lemma continuousOn_chordCoeffs (γ : Geometry.SupportConvexCurve) :
    ContinuousOn (chordL11 γ) (Dynamics.billiardPhaseSpace γ.h) ∧
      ContinuousOn (chordL12 γ) (Dynamics.billiardPhaseSpace γ.h) ∧
      ContinuousOn (chordL22 γ) (Dynamics.billiardPhaseSpace γ.h) := by
  have hang := (Dynamics.contDiffOn_angularOfSymplectic
    γ.contDiff_h γ.radiusOfCurvature_pos).continuousOn
  have hangT := hang.comp
    (Dynamics.contDiffOn_billiardMap γ.contDiff_h γ.radiusOfCurvature_pos).continuousOn
    (Dynamics.bijOn_billiardMap γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).mapsTo
  have hpt := continuous_iff_continuousAt.mpr fun ψ ↦ (γ.hasDerivAt_point ψ).continuousAt
  have hcurv : Continuous γ.curvature := Geometry.SupportConvexCurve.curvature_def γ ▸
    (γ.continuous_h.add γ.continuous_deriv_deriv_h).inv₀ fun ψ ↦ (γ.radiusOfCurvature_pos ψ).ne'
  have hℓ : ContinuousOn (chordStepLength γ) (Dynamics.billiardPhaseSpace γ.h) := by
    simp only [chordStepLength_def]
    exact ((hpt.comp_continuousOn (continuous_fst.comp_continuousOn hangT)).sub
      (hpt.comp_continuousOn (continuous_fst.comp_continuousOn hang))).norm
  have hℓ_ne : ∀ z ∈ Dynamics.billiardPhaseSpace γ.h, chordStepLength γ z ≠ 0 := fun z hz ↦ by
    rw [chordStepLength_apply]; exact (chord_vec_eq_length_smul_unitTangent γ hz).2.2.2.1.ne'
  have hs0 := Real.continuous_sin.comp_continuousOn (continuous_snd.comp_continuousOn hang)
  have hs1 := Real.continuous_sin.comp_continuousOn (continuous_snd.comp_continuousOn hangT)
  have hk0 := hcurv.comp_continuousOn (continuous_fst.comp_continuousOn hang)
  have hk1 := hcurv.comp_continuousOn (continuous_fst.comp_continuousOn hangT)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [chordL11_def, chordL12_def, chordL22_def]
  · exact ((hs0.pow 2).div hℓ hℓ_ne).sub (hk0.mul hs0)
  · exact (hs0.mul hs1).div hℓ hℓ_ne
  · exact ((hs1.pow 2).div hℓ hℓ_ne).sub (hk1.mul hs1)

private lemma chordJacobiQuadForm_neg_of_chordGreenSlope_neg (γ : Geometry.SupportConvexCurve)
    {z : ℝ × ℝ} (hz : z ∈ Dynamics.billiardPhaseSpace γ.h)
    (hd_neg : ∀ (k : ℕ) (n : ℤ),
      chordGreenSlope γ k (Dynamics.billiardOrbit γ.h z n) +
        chordL11 γ (Dynamics.billiardOrbit γ.h z n) < 0) :
    ∀ (K : ℕ) (M : ℤ) (v : Fin K → ℝ), 1 ≤ K → v ≠ 0 →
      chordJacobiQuadForm γ z M K v < 0 := by
  have hldl : ∀ (k : ℕ) (M : ℤ) (v : Fin (k + 1) → ℝ),
      chordJacobiQuadForm γ z M (k + 1) v ≤
        (chordGreenSlope γ k (Dynamics.billiardOrbit γ.h z (M + 1 + (k : ℤ))) +
          chordL11 γ (Dynamics.billiardOrbit γ.h z (M + 1 + (k : ℤ)))) * v (Fin.last k) ^ 2 ∧
      (chordJacobiQuadForm γ z M (k + 1) v = 0 → v = 0) := by
    intro k; induction k with
    | zero =>
      intro M v
      have h0 : chordJacobiQuadForm γ z M 1 v =
          (chordGreenSlope γ 0 (Dynamics.billiardOrbit γ.h z (M + 1 + (0 : ℤ))) +
            chordL11 γ (Dynamics.billiardOrbit γ.h z (M + 1 + (0 : ℤ)))) *
            v (Fin.last 0) ^ 2 := by
        rw [chordJacobiQuadForm_one_len, add_zero, chordGreenSlope_zero,
          ← Dynamics.billiardOrbit_sub_one
            γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz (M + 1),
          chordJacobiDiag_apply]; rfl
      refine ⟨h0.le, fun hq0 ↦ ?_⟩
      rw [h0] at hq0
      have hv0 := sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hq0).resolve_left (hd_neg 0 (M + 1 + (0 : ℤ))).ne)
      ext i; fin_cases i; exact hv0
    | succ k ih =>
      intro M v
      obtain ⟨hle_prev, hzero_prev⟩ := ih M (fun i ↦ v (Fin.castSucc i))
      set zk := Dynamics.billiardOrbit γ.h z (M + 1 + (k : ℤ))
      set zk1 := Dynamics.billiardOrbit γ.h z (M + 2 + (k : ℤ))
      have hzk_inv : Dynamics.billiardMapInv γ.h zk1 = zk := by
        simpa [zk, zk1, show M + 2 + (k : ℤ) - 1 = M + 1 + (k : ℤ) by ring] using
          (Dynamics.billiardOrbit_sub_one
            γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos hz (M + 2 + (k : ℤ))).symm
      set dk := chordGreenSlope γ k zk + chordL11 γ zk
      set dk1 := chordGreenSlope γ (k + 1) zk1 + chordL11 γ zk1
      set bk := chordJacobiOff γ z (M + 1 + (k : ℤ))
      have hdk_neg : dk < 0 := hd_neg k (M + 1 + (k : ℤ))
      have hdk1_neg : dk1 < 0 := hd_neg (k + 1) (M + 2 + (k : ℤ))
      have hdk1_eq : dk1 = chordJacobiDiag γ z (M + 2 + (k : ℤ)) - bk ^ 2 / dk := by
        simp only [dk1, chordGreenSlope_succ, hzk_inv, chordJacobiDiag_apply,
          show M + 2 + (k : ℤ) - 1 = M + 1 + (k : ℤ) by ring, bk, chordJacobiOff_apply,
          zk, zk1, dk]; ring
      have hsplit := chordJacobiQuadForm_succ_right γ z M k v
      rw [← show v ⟨k, by omega⟩ = v (Fin.last k).castSucc from rfl] at hle_prev
      have hsq_id : dk * v ⟨k, by omega⟩ ^ 2 +
            2 * bk * v ⟨k, by omega⟩ * v (Fin.last (k + 1)) +
            chordJacobiDiag γ z (M + 2 + (k : ℤ)) * v (Fin.last (k + 1)) ^ 2 =
          dk * (v ⟨k, by omega⟩ + bk / dk * v (Fin.last (k + 1))) ^ 2 +
            dk1 * v (Fin.last (k + 1)) ^ 2 := by rw [hdk1_eq]; field_simp [hdk_neg.ne]; ring
      have hterm := mul_nonpos_of_nonpos_of_nonneg hdk_neg.le
        (sq_nonneg (v ⟨k, by omega⟩ + bk / dk * v (Fin.last (k + 1))))
      have hidx : M + 1 + ((k + 1 : ℕ) : ℤ) = M + 2 + (k : ℤ) := by omega
      have hle_tot : chordJacobiQuadForm γ z M (k + 2) v ≤ dk1 * v (Fin.last (k + 1)) ^ 2 := by
        rw [hsplit]
        change chordJacobiQuadForm γ z M (k + 1) (fun i ↦ v (Fin.castSucc i)) +
          2 * bk * v ⟨k, by omega⟩ * v (Fin.last (k + 1)) +
          chordJacobiDiag γ z (M + 2 + (k : ℤ)) * v (Fin.last (k + 1)) ^ 2 ≤ _
        linarith
      refine ⟨hidx ▸ hle_tot, fun hq0 ↦ ?_⟩
      have hvlast0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (le_antisymm
        (mul_nonpos_of_nonpos_of_nonneg hdk1_neg.le (sq_nonneg (v (Fin.last (k + 1)))))
        (by rw [hq0] at hle_tot; exact hle_tot))).resolve_left hdk1_neg.ne)
      rw [hq0, hvlast0] at hsplit; simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] at hsplit
      ext i; exact Fin.lastCases hvlast0 (fun j ↦ congrFun (hzero_prev hsplit.symm) j) i
  intro K M v hK hv
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = k + 1 := ⟨K - 1, by omega⟩
  obtain ⟨hle, hzero⟩ := hldl k M v
  exact lt_of_le_of_ne (hle.trans (mul_nonpos_of_nonpos_of_nonneg (hd_neg k _).le (sq_nonneg _)))
    fun hq0 ↦ hv (hzero hq0)

/-- Connected no-arclength-conjugate-points maximality criterion: if
$B \subseteq \text{billiardPhaseSpace } \gamma.h$ is connected, $T$-invariant, contains at least
one orbit in `locallyMaxSetL γ`, and satisfies `HasNoArclengthConjugatePoints γ B` with respect
to the $\{s = \mathrm{const}\}$ vertical foliation, then $B \subseteq \text{locallyMaxSetL }
\gamma$.
-/
theorem isLocallyMaxOrbitL_of_connected_no_arclengthConjugate
    (γ : Geometry.SupportConvexCurve) {B : Set (ℝ × ℝ)}
    (hB_sub : B ⊆ Dynamics.billiardPhaseSpace γ.h) (hB_conn : IsConnected B)
    (hB_inv : ∀ z ∈ B, Dynamics.billiardMap γ.h z ∈ B ∧ Dynamics.billiardMapInv γ.h z ∈ B)
    (hB_base : ∃ z₀ ∈ B, z₀ ∈ locallyMaxSetL γ)
    (hnoconj : HasNoArclengthConjugatePoints γ B) :
    B ⊆ locallyMaxSetL γ := by
  obtain ⟨z₀, hz₀B, hz₀_max⟩ := hB_base
  have hne0 (k : ℕ) {z : ℝ × ℝ} (hz : z ∈ B) :=
    (chordGreenSlope_eq_arclength_tangent_slope γ hB_sub hB_inv hnoconj k hz).2
  obtain ⟨hc11, hc12, hc22⟩ := continuousOn_chordCoeffs γ
  have hinv_cont := (Dynamics.contDiffOn_billiardMapInv
    γ.contDiff_h γ.periodic_h γ.radiusOfCurvature_pos).continuousOn.mono hB_sub
  have hinv_maps : MapsTo (Dynamics.billiardMapInv γ.h) B B := fun z hz ↦ (hB_inv z hz).2
  have hcont_B (k : ℕ) : ContinuousOn (chordGreenSlope γ k) B := by
    induction k with
    | zero => exact hc22.comp hinv_cont (hinv_maps.mono_right hB_sub)
    | succ k ih =>
      exact (hc22.comp hinv_cont (hinv_maps.mono_right hB_sub)).sub
        (((hc12.comp hinv_cont (hinv_maps.mono_right hB_sub)).pow 2).div
          ((ih.comp hinv_cont hinv_maps).add
            (hc11.comp hinv_cont (hinv_maps.mono_right hB_sub)))
          fun z hz ↦ hne0 k (hinv_maps hz))
  have hd_neg_B (k : ℕ) {z : ℝ × ℝ} (hz : z ∈ B) : chordGreenSlope γ k z + chordL11 γ z < 0 := by
    by_contra hge; push Not at hge
    obtain ⟨w, hwB, hfw0⟩ := hB_conn.isPreconnected.intermediate_value₂ hz₀B hz
      ((hcont_B k).add (hc11.mono hB_sub)) continuousOn_const
      (chordGreenSlope_add_L11_neg γ k hz₀_max).le hge
    exact hne0 k hwB hfw0
  intro z hzB
  have hzP := hB_sub hzB
  exact isLocallyMaxOrbitL_of_forall_chordJacobiQuadForm_neg hzP
    fun M K hK v hv ↦ chordJacobiQuadForm_neg_of_chordGreenSlope_neg γ hzP
      (fun k n ↦ hd_neg_B k (orbit_mem_of_invariant γ (fun _ h ↦ (hB_inv _ h).1)
        (fun _ h ↦ (hB_inv _ h).2) hzP hzB n)) K M v hK hv

end Papers.arxiv_2209_12743
