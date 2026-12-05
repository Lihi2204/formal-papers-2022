module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Cross Ratio
   Geometry Advances for Four Co-Linear Points in the Desargues Affine Plane-Skew Field",
   arXiv:2209.14241 (v1), https://arxiv.org/abs/2209.14241, DOI:
   https://doi.org/10.5269/bspm.75627. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2209_14241.PointRatios
public import Papers.arxiv_2209_14241.CrossRatio
public import Papers.arxiv_2209_14241.CrossRatioIdentities
public import Papers.arxiv_2209_14241.CoordinatePlanes
import Mathlib.Tactic.NormNum

/-!
# Joint Non-Vacuity Witnesses and Compiled-Source Discrepancy Counterexamples

Establishes joint non-vacuity of the Desarguesian and Pappian affine plane structures on genuine
coordinate carriers (`ℚ`, `ℍ[ℚ]`, `ℝ × ℝ`, `(ℚ × ℚ, Configuration.AffinePlaneLine ℚ)`, and
`(ℍ[ℚ] × ℍ[ℚ], Configuration.LeftAffineLine ℍ[ℚ])`), verifies non-equality of alternative
cross-ratio factor orderings, centralizer noncommutativity in `ℍ[ℚ]`, and non-central centralizer
commutativity (`Theorem 9(d)`), and provides compiling counterexamples for all eight source
discrepancies under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2209.14241».nonvacuity_desarguesian_plane_quaternion`: joint non-vacuity of
  `(ℍ[ℚ] × ℍ[ℚ], Configuration.LeftAffineLine ℍ[ℚ])` with `divXAxisLine ℍ[ℚ] ≃+* ℍ[ℚ]`.
- `Papers.«arxiv-2209.14241».nonvacuity_pappian_plane_real`: joint non-vacuity of `(ℝ × ℝ,
  AffinePlaneLine ℝ)` with `xAxisLine ℝ ≃+* ℝ`.
- `Papers.«arxiv-2209.14241».exists_not_comm_centralizer_quaternionRat`: noncommutativity of the
  centralizer of `1` in `ℍ[ℚ]` and on `divXAxisLine ℍ[ℚ]`.
- `Papers.«arxiv-2209.14241».nonvacuity_theorem9d_noncentral_centralizer`: Theorem 9(d) witness on
  `divXAxisLine ℍ[ℚ]` of distinct points with non-central ratios in each other's centralizers.
- `Papers.«arxiv-2209.14241».remark1_altCrossRatio1_ne_crossRatio`,
  `Papers.«arxiv-2209.14241».remark1_altCrossRatio2_ne_crossRatio`: Remark 1 non-equalities.
- `Papers.«arxiv-2209.14241».erratum1_twoPointRatio_mul_right_counterexample` through
  `Papers.«arxiv-2209.14241».erratum8_projCrossRatio_infty_third_counterexample`: counterexamples
  exhibiting all standing and local hypotheses on genuine coordinate affine-plane lines.

## Source correspondence

Compiled source `ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex`
(`arXiv:2209.14241v1`): Section 1.1 Example 1 (`lines 162–165`), Section 1.3 (`line 255`),
Section 2 Remark 1 (`lines 483–497`), Section 2 Theorem 9(d) (`lines 968–971`).

## Formalization notes

Explicit counterexamples for the eight source discrepancies (`lines 306`, `318`, `517–518`,
`521–522`, `592–594`, `638`, `902`, `913`, `919`): `erratum1_*` through `erratum8_*` (see
`Papers/arxiv-2209.14241/README.md`).
-/

public section

namespace Papers.arxiv_2209_14241

open _root_.Configuration PartialLinear AffinePlane
open scoped OnePoint Quaternion

/-! ### Ring-isomorphism transport for point ratios and cross-ratios -/

section RingEquivTransport

private lemma ringEquiv_twoPointRatio {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (e : K₁ ≃+* K₂) (A B : K₁) : e (twoPointRatio A B) = twoPointRatio (e A) (e B) := by
  simp only [twoPointRatio_def, map_mul, map_inv₀]
private lemma ringEquiv_threePointRatio {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (e : K₁ ≃+* K₂) (A B C : K₁) :
    e (threePointRatio A B C) = threePointRatio (e A) (e B) (e C) := by
  simp only [threePointRatio_def, map_mul, map_inv₀, map_sub]
private lemma ringEquiv_crossRatio {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (e : K₁ ≃+* K₂) (A B C D : K₁) :
    e (crossRatio A B C D) = crossRatio (e A) (e B) (e C) (e D) := by
  simp only [crossRatio_def, map_mul, map_inv₀, map_sub]
private lemma ringEquiv_altCrossRatio1 {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (e : K₁ ≃+* K₂) (A B C D : K₁) :
    e (altCrossRatio1 A B C D) = altCrossRatio1 (e A) (e B) (e C) (e D) := by
  simp only [altCrossRatio1_def, map_mul, map_inv₀, map_sub]
private lemma ringEquiv_altCrossRatio2 {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (e : K₁ ≃+* K₂) (A B C D : K₁) :
    e (altCrossRatio2 A B C D) = altCrossRatio2 (e A) (e B) (e C) (e D) := by
  simp only [altCrossRatio2_def, map_mul, map_inv₀, map_sub]
private lemma ringEquiv_ne_zero {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (e : K₁ ≃+* K₂) {x : K₂} (hx : x ≠ 0) : e.symm x ≠ 0 :=
  fun h => hx (by simpa only [RingEquiv.apply_symm_apply, map_zero] using congrArg e h)
private lemma ringEquiv_symm_threePointRatio_not_mem_center
    {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂] (e : K₁ ≃+* K₂) {a b c : K₂}
    (h : threePointRatio a b c ∉ Subfield.center K₂) :
    threePointRatio (e.symm a) (e.symm b) (e.symm c) ∉ Subfield.center K₁ := by
  intro hc; apply h; rw [mem_center_iff]; intro x
  have hx := congrArg e ((mem_center_iff.mp hc) (e.symm x))
  simpa only [map_mul, ringEquiv_threePointRatio, RingEquiv.apply_symm_apply] using hx
private lemma ringEquiv_symm_mem_centralizer_singleton {K₁ K₂ : Type*} [DivisionRing K₁]
    [DivisionRing K₂] (e : K₁ ≃+* K₂) {a b c x y z : K₂}
    (h : threePointRatio a b c ∈ Subfield.centralizer ({threePointRatio x y z} : Set K₂)) :
    threePointRatio (e.symm a) (e.symm b) (e.symm c) ∈
      Subfield.centralizer ({threePointRatio (e.symm x) (e.symm y) (e.symm z)} : Set K₁) := by
  rw [mem_centralizer_singleton_iff] at h ⊢
  simpa only [← ringEquiv_threePointRatio e.symm, ← map_mul] using congrArg e.symm h
private lemma ringEquiv_symm_crossRatio_eq {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (e : K₁ ≃+* K₂) {a b c d : K₂} (h : crossRatio a b c d = crossRatio b a d c) :
    crossRatio (e.symm a) (e.symm b) (e.symm c) (e.symm d) =
      crossRatio (e.symm b) (e.symm a) (e.symm d) (e.symm c) := by
  simpa only [← ringEquiv_crossRatio e.symm] using congrArg e.symm h
private lemma ringHom_twoPointRatio {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (f : K₁ →+* K₂) (A B : K₁) : f (twoPointRatio A B) = twoPointRatio (f A) (f B) := by
  simp only [twoPointRatio_def, map_mul, map_inv₀]
private lemma ringHom_threePointRatio {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (f : K₁ →+* K₂) (A B C : K₁) :
    f (threePointRatio A B C) = threePointRatio (f A) (f B) (f C) := by
  simp only [threePointRatio_def, map_mul, map_inv₀, map_sub]
private lemma ringHom_crossRatio {K₁ K₂ : Type*} [DivisionRing K₁] [DivisionRing K₂]
    (f : K₁ →+* K₂) (A B C D : K₁) :
    f (crossRatio A B C D) = crossRatio (f A) (f B) (f C) (f D) := by
  simp only [crossRatio_def, map_mul, map_inv₀, map_sub]
private def qRatHom : ℚ →+* ℍ[ℚ] where
  toFun q := ⟨q, 0, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
private lemma qRatHom_injective : Function.Injective qRatHom :=
  fun _ _ h => (Quaternion.ext_iff.mp h).1
private lemma qRatHom_ofNat (n : ℕ) [n.AtLeastTwo] :
    qRatHom (OfNat.ofNat n) = OfNat.ofNat n := by ext <;> simp
private lemma qRat_ofNat_ne_zero {n : ℕ} [n.AtLeastTwo] : (OfNat.ofNat n : ℍ[ℚ]) ≠ 0 := by
  rw [← qRatHom_ofNat n]; refine qRatHom_injective.ne ?_
  have h : (OfNat.ofNat n : ℚ) = (n : ℚ) := rfl; rw [h]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le (by decide) Nat.AtLeastTwo.prop))
private lemma pairwise_ne_three {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    List.Pairwise (· ≠ ·) [a, b, c] := by simp [hab, hac, hbc]
private lemma pairwise_ne_four {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    List.Pairwise (· ≠ ·) [a, b, c, d] := by simp [hab, hac, had, hbc, hbd, hcd]

end RingEquivTransport

/-! ### Joint non-vacuity checks on genuine coordinate planes -/

section NonVacuity

private def qUnitI : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
private def qUnitJ : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
private def qTwoI : ℍ[ℚ] := ⟨0, 2, 0, 0⟩
private def qSampleC : ℍ[ℚ] := ⟨1 / 2, -1 / 2, 0, 0⟩
private def qSampleD : ℍ[ℚ] := ⟨1 / 2, 0, 1 / 2, 0⟩
private def qSampleD' : ℍ[ℚ] := ⟨1 / 5, 2 / 5, 0, 0⟩

private lemma qSample_pairwise : List.Pairwise (· ≠ ·) [(0 : ℍ[ℚ]), 1, qSampleC, qSampleD] := by
  refine pairwise_ne_four ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intro h <;> rw [Quaternion.ext_iff] at h <;> simp [qSampleC, qSampleD] at h

private lemma qSample_threePointRatio_C : threePointRatio (0 : ℍ[ℚ]) 1 qSampleC = qUnitI := by
  have h1c : (1 : ℍ[ℚ]) - qSampleC ≠ 0 := by
    intro h; rw [Quaternion.ext_iff] at h; simp [qSampleC] at h
  rw [threePointRatio_def, inv_mul_eq_iff_eq_mul₀ h1c]; ext <;> simp [qSampleC, qUnitI] <;> norm_num

private lemma qSample_crossRatio_ne_swap :
    crossRatio (0 : ℍ[ℚ]) 1 qSampleC qSampleD ≠ crossRatio 1 (0 : ℍ[ℚ]) qSampleD qSampleC := by
  have h0d : (0 : ℍ[ℚ]) - qSampleD ≠ 0 := by
    intro h; rw [Quaternion.ext_iff] at h; simp [qSampleD] at h
  have h2 : threePointRatio (1 : ℍ[ℚ]) 0 qSampleD = qUnitJ := by
    rw [threePointRatio_def, inv_mul_eq_iff_eq_mul₀ h0d]; ext <;> simp [qSampleD, qUnitJ]; norm_num
  rw [crossRatio_ne_swap_pairs_iff, qSample_threePointRatio_C, h2]
  intro hcomm; have h := hcomm.eq; rw [Quaternion.ext_iff] at h; norm_num [qUnitI, qUnitJ] at h

/-- Joint non-vacuity witness for `(ℍ[ℚ] × ℍ[ℚ], Configuration.LeftAffineLine ℍ[ℚ])` as a
Desarguesian affine plane whose horizontal axis `divXAxisLine ℍ[ℚ]` is ring-isomorphic to `ℍ[ℚ]`
and admits four distinct collinear points with `crossRatio A B C D ≠ crossRatio B A D C`. -/
theorem nonvacuity_desarguesian_plane_quaternion :
    let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    IsDesarguesianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) ∧
      Nonempty (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]) ≃+* ℍ[ℚ]) ∧
      ∃ A B C D : LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]),
        List.Pairwise (· ≠ ·) [A, B, C, D] ∧ crossRatio A B C D ≠ crossRatio B A D C := by
  let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) := divisionRingOfLine
    ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩ ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  let e := divCoordLineRingEquiv ℍ[ℚ]
  refine ⟨inferInstance, ⟨e⟩, e.symm 0, e.symm 1, e.symm qSampleC, e.symm qSampleD,
    qSample_pairwise.map e.symm fun _ _ h => e.symm.injective.ne h, fun h => ?_⟩
  apply qSample_crossRatio_ne_swap
  simpa only [ringEquiv_crossRatio, RingEquiv.apply_symm_apply] using congrArg e h

/-- Joint non-vacuity witness for `(ℝ × ℝ, AffinePlaneLine ℝ)` as a Pappian affine plane whose
horizontal axis `xAxisLine ℝ` is ring-isomorphic to `ℝ` and satisfies
`crossRatio 0 1 2 3 = crossRatio 1 0 3 2`. -/
theorem nonvacuity_pappian_plane_real :
    let _ : DivisionRing (LinePoint (ℝ × ℝ) (xAxisLine ℝ)) :=
      divisionRingOfLine
        (⟨((0 : ℝ), (0 : ℝ)), mem_xAxisLine_iff.mpr rfl⟩ : LinePoint (ℝ × ℝ) (xAxisLine ℝ))
        (⟨((1 : ℝ), (0 : ℝ)), mem_xAxisLine_iff.mpr rfl⟩ : LinePoint (ℝ × ℝ) (xAxisLine ℝ))
        (ne_of_apply_ne (fun p => p.1.1) zero_ne_one)
    IsPappianAffinePlane (ℝ × ℝ) (AffinePlaneLine ℝ) ∧
      Nonempty (LinePoint (ℝ × ℝ) (xAxisLine ℝ) ≃+* ℝ) ∧
      List.Pairwise (· ≠ ·) [(0 : ℝ), 1, 2, 3] ∧
      crossRatio (0 : ℝ) 1 2 3 = crossRatio 1 0 3 2 := by
  let _ : DivisionRing (LinePoint (ℝ × ℝ) (xAxisLine ℝ)) := divisionRingOfLine
    (⟨((0 : ℝ), (0 : ℝ)), mem_xAxisLine_iff.mpr rfl⟩ : LinePoint (ℝ × ℝ) (xAxisLine ℝ))
    (⟨((1 : ℝ), (0 : ℝ)), mem_xAxisLine_iff.mpr rfl⟩ : LinePoint (ℝ × ℝ) (xAxisLine ℝ))
    (ne_of_apply_ne (fun p => p.1.1) zero_ne_one)
  refine ⟨inferInstance, ⟨coordLineRingEquiv ℝ⟩, ?_, crossRatio_swap_pairs_of_field 0 1 2 3⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true]; norm_num

/-- In `ℍ[ℚ]` and on `divXAxisLine ℍ[ℚ]`, the centralizer of `1` is noncommutative. -/
theorem exists_not_comm_centralizer_quaternionRat :
    let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    (∃ x y : Subfield.centralizer ({(1 : ℍ[ℚ])} : Set ℍ[ℚ]), x * y ≠ y * x) ∧
      (∃ x y : Subfield.centralizer
          ({(1 : LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]))} :
            Set (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]))), x * y ≠ y * x) := by
  let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) := divisionRingOfLine
    ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩ ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  let e := divCoordLineRingEquiv ℍ[ℚ]
  have hi : qUnitI ∈ Subfield.centralizer ({(1 : ℍ[ℚ])} : Set ℍ[ℚ]) :=
    mem_centralizer_singleton_iff.mpr (by simp)
  have hj : qUnitJ ∈ Subfield.centralizer ({(1 : ℍ[ℚ])} : Set ℍ[ℚ]) :=
    mem_centralizer_singleton_iff.mpr (by simp)
  have hi' : e.symm qUnitI ∈ Subfield.centralizer
      ({(1 : LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]))} :
        Set (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]))) :=
    mem_centralizer_singleton_iff.mpr (by simp)
  have hj' : e.symm qUnitJ ∈ Subfield.centralizer
      ({(1 : LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]))} :
        Set (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]))) :=
    mem_centralizer_singleton_iff.mpr (by simp)
  refine ⟨⟨⟨qUnitI, hi⟩, ⟨qUnitJ, hj⟩, fun h => ?_⟩,
    ⟨⟨e.symm qUnitI, hi'⟩, ⟨e.symm qUnitJ, hj'⟩, fun h => ?_⟩⟩
  · have h' := congrArg Subtype.val h; rw [Quaternion.ext_iff] at h'; norm_num [qUnitI,
    qUnitJ] at h'
  · have h' := congrArg (fun z => e z.1) h
    simp only [Subfield.coe_mul, map_mul, RingEquiv.apply_symm_apply] at h'
    rw [Quaternion.ext_iff] at h'; norm_num [qUnitI, qUnitJ] at h'

private lemma qSampleD'_threePointRatio : threePointRatio (1 : ℍ[ℚ]) 0 qSampleD' = qTwoI := by
  have h0d' : (0 : ℍ[ℚ]) - qSampleD' ≠ 0 := by
    intro h; rw [Quaternion.ext_iff] at h; norm_num [qSampleD'] at h
  rw [threePointRatio_def, inv_mul_eq_iff_eq_mul₀ h0d']; ext <;> norm_num [qSampleD', qTwoI]

private lemma qUnitI_not_mem_center : qUnitI ∉ Subfield.center ℍ[ℚ] := by
  intro hc; have h := (mem_center_iff.mp hc) qUnitJ
  rw [Quaternion.ext_iff] at h; norm_num [qUnitI, qUnitJ] at h

private lemma qTwoI_not_mem_center : qTwoI ∉ Subfield.center ℍ[ℚ] := by
  intro hc; have h := (mem_center_iff.mp hc) qUnitJ
  rw [Quaternion.ext_iff] at h; norm_num [qTwoI, qUnitJ] at h

/-- Non-vacuity witness for Theorem 9(d) on `divXAxisLine ℍ[ℚ]`: four pairwise distinct collinear
points `A, B, C, D` whose three-point ratios are NOT in `Subfield.center` yet lie in each other's
centralizers and satisfy `crossRatio A B C D = crossRatio B A D C`. -/
theorem nonvacuity_theorem9d_noncentral_centralizer :
    let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    IsDesarguesianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) ∧
      ∃ A B C D : LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]),
        List.Pairwise (· ≠ ·) [A, B, C, D] ∧
          threePointRatio A B C ∉
            Subfield.center (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) ∧
          threePointRatio A B D ∉
            Subfield.center (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) ∧
          threePointRatio B A D ∉
            Subfield.center (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) ∧
          threePointRatio A B D ∈ Subfield.centralizer ({threePointRatio A B C} :
              Set (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]))) ∧
          threePointRatio A B C ∈ Subfield.centralizer ({threePointRatio A B D} :
              Set (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]))) ∧
          threePointRatio B A D ∈ Subfield.centralizer ({threePointRatio A B C} :
              Set (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]))) ∧
          crossRatio A B C D = crossRatio B A D C := by
  let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) := divisionRingOfLine
    ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩ ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  let e := divCoordLineRingEquiv ℍ[ℚ]
  have hpairH : List.Pairwise (· ≠ ·) [(0 : ℍ[ℚ]), 1, qSampleC, qSampleD'] := by
    refine pairwise_ne_four ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro h <;> rw [Quaternion.ext_iff] at h <;> norm_num [qSampleC, qSampleD'] at h
  have hcommH : threePointRatio (0 : ℍ[ℚ]) 1 qSampleC * threePointRatio 1 0 qSampleD' =
      threePointRatio 1 0 qSampleD' * threePointRatio (0 : ℍ[ℚ]) 1 qSampleC := by
    rw [qSample_threePointRatio_C, qSampleD'_threePointRatio]; ext <;> norm_num [qUnitI, qTwoI]
  have hcentH_BAD : threePointRatio (1 : ℍ[ℚ]) 0 qSampleD' ∈
      Subfield.centralizer ({threePointRatio (0 : ℍ[ℚ]) 1 qSampleC} : Set ℍ[ℚ]) :=
    mem_centralizer_singleton_iff.mpr hcommH
  have hcentH_ABD : threePointRatio (0 : ℍ[ℚ]) 1 qSampleD' ∈
      Subfield.centralizer ({threePointRatio (0 : ℍ[ℚ]) 1 qSampleC} : Set ℍ[ℚ]) := by
    rw [← inv_threePointRatio (1 : ℍ[ℚ]) 0 qSampleD']
    exact (Subfield.centralizer _).inv_mem hcentH_BAD
  have hcentH_ABC : threePointRatio (0 : ℍ[ℚ]) 1 qSampleC ∈
      Subfield.centralizer ({threePointRatio (0 : ℍ[ℚ]) 1 qSampleD'} : Set ℍ[ℚ]) :=
    mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp hcentH_ABD).symm
  have hncH_ABC : threePointRatio (0 : ℍ[ℚ]) 1 qSampleC ∉ Subfield.center ℍ[ℚ] := by
    rw [qSample_threePointRatio_C]; exact qUnitI_not_mem_center
  have hncH_BAD : threePointRatio (1 : ℍ[ℚ]) 0 qSampleD' ∉ Subfield.center ℍ[ℚ] := by
    rw [qSampleD'_threePointRatio]; exact qTwoI_not_mem_center
  have hncH_ABD : threePointRatio (0 : ℍ[ℚ]) 1 qSampleD' ∉ Subfield.center ℍ[ℚ] :=
    fun hc => hncH_BAD (inv_threePointRatio (0 : ℍ[ℚ]) 1 qSampleD' ▸ inv_mem_center hc)
  exact ⟨inferInstance, e.symm 0, e.symm 1, e.symm qSampleC, e.symm qSampleD',
    hpairH.map e.symm fun _ _ h => e.symm.injective.ne h,
    ringEquiv_symm_threePointRatio_not_mem_center e hncH_ABC,
    ringEquiv_symm_threePointRatio_not_mem_center e hncH_ABD,
    ringEquiv_symm_threePointRatio_not_mem_center e hncH_BAD,
    ringEquiv_symm_mem_centralizer_singleton e hcentH_ABD,
    ringEquiv_symm_mem_centralizer_singleton e hcentH_ABC,
    ringEquiv_symm_mem_centralizer_singleton e hcentH_BAD,
    ringEquiv_symm_crossRatio_eq e (crossRatio_swap_pairs_of_mem_centralizer hcentH_BAD)⟩

end NonVacuity

/-! ### Alternative cross-ratio factor-ordering non-equalities in the rational quaternions -/

section AltOrderingNonEqualities

private lemma qBasis_pairwise : List.Pairwise (· ≠ ·) [qUnitI, qUnitJ, (0 : ℍ[ℚ]), 1] := by
  refine pairwise_ne_four ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intro h <;> rw [Quaternion.ext_iff] at h <;> simp [qUnitI, qUnitJ] at h

private lemma inv_qUnitI_sub_one : (qUnitI - 1)⁻¹ = (⟨-1 / 2, -1 / 2, 0, 0⟩ : ℍ[ℚ]) :=
  inv_eq_of_mul_eq_one_right (by ext <;> norm_num [qUnitI])

private lemma inv_qUnitJ : qUnitJ⁻¹ = -qUnitJ :=
  inv_eq_of_mul_eq_one_right (by ext <;> norm_num [qUnitJ])

/-- Over `ℍ[ℚ]` and on `divXAxisLine ℍ[ℚ]` in `(ℍ[ℚ] × ℍ[ℚ], Configuration.LeftAffineLine ℍ[ℚ])`,
`altCrossRatio1 A B C D ≠ crossRatio A B C D` for four pairwise distinct points. -/
theorem remark1_altCrossRatio1_ne_crossRatio :
    let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    (∃ A B C D : ℍ[ℚ], List.Pairwise (· ≠ ·) [A, B, C, D] ∧
      altCrossRatio1 A B C D ≠ crossRatio A B C D) ∧
    (IsDesarguesianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) ∧
      ∃ A B C D : LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]),
        List.Pairwise (· ≠ ·) [A, B, C, D] ∧ altCrossRatio1 A B C D ≠ crossRatio A B C D) := by
  let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) := divisionRingOfLine
    ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩ ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  let e := divCoordLineRingEquiv ℍ[ℚ]
  have hne : altCrossRatio1 qUnitI qUnitJ 0 1 ≠ crossRatio qUnitI qUnitJ 0 1 := by
    rw [altCrossRatio1_def, crossRatio_def, inv_qUnitI_sub_one, sub_zero, sub_zero, inv_qUnitJ]
    intro h; rw [Quaternion.ext_iff] at h; norm_num [qUnitI, qUnitJ] at h
  refine ⟨⟨qUnitI, qUnitJ, 0, 1, qBasis_pairwise, hne⟩,
    inferInstance, e.symm qUnitI, e.symm qUnitJ, e.symm 0, e.symm 1,
    qBasis_pairwise.map e.symm fun _ _ h => e.symm.injective.ne h, fun h => hne ?_⟩
  simpa only [ringEquiv_altCrossRatio1, ringEquiv_crossRatio, RingEquiv.apply_symm_apply] using
    congrArg e h

/-- Over `ℍ[ℚ]` and on `divXAxisLine ℍ[ℚ]` in `(ℍ[ℚ] × ℍ[ℚ], Configuration.LeftAffineLine ℍ[ℚ])`,
`altCrossRatio2 A B C D ≠ crossRatio A B C D` for four pairwise distinct points. -/
theorem remark1_altCrossRatio2_ne_crossRatio :
    let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    (∃ A B C D : ℍ[ℚ], List.Pairwise (· ≠ ·) [A, B, C, D] ∧
      altCrossRatio2 A B C D ≠ crossRatio A B C D) ∧
    (IsDesarguesianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) ∧
      ∃ A B C D : LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]),
        List.Pairwise (· ≠ ·) [A, B, C, D] ∧ altCrossRatio2 A B C D ≠ crossRatio A B C D) := by
  let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) := divisionRingOfLine
    ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩ ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  let e := divCoordLineRingEquiv ℍ[ℚ]
  have hne : altCrossRatio2 qUnitI qUnitJ 0 1 ≠ crossRatio qUnitI qUnitJ 0 1 := by
    rw [altCrossRatio2_def, crossRatio_def, inv_qUnitI_sub_one, sub_zero, sub_zero, inv_qUnitJ]
    intro h; rw [Quaternion.ext_iff] at h; norm_num [qUnitI, qUnitJ] at h
  refine ⟨⟨qUnitI, qUnitJ, 0, 1, qBasis_pairwise, hne⟩,
    inferInstance, e.symm qUnitI, e.symm qUnitJ, e.symm 0, e.symm 1,
    qBasis_pairwise.map e.symm fun _ _ h => e.symm.injective.ne h, fun h => hne ?_⟩
  simpa only [ringEquiv_altCrossRatio2, ringEquiv_crossRatio, RingEquiv.apply_symm_apply] using
    congrArg e h

end AltOrderingNonEqualities

/-! ### Compiled-source discrepancy counterexamples on genuine carriers -/

section ErrataCounterexamples

/-- Counterexample in `ℚ` and on `LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])`: taking
`A = 1, B = 2, C = 3` gives pairwise distinct nonzero points while
`twoPointRatio A (B * C) ≠ C⁻¹ * twoPointRatio A C` (for `1 / 6 ≠ 1 / 9`). -/
theorem erratum1_twoPointRatio_mul_right_counterexample :
    let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    let e := divCoordLineRingEquiv ℍ[ℚ]
    ((3 : ℚ) ≠ 0 ∧ twoPointRatio (1 : ℚ) (2 * 3) ≠ (3 : ℚ)⁻¹ * twoPointRatio 1 3) ∧
      (IsDesarguesianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) ∧
        List.Pairwise (· ≠ ·) [e.symm 1, e.symm 2, e.symm 3] ∧
        e.symm 1 ≠ 0 ∧ e.symm 2 ≠ 0 ∧ e.symm 3 ≠ 0 ∧
        twoPointRatio (e.symm 1) (e.symm 2 * e.symm 3) ≠
          (e.symm 3)⁻¹ * twoPointRatio (e.symm 1) (e.symm 3)) := by
  let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) := divisionRingOfLine
    ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩ ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  have hQ : (3 : ℚ) ≠ 0 ∧ twoPointRatio (1 : ℚ) (2 * 3) ≠ (3 : ℚ)⁻¹ * twoPointRatio 1 3 :=
    ⟨by norm_num, by rw [twoPointRatio_def, twoPointRatio_def]; norm_num⟩
  have hHpair : List.Pairwise (· ≠ ·) [(1 : ℍ[ℚ]), 2, 3] := by
    simpa [qRatHom_ofNat] using (pairwise_ne_three (by norm_num) (by norm_num) (by norm_num) :
      List.Pairwise (· ≠ ·) [(1 : ℚ), 2, 3]).map qRatHom fun _ _ => qRatHom_injective.ne
  refine ⟨hQ, inferInstance, hHpair.map (divCoordLineRingEquiv ℍ[ℚ]).symm
      fun _ _ h => (divCoordLineRingEquiv ℍ[ℚ]).symm.injective.ne h,
    ringEquiv_ne_zero (divCoordLineRingEquiv ℍ[ℚ]) one_ne_zero,
    ringEquiv_ne_zero (divCoordLineRingEquiv ℍ[ℚ]) (qRat_ofNat_ne_zero (n := 2)),
    ringEquiv_ne_zero (divCoordLineRingEquiv ℍ[ℚ]) (qRat_ofNat_ne_zero (n := 3)), fun heq => ?_⟩
  have h' := congrArg (divCoordLineRingEquiv ℍ[ℚ]) heq
  simp only [ringEquiv_twoPointRatio, map_mul, map_inv₀, RingEquiv.apply_symm_apply] at h'
  rw [← map_one qRatHom, ← qRatHom_ofNat 2, ← qRatHom_ofNat 3, ← map_mul qRatHom,
    ← ringHom_twoPointRatio qRatHom, ← ringHom_twoPointRatio qRatHom, ← map_inv₀ qRatHom,
    ← map_mul qRatHom] at h'
  exact hQ.2 (qRatHom_injective h')

/-- Counterexample in `ℚ` and on `LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])`: taking
`A = 1, B = -1` gives nonzero `A, B` with `twoPointRatio A B = twoPointRatio B A` even though
`A ≠ B`. -/
theorem erratum2_twoPointRatio_swap_counterexample :
    let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    let e := divCoordLineRingEquiv ℍ[ℚ]
    ((-1 : ℚ) ≠ 0 ∧ twoPointRatio (1 : ℚ) (-1) = twoPointRatio (-1) (1 : ℚ) ∧ (1 : ℚ) ≠ -1) ∧
      (IsDesarguesianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) ∧
        e.symm 1 ≠ 0 ∧ e.symm (-1) ≠ 0 ∧
        twoPointRatio (e.symm 1) (e.symm (-1)) = twoPointRatio (e.symm (-1)) (e.symm 1) ∧
        e.symm 1 ≠ e.symm (-1)) := by
  let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) := divisionRingOfLine
    ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩ ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  have hQ : (-1 : ℚ) ≠ 0 ∧ twoPointRatio (1 : ℚ) (-1) = twoPointRatio (-1) (1 : ℚ) ∧
      (1 : ℚ) ≠ -1 :=
        ⟨by norm_num, by rw [twoPointRatio_def, twoPointRatio_def]; norm_num, by norm_num⟩
  refine ⟨hQ, inferInstance,
    ringEquiv_ne_zero (divCoordLineRingEquiv ℍ[ℚ]) one_ne_zero,
    ringEquiv_ne_zero (divCoordLineRingEquiv ℍ[ℚ]) (neg_ne_zero.mpr one_ne_zero),
    ?_, (divCoordLineRingEquiv ℍ[ℚ]).symm.injective.ne (qRatHom_injective.ne (by norm_num))⟩
  apply (divCoordLineRingEquiv ℍ[ℚ]).injective
  simp only [ringEquiv_twoPointRatio, RingEquiv.apply_symm_apply]
  rw [← map_one qRatHom, ← map_neg qRatHom, ← ringHom_twoPointRatio qRatHom,
    ← ringHom_twoPointRatio qRatHom, hQ.2.1]

/-- Counterexample in `ℚ` and on `LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])`: for distinct
`A = 0, B = 1, C = 2`, `R = threePointRatio A B C` satisfies `R ≠ 0, R ≠ 1`, yet no affine `D`
realizes `crossRatio A B C D = R`, whereas `projCrossRatio ↑A ↑B ↑C ∞ = ↑R`. -/
theorem erratum3_theorem1_affine_omission_counterexample :
    let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    let e := divCoordLineRingEquiv ℍ[ℚ]
    let R : ℚ := threePointRatio 0 1 2
    let R' := threePointRatio (e.symm 0) (e.symm 1) (e.symm 2)
    (List.Pairwise (· ≠ ·) [(0 : ℚ), 1, 2] ∧ R ≠ 0 ∧ R ≠ 1 ∧ (∀ D : ℚ, crossRatio 0 1 2 D ≠ R) ∧
        projCrossRatio ((0 : ℚ) : OnePoint ℚ) ((1 : ℚ) : OnePoint ℚ) ((2 : ℚ) : OnePoint ℚ) ∞ =
          (R : OnePoint ℚ)) ∧
      (IsDesarguesianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) ∧
        List.Pairwise (· ≠ ·) [e.symm 0, e.symm 1, e.symm 2] ∧ R' ≠ 0 ∧ R' ≠ 1 ∧
        (∀ D' : LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]),
          crossRatio (e.symm 0) (e.symm 1) (e.symm 2) D' ≠ R') ∧
        projCrossRatio (↑(e.symm 0)) (↑(e.symm 1)) (↑(e.symm 2)) ∞ =
          ((R' : LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :
            OnePoint (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])))) := by
  let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) := divisionRingOfLine
    ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩ ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  have hQ01 : (0 : ℚ) ≠ 1 := by norm_num
  have hQ02 : (0 : ℚ) ≠ 2 := by norm_num
  have hQ12 : (1 : ℚ) ≠ 2 := by norm_num
  have h01 : (divCoordLineRingEquiv ℍ[ℚ]).symm 0 ≠ (divCoordLineRingEquiv ℍ[ℚ]).symm 1 :=
    (divCoordLineRingEquiv ℍ[ℚ]).symm.injective.ne (qRatHom_injective.ne hQ01)
  have h02 : (divCoordLineRingEquiv ℍ[ℚ]).symm 0 ≠ (divCoordLineRingEquiv ℍ[ℚ]).symm 2 :=
    (divCoordLineRingEquiv ℍ[ℚ]).symm.injective.ne
      (by simpa [qRatHom_ofNat 2] using qRatHom_injective.ne hQ02)
  have h12 : (divCoordLineRingEquiv ℍ[ℚ]).symm 1 ≠ (divCoordLineRingEquiv ℍ[ℚ]).symm 2 :=
    (divCoordLineRingEquiv ℍ[ℚ]).symm.injective.ne
      (by simpa [qRatHom_ofNat 2] using qRatHom_injective.ne hQ12)
  refine ⟨⟨pairwise_ne_three hQ01 hQ02 hQ12, threePointRatio_ne_zero hQ02 hQ12,
      threePointRatio_ne_one hQ01 hQ12, fun D => ?_, projCrossRatio_infty_fourth_of_ne hQ12 0⟩,
    ⟨inferInstance, pairwise_ne_three h01 h02 h12, threePointRatio_ne_zero h02 h12,
      threePointRatio_ne_one h01 h12, fun D' => ?_,
      projCrossRatio_infty_fourth_of_ne h12 ((divCoordLineRingEquiv ℍ[ℚ]).symm 0)⟩⟩
  · by_cases hD : D = 0
    · subst hD; rw [crossRatio_def, sub_self, inv_zero, zero_mul, zero_mul]
      exact (threePointRatio_ne_zero hQ02 hQ12).symm
    · exact crossRatio_ne_threePointRatio hQ01 hQ02 (Ne.symm hD) hQ12
  · by_cases hD : D' = (divCoordLineRingEquiv ℍ[ℚ]).symm 0
    · subst hD; rw [crossRatio_def, sub_self, inv_zero, zero_mul, zero_mul]
      exact (threePointRatio_ne_zero h02 h12).symm
    · exact crossRatio_ne_threePointRatio h01 h02 (Ne.symm hD) h12

/-- Counterexample in `ℚ` and on `LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])`: for distinct
`A = 0, B = 1, C = 2, D = 4`, `crossRatio (-A) (-B) (-C) (-D) ≠ crossRatio A B D C`
(for `3 / 2 ≠ 2 / 3`). -/
theorem erratum4_theorem2_neg_counterexample :
    let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    let e := divCoordLineRingEquiv ℍ[ℚ]
    (List.Pairwise (· ≠ ·) [(0 : ℚ), 1, 2, 4] ∧
        crossRatio (-(0 : ℚ)) (-1) (-2) (-4) ≠ crossRatio (0 : ℚ) 1 4 2) ∧
      (IsDesarguesianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) ∧
        List.Pairwise (· ≠ ·) [e.symm 0, e.symm 1, e.symm 2, e.symm 4] ∧
        crossRatio (-e.symm 0) (-e.symm 1) (-e.symm 2) (-e.symm 4) ≠
          crossRatio (e.symm 0) (e.symm 1) (e.symm 4) (e.symm 2)) := by
  let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) := divisionRingOfLine
    ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩ ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  have hQpair : List.Pairwise (· ≠ ·) [(0 : ℚ), 1, 2, 4] :=
    pairwise_ne_four (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hQne : crossRatio (-(0 : ℚ)) (-1) (-2) (-4) ≠ crossRatio (0 : ℚ) 1 4 2 := by
    rw [crossRatio_def, crossRatio_def]; norm_num
  have hHpair : List.Pairwise (· ≠ ·) [(0 : ℍ[ℚ]), 1, 2, 4] := by
    simpa [qRatHom_ofNat] using hQpair.map qRatHom fun _ _ => qRatHom_injective.ne
  refine ⟨⟨hQpair, hQne⟩, inferInstance, hHpair.map (divCoordLineRingEquiv ℍ[ℚ]).symm
      fun _ _ h => (divCoordLineRingEquiv ℍ[ℚ]).symm.injective.ne h, fun heq => ?_⟩
  have h' := congrArg (divCoordLineRingEquiv ℍ[ℚ]) heq
  simp only [ringEquiv_crossRatio, map_neg, RingEquiv.apply_symm_apply] at h'
  rw [← map_zero qRatHom, ← map_one qRatHom, ← qRatHom_ofNat 2, ← qRatHom_ofNat 4,
    ← map_neg qRatHom, ← map_neg qRatHom, ← map_neg qRatHom, ← map_neg qRatHom,
    ← ringHom_crossRatio qRatHom, ← ringHom_crossRatio qRatHom] at h'
  exact hQne (qRatHom_injective h')

/-- Counterexample on `LinePoint (ℚ × ℚ) (xAxisLine ℚ)` in `(ℚ × ℚ,
Configuration.AffinePlaneLine ℚ)` and on `LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])`: for
distinct nonzero `A = 1, B = 2, C = 3, D = 4` (with `A ∈ Subfield.center`),
`crossRatio A C B D ≠ crossRatio A⁻¹ B⁻¹ C⁻¹ D⁻¹` (for `-1 / 3 ≠ 4 / 3`). -/
theorem erratum5_corollaries1_2_inv_counterexample :
    let _ : DivisionRing (LinePoint (ℚ × ℚ) (xAxisLine ℚ)) :=
      divisionRingOfLine
        (⟨((0 : ℚ), (0 : ℚ)), mem_xAxisLine_iff.mpr rfl⟩ : LinePoint (ℚ × ℚ) (xAxisLine ℚ))
        (⟨((1 : ℚ), (0 : ℚ)), mem_xAxisLine_iff.mpr rfl⟩ : LinePoint (ℚ × ℚ) (xAxisLine ℚ))
        (ne_of_apply_ne (fun p => p.1.1) zero_ne_one)
    let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    let eQ := coordLineRingEquiv ℚ
    let e := divCoordLineRingEquiv ℍ[ℚ]
    (IsPappianAffinePlane (ℚ × ℚ) (Configuration.AffinePlaneLine ℚ) ∧
        eQ.symm 1 ∈ Subfield.center (LinePoint (ℚ × ℚ) (xAxisLine ℚ)) ∧
        List.Pairwise (· ≠ ·) [eQ.symm 1, eQ.symm 2, eQ.symm 3, eQ.symm 4] ∧
        eQ.symm 1 ≠ 0 ∧ eQ.symm 2 ≠ 0 ∧ eQ.symm 3 ≠ 0 ∧ eQ.symm 4 ≠ 0 ∧
        crossRatio (eQ.symm 1) (eQ.symm 3) (eQ.symm 2) (eQ.symm 4) ≠
          crossRatio (eQ.symm 1)⁻¹ (eQ.symm 2)⁻¹ (eQ.symm 3)⁻¹ (eQ.symm 4)⁻¹) ∧
      (IsDesarguesianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) ∧
        e.symm 1 ∈ Subfield.center (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) ∧
        List.Pairwise (· ≠ ·) [e.symm 1, e.symm 2, e.symm 3, e.symm 4] ∧
        e.symm 1 ≠ 0 ∧ e.symm 2 ≠ 0 ∧ e.symm 3 ≠ 0 ∧ e.symm 4 ≠ 0 ∧
        crossRatio (e.symm 1) (e.symm 3) (e.symm 2) (e.symm 4) ≠
          crossRatio (e.symm 1)⁻¹ (e.symm 2)⁻¹ (e.symm 3)⁻¹ (e.symm 4)⁻¹) := by
  let _ : DivisionRing (LinePoint (ℚ × ℚ) (xAxisLine ℚ)) := divisionRingOfLine
    (⟨((0 : ℚ), (0 : ℚ)), mem_xAxisLine_iff.mpr rfl⟩ : LinePoint (ℚ × ℚ) (xAxisLine ℚ))
    (⟨((1 : ℚ), (0 : ℚ)), mem_xAxisLine_iff.mpr rfl⟩ : LinePoint (ℚ × ℚ) (xAxisLine ℚ))
    (ne_of_apply_ne (fun p => p.1.1) zero_ne_one)
  let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) := divisionRingOfLine
    ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩ ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  have hQpair : List.Pairwise (· ≠ ·) [(1 : ℚ), 2, 3, 4] := pairwise_ne_four (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hQne : crossRatio (1 : ℚ) 3 2 4 ≠ crossRatio (1 : ℚ)⁻¹ 2⁻¹ 3⁻¹ 4⁻¹ := by
    rw [crossRatio_def, crossRatio_def]; norm_num
  have hHpair : List.Pairwise (· ≠ ·) [(1 : ℍ[ℚ]), 2, 3, 4] := by
    simpa [qRatHom_ofNat] using hQpair.map qRatHom fun _ _ => qRatHom_injective.ne
  refine ⟨⟨inferInstance, by rw [map_one]; exact one_mem_center,
      hQpair.map (coordLineRingEquiv ℚ).symm
        fun _ _ h => (coordLineRingEquiv ℚ).symm.injective.ne h,
      ringEquiv_ne_zero (coordLineRingEquiv ℚ) (by norm_num),
      ringEquiv_ne_zero (coordLineRingEquiv ℚ) (by norm_num),
      ringEquiv_ne_zero (coordLineRingEquiv ℚ) (by norm_num),
      ringEquiv_ne_zero (coordLineRingEquiv ℚ) (by norm_num), fun heq => hQne (by
        simpa only [ringEquiv_crossRatio, map_inv₀, RingEquiv.apply_symm_apply] using
          congrArg (coordLineRingEquiv ℚ) heq)⟩,
    ⟨inferInstance, by rw [map_one]; exact one_mem_center,
      hHpair.map (divCoordLineRingEquiv ℍ[ℚ]).symm
        fun _ _ h => (divCoordLineRingEquiv ℍ[ℚ]).symm.injective.ne h,
      ringEquiv_ne_zero (divCoordLineRingEquiv ℍ[ℚ]) one_ne_zero,
      ringEquiv_ne_zero (divCoordLineRingEquiv ℍ[ℚ]) (qRat_ofNat_ne_zero (n := 2)),
      ringEquiv_ne_zero (divCoordLineRingEquiv ℍ[ℚ]) (qRat_ofNat_ne_zero (n := 3)),
      ringEquiv_ne_zero (divCoordLineRingEquiv ℍ[ℚ]) (qRat_ofNat_ne_zero (n := 4)), fun heq => ?_⟩⟩
  have h' := congrArg (divCoordLineRingEquiv ℍ[ℚ]) heq
  simp only [ringEquiv_crossRatio, map_inv₀, RingEquiv.apply_symm_apply] at h'
  rw [← map_one qRatHom, ← qRatHom_ofNat 2, ← qRatHom_ofNat 3, ← qRatHom_ofNat 4,
    ← map_inv₀ qRatHom, ← map_inv₀ qRatHom, ← map_inv₀ qRatHom, ← map_inv₀ qRatHom,
    ← ringHom_crossRatio qRatHom, ← ringHom_crossRatio qRatHom] at h'
  exact hQne (qRatHom_injective h')

/-- Counterexample on `divXAxisLine ℍ[ℚ]` in the strictly non-Pappian Desarguesian affine plane
`(ℍ[ℚ] × ℍ[ℚ], Configuration.LeftAffineLine ℍ[ℚ])`: `(0, 0), (1, 0), (2, 0), (3, 0)` satisfy
`crossRatio A B C D = crossRatio B A D C`. -/
theorem erratum6_theorem8_universal_ineq_counterexample :
    let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    let A : LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]) := ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
    let B : LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]) := ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩
    let C : LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]) := ⟨(2, 0), mem_divXAxisLine_iff.mpr rfl⟩
    let D : LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]) := ⟨(3, 0), mem_divXAxisLine_iff.mpr rfl⟩
    IsDesarguesianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) ∧
      ¬ IsPappianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) ∧
      Nonempty (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ]) ≃+* ℍ[ℚ]) ∧
      List.Pairwise (· ≠ ·) [A, B, C, D] ∧ crossRatio A B C D = crossRatio B A D C := by
  let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) := divisionRingOfLine
    ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩ ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  let e := divCoordLineRingEquiv ℍ[ℚ]
  have hQpair : List.Pairwise (· ≠ ·) [(0 : ℚ), 1, 2, 3] := pairwise_ne_four (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hHpair : List.Pairwise (· ≠ ·) [(0 : ℍ[ℚ]), 1, 2, 3] := by
    simpa [qRatHom_ofNat] using hQpair.map qRatHom fun _ _ => qRatHom_injective.ne
  refine ⟨inferInstance, not_isPappian_quaternionRat, ⟨e⟩,
    hHpair.map e.symm fun _ _ h => e.symm.injective.ne h, ?_⟩
  apply e.injective; simp only [ringEquiv_crossRatio]
  change crossRatio (qRatHom 0) (qRatHom 1) (qRatHom 2) (qRatHom 3) =
    crossRatio (qRatHom 1) (qRatHom 0) (qRatHom 3) (qRatHom 2)
  rw [← ringHom_crossRatio qRatHom, ← ringHom_crossRatio qRatHom]
  exact congrArg qRatHom (crossRatio_swap_pairs_of_field 0 1 2 3)

/-- Counterexample in `ℍ[ℚ]` and on `LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])`: for distinct
`B = 0`, `C = ⟨0, 1, 0, 0⟩`, `D = ⟨0, 1, 1, 0⟩`,
`projCrossRatio ∞ ↑B ↑C ↑D ≠ ↑((threePointRatio C D B)⁻¹)` (for `1 + k ≠ 1 - k`). -/
theorem erratum7_projCrossRatio_infty_first_counterexample :
    let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    let e := divCoordLineRingEquiv ℍ[ℚ]
    let qi : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
    let qj : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
    (List.Pairwise (· ≠ ·) [(0 : ℍ[ℚ]), qi, qi + qj] ∧
        projCrossRatio (∞ : OnePoint ℍ[ℚ]) ↑(0 : ℍ[ℚ]) ↑qi ↑(qi + qj) ≠
          (((threePointRatio qi (qi + qj) (0 : ℍ[ℚ]))⁻¹ : ℍ[ℚ]) : OnePoint ℍ[ℚ])) ∧
      (IsDesarguesianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) ∧
        List.Pairwise (· ≠ ·) [e.symm 0, e.symm qi, e.symm (qi + qj)] ∧
        projCrossRatio (∞ : OnePoint (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])))
            ↑(e.symm 0) ↑(e.symm qi) ↑(e.symm (qi + qj)) ≠
          (((threePointRatio (e.symm qi) (e.symm (qi + qj)) (e.symm 0))⁻¹ :
              LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :
            OnePoint (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])))) := by
  let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) := divisionRingOfLine
    ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩ ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  have hH0I : (0 : ℍ[ℚ]) ≠ ⟨0, 1, 0, 0⟩ := by intro h; rw [Quaternion.ext_iff] at h; norm_num at h
  have hH0IJ : (0 : ℍ[ℚ]) ≠ (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) + ⟨0, 0, 1, 0⟩ := by
    intro h; rw [Quaternion.ext_iff] at h; simp at h
  have hHIJ : (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) ≠ ⟨0, 1, 0, 0⟩ + ⟨0, 0, 1, 0⟩ := by
    intro h; rw [Quaternion.ext_iff] at h; simp at h
  have hHpair : List.Pairwise (· ≠ ·)
      [(0 : ℍ[ℚ]), ⟨0, 1, 0, 0⟩, (⟨0, 1, 0, 0⟩ : ℍ[ℚ]) + ⟨0, 0, 1, 0⟩] :=
    pairwise_ne_three hH0I hH0IJ hHIJ
  refine ⟨⟨hHpair, fun heq => ?_⟩, inferInstance,
    hHpair.map (divCoordLineRingEquiv ℍ[ℚ]).symm
      fun _ _ h => (divCoordLineRingEquiv ℍ[ℚ]).symm.injective.ne h, fun heq => ?_⟩
  · rw [projCrossRatio_infty_first_eq_inv_threePointRatio_iff hH0I] at heq
    have h := heq.eq; rw [Quaternion.ext_iff] at h; norm_num at h
  · rw [projCrossRatio_infty_first_eq_inv_threePointRatio_iff
      ((divCoordLineRingEquiv ℍ[ℚ]).symm.injective.ne hH0I)] at heq
    have h := congrArg (divCoordLineRingEquiv ℍ[ℚ]) heq.eq
    simp only [map_mul, map_sub, RingEquiv.apply_symm_apply] at h
    rw [Quaternion.ext_iff] at h; norm_num at h

/-- Counterexample in `ℚ` and on `LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])`: for distinct
`A = 0, B = 1, D = 2`, `projCrossRatio ↑A ↑B ∞ ↑D ≠ ↑(threePointRatio A B D)`
(for `1 / 2 ≠ 2`). -/
theorem erratum8_projCrossRatio_infty_third_counterexample :
    let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    let e := divCoordLineRingEquiv ℍ[ℚ]
    (List.Pairwise (· ≠ ·) [(0 : ℚ), 1, 2] ∧
        projCrossRatio ((0 : ℚ) : OnePoint ℚ) ((1 : ℚ) : OnePoint ℚ) ∞ ((2 : ℚ) : OnePoint ℚ) ≠
          ((threePointRatio (0 : ℚ) 1 2 : ℚ) : OnePoint ℚ)) ∧
      (IsDesarguesianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) ∧
        List.Pairwise (· ≠ ·) [e.symm 0, e.symm 1, e.symm 2] ∧
        projCrossRatio (↑(e.symm 0)) (↑(e.symm 1)) ∞ (↑(e.symm 2)) ≠
          ((threePointRatio (e.symm 0) (e.symm 1) (e.symm 2) :
              LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :
            OnePoint (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])))) := by
  let _ : DivisionRing (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) := divisionRingOfLine
    ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩ ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  have hQ02 : (0 : ℚ) ≠ 2 := by norm_num
  have hQratio : threePointRatio (1 : ℚ) 0 2 ≠ threePointRatio (0 : ℚ) 1 2 := by
    rw [threePointRatio_def, threePointRatio_def]; norm_num
  have hH02 : (0 : ℍ[ℚ]) ≠ 2 := by simpa [qRatHom_ofNat 2] using qRatHom_injective.ne hQ02
  have hHpair : List.Pairwise (· ≠ ·) [(0 : ℍ[ℚ]), 1, 2] := pairwise_ne_three
    (qRatHom_injective.ne (by norm_num)) hH02
    (by simpa [qRatHom_ofNat 2] using qRatHom_injective.ne (by norm_num : (1 : ℚ) ≠ 2))
  refine ⟨⟨pairwise_ne_three (by norm_num) hQ02 (by norm_num), by
      rw [projCrossRatio_infty_third_of_ne hQ02 1]; exact OnePoint.coe_injective.ne hQratio⟩,
    inferInstance, hHpair.map (divCoordLineRingEquiv ℍ[ℚ]).symm
      fun _ _ h => (divCoordLineRingEquiv ℍ[ℚ]).symm.injective.ne h, ?_⟩
  rw [projCrossRatio_infty_third_of_ne ((divCoordLineRingEquiv ℍ[ℚ]).symm.injective.ne hH02)
    ((divCoordLineRingEquiv ℍ[ℚ]).symm 1)]
  refine OnePoint.coe_injective.ne (fun heq => ?_)
  have h' := congrArg (divCoordLineRingEquiv ℍ[ℚ]) heq
  simp only [ringEquiv_threePointRatio, RingEquiv.apply_symm_apply] at h'
  rw [← map_zero qRatHom, ← map_one qRatHom, ← qRatHom_ofNat 2,
    ← ringHom_threePointRatio qRatHom, ← ringHom_threePointRatio qRatHom] at h'
  exact hQratio (qRatHom_injective h')

end ErrataCounterexamples

end Papers.arxiv_2209_14241
