module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Shcherbacov, "Schroder T-quasigroups",
   arXiv:2206.12844, https://arxiv.org/abs/2206.12844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_12844.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Schröder, `x * (y * (y * x)) = y`, and Stein's Third Identities in T-Quasigroups

Formalization of Subsections 2.2--2.4 of V. A. Shcherbacov's preprint *"Schröder T-quasigroups"*
(`arXiv:2206.12844`, CC0 1.0):

- **Schröder identity** (Subsection 2.2): characterizations of `IsSchroder` in `IsAffineOp φ ψ 0`
  and `TQuasigroup φ ψ 0`, specialization to medial T-quasigroups, and a nontrivial medial
  Schröder T-quasigroup witness on `ZMod 2 × ZMod 2`.
- **Identity `x * (y * (y * x)) = y`** (Subsection 2.3): characterizations of `IsXYYX` in
  `IsAffineOp φ ψ 0` and `TQuasigroup φ ψ 0`, automatic mediality, medial characterizations, and
  modular examples on `ZMod 15`, `ZMod 23`, and `ZMod 161`.
- **Stein's third identity** (Subsection 2.4): characterizations of `IsSteinThird` in
  `IsAffineOp φ ψ 0` and `TQuasigroup φ ψ 0`, medial characterizations, and modular examples on
  `ZMod 5` (two examples), `ZMod 13`, `ZMod 17`, `ZMod 29`, and `ZMod 65`.

## Source correspondence

`main.tex` (Subsections 2.2--2.4, lines 633--835):
- Subsection 2.2, Theorem (lines 633--657) & Corollary (lines 660--665):
  `isSchroder_affineOp_iff`, `isSchroder_tQuasigroup_iff`, `isSchroder_tQuasigroup_iff_end`,
  `isSchroder_medial_affineOp_iff`, `isSchroder_medial_tQuasigroup_iff`,
  `exists_nontrivial_medial_schroder_tQuasigroup`.
- Subsection 2.3, Theorem (lines 671--710), Corollary (lines 713--718), `\label{ex-4}`
  (lines 719--726), `\label{ex-5}` (lines 729--736), and `ZMod 161` example (lines 738--744):
  `isXYYX_affineOp_iff`, `isXYYX_tQuasigroup_iff`, `isXYYX_tQuasigroup_iff_end`,
  `isXYYX_affineOp_isMedial`, `isXYYX_tQuasigroup_isMedial`, `isXYYX_medial_affineOp_iff`,
  `isXYYX_medial_tQuasigroup_iff`, `ex4ZMod15`, `ex5ZMod23`, `ex6ZMod161`.
- Subsection 2.4, Theorem (lines 751--781), Corollary (lines 784--789), and modular examples
  (lines 792--834, including `\label{example7}`, `\label{example8}`, `\label{example9}`):
  `isSteinThird_affineOp_iff`, `isSteinThird_tQuasigroup_iff`, `isSteinThird_tQuasigroup_iff_end`,
  `isSteinThird_medial_affineOp_iff`, `isSteinThird_medial_tQuasigroup_iff`,
  `isSteinThird_medial_affineOp_iff_end`, `isSteinThird_medial_tQuasigroup_iff_end`,
  `ex7ZMod5_a`, `ex8ZMod5_b`, `ex9ZMod13`, `ex10ZMod17`, `ex11ZMod29`, `ex12ZMod65`.
-/

public section

namespace Papers.arxiv_2206_12844

open Quasigroup

/-! ### Schröder Identity in T-Quasigroups -/

section SchroderIdentity

private lemma schroder_raw_iff {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    (∀ x y : Q, (φ (φ x) + ψ (ψ x)) + (φ (ψ y) + ψ (φ y)) = x) ↔
      (∀ x : Q, φ (φ x) + ψ (ψ x) = x) ∧ (∀ y : Q, φ (ψ y) + ψ (φ y) = 0) := by
  constructor
  · intro H
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have hx := H x 0
      simpa only [map_zero, add_zero] using hx
    · have hy := H 0 y
      simpa only [map_zero, zero_add] using hy
  · rintro ⟨h1, h2⟩ x y
    rw [h1 x, h2 y, add_zero]

private lemma affineOp_schroder_iff_raw {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) :
    IsSchroder Q ↔ ∀ x y : Q, (φ (φ x) + ψ (ψ x)) + (φ (ψ y) + ψ (φ y)) = x := by
  rw [isSchroder_iff, isAffineOp_iff] at *
  refine forall₂_congr fun x y ↦ ?_
  have hlhs : (x * y) * (y * x) = (φ (φ x) + ψ (ψ x)) + (φ (ψ y) + ψ (φ y)) := by
    simp only [haff, add_zero, map_add]
    abel
  rw [hlhs]

private lemma tQuasigroup_schroder_iff_raw {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    IsSchroder (TQuasigroup φ ψ (0 : Q)) ↔
      ∀ x y : Q, (φ (φ x) + ψ (ψ x)) + (φ (ψ y) + ψ (φ y)) = x := by
  rw [isSchroder_iff]
  constructor
  · intro h x y
    have hval := congrArg TQuasigroup.val (h (TQuasigroup.of x) (TQuasigroup.of y))
    simp only [TQuasigroup.val_mul, TQuasigroup.val_of, add_zero, map_add] at hval
    calc (φ (φ x) + ψ (ψ x)) + (φ (ψ y) + ψ (φ y))
        = φ (φ x) + φ (ψ y) + (ψ (φ y) + ψ (ψ x)) := by abel
      _ = x := hval
  · intro h x y
    apply TQuasigroup.ext
    simp only [TQuasigroup.val_mul, add_zero, map_add]
    calc φ (φ x.val) + φ (ψ y.val) + (ψ (φ y.val) + ψ (ψ x.val))
        = (φ (φ x.val) + ψ (ψ x.val)) + (φ (ψ y.val) + ψ (φ y.val)) := by abel
      _ = x.val := h x.val y.val

/-- Characterization of Schröder's identity `(x * y) * (y * x) = x` for an unbundled affine
operation `x * y = φ x + ψ y`. -/
theorem isSchroder_affineOp_iff {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) :
    IsSchroder Q ↔
      (∀ x : Q, φ (φ x) + ψ (ψ x) = x) ∧ (∀ y : Q, φ (ψ y) + ψ (φ y) = 0) :=
  (affineOp_schroder_iff_raw haff).trans schroder_raw_iff

/-- Characterization of Schröder's identity `(x * y) * (y * x) = x` for `TQuasigroup φ ψ 0`. -/
theorem isSchroder_tQuasigroup_iff {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    IsSchroder (TQuasigroup φ ψ (0 : Q)) ↔
      (∀ x : Q, φ (φ x) + ψ (ψ x) = x) ∧ (∀ y : Q, φ (ψ y) + ψ (φ y) = 0) :=
  tQuasigroup_schroder_iff_raw.trans schroder_raw_iff

private lemma schroder_pointwise_iff_end {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    ((∀ x : Q, φ (φ x) + ψ (ψ x) = x) ∧ (∀ y : Q, φ (ψ y) + ψ (φ y) = 0)) ↔
      φ.toAddEnd ^ 2 + ψ.toAddEnd ^ 2 = 1 ∧
        φ.toAddEnd * ψ.toAddEnd + ψ.toAddEnd * φ.toAddEnd = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by ext x; exact h1 x, by ext y; exact h2 y⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x ↦ DFunLike.congr_fun h1 x, fun y ↦ DFunLike.congr_fun h2 y⟩

/-- Endomorphism-ring characterization of `IsSchroder` for an unbundled affine operation
`x * y = φ x + ψ y`. -/
theorem isSchroder_affineOp_iff_end {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) :
    IsSchroder Q ↔
      φ.toAddEnd ^ 2 + ψ.toAddEnd ^ 2 = 1 ∧
        φ.toAddEnd * ψ.toAddEnd + ψ.toAddEnd * φ.toAddEnd = 0 :=
  (isSchroder_affineOp_iff haff).trans schroder_pointwise_iff_end

/-- Endomorphism-ring characterization of `IsSchroder` for `TQuasigroup φ ψ 0`. -/
theorem isSchroder_tQuasigroup_iff_end {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    IsSchroder (TQuasigroup φ ψ (0 : Q)) ↔
      φ.toAddEnd ^ 2 + ψ.toAddEnd ^ 2 = 1 ∧
        φ.toAddEnd * ψ.toAddEnd + ψ.toAddEnd * φ.toAddEnd = 0 :=
  isSchroder_tQuasigroup_iff.trans schroder_pointwise_iff_end

private lemma schroder_medial_aux {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q}
    (hcomm : ∀ y : Q, φ (ψ y) = ψ (φ y)) :
    ((∀ x : Q, φ (φ x) + ψ (ψ x) = x) ∧ (∀ y : Q, φ (ψ y) + ψ (φ y) = 0)) ↔
      (∀ x : Q, φ (φ x) + ψ (ψ x) = x) ∧ (∀ x : Q, x + x = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x ↦ ?_⟩
    have hx := h2 (ψ.symm (φ.symm x))
    rw [← hcomm (ψ.symm (φ.symm x)), ψ.apply_symm_apply, φ.apply_symm_apply] at hx
    exact hx
  · rintro ⟨h1, h2grp⟩
    refine ⟨h1, fun y ↦ ?_⟩
    rw [← hcomm y]
    exact h2grp (φ (ψ y))

/-- Medial-quasigroup characterization of `IsSchroder` for an unbundled medial affine operation
`x * y = φ x + ψ y`. -/
theorem isSchroder_medial_affineOp_iff {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) (hmed : IsMedial Q) :
    IsSchroder Q ↔
      (∀ x : Q, φ (φ x) + ψ (ψ x) = x) ∧ (∀ x : Q, x + x = 0) :=
  (isSchroder_affineOp_iff haff).trans
    (schroder_medial_aux ((isAffineOp_isMedial_iff haff).mp hmed))

/-- Medial-quasigroup characterization of `IsSchroder` for a medial `TQuasigroup φ ψ 0`. -/
theorem isSchroder_medial_tQuasigroup_iff {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q}
    (hmed : IsMedial (TQuasigroup φ ψ (0 : Q))) :
    IsSchroder (TQuasigroup φ ψ (0 : Q)) ↔
      (∀ x : Q, φ (φ x) + ψ (ψ x) = x) ∧ (∀ x : Q, x + x = 0) :=
  isSchroder_tQuasigroup_iff.trans
    (schroder_medial_aux (TQuasigroup.isMedial_tQuasigroup_iff.mp hmed))

/-- Non-vacuity witness on `ZMod 2 × ZMod 2`: taking `φ(a, b) = (b, a + b)` and
`ψ(a, b) = (a + b, a)` yields a nontrivial medial Schröder T-quasigroup. -/
theorem exists_nontrivial_medial_schroder_tQuasigroup :
    ∃ φ ψ : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2),
      Nontrivial (TQuasigroup φ ψ 0) ∧
        IsMedial (TQuasigroup φ ψ 0) ∧
        IsSchroder (TQuasigroup φ ψ 0) := by
  let φ : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) :=
    { toFun := fun p ↦ (p.2, p.1 + p.2)
      invFun := fun p ↦ (p.1 + p.2, p.1)
      left_inv := by decide
      right_inv := by decide
      map_add' := fun x y ↦ Prod.ext rfl (by dsimp only [Prod.snd_add, Prod.fst_add]; abel) }
  let ψ : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) := φ.symm
  have hmed : IsMedial (TQuasigroup φ ψ 0) :=
    TQuasigroup.isMedial_tQuasigroup_iff.mpr fun x ↦ by
      simp only [ψ, AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
  refine ⟨φ, ψ, ⟨⟨TQuasigroup.of (0, 0), TQuasigroup.of (1, 0), ?_⟩⟩, hmed, ?_⟩
  · intro h
    have h0 := congrArg (fun q : TQuasigroup φ ψ 0 ↦ q.val.1) h
    revert h0
    decide
  · rw [isSchroder_medial_tQuasigroup_iff hmed]
    exact ⟨by decide, by decide⟩

end SchroderIdentity

/-! ### T-Quasigroups with Identity `x * (y * (y * x)) = y` -/

section XYYXIdentity

private lemma xyyx_raw_iff {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    (∀ x y : Q, (φ x + ψ (ψ (ψ x))) + (ψ (φ y) + ψ (ψ (φ y))) = y) ↔
      (∀ x : Q, φ x = -(ψ (ψ (ψ x)))) ∧ (∀ y : Q, (ψ^[4]) y + (ψ^[5]) y = -y) := by
  constructor
  · intro H
    have h1 : ∀ x : Q, φ x = -(ψ (ψ (ψ x))) := fun x ↦ by
      have hx := H x 0
      simp only [map_zero, add_zero] at hx
      exact eq_neg_of_add_eq_zero_left hx
    refine ⟨h1, fun y ↦ ?_⟩
    have hy := H 0 y
    simp only [map_zero, zero_add] at hy
    rw [h1 y, map_neg, map_neg] at hy
    change -((ψ^[4]) y) + -((ψ^[5]) y) = y at hy
    rw [← neg_add] at hy
    exact neg_eq_iff_eq_neg.mp hy
  · rintro ⟨h1, h2⟩ x y
    have hx : φ x + ψ (ψ (ψ x)) = 0 := by
      rw [h1 x, neg_add_cancel]
    have hy : ψ (φ y) + ψ (ψ (φ y)) = y := by
      rw [h1 y, map_neg, map_neg, ← neg_add]
      change -((ψ^[4]) y + (ψ^[5]) y) = y
      rw [h2 y, neg_neg]
    rw [hx, hy, zero_add]

private lemma affineOp_xyyx_iff_raw {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) :
    IsXYYX Q ↔ ∀ x y : Q, (φ x + ψ (ψ (ψ x))) + (ψ (φ y) + ψ (ψ (φ y))) = y := by
  rw [isXYYX_iff, isAffineOp_iff] at *
  refine forall₂_congr fun x y ↦ ?_
  have hlhs : x * (y * (y * x)) = (φ x + ψ (ψ (ψ x))) + (ψ (φ y) + ψ (ψ (φ y))) := by
    simp only [haff, add_zero, map_add]
    abel
  rw [hlhs]

private lemma tQuasigroup_xyyx_iff_raw {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    IsXYYX (TQuasigroup φ ψ (0 : Q)) ↔
      ∀ x y : Q, (φ x + ψ (ψ (ψ x))) + (ψ (φ y) + ψ (ψ (φ y))) = y := by
  rw [isXYYX_iff]
  constructor
  · intro h x y
    have hval := congrArg TQuasigroup.val (h (TQuasigroup.of x) (TQuasigroup.of y))
    simp only [TQuasigroup.val_mul, TQuasigroup.val_of, add_zero, map_add] at hval
    calc (φ x + ψ (ψ (ψ x))) + (ψ (φ y) + ψ (ψ (φ y)))
        = φ x + (ψ (φ y) + (ψ (ψ (φ y)) + ψ (ψ (ψ x)))) := by abel
      _ = y := hval
  · intro h x y
    apply TQuasigroup.ext
    simp only [TQuasigroup.val_mul, add_zero, map_add]
    calc φ x.val + (ψ (φ y.val) + (ψ (ψ (φ y.val)) + ψ (ψ (ψ x.val))))
        = (φ x.val + ψ (ψ (ψ x.val))) + (ψ (φ y.val) + ψ (ψ (φ y.val))) := by abel
      _ = y.val := h x.val y.val

/-- Characterization of `IsXYYX` (`x * (y * (y * x)) = y`) for an unbundled affine operation
`x * y = φ x + ψ y`. -/
theorem isXYYX_affineOp_iff {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) :
    IsXYYX Q ↔
      (∀ x : Q, φ x = -(ψ (ψ (ψ x)))) ∧ (∀ y : Q, (ψ^[4]) y + (ψ^[5]) y = -y) :=
  (affineOp_xyyx_iff_raw haff).trans xyyx_raw_iff

/-- Characterization of `IsXYYX` (`x * (y * (y * x)) = y`) for `TQuasigroup φ ψ 0`. -/
theorem isXYYX_tQuasigroup_iff {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    IsXYYX (TQuasigroup φ ψ (0 : Q)) ↔
      (∀ x : Q, φ x = -(ψ (ψ (ψ x)))) ∧ (∀ y : Q, (ψ^[4]) y + (ψ^[5]) y = -y) :=
  tQuasigroup_xyyx_iff_raw.trans xyyx_raw_iff

private lemma xyyx_pointwise_iff_end {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    ((∀ x : Q, φ x = -(ψ (ψ (ψ x)))) ∧ (∀ y : Q, (ψ^[4]) y + (ψ^[5]) y = -y)) ↔
      φ.toAddEnd = -(ψ.toAddEnd ^ 3) ∧ ψ.toAddEnd ^ 4 + ψ.toAddEnd ^ 5 = -1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · ext x
      change φ x = -((ψ.toAddEnd ^ 3) x)
      rw [← ψ.iterate_eq_end_pow]
      exact h1 x
    · ext y
      change (ψ.toAddEnd ^ 4) y + (ψ.toAddEnd ^ 5) y = -y
      rw [← ψ.iterate_eq_end_pow, ← ψ.iterate_eq_end_pow]
      exact h2 y
  · rintro ⟨h1, h2⟩
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have hx := DFunLike.congr_fun h1 x
      change φ x = -((ψ.toAddEnd ^ 3) x) at hx
      rw [← ψ.iterate_eq_end_pow] at hx
      exact hx
    · have hy := DFunLike.congr_fun h2 y
      change (ψ.toAddEnd ^ 4) y + (ψ.toAddEnd ^ 5) y = -y at hy
      rw [← ψ.iterate_eq_end_pow, ← ψ.iterate_eq_end_pow] at hy
      exact hy

/-- Endomorphism-ring characterization of `IsXYYX` for an unbundled affine operation
`x * y = φ x + ψ y`. -/
theorem isXYYX_affineOp_iff_end {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) :
    IsXYYX Q ↔
      φ.toAddEnd = -(ψ.toAddEnd ^ 3) ∧ ψ.toAddEnd ^ 4 + ψ.toAddEnd ^ 5 = -1 :=
  (isXYYX_affineOp_iff haff).trans xyyx_pointwise_iff_end

/-- Endomorphism-ring characterization of `IsXYYX` for `TQuasigroup φ ψ 0`. -/
theorem isXYYX_tQuasigroup_iff_end {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    IsXYYX (TQuasigroup φ ψ (0 : Q)) ↔
      φ.toAddEnd = -(ψ.toAddEnd ^ 3) ∧ ψ.toAddEnd ^ 4 + ψ.toAddEnd ^ 5 = -1 :=
  isXYYX_tQuasigroup_iff.trans xyyx_pointwise_iff_end

/-- Any unbundled affine operation `x * y = φ x + ψ y` satisfying `x * (y * (y * x)) = y` is
automatically medial. -/
theorem isXYYX_affineOp_isMedial {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) (hxyyx : IsXYYX Q) :
    IsMedial Q := by
  obtain ⟨h1, -⟩ := (isXYYX_affineOp_iff haff).mp hxyyx
  refine (isAffineOp_isMedial_iff haff).mpr fun x ↦ ?_
  rw [h1 (ψ x), h1 x, map_neg]

/-- Any bundled T-quasigroup `TQuasigroup φ ψ 0` satisfying `x * (y * (y * x)) = y` is
automatically medial. -/
theorem isXYYX_tQuasigroup_isMedial {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q}
    (hxyyx : IsXYYX (TQuasigroup φ ψ (0 : Q))) :
    IsMedial (TQuasigroup φ ψ (0 : Q)) := by
  obtain ⟨h1, -⟩ := isXYYX_tQuasigroup_iff.mp hxyyx
  refine TQuasigroup.isMedial_tQuasigroup_iff.mpr fun x ↦ ?_
  rw [h1 (ψ x), h1 x, map_neg]

private lemma xyyx_medial_raw_iff {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q}
    (hcomm : ∀ z : Q, φ (ψ z) = ψ (φ z)) :
    (∀ x y : Q, (φ x + ψ (ψ (ψ x))) + (ψ (φ y) + ψ (ψ (φ y))) = y) ↔
      (∀ x : Q, φ x = -(ψ (ψ (ψ x)))) ∧ (∀ y : Q, (ψ^[4]) y + (ψ^[5]) y = -y) := by
  constructor
  · exact xyyx_raw_iff.mp
  · rintro ⟨h1, h2⟩ x y
    have hx : φ x + ψ (ψ (ψ x)) = 0 := by
      rw [h1 x, neg_add_cancel]
    have hy : ψ (φ y) + ψ (ψ (φ y)) = y := by
      rw [← hcomm y, ← hcomm (ψ y), h1 (ψ y), h1 (ψ (ψ y)), ← neg_add]
      change -((ψ^[4]) y + (ψ^[5]) y) = y
      rw [h2 y, neg_neg]
    rw [hx, hy, zero_add]

/-- Medial-quasigroup characterization of `IsXYYX` for an unbundled medial affine operation
`x * y = φ x + ψ y`. -/
theorem isXYYX_medial_affineOp_iff {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) (hmed : IsMedial Q) :
    IsXYYX Q ↔
      (∀ x : Q, φ x = -(ψ (ψ (ψ x)))) ∧ (∀ y : Q, (ψ^[4]) y + (ψ^[5]) y = -y) :=
  (affineOp_xyyx_iff_raw haff).trans
    (xyyx_medial_raw_iff ((isAffineOp_isMedial_iff haff).mp hmed))

/-- Medial-quasigroup characterization of `IsXYYX` for a medial `TQuasigroup φ ψ 0`. -/
theorem isXYYX_medial_tQuasigroup_iff {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q}
    (hmed : IsMedial (TQuasigroup φ ψ (0 : Q))) :
    IsXYYX (TQuasigroup φ ψ (0 : Q)) ↔
      (∀ x : Q, φ x = -(ψ (ψ (ψ x)))) ∧ (∀ y : Q, (ψ^[4]) y + (ψ^[5]) y = -y) :=
  tQuasigroup_xyyx_iff_raw.trans
    (xyyx_medial_raw_iff (TQuasigroup.isMedial_tQuasigroup_iff.mp hmed))

/-! #### Modular Examples for `IsXYYX` -/

private lemma isXYYX_tQuasigroup_zmodMul_of_eq {n : ℕ} (u v : (ZMod n)ˣ)
    (h1 : (u : ZMod n) = -((v : ZMod n) ^ 3))
    (h2 : (v : ZMod n) ^ 4 + (v : ZMod n) ^ 5 = -1) :
    IsXYYX (TQuasigroup (zmodMulAddEquiv u) (zmodMulAddEquiv v) 0) := by
  rw [isXYYX_medial_tQuasigroup_iff (isMedial_tQuasigroup_zmodMul u v)]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [zmodMulAddEquiv_apply, zmodMulAddEquiv_apply, zmodMulAddEquiv_apply,
      zmodMulAddEquiv_apply, h1]
    ring
  · rw [zmodMulAddEquiv_iterate, zmodMulAddEquiv_iterate, ← add_mul, h2, neg_one_mul]

/-- The T-quasigroup `x * y = 8 * x - 2 * y` on `ZMod 15` is medial and satisfies
`x * (y * (y * x)) = y`. -/
theorem ex4ZMod15 :
    IsMedial (TQuasigroup
      (zmodMulAddEquiv (⟨8, 2, by decide, by decide⟩ : (ZMod 15)ˣ))
      (zmodMulAddEquiv (⟨-2, 7, by decide, by decide⟩ : (ZMod 15)ˣ)) 0) ∧
    IsXYYX (TQuasigroup
      (zmodMulAddEquiv (⟨8, 2, by decide, by decide⟩ : (ZMod 15)ˣ))
      (zmodMulAddEquiv (⟨-2, 7, by decide, by decide⟩ : (ZMod 15)ˣ)) 0) :=
  ⟨isMedial_tQuasigroup_zmodMul _ _,
   isXYYX_tQuasigroup_zmodMul_of_eq _ _ (by decide) (by decide)⟩

/-- The T-quasigroup `x * y = 4 * x - 3 * y` on `ZMod 23` is medial and satisfies
`x * (y * (y * x)) = y`. -/
theorem ex5ZMod23 :
    IsMedial (TQuasigroup
      (zmodMulAddEquiv (⟨4, 6, by decide, by decide⟩ : (ZMod 23)ˣ))
      (zmodMulAddEquiv (⟨-3, 15, by decide, by decide⟩ : (ZMod 23)ˣ)) 0) ∧
    IsXYYX (TQuasigroup
      (zmodMulAddEquiv (⟨4, 6, by decide, by decide⟩ : (ZMod 23)ˣ))
      (zmodMulAddEquiv (⟨-3, 15, by decide, by decide⟩ : (ZMod 23)ˣ)) 0) :=
  ⟨isMedial_tQuasigroup_zmodMul _ _,
   isXYYX_tQuasigroup_zmodMul_of_eq _ _ (by decide) (by decide)⟩

/-- The T-quasigroup `x * y = 27 * x - 3 * y` on `ZMod 161` is medial and satisfies
`x * (y * (y * x)) = y`. -/
theorem ex6ZMod161 :
    IsMedial (TQuasigroup
      (zmodMulAddEquiv (⟨27, 6, by decide, by decide⟩ : (ZMod 161)ˣ))
      (zmodMulAddEquiv (⟨-3, 107, by decide, by decide⟩ : (ZMod 161)ˣ)) 0) ∧
    IsXYYX (TQuasigroup
      (zmodMulAddEquiv (⟨27, 6, by decide, by decide⟩ : (ZMod 161)ˣ))
      (zmodMulAddEquiv (⟨-3, 107, by decide, by decide⟩ : (ZMod 161)ˣ)) 0) :=
  ⟨isMedial_tQuasigroup_zmodMul _ _,
   isXYYX_tQuasigroup_zmodMul_of_eq _ _ (by decide) (by decide)⟩

end XYYXIdentity

/-! ### T-Quasigroups with Stein's Third Identity -/

section SteinThirdIdentity

private lemma steinThird_raw_iff {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    (∀ x y : Q, (φ (φ x) + ψ (ψ x)) + (φ (ψ y) + ψ (φ y)) = y) ↔
      (∀ x : Q, φ (φ x) + ψ (ψ x) = 0) ∧ (∀ y : Q, φ (ψ y) + ψ (φ y) = y) := by
  constructor
  · intro H
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have hx := H x 0
      simpa only [map_zero, add_zero] using hx
    · have hy := H 0 y
      simpa only [map_zero, zero_add] using hy
  · rintro ⟨h1, h2⟩ x y
    rw [h1 x, h2 y, zero_add]

private lemma affineOp_steinThird_iff_raw {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) :
    IsSteinThird Q ↔ ∀ x y : Q, (φ (φ x) + ψ (ψ x)) + (φ (ψ y) + ψ (φ y)) = y := by
  rw [isSteinThird_iff, isAffineOp_iff] at *
  refine forall₂_congr fun x y ↦ ?_
  have hlhs : (x * y) * (y * x) = (φ (φ x) + ψ (ψ x)) + (φ (ψ y) + ψ (φ y)) := by
    simp only [haff, add_zero, map_add]
    abel
  rw [hlhs]

private lemma tQuasigroup_steinThird_iff_raw {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    IsSteinThird (TQuasigroup φ ψ (0 : Q)) ↔
      ∀ x y : Q, (φ (φ x) + ψ (ψ x)) + (φ (ψ y) + ψ (φ y)) = y := by
  rw [isSteinThird_iff]
  constructor
  · intro h x y
    have hval := congrArg TQuasigroup.val (h (TQuasigroup.of x) (TQuasigroup.of y))
    simp only [TQuasigroup.val_mul, TQuasigroup.val_of, add_zero, map_add] at hval
    calc (φ (φ x) + ψ (ψ x)) + (φ (ψ y) + ψ (φ y))
        = φ (φ x) + φ (ψ y) + (ψ (φ y) + ψ (ψ x)) := by abel
      _ = y := hval
  · intro h x y
    apply TQuasigroup.ext
    simp only [TQuasigroup.val_mul, add_zero, map_add]
    calc φ (φ x.val) + φ (ψ y.val) + (ψ (φ y.val) + ψ (ψ x.val))
        = (φ (φ x.val) + ψ (ψ x.val)) + (φ (ψ y.val) + ψ (φ y.val)) := by abel
      _ = y.val := h x.val y.val

/-- Characterization of Stein's third identity `(x * y) * (y * x) = y` for an unbundled affine
operation `x * y = φ x + ψ y`. -/
theorem isSteinThird_affineOp_iff {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) :
    IsSteinThird Q ↔
      (∀ x : Q, φ (φ x) + ψ (ψ x) = 0) ∧ (∀ y : Q, φ (ψ y) + ψ (φ y) = y) :=
  (affineOp_steinThird_iff_raw haff).trans steinThird_raw_iff

/-- Characterization of Stein's third identity `(x * y) * (y * x) = y` for
`TQuasigroup φ ψ 0`. -/
theorem isSteinThird_tQuasigroup_iff {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    IsSteinThird (TQuasigroup φ ψ (0 : Q)) ↔
      (∀ x : Q, φ (φ x) + ψ (ψ x) = 0) ∧ (∀ y : Q, φ (ψ y) + ψ (φ y) = y) :=
  tQuasigroup_steinThird_iff_raw.trans steinThird_raw_iff

private lemma steinThird_pointwise_iff_end {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    ((∀ x : Q, φ (φ x) + ψ (ψ x) = 0) ∧ (∀ y : Q, φ (ψ y) + ψ (φ y) = y)) ↔
      φ.toAddEnd ^ 2 + ψ.toAddEnd ^ 2 = 0 ∧
        φ.toAddEnd * ψ.toAddEnd + ψ.toAddEnd * φ.toAddEnd = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by ext x; exact h1 x, by ext y; exact h2 y⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x ↦ DFunLike.congr_fun h1 x, fun y ↦ DFunLike.congr_fun h2 y⟩

/-- Endomorphism-ring characterization of `IsSteinThird` for an unbundled affine operation
`x * y = φ x + ψ y`. -/
theorem isSteinThird_affineOp_iff_end {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) :
    IsSteinThird Q ↔
      φ.toAddEnd ^ 2 + ψ.toAddEnd ^ 2 = 0 ∧
        φ.toAddEnd * ψ.toAddEnd + ψ.toAddEnd * φ.toAddEnd = 1 :=
  (isSteinThird_affineOp_iff haff).trans steinThird_pointwise_iff_end

/-- Endomorphism-ring characterization of `IsSteinThird` for `TQuasigroup φ ψ 0`. -/
theorem isSteinThird_tQuasigroup_iff_end {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    IsSteinThird (TQuasigroup φ ψ (0 : Q)) ↔
      φ.toAddEnd ^ 2 + ψ.toAddEnd ^ 2 = 0 ∧
        φ.toAddEnd * ψ.toAddEnd + ψ.toAddEnd * φ.toAddEnd = 1 :=
  isSteinThird_tQuasigroup_iff.trans steinThird_pointwise_iff_end

private lemma steinThird_medial_aux {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q}
    (hcomm : ∀ y : Q, φ (ψ y) = ψ (φ y)) :
    ((∀ x : Q, φ (φ x) + ψ (ψ x) = 0) ∧ (∀ y : Q, φ (ψ y) + ψ (φ y) = y)) ↔
      (∀ x : Q, φ (φ x) + ψ (ψ x) = 0) ∧ (∀ y : Q, 2 • φ (ψ y) = y) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y ↦ ?_⟩
    rw [two_nsmul]
    calc φ (ψ y) + φ (ψ y) = φ (ψ y) + ψ (φ y) := by rw [hcomm y]
      _ = y := h2 y
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y ↦ ?_⟩
    rw [← hcomm y, ← two_nsmul]
    exact h2 y

/-- Medial-quasigroup characterization of `IsSteinThird` for an unbundled medial affine operation
`x * y = φ x + ψ y`. -/
theorem isSteinThird_medial_affineOp_iff {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) (hmed : IsMedial Q) :
    IsSteinThird Q ↔
      (∀ x : Q, φ (φ x) + ψ (ψ x) = 0) ∧ (∀ y : Q, 2 • φ (ψ y) = y) :=
  (isSteinThird_affineOp_iff haff).trans
    (steinThird_medial_aux ((isAffineOp_isMedial_iff haff).mp hmed))

/-- Medial-quasigroup characterization of `IsSteinThird` for a medial `TQuasigroup φ ψ 0`. -/
theorem isSteinThird_medial_tQuasigroup_iff {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q}
    (hmed : IsMedial (TQuasigroup φ ψ (0 : Q))) :
    IsSteinThird (TQuasigroup φ ψ (0 : Q)) ↔
      (∀ x : Q, φ (φ x) + ψ (ψ x) = 0) ∧ (∀ y : Q, 2 • φ (ψ y) = y) :=
  isSteinThird_tQuasigroup_iff.trans
    (steinThird_medial_aux (TQuasigroup.isMedial_tQuasigroup_iff.mp hmed))

private lemma steinThird_medial_pointwise_iff_end {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    ((∀ x : Q, φ (φ x) + ψ (ψ x) = 0) ∧ (∀ y : Q, 2 • φ (ψ y) = y)) ↔
      φ.toAddEnd ^ 2 + ψ.toAddEnd ^ 2 = 0 ∧ 2 * (φ.toAddEnd * ψ.toAddEnd) = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by ext x; exact h1 x, ?_⟩
    ext y
    rw [two_mul]
    change φ (ψ y) + φ (ψ y) = y
    rw [← two_nsmul]
    exact h2 y
  · rintro ⟨h1, h2⟩
    refine ⟨fun x ↦ DFunLike.congr_fun h1 x, fun y ↦ ?_⟩
    have hy := DFunLike.congr_fun h2 y
    rw [two_mul] at hy
    change φ (ψ y) + φ (ψ y) = y at hy
    rwa [two_nsmul]

/-- Endomorphism-ring characterization of `IsSteinThird` for an unbundled medial affine
operation `x * y = φ x + ψ y`. -/
theorem isSteinThird_medial_affineOp_iff_end {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) (hmed : IsMedial Q) :
    IsSteinThird Q ↔
      φ.toAddEnd ^ 2 + ψ.toAddEnd ^ 2 = 0 ∧ 2 * (φ.toAddEnd * ψ.toAddEnd) = 1 :=
  (isSteinThird_medial_affineOp_iff haff hmed).trans steinThird_medial_pointwise_iff_end

/-- Endomorphism-ring characterization of `IsSteinThird` for a medial `TQuasigroup φ ψ 0`. -/
theorem isSteinThird_medial_tQuasigroup_iff_end {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q}
    (hmed : IsMedial (TQuasigroup φ ψ (0 : Q))) :
    IsSteinThird (TQuasigroup φ ψ (0 : Q)) ↔
      φ.toAddEnd ^ 2 + ψ.toAddEnd ^ 2 = 0 ∧ 2 * (φ.toAddEnd * ψ.toAddEnd) = 1 :=
  (isSteinThird_medial_tQuasigroup_iff hmed).trans steinThird_medial_pointwise_iff_end

/-! #### Modular Examples for Stein's Third Identity -/

private lemma isSteinThird_tQuasigroup_zmodMul_of_eq {n : ℕ} (u v : (ZMod n)ˣ)
    (h1 : (u : ZMod n) ^ 2 + (v : ZMod n) ^ 2 = 0)
    (h2 : 2 * ((u : ZMod n) * (v : ZMod n)) = 1) :
    IsSteinThird (TQuasigroup (zmodMulAddEquiv u) (zmodMulAddEquiv v) 0) := by
  rw [isSteinThird_medial_tQuasigroup_iff (isMedial_tQuasigroup_zmodMul u v)]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [zmodMulAddEquiv_apply, zmodMulAddEquiv_apply, zmodMulAddEquiv_apply,
      zmodMulAddEquiv_apply]
    calc (u : ZMod n) * ((u : ZMod n) * x) + (v : ZMod n) * ((v : ZMod n) * x)
        = ((u : ZMod n) ^ 2 + (v : ZMod n) ^ 2) * x := by ring
      _ = 0 := by rw [h1, zero_mul]
  · rw [zmodMulAddEquiv_apply, zmodMulAddEquiv_apply]
    calc 2 • ((u : ZMod n) * ((v : ZMod n) * y))
        = (2 * ((u : ZMod n) * (v : ZMod n))) * y := by rw [two_nsmul]; ring
      _ = y := by rw [h2, one_mul]

/-- The T-quasigroup `x * y = x + 3 * y` on `ZMod 5` is medial and satisfies Stein's third
identity. -/
theorem ex7ZMod5_a :
    IsMedial (TQuasigroup
      (zmodMulAddEquiv (⟨1, 1, by decide, by decide⟩ : (ZMod 5)ˣ))
      (zmodMulAddEquiv (⟨3, 2, by decide, by decide⟩ : (ZMod 5)ˣ)) 0) ∧
    IsSteinThird (TQuasigroup
      (zmodMulAddEquiv (⟨1, 1, by decide, by decide⟩ : (ZMod 5)ˣ))
      (zmodMulAddEquiv (⟨3, 2, by decide, by decide⟩ : (ZMod 5)ˣ)) 0) :=
  ⟨isMedial_tQuasigroup_zmodMul _ _,
   isSteinThird_tQuasigroup_zmodMul_of_eq _ _ (by decide) (by decide)⟩

/-- The T-quasigroup `x * y = 4 * x + 2 * y` on `ZMod 5` is medial and satisfies Stein's third
identity. -/
theorem ex8ZMod5_b :
    IsMedial (TQuasigroup
      (zmodMulAddEquiv (⟨4, 4, by decide, by decide⟩ : (ZMod 5)ˣ))
      (zmodMulAddEquiv (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ)) 0) ∧
    IsSteinThird (TQuasigroup
      (zmodMulAddEquiv (⟨4, 4, by decide, by decide⟩ : (ZMod 5)ˣ))
      (zmodMulAddEquiv (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ)) 0) :=
  ⟨isMedial_tQuasigroup_zmodMul _ _,
   isSteinThird_tQuasigroup_zmodMul_of_eq _ _ (by decide) (by decide)⟩

/-- The T-quasigroup `x * y = 2 * x + 10 * y` on `ZMod 13` is medial and satisfies Stein's third
identity. -/
theorem ex9ZMod13 :
    IsMedial (TQuasigroup
      (zmodMulAddEquiv (⟨2, 7, by decide, by decide⟩ : (ZMod 13)ˣ))
      (zmodMulAddEquiv (⟨10, 4, by decide, by decide⟩ : (ZMod 13)ˣ)) 0) ∧
    IsSteinThird (TQuasigroup
      (zmodMulAddEquiv (⟨2, 7, by decide, by decide⟩ : (ZMod 13)ˣ))
      (zmodMulAddEquiv (⟨10, 4, by decide, by decide⟩ : (ZMod 13)ˣ)) 0) :=
  ⟨isMedial_tQuasigroup_zmodMul _ _,
   isSteinThird_tQuasigroup_zmodMul_of_eq _ _ (by decide) (by decide)⟩

/-- The T-quasigroup `x * y = 6 * x + 10 * y` on `ZMod 17` is medial and satisfies Stein's third
identity. -/
theorem ex10ZMod17 :
    IsMedial (TQuasigroup
      (zmodMulAddEquiv (⟨6, 3, by decide, by decide⟩ : (ZMod 17)ˣ))
      (zmodMulAddEquiv (⟨10, 12, by decide, by decide⟩ : (ZMod 17)ˣ)) 0) ∧
    IsSteinThird (TQuasigroup
      (zmodMulAddEquiv (⟨6, 3, by decide, by decide⟩ : (ZMod 17)ˣ))
      (zmodMulAddEquiv (⟨10, 12, by decide, by decide⟩ : (ZMod 17)ˣ)) 0) :=
  ⟨isMedial_tQuasigroup_zmodMul _ _,
   isSteinThird_tQuasigroup_zmodMul_of_eq _ _ (by decide) (by decide)⟩

/-- The T-quasigroup `x * y = 8 * x + 20 * y` on `ZMod 29` is medial and satisfies Stein's third
identity. -/
theorem ex11ZMod29 :
    IsMedial (TQuasigroup
      (zmodMulAddEquiv (⟨8, 11, by decide, by decide⟩ : (ZMod 29)ˣ))
      (zmodMulAddEquiv (⟨20, 16, by decide, by decide⟩ : (ZMod 29)ˣ)) 0) ∧
    IsSteinThird (TQuasigroup
      (zmodMulAddEquiv (⟨8, 11, by decide, by decide⟩ : (ZMod 29)ˣ))
      (zmodMulAddEquiv (⟨20, 16, by decide, by decide⟩ : (ZMod 29)ˣ)) 0) :=
  ⟨isMedial_tQuasigroup_zmodMul _ _,
   isSteinThird_tQuasigroup_zmodMul_of_eq _ _ (by decide) (by decide)⟩

/-- The T-quasigroup `x * y = 3 * x + 11 * y` on `ZMod 65` is medial and satisfies Stein's third
identity. -/
theorem ex12ZMod65 :
    IsMedial (TQuasigroup
      (zmodMulAddEquiv (⟨3, 22, by decide, by decide⟩ : (ZMod 65)ˣ))
      (zmodMulAddEquiv (⟨11, 6, by decide, by decide⟩ : (ZMod 65)ˣ)) 0) ∧
    IsSteinThird (TQuasigroup
      (zmodMulAddEquiv (⟨3, 22, by decide, by decide⟩ : (ZMod 65)ˣ))
      (zmodMulAddEquiv (⟨11, 6, by decide, by decide⟩ : (ZMod 65)ˣ)) 0) :=
  ⟨isMedial_tQuasigroup_zmodMul _ _,
   isSteinThird_tQuasigroup_zmodMul_of_eq _ _ (by decide) (by decide)⟩

end SteinThirdIdentity

end Papers.arxiv_2206_12844
