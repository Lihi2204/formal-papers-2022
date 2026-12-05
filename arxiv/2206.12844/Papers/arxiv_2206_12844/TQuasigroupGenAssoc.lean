module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Shcherbacov, "Schroder T-quasigroups",
   arXiv:2206.12844, https://arxiv.org/abs/2206.12844. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_12844.FinTable

import Mathlib.Tactic.Abel

/-!
# Generalized Associativity in T-Quasigroups

Formalization of Subsection 2.1 of V. A. Shcherbacov's preprint *"Schröder T-quasigroups"*
(`arXiv:2206.12844`, CC0 1.0):

- Forward implications and repaired characterizations of `IsSchroderGenAssoc` for unbundled affine
  operations `IsAffineOp φ ψ 0` and bundled `TQuasigroup φ ψ 0` (pointwise, in `AddMonoid.End`,
  as abelian 2-groups, and under mediality).
- Counterexample `kleinSwapCounterexample_refutes_converse` on `ZMod 2 × ZMod 2` refuting the
  unguarded reverse direction of the Subsection 2.1 theorem and corollary.
- The `GL(3, 2)` example on `Fin 3 → ZMod 2`: the automorphisms `gl32PhiEquiv` and `gl32PsiEquiv`,
  comparison with the printed `8 × 8` table `gl32PrintedTbl`, refutation of `IsSchroderGenAssoc`
  for `TQuasigroup gl32PhiEquiv gl32PsiEquiv 0` and of the printed addition-table entry `(4, 3)`,
  and verification that the swapped operation `TQuasigroup gl32PsiEquiv gl32PhiEquiv 0` is medial
  and satisfies `IsSchroderGenAssoc`.

## Source correspondence

`main.tex` (Subsection 2.1, lines 517--625):
- Theorem (lines 523--525) & Corollary (lines 563--565):
  `isSchroderGenAssoc_imp_of_affineOp`, `isSchroderGenAssoc_tQuasigroup_imp`,
  `kleinSwapCounterexample_refutes_converse`, `isSchroderGenAssoc_affineOp_iff`,
  `isSchroderGenAssoc_tQuasigroup_iff`, `isSchroderGenAssoc_medial_affineOp_iff`,
  `isSchroderGenAssoc_medial_tQuasigroup_iff`.
- Example on `GL(3, 2)` (lines 570--625): `gl32PhiEquiv`, `gl32PsiEquiv`, `fin8EquivZ2Cube`,
  `gl32PrintedTbl`, `gl32PrintedTbl_eq_tQuasigroup`, `gl32PrintedTbl_isMedial`,
  `gl32PrintedTbl_not_isSchroderGenAssoc`, `gl32PhiPsi_not_isSchroderGenAssoc`,
  `gl32PsiPhi_isMedial`, `gl32PsiPhi_isSchroderGenAssoc`, `gl32_line582_addition_refutation`.
-/

public section

namespace Papers.arxiv_2206_12844

open Quasigroup

/-! ### Generalized Associativity in T-Quasigroups -/

section SchroderGenAssoc

private lemma schroderGenAssoc_raw_imp {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q}
    (H : ∀ x y z : Q, (φ (φ y) + ψ (ψ (ψ y))) + (φ (ψ z) + ψ (φ z)) + ψ (ψ (φ x)) = x) :
    (∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
      (∀ x : Q, (φ^[7]) x = x) ∧
      (∀ x : Q, (ψ^[14]) x = x) ∧
      (∀ z : Q, φ (ψ z) + ψ (φ z) = 0) ∧
      (∀ x : Q, x + x = 0) ∧
      (∀ x : Q, (ψ^[7]) x = -x) := by
  have h1 : ∀ x : Q, φ x = ψ.symm (ψ.symm x) := fun x ↦ by
    have hx := H x 0 0
    simp only [map_zero, add_zero, zero_add] at hx
    calc φ x = ψ.symm (ψ (φ x)) := (ψ.symm_apply_apply (φ x)).symm
      _ = ψ.symm (ψ.symm (ψ (ψ (φ x)))) :=
          congrArg ψ.symm (ψ.symm_apply_apply (ψ (φ x))).symm
      _ = ψ.symm (ψ.symm x) := by rw [hx]
  have hψ2φ : ∀ x : Q, ψ (ψ (φ x)) = x := fun x ↦ by
    rw [h1 x, ψ.apply_symm_apply, ψ.apply_symm_apply]
  have h2 : ∀ z : Q, φ (ψ z) + ψ (φ z) = 0 := fun z ↦ by
    have hz := H 0 0 z
    simpa only [map_zero, add_zero, zero_add] using hz
  have h3 : ∀ y : Q, φ (φ y) + ψ (ψ (ψ y)) = 0 := fun y ↦ by
    have hy := H 0 y 0
    simpa only [map_zero, add_zero] using hy
  have h7 : ∀ y : Q, (ψ^[7]) y = -y := fun y ↦ by
    have h4 : (ψ^[4]) (φ (φ y) + ψ (ψ (ψ y))) = 0 := by
      rw [h3 y, ψ.iterate_eq_end_pow, map_zero]
    rw [ψ.iterate_eq_end_pow, map_add, ← ψ.iterate_eq_end_pow, ← ψ.iterate_eq_end_pow] at h4
    have hφ2 : (ψ^[4]) (φ (φ y)) = y := by
      change ψ (ψ (ψ (ψ (φ (φ y))))) = y
      rw [hψ2φ (φ y), hψ2φ y]
    have hψ7 : (ψ^[4]) (ψ (ψ (ψ y))) = (ψ^[7]) y := rfl
    rw [hφ2, hψ7] at h4
    exact eq_neg_of_add_eq_zero_right h4
  have h14 : ∀ x : Q, (ψ^[14]) x = x := fun x ↦ by
    have h7' : ∀ u : Q, (ψ.toAddEnd ^ 7) u = -u := fun u ↦ by
      rw [← ψ.iterate_eq_end_pow]
      exact h7 u
    have hpow : (14 : ℕ) = 7 + 7 := rfl
    rw [ψ.iterate_eq_end_pow, hpow, pow_add]
    change (ψ.toAddEnd ^ 7) ((ψ.toAddEnd ^ 7) x) = x
    rw [h7', h7', neg_neg]
  have hφ7 : ∀ x : Q, (φ^[7]) x = x := fun x ↦ by
    have hψ14_end : ψ.toAddEnd ^ 14 = 1 := by
      ext z
      rw [← ψ.iterate_eq_end_pow]
      exact h14 z
    have hφ_end : φ.toAddEnd = ψ.symm.toAddEnd ^ 2 := by
      ext z
      exact h1 z
    have hcomm_end : Commute ψ.toAddEnd ψ.symm.toAddEnd := by
      change ψ.toAddEnd * ψ.symm.toAddEnd = ψ.symm.toAddEnd * ψ.toAddEnd
      rw [AddEquiv.toAddEnd_mul_symm, AddEquiv.symm_mul_toAddEnd]
    have hφ7_end : φ.toAddEnd ^ 7 = 1 := by
      rw [hφ_end, ← pow_mul]
      calc ψ.symm.toAddEnd ^ (2 * 7)
          = 1 * ψ.symm.toAddEnd ^ 14 := by rw [one_mul]
        _ = (ψ.toAddEnd ^ 14) * ψ.symm.toAddEnd ^ 14 := by rw [hψ14_end]
        _ = (ψ.toAddEnd * ψ.symm.toAddEnd) ^ 14 := (hcomm_end.mul_pow 14).symm
        _ = 1 := by rw [AddEquiv.toAddEnd_mul_symm, one_pow]
    rw [φ.iterate_eq_end_pow, hφ7_end, AddMonoid.End.one_apply]
  have h2grp : ∀ x : Q, x + x = 0 := fun x ↦ by
    have hz := h2 (ψ x)
    rw [h1 (ψ (ψ x)), ψ.symm_apply_apply, ψ.symm_apply_apply, h1 (ψ x), ψ.apply_symm_apply,
      ψ.symm_apply_apply] at hz
    exact hz
  exact ⟨h1, hφ7, h14, h2, h2grp, h7⟩

private lemma schroderGenAssoc_raw_iff {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    (∀ x y z : Q, (φ (φ y) + ψ (ψ (ψ y))) + (φ (ψ z) + ψ (φ z)) + ψ (ψ (φ x)) = x) ↔
      (∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
        (∀ x : Q, (ψ^[7]) x = -x) ∧
        (∀ z : Q, φ (ψ z) + ψ (φ z) = 0) := by
  constructor
  · intro H
    obtain ⟨h1, _, _, h2, _, h7⟩ := schroderGenAssoc_raw_imp H
    exact ⟨h1, h7, h2⟩
  · rintro ⟨h1, h7, h2⟩ x y z
    have hψ2φ : ψ (ψ (φ x)) = x := by
      rw [h1 x, ψ.apply_symm_apply, ψ.apply_symm_apply]
    have h3 : φ (φ y) + ψ (ψ (ψ y)) = 0 := by
      apply (ψ.injective.iterate 4)
      have h4 : (ψ^[4]) (φ (φ y) + ψ (ψ (ψ y))) =
          (ψ^[4]) (φ (φ y)) + (ψ^[4]) (ψ (ψ (ψ y))) := by
        rw [ψ.iterate_eq_end_pow, map_add, ← ψ.iterate_eq_end_pow, ← ψ.iterate_eq_end_pow]
      have hφ2 : (ψ^[4]) (φ (φ y)) = y := by
        change ψ (ψ (ψ (ψ (φ (φ y))))) = y
        rw [h1 (φ y), ψ.apply_symm_apply, ψ.apply_symm_apply, h1 y, ψ.apply_symm_apply,
          ψ.apply_symm_apply]
      have hψ7 : (ψ^[4]) (ψ (ψ (ψ y))) = (ψ^[7]) y := rfl
      have h0 : (ψ^[4]) (0 : Q) = 0 := by
        rw [ψ.iterate_eq_end_pow, map_zero]
      rw [h4, hφ2, hψ7, h7 y, add_neg_cancel, h0]
    rw [h3, h2 z, hψ2φ, zero_add, zero_add]

private lemma affineOp_schroderGenAssoc_iff_raw {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) :
    IsSchroderGenAssoc Q ↔
      ∀ x y z : Q, (φ (φ y) + ψ (ψ (ψ y))) + (φ (ψ z) + ψ (φ z)) + ψ (ψ (φ x)) = x := by
  rw [isSchroderGenAssoc_iff, isAffineOp_iff] at *
  refine forall₃_congr fun x y z ↦ ?_
  have hlhs : (y * z) * (z * (x * y)) =
      (φ (φ y) + ψ (ψ (ψ y))) + (φ (ψ z) + ψ (φ z)) + ψ (ψ (φ x)) := by
    simp only [haff, add_zero, map_add]
    abel
  rw [hlhs]

private lemma tQuasigroup_schroderGenAssoc_iff_raw {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    IsSchroderGenAssoc (TQuasigroup φ ψ (0 : Q)) ↔
      ∀ x y z : Q, (φ (φ y) + ψ (ψ (ψ y))) + (φ (ψ z) + ψ (φ z)) + ψ (ψ (φ x)) = x := by
  rw [isSchroderGenAssoc_iff]
  constructor
  · intro h x y z
    have hval := congrArg TQuasigroup.val
      (h (TQuasigroup.of x) (TQuasigroup.of y) (TQuasigroup.of z))
    simp only [TQuasigroup.val_mul, TQuasigroup.val_of, add_zero, map_add] at hval
    calc (φ (φ y) + ψ (ψ (ψ y))) + (φ (ψ z) + ψ (φ z)) + ψ (ψ (φ x))
        = φ (φ y) + φ (ψ z) + (ψ (φ z) + (ψ (ψ (φ x)) + ψ (ψ (ψ y)))) := by abel
      _ = x := hval
  · intro h x y z
    apply TQuasigroup.ext
    simp only [TQuasigroup.val_mul, add_zero, map_add]
    calc φ (φ y.val) + φ (ψ z.val) +
          (ψ (φ z.val) + (ψ (ψ (φ x.val)) + ψ (ψ (ψ y.val))))
        = (φ (φ y.val) + ψ (ψ (ψ y.val))) +
            (φ (ψ z.val) + ψ (φ z.val)) + ψ (ψ (φ x.val)) := by abel
      _ = x.val := h x.val y.val z.val

/-- Forward direction for unbundled affine T-quasigroups `x * y = φ x + ψ y`: Schröder's
identity of generalized associativity implies `φ = ψ⁻²`, `φ^[7] = id`, `ψ^[14] = id`,
`φ (ψ z) + ψ (φ z) = 0`, `x + x = 0`, and `ψ^[7] = -id`. -/
theorem isSchroderGenAssoc_imp_of_affineOp {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) (hsch : IsSchroderGenAssoc Q) :
    (∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
      (∀ x : Q, (φ^[7]) x = x) ∧
      (∀ x : Q, (ψ^[14]) x = x) ∧
      (∀ z : Q, φ (ψ z) + ψ (φ z) = 0) ∧
      (∀ x : Q, x + x = 0) ∧
      (∀ x : Q, (ψ^[7]) x = -x) :=
  schroderGenAssoc_raw_imp ((affineOp_schroderGenAssoc_iff_raw haff).mp hsch)

/-- Forward direction for bundled T-quasigroups `TQuasigroup φ ψ 0`: Schröder's identity of
generalized associativity implies `φ = ψ⁻²`, `φ^[7] = id`, `ψ^[14] = id`,
`φ (ψ z) + ψ (φ z) = 0`, `x + x = 0`, and `ψ^[7] = -id`. -/
theorem isSchroderGenAssoc_tQuasigroup_imp {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q}
    (hsch : IsSchroderGenAssoc (TQuasigroup φ ψ (0 : Q))) :
    (∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
      (∀ x : Q, (φ^[7]) x = x) ∧
      (∀ x : Q, (ψ^[14]) x = x) ∧
      (∀ z : Q, φ (ψ z) + ψ (φ z) = 0) ∧
      (∀ x : Q, x + x = 0) ∧
      (∀ x : Q, (ψ^[7]) x = -x) :=
  schroderGenAssoc_raw_imp (tQuasigroup_schroderGenAssoc_iff_raw.mp hsch)

/-- Any unbundled affine operation `x * y = φ x + ψ y` satisfying Schröder's identity of
generalized associativity is automatically medial. -/
theorem isMedial_of_isSchroderGenAssoc_affineOp {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) (hsch : IsSchroderGenAssoc Q) :
    IsMedial Q := by
  obtain ⟨h1, -, -, -, -, -⟩ := isSchroderGenAssoc_imp_of_affineOp haff hsch
  refine (isAffineOp_isMedial_iff haff).mpr fun x ↦ ?_
  rw [h1 (ψ x), ψ.symm_apply_apply, h1 x, ψ.apply_symm_apply]

/-- Any bundled T-quasigroup `TQuasigroup φ ψ 0` satisfying Schröder's identity of generalized
associativity is automatically medial. -/
theorem isMedial_of_isSchroderGenAssoc_tQuasigroup {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q}
    (hsch : IsSchroderGenAssoc (TQuasigroup φ ψ (0 : Q))) :
    IsMedial (TQuasigroup φ ψ (0 : Q)) := by
  obtain ⟨h1, -, -, -, -, -⟩ := isSchroderGenAssoc_tQuasigroup_imp hsch
  refine TQuasigroup.isMedial_tQuasigroup_iff.mpr fun x ↦ ?_
  rw [h1 (ψ x), ψ.symm_apply_apply, h1 x, ψ.apply_symm_apply]

/-- Repaired characterization of `IsSchroderGenAssoc` for an unbundled affine operation
`x * y = φ x + ψ y`: equivalent to `φ = ψ⁻²`, `ψ^[7] = -id`, and `φ (ψ z) + ψ (φ z) = 0`. -/
theorem isSchroderGenAssoc_affineOp_iff {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) :
    IsSchroderGenAssoc Q ↔
      (∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
        (∀ x : Q, (ψ^[7]) x = -x) ∧
        (∀ z : Q, φ (ψ z) + ψ (φ z) = 0) :=
  (affineOp_schroderGenAssoc_iff_raw haff).trans schroderGenAssoc_raw_iff

/-- Repaired characterization of `IsSchroderGenAssoc` for `TQuasigroup φ ψ 0`: equivalent to
`φ = ψ⁻²`, `ψ^[7] = -id`, and `φ (ψ z) + ψ (φ z) = 0`. -/
theorem isSchroderGenAssoc_tQuasigroup_iff {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    IsSchroderGenAssoc (TQuasigroup φ ψ (0 : Q)) ↔
      (∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
        (∀ x : Q, (ψ^[7]) x = -x) ∧
        (∀ z : Q, φ (ψ z) + ψ (φ z) = 0) :=
  tQuasigroup_schroderGenAssoc_iff_raw.trans schroderGenAssoc_raw_iff

private lemma schroderGenAssoc_pointwise_iff_end {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    ((∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
      (∀ x : Q, (ψ^[7]) x = -x) ∧
      (∀ z : Q, φ (ψ z) + ψ (φ z) = 0)) ↔
      φ.toAddEnd = ψ.symm.toAddEnd ^ 2 ∧
        ψ.toAddEnd ^ 7 = -1 ∧
        φ.toAddEnd * ψ.toAddEnd + ψ.toAddEnd * φ.toAddEnd = 0 := by
  constructor
  · rintro ⟨h1, h7, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · ext x; exact h1 x
    · ext x; rw [← ψ.iterate_eq_end_pow]; exact h7 x
    · ext x; exact h2 x
  · rintro ⟨h1, h7, h2⟩
    refine ⟨fun x ↦ DFunLike.congr_fun h1 x, fun x ↦ ?_, fun z ↦ DFunLike.congr_fun h2 z⟩
    rw [ψ.iterate_eq_end_pow]
    exact DFunLike.congr_fun h7 x

/-- Endomorphism-ring characterization of `IsSchroderGenAssoc` for an unbundled affine operation
`x * y = φ x + ψ y`. -/
theorem isSchroderGenAssoc_affineOp_iff_end {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) :
    IsSchroderGenAssoc Q ↔
      φ.toAddEnd = ψ.symm.toAddEnd ^ 2 ∧
        ψ.toAddEnd ^ 7 = -1 ∧
        φ.toAddEnd * ψ.toAddEnd + ψ.toAddEnd * φ.toAddEnd = 0 :=
  (isSchroderGenAssoc_affineOp_iff haff).trans schroderGenAssoc_pointwise_iff_end

/-- Endomorphism-ring characterization of `IsSchroderGenAssoc` for `TQuasigroup φ ψ 0`. -/
theorem isSchroderGenAssoc_tQuasigroup_iff_end {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    IsSchroderGenAssoc (TQuasigroup φ ψ (0 : Q)) ↔
      φ.toAddEnd = ψ.symm.toAddEnd ^ 2 ∧
        ψ.toAddEnd ^ 7 = -1 ∧
        φ.toAddEnd * ψ.toAddEnd + ψ.toAddEnd * φ.toAddEnd = 0 :=
  isSchroderGenAssoc_tQuasigroup_iff.trans schroderGenAssoc_pointwise_iff_end

private lemma schroderGenAssoc_pointwise_iff_twoGroup {Q : Type*} [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} :
    ((∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
      (∀ x : Q, (ψ^[7]) x = -x) ∧
      (∀ z : Q, φ (ψ z) + ψ (φ z) = 0)) ↔
      (∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
        (∀ x : Q, (ψ^[7]) x = x) ∧
        (∀ x : Q, x + x = 0) := by
  constructor
  · rintro ⟨h1, h7, h2⟩
    have h2grp : ∀ x : Q, x + x = 0 := fun x ↦ by
      have hz := h2 (ψ x)
      rw [h1 (ψ (ψ x)), ψ.symm_apply_apply, ψ.symm_apply_apply, h1 (ψ x), ψ.apply_symm_apply,
        ψ.symm_apply_apply] at hz
      exact hz
    refine ⟨h1, fun x ↦ ?_, h2grp⟩
    have hx := eq_neg_of_add_eq_zero_left (h2grp x)
    rw [h7 x, ← hx]
  · rintro ⟨h1, h7, h2grp⟩
    refine ⟨h1, fun x ↦ ?_, fun z ↦ ?_⟩
    · rw [h7 x]
      exact eq_neg_of_add_eq_zero_left (h2grp x)
    · rw [h1 (ψ z), ψ.symm_apply_apply, h1 z, ψ.apply_symm_apply]
      exact h2grp (ψ.symm z)

/-- Abelian 2-group characterization of `IsSchroderGenAssoc` for an unbundled affine operation
`x * y = φ x + ψ y`. -/
theorem isSchroderGenAssoc_affineOp_iff_twoGroup {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) :
    IsSchroderGenAssoc Q ↔
      (∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
        (∀ x : Q, (ψ^[7]) x = x) ∧
        (∀ x : Q, x + x = 0) :=
  (isSchroderGenAssoc_affineOp_iff haff).trans schroderGenAssoc_pointwise_iff_twoGroup

/-- Abelian 2-group characterization of `IsSchroderGenAssoc` for `TQuasigroup φ ψ 0`. -/
theorem isSchroderGenAssoc_tQuasigroup_iff_twoGroup {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q} :
    IsSchroderGenAssoc (TQuasigroup φ ψ (0 : Q)) ↔
      (∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
        (∀ x : Q, (ψ^[7]) x = x) ∧
        (∀ x : Q, x + x = 0) :=
  isSchroderGenAssoc_tQuasigroup_iff.trans schroderGenAssoc_pointwise_iff_twoGroup

private lemma schroderGenAssoc_medial_aux {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q}
    (hcomm : ∀ z : Q, φ (ψ z) = ψ (φ z)) :
    ((∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
      (∀ x : Q, (ψ^[7]) x = -x) ∧
      (∀ z : Q, φ (ψ z) + ψ (φ z) = 0)) ↔
      (∀ x : Q, x + x = 0) ∧
        (∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
        (∀ x : Q, (ψ^[7]) x = x) := by
  constructor
  · rintro ⟨h1, h7, h2⟩
    have h2grp : ∀ x : Q, x + x = 0 := fun x ↦ by
      have hz := h2 (ψ.symm (φ.symm x))
      rw [← hcomm (ψ.symm (φ.symm x)), ψ.apply_symm_apply, φ.apply_symm_apply] at hz
      exact hz
    refine ⟨h2grp, h1, fun x ↦ ?_⟩
    rw [h7 x]
    exact (eq_neg_of_add_eq_zero_left (h2grp x)).symm
  · rintro ⟨h2grp, h1, h7⟩
    refine ⟨h1, fun x ↦ ?_, fun z ↦ ?_⟩
    · rw [h7 x]
      exact eq_neg_of_add_eq_zero_left (h2grp x)
    · rw [← hcomm z]
      exact h2grp (φ (ψ z))

/-- Repaired medial-quasigroup characterization of `IsSchroderGenAssoc` for an unbundled medial
affine operation `x * y = φ x + ψ y`. -/
theorem isSchroderGenAssoc_medial_affineOp_iff {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} (haff : IsAffineOp φ ψ (0 : Q)) (hmed : IsMedial Q) :
    IsSchroderGenAssoc Q ↔
      (∀ x : Q, x + x = 0) ∧
        (∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
        (∀ x : Q, (ψ^[7]) x = x) :=
  (isSchroderGenAssoc_affineOp_iff haff).trans
    (schroderGenAssoc_medial_aux ((isAffineOp_isMedial_iff haff).mp hmed))

/-- Repaired medial-quasigroup characterization of `IsSchroderGenAssoc` for a medial
`TQuasigroup φ ψ 0`. -/
theorem isSchroderGenAssoc_medial_tQuasigroup_iff {Q : Type*} [AddCommGroup Q] {φ ψ : Q ≃+ Q}
    (hmed : IsMedial (TQuasigroup φ ψ (0 : Q))) :
    IsSchroderGenAssoc (TQuasigroup φ ψ (0 : Q)) ↔
      (∀ x : Q, x + x = 0) ∧
        (∀ x : Q, φ x = ψ.symm (ψ.symm x)) ∧
        (∀ x : Q, (ψ^[7]) x = x) :=
  isSchroderGenAssoc_tQuasigroup_iff.trans
    (schroderGenAssoc_medial_aux (TQuasigroup.isMedial_tQuasigroup_iff.mp hmed))

/-! #### Counterexample Refuting the Unguarded Reverse Direction -/

/-- Coordinate swap `(a, b) ↦ (b, a)` as an additive automorphism of `ZMod 2 × ZMod 2`. -/
@[expose]
def kleinSwapAddEquiv : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem kleinSwapAddEquiv_apply (p : ZMod 2 × ZMod 2) :
    kleinSwapAddEquiv p = (p.2, p.1) :=
  rfl

@[simp, grind =]
theorem kleinSwapAddEquiv_symm_apply (p : ZMod 2 × ZMod 2) :
    kleinSwapAddEquiv.symm p = (p.2, p.1) :=
  rfl

/-- Concrete refutation on `ZMod 2 × ZMod 2` with `φ = id` and `ψ(a, b) = (b, a)`:
all unguarded conditions (`IsMedial`, `x + x = 0`, `φ = ψ⁻²`, `φ^[7] = id`, `ψ^[14] = id`,
`φ (ψ z) + ψ (φ z) = 0`) hold, yet `IsSchroderGenAssoc` fails at `x = (0, 0)`, `y = (1, 0)`,
`z = (0, 0)`. -/
theorem kleinSwapCounterexample_refutes_converse :
    let φ := AddEquiv.refl (ZMod 2 × ZMod 2)
    let ψ := kleinSwapAddEquiv
    IsMedial (TQuasigroup φ ψ 0) ∧
      (∀ x : ZMod 2 × ZMod 2, x + x = 0) ∧
      (∀ x : ZMod 2 × ZMod 2, φ x = ψ.symm (ψ.symm x)) ∧
      (∀ x : ZMod 2 × ZMod 2, (φ^[7]) x = x) ∧
      (∀ x : ZMod 2 × ZMod 2, (ψ^[14]) x = x) ∧
      (∀ z : ZMod 2 × ZMod 2, φ (ψ z) + ψ (φ z) = 0) ∧
      ¬ IsSchroderGenAssoc (TQuasigroup φ ψ 0) := by
  dsimp only
  refine ⟨TQuasigroup.isMedial_tQuasigroup_iff.mpr fun _ ↦ rfl, by decide, fun _ ↦ rfl,
    fun _ ↦ rfl, by decide, by decide, ?_⟩
  intro hsch
  rw [isSchroderGenAssoc_iff] at hsch
  have h010 := congrArg TQuasigroup.val
    (hsch (TQuasigroup.of (0, 0)) (TQuasigroup.of (1, 0)) (TQuasigroup.of (0, 0)))
  revert h010
  decide

/-! #### `GL(3, 2)` Example on `Fin 3 → ZMod 2` -/

/-- The additive automorphism `φ` of `(ZMod 2)^3` with matrix rows `[1, 1, 0]`, `[1, 0, 1]`,
`[0, 1, 0]`. -/
@[expose]
def gl32PhiEquiv : (Fin 3 → ZMod 2) ≃+ (Fin 3 → ZMod 2) where
  toFun x | 0 => x 0 + x 1 | 1 => x 0 + x 2 | 2 => x 1
  invFun x | 0 => x 0 + x 2 | 1 => x 2 | 2 => x 0 + x 1 + x 2
  left_inv x := by
    ext i; fin_cases i
    · exact (by decide : ∀ a b : ZMod 2, a + b + b = a) (x 0) (x 1)
    · rfl
    · exact (by decide : ∀ a b c : ZMod 2, a + b + (a + c) + b = c) (x 0) (x 1) (x 2)
  right_inv x := by
    ext i; fin_cases i
    · exact (by decide : ∀ a b : ZMod 2, a + b + b = a) (x 0) (x 2)
    · exact (by decide : ∀ a b c : ZMod 2, a + c + (a + b + c) = b) (x 0) (x 1) (x 2)
    · rfl
  map_add' x y := by
    ext i; fin_cases i
    · change (x + y) 0 + (x + y) 1 = (x 0 + x 1) + (y 0 + y 1); simp only [Pi.add_apply]; abel
    · change (x + y) 0 + (x + y) 2 = (x 0 + x 2) + (y 0 + y 2); simp only [Pi.add_apply]; abel
    · exact Pi.add_apply x y 1

@[simp, grind =]
theorem gl32PhiEquiv_apply (x : Fin 3 → ZMod 2) (i : Fin 3) :
    gl32PhiEquiv x i = match i with | 0 => x 0 + x 1 | 1 => x 0 + x 2 | 2 => x 1 :=
  rfl

@[simp, grind =]
theorem gl32PhiEquiv_symm_apply (x : Fin 3 → ZMod 2) (i : Fin 3) :
    gl32PhiEquiv.symm x i = match i with | 0 => x 0 + x 2 | 1 => x 2 | 2 => x 0 + x 1 + x 2 :=
  rfl

/-- The additive automorphism `ψ` of `(ZMod 2)^3` with matrix rows `[0, 1, 0]`, `[1, 1, 1]`,
`[0, 1, 1]`. -/
@[expose]
def gl32PsiEquiv : (Fin 3 → ZMod 2) ≃+ (Fin 3 → ZMod 2) where
  toFun x | 0 => x 1 | 1 => x 0 + x 1 + x 2 | 2 => x 1 + x 2
  invFun x | 0 => x 1 + x 2 | 1 => x 0 | 2 => x 0 + x 2
  left_inv x := by
    ext i; fin_cases i
    · exact (by decide : ∀ a b c : ZMod 2, a + b + c + (b + c) = a) (x 0) (x 1) (x 2)
    · rfl
    · exact (by decide : ∀ a b : ZMod 2, a + (a + b) = b) (x 1) (x 2)
  right_inv x := by
    ext i; fin_cases i
    · rfl
    · exact (by decide : ∀ a b c : ZMod 2, b + c + a + (a + c) = b) (x 0) (x 1) (x 2)
    · exact (by decide : ∀ a b : ZMod 2, a + (a + b) = b) (x 0) (x 2)
  map_add' x y := by
    ext i; fin_cases i
    · exact Pi.add_apply x y 1
    · change (x + y) 0 + (x + y) 1 + (x + y) 2 = (x 0 + x 1 + x 2) + (y 0 + y 1 + y 2)
      simp only [Pi.add_apply]; abel
    · change (x + y) 1 + (x + y) 2 = (x 1 + x 2) + (y 1 + y 2); simp only [Pi.add_apply]; abel

@[simp, grind =]
theorem gl32PsiEquiv_apply (x : Fin 3 → ZMod 2) (i : Fin 3) :
    gl32PsiEquiv x i = match i with | 0 => x 1 | 1 => x 0 + x 1 + x 2 | 2 => x 1 + x 2 :=
  rfl

@[simp, grind =]
theorem gl32PsiEquiv_symm_apply (x : Fin 3 → ZMod 2) (i : Fin 3) :
    gl32PsiEquiv.symm x i = match i with | 0 => x 1 + x 2 | 1 => x 0 | 2 => x 0 + x 2 :=
  rfl

private theorem z2cube_eq_by_fin {f g : Fin 3 → ZMod 2}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  ext i; fin_cases i <;> assumption

private lemma z2cube_eq_of_coords {f g : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2)}
    (h : ∀ a b c : ZMod 2,
      let v : Fin 3 → ZMod 2 := fun i ↦ match i with | 0 => a | 1 => b | 2 => c
      f v 0 = g v 0 ∧ f v 1 = g v 1 ∧ f v 2 = g v 2)
    (x : Fin 3 → ZMod 2) : f x = g x := by
  obtain ⟨h0, h1, h2⟩ := h (x 0) (x 1) (x 2)
  have hx : x = fun i ↦ match i with | 0 => x 0 | 1 => x 1 | 2 => x 2 :=
    z2cube_eq_by_fin rfl rfl rfl
  refine z2cube_eq_by_fin ?_ ?_ ?_
  · simpa only [← hx] using h0
  · simpa only [← hx] using h1
  · simpa only [← hx] using h2

/-- `gl32PhiEquiv` has order dividing `7`. -/
theorem gl32PhiEquiv_iterate_seven (x : Fin 3 → ZMod 2) :
    (gl32PhiEquiv^[7]) x = x :=
  z2cube_eq_of_coords (f := gl32PhiEquiv^[7]) (g := id) (by decide) x

/-- `gl32PsiEquiv` has order dividing `7`. -/
theorem gl32PsiEquiv_iterate_seven (x : Fin 3 → ZMod 2) :
    (gl32PsiEquiv^[7]) x = x :=
  z2cube_eq_of_coords (f := gl32PsiEquiv^[7]) (g := id) (by decide) x

/-- `gl32PhiEquiv` and `gl32PsiEquiv` commute pointwise. -/
theorem gl32Phi_comm_gl32Psi (x : Fin 3 → ZMod 2) :
    gl32PhiEquiv (gl32PsiEquiv x) = gl32PsiEquiv (gl32PhiEquiv x) :=
  z2cube_eq_of_coords (f := fun v ↦ gl32PhiEquiv (gl32PsiEquiv v))
    (g := fun v ↦ gl32PsiEquiv (gl32PhiEquiv v)) (by decide) x

/-- The automorphism `gl32PhiEquiv` equals the cube `gl32PsiEquiv^[3]`. -/
theorem gl32Phi_eq_psi_cube (x : Fin 3 → ZMod 2) :
    gl32PhiEquiv x = (gl32PsiEquiv^[3]) x :=
  z2cube_eq_of_coords (f := gl32PhiEquiv) (g := gl32PsiEquiv^[3]) (by decide) x

/-- Consequently `gl32PsiEquiv = gl32PhiEquiv⁻²`. -/
theorem gl32Psi_eq_phi_symm_sq (x : Fin 3 → ZMod 2) :
    gl32PsiEquiv x = gl32PhiEquiv.symm (gl32PhiEquiv.symm x) := by
  apply gl32PhiEquiv.injective
  apply gl32PhiEquiv.injective
  rw [gl32PhiEquiv.apply_symm_apply, gl32PhiEquiv.apply_symm_apply]
  rw [gl32Phi_eq_psi_cube, gl32Phi_eq_psi_cube]
  change (gl32PsiEquiv^[7]) x = x
  exact gl32PsiEquiv_iterate_seven x

/-- Canonical binary equivalence between `Fin 8` (shifted `1..8 ↦ 0..7`) and `Fin 3 → ZMod 2`. -/
@[expose]
def fin8EquivZ2Cube : Fin 8 ≃ (Fin 3 → ZMod 2) where
  toFun k i := match i with
    | 0 => ((k.val / 4 : ℕ) : ZMod 2)
    | 1 => ((k.val / 2 : ℕ) : ZMod 2)
    | 2 => (k.val : ZMod 2)
  invFun x := ⟨4 * (x 0).val + 2 * (x 1).val + (x 2).val, by
    have h0 := ZMod.val_lt (x 0)
    have h1 := ZMod.val_lt (x 1)
    have h2 := ZMod.val_lt (x 2)
    omega⟩
  left_inv k := by
    fin_cases k <;> decide
  right_inv x := by
    have hx : ∀ a b c : ZMod 2,
        let k : Fin 8 := ⟨4 * a.val + 2 * b.val + c.val, by
          have ha := ZMod.val_lt a; have hb := ZMod.val_lt b; have hc := ZMod.val_lt c; omega⟩
        ((k.val / 4 : ℕ) : ZMod 2) = a ∧
          ((k.val / 2 : ℕ) : ZMod 2) = b ∧
          (k.val : ZMod 2) = c := by
      decide
    obtain ⟨h0, h1, h2⟩ := hx (x 0) (x 1) (x 2)
    exact z2cube_eq_by_fin h0 h1 h2

@[simp, grind =]
theorem fin8EquivZ2Cube_apply (k : Fin 8) (i : Fin 3) :
    fin8EquivZ2Cube k i = match i with
      | 0 => ((k.val / 4 : ℕ) : ZMod 2)
      | 1 => ((k.val / 2 : ℕ) : ZMod 2)
      | 2 => (k.val : ZMod 2) :=
  rfl

@[simp, grind =]
theorem fin8EquivZ2Cube_symm_apply (x : Fin 3 → ZMod 2) :
    (fin8EquivZ2Cube.symm x).val = 4 * (x 0).val + 2 * (x 1).val + (x 2).val :=
  rfl

/-- Printed 8×8 Cayley table (`1..8` shifted to `Fin 8`) for `x ∘ y = φ x + ψ y` in the
`GL(3, 2)` example. -/
@[expose]
def gl32PrintedTbl (i j : Fin 8) : Fin 8 :=
  let row : Vector (Fin 8) 8 := match i with
    | 0 => #v[0, 3, 7, 4, 2, 1, 5, 6]
    | 1 => #v[2, 1, 5, 6, 0, 3, 7, 4]
    | 2 => #v[5, 6, 2, 1, 7, 4, 0, 3]
    | 3 => #v[7, 4, 0, 3, 5, 6, 2, 1]
    | 4 => #v[6, 5, 1, 2, 4, 7, 3, 0]
    | 5 => #v[4, 7, 3, 0, 6, 5, 1, 2]
    | 6 => #v[3, 0, 4, 7, 1, 2, 6, 5]
    | 7 => #v[1, 2, 6, 5, 3, 0, 4, 7]
  row[j]

/-- Definitional unfolding of `gl32PrintedTbl`. -/
theorem gl32PrintedTbl_def (i j : Fin 8) :
    gl32PrintedTbl i j =
      (match i with
        | 0 => (#v[0, 3, 7, 4, 2, 1, 5, 6] : Vector (Fin 8) 8)
        | 1 => #v[2, 1, 5, 6, 0, 3, 7, 4]
        | 2 => #v[5, 6, 2, 1, 7, 4, 0, 3]
        | 3 => #v[7, 4, 0, 3, 5, 6, 2, 1]
        | 4 => #v[6, 5, 1, 2, 4, 7, 3, 0]
        | 5 => #v[4, 7, 3, 0, 6, 5, 1, 2]
        | 6 => #v[3, 0, 4, 7, 1, 2, 6, 5]
        | 7 => #v[1, 2, 6, 5, 3, 0, 4, 7])[j] :=
  rfl

/-- The printed 8×8 table `gl32PrintedTbl` agrees entrywise with
`TQuasigroup gl32PhiEquiv gl32PsiEquiv 0` under the binary bijection `fin8EquivZ2Cube`. -/
theorem gl32PrintedTbl_eq_tQuasigroup (i j : Fin 8) :
    fin8EquivZ2Cube (gl32PrintedTbl i j) =
      (TQuasigroup.of (fin8EquivZ2Cube i) *
        (TQuasigroup.of (fin8EquivZ2Cube j) :
          TQuasigroup gl32PhiEquiv gl32PsiEquiv 0)).val := by
  have h : ∀ i j : Fin 8,
      fin8EquivZ2Cube (gl32PrintedTbl i j) 0 =
        (gl32PhiEquiv (fin8EquivZ2Cube i) + gl32PsiEquiv (fin8EquivZ2Cube j)) 0 ∧
      fin8EquivZ2Cube (gl32PrintedTbl i j) 1 =
        (gl32PhiEquiv (fin8EquivZ2Cube i) + gl32PsiEquiv (fin8EquivZ2Cube j)) 1 ∧
      fin8EquivZ2Cube (gl32PrintedTbl i j) 2 =
        (gl32PhiEquiv (fin8EquivZ2Cube i) + gl32PsiEquiv (fin8EquivZ2Cube j)) 2 := by
    decide
  obtain ⟨h0, h1, h2⟩ := h i j
  simp only [TQuasigroup.val_mul, TQuasigroup.val_of, add_zero]
  exact z2cube_eq_by_fin h0 h1 h2

/-- The finite Cayley table `gl32PrintedTbl` is medial. -/
theorem gl32PrintedTbl_isMedial : IsMedial (FinTableQuasigroup gl32PrintedTbl) :=
  FinTableQuasigroup.isMedial_finTableQuasigroup_iff.mpr (by decide)

/-- The finite Cayley table `gl32PrintedTbl` fails `IsSchroderGenAssoc`. -/
theorem gl32PrintedTbl_not_isSchroderGenAssoc :
    ¬ IsSchroderGenAssoc (FinTableQuasigroup gl32PrintedTbl) := by
  rw [FinTableQuasigroup.isSchroderGenAssoc_finTableQuasigroup_iff]
  intro h
  have h2 := h 2 0 0
  revert h2
  decide

/-- The printed operation `TQuasigroup gl32PhiEquiv gl32PsiEquiv 0` fails `IsSchroderGenAssoc`,
refuted at `x = (0, 1, 0)`, `y = 0`, `z = 0`. -/
theorem gl32PhiPsi_not_isSchroderGenAssoc :
    ¬ IsSchroderGenAssoc (TQuasigroup gl32PhiEquiv gl32PsiEquiv 0) := by
  intro hsch
  rw [isSchroderGenAssoc_iff] at hsch
  let v010 : Fin 3 → ZMod 2 := fin8EquivZ2Cube 2
  have h := congrArg (fun q : TQuasigroup gl32PhiEquiv gl32PsiEquiv 0 ↦ q.val 2)
    (hsch (TQuasigroup.of v010) (TQuasigroup.of 0) (TQuasigroup.of 0))
  revert h
  decide

/-- The swapped operation `TQuasigroup gl32PsiEquiv gl32PhiEquiv 0` is medial. -/
theorem gl32PsiPhi_isMedial :
    IsMedial (TQuasigroup gl32PsiEquiv gl32PhiEquiv 0) :=
  TQuasigroup.isMedial_tQuasigroup_iff.mpr fun x ↦ (gl32Phi_comm_gl32Psi x).symm

/-- The swapped operation `TQuasigroup gl32PsiEquiv gl32PhiEquiv 0` satisfies
`IsSchroderGenAssoc`. -/
theorem gl32PsiPhi_isSchroderGenAssoc :
    IsSchroderGenAssoc (TQuasigroup gl32PsiEquiv gl32PhiEquiv 0) := by
  rw [isSchroderGenAssoc_medial_tQuasigroup_iff gl32PsiPhi_isMedial]
  refine ⟨fun x ↦ ?_, gl32Psi_eq_phi_symm_sq, gl32PhiEquiv_iterate_seven⟩
  ext i
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x i)

/-- Arithmetic refutation of the addition-table entry `(0, 1, 1) + (0, 1, 0)` in `(ZMod 2)^3`:
`(0, 1, 1) + (0, 1, 0) = (0, 0, 1) ≠ (0, 0, 0)`. -/
theorem gl32_line582_addition_refutation :
    fin8EquivZ2Cube 3 + fin8EquivZ2Cube 2 = fin8EquivZ2Cube 1 ∧
      fin8EquivZ2Cube 3 + fin8EquivZ2Cube 2 ≠ fin8EquivZ2Cube 0 := by
  constructor
  · apply z2cube_eq_by_fin <;> decide
  · intro h
    have h2 := congrFun h 2
    revert h2
    decide

end SchroderGenAssoc

end Papers.arxiv_2206_12844
