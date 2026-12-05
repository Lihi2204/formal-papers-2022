module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jagadish Bapanapally and Ruben Gamboa, "A Free Group of Rotations of Rank 2", arXiv:2205.11699
(EPTCS 359, 2022, pp. 76-82; DOI: 10.4204/EPTCS.359.8), https://arxiv.org/abs/2205.11699.
Original paper copyright (c) 2022 J. Bapanapally and R. Gamboa, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_11699.ReducedWords
public import Papers.arxiv_2205_11699.RotationMatrices

/-!
# Word-to-Matrix Rotation Map and Orbit Faithfulness

This module formalizes the first half of Section 3 (`\label{section:free-group}`, lines 282–323)
of Jagadish Bapanapally and Ruben Gamboa, *A Free Group of Rotations of Rank 2*
(`arXiv:2205.11699`, EPTCS 359, 2022, pp. 76–82), constructing the recursive map from words over
`{a, b}` to `3 × 3` real matrices and `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, proving
compatibility with `wordFix`, `wordCompose`, and `wordInverse`, and establishing faithfulness on
nonempty reduced words via the mod-3 invariant on the orbit of `(0, 1, 0)`.

## Main declarations

* `Papers.arxiv_2205_11699.wordRotation`, `Papers.arxiv_2205_11699.wordRotationSO3`:
  recursive maps from `List (Fin 2 × Bool)` to `Matrix (Fin 3) (Fin 3) ℝ` and `SO(3)`.
* `Papers.arxiv_2205_11699.wordRotation_wordFix`,
  `Papers.arxiv_2205_11699.wordRotation_wordCompose`,
  `Papers.arxiv_2205_11699.wordRotation_wordInverse` (and `SO(3)` counterparts): compatibility
  with word reduction, composition, and inversion.
* `Papers.arxiv_2205_11699.orbitTriple`, `Papers.arxiv_2205_11699.wordRotation_mulVec_e2`,
  `Papers.arxiv_2205_11699.scaled_wordRotation_mulVec_e2`,
  `Papers.arxiv_2205_11699.orbitTriple_mod_three_of_isReduced`,
  `Papers.arxiv_2205_11699.orbitTriple_not_dvd_three_of_isReduced`: integer-scaled `(0, 1, 0)`
  orbit recurrence and mod-3 congruence invariant for nonempty reduced words.
* `Papers.arxiv_2205_11699.wordRotation_mulVec_e2_ne_e2_of_isReduced_ne_nil`,
  `Papers.arxiv_2205_11699.wordRotation_ne_one_of_isReduced_ne_nil`: faithfulness of
  `wordRotation` on nonempty reduced words.

## Formalization Notes

A minor typographical slip in the source writes `w ∈ R(a, b)` for `w ∈ W(a, b)` on line 306;
this does not affect the mathematical statements.
-/

public section

namespace Papers.arxiv_2205_11699

open Matrix

/-! ### Word-to-matrix map and `SO(3)` homomorphism compatibility -/

/-- Recursive map associating a weak word `w : List (Fin 2 × Bool)` over `{a, b}` to the product
of the corresponding `3 × 3` real generator matrices (`rotation` in the source paper). -/
noncomputable def wordRotation : List (Fin 2 × Bool) → Matrix (Fin 3) (Fin 3) ℝ
  | [] => 1
  | c :: w => letterMatrix c * wordRotation w

@[simp, grind =]
theorem wordRotation_nil : wordRotation [] = 1 := by
  rw [wordRotation]

@[simp, grind =]
theorem wordRotation_cons (c : Fin 2 × Bool) (w : List (Fin 2 × Bool)) :
    wordRotation (c :: w) = letterMatrix c * wordRotation w := by
  conv_lhs => rw [wordRotation]

@[grind =]
theorem wordRotation_singleton (c : Fin 2 × Bool) : wordRotation [c] = letterMatrix c := by
  simp

@[simp, grind =]
theorem wordRotation_append (u v : List (Fin 2 × Bool)) :
    wordRotation (u ++ v) = wordRotation u * wordRotation v := by
  induction u with
  | nil => simp
  | cons c u ih => simp [ih, Matrix.mul_assoc]

/-- Recursive map associating a weak word `w : List (Fin 2 × Bool)` over `{a, b}` to the product
of the corresponding bundled `SO(3)` generator matrices. -/
noncomputable def wordRotationSO3 : List (Fin 2 × Bool) → specialOrthogonalGroup (Fin 3) ℝ
  | [] => 1
  | c :: w => letterSO3 c * wordRotationSO3 w

@[simp, grind =]
theorem wordRotationSO3_nil : wordRotationSO3 [] = 1 := by
  rw [wordRotationSO3]

@[simp, grind =]
theorem wordRotationSO3_cons (c : Fin 2 × Bool) (w : List (Fin 2 × Bool)) :
    wordRotationSO3 (c :: w) = letterSO3 c * wordRotationSO3 w := by
  conv_lhs => rw [wordRotationSO3]

@[grind =]
theorem wordRotationSO3_singleton (c : Fin 2 × Bool) : wordRotationSO3 [c] = letterSO3 c := by
  simp

@[simp, grind =]
theorem wordRotationSO3_append (u v : List (Fin 2 × Bool)) :
    wordRotationSO3 (u ++ v) = wordRotationSO3 u * wordRotationSO3 v := by
  induction u with
  | nil => simp
  | cons c u ih => simp [ih, mul_assoc]

/-- The underlying `3 × 3` real matrix of `wordRotationSO3 w` is `wordRotation w`. -/
@[simp, grind =]
theorem coe_wordRotationSO3 (w : List (Fin 2 × Bool)) :
    (wordRotationSO3 w : Matrix (Fin 3) (Fin 3) ℝ) = wordRotation w := by
  induction w with
  | nil =>
    rw [wordRotationSO3_nil, wordRotation_nil]
    rfl
  | cons c w ih =>
    rw [wordRotationSO3_cons, wordRotation_cons, Submonoid.coe_mul, coe_letterSO3, ih]

private lemma coe_inv_so3 (R : specialOrthogonalGroup (Fin 3) ℝ) :
    ((R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (R : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ :=
  (inv_eq_right_inv (by rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one])).symm

/-- Reducing adjacent inverse pairs in a weak word via `wordFix` preserves `wordRotationSO3`. -/
@[simp, grind =]
theorem wordRotationSO3_wordFix (w : List (Fin 2 × Bool)) :
    wordRotationSO3 (wordFix w) = wordRotationSO3 w := by
  induction w with
  | nil => rw [wordFix_nil]
  | cons p w ih =>
    rw [wordFix_cons]
    cases h : wordFix w with
    | nil =>
      rw [h] at ih
      dsimp only
      rw [wordRotationSO3_singleton, wordRotationSO3_cons, ← ih, wordRotationSO3_nil, mul_one]
    | cons q rest =>
      rw [h] at ih
      rw [wordRotationSO3_cons, ← ih]
      dsimp only
      split_ifs with hpq
      · rcases p with ⟨gp, bp⟩
        rcases q with ⟨gq, bq⟩
        rcases hpq with ⟨hgp, hbp⟩
        dsimp only at hgp hbp
        rw [hgp, hbp, wordRotationSO3_cons, ← mul_assoc, letterSO3_not, inv_mul_cancel, one_mul]
      · rw [wordRotationSO3_cons]

/-- Reducing adjacent inverse pairs in a weak word via `wordFix` preserves `wordRotation`. -/
@[simp, grind =]
theorem wordRotation_wordFix (w : List (Fin 2 × Bool)) :
    wordRotation (wordFix w) = wordRotation w := by
  rw [← coe_wordRotationSO3, wordRotationSO3_wordFix, coe_wordRotationSO3]

/-- `wordRotationSO3` sends `wordCompose` to multiplication in `SO(3)`. -/
@[simp, grind =]
theorem wordRotationSO3_wordCompose (w₁ w₂ : List (Fin 2 × Bool)) :
    wordRotationSO3 (wordCompose w₁ w₂) = wordRotationSO3 w₁ * wordRotationSO3 w₂ := by
  rw [wordCompose_def, wordRotationSO3_wordFix, wordRotationSO3_append]

/-- `wordRotation` sends `wordCompose` to matrix multiplication. -/
@[simp, grind =]
theorem wordRotation_wordCompose (w₁ w₂ : List (Fin 2 × Bool)) :
    wordRotation (wordCompose w₁ w₂) = wordRotation w₁ * wordRotation w₂ := by
  rw [wordCompose_def, wordRotation_wordFix, wordRotation_append]

/-- `wordRotationSO3` sends `wordInverse` to group inversion in `SO(3)`. -/
@[simp, grind =]
theorem wordRotationSO3_wordInverse (w : List (Fin 2 × Bool)) :
    wordRotationSO3 (wordInverse w) = (wordRotationSO3 w)⁻¹ := by
  induction w with
  | nil => rw [wordInverse_nil, wordRotationSO3_nil, inv_one]
  | cons p w ih =>
    rcases p with ⟨g, b⟩
    rw [wordInverse_cons, wordRotationSO3_append, wordRotationSO3_singleton, ih,
      wordRotationSO3_cons, _root_.mul_inv_rev]
    dsimp only
    rw [letterSO3_not]

/-- `wordRotation` sends `wordInverse` to matrix inversion. -/
@[simp, grind =]
theorem wordRotation_wordInverse (w : List (Fin 2 × Bool)) :
    wordRotation (wordInverse w) = (wordRotation w)⁻¹ := by
  rw [← coe_wordRotationSO3, wordRotationSO3_wordInverse, coe_inv_so3, coe_wordRotationSO3]

/-! ### Orbit of `(0, 1, 0)` and mod-3 faithfulness theorem -/

/-- The integer triple `(x, y, z) = 3 ^ w.length * (x' / √2, y', z' / √2)` where `(x', y', z')`
is the image of `(0, 1, 0)` under `wordRotation w`. -/
def orbitTriple : List (Fin 2 × Bool) → ℤ × ℤ × ℤ
  | [] => (0, 1, 0)
  | (g, b) :: rest =>
      let (x, y, z) := orbitTriple rest
      match g, b with
      | 0, true => (3 * x, y - 4 * z, 2 * y + z)
      | 0, false => (3 * x, y + 4 * z, -2 * y + z)
      | 1, true => (x - 2 * y, 4 * x + y, 3 * z)
      | 1, false => (x + 2 * y, -4 * x + y, 3 * z)

@[simp, grind =]
theorem orbitTriple_nil : orbitTriple [] = (0, 1, 0) := by
  rw [orbitTriple]

@[simp, grind =]
theorem orbitTriple_cons_zero_true (rest : List (Fin 2 × Bool)) :
    orbitTriple ((0, true) :: rest) =
      let (x, y, z) := orbitTriple rest
      (3 * x, y - 4 * z, 2 * y + z) := by
  conv_lhs => rw [orbitTriple]

@[simp, grind =]
theorem orbitTriple_cons_zero_false (rest : List (Fin 2 × Bool)) :
    orbitTriple ((0, false) :: rest) =
      let (x, y, z) := orbitTriple rest
      (3 * x, y + 4 * z, -2 * y + z) := by
  conv_lhs => rw [orbitTriple]

@[simp, grind =]
theorem orbitTriple_cons_one_true (rest : List (Fin 2 × Bool)) :
    orbitTriple ((1, true) :: rest) =
      let (x, y, z) := orbitTriple rest
      (x - 2 * y, 4 * x + y, 3 * z) := by
  conv_lhs => rw [orbitTriple]

@[simp, grind =]
theorem orbitTriple_cons_one_false (rest : List (Fin 2 × Bool)) :
    orbitTriple ((1, false) :: rest) =
      let (x, y, z) := orbitTriple rest
      (x + 2 * y, -4 * x + y, 3 * z) := by
  conv_lhs => rw [orbitTriple]

private lemma mulVec_step_e2 (c : Fin 2 × Bool) (x y z : ℤ) (n : ℕ) :
    let s : ℝ := (3 : ℝ) ^ n
    let p : Fin 3 → ℝ := ![(x : ℝ) * Real.sqrt 2 / s, (y : ℝ) / s, (z : ℝ) * Real.sqrt 2 / s]
    let t :=
      match c with
      | (0, true) => (3 * x, y - 4 * z, 2 * y + z)
      | (0, false) => (3 * x, y + 4 * z, -2 * y + z)
      | (1, true) => (x - 2 * y, 4 * x + y, 3 * z)
      | (1, false) => (x + 2 * y, -4 * x + y, 3 * z)
    (letterMatrix c *ᵥ p) 0 = (t.1 : ℝ) * Real.sqrt 2 / (3 : ℝ) ^ (n + 1) ∧
      (letterMatrix c *ᵥ p) 1 = (t.2.1 : ℝ) / (3 : ℝ) ^ (n + 1) ∧
      (letterMatrix c *ᵥ p) 2 = (t.2.2 : ℝ) * Real.sqrt 2 / (3 : ℝ) ^ (n + 1) := by
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (3 : ℝ) ^ n ≠ 0 := by positivity
  rcases c with ⟨g, b⟩
  fin_cases g <;> cases b <;>
    · dsimp only
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        letterMatrix_zero_true, letterMatrix_zero_false, letterMatrix_one_true,
        letterMatrix_one_false, rotA_apply_0_0, rotA_apply_0_1, rotA_apply_0_2, rotA_apply_1_0,
        rotA_apply_1_1, rotA_apply_1_2, rotA_apply_2_0, rotA_apply_2_1, rotA_apply_2_2,
        rotAInv_apply_0_0, rotAInv_apply_0_1, rotAInv_apply_0_2, rotAInv_apply_1_0,
        rotAInv_apply_1_1, rotAInv_apply_1_2, rotAInv_apply_2_0, rotAInv_apply_2_1,
        rotAInv_apply_2_2, rotB_apply_0_0, rotB_apply_0_1, rotB_apply_0_2, rotB_apply_1_0,
        rotB_apply_1_1, rotB_apply_1_2, rotB_apply_2_0, rotB_apply_2_1, rotB_apply_2_2,
        rotBInv_apply_0_0, rotBInv_apply_0_1, rotBInv_apply_0_2, rotBInv_apply_1_0,
        rotBInv_apply_1_1, rotBInv_apply_1_2, rotBInv_apply_2_0, rotBInv_apply_2_1,
        rotBInv_apply_2_2, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_neg,
        Int.cast_ofNat]
      refine ⟨?_, ?_, ?_⟩ <;>
        · rw [pow_succ]
          field_simp
          try rw [hsqrt]
          ring

/-- Explicit coordinate formula for `wordRotation w *ᵥ ![0, 1, 0]` in terms of `orbitTriple w`
and `3 ^ w.length`. -/
theorem wordRotation_mulVec_e2 (w : List (Fin 2 × Bool)) :
    let t := orbitTriple w
    let p := wordRotation w *ᵥ ![0, 1, 0]
    p 0 = (t.1 : ℝ) * Real.sqrt 2 / (3 : ℝ) ^ w.length ∧
      p 1 = (t.2.1 : ℝ) / (3 : ℝ) ^ w.length ∧
      p 2 = (t.2.2 : ℝ) * Real.sqrt 2 / (3 : ℝ) ^ w.length := by
  induction w with
  | nil => simp
  | cons c rest ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    have hp :
        wordRotation rest *ᵥ ![0, 1, 0] =
          ![((orbitTriple rest).1 : ℝ) * Real.sqrt 2 / (3 : ℝ) ^ rest.length,
            ((orbitTriple rest).2.1 : ℝ) / (3 : ℝ) ^ rest.length,
            ((orbitTriple rest).2.2 : ℝ) * Real.sqrt 2 / (3 : ℝ) ^ rest.length] := by
      ext i
      fin_cases i <;> simp [ih0, ih1, ih2]
    have hstep := mulVec_step_e2 c (orbitTriple rest).1 (orbitTriple rest).2.1
      (orbitTriple rest).2.2 rest.length
    dsimp only
    rw [wordRotation_cons, ← Matrix.mulVec_mulVec, hp, List.length_cons]
    rcases c with ⟨g, b⟩
    fin_cases g <;> cases b <;> simpa using hstep

/-- Exact scaling identity `(x, y, z) = 3 ^ |w| * (x' / √2, y', z' / √2)` for the image
`(x', y', z') = wordRotation w *ᵥ ![0, 1, 0]`. -/
theorem scaled_wordRotation_mulVec_e2 (w : List (Fin 2 × Bool)) :
    let t := orbitTriple w
    let p := wordRotation w *ᵥ ![0, 1, 0]
    (3 : ℝ) ^ w.length * (p 0 / Real.sqrt 2) = (t.1 : ℝ) ∧
      (3 : ℝ) ^ w.length * p 1 = (t.2.1 : ℝ) ∧
      (3 : ℝ) ^ w.length * (p 2 / Real.sqrt 2) = (t.2.2 : ℝ) := by
  rcases wordRotation_mulVec_e2 w with ⟨h0, h1, h2⟩
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  have hpow : (3 : ℝ) ^ w.length ≠ 0 := by positivity
  dsimp only
  rw [h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

private lemma fin2_eq_zero_or_one (g : Fin 2) : g = 0 ∨ g = 1 := by
  rcases g with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso; omega

private lemma orbitTriple_step_mod_three (c d : Fin 2 × Bool) (hpair : c.1 = d.1 → c.2 = d.2)
    (x y z : ℤ) (hy : ¬ (3 ∣ y))
    (hd0t : d = (0, true) → 3 ∣ x ∧ 3 ∣ (y + z))
    (hd0f : d = (0, false) → 3 ∣ x ∧ 3 ∣ (y - z))
    (hd1t : d = (1, true) → 3 ∣ z ∧ 3 ∣ (x - y))
    (hd1f : d = (1, false) → 3 ∣ z ∧ 3 ∣ (x + y)) :
    let t' :=
      match c with
      | (0, true) => (3 * x, y - 4 * z, 2 * y + z)
      | (0, false) => (3 * x, y + 4 * z, -2 * y + z)
      | (1, true) => (x - 2 * y, 4 * x + y, 3 * z)
      | (1, false) => (x + 2 * y, -4 * x + y, 3 * z)
    ¬ (3 ∣ t'.2.1) ∧
      (c = (0, true) → 3 ∣ t'.1 ∧ 3 ∣ (t'.2.1 + t'.2.2)) ∧
      (c = (0, false) → 3 ∣ t'.1 ∧ 3 ∣ (t'.2.1 - t'.2.2)) ∧
      (c = (1, true) → 3 ∣ t'.2.2 ∧ 3 ∣ (t'.1 - t'.2.1)) ∧
      (c = (1, false) → 3 ∣ t'.2.2 ∧ 3 ∣ (t'.1 + t'.2.1)) := by
  rcases c with ⟨g₁, b₁⟩
  rcases d with ⟨g₂, b₂⟩
  rcases fin2_eq_zero_or_one g₁ with rfl | rfl <;> cases b₁ <;>
    rcases fin2_eq_zero_or_one g₂ with rfl | rfl <;> cases b₂
  all_goals
    first
    | exact False.elim (Bool.noConfusion (hpair rfl))
    | ( dsimp only at hd0t hd0f hd1t hd1f ⊢
        try have := hd0t rfl
        try have := hd0f rfl
        try have := hd1t rfl
        try have := hd1f rfl
        simp only [Int.dvd_iff_emod_eq_zero, Prod.mk.injEq, Fin.isValue, Bool.false_eq_true,
          Bool.true_eq_false, and_true, true_and, false_implies] at *
        omega )

/-- Mod-3 congruence invariant for the scaled `(0, 1, 0)` orbit triple of any nonempty reduced
word `w`: `¬ (3 ∣ y)` together with the four first-letter branch congruences. -/
theorem orbitTriple_mod_three_of_isReduced {w : List (Fin 2 × Bool)}
    (hw : FreeGroup.IsReduced w) (hne : w ≠ []) :
    let (x, y, z) := orbitTriple w
    ¬ (3 ∣ y) ∧
      (IsAWord w → 3 ∣ x ∧ 3 ∣ (y + z)) ∧
      (IsAInvWord w → 3 ∣ x ∧ 3 ∣ (y - z)) ∧
      (IsBWord w → 3 ∣ z ∧ 3 ∣ (x - y)) ∧
      (IsBInvWord w → 3 ∣ z ∧ 3 ∣ (x + y)) := by
  induction w with
  | nil => exact False.elim (hne rfl)
  | cons c rest ih =>
    cases rest with
    | nil =>
      rcases c with ⟨g, b⟩
      rcases fin2_eq_zero_or_one g with rfl | rfl <;> cases b <;>
        simp [isAWord_iff, isAInvWord_iff, isBWord_iff, isBInvWord_iff, Int.dvd_iff_emod_eq_zero]
    | cons d tail =>
      have hcons := FreeGroup.isReduced_cons_cons.mp hw
      have hih := ih hcons.2 (List.cons_ne_nil d tail)
      rcases hih with ⟨hy, hA, hAInv, hB, hBInv⟩
      have hstep := orbitTriple_step_mod_three c d hcons.1
        (orbitTriple (d :: tail)).1 (orbitTriple (d :: tail)).2.1 (orbitTriple (d :: tail)).2.2
        hy
        (fun hd ↦ hA (isAWord_iff.mpr ⟨by simp [hd], hcons.2⟩))
        (fun hd ↦ hAInv (isAInvWord_iff.mpr ⟨by simp [hd], hcons.2⟩))
        (fun hd ↦ hB (isBWord_iff.mpr ⟨by simp [hd], hcons.2⟩))
        (fun hd ↦ hBInv (isBInvWord_iff.mpr ⟨by simp [hd], hcons.2⟩))
      rcases c with ⟨g₁, b₁⟩
      rcases fin2_eq_zero_or_one g₁ with rfl | rfl <;> cases b₁
      · exact ⟨hstep.1,
          fun hw' ↦ by simp [isAWord_iff] at hw',
          fun hw' ↦ hstep.2.2.1 rfl,
          fun hw' ↦ by simp [isBWord_iff] at hw',
          fun hw' ↦ by simp [isBInvWord_iff] at hw'⟩
      · exact ⟨hstep.1,
          fun hw' ↦ hstep.2.1 rfl,
          fun hw' ↦ by simp [isAInvWord_iff] at hw',
          fun hw' ↦ by simp [isBWord_iff] at hw',
          fun hw' ↦ by simp [isBInvWord_iff] at hw'⟩
      · exact ⟨hstep.1,
          fun hw' ↦ by simp [isAWord_iff] at hw',
          fun hw' ↦ by simp [isAInvWord_iff] at hw',
          fun hw' ↦ by simp [isBWord_iff] at hw',
          fun hw' ↦ hstep.2.2.2.2 rfl⟩
      · exact ⟨hstep.1,
          fun hw' ↦ by simp [isAWord_iff] at hw',
          fun hw' ↦ by simp [isAInvWord_iff] at hw',
          fun hw' ↦ hstep.2.2.2.1 rfl,
          fun hw' ↦ by simp [isBInvWord_iff] at hw'⟩

/-- For any nonempty reduced word `w`, the scaled `(0, 1, 0)` orbit triple `(x, y, z)` does not
satisfy `x ≡ y ≡ z ≡ 0 (mod 3)`. -/
theorem orbitTriple_not_dvd_three_of_isReduced {w : List (Fin 2 × Bool)}
    (hw : FreeGroup.IsReduced w) (hne : w ≠ []) :
    let (x, y, z) := orbitTriple w
    ¬ (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z) :=
  fun ⟨_, hy, _⟩ ↦ (orbitTriple_mod_three_of_isReduced hw hne).1 hy

/-- Every nonempty reduced word moves `(0, 1, 0)` to a distinct vector. -/
theorem wordRotation_mulVec_e2_ne_e2_of_isReduced_ne_nil {w : List (Fin 2 × Bool)}
    (hw : FreeGroup.IsReduced w) (hne : w ≠ []) :
    wordRotation w *ᵥ ![0, 1, 0] ≠ ![0, 1, 0] := by
  intro hp
  rcases scaled_wordRotation_mulVec_e2 w with ⟨hs0, hs1, hs2⟩
  have hp0 : (wordRotation w *ᵥ ![0, 1, 0]) 0 = 0 := by rw [hp]; rfl
  have hp1 : (wordRotation w *ᵥ ![0, 1, 0]) 1 = 1 := by rw [hp]; rfl
  have hp2 : (wordRotation w *ᵥ ![0, 1, 0]) 2 = 0 := by rw [hp]; rfl
  rw [hp0, zero_div, mul_zero] at hs0
  rw [hp1, mul_one] at hs1
  rw [hp2, zero_div, mul_zero] at hs2
  have hx : (orbitTriple w).1 = 0 := Int.cast_eq_zero.mp hs0.symm
  have hz : (orbitTriple w).2.2 = 0 := Int.cast_eq_zero.mp hs2.symm
  have hy : (orbitTriple w).2.1 = (3 : ℤ) ^ w.length := by exact_mod_cast hs1.symm
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hne
  have hdvd : 3 ∣ (orbitTriple w).2.1 := by
    rw [hy, ← Nat.sub_add_cancel hpos, pow_succ]
    exact dvd_mul_left 3 _
  exact orbitTriple_not_dvd_three_of_isReduced hw hne
    ⟨hx ▸ dvd_zero 3, hdvd, hz ▸ dvd_zero 3⟩

/-- Every nonempty reduced word maps to a non-identity matrix. -/
theorem wordRotation_ne_one_of_isReduced_ne_nil {w : List (Fin 2 × Bool)}
    (hw : FreeGroup.IsReduced w) (hne : w ≠ []) :
    wordRotation w ≠ 1 := by
  intro h1
  apply wordRotation_mulVec_e2_ne_e2_of_isReduced_ne_nil hw hne
  rw [h1, one_mulVec]

end Papers.arxiv_2205_11699
