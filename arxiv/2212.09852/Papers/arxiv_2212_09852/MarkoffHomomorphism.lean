module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Mélodie Lapointe, Wolfgang
   Steiner, "A $q$-analog of the Markoff injectivity conjecture holds", arXiv:2212.09852v4,
   https://arxiv.org/abs/2212.09852, DOI: https://doi.org/10.5802/alco.322. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Markoff.Coprime
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2212_09852.ChristoffelWords

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Proper Christoffel Words, Slope Bijection, Recursive Markoff Triples, and Classical $\mu$

This module formalizes under standard Lean axioms proper Christoffel words, the Stern–Brocot
slope bijection, central palindromes, recursive Markoff triples, the classical Markoff
homomorphism $\mu : \{\mathtt{0}, \mathtt{1}\}^* \to \mathrm{GL}_2(\mathbb{Z})$, and the
Cayley–Hamilton trace invariant $\mathrm{tr}(\mu(w)) = 3 \mu(w)_{12}$ from Sébastien Labbé,
Mélodie Lapointe, and Wolfgang Steiner, *A $q$-analog of the Markoff injectivity conjecture holds*
(`arXiv:2212.09852v4`, `qmarkoff.tex`).

## Main declarations

- **Proper Christoffel words, slope bijection, and central palindromes**:
  `IsProperChristoffelWord`, `isProperChristoffelWord_iff_counts_pos`,
  `isProperChristoffelWord_iff_exists_lowerChristoffel`, `eq_of_isChristoffelWord_of_counts_eq`,
  `properChristoffel_slope_bijective`, `reverse_eq_of_isChristoffelWord_false_append_true`,
  `palindrome_of_isChristoffelWord_false_append_true`.
- **Recursive Markoff triples**: `IsRecursiveMarkoffTriple`, `isRecursiveMarkoffTriple_iff`,
  `mem_positiveMarkoffTriples_mk`, `unpack_mem_positiveMarkoffTriples`.
- **Classical Markoff matrix homomorphism $\mu$ and trace invariant**: `muGen`, `mu`, `det_mu`,
  `muGL`, `coe_muGL`, `mu_example_00101`, `standard_pair_induction`, `mu_standardPair_invariant`,
  `trace_mu_of_isChristoffelWord`, `mu_left_child_01`, `mu_right_child_01`.

## Source correspondence

- `qmarkoff.tex`, Section 1 (lines 85–128):
  recursive Markoff triples, the monoid homomorphism $\mu$, and worked example $\mu(\mathtt{00101})$
  — `IsRecursiveMarkoffTriple`, `isRecursiveMarkoffTriple_iff`, `mu`, `muGL`, `mu_example_00101`.
- `qmarkoff.tex`, Section 2 (lines 486–494) and Section 3.1
  (line 645): Stern–Brocot slope bijection on proper Christoffel words and palindrome property
  of $w$ whenever $\mathtt{0}w\mathtt{1}$ is a Christoffel word — `IsProperChristoffelWord`,
  `properChristoffel_slope_bijective`, `eq_of_isChristoffelWord_of_counts_eq`,
  `palindrome_of_isChristoffelWord_false_append_true`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### 1. Stern–Brocot Slope Bijection, Count Injectivity, and Central Palindromes -/

/-- A binary word `w` is a *proper* Christoffel word if it is a Christoffel word other than the
single-letter words `[false]` and `[true]`. -/
def IsProperChristoffelWord (w : List Bool) : Prop :=
  IsChristoffelWord w ∧ w ≠ [false] ∧ w ≠ [true]

lemma isProperChristoffelWord_def (w : List Bool) :
    IsProperChristoffelWord w = (IsChristoffelWord w ∧ w ≠ [false] ∧ w ≠ [true]) := by rfl

@[simp, grind =] theorem isProperChristoffelWord_iff {w : List Bool} :
    IsProperChristoffelWord w ↔ IsChristoffelWord w ∧ w ≠ [false] ∧ w ≠ [true] := by rfl

/-- A binary word is a proper Christoffel word if and only if it is a Christoffel word containing
at least one `false` (`0`) and at least one `true` (`1`). -/
theorem isProperChristoffelWord_iff_counts_pos {w : List Bool} :
    IsProperChristoffelWord w ↔ IsChristoffelWord w ∧ 1 ≤ countZero w ∧ 1 ≤ countOne w := by
  constructor
  · rintro ⟨hw, h0, h1⟩
    obtain ⟨a, b, hcop, rfl⟩ := isChristoffelWord_iff_exists_lowerChristoffel.mp hw
    have hpos := add_pos_of_coprime hcop
    rw [countZero_lowerChristoffel hpos, countOne_lowerChristoffel hpos]
    refine ⟨hw, Nat.pos_of_ne_zero fun ha ↦ ?_, Nat.pos_of_ne_zero fun hb ↦ ?_⟩
    · subst ha; rcases (Nat.coprime_zero_left b).mp hcop with rfl
      exact h1 lowerChristoffel_zero_one
    · subst hb; rcases (Nat.coprime_zero_right a).mp hcop with rfl
      exact h0 lowerChristoffel_one_zero
  · rintro ⟨hw, h0, h1⟩; refine ⟨hw, ?_, ?_⟩ <;> rintro rfl <;> simp at h0 h1

/-- Proper Christoffel words are exactly `List.lowerChristoffel a b` with `1 ≤ a`, `1 ≤ b`, and
`Nat.Coprime a b`. -/
theorem isProperChristoffelWord_iff_exists_lowerChristoffel {w : List Bool} :
    IsProperChristoffelWord w ↔
      ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧ w = List.lowerChristoffel a b := by
  rw [isProperChristoffelWord_iff_counts_pos]
  constructor
  · rintro ⟨hw, h0, h1⟩
    obtain ⟨a, b, hcop, rfl⟩ := isChristoffelWord_iff_exists_lowerChristoffel.mp hw
    have hpos := add_pos_of_coprime hcop
    rw [countZero_lowerChristoffel hpos] at h0; rw [countOne_lowerChristoffel hpos] at h1
    exact ⟨a, b, h0, h1, hcop, rfl⟩
  · rintro ⟨a, b, ha, hb, hcop, rfl⟩
    have hpos : 0 < a + b := by omega
    rw [countZero_lowerChristoffel hpos, countOne_lowerChristoffel hpos]
    exact ⟨isChristoffelWord_iff_exists_lowerChristoffel.mpr ⟨a, b, hcop, rfl⟩, ha, hb⟩

/-- Every Christoffel word (including `[false]` and `[true]`) is uniquely determined by its
letter counts `(countZero w, countOne w)`. -/
theorem eq_of_isChristoffelWord_of_counts_eq {w w' : List Bool}
    (hw : IsChristoffelWord w) (hw' : IsChristoffelWord w')
    (h0 : countZero w = countZero w') (h1 : countOne w = countOne w') : w = w' := by
  obtain ⟨a, b, hc, rfl⟩ := isChristoffelWord_iff_exists_lowerChristoffel.mp hw
  obtain ⟨a', b', hc', rfl⟩ := isChristoffelWord_iff_exists_lowerChristoffel.mp hw'
  have hp := add_pos_of_coprime hc; have hp' := add_pos_of_coprime hc'
  rw [countZero_lowerChristoffel hp, countZero_lowerChristoffel hp'] at h0
  rw [countOne_lowerChristoffel hp, countOne_lowerChristoffel hp'] at h1
  rw [h0, h1]

/-- **Stern–Brocot slope bijection**: the slope map `w ↦ |w|_1 / |w|_0` is a bijection from proper
Christoffel words onto strictly positive rational numbers `{q : ℚ // 0 < q}`. -/
theorem properChristoffel_slope_bijective :
    Function.Bijective (fun w : {w : List Bool // IsProperChristoffelWord w} ↦
      (⟨(countOne w.1 : ℚ) / (countZero w.1 : ℚ), by
        obtain ⟨_, h0, h1⟩ := isProperChristoffelWord_iff_counts_pos.mp w.2
        exact div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h0)⟩ : {q : ℚ // 0 < q})) := by
  constructor
  · intro w₁ w₂ heq
    have hdiv : (countOne w₁.1 : ℚ) / (countZero w₁.1 : ℚ) =
        (countOne w₂.1 : ℚ) / (countZero w₂.1 : ℚ) := congrArg Subtype.val heq
    obtain ⟨a₁, b₁, ha₁, _, hc₁, hw₁⟩ :=
      isProperChristoffelWord_iff_exists_lowerChristoffel.mp w₁.2
    obtain ⟨a₂, b₂, ha₂, _, hc₂, hw₂⟩ :=
      isProperChristoffelWord_iff_exists_lowerChristoffel.mp w₂.2
    have hp₁ : 0 < a₁ + b₁ := by omega
    have hp₂ : 0 < a₂ + b₂ := by omega
    rw [hw₁, hw₂, countOne_lowerChristoffel hp₁, countZero_lowerChristoffel hp₁,
      countOne_lowerChristoffel hp₂, countZero_lowerChristoffel hp₂] at hdiv
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (by omega))
      (Nat.cast_ne_zero.mpr (by omega))] at hdiv
    have hmul : b₁ * a₂ = b₂ * a₁ := by exact_mod_cast hdiv
    have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
      (hc₁.dvd_of_dvd_mul_left ⟨b₂, by linarith⟩) (hc₂.dvd_of_dvd_mul_left ⟨b₁, by linarith⟩)
    subst ha_eq
    have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < a₁) hmul
    subst hb_eq; exact Subtype.ext (hw₁.trans hw₂.symm)
  · rintro ⟨q, hq⟩
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
    set a := q.den; set b := q.num.natAbs
    have hprop : IsProperChristoffelWord (List.lowerChristoffel a b) :=
      isProperChristoffelWord_iff_exists_lowerChristoffel.mpr
        ⟨a, b, q.den_pos, Int.natAbs_pos.mpr hnum_pos.ne', q.reduced.symm, rfl⟩
    refine ⟨⟨List.lowerChristoffel a b, hprop⟩, Subtype.ext ?_⟩
    have hp : 0 < a + b := add_pos_of_coprime q.reduced.symm
    simp only [countOne_lowerChristoffel hp, countZero_lowerChristoffel hp]
    have hb_cast : (b : ℚ) = (q.num : ℚ) := by
      have hb_z : (b : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
      exact_mod_cast hb_z
    rw [hb_cast]; exact Rat.num_div_den q

/-- If `false :: w ++ [true]` (`0w1`) is a Christoffel word, then `w.reverse = w`. -/
theorem reverse_eq_of_isChristoffelWord_false_append_true {w : List Bool}
    (hw : IsChristoffelWord (false :: w ++ [true])) : w.reverse = w := by
  obtain ⟨a, b, ha, hb, hcop, heq⟩ := isProperChristoffelWord_iff_exists_lowerChristoffel.mp
    (isProperChristoffelWord_iff_counts_pos.mpr ⟨hw, by simp, by simp⟩)
  rw [List.lowerChristoffel_eq_false_append_central_append_true ha hb] at heq
  rw [List.append_inj_left' (List.cons.inj heq).2 rfl]
  exact List.centralWord_reverse ha hb hcop

/-- If `false :: w ++ [true]` (`0w1`) is a Christoffel word, then `w` is a palindrome. -/
theorem palindrome_of_isChristoffelWord_false_append_true {w : List Bool}
    (hw : IsChristoffelWord (false :: w ++ [true])) : w.Palindrome :=
  List.Palindrome.of_reverse_eq (reverse_eq_of_isChristoffelWord_false_append_true hw)

/-! ### 2. Recursive Markoff Triples and Classical Markoff Homomorphism $\mu$ -/

/-- Recursive definition of positive Markoff triples `(x, y, z)` with middle coordinate largest:
`(1, 1, 1)`, `(1, 2, 1)`, and `(1, 5, 2)` are Markoff triples, and if `(x, y, z)` is a Markoff
triple with `x ≤ y` and `z ≤ y`, then `(x, 3 * x * y - z, y)` and `(y, 3 * y * z - x, z)` are
Markoff triples. -/
inductive IsRecursiveMarkoffTriple : ℤ → ℤ → ℤ → Prop
  | base_111 : IsRecursiveMarkoffTriple 1 1 1
  | base_121 : IsRecursiveMarkoffTriple 1 2 1
  | base_152 : IsRecursiveMarkoffTriple 1 5 2
  | left_step {x y z : ℤ} :
      IsRecursiveMarkoffTriple x y z → x ≤ y → z ≤ y →
        IsRecursiveMarkoffTriple x (3 * x * y - z) y
  | right_step {x y z : ℤ} :
      IsRecursiveMarkoffTriple x y z → x ≤ y → z ≤ y →
        IsRecursiveMarkoffTriple y (3 * y * z - x) z

/-- Construct membership in `TauCeti.positiveMarkoffTriples` from three positive integers
satisfying the Markoff equation. -/
lemma mem_positiveMarkoffTriples_mk {x y z : ℤ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z) :
    (![x, y, z] : Fin 3 → ℤ) ∈ TauCeti.positiveMarkoffTriples := by
  refine TauCeti.mem_positiveMarkoffTriples.mpr ⟨TauCeti.mem_markoffSet.mpr ?_, fun i ↦ ?_⟩
  · simpa using heq
  · fin_cases i <;> assumption

/-- Extract positivity and the Markoff equation from `![x, y, z] ∈ TauCeti.positiveMarkoffTriples`.
-/
lemma unpack_mem_positiveMarkoffTriples {x y z : ℤ}
    (ht : (![x, y, z] : Fin 3 → ℤ) ∈ TauCeti.positiveMarkoffTriples) :
    0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z := by
  obtain ⟨hset, hpos⟩ := TauCeti.mem_positiveMarkoffTriples.mp ht
  rw [TauCeti.mem_markoffSet] at hset
  exact ⟨by simpa using hpos 0, by simpa using hpos 1, by simpa using hpos 2, by simpa using hset⟩

/-- A triple `(x, y, z)` satisfies `IsRecursiveMarkoffTriple x y z` if and only if `![x, y, z]` is
a positive Markoff triple with middle coordinate largest (`x ≤ y` and `z ≤ y`). -/
theorem isRecursiveMarkoffTriple_iff {x y z : ℤ} :
    IsRecursiveMarkoffTriple x y z ↔
      (![x, y, z] : Fin 3 → ℤ) ∈ TauCeti.positiveMarkoffTriples ∧ x ≤ y ∧ z ≤ y := by
  constructor
  · intro h
    induction h with
    | base_111 =>
      exact ⟨mem_positiveMarkoffTriples_mk zero_lt_one zero_lt_one zero_lt_one (by norm_num),
        le_rfl, le_rfl⟩
    | base_121 =>
      exact ⟨mem_positiveMarkoffTriples_mk zero_lt_one (by norm_num) zero_lt_one (by norm_num),
        by norm_num, by norm_num⟩
    | base_152 =>
      exact ⟨TauCeti.mem_positiveMarkoffTriples_one_five_two, by norm_num, by norm_num⟩
    | @left_step x y z _ hxy hzy ih =>
      obtain ⟨hx, hy, _, heq⟩ := unpack_mem_positiveMarkoffTriples ih.1
      have hx1 : 1 ≤ x := hx; have hy1 : 1 ≤ y := hy
      refine ⟨mem_positiveMarkoffTriples_mk hx (by nlinarith) hy (by linear_combination heq),
        by nlinarith, by nlinarith⟩
    | @right_step x y z _ hxy hzy ih =>
      obtain ⟨_, hy, hz, heq⟩ := unpack_mem_positiveMarkoffTriples ih.1
      have hy1 : 1 ≤ y := hy; have hz1 : 1 ≤ z := hz
      refine ⟨mem_positiveMarkoffTriples_mk hy (by nlinarith) hz (by linear_combination heq),
        by nlinarith, by nlinarith⟩
  · have hdesc : ∀ (n : ℕ) (x y z : ℤ), y.toNat = n →
        (![x, y, z] : Fin 3 → ℤ) ∈ TauCeti.positiveMarkoffTriples → x ≤ y → z ≤ y →
        IsRecursiveMarkoffTriple x y z := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro x y z hn ht hxy hzy
        obtain ⟨hx, hy, hz, heq⟩ := unpack_mem_positiveMarkoffTriples ht
        by_cases hle2 : y ≤ 2
        · have hall : ∀ i : Fin 3, (![x, y, z] : Fin 3 → ℤ) i ≤ 2 := fun i ↦ by
            fin_cases i <;> simp <;> omega
          rcases (TauCeti.forall_le_two_iff_exists_eq_of_mem_positiveMarkoffTriples ht).mp hall with
            h1 | h211 | h121 | h112
          · obtain ⟨rfl, rfl, rfl⟩ : x = 1 ∧ y = 1 ∧ z = 1 :=
              ⟨congrFun h1 0, congrFun h1 1, congrFun h1 2⟩
            exact .base_111
          · have : x = 2 := congrFun h211 0; have : y = 1 := congrFun h211 1; omega
          · obtain ⟨rfl, rfl, rfl⟩ : x = 1 ∧ y = 2 ∧ z = 1 :=
              ⟨congrFun h121 0, congrFun h121 1, congrFun h121 2⟩
            exact .base_121
          · have : y = 1 := congrFun h112 1; have : z = 2 := congrFun h112 2; omega
        · rcases le_total z x with hzx | hxz
          · have heq' : z ^ 2 + x ^ 2 + y ^ 2 = 3 * z * x * y := by linear_combination heq
            have hne1 : ¬(z = 1 ∧ x = 1 ∧ y = 1) := by omega
            have hlt : x < y := TauCeti.lt_of_markoff heq' hz hzx hxy hne1
            set w := 3 * z * x - y
            have hw_pos : 0 < w := TauCeti.three_mul_mul_sub_pos_of_markoff heq' hy
            have hw_le : w ≤ x := TauCeti.three_mul_mul_sub_le_of_markoff heq' hz hzx hxy hne1
            have ht' := mem_positiveMarkoffTriples_mk hw_pos hx hz
              (by dsimp only [w]; linear_combination heq)
            have hrec := ih x.toNat (by omega) w x z rfl ht' hw_le hzx
            simpa [show 3 * x * z - w = y by dsimp only [w]; ring] using hrec.right_step hw_le hzx
          · have heq' : x ^ 2 + z ^ 2 + y ^ 2 = 3 * x * z * y := by linear_combination heq
            have hne1 : ¬(x = 1 ∧ z = 1 ∧ y = 1) := by omega
            have hlt : z < y := TauCeti.lt_of_markoff heq' hx hxz hzy hne1
            set w := 3 * x * z - y
            have hw_pos : 0 < w := TauCeti.three_mul_mul_sub_pos_of_markoff heq' hy
            have hw_le : w ≤ z := TauCeti.three_mul_mul_sub_le_of_markoff heq' hx hxz hzy hne1
            have ht' := mem_positiveMarkoffTriples_mk hx hz hw_pos
              (by dsimp only [w]; linear_combination heq)
            have hrec := ih z.toNat (by omega) x z w rfl ht' hxz hw_le
            simpa [show 3 * x * z - w = y by dsimp only [w]; ring] using hrec.left_step hxz hw_le
    exact fun ⟨ht, hxy, hzy⟩ ↦ hdesc y.toNat x y z rfl ht hxy hzy

/-- Generator matrix of the classical Markoff homomorphism:
`muGen false = [[2, 1], [1, 1]]` and `muGen true = [[5, 2], [2, 1]]`. -/
def muGen (b : Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  cond b (Matrix.of ![![5, 2], ![2, 1]]) (Matrix.of ![![2, 1], ![1, 1]])

lemma muGen_def (b : Bool) :
    muGen b = cond b (Matrix.of ![![5, 2], ![2, 1]]) (Matrix.of ![![2, 1], ![1, 1]]) := by rfl

@[simp, grind =] lemma muGen_false : muGen false = Matrix.of ![![2, 1], ![1, 1]] := by rfl

@[simp, grind =] lemma muGen_true : muGen true = Matrix.of ![![5, 2], ![2, 1]] := by rfl

@[simp, grind =]
lemma det_muGen (b : Bool) : (muGen b).det = 1 := by cases b <;> simp [muGen, Matrix.det_fin_two]

/-- Classical Markoff matrix product `mu w = (w.map muGen).prod` for `w : List Bool`. -/
def mu (w : List Bool) : Matrix (Fin 2) (Fin 2) ℤ := (w.map muGen).prod

lemma mu_def (w : List Bool) : mu w = (w.map muGen).prod := by rfl

@[simp, grind =] lemma mu_nil : mu [] = 1 := by simp [mu]

@[simp, grind =] lemma mu_cons (b : Bool) (w : List Bool) : mu (b :: w) = muGen b * mu w := by
  simp [mu]

@[grind =] lemma mu_singleton (b : Bool) : mu [b] = muGen b := by simp [mu]

@[simp, grind =] lemma mu_append (u v : List Bool) : mu (u ++ v) = mu u * mu v := by simp [mu]

/-- Every matrix `mu w` has determinant `1`. -/
@[simp, grind =]
theorem det_mu (w : List Bool) : (mu w).det = 1 := by
  induction w with
  | nil => simp
  | cons b w ih => rw [mu_cons, Matrix.det_mul, det_muGen, ih, one_mul]

private def muGenGL (b : Bool) : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := muGen b
  inv := cond b (Matrix.of ![![1, -2], ![-2, 5]]) (Matrix.of ![![1, -1], ![-1, 2]])
  val_inv := by
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [muGen, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [muGen, Matrix.mul_apply, Fin.sum_univ_two]

/-- Classical Markoff monoid homomorphism `FreeMonoid Bool →* GL₂(ℤ)`. -/
def muGL : FreeMonoid Bool →* Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  FreeMonoid.lift muGenGL

/-- Coercing `muGL x` from `GL₂(ℤ)` to `Matrix (Fin 2) (Fin 2) ℤ` gives `mu x.toList`. -/
@[simp, grind =]
theorem coe_muGL (x : FreeMonoid Bool) :
    (muGL x : Matrix (Fin 2) (Fin 2) ℤ) = mu x.toList := by
  have h := FreeMonoid.hom_map_lift (Units.coeHom (Matrix (Fin 2) (Fin 2) ℤ)) muGenGL x
  simpa [muGL, FreeMonoid.lift_apply, mu, Function.comp_def, muGenGL] using h

lemma muGL_def (x : FreeMonoid Bool) :
    (muGL x : Matrix (Fin 2) (Fin 2) ℤ) = mu x.toList :=
  coe_muGL x

/-- Worked example: `mu [false, false, true, false, true] = [[463, 194], [284, 119]]`, exhibiting
the Markoff number `194` at entry `(0, 1)`. -/
theorem mu_example_00101 :
    mu [false, false, true, false, true] = Matrix.of ![![463, 194], ![284, 119]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mu_cons, mu_nil, muGen_false, muGen_true, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### 3. Cayley–Hamilton Trace Invariant on Christoffel Standard Pairs -/

private lemma sq_eq_trace_smul_sub_one {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det = 1) :
    A * A = A.trace • A - 1 := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.trace,
      Matrix.diag_apply, Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul, Fin.isValue,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero] <;>
    ring_nf <;> linarith

private lemma mul_self_mul_eq_of_det_one {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = 1)
    (B : Matrix (Fin 2) (Fin 2) ℤ) : A * A * B = A.trace • (A * B) - B := by
  rw [sq_eq_trace_smul_sub_one hA, sub_mul, smul_mul_assoc, one_mul]

private lemma mul_mul_self_eq_of_det_one (A : Matrix (Fin 2) (Fin 2) ℤ)
    {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B.det = 1) : A * (B * B) = B.trace • (A * B) - A := by
  rw [sq_eq_trace_smul_sub_one hB, mul_sub, mul_smul_comm, mul_one]

/-- Induction principle over standard Christoffel pairs `(u, v)` whose concatenation `u ++ v`
is a Christoffel word, rooted at `([false], [true])`. -/
lemma standard_pair_induction {P : List Bool → List Bool → Prop} (hbase : P [false] [true])
    (hleft : ∀ {u v : List Bool}, IsChristoffelWord u → IsChristoffelWord v →
      IsChristoffelWord (u ++ v) → P u v → P u (u ++ v))
    (hright : ∀ {u v : List Bool}, IsChristoffelWord u → IsChristoffelWord v →
      IsChristoffelWord (u ++ v) → P u v → P (u ++ v) v)
    {u v : List Bool} (hu : IsChristoffelWord u) (hv : IsChristoffelWord v)
    (huv : IsChristoffelWord (u ++ v)) : P u v := by
  obtain ⟨a₁, b₁, hc₁, rfl⟩ := isChristoffelWord_iff_exists_lowerChristoffel.mp hu
  obtain ⟨a₂, b₂, hc₂, rfl⟩ := isChristoffelWord_iff_exists_lowerChristoffel.mp hv
  obtain ⟨a₃, b₃, hc₃, heq⟩ := isChristoffelWord_iff_exists_lowerChristoffel.mp huv
  obtain ⟨rfl, rfl, hdet⟩ := det_eq_one_of_lowerChristoffel_append hc₁ hc₂ hc₃ heq
  refine det_param_rec
    (P := fun x₁ y₁ x₂ y₂ ↦ P (List.lowerChristoffel x₁ y₁) (List.lowerChristoffel x₂ y₂))
    (by simpa [lowerChristoffel_one_zero, lowerChristoffel_zero_one] using hbase) ?_ ?_
    (a₁ + b₁ + a₂ + b₂) a₁ b₁ a₂ b₂ rfl (add_pos_of_coprime hc₁) (add_pos_of_coprime hc₂) hdet
  · intro x₁ y₁ x₂ y₂ hx1 hx2 hxdet hP
    obtain ⟨hwu, hwv, hwuv⟩ := isChristoffelWord_standardPair_of_det_eq_one hx1 hx2 hxdet
    rw [← lowerChristoffel_append_of_det_eq_one hx1 hx2 hxdet] at hwuv ⊢
    exact hleft hwu hwv hwuv hP
  · intro x₁ y₁ x₂ y₂ hx1 hx2 hxdet hP
    obtain ⟨hwu, hwv, hwuv⟩ := isChristoffelWord_standardPair_of_det_eq_one hx1 hx2 hxdet
    rw [← lowerChristoffel_append_of_det_eq_one hx1 hx2 hxdet] at hwuv ⊢
    exact hright hwu hwv hwuv hP

/-- For any Christoffel standard pair `(u, v)`, `mu` satisfies the trace invariant
`(mu _).trace = 3 * mu _ 0 1` on `u`, `v`, and `u ++ v`, and produces a recursive Markoff triple
with middle entry `mu (u ++ v) 0 1 ≥ 5`. -/
lemma mu_standardPair_invariant {u v : List Bool}
    (hu : IsChristoffelWord u) (hv : IsChristoffelWord v) (huv : IsChristoffelWord (u ++ v)) :
    (mu u).trace = 3 * mu u 0 1 ∧ (mu v).trace = 3 * mu v 0 1 ∧
      (mu (u ++ v)).trace = 3 * mu (u ++ v) 0 1 ∧
      IsRecursiveMarkoffTriple (mu u 0 1) (mu (u ++ v) 0 1) (mu v 0 1) ∧
      5 ≤ mu (u ++ v) 0 1 := by
  refine standard_pair_induction
    (P := fun x y ↦ (mu x).trace = 3 * mu x 0 1 ∧ (mu y).trace = 3 * mu y 0 1 ∧
      (mu (x ++ y)).trace = 3 * mu (x ++ y) 0 1 ∧
      IsRecursiveMarkoffTriple (mu x 0 1) (mu (x ++ y) 0 1) (mu y 0 1) ∧ 5 ≤ mu (x ++ y) 0 1)
    ?_ ?_ ?_ hu hv huv
  · have hm0 : mu [false] = Matrix.of ![![2, 1], ![1, 1]] := by simp [mu_cons, mu_nil]
    have hm1 : mu [true] = Matrix.of ![![5, 2], ![2, 1]] := by simp [mu_cons, mu_nil]
    have hm01 : mu ([false] ++ [true]) = Matrix.of ![![12, 5], ![7, 3]] := by
      rw [mu_append, hm0, hm1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hm0, hm1, hm01]
    refine ⟨?_, ?_, ?_, .base_152, by norm_num⟩ <;> simp [Matrix.trace, Fin.sum_univ_two]
  · intro u v _ _ _ ⟨htu, htv, htuv, hrec, hge5⟩
    obtain ⟨_, hxy, hzy⟩ := isRecursiveMarkoffTriple_iff.mp hrec
    have hprod : mu (u ++ (u ++ v)) = (mu u).trace • mu (u ++ v) - mu v := by
      rw [mu_append, mu_append, ← mul_assoc, mul_self_mul_eq_of_det_one (det_mu u)]
    have h01 : mu (u ++ (u ++ v)) 0 1 = 3 * mu u 0 1 * mu (u ++ v) 0 1 - mu v 0 1 := by
      rw [hprod]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, htu]
    have htr : (mu (u ++ (u ++ v))).trace = 3 * mu (u ++ (u ++ v)) 0 1 := by
      rw [h01, hprod, Matrix.trace_sub, Matrix.trace_smul, htu, htuv, htv]; ring
    have hpos_u : 1 ≤ mu u 0 1 := (unpack_mem_positiveMarkoffTriples
      (isRecursiveMarkoffTriple_iff.mp hrec).1).1
    refine ⟨htu, htuv, htr, ?_, by nlinarith⟩
    rw [h01]; exact hrec.left_step hxy hzy
  · intro u v _ _ _ ⟨htu, htv, htuv, hrec, hge5⟩
    obtain ⟨_, hxy, hzy⟩ := isRecursiveMarkoffTriple_iff.mp hrec
    have hprod : mu ((u ++ v) ++ v) = (mu v).trace • mu (u ++ v) - mu u := by
      rw [mu_append, mu_append, mul_assoc, mul_mul_self_eq_of_det_one _ (det_mu v)]
    have h01 : mu ((u ++ v) ++ v) 0 1 = 3 * mu (u ++ v) 0 1 * mu v 0 1 - mu u 0 1 := by
      rw [hprod]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, htv]; ring
    have htr : (mu ((u ++ v) ++ v)).trace = 3 * mu ((u ++ v) ++ v) 0 1 := by
      rw [h01, hprod, Matrix.trace_sub, Matrix.trace_smul, htu, htuv, htv]; ring
    have hpos_v : 1 ≤ mu v 0 1 := (unpack_mem_positiveMarkoffTriples
      (isRecursiveMarkoffTriple_iff.mp hrec).1).2.2.1
    refine ⟨htuv, htv, htr, ?_, by nlinarith⟩
    rw [h01]; exact hrec.right_step hxy hzy

/-- Every Christoffel word `w` satisfies `(mu w).trace = 3 * mu w 0 1`. -/
theorem trace_mu_of_isChristoffelWord {w : List Bool} (hw : IsChristoffelWord w) :
    (mu w).trace = 3 * mu w 0 1 := by
  by_cases h0 : w = [false]
  · subst h0; simp [mu_cons, mu_nil, Matrix.trace, Fin.sum_univ_two]
  · by_cases h1 : w = [true]
    · subst h1; simp [mu_cons, mu_nil, Matrix.trace, Fin.sum_univ_two]
    · obtain ⟨a, b, ha, hb, hcop, rfl⟩ :=
        isProperChristoffelWord_iff_exists_lowerChristoffel.mp ⟨hw, h0, h1⟩
      obtain ⟨a₁, b₁, a₂, b₂, hp1, hp2, rfl, rfl, hdet⟩ := exists_standard_split ha hb hcop
      obtain ⟨hu, hv, huv⟩ := isChristoffelWord_standardPair_of_det_eq_one hp1 hp2 hdet
      rw [← lowerChristoffel_append_of_det_eq_one hp1 hp2 hdet] at huv ⊢
      exact (mu_standardPair_invariant hu hv huv).2.2.1

/-- Left Vieta step for `(mu _ 0 1)` from a Christoffel left child `u`. -/
lemma mu_left_child_01 {u v : List Bool} (hu : IsChristoffelWord u) :
    mu (u ++ (u ++ v)) 0 1 = 3 * mu u 0 1 * mu (u ++ v) 0 1 - mu v 0 1 := by
  have hprod : mu (u ++ (u ++ v)) = (mu u).trace • mu (u ++ v) - mu v := by
    rw [mu_append, mu_append, ← mul_assoc, mul_self_mul_eq_of_det_one (det_mu u)]
  rw [hprod, trace_mu_of_isChristoffelWord hu]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

/-- Right Vieta step for `(mu _ 0 1)` from a Christoffel right child `v`. -/
lemma mu_right_child_01 {u v : List Bool} (hv : IsChristoffelWord v) :
    mu ((u ++ v) ++ v) 0 1 = 3 * mu (u ++ v) 0 1 * mu v 0 1 - mu u 0 1 := by
  have hprod : mu ((u ++ v) ++ v) = (mu v).trace • mu (u ++ v) - mu u := by
    rw [mu_append, mu_append, mul_assoc, mul_mul_self_eq_of_det_one _ (det_mu v)]
  rw [hprod, trace_mu_of_isChristoffelWord hv]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

end Papers.arxiv_2212_09852
