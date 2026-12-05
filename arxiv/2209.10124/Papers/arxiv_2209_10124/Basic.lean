module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen and Marjan Sheibani,
   "Pseudo core invertibility in Banach *-algebras and its applications", arXiv:2209.10124,
   https://arxiv.org/abs/2209.10124. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import PaperLib.RingTheory.CoreInverse.PseudoCore
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Pseudo-Core Invertibility Characterizations and Literal Condition (3) Counterexample

Lean 4 formalization under standard Lean axioms of Section 1 and power/square reduction for
pseudo-core inverses in Huanyin Chen and Marjan Sheibani, *Pseudo core invertibility in Banach
\*-algebras and its applications* (`arXiv:2209.10124v1`, `main.tex`),
proved across unital `StarRing`s directly on top of `PaperLib.RingTheory.CoreInverse` and
`PaperLib.RingTheory.GeneralizedInverse`.

## Main declarations

- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_tfae`: four-way `List.TFAE` equivalence
  between `IsPseudoCoreInvertible a`, `IsDrazinInvertible a ∧ IsOneThreeInvertible (a ^
  posDrazinIndex a)`, the repaired principal right-ideal characterization `∃ x n, 1 ≤ n ∧
  a ^ n * x * a ^ n = a ^ n ∧ a^n A = x A = x^* A`, and `∃ m ≥ 1, IsCoreInvertible (a ^ m)`.
- `isPseudoCoreInvertible_iff_isDrazinInvertible_and_isOneThree_drazinIndex`: characterization
  using `drazinIndex a` (inside `Papers.arxiv_2209_10124`).
- `Papers.arxiv_2209_10124.exists_not_literal_thm1_cond3_finTwo`:
  `E₁₂ : Matrix (Fin 2) (Fin 2) ℂ` is pseudo-core invertible (nilpotent of index `2`), refuting the
  unexponentiated literal RHS `a^n x a^n = a`.
- `Papers.arxiv_2209_10124.isPseudoCoreInvertible_of_sq`,
  `Papers.arxiv_2209_10124.pseudoCoreInverse_of_sq`:
  `IsPseudoCoreInvertible (a ^ 2) → IsPseudoCoreInvertible a` with
  `pseudoCoreInverse a = a * pseudoCoreInverse (a ^ 2)`.

## Source correspondence

- `main.tex`:
  - Section 1, Theorem 1.1 (lines 58–64): `isPseudoCoreInvertible_tfae`,
    `isPseudoCoreInvertible_iff_isDrazinInvertible_and_isOneThree_drazinIndex`,
    `exists_not_literal_thm1_cond3_finTwo`.
  - Cited `[GC, Thm 2.6]` square reduction used in Section 4 (lines 471, 565):
    `isPseudoCoreInvertible_of_sq`, `pseudoCoreInverse_of_sq`.

## Formalization Notes

- Theorem 1.1(3) (`arXiv:2209.10124v1`, line 62) omits the exponent `^n` on the right-hand side
  (`a^n x a^n = a` rather than `a^n x a^n = a^n`), writes `R` for `\mathcal{A}`, and uses the
  positive-integer convention `n ∈ ℕ`; refuted on `E₁₂ ∈ Matrix (Fin 2) (Fin 2) ℂ` in
  `exists_not_literal_thm1_cond3_finTwo` and repaired in `isPseudoCoreInvertible_tfae`.
-/

public section

namespace Papers.arxiv_2209_10124

open StarRing

section CharacterizationsAndSquare

variable {A : Type*} [Ring A] [StarRing A]

/-- Principal right-ideal equality `u A = v A` is equivalent to principal left-ideal equality
`A u* = A v*` in any unital `StarRing`. -/
theorem span_right_eq_iff_span_left_star {u v : A} :
    Submodule.span Aᵐᵒᵖ ({u} : Set A) = Submodule.span Aᵐᵒᵖ ({v} : Set A) ↔
      Submodule.span A ({star u} : Set A) = Submodule.span A ({star v} : Set A) := by
  simp only [le_antisymm_iff, span_singleton_right_le_iff, span_singleton_left_le_iff]
  refine ⟨fun ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ ↦ ⟨⟨star r, ?_⟩, ⟨star s, ?_⟩⟩,
    fun ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ ↦ ⟨⟨star r, ?_⟩, ⟨star s, ?_⟩⟩⟩
  · simpa using congrArg star hr
  · simpa using congrArg star hs
  · simpa using congrArg star hr
  · simpa using congrArg star hs

omit [StarRing A] in
private lemma pow_mul_pow_add_eq_of_pow_mul {a x : A} {k : ℕ}
    (hxk : x * a ^ (k + 1) = a ^ k) : ∀ r : ℕ, x ^ r * a ^ (k + r) = a ^ k
  | 0 => by simp
  | r + 1 => by
    calc x ^ (r + 1) * a ^ (k + (r + 1))
        = x ^ r * (x * a ^ (k + 1)) * a ^ r := by
          rw [pow_succ x r, show k + (r + 1) = (k + 1) + r by omega, pow_add a (k + 1) r]
          noncomm_ring
      _ = x ^ r * a ^ (k + r) := by rw [hxk, mul_assoc, ← pow_add]
      _ = a ^ k := pow_mul_pow_add_eq_of_pow_mul hxk r

/-- If `x` is a pseudo-core inverse of `a` at exponent `m` and `m ≤ k`, then `x ^ k` is a core
inverse of `a ^ k`. -/
theorem isCoreInverseOf_pow_of_isPseudoCoreInverseOf {a x : A} {m k : ℕ}
    (h : IsPseudoCoreInverseOf a x m) (hmk : m ≤ k) :
    IsCoreInverseOf (a ^ k) (x ^ k) := by
  have hk1 : 1 ≤ k := le_trans h.1 hmk
  have hxk : x * a ^ (k + 1) = a ^ k := (mul_pow_succ_and_pow_mul_pow_of_pow_mul h.2.1 hmk).1
  rw [isCoreInverseOf_iff_three_eqs]
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_mul_pow_eq_mul_of_mul_sq h.2.2.1 hk1, h.2.2.2]
  · rw [← pow_mul, show k * 2 = k + k by omega, pow_mul_pow_add_eq_of_pow_mul hxk k]
  · calc a ^ k * (x ^ k) ^ 2
        = (a ^ k * x ^ (k + 1)) * x ^ (k - 1) := by
          rw [← pow_mul, show k * 2 = (k + 1) + (k - 1) by omega, pow_add, ← mul_assoc]
      _ = x * x ^ (k - 1) := by rw [pow_mul_pow_succ_eq_of_mul_sq h.2.2.1 k]
      _ = x ^ k := by rw [← pow_succ' x (k - 1), Nat.sub_add_cancel hk1]

/-- For every `k ≥ pseudoCoreIndex a`, if `a` is pseudo-core invertible then `a ^ k` is core
invertible. -/
theorem isCoreInvertible_pow_of_isPseudoCoreInvertible {a : A} {k : ℕ}
    (ha : IsPseudoCoreInvertible a) (hmk : pseudoCoreIndex a ≤ k) :
    IsCoreInvertible (a ^ k) :=
  ⟨pseudoCoreInverse a ^ k,
    isCoreInverseOf_pow_of_isPseudoCoreInverseOf ha.isPseudoCoreInverseOf_pseudoCoreInverse hmk⟩

/-- Every power of a core-invertible element is core invertible. -/
theorem isCoreInvertible_pow_of_isCoreInvertible {a : A} (ha : IsCoreInvertible a) (k : ℕ) :
    IsCoreInvertible (a ^ k) := by
  rcases k with _ | n
  · exact ⟨1, by simp⟩
  · rcases ha with ⟨x, hx⟩
    exact ⟨x ^ (n + 1), isCoreInverseOf_pow_of_isPseudoCoreInverseOf
      (isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hx) (Nat.succ_pos n)⟩

omit [StarRing A] in
private lemma isDrazinInverseOf_one_pow_of_le {a d : A} {k m : ℕ}
    (hd : IsDrazinInverseOf a d k) (hkm : k ≤ m) :
    IsDrazinInverseOf (a ^ m) (d ^ m) 1 := by
  have hm := hd.mono hkm
  rw [isDrazinInverseOf_iff, pow_one]
  refine ⟨hm.commute.pow_pow m m, hm.pow m |>.mul_self, ?_⟩
  rcases m with _ | n
  · simp
  · calc a ^ (n + 1) * d ^ (n + 1) * a ^ (n + 1)
        = d ^ (n + 1) * a ^ ((n + 1) + (n + 1)) := by
          rw [(hm.commute.pow_pow (n + 1) (n + 1)).eq, mul_assoc, ← pow_add]
      _ = a ^ (n + 1) := hm.pow_mul_pow_add_eq (n + 1)

omit [StarRing A] in
private lemma isDrazinInverseOf_pow_pred_of_one {a d : A} {m : ℕ} (hm : 1 ≤ m)
    (hd : IsDrazinInverseOf (a ^ m) d 1) :
    IsDrazinInverseOf a (a ^ (m - 1) * d) m := by
  rcases m with _ | k
  · simp at hm
  simp only [Nat.add_sub_cancel]
  have hcy : Commute a d := (hd.commute_of_commute ((Commute.refl a).pow_left (k + 1))).symm
  refine isDrazinInverseOf_iff_pow_succ_mul.mpr
    ⟨((Commute.refl a).pow_right k).mul_right hcy, ?_, ?_⟩
  · calc (a ^ k * d) * a * (a ^ k * d)
        = a ^ k * (d * a ^ (k + 1) * d) := by rw [pow_succ' a k]; noncomm_ring
      _ = a ^ k * d := by rw [hd.mul_self]
  · calc a ^ (k + 1 + 1) * (a ^ k * d)
        = (a ^ (k + 1) * a ^ (k + 1)) * d := by
          rw [← mul_assoc, ← pow_add, ← pow_add, show k + 1 + 1 + k = k + 1 + (k + 1) by omega]
      _ = (a ^ (k + 1)) ^ (1 + 1) * d := by rw [← pow_one (a ^ (k + 1)), ← pow_add, pow_one]
      _ = a ^ (k + 1) := by simpa using hd.pow_succ_mul_eq_pow le_rfl

/-- If `a ^ m` is core invertible for some `m ≥ 1`, then `a` is pseudo-core invertible. -/
theorem isPseudoCoreInvertible_of_isCoreInvertible_pow {a : A} {m : ℕ} (hm : 1 ≤ m)
    (hcore : IsCoreInvertible (a ^ m)) : IsPseudoCoreInvertible a := by
  obtain ⟨⟨d₁, hd₁⟩, h13⟩ :=
    isCoreInvertible_iff_isGroupInvertible_and_isOneThreeInvertible.mp hcore
  have hda : IsDrazinInverseOf a (a ^ (m - 1) * d₁) m :=
    isDrazinInverseOf_pow_pred_of_one hm hd₁
  have hinv : IsDrazinInvertible a := ⟨_, _, hda⟩
  have hle : posDrazinIndex a ≤ m := hda.posDrazinIndex_le hm
  exact ((isPseudoCoreInvertible_and_index_eq_iff (a := a) (m := posDrazinIndex a)
    (k := m) hle).mpr ⟨hinv, rfl, h13⟩).1

/-- Four-way `List.TFAE` equivalence characterizing pseudo-core invertibility in any unital
`StarRing`, relating it to Drazin invertibility plus `{1, 3}`-invertibility of
`a ^ posDrazinIndex a`, the generalized equation `a ^ n * x * a ^ n = a ^ n` (`1 ≤ n`) with equal
principal right ideals generated by `a ^ n`, `x`, and `star x`, and core invertibility of `a ^ m`
for some `1 ≤ m`. -/
theorem isPseudoCoreInvertible_tfae (a : A) :
    List.TFAE
      [IsPseudoCoreInvertible a,
       IsDrazinInvertible a ∧ IsOneThreeInvertible (a ^ posDrazinIndex a),
       ∃ (x : A) (n : ℕ), 1 ≤ n ∧ a ^ n * x * a ^ n = a ^ n ∧
         Submodule.span Aᵐᵒᵖ ({a ^ n} : Set A) = Submodule.span Aᵐᵒᵖ ({x} : Set A) ∧
         Submodule.span Aᵐᵒᵖ ({x} : Set A) = Submodule.span Aᵐᵒᵖ ({star x} : Set A),
       ∃ m : ℕ, 1 ≤ m ∧ IsCoreInvertible (a ^ m)] := by
  tfae_have 1 → 2 := fun ha ↦ by
    obtain ⟨hd, _, h13⟩ := (isPseudoCoreInvertible_and_index_eq_iff le_rfl).mp ⟨ha, rfl⟩
    rw [ha.pseudoCoreIndex_eq_posDrazinIndex] at h13
    exact ⟨hd, h13⟩
  tfae_have 2 → 4 := fun ⟨hd, h13⟩ ↦ by
    refine ⟨posDrazinIndex a, hd.one_le_posDrazinIndex, ?_⟩
    have hg : IsGroupInvertible (a ^ posDrazinIndex a) :=
      ⟨drazinInverse a ^ posDrazinIndex a,
        isDrazinInverseOf_one_pow_of_le hd.isDrazinInverseOf_posDrazinIndex le_rfl⟩
    exact isCoreInvertible_iff_isGroupInvertible_and_isOneThreeInvertible.mpr ⟨hg, h13⟩
  tfae_have 4 → 1 := fun ⟨m, hm, hcore⟩ ↦ isPseudoCoreInvertible_of_isCoreInvertible_pow hm hcore
  tfae_have 3 ↔ 4 := by
    refine ⟨fun ⟨x, n, hn, haxa, hax_span, hx_star⟩ ↦ ⟨n, hn, x, ?_⟩,
      fun ⟨m, hm, x, hx⟩ ↦ ⟨x, m, hm, ?_⟩⟩
    · rw [isCoreInverseOf_iff_span]
      refine ⟨haxa, hax_span.symm, ?_⟩
      have hleft : Submodule.span A ({star (star x)} : Set A) =
          Submodule.span A ({star (a ^ n)} : Set A) :=
        span_right_eq_iff_span_left_star.mp (hx_star.symm.trans hax_span.symm)
      simpa only [star_star] using hleft
    · rw [isCoreInverseOf_iff_span] at hx
      have hleft : Submodule.span A ({star (star x)} : Set A) =
          Submodule.span A ({star (a ^ m)} : Set A) := by
        simpa only [star_star] using hx.2.2
      have hright : Submodule.span Aᵐᵒᵖ ({star x} : Set A) =
          Submodule.span Aᵐᵒᵖ ({a ^ m} : Set A) :=
        span_right_eq_iff_span_left_star.mpr hleft
      exact ⟨hx.1, hx.2.1.symm, hx.2.1.trans hright.symm⟩
  tfae_finish

/-- Characterization of pseudo-core invertibility of `a` in any unital `StarRing` as Drazin
invertibility of `a` together with `{1, 3}`-invertibility of `a ^ drazinIndex a`. -/
theorem isPseudoCoreInvertible_iff_isDrazinInvertible_and_isOneThree_drazinIndex (a : A) :
    IsPseudoCoreInvertible a ↔
      IsDrazinInvertible a ∧ IsOneThreeInvertible (a ^ drazinIndex a) := by
  have h12 : IsPseudoCoreInvertible a ↔
      IsDrazinInvertible a ∧ IsOneThreeInvertible (a ^ posDrazinIndex a) :=
    (isPseudoCoreInvertible_tfae a).out 1 2
  have h14 : IsPseudoCoreInvertible a ↔ ∃ m : ℕ, 1 ≤ m ∧ IsCoreInvertible (a ^ m) :=
    (isPseudoCoreInvertible_tfae a).out 1 4
  refine ⟨fun ha ↦ ?_, fun ⟨hd, h13⟩ ↦ ?_⟩
  · obtain ⟨hd, hpos13⟩ := h12.mp ha
    refine ⟨hd, ?_⟩
    by_cases hu : IsUnit a
    · rw [hu.drazinIndex_eq_zero, pow_zero]
      exact ⟨1, by simp⟩
    · have hpos : posDrazinIndex a = drazinIndex a := by
        rw [hd.posDrazinIndex_eq_max_drazinIndex_one, max_eq_left]
        exact hd.one_le_drazinIndex_iff_not_isUnit.mpr hu
      rw [← hpos]
      exact hpos13
  · by_cases hu : IsUnit a
    · rcases hu with ⟨u, rfl⟩
      exact h14.mpr ⟨1, le_rfl,
        isCoreInvertible_iff_isGroupInvertible_and_isOneThreeInvertible.mpr
          ⟨by simpa only [pow_one] using u.isUnit.isGroupInvertible,
           ⟨↑u⁻¹, by simp [isOneThreeInverse_iff]⟩⟩⟩
    · have hpos : posDrazinIndex a = drazinIndex a := by
        rw [hd.posDrazinIndex_eq_max_drazinIndex_one, max_eq_left]
        exact hd.one_le_drazinIndex_iff_not_isUnit.mpr hu
      exact h12.mpr ⟨hd, by rw [hpos]; exact h13⟩

/-- Counterexample showing that replacing `a ^ n * x * a ^ n = a ^ n` (`1 ≤ n`) by
`a ^ n * x * a ^ n = a` fails even on `2 × 2` complex matrices: the matrix unit
`E₁₂ ∈ Matrix (Fin 2) (Fin 2) ℂ` is pseudo-core invertible (`E₁₂ ^ 2 = 0`), yet no `x` and
`n : ℕ` satisfy `E₁₂ ^ n * x * E₁₂ ^ n = E₁₂` together with equal principal right ideals generated
by `E₁₂ ^ n`, `x`, and `star x`. -/
theorem exists_not_literal_thm1_cond3_finTwo :
    ∃ E₁₂ : Matrix (Fin 2) (Fin 2) ℂ,
      IsPseudoCoreInvertible E₁₂ ∧
        ¬ ∃ (x : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ),
          E₁₂ ^ n * x * E₁₂ ^ n = E₁₂ ∧
            Submodule.span (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ ({E₁₂ ^ n} : Set _) =
              Submodule.span (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ ({x} : Set _) ∧
            Submodule.span (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ ({x} : Set _) =
              Submodule.span (Matrix (Fin 2) (Fin 2) ℂ)ᵐᵒᵖ ({star x} : Set _) := by
  let E₁₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hsq : E₁₂ ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E₁₂, sq, Matrix.mul_apply]
  have hpc : IsPseudoCoreInvertible E₁₂ := by
    refine ⟨0, 2, by decide, ?_, ?_, ?_⟩ <;>
      simp [pow_succ, hsq]
  refine ⟨E₁₂, hpc, ?_⟩
  rintro ⟨x, n, haxa, hspan1, hspan2⟩
  rcases n with _ | _ | k
  · rw [pow_zero, one_mul, mul_one] at haxa
    subst haxa
    obtain ⟨r, hr⟩ := span_singleton_right_le_iff.mp hspan1.le
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hr
    simp [E₁₂, Matrix.mul_apply] at h11
  · rw [pow_one] at haxa hspan1
    obtain ⟨r, hr⟩ := span_singleton_right_le_iff.mp hspan1.ge
    obtain ⟨s, hs⟩ := span_singleton_right_le_iff.mp hspan2.ge
    have hx10 : x 1 0 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hr
      simpa [E₁₂, Matrix.mul_apply] using h
    have hx11 : x 1 1 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hr
      simpa [E₁₂, Matrix.mul_apply] using h
    have hst10 : (star x) 1 0 = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hs
      simpa [Matrix.mul_apply, hx10, hx11] using h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) haxa
    simp [E₁₂, Matrix.mul_apply, hx10] at h01
  · have hpow : E₁₂ ^ (k + 2) = 0 := by
      rw [show k + 2 = 2 + k by omega, pow_add, hsq, zero_mul]
    rw [hpow, zero_mul, zero_mul] at haxa
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) haxa
    simp [E₁₂] at h01

/-- Absorption identity `x * a ^ 2 * x = a * x` for any pseudo-core inverse `x` of `a`. -/
theorem mul_sq_mul_self_of_isPseudoCoreInverseOf {a x : A} {m : ℕ}
    (h : IsPseudoCoreInverseOf a x m) : x * a ^ 2 * x = a * x := by
  have h1 : a * x = a ^ m * x ^ m := (pow_mul_pow_eq_mul_of_mul_sq h.2.2.1 h.1).symm
  calc x * a ^ 2 * x = x * a * (a * x) := by rw [sq]; noncomm_ring
    _ = x * a * (a ^ m * x ^ m) := by rw [← h1]
    _ = (x * a ^ (m + 1)) * x ^ m := by rw [pow_succ' a m]; noncomm_ring
    _ = a ^ m * x ^ m := by rw [h.2.1]
    _ = a * x := h1.symm

/-- Absorption identity `x * a ^ 2 * x = a * x` for `x = pseudoCoreInverse a`. -/
theorem mul_sq_mul_self_pseudoCoreInverse {a : A}
    (ha : IsPseudoCoreInvertible a) :
    pseudoCoreInverse a * a ^ 2 * pseudoCoreInverse a = a * pseudoCoreInverse a :=
  mul_sq_mul_self_of_isPseudoCoreInverseOf ha.isPseudoCoreInverseOf_pseudoCoreInverse

/-- Power identity `(a ^ 2 * x) ^ k = a ^ (k + 1) * x` for `k ≥ 1` and any pseudo-core inverse
`x` of `a`. -/
theorem sq_mul_pow_of_isPseudoCoreInverseOf {a x : A} {m : ℕ}
    (h : IsPseudoCoreInverseOf a x m) :
    ∀ {k : ℕ}, 1 ≤ k → (a ^ 2 * x) ^ k = a ^ (k + 1) * x
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simp
  | k + 2, _ => by
    rw [pow_succ, sq_mul_pow_of_isPseudoCoreInverseOf h (Nat.succ_pos k)]
    calc (a ^ (k + 2) * x) * (a ^ 2 * x)
        = a ^ (k + 2) * (x * a ^ 2 * x) := by noncomm_ring
      _ = a ^ (k + 2) * (a * x) := by rw [mul_sq_mul_self_of_isPseudoCoreInverseOf h]
      _ = a ^ (k + 3) * x := by rw [pow_succ a (k + 2)]; noncomm_ring

/-- For any pseudo-core inverse `y` of `a ^ 2` at exponent `m`, `a * y` is a pseudo-core inverse
of `a` at exponent `2 * m + 1`. -/
theorem isPseudoCoreInverseOf_mul_of_sq {a y : A} {m : ℕ}
    (hy : IsPseudoCoreInverseOf (a ^ 2) y m) :
    IsPseudoCoreInverseOf a (a * y) (2 * m + 1) := by
  have hm1 : 1 ≤ m := hy.1
  have hapow : a ^ (2 * m + 1 + 1) = (a ^ 2) ^ (m + 1) := by
    rw [← pow_mul, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
  have hapow' : a ^ (2 * m + 1) = a * (a ^ 2) ^ m := by
    rw [← pow_mul, pow_succ' a (2 * m)]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hapow, hapow', mul_assoc a y ((a ^ 2) ^ (m + 1)), hy.2.1]
  · have hyy : y = (a ^ 2) ^ m * y ^ (m + 1) :=
      (pow_mul_pow_succ_eq_of_mul_sq hy.2.2.1 m).symm
    have hcomm : Commute a ((a ^ 2) ^ m) := by
      rw [← pow_mul]; exact (Commute.refl a).pow_right (2 * m)
    have hid : (a ^ 2 * y) * (a ^ 2) ^ m = (a ^ 2) ^ m := by
      calc (a ^ 2 * y) * (a ^ 2) ^ m
          = ((a ^ 2) ^ m * y ^ m) * (a ^ 2) ^ m := by
            rw [pow_mul_pow_eq_mul_of_mul_sq hy.2.2.1 hm1]
        _ = (a ^ 2) ^ m := pow_mul_pow_mul_pow_eq_of_pow_mul_and_mul_sq hy.2.1 hy.2.2.1 le_rfl
    have hp : a ^ 2 * y * (a * y) = a * y := by
      calc a ^ 2 * y * (a * y)
          = (a ^ 2 * y) * (a * ((a ^ 2) ^ m * y ^ (m + 1))) := by
            conv_lhs => enter [2, 2]; rw [hyy]
        _ = (a ^ 2 * y) * (((a ^ 2) ^ m * a) * y ^ (m + 1)) := by
            rw [← mul_assoc a ((a ^ 2) ^ m), hcomm.eq, mul_assoc]
        _ = ((a ^ 2 * y) * (a ^ 2) ^ m) * a * y ^ (m + 1) := by noncomm_ring
        _ = (a ^ 2) ^ m * a * y ^ (m + 1) := by rw [hid]
        _ = a * ((a ^ 2) ^ m * y ^ (m + 1)) := by
            rw [← hcomm.eq, mul_assoc]
        _ = a * y := by rw [← hyy]
    simpa [sq, mul_assoc] using hp
  · rw [← mul_assoc, ← sq, hy.2.2.2]

/-- If `a ^ 2` is pseudo-core invertible, then `a` is pseudo-core invertible. -/
theorem isPseudoCoreInvertible_of_sq {a : A} (h : IsPseudoCoreInvertible (a ^ 2)) :
    IsPseudoCoreInvertible a :=
  let ⟨y, m, hy⟩ := h
  ⟨a * y, 2 * m + 1, isPseudoCoreInverseOf_mul_of_sq hy⟩

/-- Explicit square-reduction formula `pseudoCoreInverse a = a * pseudoCoreInverse (a ^ 2)`
when `a ^ 2` is pseudo-core invertible. -/
theorem pseudoCoreInverse_of_sq {a : A} (h : IsPseudoCoreInvertible (a ^ 2)) :
    pseudoCoreInverse a = a * pseudoCoreInverse (a ^ 2) :=
  (isPseudoCoreInverseOf_mul_of_sq
    h.isPseudoCoreInverseOf_pseudoCoreInverse).eq_pseudoCoreInverse.symm

/-- For `a` pseudo-core invertible, `a * pseudoCoreInverse a` is a star projection. -/
theorem isStarProjection_mul_pseudoCoreInverse {a : A}
    (ha : IsPseudoCoreInvertible a) : IsStarProjection (a * pseudoCoreInverse a) := by
  have h := ha.isPseudoCoreInverseOf_pseudoCoreInverse
  have h13 := (h.isOneThreeInverse_pow le_rfl).isStarProjection_mul
  have heq : a ^ pseudoCoreIndex a * pseudoCoreInverse a ^ pseudoCoreIndex a =
      a * pseudoCoreInverse a :=
    pow_mul_pow_eq_mul_of_mul_sq h.2.2.1 h.1
  rwa [heq] at h13

end CharacterizationsAndSquare

end Papers.arxiv_2209_10124
