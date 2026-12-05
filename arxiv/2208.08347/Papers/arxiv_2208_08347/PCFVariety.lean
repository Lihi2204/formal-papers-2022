module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yoshinori Kanamura and Hyuga Yoshizaki, "Some periodic integer continued fraction expansions of
sqrt(m) and application to the Pell equations", arXiv:2208.08347 (v1),
https://arxiv.org/abs/2208.08347. Original paper copyright (c) 2022 Yoshinori Kanamura and Hyuga
Yoshizaki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Algebra.ContinuedFractions.Evaluation

/-!
# Periodic Continued Fraction Varieties, Parameter Polynomials, and Convergence

Foundational algebraic and analytic framework for periodic integer continued fraction (PICF)
expansions and Periodic Continued Fraction (PCF) varieties following Kanamura and Yoshizaki
(`arXiv:2208.08347v1`):

1. **Parameter polynomials**: `polyM1`, `polyM2`, `polyM2Prime`, `polyM3`, symmetries, lower
   bounds (`≥ 2`), and non-squareness over `ℤ`.
2. **Periodic sequences, minimal periods, and convergents**: `periodicSeq`, `HasMinimalPeriod`
   (length `1`–`5` characterizations and shift-minimality equivalence), `cfMatrix`, `cfConvNum`,
   `cfConvDen` (disambiguated from unit-interval `GenContFract.cfNum`/`cfDen`), and
   `ContFractConvergesTo`, `PCFConvergesTo`, `PICFConvergesTo`.
3. **PCF matrix `E` and PCF variety `V`**: `pcfMatrixE`, `InPCFVariety`, `InPCFVarietyNonDeg`,
   conjugation/determinant laws, periodic shift recurrences, and explicit `(1, 1)`, `(1, 2)`,
   `(1, 3)`, and `(0, 3)` formulas.
4. **Square-root PICF convergence**: `irrational_sqrt_int`, necessity
   (`inPCFVariety_of_picfConvergesTo_sqrt`), general real convergence
   (`pcfConvergesTo_of_inPCFVariety`), and integer specialization
   (`picfConvergesTo_sqrt_of_inPCFVariety` and sign corollaries).
5. **Regular CF bridge and uniqueness**: `IsRegularCFSeq`, bridge to `infEvalInt`, and uniqueness.

## Main declarations

- `polyM1`, `polyM2`, `polyM2Prime`, `polyM3`, `two_le_polyM1`, `not_isSquare_polyM1`,
  `two_le_polyM2`, `not_isSquare_polyM2`, `two_le_polyM2Prime`, `not_isSquare_polyM2Prime`,
  `two_le_polyM3`, `not_isSquare_polyM3`.
- `periodicSeq`, `HasMinimalPeriod`, `hasMinimalPeriod_singleton`, `hasMinimalPeriod_pair_iff`,
  `hasMinimalPeriod_triple_iff`, `hasMinimalPeriod_quad_iff`, `hasMinimalPeriod_quint_iff`,
  `cfMatrix`, `cfConvNum`, `cfConvDen`, `ContFractConvergesTo`, `PCFConvergesTo`,
  `PICFConvergesTo`, `ContFractConvergesTo.unique`, `PICFConvergesTo.neg`,
  `PCFConvergesTo.shift_one`.
- `pcfMatrixE`, `continuantMatrix_mul_invBlock`, `pcfMatrixE_mul_continuantMatrix`,
  `det_pcfMatrixE`, `map_pcfMatrixE`, `cfMatrix_periodic_add_length`, `cfMatrix_periodic_add_mul`,
  `cfMatrix_periodic_eq_pow_mul`, `InPCFVariety`, `InPCFVarietyNonDeg`,
  `not_neg_pcfVariety_sqrt_two`, `pcfMatrixE_one_one`, `inPCFVariety_one_one_iff`,
  `pcfMatrixE_one_two`, `inPCFVariety_one_two_iff`, `pcfMatrixE_one_three`,
  `inPCFVariety_one_three_iff`, `pcfMatrixE_zero_three`, `inPCFVariety_zero_three_iff`.
- `irrational_sqrt_int`, `inPCFVariety_of_picfConvergesTo_sqrt`,
  `pcfConvergesTo_of_inPCFVariety`, `picfConvergesTo_sqrt_of_inPCFVariety`,
  `picfConvergesTo_sqrt_of_inPCFVariety_pos`, `picfConvergesTo_neg_sqrt_of_inPCFVariety_neg`,
  `IsRegularCFSeq`, `contFractConvergesTo_infEvalInt_of_isRegularCFSeq`,
  `infEvalInt_eq_of_picfConvergesTo_regular`, `isRegularCFSeq_unique`.

## Source correspondence

In `contifrac_third_draft_ver2.tex` (`arXiv:2208.08347v1`):
- Section 1 (Equation (1.1)): `polyM1`, `polyM2`, `polyM2Prime`, `polyM3`, `periodicSeq`,
  `HasMinimalPeriod`, `IsRegularCFSeq`, `isRegularCFSeq_unique`.
- Section 2.1: `cfMatrix`, `cfConvNum`, `cfConvDen` and initial/recurrence lemmas.
- Section 2.2 (Definition 2.4, Proposition 2.5, Definition 2.6): `pcfMatrixE`, `InPCFVariety`,
  `InPCFVarietyNonDeg`, `inPCFVariety_of_picfConvergesTo_sqrt`, `pcfConvergesTo_of_inPCFVariety`,
  `picfConvergesTo_sqrt_of_inPCFVariety`.
- Section 3 (Equations (3.1)–(3.4)):
  `pcfMatrixE_one_one`..`inPCFVariety_one_three_iff`.
- Section 5 (Equation (5.1)): `pcfMatrixE_zero_three`, `inPCFVariety_zero_three_iff`,
  `PCFConvergesTo.shift_one`.
-/

public section

open Filter Topology GenContFract

namespace Papers.arxiv_2208_08347

/-! ### Parameter Polynomials -/

section ParameterPolynomials

/-- One-parameter family `m₁(t) = t² + 1`. -/
def polyM1 (t : ℤ) : ℤ := t ^ 2 + 1
theorem polyM1_def (t : ℤ) : polyM1 t = t ^ 2 + 1 := by rfl

/-- First two-parameter family `m₂(s, t) = s² t² + t`. -/
def polyM2 (s t : ℤ) : ℤ := s ^ 2 * t ^ 2 + t
theorem polyM2_def (s t : ℤ) : polyM2 s t = s ^ 2 * t ^ 2 + t := by rfl

/-- Second two-parameter family `m₂'(s, t) = s² t² + 2t`. -/
def polyM2Prime (s t : ℤ) : ℤ := s ^ 2 * t ^ 2 + 2 * t
theorem polyM2Prime_def (s t : ℤ) : polyM2Prime s t = s ^ 2 * t ^ 2 + 2 * t := by rfl

/-- Two-parameter family `m₃(s, t) = 16 t² s⁴ + 8 t s³ + (8 t² + 1) s² + 6 t s + t² + 1`. -/
def polyM3 (s t : ℤ) : ℤ :=
  16 * t ^ 2 * s ^ 4 + 8 * t * s ^ 3 + (8 * t ^ 2 + 1) * s ^ 2 + 6 * t * s + t ^ 2 + 1
theorem polyM3_def (s t : ℤ) :
    polyM3 s t =
      16 * t ^ 2 * s ^ 4 + 8 * t * s ^ 3 + (8 * t ^ 2 + 1) * s ^ 2 + 6 * t * s + t ^ 2 + 1 := by
  rfl

@[simp] theorem polyM1_neg (t : ℤ) : polyM1 (-t) = polyM1 t := by simp only [polyM1_def]; ring
@[simp] theorem polyM1_zero : polyM1 0 = 1 := by simp only [polyM1_def]; norm_num
@[simp] theorem polyM2_neg_left (s t : ℤ) : polyM2 (-s) t = polyM2 s t := by
  simp only [polyM2_def]; ring
@[simp] theorem polyM2Prime_neg_left (s t : ℤ) : polyM2Prime (-s) t = polyM2Prime s t := by
  simp only [polyM2Prime_def]; ring
@[simp] theorem polyM3_neg_neg (s t : ℤ) : polyM3 (-s) (-t) = polyM3 s t := by
  simp only [polyM3_def]; ring
@[simp] theorem polyM3_zero_left (t : ℤ) : polyM3 0 t = t ^ 2 + 1 := by
  simp only [polyM3_def]; ring
@[simp] theorem polyM3_zero_right (s : ℤ) : polyM3 s 0 = s ^ 2 + 1 := by
  simp only [polyM3_def]; ring
@[simp] theorem polyM3_one_left (t : ℤ) : polyM3 1 t = 25 * t ^ 2 + 14 * t + 2 := by
  simp only [polyM3_def]; ring
@[simp] theorem polyM3_neg_one_left (t : ℤ) : polyM3 (-1) t = 25 * t ^ 2 - 14 * t + 2 := by
  simp only [polyM3_def]; ring

private lemma not_isSquare_of_between_sq {n a : ℤ} (ha : 0 ≤ a)
    (h1 : a ^ 2 < n) (h2 : n < (a + 1) ^ 2) : ¬ IsSquare n := by
  rintro ⟨k, rfl⟩
  have : a < |k| := by nlinarith [sq_abs k, abs_nonneg k]
  have : |k| < a + 1 := by nlinarith [sq_abs k, abs_nonneg k]
  omega

/-- For every nonzero integer `t`, `polyM1 t` is not a square in `ℤ`. -/
theorem not_isSquare_polyM1 {t : ℤ} (ht : t ≠ 0) : ¬ IsSquare (polyM1 t) := by
  have := Int.one_le_abs ht
  refine not_isSquare_of_between_sq (a := |t|) (by omega) ?_ ?_ <;>
    · rw [polyM1_def]; nlinarith [sq_abs t]

/-- For every nonzero integer `t`, `2 ≤ polyM1 t`. -/
theorem two_le_polyM1 {t : ℤ} (ht : t ≠ 0) : 2 ≤ polyM1 t := by
  have := Int.one_le_abs ht; rw [polyM1_def]; nlinarith [sq_abs t]

/-- For nonzero `s, t` with `0 < polyM2 s t`, `polyM2 s t` is not a square in `ℤ`. -/
theorem not_isSquare_polyM2 {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) (hpos : 0 < polyM2 s t) :
    ¬ IsSquare (polyM2 s t) := by
  have hs1 : 1 ≤ |s| := Int.one_le_abs hs; rw [polyM2_def] at hpos ⊢
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · set u : ℤ := -t; have hu1 : 1 ≤ u := by omega
    have hgt : u < 2 * |s| * u - 1 := by
      by_cases h1 : |s| = 1
      · have : s ^ 2 = 1 := by nlinarith [sq_abs s]
        nlinarith
      · have : 2 ≤ |s| := by omega
        nlinarith
    refine not_isSquare_of_between_sq (a := |s| * u - 1) (by nlinarith) ?_ ?_ <;>
      nlinarith [sq_abs s]
  · refine not_isSquare_of_between_sq (a := |s| * t) (by nlinarith) ?_ ?_ <;> nlinarith [sq_abs s]

/-- For nonzero `s, t` with `0 < polyM2 s t`, `2 ≤ polyM2 s t`. -/
theorem two_le_polyM2 {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) (hpos : 0 < polyM2 s t) :
    2 ≤ polyM2 s t := by
  have : polyM2 s t ≠ 1 := fun h ↦ not_isSquare_polyM2 hs ht hpos (h ▸ IsSquare.one)
  omega

/-- For nonzero `s, t` with `0 < polyM2Prime s t`, `polyM2Prime s t` is not a square in `ℤ`. -/
theorem not_isSquare_polyM2Prime {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hpos : 0 < polyM2Prime s t) : ¬ IsSquare (polyM2Prime s t) := by
  have hs1 : 1 ≤ |s| := Int.one_le_abs hs; rw [polyM2Prime_def] at hpos ⊢
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · set u : ℤ := -t; have hu1 : 1 ≤ u := by omega
    by_cases hs2 : |s| = 1
    · have : s ^ 2 = 1 := by nlinarith [sq_abs s]
      have : 3 ≤ u := by nlinarith
      refine not_isSquare_of_between_sq (a := u - 2) (by omega) ?_ ?_ <;> nlinarith
    · have : 2 ≤ |s| := by omega
      have : 2 * u < 2 * |s| * u - 1 := by nlinarith
      refine not_isSquare_of_between_sq (a := |s| * u - 1) (by nlinarith) ?_ ?_ <;>
        nlinarith [sq_abs s]
  · refine not_isSquare_of_between_sq (a := |s| * t) (by nlinarith) ?_ ?_ <;> nlinarith [sq_abs s]

/-- For nonzero `s, t` with `0 < polyM2Prime s t`, `2 ≤ polyM2Prime s t`. -/
theorem two_le_polyM2Prime {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) (hpos : 0 < polyM2Prime s t) :
    2 ≤ polyM2Prime s t := by
  have : polyM2Prime s t ≠ 1 := fun h ↦ not_isSquare_polyM2Prime hs ht hpos (h ▸ IsSquare.one)
  omega

/-- Pell identity `(16 t s⁴ + 4 s³ + 8 t s² + 3 s + t)² + 1 = polyM3 s t * (4 s² + 1)²`. -/
theorem polyM3_pell_identity (s t : ℤ) :
    (16 * t * s ^ 4 + 4 * s ^ 3 + 8 * t * s ^ 2 + 3 * s + t) ^ 2 + 1 =
      polyM3 s t * (4 * s ^ 2 + 1) ^ 2 := by rw [polyM3_def]; ring

/-- For all integers `s, t`, `1 ≤ polyM3 s t`. -/
theorem one_le_polyM3 (s t : ℤ) : 1 ≤ polyM3 s t := by
  have hid := polyM3_pell_identity s t; have hpos : 0 < (4 * s ^ 2 + 1) ^ 2 := by positivity
  nlinarith [sq_nonneg (16 * t * s ^ 4 + 4 * s ^ 3 + 8 * t * s ^ 2 + 3 * s + t)]

/-- Whenever `s ≠ 0 ∨ t ≠ 0`, `polyM3 s t` is not a square in `ℤ`. -/
theorem not_isSquare_polyM3 {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0) : ¬ IsSquare (polyM3 s t) := by
  rintro ⟨k, hk⟩; set X : ℤ := 16 * t * s ^ 4 + 4 * s ^ 3 + 8 * t * s ^ 2 + 3 * s + t
  have hsq : IsSquare (polyM1 X) :=
    ⟨k * (4 * s ^ 2 + 1), by rw [polyM1_def, polyM3_pell_identity s t, hk]; ring⟩
  have hX0 : X = 0 := by by_contra hne; exact not_isSquare_polyM1 hne hsq
  have hprod : polyM3 s t * (4 * s ^ 2 + 1) ^ 2 = 1 := by
    have hid := polyM3_pell_identity s t
    rw [show 16 * t * s ^ 4 + 4 * s ^ 3 + 8 * t * s ^ 2 + 3 * s + t = X from rfl, hX0] at hid
    linarith
  have hm1 : 1 ≤ polyM3 s t := one_le_polyM3 s t
  have hs0 : s = 0 := by nlinarith [sq_nonneg s]
  have ht0 : t = 0 := by dsimp [X] at hX0; subst hs0; linarith
  exact hst.elim (fun h ↦ h hs0) (fun h ↦ h ht0)

/-- Whenever `s ≠ 0 ∨ t ≠ 0`, `2 ≤ polyM3 s t`. -/
theorem two_le_polyM3 {s t : ℤ} (hst : s ≠ 0 ∨ t ≠ 0) : 2 ≤ polyM3 s t := by
  have hm1 := one_le_polyM3 s t
  have : polyM3 s t ≠ 1 := fun h ↦ not_isSquare_polyM3 hst (h ▸ IsSquare.one)
  omega

end ParameterPolynomials

/-! ### Periodic Sequences, Minimal Periods, and Convergents -/

section PeriodicSequences

/-- Eventually periodic sequence with preperiod `pre` and nonempty repeating block `per`. -/
def periodicSeq {R : Type*} (pre per : List R) (hper : per ≠ []) (n : ℕ) : R :=
  if h : n < pre.length then pre[n]
  else per[(n - pre.length) % per.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hper))

theorem periodicSeq_def {R : Type*} (pre per : List R) (hper : per ≠ []) (n : ℕ) :
    periodicSeq pre per hper n =
      if h : n < pre.length then pre[n]
      else per[(n - pre.length) % per.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hper)) := by
  rfl

/-- Evaluation of `periodicSeq` inside the preperiod (`n < pre.length`). -/
theorem periodicSeq_of_lt {R : Type*} (pre per : List R) (hper : per ≠ []) {n : ℕ}
    (hn : n < pre.length) : periodicSeq pre per hper n = pre[n] := by simp [periodicSeq_def, hn]

/-- Evaluation of `periodicSeq` on or after the preperiod (`pre.length ≤ n`). -/
theorem periodicSeq_of_le {R : Type*} (pre per : List R) (hper : per ≠ []) {n : ℕ}
    (hn : pre.length ≤ n) :
    periodicSeq pre per hper n =
      per[(n - pre.length) % per.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hper)) := by
  simp [periodicSeq_def, not_lt.mpr hn]

@[simp] theorem periodicSeq_nil {R : Type*} (per : List R) (hper : per ≠ []) (n : ℕ) :
    periodicSeq [] per hper n =
      per[n % per.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hper)) := by
  simp [periodicSeq_def]

/-- Periodicity of `periodicSeq` beyond the preperiod. -/
theorem periodicSeq_add_length {R : Type*} (pre per : List R) (hper : per ≠ []) {n : ℕ}
    (hn : pre.length ≤ n) :
    periodicSeq pre per hper (n + per.length) = periodicSeq pre per hper n := by
  rw [periodicSeq_of_le pre per hper (by omega), periodicSeq_of_le pre per hper hn]
  congr 1; rw [show n + per.length - pre.length = (n - pre.length) + per.length by omega,
    Nat.add_mod_right]

/-- Functoriality of `periodicSeq` under applying a function `f`. -/
theorem periodicSeq_map {R S : Type*} (f : R → S) (pre per : List R) (hper : per ≠ []) (n : ℕ) :
    f (periodicSeq pre per hper n) =
      periodicSeq (pre.map f) (per.map f) (by simpa using hper) n := by
  by_cases hn : n < pre.length
  · rw [periodicSeq_of_lt _ _ _ hn, periodicSeq_of_lt _ _ _ (by simpa using hn), List.getElem_map]
  · have hle := not_lt.mp hn
    rw [periodicSeq_of_le _ _ _ hle, periodicSeq_of_le _ _ _ (by simpa using hle)]; simp

/-- Shifting a single preperiod term to the end of the period preserves `periodicSeq`. -/
theorem periodicSeq_shift_one {R : Type*} (a : R) (b : List R)
    (h1 : b ++ [a] ≠ []) (h2 : a :: b ≠ []) :
    periodicSeq [a] (b ++ [a]) h1 = periodicSeq [] (a :: b) h2 := by
  funext n; cases n with | zero => simp [periodicSeq_def] | succ m =>
    rw [periodicSeq_of_le _ _ _ (by simp), periodicSeq_nil]
    have hlen1 : (b ++ [a]).length = b.length + 1 := by simp
    have hlen2 : (a :: b).length = b.length + 1 := by simp
    have hmod_lt : m % (b.length + 1) < b.length + 1 := Nat.mod_lt m (Nat.succ_pos _)
    simp only [List.length_singleton, Nat.add_sub_cancel, hlen1, hlen2]
    by_cases hlt : m % (b.length + 1) < b.length
    · have hm1 : (m + 1) % (b.length + 1) = m % (b.length + 1) + 1 := by
        have hdm := Nat.div_add_mod m (b.length + 1)
        rw [show m + 1 = (b.length + 1) * (m / (b.length + 1)) + (m % (b.length + 1) + 1) by
          omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [hm1, List.getElem_append_left hlt, List.getElem_cons_succ]
    · have heq : m % (b.length + 1) = b.length := by omega
      have hm1 : (m + 1) % (b.length + 1) = 0 := by
        have hdm := Nat.div_add_mod m (b.length + 1)
        rw [show m + 1 = (b.length + 1) * (m / (b.length + 1) + 1) by nlinarith, Nat.mul_mod_right]
      simp only [heq, hm1, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]

/-- A finite list `per` has **minimal period** if it is nonempty and no proper positive divisor
`d ∣ per.length` (`0 < d < per.length`) repeats `per` cyclically. (Divisibility `d ∣ per.length`
is essential for genuine shift-minimality, e.g. `[1, 2, 1, 2, 1]` at `d = 2`.) -/
def HasMinimalPeriod {R : Type*} (per : List R) : Prop :=
  per ≠ [] ∧ ∀ d (hd : 0 < d) (hlt : d < per.length), d ∣ per.length →
    ¬ (∀ i (hi : i < per.length), per[i] = per[i % d]'(lt_trans (Nat.mod_lt i hd) hlt))

theorem hasMinimalPeriod_def {R : Type*} (per : List R) :
    HasMinimalPeriod per ↔
      per ≠ [] ∧ ∀ d (hd : 0 < d) (hlt : d < per.length), d ∣ per.length →
        ¬ (∀ i (hi : i < per.length), per[i] = per[i % d]'(lt_trans (Nat.mod_lt i hd) hlt)) :=
  Iff.rfl

/-- `HasMinimalPeriod per` holds iff `per` is nonempty and its purely periodic sequence admits no
strictly smaller positive period `d < per.length`. -/
theorem hasMinimalPeriod_iff_forall_shift {R : Type*} (per : List R) :
    HasMinimalPeriod per ↔
      ∃ hper : per ≠ [], ∀ d, 0 < d → d < per.length →
        ¬ (∀ n, periodicSeq [] per hper (n + d) = periodicSeq [] per hper n) := by
  constructor
  · rintro ⟨hper, hmin⟩; refine ⟨hper, fun d hd hdl hshift ↦ ?_⟩
    set L := per.length; have hL : 0 < L := List.length_pos_of_ne_nil hper
    set g := Nat.gcd d L; have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left L hd
    have hg_lt : g < L := lt_of_le_of_lt (Nat.gcd_le_left L hd) hdl
    have hstep : ∀ k n, periodicSeq [] per hper (n + k * d) = periodicSeq [] per hper n := by
      intro k; induction k with
      | zero => intro n; simp
      | succ k ih => intro n; rw [Nat.succ_mul, ← Nat.add_assoc, hshift, ih]
    have hbez : ∃ a b : ℕ, a * d = b * L + g := by
      have hg_eq := Nat.gcd_eq_gcd_ab d L
      set k : ℕ := (Nat.gcdA d L).natAbs + (Nat.gcdB d L).natAbs + 1
      have hkA : -(k : ℤ) ≤ Nat.gcdA d L := by
        have h1 := neg_abs_le (Nat.gcdA d L); have h2 := Int.abs_eq_natAbs (Nat.gcdA d L)
        have h3 : ((Nat.gcdA d L).natAbs : ℤ) ≤ (k : ℤ) := by dsimp only [k]; omega
        omega
      have hkB : Nat.gcdB d L ≤ (k : ℤ) := by
        have h1 := le_abs_self (Nat.gcdB d L); have h2 := Int.abs_eq_natAbs (Nat.gcdB d L)
        have h3 : ((Nat.gcdB d L).natAbs : ℤ) ≤ (k : ℤ) := by dsimp only [k]; omega
        omega
      have ha_pos : 0 ≤ Nat.gcdA d L + (k : ℤ) * L := by
        have : (1 : ℤ) ≤ L := by omega
        nlinarith
      have hb_pos : 0 ≤ (k : ℤ) * d - Nat.gcdB d L := by
        have : (1 : ℤ) ≤ d := by omega
        nlinarith
      refine ⟨(Nat.gcdA d L + (k : ℤ) * L).toNat, ((k : ℤ) * d - Nat.gcdB d L).toNat, ?_⟩
      zify; rw [Int.toNat_of_nonneg ha_pos, Int.toNat_of_nonneg hb_pos]; linear_combination -hg_eq
    obtain ⟨a, b, hab⟩ := hbez
    have hshift_g : ∀ n, periodicSeq [] per hper (n + g) = periodicSeq [] per hper n := fun n ↦ by
      have h1 := hstep a n; rw [hab, periodicSeq_nil, periodicSeq_nil] at h1
      rw [periodicSeq_nil, periodicSeq_nil]
      have hmod : (n + (b * L + g)) % L = (n + g) % L := by
        rw [show n + (b * L + g) = (n + g) + b * L by omega, Nat.add_mul_mod_self_right]
      simpa only [L, hmod] using h1
    have hstep_g : ∀ q r, periodicSeq [] per hper (r + q * g) = periodicSeq [] per hper r := by
      intro q; induction q with
      | zero => intro r; simp
      | succ q ih => intro r; rw [Nat.succ_mul, ← Nat.add_assoc, hshift_g, ih]
    refine hmin g hg_pos hg_lt (Nat.gcd_dvd_right d L) fun i hi ↦ ?_
    have hdiv := hstep_g (i / g) (i % g)
    rw [show i % g + i / g * g = i by rw [mul_comm]; exact Nat.mod_add_div i g,
      periodicSeq_nil, periodicSeq_nil] at hdiv
    simpa only [L, Nat.mod_eq_of_lt hi,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt i hg_pos) hg_lt)] using hdiv
  · rintro ⟨hper, hno⟩; refine ⟨hper, fun d hd hdl hdvd hrep ↦ hno d hd hdl fun n ↦ ?_⟩
    rw [periodicSeq_nil, periodicSeq_nil,
      hrep ((n + d) % per.length) (Nat.mod_lt _ (List.length_pos_of_ne_nil hper)),
      hrep (n % per.length) (Nat.mod_lt _ (List.length_pos_of_ne_nil hper))]
    congr 1; rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]

@[simp] theorem hasMinimalPeriod_singleton {R : Type*} (a : R) : HasMinimalPeriod [a] :=
  ⟨List.cons_ne_nil a [], fun _ _ hlt _ _ ↦ by simp at hlt; omega⟩

@[simp] theorem hasMinimalPeriod_pair_iff {R : Type*} (a b : R) :
    HasMinimalPeriod [a, b] ↔ a ≠ b := by
  rw [hasMinimalPeriod_def]; constructor
  · rintro ⟨_, h⟩ hab; refine h 1 (by omega) (by simp) (by simp) fun i hi ↦ ?_
    change i < 2 at hi; interval_cases i <;> simp [hab]
  · intro hab; refine ⟨List.cons_ne_nil a [b], fun d _ hlt _ hrep ↦ ?_⟩
    change d < 2 at hlt; have : d = 1 := by omega
    subst this; exact hab (hrep 1 (by simp)).symm

@[simp] theorem hasMinimalPeriod_triple_iff {R : Type*} (a b c : R) :
    HasMinimalPeriod [a, b, c] ↔ ¬ (a = b ∧ b = c) := by
  rw [hasMinimalPeriod_def]; constructor
  · rintro ⟨_, h⟩ ⟨hab, hbc⟩; refine h 1 (by omega) (by simp) (by simp) fun i hi ↦ ?_
    change i < 3 at hi; interval_cases i <;> simp [hab, hbc]
  · intro hne; refine ⟨List.cons_ne_nil a [b, c], fun d _ hlt hdvd hrep ↦ ?_⟩
    change d < 3 at hlt; change d ∣ 3 at hdvd
    have : d = 1 := by interval_cases d <;> first | rfl | norm_num at hdvd
    subst this; have h1 : b = a := hrep 1 (by simp); have h2 : c = a := hrep 2 (by simp)
    exact hne ⟨h1.symm, h1.trans h2.symm⟩

@[simp] theorem hasMinimalPeriod_quad_iff {R : Type*} (a b c d : R) :
    HasMinimalPeriod [a, b, c, d] ↔ ¬ (a = c ∧ b = d) := by
  rw [hasMinimalPeriod_def]; constructor
  · rintro ⟨_, h⟩ ⟨hac, hbd⟩; refine h 2 (by omega) (by simp) (by simp) fun i hi ↦ ?_
    change i < 4 at hi; interval_cases i <;> simp [hac, hbd]
  · intro hne; refine ⟨List.cons_ne_nil a [b, c, d], fun k _ hlt hdvd hrep ↦ ?_⟩
    change k < 4 at hlt; change k ∣ 4 at hdvd; interval_cases k
    · have h1 : b = a := hrep 1 (by simp); have h2 : c = a := hrep 2 (by simp)
      have h3 : d = a := hrep 3 (by simp); exact hne ⟨h2.symm, h1.trans h3.symm⟩
    · have h2 : c = a := hrep 2 (by simp); have h3 : d = b := hrep 3 (by simp)
      exact hne ⟨h2.symm, h3.symm⟩
    · norm_num at hdvd

@[simp] theorem hasMinimalPeriod_quint_iff {R : Type*} (a b c d e : R) :
    HasMinimalPeriod [a, b, c, d, e] ↔ ¬ (a = b ∧ b = c ∧ c = d ∧ d = e) := by
  rw [hasMinimalPeriod_def]; constructor
  · rintro ⟨_, h⟩ ⟨hab, hbc, hcd, hde⟩; refine h 1 (by omega) (by simp) (by simp) fun i hi ↦ ?_
    change i < 5 at hi; interval_cases i <;> simp [hab, hbc, hcd, hde]
  · intro hne; refine ⟨List.cons_ne_nil a [b, c, d, e], fun k _ hlt hdvd hrep ↦ ?_⟩
    change k < 5 at hlt; change k ∣ 5 at hdvd
    have : k = 1 := by interval_cases k <;> first | rfl | norm_num at hdvd
    subst this; have h1 : b = a := hrep 1 (by simp); have h2 : c = a := hrep 2 (by simp)
    have h3 : d = a := hrep 3 (by simp); have h4 : e = a := hrep 4 (by simp)
    exact hne ⟨h1.symm, h1.trans h2.symm, h2.trans h3.symm, h3.trans h4.symm⟩

end PeriodicSequences

/-! ### Transfer-Matrix Convergents and Convergence Predicates -/

section ConvergentsSemiring

variable {R : Type*} [Semiring R]

/-- The `n`-th `2 × 2` convergent transfer matrix `M([c₀, …, cₙ])` of `c : ℕ → R`. -/
def cfMatrix (c : ℕ → R) (n : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  continuantMatrix ((List.range (n + 1)).map c)
theorem cfMatrix_def (c : ℕ → R) (n : ℕ) :
    cfMatrix c n = continuantMatrix ((List.range (n + 1)).map c) := by rfl

/-- The `n`-th convergent numerator `pₙ` of `[c₀; c₁, c₂, …]` (`cfMatrix c n 0 0`). -/
def cfConvNum (c : ℕ → R) (n : ℕ) : R := cfMatrix c n 0 0
theorem cfConvNum_def (c : ℕ → R) (n : ℕ) : cfConvNum c n = cfMatrix c n 0 0 := by rfl

/-- The `n`-th convergent denominator `qₙ` of `[c₀; c₁, c₂, …]` (`cfMatrix c n 1 0`). -/
def cfConvDen (c : ℕ → R) (n : ℕ) : R := cfMatrix c n 1 0
theorem cfConvDen_def (c : ℕ → R) (n : ℕ) : cfConvDen c n = cfMatrix c n 1 0 := by rfl

@[simp] theorem cfMatrix_zero (c : ℕ → R) : cfMatrix c 0 = simpStepMatrix (c 0) := by
  simp [cfMatrix_def]

/-- Step recurrence `cfMatrix c (n + 1) = cfMatrix c n * simpStepMatrix (c (n + 1))`. -/
theorem cfMatrix_succ (c : ℕ → R) (n : ℕ) :
    cfMatrix c (n + 1) = cfMatrix c n * simpStepMatrix (c (n + 1)) := by
  rw [cfMatrix_def, cfMatrix_def, List.range_succ, List.map_append, List.map_singleton,
    continuantMatrix_append, continuantMatrix_singleton]

@[simp] theorem cfMatrix_succ_zero_one (c : ℕ → R) (n : ℕ) :
    cfMatrix c (n + 1) 0 1 = cfConvNum c n := by
  rw [cfMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]; simp [cfConvNum_def]

@[simp] theorem cfMatrix_succ_one_one (c : ℕ → R) (n : ℕ) :
    cfMatrix c (n + 1) 1 1 = cfConvDen c n := by
  rw [cfMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]; simp [cfConvDen_def]

@[simp, grind =] theorem cfConvNum_zero (c : ℕ → R) : cfConvNum c 0 = c 0 := by
  simp [cfConvNum_def]
@[simp, grind =] theorem cfConvDen_zero (c : ℕ → R) : cfConvDen c 0 = 1 := by
  simp [cfConvDen_def]
@[simp, grind =] theorem cfConvNum_one (c : ℕ → R) : cfConvNum c 1 = c 0 * c 1 + 1 := by
  rw [cfConvNum_def, cfMatrix_succ, cfMatrix_zero, Matrix.mul_apply, Fin.sum_univ_two]; simp
@[simp, grind =] theorem cfConvDen_one (c : ℕ → R) : cfConvDen c 1 = c 1 := by
  rw [cfConvDen_def, cfMatrix_succ, cfMatrix_zero, Matrix.mul_apply, Fin.sum_univ_two]; simp

/-- Exact continuant expression for `cfConvNum c n`. -/
theorem cfConvNum_eq_continuant (c : ℕ → R) (n : ℕ) :
    cfConvNum c n = continuant ((List.range (n + 1)).map c) := by
  rw [cfConvNum_def, cfMatrix_def, continuantMatrix_zero_zero]

/-- Exact continuant expression for `cfConvDen c n`. -/
theorem cfConvDen_eq_continuant (c : ℕ → R) (n : ℕ) :
    cfConvDen c n = continuant ((List.range n).map fun i ↦ c (i + 1)) := by
  rw [cfConvDen_def, cfMatrix_def, List.range_succ_eq_map, List.map_cons, List.map_map,
    continuantMatrix_one_zero]; rfl

private lemma matrix_map_mul {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (A B : Matrix (Fin 2) (Fin 2) R) : (A * B).map f = A.map f * B.map f := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]

/-- Semiring homomorphisms commute entrywise with `simpStepMatrix`. -/
theorem map_simpStepMatrix {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (b : R) : (simpStepMatrix b).map f = simpStepMatrix (f b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Semiring homomorphisms commute entrywise with `continuantMatrix`. -/
theorem map_continuantMatrix {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) : ∀ l : List R, (continuantMatrix l).map f = continuantMatrix (l.map f)
  | [] => by ext i j; fin_cases i <;> fin_cases j <;> simp
  | a :: rest => by
    rw [continuantMatrix_cons, List.map_cons, continuantMatrix_cons, matrix_map_mul,
      map_simpStepMatrix, map_continuantMatrix f rest]

/-- Semiring homomorphisms commute entrywise with `cfMatrix`. -/
theorem map_cfMatrix {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (c : ℕ → R) (n : ℕ) : (cfMatrix c n).map f = cfMatrix (fun i ↦ f (c i)) n := by
  rw [cfMatrix_def, cfMatrix_def, map_continuantMatrix, List.map_map]; rfl

/-- Semiring homomorphisms commute with `cfConvNum`. -/
theorem map_cfConvNum {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (c : ℕ → R) (n : ℕ) : f (cfConvNum c n) = cfConvNum (fun i ↦ f (c i)) n := by
  rw [cfConvNum_def, cfConvNum_def, ← map_cfMatrix f c n]; rfl

/-- Semiring homomorphisms commute with `cfConvDen`. -/
theorem map_cfConvDen {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (c : ℕ → R) (n : ℕ) : f (cfConvDen c n) = cfConvDen (fun i ↦ f (c i)) n := by
  rw [cfConvDen_def, cfConvDen_def, ← map_cfMatrix f c n]; rfl

end ConvergentsSemiring

section ConvergentsCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Two-step recurrence `p_{n+2} = c_{n+2} * p_{n+1} + p_n` for convergent numerators. -/
@[simp, grind =] theorem cfConvNum_add_two (c : ℕ → R) (n : ℕ) :
    cfConvNum c (n + 2) = c (n + 2) * cfConvNum c (n + 1) + cfConvNum c n := by
  rw [cfConvNum_def, cfMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two, cfMatrix_succ_zero_one]
  simp only [simpStepMatrix_zero_zero, simpStepMatrix_one_zero, mul_one, ← cfConvNum_def]
  rw [mul_comm]

/-- Two-step recurrence `q_{n+2} = c_{n+2} * q_{n+1} + q_n` for convergent denominators. -/
@[simp, grind =] theorem cfConvDen_add_two (c : ℕ → R) (n : ℕ) :
    cfConvDen c (n + 2) = c (n + 2) * cfConvDen c (n + 1) + cfConvDen c n := by
  rw [cfConvDen_def, cfMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two, cfMatrix_succ_one_one]
  simp only [simpStepMatrix_zero_zero, simpStepMatrix_one_zero, mul_one, ← cfConvDen_def]
  rw [mul_comm]

end ConvergentsCommSemiring

section ConvergentsCommRing

variable {R : Type*} [CommRing R]

/-- Negating every partial quotient multiplies `cfConvNum c n` by `(-1) ^ (n + 1)`. -/
theorem cfConvNum_neg (c : ℕ → R) (n : ℕ) :
    cfConvNum (fun i ↦ -c i) n = (-1) ^ (n + 1) * cfConvNum c n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [cfConvNum_add_two, cfConvNum_add_two, ih (k + 1) (by omega), ih k (by omega),
        show k + 2 + 1 = (k + 1) + 2 by omega, show k + 1 + 1 = (k + 1) + 1 by omega]; ring

/-- Negating every partial quotient multiplies `cfConvDen c n` by `(-1) ^ n`. -/
theorem cfConvDen_neg (c : ℕ → R) (n : ℕ) :
    cfConvDen (fun i ↦ -c i) n = (-1) ^ n * cfConvDen c n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [cfConvDen_add_two, cfConvDen_add_two, ih (k + 1) (by omega), ih k (by omega)]; ring

end ConvergentsCommRing

section ConvergencePredicates

/-- A real continued-fraction sequence `c : ℕ → ℝ` converges to `x` when `cfConvDen c n ≠ 0`
eventually and `cfConvNum c n / cfConvDen c n → x`. -/
def ContFractConvergesTo (c : ℕ → ℝ) (x : ℝ) : Prop :=
  (∀ᶠ n in atTop, cfConvDen c n ≠ 0) ∧ Tendsto (fun n ↦ cfConvNum c n / cfConvDen c n) atTop (𝓝 x)

theorem contFractConvergesTo_def (c : ℕ → ℝ) (x : ℝ) :
    ContFractConvergesTo c x ↔
      (∀ᶠ n in atTop, cfConvDen c n ≠ 0) ∧
        Tendsto (fun n ↦ cfConvNum c n / cfConvDen c n) atTop (𝓝 x) := Iff.rfl

/-- A periodic real continued fraction `[pre, \overline{per}]` converges to `x`. -/
def PCFConvergesTo (pre per : List ℝ) (hper : per ≠ []) (x : ℝ) : Prop :=
  ContFractConvergesTo (periodicSeq pre per hper) x

theorem pcfConvergesTo_def (pre per : List ℝ) (hper : per ≠ []) (x : ℝ) :
    PCFConvergesTo pre per hper x ↔ ContFractConvergesTo (periodicSeq pre per hper) x := Iff.rfl

/-- A periodic integer continued fraction `[pre, \overline{per}]` converges to `x ∈ ℝ`. -/
def PICFConvergesTo (pre per : List ℤ) (hper : per ≠ []) (x : ℝ) : Prop :=
  PCFConvergesTo (pre.map (Int.cast : ℤ → ℝ)) (per.map (Int.cast : ℤ → ℝ)) (by simpa using hper) x

theorem picfConvergesTo_def (pre per : List ℤ) (hper : per ≠ []) (x : ℝ) :
    PICFConvergesTo pre per hper x ↔
      PCFConvergesTo (pre.map (Int.cast : ℤ → ℝ)) (per.map (Int.cast : ℤ → ℝ))
        (by simpa using hper) x := Iff.rfl

/-- Uniqueness of limits for `ContFractConvergesTo`. -/
theorem ContFractConvergesTo.unique {c : ℕ → ℝ} {x y : ℝ}
    (hx : ContFractConvergesTo c x) (hy : ContFractConvergesTo c y) : x = y :=
  tendsto_nhds_unique hx.2 hy.2

/-- Negating every partial quotient negates the limit of a convergent continued fraction. -/
theorem ContFractConvergesTo.neg {c : ℕ → ℝ} {x : ℝ} (hx : ContFractConvergesTo c x) :
    ContFractConvergesTo (fun i ↦ -c i) (-x) := by
  refine ⟨?_, (hx.2.neg).congr fun n ↦ ?_⟩
  · filter_upwards [hx.1] with n hn
    rw [cfConvDen_neg]; exact mul_ne_zero (pow_ne_zero n (by norm_num)) hn
  · rw [cfConvNum_neg, cfConvDen_neg, pow_succ, mul_assoc,
      mul_div_mul_left _ _ (pow_ne_zero n (by norm_num))]; ring

/-- Negating both preperiod and period negates the limit of a convergent PICF. -/
theorem PICFConvergesTo.neg {pre per : List ℤ} {hper : per ≠ []} {x : ℝ}
    (hx : PICFConvergesTo pre per hper x) :
    PICFConvergesTo (pre.map (-·)) (per.map (-·)) (by simpa using hper) (-x) := by
  rw [picfConvergesTo_def, pcfConvergesTo_def] at hx ⊢
  have hseq :
      periodicSeq ((pre.map (-·)).map (Int.cast : ℤ → ℝ))
          ((per.map (-·)).map (Int.cast : ℤ → ℝ)) (by simpa using hper) =
        fun i ↦ -periodicSeq (pre.map (Int.cast : ℤ → ℝ)) (per.map (Int.cast : ℤ → ℝ))
          (by simpa using hper) i := by
    funext i; rw [periodicSeq_map (f := fun z : ℝ ↦ -z)]; simp [List.map_map, Function.comp_def]
  rw [hseq]; exact hx.neg

/-- Shifting a single preperiod term to the end of the period preserves real PCF convergence. -/
theorem PCFConvergesTo.shift_one {a : ℝ} {b : List ℝ} (h1 : b ++ [a] ≠ []) (h2 : a :: b ≠ [])
    {x : ℝ} : PCFConvergesTo [a] (b ++ [a]) h1 x ↔ PCFConvergesTo [] (a :: b) h2 x := by
  rw [pcfConvergesTo_def, pcfConvergesTo_def, periodicSeq_shift_one a b h1 h2]

end ConvergencePredicates

/-! ### PCF Transfer Matrix `E` and PCF Variety `V` -/

section PCFMatrixAndVariety

variable {R : Type*} [CommRing R]

/-- The `2 × 2` PCF transfer matrix `E(pre, per)` over a commutative ring `R`. -/
def pcfMatrixE (pre per : List R) : Matrix (Fin 2) (Fin 2) R :=
  if pre = [] then continuantMatrix per
  else continuantMatrix (pre ++ per ++ [0] ++ pre.reverse.map (-·) ++ [0])

theorem pcfMatrixE_def (pre per : List R) :
    pcfMatrixE pre per =
      if pre = [] then continuantMatrix per
      else continuantMatrix (pre ++ per ++ [0] ++ pre.reverse.map (-·) ++ [0]) := by rfl

private lemma continuantMatrix_zero_zero_pair : continuantMatrix ([0, 0] : List R) = 1 := by
  ext i j; rw [continuantMatrix_cons, continuantMatrix_singleton, Matrix.mul_apply,
    Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

private lemma simpStepMatrix_mul_invBlock (a : R) :
    simpStepMatrix a * continuantMatrix [0, -a, 0] = 1 := by
  ext i j; rw [continuantMatrix_cons, continuantMatrix_cons, continuantMatrix_singleton]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

/-- Right-inverse block identity:
`continuantMatrix pre * continuantMatrix ([0] ++ pre.reverse.map (-·) ++ [0]) = 1`. -/
theorem continuantMatrix_mul_invBlock (pre : List R) :
    continuantMatrix pre * continuantMatrix ([0] ++ pre.reverse.map (-·) ++ [0]) = 1 := by
  induction pre with
  | nil => simpa using continuantMatrix_zero_zero_pair (R := R)
  | cons a rest ih =>
    have h00 : continuantMatrix ([0, 0] : List R) = 1 := continuantMatrix_zero_zero_pair
    have hsplit : continuantMatrix ([0] ++ (a :: rest).reverse.map (-·) ++ [0]) =
        continuantMatrix ([0] ++ rest.reverse.map (-·) ++ [0]) * continuantMatrix [0, -a, 0] := by
      have hL : continuantMatrix ([0] ++ (a :: rest).reverse.map (-·) ++ [0]) =
          continuantMatrix ([0] ++ rest.reverse.map (-·)) * continuantMatrix [-a, 0] := by
        simp [List.reverse_cons, List.map_append, List.append_assoc, continuantMatrix_append,
          mul_assoc]
      have hR : continuantMatrix ([0] ++ rest.reverse.map (-·) ++ [0]) *
            continuantMatrix [0, -a, 0] =
          continuantMatrix ([0] ++ rest.reverse.map (-·)) *
            (continuantMatrix [0, 0] * continuantMatrix [-a, 0]) := by
        rw [continuantMatrix_append ([0] ++ rest.reverse.map (-·)) [0], mul_assoc]; congr 1
        rw [show ([0, -a, 0] : List R) = [0] ++ [-a, 0] from rfl, continuantMatrix_append,
          ← mul_assoc, ← continuantMatrix_append]; rfl
      rw [hL, hR, h00, one_mul]
    rw [continuantMatrix_cons, hsplit, mul_assoc, ← mul_assoc (continuantMatrix rest), ih,
      one_mul, simpStepMatrix_mul_invBlock]

/-- Branch-free conjugation formula:
`pcfMatrixE pre per = M(pre) * M(per) * M([0] ++ pre.reverse.map (-·) ++ [0])`. -/
theorem pcfMatrixE_eq_conj (pre per : List R) :
    pcfMatrixE pre per = continuantMatrix pre * continuantMatrix per *
      continuantMatrix ([0] ++ pre.reverse.map (-·) ++ [0]) := by
  by_cases hpre : pre = []
  · subst hpre; simp [pcfMatrixE_def, continuantMatrix_zero_zero_pair (R := R)]
  · simp [pcfMatrixE_def, hpre, List.append_assoc, mul_assoc]

/-- Intertwining identity `pcfMatrixE pre per * M(pre) = M(pre) * M(per)`. -/
theorem pcfMatrixE_mul_continuantMatrix (pre per : List R) :
    pcfMatrixE pre per * continuantMatrix pre = continuantMatrix pre * continuantMatrix per := by
  have hcomm :
      continuantMatrix ([0] ++ pre.reverse.map (-·) ++ [0]) * continuantMatrix pre = 1 := by
    have ht : (continuantMatrix ([0] ++ pre.reverse.map (-·) ++ [0]) *
        continuantMatrix pre).transpose = 1 := by
      rw [Matrix.transpose_mul, transpose_continuantMatrix, transpose_continuantMatrix]
      simpa [List.reverse_append, List.map_reverse, List.append_assoc] using
        continuantMatrix_mul_invBlock pre.reverse
    simpa using congrArg Matrix.transpose ht
  rw [pcfMatrixE_eq_conj, mul_assoc, hcomm, mul_one]

/-- Determinant formula `det (pcfMatrixE pre per) = (-1) ^ per.length`. -/
@[simp] theorem det_pcfMatrixE (pre per : List R) :
    (pcfMatrixE pre per).det = (-1) ^ per.length := by
  have hinv : (continuantMatrix pre).det *
      (continuantMatrix ([0] ++ pre.reverse.map (-·) ++ [0])).det = 1 := by
    rw [← Matrix.det_mul, continuantMatrix_mul_invBlock, Matrix.det_one]
  rw [pcfMatrixE_eq_conj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hinv, one_mul,
    det_continuantMatrix]

/-- Ring homomorphisms commute entrywise with `pcfMatrixE`. -/
theorem map_pcfMatrixE {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (pre per : List R) :
    (pcfMatrixE pre per).map f = pcfMatrixE (pre.map f) (per.map f) := by
  rw [pcfMatrixE_eq_conj, pcfMatrixE_eq_conj, matrix_map_mul, matrix_map_mul,
    map_continuantMatrix, map_continuantMatrix, map_continuantMatrix]
  congr 1; simp [List.map_reverse, List.map_map, Function.comp_def]

private lemma range_map_periodicSeq_eq {α : Type*} (pre per : List α) (hper : per ≠ [])
    {m : ℕ} (hm : pre.length ≤ m) :
    (List.range m).map (periodicSeq pre per hper) =
      pre ++ (List.range (m - pre.length)).map
        (fun j ↦ per[j % per.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hper))) := by
  apply List.ext_getElem
  · simp [hm]
  · intro i hi1 _; rw [List.getElem_map, List.getElem_range]
    by_cases hlt : i < pre.length
    · rw [periodicSeq_of_lt _ _ _ hlt, List.getElem_append_left hlt]
    · have hle := not_lt.mp hlt
      rw [periodicSeq_of_le _ _ _ hle, List.getElem_append_right hle, List.getElem_map,
        List.getElem_range]

private lemma range_map_mod_add_length {α : Type*} (per : List α) (hper : per ≠ []) (k : ℕ) :
    (List.range (k + per.length)).map
        (fun j ↦ per[j % per.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hper))) =
      per ++ (List.range k).map
        (fun j ↦ per[j % per.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hper))) := by
  apply List.ext_getElem
  · simp [Nat.add_comm]
  · intro i _ _; rw [List.getElem_map, List.getElem_range]
    by_cases hlt : i < per.length
    · rw [List.getElem_append_left hlt]; simp [Nat.mod_eq_of_lt hlt]
    · have hle := not_lt.mp hlt
      rw [List.getElem_append_right hle, List.getElem_map, List.getElem_range]
      congr 1; rw [show i = (i - per.length) + per.length by omega, Nat.add_mod_right,
        Nat.add_sub_cancel]

/-- One-period shift recurrence for `cfMatrix` on a periodic sequence (`pre.length ≤ n + 1`). -/
theorem cfMatrix_periodic_add_length (pre per : List R) (hper : per ≠ [])
    {n : ℕ} (hn : pre.length ≤ n + 1) :
    cfMatrix (periodicSeq pre per hper) (n + per.length) =
      pcfMatrixE pre per * cfMatrix (periodicSeq pre per hper) n := by
  rw [cfMatrix_def, cfMatrix_def, range_map_periodicSeq_eq pre per hper (by omega),
    range_map_periodicSeq_eq pre per hper hn,
    show n + per.length + 1 - pre.length = (n + 1 - pre.length) + per.length by omega,
    range_map_mod_add_length per hper (n + 1 - pre.length), continuantMatrix_append,
    continuantMatrix_append, continuantMatrix_append, ← mul_assoc,
    ← pcfMatrixE_mul_continuantMatrix pre per, mul_assoc]

/-- Multi-period shift recurrence for `cfMatrix` on a periodic sequence (`pre.length ≤ n + 1`). -/
theorem cfMatrix_periodic_add_mul (pre per : List R) (hper : per ≠ [])
    {n : ℕ} (hn : pre.length ≤ n + 1) (k : ℕ) :
    cfMatrix (periodicSeq pre per hper) (n + k * per.length) =
      pcfMatrixE pre per ^ k * cfMatrix (periodicSeq pre per hper) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, cfMatrix_periodic_add_length pre per hper (by omega),
      ih, pow_succ', mul_assoc]

/-- Residue decomposition of `cfMatrix` on a periodic sequence (`r < per.length`). -/
theorem cfMatrix_periodic_eq_pow_mul (pre per : List R) (hper : per ≠ [])
    (k : ℕ) {r : ℕ} (hr : r < per.length) :
    cfMatrix (periodicSeq pre per hper) (pre.length + k * per.length + r) =
      pcfMatrixE pre per ^ k * continuantMatrix (pre ++ per.take (r + 1)) := by
  have hbase : cfMatrix (periodicSeq pre per hper) (pre.length + r) =
      continuantMatrix (pre ++ per.take (r + 1)) := by
    rw [cfMatrix_def, range_map_periodicSeq_eq pre per hper (by omega),
      show pre.length + r + 1 - pre.length = r + 1 by omega]
    congr 2; apply List.ext_getElem
    · simp [Nat.min_eq_left (show r + 1 ≤ per.length by omega)]
    · intro i hi1 _; have hir : i < r + 1 := by simpa using hi1
      simp [Nat.mod_eq_of_lt (show i < per.length by omega)]
  rw [show pre.length + k * per.length + r = (pre.length + r) + k * per.length by omega,
    cfMatrix_periodic_add_mul pre per hper (by omega) k, hbase]

/-- Membership of `(pre, per)` in the PCF variety `V(√d)` over `R`:
`per ≠ []`, `E 1 1 - E 0 0 = 0`, and `E 0 1 = d * E 1 0`. -/
def InPCFVariety (d : R) (pre per : List R) : Prop :=
  per ≠ [] ∧
    pcfMatrixE pre per 1 1 - pcfMatrixE pre per 0 0 = 0 ∧
    pcfMatrixE pre per 0 1 = d * pcfMatrixE pre per 1 0

theorem inPCFVariety_def (d : R) (pre per : List R) :
    InPCFVariety d pre per ↔
      per ≠ [] ∧
        pcfMatrixE pre per 1 1 - pcfMatrixE pre per 0 0 = 0 ∧
        pcfMatrixE pre per 0 1 = d * pcfMatrixE pre per 1 0 := Iff.rfl

/-- Non-degenerate point on the PCF variety `V(√d)`, inheriting `per ≠ []` from
`InPCFVariety`. -/
def InPCFVarietyNonDeg (d : R) (pre per : List R) : Prop :=
  InPCFVariety d pre per ∧ ∀ a ∈ per, a ≠ 0

theorem inPCFVarietyNonDeg_def (d : R) (pre per : List R) :
    InPCFVarietyNonDeg d pre per ↔ InPCFVariety d pre per ∧ ∀ a ∈ per, a ≠ 0 := Iff.rfl

/-- Sign-convention witness on `√2 = [1, \overline{2}]`: `E([1], [2])` satisfies
`E 0 1 = 2 * E 1 0` and fails `E 0 1 = -2 * E 1 0`. -/
theorem not_neg_pcfVariety_sqrt_two :
    pcfMatrixE ([1] : List ℤ) [2] 0 1 = 2 * pcfMatrixE ([1] : List ℤ) [2] 1 0 ∧
      pcfMatrixE ([1] : List ℤ) [2] 0 1 ≠ -2 * pcfMatrixE ([1] : List ℤ) [2] 1 0 := by
  have hE : pcfMatrixE ([1] : List ℤ) [2] 0 1 = 2 ∧ pcfMatrixE ([1] : List ℤ) [2] 1 0 = 1 := by
    simp only [pcfMatrixE_def, List.cons_ne_nil, ↓reduceIte, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.map_cons, List.map_nil, List.cons_append, continuantMatrix_cons,
      Matrix.mul_apply, Fin.sum_univ_two, simpStepMatrix_zero_zero, simpStepMatrix_zero_one,
      simpStepMatrix_one_zero, simpStepMatrix_one_one, continuantMatrix_nil]; norm_num
  omega

example :
    (∀ (d : ℤ) (pre : List ℤ), ¬ InPCFVariety d pre [] ∧ ¬ InPCFVarietyNonDeg d pre []) ∧
      InPCFVarietyNonDeg (2 : ℤ) [1] [2] := by
  refine ⟨fun _ _ ↦ ⟨fun h ↦ h.1 rfl, fun h ↦ h.1.1 rfl⟩, ⟨⟨List.cons_ne_nil 2 [], ?_⟩, ?_⟩⟩
  · simp only [pcfMatrixE_def, List.cons_ne_nil, ↓reduceIte, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.map_cons, List.map_nil, List.cons_append, continuantMatrix_cons,
      Matrix.mul_apply, Fin.sum_univ_two, simpStepMatrix_zero_zero, simpStepMatrix_zero_one,
      simpStepMatrix_one_zero, simpStepMatrix_one_one, continuantMatrix_nil]
    norm_num
  · simp

private lemma pcfMatrixE_one_entries (y₁ : R) (per : List R) :
    let M := continuantMatrix per
    pcfMatrixE [y₁] per = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => y₁ * M 0 1 + M 1 1
      | 0, 1 => y₁ * M 0 0 + M 1 0 - y₁ ^ 2 * M 0 1 - y₁ * M 1 1
      | 1, 0 => M 0 1 | 1, 1 => M 0 0 - y₁ * M 0 1 := by
  dsimp only
  have hinv : continuantMatrix ([0, -y₁, 0] : List R) = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -y₁ := by
    ext i j; rw [continuantMatrix_cons, continuantMatrix_cons, continuantMatrix_singleton]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
  rw [pcfMatrixE_eq_conj, continuantMatrix_singleton,
    show ([0] ++ [y₁].reverse.map (-·) ++ [0] : List R) = [0, -y₁, 0] by simp, hinv]
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit formula for the `(1, 1)`-type PCF transfer matrix `E([y₁], [x₁])`. -/
theorem pcfMatrixE_one_one (y₁ x₁ : R) :
    pcfMatrixE [y₁] [x₁] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => y₁ | 0, 1 => x₁ * y₁ + 1 - y₁ ^ 2 | 1, 0 => 1 | 1, 1 => x₁ - y₁ := by
  rw [pcfMatrixE_one_entries]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- Coordinate equations characterizing `InPCFVariety d [y₁] [x₁]`. -/
theorem inPCFVariety_one_one_iff (d y₁ x₁ : R) :
    InPCFVariety d [y₁] [x₁] ↔ x₁ - 2 * y₁ = 0 ∧ x₁ * y₁ + 1 - y₁ ^ 2 = d := by
  rw [inPCFVariety_def, pcfMatrixE_one_one]; simp only [Matrix.of_apply, mul_one]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨List.cons_ne_nil _ _, by linear_combination h1, by linear_combination h2⟩

/-- Explicit formula for the `(1, 2)`-type PCF transfer matrix `E([y₁], [x₁, x₂])`. -/
theorem pcfMatrixE_one_two (y₁ x₁ x₂ : R) :
    pcfMatrixE [y₁] [x₁, x₂] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => y₁ * x₁ + 1 | 0, 1 => y₁ * x₁ * x₂ + x₂ - y₁ ^ 2 * x₁
      | 1, 0 => x₁ | 1, 1 => x₁ * x₂ - y₁ * x₁ + 1 := by
  rw [pcfMatrixE_one_entries]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Coordinate equations characterizing `InPCFVariety d [y₁] [x₁, x₂]`. -/
theorem inPCFVariety_one_two_iff (d y₁ x₁ x₂ : R) :
    InPCFVariety d [y₁] [x₁, x₂] ↔
      x₁ * x₂ - 2 * y₁ * x₁ = 0 ∧ y₁ * x₁ * x₂ + x₂ - y₁ ^ 2 * x₁ = d * x₁ := by
  rw [inPCFVariety_def, pcfMatrixE_one_two]; simp only [Matrix.of_apply]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨List.cons_ne_nil _ _, by linear_combination h1, by linear_combination h2⟩

/-- Explicit formula for the `(0, 3)`-type PCF transfer matrix `E([], [x₁, x₂, x₃])`. -/
theorem pcfMatrixE_zero_three (x₁ x₂ x₃ : R) :
    pcfMatrixE [] [x₁, x₂, x₃] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => x₁ * x₂ * x₃ + x₁ + x₃ | 0, 1 => x₁ * x₂ + 1
      | 1, 0 => x₂ * x₃ + 1 | 1, 1 => x₂ := by
  rw [pcfMatrixE_def]; simp only [↓reduceIte]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Coordinate equations characterizing `InPCFVariety d [] [x₁, x₂, x₃]`. -/
theorem inPCFVariety_zero_three_iff (d x₁ x₂ x₃ : R) :
    InPCFVariety d [] [x₁, x₂, x₃] ↔
      x₂ - x₁ * x₂ * x₃ - x₁ - x₃ = 0 ∧ x₁ * x₂ + 1 = d * (x₂ * x₃ + 1) := by
  rw [inPCFVariety_def, pcfMatrixE_zero_three]; simp only [Matrix.of_apply]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨List.cons_ne_nil _ _, by linear_combination h1, by linear_combination h2⟩

/-- Explicit formula for the `(1, 3)`-type PCF transfer matrix `E([y₁], [x₁, x₂, x₃])`. -/
theorem pcfMatrixE_one_three (y₁ x₁ x₂ x₃ : R) :
    pcfMatrixE [y₁] [x₁, x₂, x₃] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => y₁ * x₂ * x₁ + (x₂ + y₁)
      | 0, 1 => ((y₁ * x₃ - y₁ ^ 2) * x₂ + y₁) * x₁ + (x₃ - y₁) * x₂ + y₁ * x₃ - y₁ ^ 2 + 1
      | 1, 0 => x₂ * x₁ + 1 | 1, 1 => ((x₃ - y₁) * x₂ + 1) * x₁ + x₃ - y₁ := by
  have hM : continuantMatrix [x₁, x₂, x₃] = pcfMatrixE [] [x₁, x₂, x₃] := by simp [pcfMatrixE_def]
  rw [pcfMatrixE_one_entries, hM, pcfMatrixE_zero_three]; ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Coordinate equations characterizing `InPCFVariety d [y₁] [x₁, x₂, x₃]`. -/
theorem inPCFVariety_one_three_iff (d y₁ x₁ x₂ x₃ : R) :
    InPCFVariety d [y₁] [x₁, x₂, x₃] ↔
      2 * y₁ * x₂ * x₁ + 2 * y₁ - x₃ * x₂ * x₁ + x₂ - x₁ - x₃ = 0 ∧
        d * (x₂ * x₁ + 1) =
          y₁ * (x₃ * x₂ * x₁ + x₁ + x₃ - x₂) - y₁ ^ 2 * (x₂ * x₁ + 1) + x₃ * x₂ + 1 := by
  rw [inPCFVariety_def, pcfMatrixE_one_three]; simp only [Matrix.of_apply]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨by linear_combination -h1, by linear_combination -h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨List.cons_ne_nil _ _, by linear_combination -h1, by linear_combination -h2⟩

end PCFMatrixAndVariety

/-! ### Necessary Condition and Eigen-Diagonalization Convergence Theorems -/

section ConvergenceTheorems

/-- For every positive non-square integer `m`, `Real.sqrt m` is irrational. -/
theorem irrational_sqrt_int {m : ℤ} (hm : 0 < m) (hsq : ¬ IsSquare m) :
    Irrational (Real.sqrt (m : ℝ)) := by
  have hnat_sq : ¬ IsSquare m.toNat := by
    rintro ⟨k, hk⟩; refine hsq ⟨(k : ℤ), ?_⟩
    rw [← Int.toNat_of_nonneg hm.le, hk]; push_cast; rfl
  rw [show (m : ℝ) = ((m.toNat : ℕ) : ℝ) by exact_mod_cast (Int.toNat_of_nonneg hm.le).symm]
  exact irrational_sqrt_natCast_iff.mpr hnat_sq

private lemma int_linear_eq_zero_of_irrational {x : ℝ} (hx : Irrational x) {a b : ℤ}
    (h : (a : ℝ) * x = (b : ℝ)) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra ha0; have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha0
    exact hx ⟨(b : ℚ) / (a : ℚ), by push_cast; rw [div_eq_iff haR, mul_comm, h]⟩
  subst ha; simp only [Int.cast_zero, zero_mul] at h; exact ⟨rfl, Int.cast_eq_zero.mp h.symm⟩

private lemma map_pcfMatrixE_intCast_real (pre per : List ℤ) :
    pcfMatrixE (pre.map (Int.cast : ℤ → ℝ)) (per.map (Int.cast : ℤ → ℝ)) =
      (pcfMatrixE pre per).map (Int.cast : ℤ → ℝ) := by
  simpa [eq_intCast] using (map_pcfMatrixE (Int.castRingHom ℝ) pre per).symm

private lemma map_continuantMatrix_intCast_real (l : List ℤ) :
    continuantMatrix (l.map (Int.cast : ℤ → ℝ)) = (continuantMatrix l).map (Int.cast : ℤ → ℝ) := by
  simpa [eq_intCast] using (map_continuantMatrix (Int.castRingHom ℝ) l).symm

/-- **Necessary condition for PICF convergence to `±√m`**: if `[pre, \overline{per}]` converges to
`√m` or `-√m` for positive non-square `m`, then `InPCFVariety m pre per`. -/
theorem inPCFVariety_of_picfConvergesTo_sqrt {m : ℤ} (hm : 0 < m) (hsq : ¬ IsSquare m)
    {pre per : List ℤ} (hper : per ≠ [])
    (hconv : PICFConvergesTo pre per hper (Real.sqrt (m : ℝ)) ∨
      PICFConvergesTo pre per hper (-Real.sqrt (m : ℝ))) : InPCFVariety m pre per := by
  have hirr_pos := irrational_sqrt_int hm hsq
  obtain ⟨x, hx_sq, hx_irr, hx_conv⟩ :
      ∃ x : ℝ, x ^ 2 = (m : ℝ) ∧ Irrational x ∧ PICFConvergesTo pre per hper x := by
    rcases hconv with h1 | h2
    · exact ⟨Real.sqrt (m : ℝ), Real.sq_sqrt (by positivity), hirr_pos, h1⟩
    · exact ⟨-Real.sqrt (m : ℝ), by rw [neg_sq, Real.sq_sqrt (by positivity)], hirr_pos.neg, h2⟩
  set s : ℕ → ℝ :=
    periodicSeq (pre.map (Int.cast : ℤ → ℝ)) (per.map (Int.cast : ℤ → ℝ)) (by simpa using hper)
  set r : ℕ → ℝ := fun n ↦ cfConvNum s n / cfConvDen s n
  set E : Matrix (Fin 2) (Fin 2) ℤ := pcfMatrixE pre per; set L : ℕ := per.length
  have htend : Tendsto r atTop (𝓝 x) := hx_conv.2
  have hLHS : Tendsto (fun n ↦ (E 0 0 : ℝ) * r n + (E 0 1 : ℝ)) atTop
      (𝓝 ((E 0 0 : ℝ) * x + (E 0 1 : ℝ))) :=
    (htend.const_mul (E 0 0 : ℝ)).add_const (E 0 1 : ℝ)
  have hRHS : Tendsto (fun n ↦ r (n + L) * ((E 1 0 : ℝ) * r n + (E 1 1 : ℝ))) atTop
      (𝓝 (x * ((E 1 0 : ℝ) * x + (E 1 1 : ℝ)))) :=
    (htend.comp (tendsto_add_atTop_nat L)).mul ((htend.const_mul (E 1 0 : ℝ)).add_const (E 1 1 : ℝ))
  have hev_eq : (fun n ↦ (E 0 0 : ℝ) * r n + (E 0 1 : ℝ)) =ᶠ[atTop]
      fun n ↦ r (n + L) * ((E 1 0 : ℝ) * r n + (E 1 1 : ℝ)) := by
    filter_upwards [eventually_ge_atTop pre.length, hx_conv.1,
      (tendsto_add_atTop_nat L).eventually hx_conv.1] with n hn hqn hqnL
    have hmat := cfMatrix_periodic_add_length (pre.map (Int.cast : ℤ → ℝ))
      (per.map (Int.cast : ℤ → ℝ)) (by simpa using hper) (n := n) (by simp; omega)
    rw [List.length_map, map_pcfMatrixE_intCast_real] at hmat
    have hnum : cfConvNum s (n + L) =
        (E 0 0 : ℝ) * cfConvNum s n + (E 0 1 : ℝ) * cfConvDen s n := by
      have h00 := congrArg (fun M ↦ M 0 0) hmat
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at h00
      simpa [cfConvNum_def, cfConvDen_def, s, L, E] using h00
    have hden : cfConvDen s (n + L) =
        (E 1 0 : ℝ) * cfConvNum s n + (E 1 1 : ℝ) * cfConvDen s n := by
      have h10 := congrArg (fun M ↦ M 1 0) hmat
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at h10
      simpa [cfConvNum_def, cfConvDen_def, s, L, E] using h10
    dsimp only [r]
    rw [show (E 0 0 : ℝ) * (cfConvNum s n / cfConvDen s n) + (E 0 1 : ℝ) =
        cfConvNum s (n + L) / cfConvDen s n from by
        rw [hnum, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hqn],
      show (E 1 0 : ℝ) * (cfConvNum s n / cfConvDen s n) + (E 1 1 : ℝ) =
        cfConvDen s (n + L) / cfConvDen s n from by
        rw [hden, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hqn],
      div_mul_div_cancel₀ hqnL]
  have hlim := tendsto_nhds_unique (hLHS.congr' hev_eq) hRHS
  obtain ⟨hdiag, hoff⟩ := int_linear_eq_zero_of_irrational hx_irr (show
    ((E 1 1 - E 0 0 : ℤ) : ℝ) * x = ((E 0 1 - m * E 1 0 : ℤ) : ℝ) by
      push_cast; linear_combination -hlim - (E 1 0 : ℝ) * hx_sq)
  exact ⟨hper, hdiag, sub_eq_zero.mp hoff⟩

private lemma pcfMatrixE_pow_formula {E : Matrix (Fin 2) (Fin 2) ℝ} {u v α : ℝ} (hα : α ≠ 0)
    (h00 : E 0 0 = u) (h01 : E 0 1 = α ^ 2 * v) (h10 : E 1 0 = v) (h11 : E 1 1 = u) :
    ∀ k : ℕ, let l1 := u + α * v; let l2 := u - α * v
      E ^ k = Matrix.of fun i j ↦ match i, j with
        | 0, 0 => (l1 ^ k + l2 ^ k) / 2 | 0, 1 => α * (l1 ^ k - l2 ^ k) / 2
        | 1, 0 => (l1 ^ k - l2 ^ k) / (2 * α) | 1, 1 => (l1 ^ k + l2 ^ k) / 2 := by
  intro k; induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]; ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11]
        field_simp [hα]; ring

private lemma eventually_of_forall_residue {N L : ℕ} (hL : 0 < L) {P : ℕ → Prop}
    (hres : ∀ r : Fin L, ∃ K : ℕ, ∀ k ≥ K, P (N + k * L + r.val)) : ∃ M : ℕ, ∀ n ≥ M, P n := by
  choose K hK using hres; refine ⟨N + Finset.univ.sup K * L, fun n hn ↦ ?_⟩
  set k : ℕ := (n - N) / L; set r : Fin L := ⟨(n - N) % L, Nat.mod_lt _ hL⟩
  have hn_eq : N + k * L + r.val = n := by
    have hdm := Nat.div_add_mod (n - N) L; have hm : k * L + r.val = n - N := by
      dsimp only [k, r]; linarith
    omega
  rw [← hn_eq]; exact hK r k ((Finset.le_sup (Finset.mem_univ r)).trans
    ((Nat.le_div_iff_mul_le hL).mpr (by omega)))

/-- **General matrix convergence theorem for PCF varieties**: if `(pre, per)` lies on
`InPCFVariety (β ^ 2) pre per` with `β ≠ 0`, nonzero `E 0 0` and `E 1 0`, and nonvanishing
eigen-projections on every residue `r : Fin per.length`, then `[pre, \overline{per}]` converges
to `target = ±β` with `0 < E 0 0 * E 1 0 * target`. -/
theorem pcfConvergesTo_of_inPCFVariety {pre per : List ℝ} (hper : per ≠ [])
    {β : ℝ} (hβ : β ≠ 0) (hV : InPCFVariety (β ^ 2) pre per)
    (hu : pcfMatrixE pre per 0 0 ≠ 0) (hv : pcfMatrixE pre per 1 0 ≠ 0)
    (hres : ∀ r : Fin per.length,
      let M := continuantMatrix (pre ++ per.take (r.val + 1))
      M 0 0 + (if 0 < pcfMatrixE pre per 0 0 * pcfMatrixE pre per 1 0 * β then β else -β) *
        M 1 0 ≠ 0) :
    PCFConvergesTo pre per hper
      (if 0 < pcfMatrixE pre per 0 0 * pcfMatrixE pre per 1 0 * β then β else -β) := by
  set E := pcfMatrixE pre per; set u : ℝ := E 0 0; set v : ℝ := E 1 0
  set α : ℝ := if 0 < u * v * β then β else -β
  have hα_ne : α ≠ 0 := by dsimp only [α]; split_ifs <;> [exact hβ; exact neg_ne_zero.mpr hβ]
  have hα_sq : α ^ 2 = β ^ 2 := by dsimp only [α]; split_ifs <;> simp
  have huvα : 0 < u * v * α := by
    dsimp only [α]; split_ifs with hpos
    · exact hpos
    · linarith [lt_of_le_of_ne (not_lt.mp hpos) (mul_ne_zero (mul_ne_zero hu hv) hβ)]
  set l1 : ℝ := u + α * v; set l2 : ℝ := u - α * v
  have hl1_sq : l2 ^ 2 < l1 ^ 2 := by dsimp only [l1, l2]; nlinarith
  have hl1_ne : l1 ≠ 0 := fun h0 ↦ by rw [h0] at hl1_sq; nlinarith [sq_nonneg l2]
  set ρ : ℝ := l2 / l1
  have hρ_tend : Tendsto (fun k : ℕ ↦ ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one <| by
      rw [abs_div, div_lt_one (abs_pos.mpr hl1_ne)]; exact sq_lt_sq.mp hl1_sq
  set s : ℕ → ℝ := periodicSeq pre per hper; set L : ℕ := per.length
  have hL_pos : 0 < L := List.length_pos_of_ne_nil hper
  have hpow := pcfMatrixE_pow_formula (E := E) hα_ne rfl (by rw [hα_sq]; exact hV.2.2) rfl
    (sub_eq_zero.mp hV.2.1)
  have hres_formula : ∀ (r : Fin L) (k : ℕ),
      let M := continuantMatrix (pre ++ per.take (r.val + 1))
      cfConvNum s (pre.length + k * L + r.val) =
          l1 ^ k / 2 * ((M 0 0 + α * M 1 0) + (M 0 0 - α * M 1 0) * ρ ^ k) ∧
        cfConvDen s (pre.length + k * L + r.val) =
          l1 ^ k / (2 * α) * ((M 0 0 + α * M 1 0) - (M 0 0 - α * M 1 0) * ρ ^ k) := by
    intro r k; dsimp only; have hmat := cfMatrix_periodic_eq_pow_mul pre per hper k r.isLt
    have h00 := congrArg (fun A ↦ A 0 0) hmat; have h10 := congrArg (fun A ↦ A 1 0) hmat
    rw [hpow k] at h00 h10
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply] at h00 h10
    have hl2_eq : l2 ^ k = l1 ^ k * ρ ^ k := by
      rw [← mul_pow, show l1 * ρ = l2 by dsimp only [ρ]; field_simp [hl1_ne]]
    exact ⟨by rw [cfConvNum_def, h00, hl2_eq]; ring,
      by rw [cfConvDen_def, h10, hl2_eq]; field_simp [hα_ne]; ring⟩
  rw [pcfConvergesTo_def, contFractConvergesTo_def]; constructor
  · rw [eventually_atTop]; refine eventually_of_forall_residue (N := pre.length) hL_pos fun r ↦ ?_
    set M := continuantMatrix (pre ++ per.take (r.val + 1))
    set C := M 0 0 + α * M 1 0; set D := M 0 0 - α * M 1 0
    have htC : Tendsto (fun k : ℕ ↦ C - D * ρ ^ k) atTop (𝓝 C) := by
      simpa using tendsto_const_nhds.sub (hρ_tend.const_mul D)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (htC.eventually_ne (hres r))
    refine ⟨K, fun k hk ↦ ?_⟩; rw [(hres_formula r k).2]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero k hl1_ne) (mul_ne_zero two_ne_zero hα_ne)) (hK k hk)
  · rw [Metric.tendsto_atTop]; intro ε hε
    refine eventually_of_forall_residue (N := pre.length) hL_pos fun r ↦ ?_
    set M := continuantMatrix (pre ++ per.take (r.val + 1))
    set C := M 0 0 + α * M 1 0; set D := M 0 0 - α * M 1 0; have hC : C ≠ 0 := hres r
    have ht1 : Tendsto (fun k : ℕ ↦ C + D * ρ ^ k) atTop (𝓝 C) := by
      simpa using tendsto_const_nhds.add (hρ_tend.const_mul D)
    have ht2 : Tendsto (fun k : ℕ ↦ C - D * ρ ^ k) atTop (𝓝 C) := by
      simpa using tendsto_const_nhds.sub (hρ_tend.const_mul D)
    have ht : Tendsto (fun k : ℕ ↦ α * ((C + D * ρ ^ k) / (C - D * ρ ^ k))) atTop (𝓝 α) := by
      simpa [div_self hC] using (ht1.div ht2 hC).const_mul α
    have ht' : Tendsto (fun k : ℕ ↦ cfConvNum s (pre.length + k * L + r.val) /
        cfConvDen s (pre.length + k * L + r.val)) atTop (𝓝 α) := by
      refine ht.congr' ?_; filter_upwards [ht2.eventually_ne hC] with k hk
      obtain ⟨hnum, hden⟩ := hres_formula r k; rw [hnum, hden]
      change α * ((C + D * ρ ^ k) / (C - D * ρ ^ k)) =
          (l1 ^ k / 2 * (C + D * ρ ^ k)) / (l1 ^ k / (2 * α) * (C - D * ρ ^ k))
      have hl1k : l1 ^ k ≠ 0 := pow_ne_zero k hl1_ne
      have hk' : C - D * ρ ^ k ≠ 0 := hk; field_simp [hl1k, hα_ne, hk']
    exact Metric.tendsto_atTop.mp ht' ε hε

/-- **Integer specialization of PCF convergence**: if `(pre, per)` lies on `InPCFVariety m pre per`
for positive non-square `m` with nonzero `E 0 0` and `E 1 0`, then `[pre, \overline{per}]` converges
to `sign(E 0 0 * E 1 0) * √m`. -/
theorem picfConvergesTo_sqrt_of_inPCFVariety {m : ℤ} (hm : 0 < m) (hsq : ¬ IsSquare m)
    {pre per : List ℤ} (hper : per ≠ []) (hV : InPCFVariety m pre per)
    (hu : pcfMatrixE pre per 0 0 ≠ 0) (hv : pcfMatrixE pre per 1 0 ≠ 0) :
    PICFConvergesTo pre per hper
      ((Int.sign (pcfMatrixE pre per 0 0 * pcfMatrixE pre per 1 0) : ℝ) * Real.sqrt (m : ℝ)) := by
  have hirr := irrational_sqrt_int hm hsq
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  set preR : List ℝ := pre.map (Int.cast : ℤ → ℝ); set perR : List ℝ := per.map (Int.cast : ℤ → ℝ)
  have hperR : perR ≠ [] := by simpa [perR] using hper
  have hEmap := map_pcfMatrixE_intCast_real pre per
  have hVR : InPCFVariety (Real.sqrt (m : ℝ) ^ 2) preR perR := by
    rw [inPCFVariety_def, hEmap, Real.sq_sqrt (by exact_mod_cast hm.le)]
    exact ⟨hperR, by simp only [Matrix.map_apply]; exact_mod_cast hV.2.1,
      by simp only [Matrix.map_apply]; exact_mod_cast hV.2.2⟩
  have huR : pcfMatrixE preR perR 0 0 ≠ 0 := by
    rw [hEmap, Matrix.map_apply]; exact Int.cast_ne_zero.mpr hu
  have hvR : pcfMatrixE preR perR 1 0 ≠ 0 := by
    rw [hEmap, Matrix.map_apply]; exact Int.cast_ne_zero.mpr hv
  have htarget_eq :
      (if 0 < pcfMatrixE preR perR 0 0 * pcfMatrixE preR perR 1 0 * Real.sqrt (m : ℝ)
          then Real.sqrt (m : ℝ) else -Real.sqrt (m : ℝ)) =
        (Int.sign (pcfMatrixE pre per 0 0 * pcfMatrixE pre per 1 0) : ℝ) * Real.sqrt (m : ℝ) := by
    have hmul_eq : pcfMatrixE preR perR 0 0 * pcfMatrixE preR perR 1 0 =
        ((pcfMatrixE pre per 0 0 * pcfMatrixE pre per 1 0 : ℤ) : ℝ) := by
      rw [hEmap, Matrix.map_apply, Matrix.map_apply]; push_cast; rfl
    rw [hmul_eq]; rcases lt_or_gt_of_ne (mul_ne_zero hu hv) with hneg | hpos
    · have hRneg : ((pcfMatrixE pre per 0 0 * pcfMatrixE pre per 1 0 : ℤ) : ℝ) *
          Real.sqrt (m : ℝ) < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hsqrt_pos
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hRneg.le),
        Int.sign_eq_neg_one_of_neg hneg]; simp
    · have hRpos : 0 < ((pcfMatrixE pre per 0 0 * pcfMatrixE pre per 1 0 : ℤ) : ℝ) *
          Real.sqrt (m : ℝ) := mul_pos (by exact_mod_cast hpos) hsqrt_pos
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hRpos h, Int.sign_eq_one_of_pos hpos]; simp
  have hres : ∀ r : Fin perR.length,
      let M := continuantMatrix (preR ++ perR.take (r.val + 1))
      M 0 0 + (if 0 < pcfMatrixE preR perR 0 0 * pcfMatrixE preR perR 1 0 * Real.sqrt (m : ℝ)
          then Real.sqrt (m : ℝ) else -Real.sqrt (m : ℝ)) * M 1 0 ≠ 0 := by
    intro r; dsimp only; set Mℤ := continuantMatrix (pre ++ per.take (r.val + 1))
    have hMmap : continuantMatrix (preR ++ perR.take (r.val + 1)) =
        Mℤ.map (Int.cast : ℤ → ℝ) := by
      rw [← map_continuantMatrix_intCast_real]; simp [preR, perR, List.map_take]
    rw [hMmap, Matrix.map_apply, Matrix.map_apply]
    set target : ℝ := if 0 < pcfMatrixE preR perR 0 0 * pcfMatrixE preR perR 1 0 *
      Real.sqrt (m : ℝ) then Real.sqrt (m : ℝ) else -Real.sqrt (m : ℝ)
    have htarget_irr : Irrational target := by
      dsimp only [target]; split_ifs <;> [exact hirr; exact hirr.neg]
    intro hzero
    obtain ⟨h10, h00_neg⟩ := int_linear_eq_zero_of_irrational htarget_irr
      (show (Mℤ 1 0 : ℝ) * target = ((-Mℤ 0 0 : ℤ) : ℝ) by push_cast; linarith)
    have hdet0 : Mℤ.det = 0 := by rw [Matrix.det_fin_two, neg_eq_zero.mp h00_neg, h10]; ring
    have hdet1 : Mℤ.det = (-1) ^ (pre ++ per.take (r.val + 1)).length := det_continuantMatrix _
    rw [hdet0] at hdet1; exact pow_ne_zero _ (by norm_num) hdet1.symm
  rw [picfConvergesTo_def, ← htarget_eq]
  exact pcfConvergesTo_of_inPCFVariety hperR hsqrt_pos.ne' hVR huR hvR hres

/-- Positive-sign corollary: when `0 < E 0 0 * E 1 0`, the PICF converges to `+√m`. -/
theorem picfConvergesTo_sqrt_of_inPCFVariety_pos {m : ℤ} (hm : 0 < m) (hsq : ¬ IsSquare m)
    {pre per : List ℤ} (hper : per ≠ []) (hV : InPCFVariety m pre per)
    (hpos : 0 < pcfMatrixE pre per 0 0 * pcfMatrixE pre per 1 0) :
    PICFConvergesTo pre per hper (Real.sqrt (m : ℝ)) := by
  have h := picfConvergesTo_sqrt_of_inPCFVariety hm hsq hper hV
    (left_ne_zero_of_mul hpos.ne') (right_ne_zero_of_mul hpos.ne')
  rwa [Int.sign_eq_one_of_pos hpos, Int.cast_one, one_mul] at h

/-- Negative-sign corollary: when `E 0 0 * E 1 0 < 0`, the PICF converges to `-√m`. -/
theorem picfConvergesTo_neg_sqrt_of_inPCFVariety_neg {m : ℤ} (hm : 0 < m) (hsq : ¬ IsSquare m)
    {pre per : List ℤ} (hper : per ≠ []) (hV : InPCFVariety m pre per)
    (hneg : pcfMatrixE pre per 0 0 * pcfMatrixE pre per 1 0 < 0) :
    PICFConvergesTo pre per hper (-Real.sqrt (m : ℝ)) := by
  have h := picfConvergesTo_sqrt_of_inPCFVariety hm hsq hper hV
    (left_ne_zero_of_mul hneg.ne) (right_ne_zero_of_mul hneg.ne)
  rwa [Int.sign_eq_neg_one_of_neg hneg, Int.cast_neg, Int.cast_one, neg_one_mul] at h

end ConvergenceTheorems

/-! ### Regular Continued-Fraction Bridge and Uniqueness -/

section RegularCFBridge

/-- An integer partial-quotient sequence `c : ℕ → ℤ` is **regular** if `1 ≤ c n` for all `1 ≤ n`. -/
def IsRegularCFSeq (c : ℕ → ℤ) : Prop := ∀ n, 1 ≤ n → 1 ≤ c n

theorem isRegularCFSeq_def (c : ℕ → ℤ) : IsRegularCFSeq c ↔ ∀ n, 1 ≤ n → 1 ≤ c n := Iff.rfl

/-- Every regular integer continued-fraction sequence converges to its `infEvalInt` value. -/
theorem contFractConvergesTo_infEvalInt_of_isRegularCFSeq {c : ℕ → ℤ} (hc : IsRegularCFSeq c) :
    ContFractConvergesTo (fun n ↦ (c n : ℝ)) (infEvalInt (c 0) (fun k ↦ (c k).toNat)) := by
  set a : ℕ → ℕ := fun k ↦ (c k).toNat
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun i hi ↦ by have := hc i hi; dsimp only [a]; omega
  have ha_cast : ∀ i, 1 ≤ i → ((a i : ℕ) : ℤ) = c i := fun i hi ↦
    Int.toNat_of_nonneg (by linarith [hc i hi])
  have hnum_eq : ∀ n, cfConvNum (fun k ↦ (c k : ℝ)) n = (cfNumSeqInt (c 0) a n : ℝ) := fun n ↦ by
    have hℤ : cfConvNum c n = cfNumSeqInt (c 0) a n := by
      rw [cfConvNum_eq_continuant, cfNumSeqInt_eq_continuant, List.range_succ_eq_map,
        List.map_cons, List.map_map]
      congr 2; exact List.map_congr_left fun i _ ↦ (ha_cast (i + 1) (by omega)).symm
    have hmap : cfConvNum (fun k ↦ (c k : ℝ)) n = ((cfConvNum c n : ℤ) : ℝ) := by
      have h := (map_cfConvNum (Int.castRingHom ℝ) c n).symm; simpa using h
    rw [hmap, hℤ]
  have hden_eq : ∀ n, cfConvDen (fun k ↦ (c k : ℝ)) n = (cfDenSeq a n : ℝ) := fun n ↦ by
    rw [cfConvDen_eq_continuant, cfDenSeq_natCast_eq_continuant (R := ℝ)]
    congr 1; exact List.map_congr_left fun i _ ↦ by
      simpa using (congrArg (Int.cast : ℤ → ℝ) (ha_cast (i + 1) (by omega))).symm
  rw [contFractConvergesTo_def]
  refine ⟨Eventually.of_forall fun n ↦ ?_, (tendsto_finEvalInt (c 0) ha).congr fun n ↦ ?_⟩
  · rw [hden_eq n]; exact Nat.cast_ne_zero.mpr (cfDenSeq_pos fun j hj _ ↦ ha j hj).ne'
  · rw [finEvalInt_eq_div (c 0) fun j hj _ ↦ ha j hj, hnum_eq n, hden_eq n]

/-- Bridge from regular `(1, l)`-type PICF convergence to `GenContFract.infEvalInt`. -/
theorem infEvalInt_eq_of_picfConvergesTo_regular (a0 : ℤ) {per : List ℤ} (hper : per ≠ [])
    (hpos : ∀ a ∈ per, 1 ≤ a) {x : ℝ} (hconv : PICFConvergesTo [a0] per hper x) :
    infEvalInt a0
      (fun n ↦ if n = 0 then 0 else
        (per[(n - 1) % per.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hper))).toNat) =
      x := by
  set c : ℕ → ℤ := periodicSeq [a0] per hper
  have hc0 : c 0 = a0 := by simp [c, periodicSeq_def]
  have hc_reg : IsRegularCFSeq c := fun n hn ↦ by
    rw [show c n = per[(n - 1) % per.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hper)) by
      simpa [c] using periodicSeq_of_le [a0] per hper (show [a0].length ≤ n by simpa using hn)]
    exact hpos _ (List.getElem_mem _)
  have hconv_c : ContFractConvergesTo (fun n ↦ (c n : ℝ)) x := by
    rw [picfConvergesTo_def, pcfConvergesTo_def] at hconv
    have hseq : (fun n ↦ (c n : ℝ)) =
        periodicSeq ([a0].map (Int.cast : ℤ → ℝ)) (per.map (Int.cast : ℤ → ℝ))
          (by simpa using hper) :=
      funext fun n ↦ periodicSeq_map (Int.cast : ℤ → ℝ) [a0] per hper n
    rwa [hseq]
  have hconv_inf := contFractConvergesTo_infEvalInt_of_isRegularCFSeq hc_reg; rw [hc0] at hconv_inf
  set a1 : ℕ → ℕ := fun k ↦ (c k).toNat
  set a2 : ℕ → ℕ := fun n ↦ if n = 0 then 0 else
    (per[(n - 1) % per.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hper))).toNat
  have ha_eq : ∀ i, a2 (i + 1) = a1 (i + 1) := fun i ↦ by
    simp only [a1, a2, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hp := periodicSeq_of_le [a0] per hper (show [a0].length ≤ i + 1 by simp)
    simpa [c] using congrArg Int.toNat hp.symm
  have hfin_eq : finEvalInt a0 a2 = finEvalInt a0 a1 := by
    funext n; simp only [finEvalInt_def, ha_eq]
  rw [infEvalInt_def, hfin_eq, ← infEvalInt_def]; exact hconv_inf.unique hconv_c

/-- **Uniqueness of regular continued-fraction expansions**: two regular integer partial-quotient
sequences converging to the same real number `x` are equal. -/
theorem isRegularCFSeq_unique {c₁ c₂ : ℕ → ℤ} {x : ℝ}
    (h₁ : IsRegularCFSeq c₁) (h₂ : IsRegularCFSeq c₂)
    (hc₁ : ContFractConvergesTo (fun n ↦ (c₁ n : ℝ)) x)
    (hc₂ : ContFractConvergesTo (fun n ↦ (c₂ n : ℝ)) x) : c₁ = c₂ := by
  set a₁ : ℕ → ℕ := fun k ↦ (c₁ k).toNat; set a₂ : ℕ → ℕ := fun k ↦ (c₂ k).toNat
  have ha₁ : ∀ i, 1 ≤ i → 1 ≤ a₁ i := fun i hi ↦ by have := h₁ i hi; dsimp only [a₁]; omega
  have ha₂ : ∀ i, 1 ≤ i → 1 ≤ a₂ i := fun i hi ↦ by have := h₂ i hi; dsimp only [a₂]; omega
  have hsum : (c₁ 0 : ℝ) + infEvalInt 0 a₁ = (c₂ 0 : ℝ) + infEvalInt 0 a₂ := by
    rw [← infEvalInt_eq_add (c₁ 0) ha₁, ← infEvalInt_eq_add (c₂ 0) ha₂,
      (contFractConvergesTo_infEvalInt_of_isRegularCFSeq h₁).unique hc₁,
      (contFractConvergesTo_infEvalInt_of_isRegularCFSeq h₂).unique hc₂]
  have h0 : c₁ 0 = c₂ 0 := by
    have hlt1 : ((c₁ 0 - c₂ 0 : ℤ) : ℝ) < 1 := by
      push_cast; linarith [infEvalInt_zero_pos ha₁, infEvalInt_zero_lt_one ha₂]
    have hgt1 : (-1 : ℝ) < ((c₁ 0 - c₂ 0 : ℤ) : ℝ) := by
      push_cast; linarith [infEvalInt_zero_pos ha₂, infEvalInt_zero_lt_one ha₁]
    have hi1 : c₁ 0 - c₂ 0 < 1 := by exact_mod_cast hlt1
    have hi2 : -1 < c₁ 0 - c₂ 0 := by exact_mod_cast hgt1
    omega
  have htail : infEvalInt 0 a₁ = infEvalInt 0 a₂ := by rw [h0] at hsum; linarith
  funext n; cases n with | zero => exact h0 | succ k =>
    have hdig : a₁ (k + 1) = a₂ (k + 1) := by
      rw [← cfDigit_infEvalInt_zero ha₁ (by omega), htail, cfDigit_infEvalInt_zero ha₂ (by omega)]
    rw [← Int.toNat_of_nonneg (show 0 ≤ c₁ (k + 1) by linarith [h₁ (k + 1) (by omega)]),
      ← Int.toNat_of_nonneg (show 0 ≤ c₂ (k + 1) by linarith [h₂ (k + 1) (by omega)])]
    exact congrArg (Nat.cast : ℕ → ℤ) hdig

end RegularCFBridge

end Papers.arxiv_2208_08347
