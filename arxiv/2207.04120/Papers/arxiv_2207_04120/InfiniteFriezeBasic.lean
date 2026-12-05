module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Maldonado, "Frieze matrices and
   infinite frieze patterns with coefficients", arXiv:2207.04120 (v1),
   https://arxiv.org/abs/2207.04120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04120.Defs
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Basic Theory of Infinite Frieze Patterns with Coefficients, Cones, and `0`-Friezes

This module develops the foundational API for infinite frieze patterns with coefficients, their
south-east and south-west diagonals, entry cones, symmetric cone frieze matrices `M^+(k, n)` and
`M^-(k, n)`, and `0`-frieze patterns satisfying the zero-diamond rule, built on the core carriers in
`Papers.arxiv_2207_04120.Defs` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_04120.InfiniteFrieze`: entry accessors and congruence (`entry_congr`,
  `ext_entry`, `eq_zero_iff`, `diag_zero`, `ne_zero_of_lt`, `diamond`), initial rows `coeffX` and
  `coeffY`, uniqueness `ext_coeff`, Ptolemy relation `ptolemy`, and periodicity API (`HasPeriod`,
  `IsPeriodic`, `period`).
* `Papers.arxiv_2207_04120.coneIndices`, `Papers.arxiv_2207_04120.InfiniteFrieze.seDiagonal`,
  `Papers.arxiv_2207_04120.InfiniteFrieze.swDiagonal`,
  `Papers.arxiv_2207_04120.InfiniteFrieze.cone`: diagonals and cones of entries in an infinite
  frieze pattern.
* `Papers.arxiv_2207_04120.InfiniteFrieze.coneMatrixPos`,
  `Papers.arxiv_2207_04120.InfiniteFrieze.coneMatrixNeg`: the `n × n` symmetric cone matrices
  `M^+(k, n)` and `M^-(k, n)`, proved to be frieze matrices in `isFriezeMatrix_coneMatrixPos` and
  `isFriezeMatrix_coneMatrixNeg`.
* `Papers.arxiv_2207_04120.ZeroFrieze`: standalone API for `0`-frieze patterns, including initial
  rows `rowU` and `rowV`, quotient and product recurrences (`entry_add_one_eq`, `entry_succ`,
  `entry_eq_prod`), uniqueness `ext_init`, constructor `ofInit`, and bijection `initEquiv`.

## Source correspondence

* Subsection `\label{0-friezes}`:
  * Infinite frieze patterns with coefficients, rows `x_i, y_i`, Ptolemy relation, and periodicity
    -> `InfiniteFrieze.coeffX`, `InfiniteFrieze.coeffY`, `InfiniteFrieze.ext_coeff`,
    `InfiniteFrieze.ptolemy`, `InfiniteFrieze.HasPeriod`, `InfiniteFrieze.IsPeriodic`,
    `InfiniteFrieze.period`
  * Diagonals and Definition `\label{Def:cone}` -> `InfiniteFrieze.seDiagonal`,
    `InfiniteFrieze.swDiagonal`, `coneIndices`, `InfiniteFrieze.cone`
  * Cone frieze matrices `M^+(k, n)` and `M^-(k, n)` -> `InfiniteFrieze.coneMatrixPos`,
    `InfiniteFrieze.coneMatrixNeg`, `InfiniteFrieze.isFriezeMatrix_coneMatrixPos`,
    `InfiniteFrieze.isFriezeMatrix_coneMatrixNeg`, `InfiniteFrieze.coneMatrixPos_mem_cone`,
    `InfiniteFrieze.coneMatrixNeg_mem_cone`
  * `0`-friezes and initial rows `u_i, v_i` -> `ZeroFrieze.rowU`, `ZeroFrieze.rowV`,
    `ZeroFrieze.entry_add_one_eq`, `ZeroFrieze.entry_succ`, `ZeroFrieze.entry_eq_prod`,
    `ZeroFrieze.ext_init`, `ZeroFrieze.ofInit`, `ZeroFrieze.initEquiv`
-/

public section

namespace Papers.arxiv_2207_04120

/-! ### Infinite Frieze Patterns with Coefficients -/

namespace InfiniteFrieze

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Congruence for `InfiniteFrieze.entry` across equal integer indices. -/
theorem entry_congr (F : InfiniteFrieze R) {i₁ j₁ i₂ j₂ : ℤ} {h₁ : i₁ ≤ j₁}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (h₂ : i₂ ≤ j₂ := by omega) :
    F.entry i₁ j₁ h₁ = F.entry i₂ j₂ h₂ := by
  subst hi hj
  rfl

/-- Extensionality of infinite friezes via their entries `F.entry i j h`. -/
@[ext]
theorem ext_entry {F₁ F₂ : InfiniteFrieze R}
    (h : ∀ (i j : ℤ) (hij : i ≤ j), F₁.entry i j hij = F₂.entry i j hij) : F₁ = F₂ := by
  ext ⟨⟨i, j⟩, hij⟩
  simpa only [entry_def] using h i j hij

/-- Characterization of zero entries in an infinite frieze: `F.entry i j h = 0 ↔ i = j`. -/
theorem eq_zero_iff (F : InfiniteFrieze R) {i j : ℤ} (h : i ≤ j := by omega) :
    F.entry i j h = 0 ↔ i = j := by
  rw [F.entry_def]
  exact F.eq_zero_iff_aux ⟨(i, j), h⟩

/-- Boundary entries `f_{i,i}` of an infinite frieze vanish. -/
@[simp, grind =]
theorem diag_zero (F : InfiniteFrieze R) (i : ℤ) (h : i ≤ i := by omega) :
    F.entry i i h = 0 :=
  (F.eq_zero_iff h).mpr rfl

/-- Strictly off-diagonal entries (`i < j`) of an infinite frieze are non-zero. -/
theorem ne_zero_of_lt (F : InfiniteFrieze R) {i j : ℤ} (hij : i < j) :
    F.entry i j hij.le ≠ 0 :=
  fun h0 ↦ hij.ne ((F.eq_zero_iff hij.le).mp h0)

/-- The generalized diamond rule for entries of an infinite frieze (`i + 1 ≤ j`). -/
theorem diamond (F : InfiniteFrieze R) {i j : ℤ} (hij : i + 1 ≤ j) :
    F.entry i j * F.entry (i + 1) (j + 1) - F.entry (i + 1) j hij * F.entry i (j + 1) =
      F.entry i (i + 1) * F.entry j (j + 1) := by
  simp only [F.entry_def]
  exact F.diamond_aux i j hij

/-- The first non-trivial row `x_i = f_{i, i+1}` of an infinite frieze. -/
def coeffX (F : InfiniteFrieze R) (i : ℤ) : FractionRing R := F.entry i (i + 1)

/-- Definitional unfolding of `InfiniteFrieze.coeffX`. -/
theorem coeffX_def (F : InfiniteFrieze R) :
    F.coeffX = fun i : ℤ ↦ F.entry i (i + 1) := by
  unfold coeffX; rfl

/-- Pointwise evaluation of `InfiniteFrieze.coeffX`. -/
@[simp, grind =]
theorem coeffX_apply (F : InfiniteFrieze R) (i : ℤ) : F.coeffX i = F.entry i (i + 1) := by
  unfold coeffX; rfl

/-- Every coefficient `x_i = f_{i, i+1}` in the first non-trivial row is non-zero. -/
theorem coeffX_ne_zero (F : InfiniteFrieze R) (i : ℤ) : F.coeffX i ≠ 0 :=
  F.ne_zero_of_lt (by omega)

/-- The second non-trivial row `y_i = f_{i, i+2}` of an infinite frieze. -/
def coeffY (F : InfiniteFrieze R) (i : ℤ) : FractionRing R := F.entry i (i + 2)

/-- Definitional unfolding of `InfiniteFrieze.coeffY`. -/
theorem coeffY_def (F : InfiniteFrieze R) :
    F.coeffY = fun i : ℤ ↦ F.entry i (i + 2) := by
  unfold coeffY; rfl

/-- Pointwise evaluation of `InfiniteFrieze.coeffY`. -/
@[simp, grind =]
theorem coeffY_apply (F : InfiniteFrieze R) (i : ℤ) : F.coeffY i = F.entry i (i + 2) := by
  unfold coeffY; rfl

/-- Every entry `y_i = f_{i, i+2}` in the second non-trivial row is non-zero. -/
theorem coeffY_ne_zero (F : InfiniteFrieze R) (i : ℤ) : F.coeffY i ≠ 0 :=
  F.ne_zero_of_lt (by omega)

/-- An infinite frieze pattern is uniquely determined by its first two non-trivial rows
`coeffX` and `coeffY`. -/
theorem ext_coeff {F₁ F₂ : InfiniteFrieze R} (hX : F₁.coeffX = F₂.coeffX)
    (hY : F₁.coeffY = F₂.coeffY) : F₁ = F₂ := by
  suffices hall : ∀ d : ℕ, ∀ (i j : ℤ) (hij : i ≤ j), (j - i).toNat = d →
      F₁.entry i j hij = F₂.entry i j hij by
    ext i j hij; exact hall (j - i).toNat i j hij rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro i j hij hd
      rcases eq_or_ne d 0 with rfl | hd0
      · have hij_eq : j = i := by omega
        subst j; simp
      rcases eq_or_ne d 1 with rfl | hd1
      · have hj : j = i + 1 := by omega
        subst j; simpa using congr_fun hX i
      rcases eq_or_ne d 2 with rfl | hd2
      · have hj : j = i + 2 := by omega
        subst j; simpa using congr_fun hY i
      have hij1 : i + 1 ≤ j - 1 := by omega
      have hij1_lt : i + 1 < j - 1 := by omega
      have h1 := F₁.diamond hij1
      have h2 := F₂.diamond hij1
      have hsub1 : (j - 1) + 1 = j := by omega
      have e1 := ih (j - 1 - i).toNat (by omega) i (j - 1) (by omega) rfl
      have e2 := ih ((j - 1) + 1 - (i + 1)).toNat (by omega) (i + 1) ((j - 1) + 1) (by omega) rfl
      have e3 := ih (j - 1 - (i + 1)).toNat (by omega) (i + 1) (j - 1) hij1 rfl
      have e4 := ih 1 (by omega) i (i + 1) (by omega) (by omega)
      have e5 := ih 1 (by omega) (j - 1) ((j - 1) + 1) (by omega) (by omega)
      have hmul : F₂.entry (i + 1) (j - 1) hij1 * F₁.entry i ((j - 1) + 1) =
          F₂.entry (i + 1) (j - 1) hij1 * F₂.entry i ((j - 1) + 1) := by
        rw [e1, e2, e3, e4, e5] at h1; linear_combination h2 - h1
      rw [← e3] at hmul
      simpa [hsub1] using mul_left_cancel₀ (F₁.ne_zero_of_lt hij1_lt) hmul

/-- The Ptolemy relation for an infinite frieze pattern:
`F.entry i k * F.entry j l = F.entry i j * F.entry k l + F.entry i l * F.entry j k`
for all integers `i ≤ j ≤ k ≤ l`. -/
theorem ptolemy (F : InfiniteFrieze R) {i j k l : ℤ}
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    F.entry i k * F.entry j l = F.entry i j * F.entry k l + F.entry i l * F.entry j k := by
  suffices hall : ∀ d : ℕ, ∀ (a b c e : ℤ) (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e),
      (e - a).toNat = d →
      F.entry a c * F.entry b e = F.entry a b * F.entry c e + F.entry a e * F.entry b c by
    exact hall (l - i).toNat i j k l hij hjk hkl rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro a b c e hab hbc hce hd
      rcases eq_or_lt_of_le hab with rfl | hab'
      · simp [mul_comm]
      rcases eq_or_lt_of_le hbc with rfl | hbc'
      · simp
      rcases eq_or_lt_of_le hce with rfl | hce'
      · simp
      have hae1 : a + 1 ≤ e - 1 := by omega
      have ha'e₀ : a + 1 < e - 1 := by omega
      have he_eq : (e - 1) + 1 = e := by omega
      have hdiam' : F.entry a (e - 1) * F.entry (a + 1) e -
          F.entry (a + 1) (e - 1) hae1 * F.entry a e =
          F.entry a (a + 1) * F.entry (e - 1) e := by
        simpa [he_eq] using F.diamond hae1
      have h1 := ih (e - 1 - a).toNat (by omega) a b c (e - 1) hab hbc (by omega) rfl
      have h2 := ih (e - (a + 1)).toNat (by omega) (a + 1) c (e - 1) e
        (by omega) (by omega) (by omega) rfl
      have h3 := ih (c - a).toNat (by omega) a (a + 1) b c (by omega) (by omega) hbc rfl
      have h4 := ih (e - (a + 1)).toNat (by omega) (a + 1) b (e - 1) e
        (by omega) (by omega) (by omega) rfl
      refine mul_left_cancel₀ (F.ne_zero_of_lt ha'e₀) ?_
      linear_combination F.entry a c * h4 - F.entry a b * h2 + F.entry b c * hdiam' -
        F.entry (e - 1) e * h3 + F.entry (a + 1) e * h1

/-- Translation of an infinite frieze pattern along the main diagonal by an integer shift `s`. -/
private def shift (F : InfiniteFrieze R) (s : ℤ) : InfiniteFrieze R where
  toFun p := F.entry (p.1.1 + s) (p.1.2 + s) (by have := p.2; omega)
  eq_zero_iff_aux p := by rw [F.eq_zero_iff]; omega
  diamond_aux i j hij := by
    have h := F.diamond (i := i + s) (j := j + s) (by omega)
    have hi1 : i + 1 + s = i + s + 1 := by omega
    have hj1 : j + 1 + s = j + s + 1 := by omega
    simpa [hi1, hj1] using h

/-- An infinite frieze `F` admits positive period `P` if `0 < P` and `f_{i,j} = f_{i+P, j+P}` for
all `i ≤ j`. -/
def HasPeriod (F : InfiniteFrieze R) (P : ℕ) : Prop :=
  0 < P ∧ ∀ (i j : ℤ) (h : i ≤ j), F.entry i j h = F.entry (i + P) (j + P) (by omega)

/-- Definitional unfolding of `InfiniteFrieze.HasPeriod`. -/
theorem hasPeriod_def (F : InfiniteFrieze R) (P : ℕ) :
    F.HasPeriod P =
      (0 < P ∧ ∀ (i j : ℤ) (h : i ≤ j), F.entry i j h = F.entry (i + P) (j + P) (by omega)) := by
  unfold HasPeriod; rfl

/-- Unfolding characterization of `InfiniteFrieze.HasPeriod`. -/
@[simp, grind =]
theorem hasPeriod_iff (F : InfiniteFrieze R) (P : ℕ) :
    F.HasPeriod P ↔
      0 < P ∧ ∀ (i j : ℤ) (h : i ≤ j), F.entry i j h = F.entry (i + P) (j + P) (by omega) := by
  rw [hasPeriod_def]

/-- Periodicity of an infinite frieze in terms of its first two rows `coeffX` and `coeffY`. -/
theorem hasPeriod_iff_coeff (F : InfiniteFrieze R) (P : ℕ) :
    F.HasPeriod P ↔
      0 < P ∧ (∀ i : ℤ, F.coeffX i = F.coeffX (i + P)) ∧
        (∀ i : ℤ, F.coeffY i = F.coeffY (i + P)) := by
  constructor
  · rintro ⟨hP, h⟩
    refine ⟨hP, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hidx : i + 1 + (P : ℤ) = i + P + 1 := by omega
      simpa [hidx] using h i (i + 1) (by omega)
    · have hidx : i + 2 + (P : ℤ) = i + P + 2 := by omega
      simpa [hidx] using h i (i + 2) (by omega)
  · rintro ⟨hP, hX, hY⟩
    refine ⟨hP, fun i j hij ↦ ?_⟩
    have hshift : F = F.shift P := by
      refine ext_coeff (funext fun r ↦ ?_) (funext fun r ↦ ?_)
      · have hidx : r + 1 + (P : ℤ) = r + P + 1 := by omega
        simpa [shift, hidx] using hX r
      · have hidx : r + 2 + (P : ℤ) = r + P + 2 := by omega
        simpa [shift, hidx] using hY r
    simpa [shift, entry_mk] using congr_arg (fun G : InfiniteFrieze R ↦ G.entry i j hij) hshift

/-- An infinite frieze pattern is periodic if it admits at least one positive integer period. -/
def IsPeriodic (F : InfiniteFrieze R) : Prop := ∃ P : ℕ, F.HasPeriod P

/-- Definitional unfolding of `InfiniteFrieze.IsPeriodic`. -/
theorem isPeriodic_def (F : InfiniteFrieze R) :
    F.IsPeriodic = ∃ P : ℕ, F.HasPeriod P := by
  unfold IsPeriodic; rfl

/-- Unfolding characterization of `InfiniteFrieze.IsPeriodic`. -/
@[simp, grind =]
theorem isPeriodic_iff (F : InfiniteFrieze R) :
    F.IsPeriodic ↔ ∃ P : ℕ, F.HasPeriod P := by
  rw [isPeriodic_def]

/-- The minimum positive period of a periodic infinite frieze pattern. -/
noncomputable def period (F : InfiniteFrieze R) (h : F.IsPeriodic) : ℕ := by
  classical exact Nat.find h

/-- `F.period h` is a valid positive period of `F`. -/
theorem hasPeriod_period (F : InfiniteFrieze R) (h : F.IsPeriodic) :
    F.HasPeriod (F.period h) := by
  classical unfold period; exact Nat.find_spec h

/-- The minimum period `F.period h` is strictly positive. -/
theorem period_pos (F : InfiniteFrieze R) (h : F.IsPeriodic) : 0 < F.period h :=
  (F.hasPeriod_period h).1

/-- `F.period h` is less than or equal to every positive period `P` of `F`. -/
theorem period_le_of_hasPeriod (F : InfiniteFrieze R) (h : F.IsPeriodic) {P : ℕ}
    (hP : F.HasPeriod P) : F.period h ≤ P := by
  classical unfold period; exact Nat.find_min' h hP

end InfiniteFrieze

/-! ### Diagonals, Cones, and Cone Frieze Matrices -/

/-- The index cone `{(x, y) | i ≤ x ≤ y ≤ j}` associated to a pair `(i, j)`. -/
def coneIndices (i j : ℤ) : Set { p : ℤ × ℤ // p.1 ≤ p.2 } := { p | i ≤ p.1.1 ∧ p.1.2 ≤ j }

/-- Definitional unfolding of `coneIndices`. -/
theorem coneIndices_def (i j : ℤ) :
    coneIndices i j = { p : { p : ℤ × ℤ // p.1 ≤ p.2 } | i ≤ p.1.1 ∧ p.1.2 ≤ j } := by
  unfold coneIndices; rfl

/-- Membership characterization for `coneIndices`. -/
@[simp, grind =]
theorem mem_coneIndices_iff {i j : ℤ} {p : { p : ℤ × ℤ // p.1 ≤ p.2 }} :
    p ∈ coneIndices i j ↔ i ≤ p.1.1 ∧ p.1.2 ≤ j := by
  rw [coneIndices_def]; rfl

namespace InfiniteFrieze

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The `k`-th south-east diagonal `{f_{k, j} | k ≤ j}` of an infinite frieze `F`. -/
def seDiagonal (F : InfiniteFrieze R) (k : ℤ) : Set (FractionRing R) :=
  Set.range fun j : { j : ℤ // k ≤ j } ↦ F.entry k j.1 j.2

/-- Definitional unfolding of `InfiniteFrieze.seDiagonal`. -/
theorem seDiagonal_def (F : InfiniteFrieze R) (k : ℤ) :
    F.seDiagonal k = Set.range fun j : { j : ℤ // k ≤ j } ↦ F.entry k j.1 j.2 := by
  unfold seDiagonal; rfl

/-- Membership characterization for the `k`-th south-east diagonal. -/
@[simp, grind =]
theorem mem_seDiagonal_iff (F : InfiniteFrieze R) (k : ℤ) {x : FractionRing R} :
    x ∈ F.seDiagonal k ↔ ∃ (j : ℤ) (hj : k ≤ j), F.entry k j hj = x := by
  rw [seDiagonal_def]
  exact ⟨fun ⟨⟨j, hj⟩, hx⟩ ↦ ⟨j, hj, hx⟩, fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩⟩

/-- Every entry `F.entry k j` with `k ≤ j` belongs to `F.seDiagonal k`. -/
theorem entry_mem_seDiagonal (F : InfiniteFrieze R) {k j : ℤ} (hj : k ≤ j) :
    F.entry k j hj ∈ F.seDiagonal k :=
  (F.mem_seDiagonal_iff k).mpr ⟨j, hj, rfl⟩

/-- The `k`-th south-west diagonal `{f_{i, k} | i ≤ k}` of an infinite frieze `F`. -/
def swDiagonal (F : InfiniteFrieze R) (k : ℤ) : Set (FractionRing R) :=
  Set.range fun i : { i : ℤ // i ≤ k } ↦ F.entry i.1 k i.2

/-- Definitional unfolding of `InfiniteFrieze.swDiagonal`. -/
theorem swDiagonal_def (F : InfiniteFrieze R) (k : ℤ) :
    F.swDiagonal k = Set.range fun i : { i : ℤ // i ≤ k } ↦ F.entry i.1 k i.2 := by
  unfold swDiagonal; rfl

/-- Membership characterization for the `k`-th south-west diagonal. -/
@[simp, grind =]
theorem mem_swDiagonal_iff (F : InfiniteFrieze R) (k : ℤ) {x : FractionRing R} :
    x ∈ F.swDiagonal k ↔ ∃ (i : ℤ) (hi : i ≤ k), F.entry i k hi = x := by
  rw [swDiagonal_def]
  exact ⟨fun ⟨⟨i, hi⟩, hx⟩ ↦ ⟨i, hi, hx⟩, fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, hx⟩⟩

/-- Every entry `F.entry i k` with `i ≤ k` belongs to `F.swDiagonal k`. -/
theorem entry_mem_swDiagonal (F : InfiniteFrieze R) {i k : ℤ} (hi : i ≤ k) :
    F.entry i k hi ∈ F.swDiagonal k :=
  (F.mem_swDiagonal_iff k).mpr ⟨i, hi, rfl⟩

/-- The cone of entries `{f_{x, y} | i ≤ x ≤ y ≤ j}` associated to `(i, j)`. -/
def cone (F : InfiniteFrieze R) (i j : ℤ) : Set (FractionRing R) := F.toFun '' coneIndices i j

/-- Definitional unfolding of `InfiniteFrieze.cone`. -/
theorem cone_def (F : InfiniteFrieze R) (i j : ℤ) : F.cone i j = F.toFun '' coneIndices i j := by
  unfold cone; rfl

/-- Membership characterization for `InfiniteFrieze.cone`. -/
@[simp, grind =]
theorem mem_cone_iff (F : InfiniteFrieze R) (i j : ℤ) {z : FractionRing R} :
    z ∈ F.cone i j ↔ ∃ (x y : ℤ) (hxy : x ≤ y), i ≤ x ∧ y ≤ j ∧ F.entry x y hxy = z := by
  rw [cone_def]
  simp only [Set.mem_image, mem_coneIndices_iff, F.entry_def]
  exact ⟨fun ⟨⟨⟨x, y⟩, hxy⟩, ⟨hix, hyj⟩, hz⟩ ↦ ⟨x, y, hxy, hix, hyj, hz⟩,
    fun ⟨x, y, hxy, hix, hyj, hz⟩ ↦ ⟨⟨(x, y), hxy⟩, ⟨hix, hyj⟩, hz⟩⟩

/-- Every entry `F.entry x y` with `i ≤ x ≤ y ≤ j` belongs to `F.cone i j`. -/
theorem entry_mem_cone (F : InfiniteFrieze R) {i x y j : ℤ}
    (hix : i ≤ x) (hxy : x ≤ y) (hyj : y ≤ j) : F.entry x y hxy ∈ F.cone i j :=
  (F.mem_cone_iff i j).mpr ⟨x, y, hxy, hix, hyj, rfl⟩

/-- Entries `f_{k, y}` (`k ≤ y ≤ j`) form the `k`-th south-east boundary segment of `F.cone k j`. -/
theorem seDiagonal_entry_mem_cone (F : InfiniteFrieze R) {k y j : ℤ}
    (hky : k ≤ y) (hyj : y ≤ j) : F.entry k y hky ∈ F.cone k j ∩ F.seDiagonal k :=
  ⟨F.entry_mem_cone (le_refl k) hky hyj, F.entry_mem_seDiagonal hky⟩

/-- Entries `f_{x, j}` (`k ≤ x ≤ j`) form the `j`-th south-west boundary segment of `F.cone k j`. -/
theorem swDiagonal_entry_mem_cone (F : InfiniteFrieze R) {k x j : ℤ}
    (hkx : k ≤ x) (hxj : x ≤ j) : F.entry x j hxj ∈ F.cone k j ∩ F.swDiagonal j :=
  ⟨F.entry_mem_cone hkx hxj (le_refl j), F.entry_mem_swDiagonal hxj⟩

/-- The positive `n × n` symmetric cone matrix `M^+(k, n)` associated to an infinite frieze `F`,
whose lower-triangular entries (`j ≤ i`) are `f_{k+j, k+i}` (in 0-based `Fin n` indexing). -/
def coneMatrixPos (F : InfiniteFrieze R) (k : ℤ) (n : ℕ) :
    Matrix (Fin n) (Fin n) (FractionRing R) :=
  fun i j ↦
    if h : j ≤ i then F.entry (k + (j : ℕ)) (k + (i : ℕ)) (by have : (j : ℕ) ≤ (i : ℕ) := h; omega)
    else F.entry (k + (i : ℕ)) (k + (j : ℕ)) (by have : ¬ (j : ℕ) ≤ (i : ℕ) := h; omega)

/-- Definitional unfolding of `InfiniteFrieze.coneMatrixPos`. -/
theorem coneMatrixPos_def (F : InfiniteFrieze R) (k : ℤ) (n : ℕ) :
    F.coneMatrixPos k n = fun i j : Fin n ↦
      if h : j ≤ i then
        F.entry (k + (j : ℕ)) (k + (i : ℕ)) (by have : (j : ℕ) ≤ (i : ℕ) := h; omega)
      else F.entry (k + (i : ℕ)) (k + (j : ℕ)) (by have : ¬ (j : ℕ) ≤ (i : ℕ) := h; omega) := by
  unfold coneMatrixPos; rfl

/-- Lower-triangular evaluation (`j ≤ i`) of `coneMatrixPos`. -/
@[simp, grind =]
theorem coneMatrixPos_apply_of_ge (F : InfiniteFrieze R) (k : ℤ) {n : ℕ} {i j : Fin n}
    (h : j ≤ i) :
    F.coneMatrixPos k n i j =
      F.entry (k + (j : ℕ)) (k + (i : ℕ)) (by have : (j : ℕ) ≤ (i : ℕ) := h; omega) := by
  rw [coneMatrixPos_def]; simp [h]

/-- Upper-triangular evaluation (`i ≤ j`) of `coneMatrixPos`. -/
@[simp, grind =]
theorem coneMatrixPos_apply_of_le (F : InfiniteFrieze R) (k : ℤ) {n : ℕ} {i j : Fin n}
    (h : i ≤ j) :
    F.coneMatrixPos k n i j =
      F.entry (k + (i : ℕ)) (k + (j : ℕ)) (by have : (i : ℕ) ≤ (j : ℕ) := h; omega) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  · have hnot : ¬ j ≤ i := not_le.mpr hlt
    rw [coneMatrixPos_def]; simp [hnot]

/-- For every `k : ℤ` and `n : ℕ`, `F.coneMatrixPos k n` is a frieze matrix. -/
theorem isFriezeMatrix_coneMatrixPos (F : InfiniteFrieze R) (k : ℤ) (n : ℕ) :
    IsFriezeMatrix (F.coneMatrixPos k n) where
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    rcases le_total i j with hij | hji
    · rw [F.coneMatrixPos_apply_of_le k hij, F.coneMatrixPos_apply_of_ge k hij]
    · rw [F.coneMatrixPos_apply_of_ge k hji, F.coneMatrixPos_apply_of_le k hji]
  eq_zero_iff i j := by
    rcases le_total i j with hij | hji
    · rw [F.coneMatrixPos_apply_of_le k hij, F.eq_zero_iff, Fin.ext_iff]; omega
    · rw [F.coneMatrixPos_apply_of_ge k hji, F.eq_zero_iff, Fin.ext_iff]; omega
  diamond i i' j j' hi' hj' hij := by
    have hij_lt : (i : ℕ) < (j : ℕ) := hij
    have hi'j : i' ≤ j := Fin.le_def.mpr (by omega)
    have hi'j' : i' ≤ j' := Fin.le_def.mpr (by omega)
    have hij' : i ≤ j' := Fin.le_def.mpr (by omega)
    have hii' : i ≤ i' := Fin.le_def.mpr (by omega)
    have hjj' : j ≤ j' := Fin.le_def.mpr (by omega)
    rw [F.coneMatrixPos_apply_of_le k hij.le, F.coneMatrixPos_apply_of_le k hi'j',
      F.coneMatrixPos_apply_of_le k hi'j, F.coneMatrixPos_apply_of_le k hij',
      F.coneMatrixPos_apply_of_le k hii', F.coneMatrixPos_apply_of_le k hjj']
    have h1 : k + ((i' : ℕ) : ℤ) = k + (i : ℕ) + 1 := by omega
    have h2 : k + ((j' : ℕ) : ℤ) = k + (j : ℕ) + 1 := by omega
    simpa [h1, h2] using F.diamond (i := k + (i : ℕ)) (j := k + (j : ℕ)) (by omega)

/-- Every entry of `F.coneMatrixPos k n` belongs to the cone `F.cone k (k + n - 1)`. -/
theorem coneMatrixPos_mem_cone (F : InfiniteFrieze R) (k : ℤ) {n : ℕ} (i j : Fin n) :
    F.coneMatrixPos k n i j ∈ F.cone k (k + (n : ℤ) - 1) := by
  rcases le_total i j with hij | hji
  · rw [F.coneMatrixPos_apply_of_le k hij]
    exact F.entry_mem_cone (by omega) (by have : (i : ℕ) ≤ (j : ℕ) := hij; omega) (by omega)
  · rw [F.coneMatrixPos_apply_of_ge k hji]
    exact F.entry_mem_cone (by omega) (by have : (j : ℕ) ≤ (i : ℕ) := hji; omega) (by omega)

/-- Every first-column entry of `F.coneMatrixPos k n` lies in `F.cone k (k + n - 1)` and in the
`k`-th south-east diagonal `F.seDiagonal k`. -/
theorem coneMatrixPos_first_col_mem_seDiagonal (F : InfiniteFrieze R) (k : ℤ) {n : ℕ}
    (hn : 0 < n) (i : Fin n) :
    F.coneMatrixPos k n i ⟨0, hn⟩ ∈ F.cone k (k + (n : ℤ) - 1) ∩ F.seDiagonal k := by
  rw [F.coneMatrixPos_apply_of_ge k (Fin.le_def.mpr (Nat.zero_le _))]
  simpa using F.seDiagonal_entry_mem_cone (k := k) (y := k + (i : ℕ)) (j := k + (n : ℤ) - 1)
    (by omega) (by omega)

/-- The negative `n × n` symmetric cone matrix `M^-(k, n)` associated to an infinite frieze `F`,
whose upper-triangular entries (`i ≤ j`) are `f_{k-j+1, k-i+1}` (in 0-based `Fin n` indexing). -/
def coneMatrixNeg (F : InfiniteFrieze R) (k : ℤ) (n : ℕ) :
    Matrix (Fin n) (Fin n) (FractionRing R) :=
  fun i j ↦
    if h : i ≤ j then
      F.entry (k - (j : ℕ) + 1) (k - (i : ℕ) + 1) (by have : (i : ℕ) ≤ (j : ℕ) := h; omega)
    else F.entry (k - (i : ℕ) + 1) (k - (j : ℕ) + 1) (by have : ¬ (i : ℕ) ≤ (j : ℕ) := h; omega)

/-- Definitional unfolding of `InfiniteFrieze.coneMatrixNeg`. -/
theorem coneMatrixNeg_def (F : InfiniteFrieze R) (k : ℤ) (n : ℕ) :
    F.coneMatrixNeg k n = fun i j : Fin n ↦
      if h : i ≤ j then
        F.entry (k - (j : ℕ) + 1) (k - (i : ℕ) + 1) (by have : (i : ℕ) ≤ (j : ℕ) := h; omega)
      else
        F.entry (k - (i : ℕ) + 1) (k - (j : ℕ) + 1)
          (by have : ¬ (i : ℕ) ≤ (j : ℕ) := h; omega) := by
  unfold coneMatrixNeg; rfl

/-- Upper-triangular evaluation (`i ≤ j`) of `coneMatrixNeg`. -/
@[simp, grind =]
theorem coneMatrixNeg_apply_of_le (F : InfiniteFrieze R) (k : ℤ) {n : ℕ} {i j : Fin n}
    (h : i ≤ j) :
    F.coneMatrixNeg k n i j =
      F.entry (k - (j : ℕ) + 1) (k - (i : ℕ) + 1) (by have : (i : ℕ) ≤ (j : ℕ) := h; omega) := by
  rw [coneMatrixNeg_def]; simp [h]

/-- Lower-triangular evaluation (`j ≤ i`) of `coneMatrixNeg`. -/
@[simp, grind =]
theorem coneMatrixNeg_apply_of_ge (F : InfiniteFrieze R) (k : ℤ) {n : ℕ} {i j : Fin n}
    (h : j ≤ i) :
    F.coneMatrixNeg k n i j =
      F.entry (k - (i : ℕ) + 1) (k - (j : ℕ) + 1) (by have : (j : ℕ) ≤ (i : ℕ) := h; omega) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  · have hnot : ¬ i ≤ j := not_le.mpr hlt
    rw [coneMatrixNeg_def]; simp [hnot]

/-- For every `k : ℤ` and `n : ℕ`, `F.coneMatrixNeg k n` is a frieze matrix. -/
theorem isFriezeMatrix_coneMatrixNeg (F : InfiniteFrieze R) (k : ℤ) (n : ℕ) :
    IsFriezeMatrix (F.coneMatrixNeg k n) where
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    rcases le_total i j with hij | hji
    · rw [F.coneMatrixNeg_apply_of_le k hij, F.coneMatrixNeg_apply_of_ge k hij]
    · rw [F.coneMatrixNeg_apply_of_ge k hji, F.coneMatrixNeg_apply_of_le k hji]
  eq_zero_iff i j := by
    rcases le_total i j with hij | hji
    · rw [F.coneMatrixNeg_apply_of_le k hij, F.eq_zero_iff, Fin.ext_iff]; omega
    · rw [F.coneMatrixNeg_apply_of_ge k hji, F.eq_zero_iff, Fin.ext_iff]; omega
  diamond i i' j j' hi' hj' hij := by
    have hij_lt : (i : ℕ) < (j : ℕ) := hij
    have hi'j : i' ≤ j := Fin.le_def.mpr (by omega)
    have hi'j' : i' ≤ j' := Fin.le_def.mpr (by omega)
    have hij' : i ≤ j' := Fin.le_def.mpr (by omega)
    have hii' : i ≤ i' := Fin.le_def.mpr (by omega)
    have hjj' : j ≤ j' := Fin.le_def.mpr (by omega)
    rw [F.coneMatrixNeg_apply_of_le k hij.le, F.coneMatrixNeg_apply_of_le k hi'j',
      F.coneMatrixNeg_apply_of_le k hi'j, F.coneMatrixNeg_apply_of_le k hij',
      F.coneMatrixNeg_apply_of_le k hii', F.coneMatrixNeg_apply_of_le k hjj']
    have h1 : k - ((i' : ℕ) : ℤ) + 1 = k - (i : ℕ) := by omega
    have h2 : k - ((j' : ℕ) : ℤ) + 1 = k - (j : ℕ) := by omega
    have hdiam := F.diamond (i := k - (j : ℕ)) (j := k - (i : ℕ)) (by omega)
    simp only [h1, h2]; linear_combination hdiam

/-- Every entry of `F.coneMatrixNeg k n` belongs to the cone `F.cone (k - n + 2) (k + 1)`. -/
theorem coneMatrixNeg_mem_cone (F : InfiniteFrieze R) (k : ℤ) {n : ℕ} (i j : Fin n) :
    F.coneMatrixNeg k n i j ∈ F.cone (k - (n : ℤ) + 2) (k + 1) := by
  rcases le_total i j with hij | hji
  · rw [F.coneMatrixNeg_apply_of_le k hij]
    exact F.entry_mem_cone (by omega) (by have : (i : ℕ) ≤ (j : ℕ) := hij; omega) (by omega)
  · rw [F.coneMatrixNeg_apply_of_ge k hji]
    exact F.entry_mem_cone (by omega) (by have : (j : ℕ) ≤ (i : ℕ) := hji; omega) (by omega)

/-- Every first-row entry of `F.coneMatrixNeg k n` lies in `F.cone (k - n + 2) (k + 1)` and in the
`(k + 1)`-th south-west diagonal `F.swDiagonal (k + 1)`. -/
theorem coneMatrixNeg_first_row_mem_swDiagonal (F : InfiniteFrieze R) (k : ℤ) {n : ℕ}
    (hn : 0 < n) (j : Fin n) :
    F.coneMatrixNeg k n ⟨0, hn⟩ j ∈ F.cone (k - (n : ℤ) + 2) (k + 1) ∩ F.swDiagonal (k + 1) := by
  rw [F.coneMatrixNeg_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _))]
  simpa using F.swDiagonal_entry_mem_cone (k := k - (n : ℤ) + 2) (x := k - (j : ℕ) + 1)
    (j := k + 1) (by omega) (by omega)

end InfiniteFrieze

/-! ### Standalone API for `0`-Frieze Patterns -/

namespace ZeroFrieze

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Congruence for `ZeroFrieze.entry` across equal integer indices. -/
theorem entry_congr (T : ZeroFrieze R) {i₁ j₁ i₂ j₂ : ℤ} {h₁ : i₁ - 1 ≤ j₁}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (h₂ : i₂ - 1 ≤ j₂ := by omega) :
    T.entry i₁ j₁ h₁ = T.entry i₂ j₂ h₂ := by
  subst hi hj
  rfl

/-- Extensionality of `0`-friezes via their entries `T.entry i j h`. -/
@[ext]
theorem ext_entry {T₁ T₂ : ZeroFrieze R}
    (h : ∀ (i j : ℤ) (hij : i - 1 ≤ j), T₁.entry i j hij = T₂.entry i j hij) : T₁ = T₂ := by
  ext ⟨⟨i, j⟩, hij⟩
  simpa only [entry_def] using h i j hij

/-- Every entry `T.entry i j h` of a `0`-frieze is non-zero. -/
theorem ne_zero (T : ZeroFrieze R) (i j : ℤ) (h : i - 1 ≤ j := by omega) : T.entry i j h ≠ 0 := by
  rw [T.entry_def]
  exact T.ne_zero_aux ⟨(i, j), h⟩

/-- The zero-diamond rule for entries of a `0`-frieze (`i ≤ j`). -/
theorem zero_diamond (T : ZeroFrieze R) {i j : ℤ} (hij : i ≤ j) :
    T.entry i j * T.entry (i + 1) (j + 1) - T.entry (i + 1) j * T.entry i (j + 1) = 0 := by
  simp only [T.entry_def]
  exact T.zero_diamond_aux i j hij

/-- The top boundary row `u_i = t_{i, i-1}` of a `0`-frieze. -/
def rowU (T : ZeroFrieze R) (i : ℤ) : FractionRing R := T.entry i (i - 1)

/-- Definitional unfolding of `ZeroFrieze.rowU`. -/
theorem rowU_def (T : ZeroFrieze R) :
    T.rowU = fun i : ℤ ↦ T.entry i (i - 1) := by
  unfold rowU; rfl

/-- Pointwise evaluation of `ZeroFrieze.rowU`. -/
@[simp, grind =]
theorem rowU_apply (T : ZeroFrieze R) (i : ℤ) : T.rowU i = T.entry i (i - 1) := by
  unfold rowU; rfl

/-- Every entry `u_i = t_{i, i-1}` in `rowU` is non-zero. -/
theorem rowU_ne_zero (T : ZeroFrieze R) (i : ℤ) : T.rowU i ≠ 0 := T.ne_zero i (i - 1)

/-- The second initial row `v_i = t_{i, i}` of a `0`-frieze. -/
def rowV (T : ZeroFrieze R) (i : ℤ) : FractionRing R := T.entry i i

/-- Definitional unfolding of `ZeroFrieze.rowV`. -/
theorem rowV_def (T : ZeroFrieze R) :
    T.rowV = fun i : ℤ ↦ T.entry i i := by
  unfold rowV; rfl

/-- Pointwise evaluation of `ZeroFrieze.rowV`. -/
@[simp, grind =]
theorem rowV_apply (T : ZeroFrieze R) (i : ℤ) : T.rowV i = T.entry i i := by
  unfold rowV; rfl

/-- Every entry `v_i = t_{i, i}` in `rowV` is non-zero. -/
theorem rowV_ne_zero (T : ZeroFrieze R) (i : ℤ) : T.rowV i ≠ 0 := T.ne_zero i i

/-- Adjacent-entry quotient form `t_{i, j+1} = t_{i, j} * t_{i+1, j+1} / t_{i+1, j}` of the
zero-diamond rule for `i ≤ j`. -/
theorem entry_add_one_eq (T : ZeroFrieze R) {i j : ℤ} (hij : i ≤ j) :
    T.entry i (j + 1) = T.entry i j * T.entry (i + 1) (j + 1) / T.entry (i + 1) j := by
  have hz := T.zero_diamond hij
  have hne : T.entry (i + 1) j ≠ 0 := T.ne_zero (i + 1) j
  field_simp [hne]
  linear_combination -hz

/-- Multiplicative step recurrence `t_{i, j+1} = t_{i, j} * (v_{j+1} / u_{j+1})` for `i ≤ j`. -/
theorem entry_succ (T : ZeroFrieze R) {i j : ℤ} (hij : i ≤ j) :
    T.entry i (j + 1) = T.entry i j * (T.rowV (j + 1) / T.rowU (j + 1)) := by
  suffices hall : ∀ d : ℕ, ∀ (a b : ℤ) (hab : a ≤ b), (b - a).toNat = d →
      T.entry a (b + 1) = T.entry a b * (T.rowV (b + 1) / T.rowU (b + 1)) by
    exact hall (j - i).toNat i j hij rfl
  intro d
  induction d with
  | zero =>
      intro a b hab hd
      have hab_eq : b = a := by omega
      subst b
      have hsub : a + 1 - 1 = a := by omega
      rw [T.entry_add_one_eq (le_refl a), rowV_apply, rowU_apply]
      simp only [hsub]
      ring
  | succ d ih =>
      intro a b hab hd
      have hab1 : a + 1 ≤ b := by omega
      have ih_step := ih (a + 1) b hab1 (by omega)
      have hz := T.zero_diamond hab
      rw [ih_step] at hz
      refine mul_left_cancel₀ (T.ne_zero (a + 1) b) ?_
      linear_combination -hz

/-- Closed-form product formula for entries of any `0`-frieze (`i ≤ j`):
`T.entry i j = T.rowV i * ∏ s ∈ Finset.Icc (i + 1) j, (T.rowV s / T.rowU s)`. -/
theorem entry_eq_prod (T : ZeroFrieze R) {i j : ℤ} (hij : i ≤ j) :
    T.entry i j = T.rowV i * ∏ s ∈ Finset.Icc (i + 1) j, (T.rowV s / T.rowU s) := by
  suffices hall : ∀ d : ℕ, ∀ (a b : ℤ) (hab : a ≤ b), (b - a).toNat = d →
      T.entry a b = T.rowV a * ∏ s ∈ Finset.Icc (a + 1) b, (T.rowV s / T.rowU s) by
    exact hall (j - i).toNat i j hij rfl
  intro d
  induction d with
  | zero =>
      intro a b hab hd
      have hab_eq : b = a := by omega
      subst b; simp
  | succ d ih =>
      intro a b hab hd
      have hab0 : a ≤ b - 1 := by omega
      have hb : b = (b - 1) + 1 := by omega
      have hIcc : Finset.Icc (a + 1) b = insert b (Finset.Icc (a + 1) (b - 1)) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hb_not : b ∉ Finset.Icc (a + 1) (b - 1) := by simp
      have hstep' : T.entry a b = T.entry a (b - 1) * (T.rowV b / T.rowU b) := by
        simpa [← hb] using T.entry_succ hab0
      rw [hIcc, Finset.prod_insert hb_not, hstep', ih a (b - 1) hab0 (by omega)]
      ring

/-- A `0`-frieze is uniquely determined by its initial rows `rowU` and `rowV`. -/
theorem ext_init {T₁ T₂ : ZeroFrieze R} (hU : T₁.rowU = T₂.rowU) (hV : T₁.rowV = T₂.rowV) :
    T₁ = T₂ := by
  ext i j hij
  rcases eq_or_lt_of_le hij with h_eq | h_lt
  · have hj : j = i - 1 := by omega
    subst j; simpa using congr_fun hU i
  · have hij' : i ≤ j := by omega
    rw [T₁.entry_eq_prod hij', T₂.entry_eq_prod hij', hU, hV]

/-- Explicit construction of a `0`-frieze from arbitrary everywhere non-zero sequences
`u, v : ℤ → FractionRing R`. -/
noncomputable def ofInit (u v : ℤ → FractionRing R) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    ZeroFrieze R where
  toFun p :=
    if p.1.2 = p.1.1 - 1 then u p.1.1
    else v p.1.1 * ∏ s ∈ Finset.Icc (p.1.1 + 1) p.1.2, (v s / u s)
  ne_zero_aux p := by
    split_ifs
    · exact hu p.1.1
    · exact mul_ne_zero (hv p.1.1) (Finset.prod_ne_zero_iff.mpr fun s _ ↦ div_ne_zero (hv s) (hu s))
  zero_diamond_aux i j hij := by
    have h1 : j ≠ i - 1 := by omega
    have h2 : j + 1 ≠ (i + 1) - 1 := by omega
    have h4 : j + 1 ≠ i - 1 := by omega
    have hIcc1 : Finset.Icc (i + 1) (j + 1) = insert (j + 1) (Finset.Icc (i + 1) j) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hj_not1 : j + 1 ∉ Finset.Icc (i + 1) j := by simp
    simp only [h1, h2, h4, ↓reduceIte, hIcc1, Finset.prod_insert hj_not1]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · have h3 : (i = (i + 1) - 1) = True := eq_true (by omega)
      have hemp1 : Finset.Icc (i + 1) i = ∅ := Finset.Icc_eq_empty (by omega)
      have hemp2 : Finset.Icc (i + 1 + 1) (i + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp only [h3, ↓reduceIte, hemp1, hemp2, Finset.prod_empty]
      have hu1 : u (i + 1) ≠ 0 := hu (i + 1)
      field_simp [hu1]; ring
    · have h3 : j ≠ (i + 1) - 1 := by omega
      have hIcc2 : Finset.Icc (i + 1 + 1) (j + 1) =
          insert (j + 1) (Finset.Icc (i + 1 + 1) j) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hj_not2 : j + 1 ∉ Finset.Icc (i + 1 + 1) j := by simp
      simp only [h3, ↓reduceIte, hIcc2, Finset.prod_insert hj_not2]; ring

/-- Definitional unfolding of `ZeroFrieze.ofInit` on entries. -/
theorem ofInit_entry_def (u v : ℤ → FractionRing R) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (i j : ℤ) (h : i - 1 ≤ j := by omega) :
    (ofInit u v hu hv).entry i j h =
      if j = i - 1 then u i else v i * ∏ s ∈ Finset.Icc (i + 1) j, (v s / u s) := by
  unfold ofInit; rw [ZeroFrieze.entry_mk]

/-- Evaluation of `(ofInit u v hu hv).entry i (i - 1)`. -/
@[simp, grind =]
theorem ofInit_entry_sub_one (u v : ℤ → FractionRing R) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (i : ℤ) (h : i - 1 ≤ i - 1 := by omega) :
    (ofInit u v hu hv).entry i (i - 1) h = u i := by simp [ofInit_entry_def]

/-- Evaluation of `(ofInit u v hu hv).entry i i`. -/
@[simp, grind =]
theorem ofInit_entry_self (u v : ℤ → FractionRing R) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (i : ℤ) (h : i - 1 ≤ i := by omega) :
    (ofInit u v hu hv).entry i i h = v i := by
  have hne : i ≠ i - 1 := by omega
  simp [ofInit_entry_def, hne]

/-- First initial row `rowU` of `ZeroFrieze.ofInit`. -/
@[simp, grind =]
theorem ofInit_rowU (u v : ℤ → FractionRing R) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    (ofInit u v hu hv).rowU = u := by ext i; simp

/-- Second initial row `rowV` of `ZeroFrieze.ofInit`. -/
@[simp, grind =]
theorem ofInit_rowV (u v : ℤ → FractionRing R) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    (ofInit u v hu hv).rowV = v := by ext i; simp

/-- Step evaluation `(ofInit u v hu hv).entry i (j + 1)` for `i ≤ j`. -/
@[simp, grind =]
theorem ofInit_entry_succ (u v : ℤ → FractionRing R) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    {i j : ℤ} (hij : i ≤ j) (h : i - 1 ≤ j + 1 := by omega) :
    (ofInit u v hu hv).entry i (j + 1) h =
      (ofInit u v hu hv).entry i j (by omega) * (v (j + 1) / u (j + 1)) := by
  rw [(ofInit u v hu hv).entry_succ hij, ofInit_rowV, ofInit_rowU]

/-- Bijection between `0`-friezes over `R` and pairs of everywhere non-zero sequences
`(u, v)` in `FractionRing R`. -/
noncomputable def initEquiv :
    ZeroFrieze R ≃
      ({ u : ℤ → FractionRing R // ∀ i, u i ≠ 0 } ×
        { v : ℤ → FractionRing R // ∀ i, v i ≠ 0 }) where
  toFun T := (⟨T.rowU, T.rowU_ne_zero⟩, ⟨T.rowV, T.rowV_ne_zero⟩)
  invFun p := ofInit p.1.1 p.2.1 p.1.2 p.2.2
  left_inv _ := ext_init (ofInit_rowU _ _ _ _) (ofInit_rowV _ _ _ _)
  right_inv p :=
    Prod.ext (Subtype.ext (ofInit_rowU p.1.1 p.2.1 p.1.2 p.2.2))
      (Subtype.ext (ofInit_rowV p.1.1 p.2.1 p.1.2 p.2.2))

/-- Forward evaluation of `ZeroFrieze.initEquiv`. -/
@[simp, grind =]
theorem initEquiv_apply (T : ZeroFrieze R) :
    initEquiv T = (⟨T.rowU, T.rowU_ne_zero⟩, ⟨T.rowV, T.rowV_ne_zero⟩) := by
  unfold initEquiv; rfl

/-- Inverse evaluation of `ZeroFrieze.initEquiv`. -/
@[simp, grind =]
theorem initEquiv_symm_apply
    (p : { u : ℤ → FractionRing R // ∀ i, u i ≠ 0 } ×
      { v : ℤ → FractionRing R // ∀ i, v i ≠ 0 }) :
    (initEquiv (R := R)).symm p = ofInit p.1.1 p.2.1 p.1.2 p.2.2 := by
  unfold initEquiv; rfl

end ZeroFrieze

end Papers.arxiv_2207_04120
