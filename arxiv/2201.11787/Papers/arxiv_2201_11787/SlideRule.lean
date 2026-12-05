module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross Hyman, Nicolaus Tideman, "A New
   Perspective on Impartial and Unbiased Apportionment", arXiv:2201.11787 (v1),
   https://arxiv.org/abs/2201.11787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The Apportionment Slide Rule and Divisor Methods

Formalizes Section 3 of Ross Hyman and Nicolaus Tideman,
*A New Perspective on Impartial and Unbiased Apportionment* (`arXiv:2201.11787v1`).

## Main declarations
* `Papers.arxiv_2201_11787.quota`: Divisor-method quota $q_c = v_c / D$.
* `Papers.arxiv_2201_11787.IsValidRoundingRule`: Validity of rounding marks $r(f) \in [f, f+1]$.
* `Papers.arxiv_2201_11787.slideRuleSeats`: Integer seat assignment determined by rounding marks.
* `Papers.arxiv_2201_11787.adamsRule`, `huntingtonHillRule`, `deanRule`, `websterRule`,
  `jeffersonRule`: Standard divisor-method rounding mark functions.
* `Papers.arxiv_2201_11787.ImmuneToNewStatesParadox`,
  `Papers.arxiv_2201_11787.ImmuneToAlabamaParadox`: Formal definitions of paradox immunity.
* `Papers.arxiv_2201_11787.slideRule_immune_to_paradoxes`: Any $D$-dependent rounding-mark rule
  (independent of population profiles) with $D \mapsto D \cdot r(f, D)$ non-decreasing on
  $(0, \infty)$ is immune to both the New States paradox and the Alabama paradox.
* `Papers.arxiv_2201_11787.smooth_slideRule_immune_to_paradoxes`,
  `Papers.arxiv_2201_11787.logDeriv_slideRule_immune_to_paradoxes`: Derivative criteria
  $\frac{d}{dD}(D \cdot r(f, D)) \ge 0$ and $\frac{d\log r}{d\log D} \ge -1$
  guaranteeing immunity to both paradoxes.
* `Papers.arxiv_2201_11787.divisorMethod_immune_to_paradoxes`: Every divisor method avoids both
  paradoxes.
* `Papers.arxiv_2201_11787.slideRule_fig1_example`: Verification of the $D = 100$ vs $D = 130$
  slide-rule example with half-integer rounding on populations $(300, 400, 500)$.

## Source correspondence
* `main.tex`, Section 3, lines 69–91,
  and Figure 1 (, `sliderule.eps`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2201_11787

open Finset

/-- The divisor-method quota $q_c = v_c / D$ for a state with population $v_c$ at divisor $D$. -/
noncomputable def quota (v D : ℝ) : ℝ := v / D

lemma quota_def (v D : ℝ) : quota v D = v / D := by rfl

@[simp]
lemma quota_nonneg {v D : ℝ} (hv : 0 ≤ v) (hD : 0 ≤ D) : 0 ≤ quota v D := by
  rw [quota_def]; exact div_nonneg hv hD

@[simp]
lemma quota_pos {v D : ℝ} (hv : 0 < v) (hD : 0 < D) : 0 < quota v D := by
  rw [quota_def]; exact div_pos hv hD

/-- A rounding-mark function $r : \mathbb{N} \to \mathbb{R}$ places each rounding mark $r(f)$ in
the closed interval $[f, f+1]$ between consecutive integers $f$ and $f+1$. -/
def IsValidRoundingRule (r : ℕ → ℝ) : Prop :=
  ∀ f : ℕ, (f : ℝ) ≤ r f ∧ r f ≤ f + 1

@[simp]
lemma isValidRoundingRule_iff (r : ℕ → ℝ) :
    IsValidRoundingRule r ↔ ∀ f : ℕ, (f : ℝ) ≤ r f ∧ r f ≤ f + 1 :=
  Iff.rfl

/-- A strict-interior rounding-mark function places each $r(f)$ in $(f, f+1)$. -/
def IsStrictRoundingRule (r : ℕ → ℝ) : Prop :=
  ∀ f : ℕ, (f : ℝ) < r f ∧ r f < f + 1

@[simp]
lemma isStrictRoundingRule_iff (r : ℕ → ℝ) :
    IsStrictRoundingRule r ↔ ∀ f : ℕ, (f : ℝ) < r f ∧ r f < f + 1 :=
  Iff.rfl

lemma IsStrictRoundingRule.isValid {r : ℕ → ℝ} (hr : IsStrictRoundingRule r) :
    IsValidRoundingRule r :=
  fun f ↦ ⟨(hr f).1.le, (hr f).2.le⟩

/-- Seat assignment determined by a rounding-mark function $r$: for a nonnegative quota $q$ with
integer part $f = \lfloor q \rfloor_+$, state $c$ receives $f$ seats if $q < r(f)$ and $f + 1$
seats if $r(f) \le q$. -/
noncomputable def slideRuleSeats (r : ℕ → ℝ) (q : ℝ) : ℕ :=
  let f := ⌊q⌋₊
  if q < r f then f else f + 1

lemma slideRuleSeats_def (r : ℕ → ℝ) (q : ℝ) :
    slideRuleSeats r q = if q < r ⌊q⌋₊ then ⌊q⌋₊ else ⌊q⌋₊ + 1 := by rfl

/-- When $q \in [f, f+1)$ and $r(f) \in [f, f+1]$, `slideRuleSeats r q` equals $f$ for $q < r(f)$
and $f + 1$ for $r(f) \le q$. -/
lemma slideRuleSeats_eq_of_mem_Ico {r : ℕ → ℝ} {q : ℝ} {f : ℕ}
    (hq1 : (f : ℝ) ≤ q) (hq2 : q < f + 1) :
    slideRuleSeats r q = if q < r f then f else f + 1 := by
  have hf : ⌊q⌋₊ = f := by
    rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg f) hq1)]
    exact ⟨hq1, hq2⟩
  simp [slideRuleSeats_def, hf]

/-- Equivalence with the Seats-Ruler segment characterization $r(f-1) \le q < r(f)$ for valid
rounding rules: for $f \ge 1$, `slideRuleSeats r q = f` if and only if $r(f-1) \le q < r(f)$,
and for $f = 0$ ($0 \le q$), `slideRuleSeats r q = 0` if and only if $q < r(0)$. -/
theorem slideRuleSeats_eq_iff_segment {r : ℕ → ℝ} (hr : IsValidRoundingRule r)
    {q : ℝ} (hq : 0 ≤ q) (f : ℕ) :
    slideRuleSeats r q = f ↔
      (match f with
       | 0 => q < r 0
       | k + 1 => r k ≤ q ∧ q < r (k + 1)) := by
  have hn1 : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le hq
  have hn2 : q < (⌊q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one q
  cases f with
  | zero =>
    simp only [slideRuleSeats_def]
    split_ifs with hlt
    · constructor
      · intro h0
        rw [h0] at hlt
        exact hlt
      · intro h0
        by_contra hne
        have h1 : (1 : ℝ) ≤ (⌊q⌋₊ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        have hr0 : r 0 ≤ (0 : ℝ) + 1 := by simpa using (hr 0).2
        linarith
    · constructor
      · intro h; exact absurd h (by simp)
      · intro h0
        have hn0 : ⌊q⌋₊ = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ (⌊q⌋₊ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
          have hr0 : r 0 ≤ (0 : ℝ) + 1 := by simpa using (hr 0).2
          linarith
        rw [hn0] at hlt
        exact absurd h0 hlt
  | succ k =>
    simp only [slideRuleSeats_def]
    split_ifs with hlt
    · constructor
      · intro hnk
        have hrk : r k ≤ (k : ℝ) + 1 := (hr k).2
        rw [hnk] at hn1 hlt
        push_cast at hn1
        exact ⟨le_trans hrk hn1, hlt⟩
      · rintro ⟨hk1, hk2⟩
        have hle : ⌊q⌋₊ ≤ k + 1 := by
          by_contra hgt
          have h2 : (k : ℝ) + 2 ≤ (⌊q⌋₊ : ℝ) := by
            exact_mod_cast (show k + 2 ≤ ⌊q⌋₊ by omega)
          have hrk := (hr (k + 1)).2
          push_cast at hrk
          linarith
        have hge : k + 1 ≤ ⌊q⌋₊ := by
          by_contra hlt'
          by_cases hnk : ⌊q⌋₊ = k
          · rw [hnk] at hlt; linarith
          · have hlt_k : (⌊q⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by
              exact_mod_cast (show ⌊q⌋₊ + 1 ≤ k by omega)
            have hrk : (k : ℝ) ≤ r k := (hr k).1
            linarith
        omega
    · constructor
      · intro h
        have hnk : ⌊q⌋₊ = k := by omega
        rw [hnk] at hlt hn2
        have hrk := (hr (k + 1)).1
        push_cast at hrk
        exact ⟨not_lt.mp hlt, lt_of_lt_of_le hn2 hrk⟩
      · rintro ⟨hk1, hk2⟩
        have hle : ⌊q⌋₊ ≤ k := by
          by_contra hgt
          by_cases hnk : ⌊q⌋₊ = k + 1
          · rw [hnk] at hlt; exact absurd hk2 hlt
          · have h1 : (k : ℝ) + 2 ≤ (⌊q⌋₊ : ℝ) := by
              exact_mod_cast (show k + 2 ≤ ⌊q⌋₊ by omega)
            have hrk := (hr (k + 1)).2
            push_cast at hrk
            linarith
        have hge : k ≤ ⌊q⌋₊ := by
          by_contra hlt'
          have h1 : (⌊q⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by
            exact_mod_cast (show ⌊q⌋₊ + 1 ≤ k by omega)
          have hrk : (k : ℝ) ≤ r k := (hr k).1
          linarith
        omega

/-- Monotonicity of `slideRuleSeats` in the quota $q \ge 0$ for any valid rounding rule. -/
theorem slideRuleSeats_mono_quota {r : ℕ → ℝ} (_hr : IsValidRoundingRule r)
    {q₁ q₂ : ℝ} (_hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂) :
    slideRuleSeats r q₁ ≤ slideRuleSeats r q₂ := by
  have hn : ⌊q₁⌋₊ ≤ ⌊q₂⌋₊ := Nat.floor_mono hq
  simp only [slideRuleSeats_def]
  by_cases hEq : ⌊q₁⌋₊ = ⌊q₂⌋₊
  · rw [hEq]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Nat.le_succ _
    · linarith
    · exact le_rfl
  · have hlt_n : ⌊q₁⌋₊ + 1 ≤ ⌊q₂⌋₊ := by omega
    split_ifs <;> omega

/-- Monotonicity of `slideRuleSeats` when both the quota increases and the rounding marks do not
increase: if $0 \le q_1 \le q_2$ and $r_2(f) \le r_1(f)$ for all $f$, then
`slideRuleSeats r₁ q₁ ≤ slideRuleSeats r₂ q₂`. -/
theorem slideRuleSeats_mono {r₁ r₂ : ℕ → ℝ} (hr₁ : IsValidRoundingRule r₁)
    (hrr : ∀ f, r₂ f ≤ r₁ f) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq : q₁ ≤ q₂) :
    slideRuleSeats r₁ q₁ ≤ slideRuleSeats r₂ q₂ := by
  have h1 : slideRuleSeats r₁ q₁ ≤ slideRuleSeats r₁ q₂ :=
    slideRuleSeats_mono_quota hr₁ hq₁ hq
  refine le_trans h1 ?_
  simp only [slideRuleSeats_def]
  split_ifs with h1' h2' h2'
  · exact le_rfl
  · exact Nat.le_succ _
  · linarith [hrr ⌊q₂⌋₊]
  · exact le_rfl

/-- Bounds on `slideRuleSeats r q` for a valid rounding rule: if $f \le q < f + 1$, then
`slideRuleSeats r q` is either $f$ or $f + 1$. -/
lemma slideRuleSeats_mem_pair {r : ℕ → ℝ} {q : ℝ} {f : ℕ}
    (hq1 : (f : ℝ) ≤ q) (hq2 : q < f + 1) :
    slideRuleSeats r q = f ∨ slideRuleSeats r q = f + 1 := by
  rw [slideRuleSeats_eq_of_mem_Ico hq1 hq2]
  split_ifs <;> simp

/-- Adams' rounding rule $r_{-\infty}(f) = f$. -/
noncomputable def adamsRule (f : ℕ) : ℝ := (f : ℝ)

lemma adamsRule_def (f : ℕ) : adamsRule f = (f : ℝ) := by rfl

/-- Huntington–Hill rounding rule $r_{-2}(f) = \sqrt{f(f+1)}$. -/
noncomputable def huntingtonHillRule (f : ℕ) : ℝ := Real.sqrt ((f : ℝ) * (f + 1))

lemma huntingtonHillRule_def (f : ℕ) :
    huntingtonHillRule f = Real.sqrt ((f : ℝ) * (f + 1)) := by rfl

/-- Dean's rounding rule $r_{\mathrm{Dean}}(f) = \frac{2f(f+1)}{2f+1}$. -/
noncomputable def deanRule (f : ℕ) : ℝ := 2 * (f : ℝ) * (f + 1) / (2 * f + 1)

lemma deanRule_def (f : ℕ) : deanRule f = 2 * (f : ℝ) * (f + 1) / (2 * f + 1) := by rfl

/-- Webster's rounding rule $r_1(f) = f + \frac{1}{2}$. -/
noncomputable def websterRule (f : ℕ) : ℝ := (f : ℝ) + 1 / 2

lemma websterRule_def (f : ℕ) : websterRule f = (f : ℝ) + 1 / 2 := by rfl

/-- Jefferson's rounding rule $r_\infty(f) = f + 1$. -/
noncomputable def jeffersonRule (f : ℕ) : ℝ := (f : ℝ) + 1

lemma jeffersonRule_def (f : ℕ) : jeffersonRule f = (f : ℝ) + 1 := by rfl

lemma isValidRoundingRule_adams : IsValidRoundingRule adamsRule := by
  intro f
  rw [adamsRule_def]
  exact ⟨le_rfl, by linarith⟩

lemma isValidRoundingRule_huntingtonHill : IsValidRoundingRule huntingtonHillRule := by
  intro f
  rw [huntingtonHillRule_def]
  refine ⟨?_, ?_⟩
  · nth_rw 1 [← Real.sqrt_sq (Nat.cast_nonneg f)]
    apply Real.sqrt_le_sqrt
    nlinarith [Nat.cast_nonneg (α := ℝ) f]
  · nth_rw 2 [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (f : ℝ) + 1)]
    apply Real.sqrt_le_sqrt
    nlinarith [Nat.cast_nonneg (α := ℝ) f]

lemma isValidRoundingRule_dean : IsValidRoundingRule deanRule := by
  intro f
  rw [deanRule_def]
  have hf : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have hden : (0 : ℝ) < 2 * f + 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hden]; nlinarith
  · rw [div_le_iff₀ hden]; nlinarith

lemma isValidRoundingRule_webster : IsValidRoundingRule websterRule := by
  intro f
  rw [websterRule_def]
  exact ⟨by linarith, by linarith⟩

lemma isValidRoundingRule_jefferson : IsValidRoundingRule jeffersonRule := by
  intro f
  rw [jeffersonRule_def]
  exact ⟨by linarith, le_rfl⟩

/-- Closed-form floor formula for Webster rounding: for any $q \ge 0$,
`slideRuleSeats websterRule q = ⌊q + 1 / 2⌋₊`. -/
theorem slideRuleSeats_webster_eq_floor {q : ℝ} (hq : 0 ≤ q) :
    slideRuleSeats websterRule q = ⌊q + 1 / 2⌋₊ := by
  have hn1 : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le hq
  have hn2 : q < (⌊q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one q
  rw [slideRuleSeats_def, websterRule_def]
  split_ifs with hlt
  · rw [eq_comm, Nat.floor_eq_iff (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · have hge : (⌊q⌋₊ : ℝ) + 1 / 2 ≤ q := not_lt.mp hlt
    rw [eq_comm, Nat.floor_eq_iff (by linarith)]
    push_cast
    exact ⟨by linarith, by linarith⟩

/-- Closed-form floor formula for Jefferson rounding: for every $q \in \mathbb{R}$,
`slideRuleSeats jeffersonRule q = ⌊q⌋₊`. -/
theorem slideRuleSeats_jefferson_eq_floor (q : ℝ) :
    slideRuleSeats jeffersonRule q = ⌊q⌋₊ := by
  rw [slideRuleSeats_def, jeffersonRule_def]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_floor_add_one q) h)

/-- An apportionment method `seats S v D c` (taking a finite set of states `S`, a population
profile `v : ι → ℝ`, a divisor `D > 0`, and a state `c`) is immune to the New States paradox if
adding or removing states while holding `D` and the populations of remaining states fixed never
changes the seat allotment of any existing state. -/
def ImmuneToNewStatesParadox {ι : Type*}
    (seats : Finset ι → (ι → ℝ) → ℝ → ι → ℕ) : Prop :=
  ∀ (S₁ S₂ : Finset ι) (v₁ v₂ : ι → ℝ) (D : ℝ) (c : ι),
    0 < D → c ∈ S₁ → c ∈ S₂ → (∀ d, d ∈ S₁ → d ∈ S₂ → v₁ d = v₂ d) →
      seats S₁ v₁ D c = seats S₂ v₂ D c

@[simp]
lemma immuneToNewStatesParadox_iff {ι : Type*}
    (seats : Finset ι → (ι → ℝ) → ℝ → ι → ℕ) :
    ImmuneToNewStatesParadox seats ↔
      ∀ (S₁ S₂ : Finset ι) (v₁ v₂ : ι → ℝ) (D : ℝ) (c : ι),
        0 < D → c ∈ S₁ → c ∈ S₂ → (∀ d, d ∈ S₁ → d ∈ S₂ → v₁ d = v₂ d) →
          seats S₁ v₁ D c = seats S₂ v₂ D c :=
  Iff.rfl

/-- An apportionment method `seats S v D c` is immune to the Alabama paradox if decreasing the
divisor `D` (`0 < D₁ ≤ D₂`, corresponding to expanding the House / shifting the State Populations
Ruler to the right) never decreases the number of seats allotted to any state (and hence never
decreases the total number of seats). -/
def ImmuneToAlabamaParadox {ι : Type*}
    (seats : Finset ι → (ι → ℝ) → ℝ → ι → ℕ) : Prop :=
  ∀ (S : Finset ι) (v : ι → ℝ) (D₁ D₂ : ℝ),
    0 < D₁ → D₁ ≤ D₂ → (∀ c ∈ S, 0 < v c) →
      (∀ c ∈ S, seats S v D₂ c ≤ seats S v D₁ c) ∧
      ∑ c ∈ S, seats S v D₂ c ≤ ∑ c ∈ S, seats S v D₁ c

@[simp]
lemma immuneToAlabamaParadox_iff {ι : Type*}
    (seats : Finset ι → (ι → ℝ) → ℝ → ι → ℕ) :
    ImmuneToAlabamaParadox seats ↔
      ∀ (S : Finset ι) (v : ι → ℝ) (D₁ D₂ : ℝ),
        0 < D₁ → D₁ ≤ D₂ → (∀ c ∈ S, 0 < v c) →
          (∀ c ∈ S, seats S v D₂ c ≤ seats S v D₁ c) ∧
          ∑ c ∈ S, seats S v D₂ c ≤ ∑ c ∈ S, seats S v D₁ c :=
  Iff.rfl

/-- Seat assignment induced by a $D$-dependent rounding-mark rule $r : \mathbb{N} \to \mathbb{R}
\to \mathbb{R}$ (independent of the population profile $v$). -/
noncomputable def slideRuleMethod {ι : Type*} (r : ℕ → ℝ → ℝ)
    (_S : Finset ι) (v : ι → ℝ) (D : ℝ) (c : ι) : ℕ :=
  slideRuleSeats (fun f ↦ r f D) (quota (v c) D)

lemma slideRuleMethod_def {ι : Type*} (r : ℕ → ℝ → ℝ)
    (S : Finset ι) (v : ι → ℝ) (D : ℝ) (c : ι) :
    slideRuleMethod r S v D c = slideRuleSeats (fun f ↦ r f D) (quota (v c) D) := by rfl

/-- **Slide-rule paradox immunity theorem (Section 3, lines 86–90)**:
If $r(f, D)$ is a valid rounding-mark rule for every $D > 0$ that does not depend on the
population profile $\{v\}$ and satisfies $D_1 \cdot r(f, D_1) \le D_2 \cdot r(f, D_2)$ whenever
$0 < D_1 \le D_2$, then `slideRuleMethod r` is immune to both the New States paradox and the
Alabama paradox. -/
theorem slideRule_immune_to_paradoxes {ι : Type*} {r : ℕ → ℝ → ℝ}
    (_hr_valid : ∀ D > 0, IsValidRoundingRule (fun f ↦ r f D))
    (hr_mono : ∀ (f : ℕ) {D₁ D₂ : ℝ}, 0 < D₁ → D₁ ≤ D₂ → D₁ * r f D₁ ≤ D₂ * r f D₂) :
    ImmuneToNewStatesParadox (slideRuleMethod (ι := ι) r) ∧
    ImmuneToAlabamaParadox (slideRuleMethod (ι := ι) r) := by
  refine ⟨?_, ?_⟩
  · intro S₁ S₂ v₁ v₂ D c _ hc₁ hc₂ hv
    have hvc : v₁ c = v₂ c := hv c hc₁ hc₂
    simp [slideRuleMethod_def, quota_def, hvc]
  · intro S v D₁ D₂ hD₁ hD hpos
    have hD₂ : 0 < D₂ := lt_of_lt_of_le hD₁ hD
    have hstate : ∀ c ∈ S, slideRuleMethod r S v D₂ c ≤ slideRuleMethod r S v D₁ c := by
      intro c hc
      have hvc : 0 < v c := hpos c hc
      have hq_le : v c / D₂ ≤ v c / D₁ := div_le_div_of_nonneg_left hvc.le hD₁ hD
      have hn_le : ⌊v c / D₂⌋₊ ≤ ⌊v c / D₁⌋₊ := Nat.floor_mono hq_le
      simp only [slideRuleMethod_def, slideRuleSeats_def, quota_def]
      by_cases hEq : ⌊v c / D₂⌋₊ = ⌊v c / D₁⌋₊
      · rw [hEq]
        split_ifs with h2 h1 h1
        · exact le_rfl
        · exact Nat.le_succ _
        · exfalso
          have h2' : r ⌊v c / D₁⌋₊ D₂ ≤ v c / D₂ := not_lt.mp h2
          have h1' : v c / D₁ < r ⌊v c / D₁⌋₊ D₁ := h1
          have hmul2 : D₂ * r ⌊v c / D₁⌋₊ D₂ ≤ v c := by
            rw [mul_comm]; exact (le_div_iff₀ hD₂).mp h2'
          have hmul1 : v c < D₁ * r ⌊v c / D₁⌋₊ D₁ := by
            rw [mul_comm]; exact (div_lt_iff₀ hD₁).mp h1'
          linarith [hr_mono ⌊v c / D₁⌋₊ hD₁ hD]
        · exact le_rfl
      · have hlt_n : ⌊v c / D₂⌋₊ + 1 ≤ ⌊v c / D₁⌋₊ := by omega
        split_ifs <;> omega
    exact ⟨hstate, sum_le_sum hstate⟩

/-- **Smooth Alabama-paradox criterion (Section 3, line 90 & Section 9, lines 219–233)**:
If for each $f \in \mathbb{N}$, $D \mapsto D \cdot r(f, D)$ is differentiable on $(0, \infty)$ with
nonnegative derivative $\frac{d}{dD}(D \cdot r(f, D)) \ge 0$, then $D \mapsto D \cdot r(f, D)$ is
monotone on $(0, \infty)$ and hence `slideRuleMethod r` is immune to both paradoxes. -/
theorem smooth_slideRule_immune_to_paradoxes {ι : Type*} {r : ℕ → ℝ → ℝ}
    (hr_valid : ∀ D > 0, IsValidRoundingRule (fun f ↦ r f D))
    (hr_diff : ∀ f : ℕ, DifferentiableOn ℝ (fun D ↦ D * r f D) (Set.Ioi 0))
    (hr_deriv : ∀ (f : ℕ) {D : ℝ}, 0 < D → 0 ≤ deriv (fun x ↦ x * r f x) D) :
    ImmuneToNewStatesParadox (slideRuleMethod (ι := ι) r) ∧
    ImmuneToAlabamaParadox (slideRuleMethod (ι := ι) r) := by
  refine slideRule_immune_to_paradoxes hr_valid ?_
  intro f D₁ D₂ hD₁ hD
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (hr_diff f).continuousOn
    ((hr_diff f).mono interior_subset) ?_ hD₁ (lt_of_lt_of_le hD₁ hD) hD
  intro D hD'
  exact hr_deriv f (by simpa [interior_Ioi] using hD')

/-- Log-derivative form of the smooth Alabama-paradox criterion: when $r(D) > 0$ has derivative
$r'$ at $D > 0$ satisfying $\frac{D}{r(D)} r' \ge -1$ (i.e. $\frac{d\log r}{d\log D} \ge -1$),
$x \mapsto x \cdot r(x)$ has nonnegative derivative $r(D) + D \cdot r' \ge 0$ at $D$. -/
lemma hasDerivAt_mul_nonneg_of_log_deriv_ge_neg_one {r : ℝ → ℝ} {D r' : ℝ}
    (hD : 0 < D) (hr : 0 < r D) (hderiv : HasDerivAt r r' D)
    (hlog : -1 ≤ D / r D * r') :
    HasDerivAt (fun x ↦ x * r x) (1 * r D + D * r') D ∧ 0 ≤ 1 * r D + D * r' := by
  refine ⟨(hasDerivAt_id D).mul hderiv, ?_⟩
  have hmul : -r D ≤ D * r' := by
    have h1 := mul_le_mul_of_nonneg_left hlog hr.le
    have h2 : r D * (D / r D * r') = D * r' := by field_simp [hr.ne']
    linarith
  linarith

/-- **Log-derivative paradox immunity criterion (Section 3, line 90 & Section 9, Eq. 11)**:
If $r(f, D) > 0$ is differentiable with respect to $D > 0$ and satisfies
$\frac{D}{r(f, D)} \frac{\partial r}{\partial D} \ge -1$ for all $D > 0$, then
`slideRuleMethod r` is immune to both paradoxes. -/
theorem logDeriv_slideRule_immune_to_paradoxes {ι : Type*} {r : ℕ → ℝ → ℝ} {r' : ℕ → ℝ → ℝ}
    (hr_valid : ∀ D > 0, IsValidRoundingRule (fun f ↦ r f D))
    (hr_pos : ∀ (f : ℕ) {D : ℝ}, 0 < D → 0 < r f D)
    (hr_deriv : ∀ (f : ℕ) {D : ℝ}, 0 < D → HasDerivAt (fun x ↦ r f x) (r' f D) D)
    (hr_log : ∀ (f : ℕ) {D : ℝ}, 0 < D → -1 ≤ D / r f D * r' f D) :
    ImmuneToNewStatesParadox (slideRuleMethod (ι := ι) r) ∧
    ImmuneToAlabamaParadox (slideRuleMethod (ι := ι) r) := by
  refine smooth_slideRule_immune_to_paradoxes hr_valid ?_ ?_
  · intro f D hD
    exact ((hasDerivAt_id D).mul (hr_deriv f hD)).differentiableAt.differentiableWithinAt
  · intro f D hD
    have hd := hasDerivAt_mul_nonneg_of_log_deriv_ge_neg_one hD (hr_pos f hD)
      (hr_deriv f hD) (hr_log f hD)
    rw [hd.1.deriv]
    exact hd.2

/-- **Divisor methods avoid both paradoxes (Section 3, line 90)**:
Every valid divisor-method rounding rule $r : \mathbb{N} \to \mathbb{R}$ (independent of $D$
and $\{v\}$) yields a method immune to both the New States paradox and the Alabama paradox. -/
theorem divisorMethod_immune_to_paradoxes {ι : Type*} {r : ℕ → ℝ}
    (hr : IsValidRoundingRule r) :
    ImmuneToNewStatesParadox (slideRuleMethod (ι := ι) (fun f _ ↦ r f)) ∧
    ImmuneToAlabamaParadox (slideRuleMethod (ι := ι) (fun f _ ↦ r f)) := by
  refine slideRule_immune_to_paradoxes (fun _ _ ↦ hr) ?_
  intro f D₁ D₂ _ hD
  exact mul_le_mul_of_nonneg_right hD (le_trans (Nat.cast_nonneg f) (hr f).1)

/-- **Figure 1 / Section 3 concrete slide-rule example (lines 73 & 82)**:
With half-integer rounding (`websterRule`), states of populations $300, 400, 500$ receive
$3, 4, 5$ seats at $D = 100$ and $2, 3, 4$ seats at $D = 130$. -/
theorem slideRule_fig1_example :
    slideRuleSeats websterRule (quota 300 100) = 3 ∧
    slideRuleSeats websterRule (quota 400 100) = 4 ∧
    slideRuleSeats websterRule (quota 500 100) = 5 ∧
    slideRuleSeats websterRule (quota 300 130) = 2 ∧
    slideRuleSeats websterRule (quota 400 130) = 3 ∧
    slideRuleSeats websterRule (quota 500 130) = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [slideRuleSeats_eq_of_mem_Ico (f := 3)] <;> norm_num [quota_def, websterRule_def]
  · rw [slideRuleSeats_eq_of_mem_Ico (f := 4)] <;> norm_num [quota_def, websterRule_def]
  · rw [slideRuleSeats_eq_of_mem_Ico (f := 5)] <;> norm_num [quota_def, websterRule_def]
  · rw [slideRuleSeats_eq_of_mem_Ico (f := 2)] <;> norm_num [quota_def, websterRule_def]
  · rw [slideRuleSeats_eq_of_mem_Ico (f := 3)] <;> norm_num [quota_def, websterRule_def]
  · rw [slideRuleSeats_eq_of_mem_Ico (f := 3)] <;> norm_num [quota_def, websterRule_def]

end Papers.arxiv_2201_11787
