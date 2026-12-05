module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei, "Interval valued
   $(\alpha,\beta)$-fuzzy hyperideals in Krasner $(m,n)$-hyperrings", arXiv:2208.14190 (v1),
   https://arxiv.org/abs/2208.14190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.IntervalTruth
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.NormNum

/-!
# Interval Numbers $D[0, 1]$ and Interval-Valued Fuzzy Sets

Paper-specific API for Zadeh's interval numbers $D[0, 1]$ and interval-valued fuzzy sets built on
canonical `FuzzySet.UnitIntervalTruth` and `FuzzySet.IntervalValuedFuzzySet` from
`PaperLib.Logic.ManyValued.IntervalTruth`, together with fuzzy support, fuzzy interval values
$F(x; \tilde{s})$, indexed relations `FuzzyRelationKind` / `evalFuzzyRel` ($\in$, $q$,
$\in \vee q$, $\in \wedge q$, $\overline{\in}$, $\overline{\in \vee q}$), level subsets
$F(\mathcal{A}; \tilde{s})$, properness, level-family equivalence, and characteristic fuzzy
sets $\chi_S$.

## Source correspondence (`main.tex`, `arXiv:2208.14190v1`)
- Section 2 (lines 244–309): `fuzzySupport`, `IntervalNumber`, `IntervalFuzzySet`, `halfInterval`,
  `scaleInterval`, `fuzzyIntervalValue`, `memIntervalFuzzy`, `qCoincident`, `memOrQ`, `memAndQ`,
  `notMemIntervalFuzzy`, `notMemOrQ`.
- Section 3 (lines 375–388, 418–420): `FuzzyRelationKind`, `evalFuzzyRel`, `levelSubset`,
  `IsProperIntervalFuzzySet`, `AreEquivalentIntervalFuzzySets`, `chiIntervalFuzzy`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2208_14190

open unitInterval

/-! ### Section 1: Canonical Interval Numbers $D[0, 1]$ and Endpoint Helpers -/

/-- Zadeh's interval numbers `D[0, 1]`, instantiated on `FuzzySet.UnitIntervalTruth`. -/
abbrev IntervalNumber : Type := FuzzySet.UnitIntervalTruth

/-- Interval-valued fuzzy sets `A : R → D[0, 1]` on `FuzzySet.IntervalValuedFuzzySet`. -/
abbrev IntervalFuzzySet (R : Type*) := FuzzySet.IntervalValuedFuzzySet R

/-- Standard interval complementation `1 - x̃ = [1 - x⁺, 1 - x⁻]` on `D[0, 1]`. -/
noncomputable abbrev intervalNeg (x : IntervalNumber) : IntervalNumber :=
  FuzzySet.IntervalTruth.unitCompl x

namespace IntervalNumber

/-- Construct an `IntervalNumber` from reals `a, b` with `0 ≤ a`, `a ≤ b`, `b ≤ 1`. -/
def ofReal (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalNumber where
  lower := ⟨a, ha, hab.trans hb⟩
  upper := ⟨b, ha.trans hab, hb⟩
  lower_le_upper := Subtype.mk_le_mk.mpr hab

/-- Definitional unfolding of `ofReal`. -/
lemma ofReal_def (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ofReal a b ha hab hb =
      ⟨⟨a, ha, hab.trans hb⟩, ⟨b, ha.trans hab, hb⟩, Subtype.mk_le_mk.mpr hab⟩ := by rfl

/-- Lower real endpoint of `ofReal`. -/
@[simp] lemma ofReal_lower_coe (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ((ofReal a b ha hab hb).lower : ℝ) = a := by rfl

/-- Upper real endpoint of `ofReal`. -/
@[simp] lemma ofReal_upper_coe (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ((ofReal a b ha hab hb).upper : ℝ) = b := by rfl

/-- Point interval `[a, a]` for `a : unitInterval`, via `FuzzySet.IntervalTruth.pure`. -/
abbrev point (a : unitInterval) : IntervalNumber := FuzzySet.IntervalTruth.pure a

/-- Lower endpoint of `point a`. -/
lemma point_lower (a : unitInterval) : (point a).lower = a := FuzzySet.IntervalTruth.lower_pure a

/-- Upper endpoint of `point a`. -/
lemma point_upper (a : unitInterval) : (point a).upper = a := FuzzySet.IntervalTruth.upper_pure a

/-- Real-valued characterization of `≤` on `IntervalNumber`. -/
lemma le_iff_coe {x y : IntervalNumber} :
    x ≤ y ↔ (x.lower : ℝ) ≤ (y.lower : ℝ) ∧ (x.upper : ℝ) ≤ (y.upper : ℝ) :=
  FuzzySet.IntervalTruth.le_iff

/-- Strict order characterization via endpoints on `IntervalNumber`. -/
lemma lt_iff_endpoints {x y : IntervalNumber} :
    x < y ↔ x ≤ y ∧ (x.lower < y.lower ∨ x.upper < y.upper) := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨hle, hne⟩ ↦ ⟨hle, ?_⟩, fun ⟨hle, hlt⟩ ↦ ⟨hle, ?_⟩⟩
  · by_contra hnot
    push Not at hnot
    have hle' := FuzzySet.IntervalTruth.le_iff.mp hle
    exact hne (FuzzySet.IntervalTruth.ext (le_antisymm hle'.1 hnot.1) (le_antisymm hle'.2 hnot.2))
  · intro heq
    rcases hlt with h1 | h2
    · exact ne_of_lt h1 (congrArg FuzzySet.IntervalTruth.lower heq)
    · exact ne_of_lt h2 (congrArg FuzzySet.IntervalTruth.upper heq)

/-- Characterization of `x ≠ ⊥` on `IntervalNumber`. -/
lemma ne_bot_iff {x : IntervalNumber} : x ≠ ⊥ ↔ (0 : ℝ) < (x.upper : ℝ) := by
  refine ⟨fun hne ↦ ?_, fun hpos heq ↦ ?_⟩
  · by_contra hle
    push Not at hle
    have hu0 : (x.upper : ℝ) = 0 := le_antisymm hle x.upper.2.1
    have hlu : (x.lower : ℝ) ≤ (x.upper : ℝ) := x.lower_le_upper
    have hl0 : (x.lower : ℝ) = 0 := le_antisymm (hlu.trans hle) x.lower.2.1
    exact hne (FuzzySet.IntervalTruth.ext (Subtype.ext hl0) (Subtype.ext hu0))
  · rw [heq] at hpos; exact lt_irrefl _ hpos

/-- The infimum of two non-bottom interval numbers is non-bottom. -/
lemma inf_ne_bot {x y : IntervalNumber} (hx : x ≠ ⊥) (hy : y ≠ ⊥) : x ⊓ y ≠ ⊥ := by
  rw [ne_bot_iff] at hx hy ⊢; rw [FuzzySet.IntervalTruth.upper_inf]; exact lt_min hx hy

/-- The finite infimum of a nonempty family of non-bottom interval numbers is non-bottom. -/
lemma inf'_ne_bot {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {s : ι → IntervalNumber} (hs : ∀ i ∈ S, s i ≠ ⊥) : S.inf' hS s ≠ ⊥ :=
  Finset.inf'_induction (p := (· ≠ ⊥)) hS s (fun _ ha _ hb ↦ inf_ne_bot ha hb) hs

/-- The finite supremum of a nonempty family of non-bottom interval numbers is non-bottom. -/
lemma sup'_ne_bot {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {t : ι → IntervalNumber} (ht : ∀ i ∈ S, t i ≠ ⊥) : S.sup' hS t ≠ ⊥ := by
  rcases hS with ⟨i₀, hi₀⟩
  intro hbot
  have hle : t i₀ ≤ S.sup' ⟨i₀, hi₀⟩ t := Finset.le_sup' t hi₀
  rw [hbot, le_bot_iff] at hle
  exact ht i₀ hi₀ hle

/-- Lower endpoint of a nonempty finite infimum of interval numbers. -/
lemma inf'_lower_eq {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (s : ι → IntervalNumber) : (S.inf' hS s).lower = S.inf' hS (fun i ↦ (s i).lower) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' hS _ fun i hi ↦ (FuzzySet.IntervalTruth.le_iff.mp (Finset.inf'_le s hi)).1
  · exact Finset.inf'_induction
      (p := fun x : IntervalNumber ↦ S.inf' hS (fun i ↦ (s i).lower) ≤ x.lower) hS s
      (fun _ ha _ hb ↦ by rw [FuzzySet.IntervalTruth.lower_inf]; exact le_inf ha hb)
      (fun i hi ↦ Finset.inf'_le (fun j ↦ (s j).lower) hi)

/-- Upper endpoint of a nonempty finite infimum of interval numbers. -/
lemma inf'_upper_eq {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (s : ι → IntervalNumber) : (S.inf' hS s).upper = S.inf' hS (fun i ↦ (s i).upper) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' hS _ fun i hi ↦ (FuzzySet.IntervalTruth.le_iff.mp (Finset.inf'_le s hi)).2
  · exact Finset.inf'_induction
      (p := fun x : IntervalNumber ↦ S.inf' hS (fun i ↦ (s i).upper) ≤ x.upper) hS s
      (fun _ ha _ hb ↦ by rw [FuzzySet.IntervalTruth.upper_inf]; exact le_inf ha hb)
      (fun i hi ↦ Finset.inf'_le (fun j ↦ (s j).upper) hi)

end IntervalNumber

/-! ### Section 2: Midpoint, Scalar Multiplication, Negation, and Quasi-Coincidence Sums -/

/-- The midpoint interval number `[1/2, 1/2] ∈ D[0, 1]`. -/
noncomputable def halfInterval : IntervalNumber :=
  IntervalNumber.ofReal (1 / 2) (1 / 2) (by norm_num) le_rfl (by norm_num)

/-- Definitional unfolding of `halfInterval`. -/
lemma halfInterval_def :
    halfInterval =
      IntervalNumber.ofReal (1 / 2) (1 / 2) (by norm_num) le_rfl (by norm_num) := by rfl

/-- Lower real endpoint of `halfInterval`. -/
@[simp] lemma halfInterval_lower_coe : (halfInterval.lower : ℝ) = 1 / 2 := by rfl

/-- Upper real endpoint of `halfInterval`. -/
@[simp] lemma halfInterval_upper_coe : (halfInterval.upper : ℝ) = 1 / 2 := by rfl

/-- The midpoint `[1/2, 1/2]` is distinct from `⊥ = [0, 0]`. -/
lemma halfInterval_ne_bot : halfInterval ≠ ⊥ :=
  IntervalNumber.ne_bot_iff.mpr (by rw [halfInterval_upper_coe]; norm_num)

/-- Strict inequality `⊥ < [1/2, 1/2]` in `D[0, 1]`. -/
lemma bot_lt_halfInterval : (⊥ : IntervalNumber) < halfInterval :=
  IntervalNumber.lt_iff_endpoints.mpr
    ⟨bot_le, Or.inl (by change (0 : ℝ) < (halfInterval.lower : ℝ); norm_num)⟩

/-- Strict inequality `[1/2, 1/2] < ⊤` in `D[0, 1]`. -/
lemma halfInterval_lt_top : halfInterval < (⊤ : IntervalNumber) :=
  IntervalNumber.lt_iff_endpoints.mpr
    ⟨le_top, Or.inl (by change (halfInterval.lower : ℝ) < (1 : ℝ); norm_num)⟩

/-- Interval complementation fixes the midpoint `[1/2, 1/2]`. -/
@[simp] lemma intervalNeg_halfInterval : intervalNeg halfInterval = halfInterval := by
  apply FuzzySet.IntervalTruth.ext <;> apply Subtype.ext
  · rw [FuzzySet.IntervalTruth.coe_lower_unitCompl, halfInterval_upper_coe, halfInterval_lower_coe]
    norm_num
  · rw [FuzzySet.IntervalTruth.coe_upper_unitCompl, halfInterval_lower_coe, halfInterval_upper_coe]
    norm_num

/-- Scalar multiplication `k * x̃ = [k * x⁻, k * x⁺]` on `IntervalNumber` for `k : unitInterval`. -/
def scaleInterval (k : unitInterval) (x : IntervalNumber) : IntervalNumber where
  lower := ⟨(k : ℝ) * (x.lower : ℝ), mul_nonneg k.2.1 x.lower.2.1,
    (mul_le_mul_of_nonneg_left x.lower.2.2 k.2.1).trans ((mul_one (k : ℝ)).trans_le k.2.2)⟩
  upper := ⟨(k : ℝ) * (x.upper : ℝ), mul_nonneg k.2.1 x.upper.2.1,
    (mul_le_mul_of_nonneg_left x.upper.2.2 k.2.1).trans ((mul_one (k : ℝ)).trans_le k.2.2)⟩
  lower_le_upper := Subtype.mk_le_mk.mpr (mul_le_mul_of_nonneg_left x.lower_le_upper k.2.1)

/-- Lower real endpoint of `scaleInterval`. -/
@[simp] lemma scaleInterval_lower_coe (k : unitInterval) (x : IntervalNumber) :
    ((scaleInterval k x).lower : ℝ) = (k : ℝ) * (x.lower : ℝ) := by rfl

/-- Upper real endpoint of `scaleInterval`. -/
@[simp] lemma scaleInterval_upper_coe (k : unitInterval) (x : IntervalNumber) :
    ((scaleInterval k x).upper : ℝ) = (k : ℝ) * (x.upper : ℝ) := by rfl

/-- Componentwise order condition `x̃ + ỹ > [1, 1]` on `D[0, 1]`. -/
def intervalAddGtOne (x y : IntervalNumber) : Prop :=
  1 ≤ (x.lower : ℝ) + (y.lower : ℝ) ∧ 1 < (x.upper : ℝ) + (y.upper : ℝ)

/-- Definitional unfolding of `intervalAddGtOne`. -/
lemma intervalAddGtOne_def (x y : IntervalNumber) :
    intervalAddGtOne x y =
      (1 ≤ (x.lower : ℝ) + (y.lower : ℝ) ∧ 1 < (x.upper : ℝ) + (y.upper : ℝ)) := by rfl

/-- Strong componentwise condition `1 < x⁻ + y⁻` (so both endpoints exceed `1`). -/
def intervalAddStrictGtOne (x y : IntervalNumber) : Prop := 1 < (x.lower : ℝ) + (y.lower : ℝ)

/-- Definitional unfolding of `intervalAddStrictGtOne`. -/
lemma intervalAddStrictGtOne_def (x y : IntervalNumber) :
    intervalAddStrictGtOne x y = (1 < (x.lower : ℝ) + (y.lower : ℝ)) := by rfl

/-- `intervalAddStrictGtOne` implies `intervalAddGtOne`. -/
lemma intervalAddStrictGtOne.toIntervalAddGtOne {x y : IntervalNumber}
    (h : intervalAddStrictGtOne x y) : intervalAddGtOne x y :=
  ⟨le_of_lt h, lt_of_lt_of_le h (add_le_add x.lower_le_upper y.lower_le_upper)⟩

/-! ### Section 3: Fuzzy Support, Fuzzy Interval Values, and Indexed Relations -/

/-- Support `supp(μ) = {a ∈ R | μ(a) ≠ 0}` of a `[0, 1]`-valued fuzzy subset `μ` of `R`. -/
def fuzzySupport {R : Type*} (μ : FuzzySet.LFuzzySet unitInterval R) : Set R := {a : R | μ a ≠ 0}

/-- Definitional unfolding of `fuzzySupport`. -/
lemma fuzzySupport_def {R : Type*} (μ : FuzzySet.LFuzzySet unitInterval R) :
    fuzzySupport μ = {a : R | μ a ≠ 0} := by rfl

/-- Membership characterization for `fuzzySupport`. -/
@[simp] lemma mem_fuzzySupport_iff {R : Type*} {μ : FuzzySet.LFuzzySet unitInterval R} {a : R} :
    a ∈ fuzzySupport μ ↔ μ a ≠ 0 := Iff.rfl

/-- Fuzzy interval value `F(x; s̃)` taking `s̃` at `x` and `⊥ = [0, 0]` elsewhere. -/
noncomputable def fuzzyIntervalValue {R : Type*} (x : R) (s : IntervalNumber) :
    IntervalFuzzySet R :=
  ⟨fun y ↦ by classical exact if y = x then s else ⊥⟩

/-- Definitional unfolding of `fuzzyIntervalValue`. -/
lemma fuzzyIntervalValue_def {R : Type*} (x : R) (s : IntervalNumber) :
    fuzzyIntervalValue x s = ⟨fun y ↦ by classical exact if y = x then s else ⊥⟩ := by rfl

/-- Evaluation of `fuzzyIntervalValue x s` at `x` gives `s`. -/
@[simp] lemma fuzzyIntervalValue_apply_self {R : Type*} (x : R) (s : IntervalNumber) :
    fuzzyIntervalValue x s x = s := by classical simp [fuzzyIntervalValue_def]

/-- Evaluation of `fuzzyIntervalValue x s` at `y ≠ x` gives `⊥`. -/
@[simp] lemma fuzzyIntervalValue_apply_of_ne {R : Type*} {x y : R} (hyx : y ≠ x)
    (s : IntervalNumber) : fuzzyIntervalValue x s y = ⊥ := by
  classical simp [fuzzyIntervalValue_def, hyx]

/-- Membership relation `F(x; s̃) ∈ A`: `s̃ ≤ A x`. -/
def memIntervalFuzzy {R : Type*} (x : R) (s : IntervalNumber) (A : IntervalFuzzySet R) : Prop :=
  s ≤ A x
/-- Definitional unfolding of `memIntervalFuzzy`. -/
lemma memIntervalFuzzy_def {R : Type*} (x : R) (s : IntervalNumber) (A : IntervalFuzzySet R) :
    memIntervalFuzzy x s A = (s ≤ A x) := by rfl
/-- Characterization of `memIntervalFuzzy`. -/
@[simp, grind =] lemma memIntervalFuzzy_iff {R : Type*} {x : R} {s : IntervalNumber}
    {A : IntervalFuzzySet R} : memIntervalFuzzy x s A ↔ s ≤ A x := Iff.rfl

/-- Quasi-coincidence relation `F(x; s̃) q A`: `A x + s̃ > [1, 1]`. -/
def qCoincident {R : Type*} (x : R) (s : IntervalNumber) (A : IntervalFuzzySet R) : Prop :=
  intervalAddGtOne (A x) s
/-- Definitional unfolding of `qCoincident`. -/
lemma qCoincident_def {R : Type*} (x : R) (s : IntervalNumber) (A : IntervalFuzzySet R) :
    qCoincident x s A = intervalAddGtOne (A x) s := by rfl
/-- Characterization of `qCoincident`. -/
@[simp, grind =] lemma qCoincident_iff {R : Type*} {x : R} {s : IntervalNumber}
    {A : IntervalFuzzySet R} : qCoincident x s A ↔ intervalAddGtOne (A x) s := Iff.rfl

/-- Combined relation `F(x; s̃) (∈ ∨ q) A`: `F(x; s̃) ∈ A ∨ F(x; s̃) q A`. -/
def memOrQ {R : Type*} (x : R) (s : IntervalNumber) (A : IntervalFuzzySet R) : Prop :=
  memIntervalFuzzy x s A ∨ qCoincident x s A
/-- Definitional unfolding of `memOrQ`. -/
lemma memOrQ_def {R : Type*} (x : R) (s : IntervalNumber) (A : IntervalFuzzySet R) :
    memOrQ x s A = (memIntervalFuzzy x s A ∨ qCoincident x s A) := by rfl
/-- Characterization of `memOrQ`. -/
@[simp, grind =] lemma memOrQ_iff {R : Type*} {x : R} {s : IntervalNumber}
    {A : IntervalFuzzySet R} : memOrQ x s A ↔ memIntervalFuzzy x s A ∨ qCoincident x s A := Iff.rfl

/-- Combined relation `F(x; s̃) (∈ ∧ q) A`: `F(x; s̃) ∈ A ∧ F(x; s̃) q A`. -/
def memAndQ {R : Type*} (x : R) (s : IntervalNumber) (A : IntervalFuzzySet R) : Prop :=
  memIntervalFuzzy x s A ∧ qCoincident x s A
/-- Definitional unfolding of `memAndQ`. -/
lemma memAndQ_def {R : Type*} (x : R) (s : IntervalNumber) (A : IntervalFuzzySet R) :
    memAndQ x s A = (memIntervalFuzzy x s A ∧ qCoincident x s A) := by rfl
/-- Characterization of `memAndQ`. -/
@[simp, grind =] lemma memAndQ_iff {R : Type*} {x : R} {s : IntervalNumber}
    {A : IntervalFuzzySet R} : memAndQ x s A ↔ memIntervalFuzzy x s A ∧ qCoincident x s A := Iff.rfl

/-- Negated membership relation `F(x; s̃) (∈̄) A`: `¬ (F(x; s̃) ∈ A)`. -/
def notMemIntervalFuzzy {R : Type*} (x : R) (s : IntervalNumber) (A : IntervalFuzzySet R) : Prop :=
  ¬ memIntervalFuzzy x s A
/-- Definitional unfolding of `notMemIntervalFuzzy`. -/
lemma notMemIntervalFuzzy_def {R : Type*} (x : R) (s : IntervalNumber) (A : IntervalFuzzySet R) :
    notMemIntervalFuzzy x s A = (¬ memIntervalFuzzy x s A) := by rfl
/-- Characterization of `notMemIntervalFuzzy`. -/
@[simp, grind =] lemma notMemIntervalFuzzy_iff {R : Type*} {x : R} {s : IntervalNumber}
    {A : IntervalFuzzySet R} : notMemIntervalFuzzy x s A ↔ ¬ memIntervalFuzzy x s A := Iff.rfl

/-- Negated combined relation `F(x; s̃) (∈̄ ∨ q̄) A`: `¬ (F(x; s̃) (∈ ∨ q) A)`. -/
def notMemOrQ {R : Type*} (x : R) (s : IntervalNumber) (A : IntervalFuzzySet R) : Prop :=
  ¬ memOrQ x s A
/-- Definitional unfolding of `notMemOrQ`. -/
lemma notMemOrQ_def {R : Type*} (x : R) (s : IntervalNumber) (A : IntervalFuzzySet R) :
    notMemOrQ x s A = (¬ memOrQ x s A) := by rfl
/-- Characterization of `notMemOrQ`. -/
@[simp, grind =] lemma notMemOrQ_iff {R : Type*} {x : R} {s : IntervalNumber}
    {A : IntervalFuzzySet R} : notMemOrQ x s A ↔ ¬ memOrQ x s A := Iff.rfl

/-- The six fuzzy membership and quasi-coincidence relations between `F(x; s̃)` and `A`. -/
inductive FuzzyRelationKind where
  /-- Membership `∈`. -/ | inRel
  /-- Quasi-coincidence `q`. -/ | qRel
  /-- Disjunction `∈ ∨ q`. -/ | inOrQRel
  /-- Conjunction `∈ ∧ q`. -/ | inAndQRel
  /-- Negated membership `∈̄`. -/ | notInRel
  /-- Negated disjunction `∈̄ ∨ q̄`. -/ | notInOrQRel
  deriving DecidableEq, Repr

/-- Evaluate a `FuzzyRelationKind` between `F(x; s)` and `A`. -/
def evalFuzzyRel {R : Type*} (kind : FuzzyRelationKind) (x : R) (s : IntervalNumber)
    (A : IntervalFuzzySet R) : Prop :=
  match kind with
  | .inRel => memIntervalFuzzy x s A
  | .qRel => qCoincident x s A
  | .inOrQRel => memOrQ x s A
  | .inAndQRel => memAndQ x s A
  | .notInRel => notMemIntervalFuzzy x s A
  | .notInOrQRel => notMemOrQ x s A

/-- Definitional unfolding of `evalFuzzyRel`. -/
lemma evalFuzzyRel_def {R : Type*} (kind : FuzzyRelationKind) (x : R) (s : IntervalNumber)
    (A : IntervalFuzzySet R) :
    evalFuzzyRel kind x s A = match kind with
      | .inRel => memIntervalFuzzy x s A | .qRel => qCoincident x s A
      | .inOrQRel => memOrQ x s A | .inAndQRel => memAndQ x s A
      | .notInRel => notMemIntervalFuzzy x s A | .notInOrQRel => notMemOrQ x s A := by rfl
/-- Evaluation of `evalFuzzyRel` at `.inRel`. -/
@[simp, grind =] lemma evalFuzzyRel_inRel {R : Type*} (x : R) (s : IntervalNumber)
    (A : IntervalFuzzySet R) : evalFuzzyRel .inRel x s A ↔ memIntervalFuzzy x s A := Iff.rfl
/-- Evaluation of `evalFuzzyRel` at `.qRel`. -/
@[simp, grind =] lemma evalFuzzyRel_qRel {R : Type*} (x : R) (s : IntervalNumber)
    (A : IntervalFuzzySet R) : evalFuzzyRel .qRel x s A ↔ qCoincident x s A := Iff.rfl
/-- Evaluation of `evalFuzzyRel` at `.inOrQRel`. -/
@[simp, grind =] lemma evalFuzzyRel_inOrQRel {R : Type*} (x : R) (s : IntervalNumber)
    (A : IntervalFuzzySet R) : evalFuzzyRel .inOrQRel x s A ↔ memOrQ x s A := Iff.rfl
/-- Evaluation of `evalFuzzyRel` at `.inAndQRel`. -/
@[simp, grind =] lemma evalFuzzyRel_inAndQRel {R : Type*} (x : R) (s : IntervalNumber)
    (A : IntervalFuzzySet R) : evalFuzzyRel .inAndQRel x s A ↔ memAndQ x s A := Iff.rfl
/-- Evaluation of `evalFuzzyRel` at `.notInRel`. -/
@[simp, grind =] lemma evalFuzzyRel_notInRel {R : Type*} (x : R) (s : IntervalNumber)
    (A : IntervalFuzzySet R) : evalFuzzyRel .notInRel x s A ↔ notMemIntervalFuzzy x s A := Iff.rfl
/-- Evaluation of `evalFuzzyRel` at `.notInOrQRel`. -/
@[simp, grind =] lemma evalFuzzyRel_notInOrQRel {R : Type*} (x : R) (s : IntervalNumber)
    (A : IntervalFuzzySet R) : evalFuzzyRel .notInOrQRel x s A ↔ notMemOrQ x s A := Iff.rfl

/-! ### Section 4: Level Subsets, Properness, Equivalence, and Characteristic Fuzzy Sets -/

/-- The interval-valued level subset `F(A; s̃) = {a ∈ R | s̃ ≤ A a}`, via `weakCut`. -/
def levelSubset {R : Type*} (A : IntervalFuzzySet R) (s : IntervalNumber) : Set R := A.weakCut s

/-- Definitional unfolding of `levelSubset`. -/
lemma levelSubset_def {R : Type*} (A : IntervalFuzzySet R) (s : IntervalNumber) :
    levelSubset A s = A.weakCut s := by rfl

/-- Membership characterization for `levelSubset`. -/
@[simp, grind =] lemma mem_levelSubset_iff {R : Type*} {A : IntervalFuzzySet R}
    {s : IntervalNumber} {a : R} : a ∈ levelSubset A s ↔ s ≤ A a := Iff.rfl

/-- An interval-valued fuzzy set `A` is proper if its image has at least two distinct values. -/
def IsProperIntervalFuzzySet {R : Type*} (A : IntervalFuzzySet R) : Prop := ∃ x y : R, A x ≠ A y

/-- Definitional unfolding of `IsProperIntervalFuzzySet`. -/
lemma isProperIntervalFuzzySet_def {R : Type*} (A : IntervalFuzzySet R) :
    IsProperIntervalFuzzySet A = (∃ x y : R, A x ≠ A y) := by rfl

/-- Characterization of `IsProperIntervalFuzzySet`. -/
@[grind =] lemma isProperIntervalFuzzySet_iff {R : Type*} {A : IntervalFuzzySet R} :
    IsProperIntervalFuzzySet A ↔ ∃ x y : R, A x ≠ A y := Iff.rfl

/-- Two interval-valued fuzzy sets are equivalent if they have the same family of
interval-valued level subsets (`Set.range (levelSubset A₁) = Set.range (levelSubset A₂)`). -/
def AreEquivalentIntervalFuzzySets {R : Type*} (A₁ A₂ : IntervalFuzzySet R) : Prop :=
  Set.range (levelSubset A₁) = Set.range (levelSubset A₂)

/-- Definitional unfolding of `AreEquivalentIntervalFuzzySets`. -/
lemma areEquivalentIntervalFuzzySets_def {R : Type*} (A₁ A₂ : IntervalFuzzySet R) :
    AreEquivalentIntervalFuzzySets A₁ A₂ =
      (Set.range (levelSubset A₁) = Set.range (levelSubset A₂)) := by rfl

/-- Characterization of `AreEquivalentIntervalFuzzySets`. -/
@[grind =] lemma areEquivalentIntervalFuzzySets_iff {R : Type*} {A₁ A₂ : IntervalFuzzySet R} :
    AreEquivalentIntervalFuzzySets A₁ A₂ ↔
      Set.range (levelSubset A₁) = Set.range (levelSubset A₂) := Iff.rfl

/-- Characteristic interval-valued fuzzy set `χ_S` taking `⊤` on `S` and `⊥` outside `S`. -/
noncomputable def chiIntervalFuzzy {R : Type*} (S : Set R) : IntervalFuzzySet R :=
  FuzzySet.LFuzzySet.levelSet ⊤ S

/-- Definitional unfolding of `chiIntervalFuzzy`. -/
lemma chiIntervalFuzzy_def {R : Type*} (S : Set R) :
    chiIntervalFuzzy S = FuzzySet.LFuzzySet.levelSet ⊤ S := by rfl

/-- Evaluation of `chiIntervalFuzzy S` at `x ∈ S` gives `⊤`. -/
@[simp] lemma chiIntervalFuzzy_apply_of_mem {R : Type*} {S : Set R} {x : R} (hx : x ∈ S) :
    chiIntervalFuzzy S x = ⊤ := FuzzySet.LFuzzySet.levelSet_apply_of_mem ⊤ hx

/-- Evaluation of `chiIntervalFuzzy S` at `x ∉ S` gives `⊥`. -/
@[simp] lemma chiIntervalFuzzy_apply_of_notMem {R : Type*} {S : Set R} {x : R} (hx : x ∉ S) :
    chiIntervalFuzzy S x = ⊥ := FuzzySet.LFuzzySet.levelSet_apply_of_notMem ⊤ hx

/-- Characterization of `chiIntervalFuzzy S x = ⊤`. -/
@[simp] lemma chiIntervalFuzzy_eq_top_iff {R : Type*} {S : Set R} {x : R} :
    chiIntervalFuzzy S x = ⊤ ↔ x ∈ S := by by_cases hx : x ∈ S <;> simp [hx]

/-- Characterization of `chiIntervalFuzzy S x = ⊥`. -/
@[simp] lemma chiIntervalFuzzy_eq_bot_iff {R : Type*} {S : Set R} {x : R} :
    chiIntervalFuzzy S x = ⊥ ↔ x ∉ S := by by_cases hx : x ∈ S <;> simp [hx]

/-- Membership criterion from `s ≤ chiIntervalFuzzy S x` when `s ≠ ⊥`. -/
lemma mem_of_le_chiIntervalFuzzy {R : Type*} {S : Set R} {x : R} {s : IntervalNumber}
    (hs : s ≠ ⊥) (hle : s ≤ chiIntervalFuzzy S x) : x ∈ S := by
  by_contra hx
  rw [chiIntervalFuzzy_apply_of_notMem hx, le_bot_iff] at hle
  exact hs hle

end Papers.arxiv_2208_14190

end
