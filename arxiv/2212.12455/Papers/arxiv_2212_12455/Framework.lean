module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Egolf, Stavros Tripakis, "Decoupled
   Fitness Criteria for Reactive Systems", arXiv:2212.12455, https://arxiv.org/abs/2212.12455.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Decoupled Fitness Criteria: Core Semantic Framework

This module formalizes Sections 2, 3.1, 3.2 (conditional representation and Lemma 1), and
Appendix A.2 of Derek Egolf and Stavros Tripakis, *Decoupled Fitness Criteria for Reactive Systems*
(`arXiv:2212.12455`).

## Main definitions

- `Papers.arxiv_2212_12455.multisetCoordSum`: weighted coordinate sum `sum(X, i)` over
  `Multiset (Fin d → ℕ)` (Section 2).
- `Papers.arxiv_2212_12455.AbstractDenotation` and
  `Papers.arxiv_2212_12455.IsAbstractSystem`: abstract denotation of a reactive system as a
  prefix-closed family of finite-trace multisets (Section 2).
- `Papers.arxiv_2212_12455.FitnessVal`, `Papers.arxiv_2212_12455.seqLimit`, and
  `Papers.arxiv_2212_12455.fitnessScore`: the fitness score codomain `ℝ≥0 ∪ {∞, ⊥}` and
  limit-based fitness score `@_f M` (Definition `def_fitnessscore`).
- `Papers.arxiv_2212_12455.DollarSym`, `Papers.arxiv_2212_12455.rateDollar`,
  `Papers.arxiv_2212_12455.avgRate`, `Papers.arxiv_2212_12455.maxRate`, and
  `Papers.arxiv_2212_12455.lexAvgMaxAgg`: rate-of-`$` fitness function and example aggregate
  functions (Definitions `def:income-rate`, `def:avg-rate`, `def:max-rate`, Lexicographic).
- `Papers.arxiv_2212_12455.ScalarArithExpr`, `Papers.arxiv_2212_12455.IsScalarArithFunc`,
  `Papers.arxiv_2212_12455.IsFaithfulRepr`, and `Papers.arxiv_2212_12455.IsConditionalRepr`:
  scalar arithmetic functions and conditional representations of aggregate functions (Section 2,
  Definition `defcondcomposep`).
- `Papers.arxiv_2212_12455.IsFitnessOptimal`: fitness-optimality with respect to a specification
  (Definition `def:optimality`, Appendix A.2).

## Main results

- `Papers.arxiv_2212_12455.avgRate_eq_coordSum_div` and
  `Papers.arxiv_2212_12455.isConditionalRepr_avgRate`: Lemma 1
  (`thm_avg_agg_cond_comp_separable`), proving `@_avg(X) = sum(X, 1) / sum(X, 2)` whenever
  `Ψ_rate(X)` holds.
-/

public section

open Filter Topology

namespace Papers.arxiv_2212_12455

/-! ### Section 2: Multisets and Coordinate Sums -/

/-- Restriction `X|_A` of a multiset `X` to a subset `A ⊆ D` (Section 2): elements outside `A`
have multiplicity `0`, and elements in `A` retain their multiplicity in `X`. -/
noncomputable def multisetRestrict {D : Type*} (X : Multiset D) (A : Set D) : Multiset D :=
  let _ : DecidablePred (· ∈ A) := Classical.decPred (· ∈ A)
  X.filter (· ∈ A)

/-- Multiplicity of `x ∈ A` in the restriction `multisetRestrict X A`. -/
theorem count_multisetRestrict_of_mem {D : Type*} [DecidableEq D] (X : Multiset D) (A : Set D)
    {x : D} (hx : x ∈ A) :
    (multisetRestrict X A).count x = X.count x := by
  unfold multisetRestrict
  exact @Multiset.count_filter_of_pos D _ (· ∈ A) (Classical.decPred (· ∈ A)) x X hx

/-- Multiplicity of `x ∉ A` in the restriction `multisetRestrict X A`. -/
theorem count_multisetRestrict_of_notMem {D : Type*} [DecidableEq D] (X : Multiset D) (A : Set D)
    {x : D} (hx : x ∉ A) :
    (multisetRestrict X A).count x = 0 := by
  unfold multisetRestrict
  exact @Multiset.count_filter_of_neg D _ (· ∈ A) (Classical.decPred (· ∈ A)) x X hx

/-- Exact characterization of the multiset image `f ⊙ X = X.map f` (Section 2): the multiplicity
of `y` in `X.map f` equals the cardinality of `X` restricted to the fiber `{x | f x = y}`. -/
theorem count_map_eq_card_multisetRestrict {D D' : Type*} [DecidableEq D']
    (X : Multiset D) (f : D → D') (y : D') :
    (X.map f).count y = (multisetRestrict X {x | f x = y}).card := by
  classical
  unfold multisetRestrict
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.count_cons, Multiset.filter_cons, Set.mem_ofPred_eq]
    by_cases h : f a = y
    · simp [h, ih, add_comm]
    · have h' : y ≠ f a := Ne.symm h
      simp [h, h', ih]

/-- Cardinality of `multisetRestrict` applied to a `Finset`'s underlying multiset equals the
cardinality of `Finset.filter`. -/
theorem card_multisetRestrict_finset {D : Type*} (s : Finset D) (p : D → Prop) [DecidablePred p] :
    (multisetRestrict s.val {x | p x}).card = (s.filter p).card := by
  unfold multisetRestrict
  rw [Finset.card_def, Finset.filter_val]
  congr 1
  exact @Multiset.filter_congr D (· ∈ {x | p x}) p (Classical.decPred _) _ s.val
    (fun _ _ => Iff.rfl)

/-- The `i`-th coordinate sum `sum(X, i) = ∑_{x ∈_c X} c · x_i` of a multiset over `Fin d → ℕ`
(Section 2). -/
def multisetCoordSum {d : ℕ} (X : Multiset (Fin d → ℕ)) (i : Fin d) : ℕ :=
  (X.map (fun x => x i)).sum

/-- Coordinate sum of a mapped multiset `X.map f`. -/
theorem multisetCoordSum_map {D : Type*} {d : ℕ} (X : Multiset D) (f : D → (Fin d → ℕ))
    (i : Fin d) :
    multisetCoordSum (X.map f) i = (X.map (fun x => f x i)).sum := by
  simp [multisetCoordSum, Multiset.map_map]

/-- Coordinate sum over the image of a `Finset` by `g` then `f`. -/
theorem multisetCoordSum_map_finset {D E : Type*} {d : ℕ} (s : Finset D) (g : D → E)
    (f : E → (Fin d → ℕ)) (i : Fin d) :
    multisetCoordSum ((s.val.map g).map f) i = ∑ x ∈ s, f (g x) i := by
  rw [multisetCoordSum, Multiset.map_map, Multiset.map_map]
  rfl

@[simp]
theorem multisetCoordSum_zero {d : ℕ} (i : Fin d) :
    multisetCoordSum (0 : Multiset (Fin d → ℕ)) i = 0 := by
  simp [multisetCoordSum]

@[simp]
theorem multisetCoordSum_cons {d : ℕ} (x : Fin d → ℕ) (X : Multiset (Fin d → ℕ)) (i : Fin d) :
    multisetCoordSum (x ::ₘ X) i = x i + multisetCoordSum X i := by
  simp [multisetCoordSum]

@[simp]
theorem multisetCoordSum_singleton {d : ℕ} (x : Fin d → ℕ) (i : Fin d) :
    multisetCoordSum ({x} : Multiset (Fin d → ℕ)) i = x i := by
  simp [multisetCoordSum]

@[simp]
theorem multisetCoordSum_add {d : ℕ} (X Y : Multiset (Fin d → ℕ)) (i : Fin d) :
    multisetCoordSum (X + Y) i = multisetCoordSum X i + multisetCoordSum Y i := by
  simp [multisetCoordSum]

/-- `multisetCoordSum X i` equals the multiplicity-weighted sum `∑ x ∈ X.toFinset, X.count x * x i`
stated in Section 2. -/
theorem multisetCoordSum_eq_sum_toFinset {d : ℕ} (X : Multiset (Fin d → ℕ)) (i : Fin d) :
    multisetCoordSum X i = ∑ x ∈ X.toFinset, X.count x * x i := by
  classical
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [multisetCoordSum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hsplit := Finset.add_sum_erase s.toFinset (fun x => (a ::ₘ s).count x * x i) ha
      have hsplit' := Finset.add_sum_erase s.toFinset (fun x => s.count x * x i) ha
      rw [← hsplit, ← hsplit']
      have hrest : ∑ x ∈ s.toFinset.erase a, (a ::ₘ s).count x * x i =
          ∑ x ∈ s.toFinset.erase a, s.count x * x i := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : a ≠ x := (Finset.mem_erase.mp hx).1.symm
        rw [Multiset.count_cons_of_ne hne.symm]
      rw [hrest, Multiset.count_cons_self]
      ring
    · rw [Finset.sum_insert ha, Multiset.count_cons_self]
      have ha0 : s.count a = 0 := Multiset.count_eq_zero.mpr (by simpa using ha)
      have hrest : ∑ x ∈ s.toFinset, (a ::ₘ s).count x * x i =
          ∑ x ∈ s.toFinset, s.count x * x i := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        rw [Multiset.count_cons_of_ne hne]
      rw [ha0, hrest]
      ring

/-! ### Section 2: Abstract Denotation of Systems -/

/-- Abstract denotation of a reactive system over alphabet `Sym` as a family `(M_n)_{n ∈ ℕ}` of
multisets of finite traces (Section 2, Definition *Abstract Denotation*). -/
abbrev AbstractDenotation (Sym : Type*) := ℕ → Multiset (List Sym)

/-- A family of multisets `(M_n)_{n ∈ ℕ}` denotes a system iff every trace in `M_n` has length `n`
and for all prefixes `π` of `π'`, `π ∈_0 M_|π|` implies `π' ∈_0 M_|π'|`
(Section 2, Definitions *Abstract Denotation* and *System*). -/
def IsAbstractSystem {Sym : Type*} (M : AbstractDenotation Sym) : Prop :=
  (∀ n, ∀ w ∈ M n, w.length = n) ∧
    ∀ π π' : List Sym, π <+: π' → π ∉ M π.length → π' ∉ M π'.length

/-- Unfolding characterization of `IsAbstractSystem`. -/
theorem isAbstractSystem_iff {Sym : Type*} (M : AbstractDenotation Sym) :
    IsAbstractSystem M ↔
      (∀ n, ∀ w ∈ M n, w.length = n) ∧
        ∀ π π' : List Sym, π <+: π' → π ∉ M π.length → π' ∉ M π'.length :=
  Iff.rfl

/-- Equivalent characterization of `IsAbstractSystem` in terms of `Multiset.count` (matching the
paper's `π ∈_0 M_|π| → π' ∈_0 M_|π'|` notation). -/
theorem isAbstractSystem_iff_count {Sym : Type*} [DecidableEq Sym] (M : AbstractDenotation Sym) :
    IsAbstractSystem M ↔
      (∀ n, ∀ w ∈ M n, w.length = n) ∧
        ∀ π π' : List Sym, π <+: π' → (M π.length).count π = 0 → (M π'.length).count π' = 0 := by
  simp only [IsAbstractSystem, Multiset.count_eq_zero]

/-! ### Section 3.1: Fitness Score Codomain, Limits, Comparison Relations, and Optimality -/

/-- The extended codomain `ℝ≥0 ∪ {∞, ⊥}` for each component of a fitness score
(Definition `def_fitnessscore`). -/
inductive FitnessVal : Type
  /-- The component sequence converges to a finite non-negative real value `v ∈ ℝ≥0`. -/
  | finite (v : NNReal)
  /-- The component sequence diverges to `+∞`. -/
  | infty
  /-- The component sequence exhibits other behavior (such as oscillation). -/
  | bot

/-- The limit of a rational sequence `u : ℕ → ℚ` in `ℝ≥0 ∪ {∞, ⊥}`
(Definition `def_fitnessscore`):
- `FitnessVal.finite v` if `(u n : ℝ) → (v : ℝ)` as `n → ∞` for some `v : NNReal`;
- `FitnessVal.infty` if `(u n : ℝ) → +∞` as `n → ∞`;
- `FitnessVal.bot` otherwise. -/
noncomputable def seqLimit (u : ℕ → ℚ) : FitnessVal :=
  let _ := Classical.propDecidable
  if h : ∃ v : NNReal, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (v : ℝ)) then
    FitnessVal.finite (Classical.choose h)
  else if Tendsto (fun n => (u n : ℝ)) atTop atTop then
    FitnessVal.infty
  else
    FitnessVal.bot

/-- Componentwise limit of a vector-valued sequence `ℕ → (Fin d' → ℚ)` in `(ℝ≥0 ∪ {∞, ⊥})^{d'}`
(Definition `def_fitnessscore`). -/
noncomputable def seqLimitVec {d' : ℕ} (u : ℕ → (Fin d' → ℚ)) : Fin d' → FitnessVal :=
  fun j => seqLimit (fun n => u n j)

/-- A sequence has finite `seqLimit` value `v` iff its real cast converges to `v`. -/
theorem seqLimit_eq_finite_iff (u : ℕ → ℚ) (v : NNReal) :
    seqLimit u = FitnessVal.finite v ↔ Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (v : ℝ)) := by
  unfold seqLimit
  constructor
  · intro h
    split_ifs at h with h1 h2
    cases h
    exact Classical.choose_spec h1
  · intro h
    have hex : ∃ w : NNReal, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (w : ℝ)) := ⟨v, h⟩
    simp only [dite_eq_left, hex]
    congr 1
    exact NNReal.coe_injective (tendsto_nhds_unique (Classical.choose_spec hex) h)

/-- A sequence has `seqLimit` equal to `∞` iff its real cast tends to `+∞`. -/
theorem seqLimit_eq_infty_iff (u : ℕ → ℚ) :
    seqLimit u = FitnessVal.infty ↔ Tendsto (fun n => (u n : ℝ)) atTop atTop := by
  unfold seqLimit
  constructor
  · intro h
    split_ifs at h with h1 h2
    exact h2
  · intro h
    have hnot : ¬ ∃ v : NNReal, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (v : ℝ)) := by
      rintro ⟨v, hv⟩
      exact not_tendsto_atTop_of_tendsto_nhds hv h
    simp [hnot, h]

/-- A sequence has `seqLimit` equal to `⊥` iff it neither converges to a value in `ℝ≥0` nor
diverges to `+∞`. -/
theorem seqLimit_eq_bot_iff (u : ℕ → ℚ) :
    seqLimit u = FitnessVal.bot ↔
      (¬ ∃ v : NNReal, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (v : ℝ))) ∧
        ¬ Tendsto (fun n => (u n : ℝ)) atTop atTop := by
  unfold seqLimit
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

/-- Sequences that agree eventually have the same `seqLimit`. -/
theorem seqLimit_congr_eventually {u u' : ℕ → ℚ} (h : u =ᶠ[atTop] u') :
    seqLimit u = seqLimit u' := by
  have hr : (fun n => (u n : ℝ)) =ᶠ[atTop] (fun n => (u' n : ℝ)) :=
    h.mono fun n hn => by simp [hn]
  rcases hlim : seqLimit u with v | _ | _
  · symm
    exact (seqLimit_eq_finite_iff u' v).mpr (((seqLimit_eq_finite_iff u v).mp hlim).congr' hr)
  · symm
    exact (seqLimit_eq_infty_iff u').mpr (((seqLimit_eq_infty_iff u).mp hlim).congr' hr)
  · symm
    obtain ⟨h1, h2⟩ := (seqLimit_eq_bot_iff u).mp hlim
    refine (seqLimit_eq_bot_iff u').mpr ⟨?_, ?_⟩
    · rintro ⟨v, hv⟩
      exact h1 ⟨v, hv.congr' hr.symm⟩
    · intro hinf
      exact h2 (hinf.congr' hr.symm)

/-- Pointwise equal sequences have the same `seqLimit`. -/
theorem seqLimit_congr {u u' : ℕ → ℚ} (h : ∀ n, u n = u' n) : seqLimit u = seqLimit u' :=
  seqLimit_congr_eventually (Eventually.of_forall h)

/-- Componentwise eventually-equal sequences have the same `seqLimitVec`. -/
theorem seqLimitVec_congr_eventually {d' : ℕ} {u u' : ℕ → (Fin d' → ℚ)}
    (h : ∀ j, (fun n => u n j) =ᶠ[atTop] (fun n => u' n j)) :
    seqLimitVec u = seqLimitVec u' :=
  funext fun j => seqLimit_congr_eventually (h j)

/-- Pointwise equal vector sequences have the same `seqLimitVec`. -/
theorem seqLimitVec_congr {d' : ℕ} {u u' : ℕ → (Fin d' → ℚ)} (h : ∀ n, u n = u' n) :
    seqLimitVec u = seqLimitVec u' :=
  funext fun j => seqLimit_congr fun n => congrFun (h n) j

/-- The fitness score `@_f M := lim_{n → ∞} @(f ⊙ M_n)` of a system denotation `M` with respect to
fitness function `f : List Sym → (Fin d → ℕ)` and aggregate function
`agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ)` (Definition `def_fitnessscore`). -/
noncomputable def fitnessScore {Sym : Type*} {d d' : ℕ}
    (M : AbstractDenotation Sym)
    (f : List Sym → (Fin d → ℕ))
    (agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ)) :
    Fin d' → FitnessVal :=
  seqLimitVec (fun n => agg ((M n).map f))

/-- Formula for `fitnessScore` as the componentwise limit of `agg ((M n).map f)`. -/
theorem fitnessScore_eq_seqLimitVec {Sym : Type*} {d d' : ℕ}
    (M : AbstractDenotation Sym)
    (f : List Sym → (Fin d → ℕ))
    (agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ)) :
    fitnessScore M f agg = seqLimitVec (fun n => agg ((M n).map f)) := by
  simp [fitnessScore]

/-- Component `j` of `fitnessScore M f agg` is `seqLimit (fun n => agg ((M n).map f) j)`. -/
theorem fitnessScore_apply {Sym : Type*} {d d' : ℕ}
    (M : AbstractDenotation Sym)
    (f : List Sym → (Fin d → ℕ))
    (agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ))
    (j : Fin d') :
    fitnessScore M f agg j = seqLimit (fun n => agg ((M n).map f) j) := by
  simp [fitnessScore, seqLimitVec]

/-- Component `j` of `seqLimitVec u` is `seqLimit (fun n => u n j)`. -/
theorem seqLimitVec_apply {d' : ℕ} (u : ℕ → (Fin d' → ℚ)) (j : Fin d') :
    seqLimitVec u j = seqLimit (fun n => u n j) := by
  simp [seqLimitVec]

/-- A comparison relation `≼` on fitness scores `(ℝ≥0 ∪ {∞, ⊥})^{d'}` (Section 3.1, Eq.
`def:cleq-form`), where `rel a b` means `a` is preferable to `b`. -/
abbrev ComparisonRel (d' : ℕ) := (Fin d' → FitnessVal) → (Fin d' → FitnessVal) → Prop

/-- Two fitness scores are incomparable under `rel` when neither is preferred to the other
(Section 3.1). -/
def Incomparable {d' : ℕ} (rel : ComparisonRel d') (a b : Fin d' → FitnessVal) : Prop :=
  ¬ rel a b ∧ ¬ rel b a

/-- The 1-dimensional `≥` comparison relation on finite real scores (preferring higher rates, with
`∞` and `⊥` incomparable to other values, Section 3.1). -/
def realGeComp : ComparisonRel 1 := fun a b =>
  match a 0, b 0 with
  | FitnessVal.finite x, FitnessVal.finite y => y ≤ x
  | _, _ => False

/-- Characterization of `realGeComp` on finite fitness scores. -/
theorem realGeComp_finite_iff {a b : Fin 1 → FitnessVal} {x y : NNReal}
    (ha : a 0 = FitnessVal.finite x) (hb : b 0 = FitnessVal.finite y) :
    realGeComp a b ↔ y ≤ x := by
  simp [realGeComp, ha, hb]

/-- The 2-dimensional lexicographic comparison relation on finite real scores (Section 3.1):
`(a₁, b₁) ≼ (a₂, b₂) ↔ (a₁ > a₂) ∨ (a₁ = a₂ ∧ b₁ ≥ b₂)`, with `∞` and `⊥` incomparable. -/
def lexGeComp : ComparisonRel 2 := fun a b =>
  match a 0, a 1, b 0, b 1 with
  | FitnessVal.finite a₁, FitnessVal.finite b₁, FitnessVal.finite a₂, FitnessVal.finite b₂ =>
      a₂ < a₁ ∨ (a₁ = a₂ ∧ b₂ ≤ b₁)
  | _, _, _, _ => False

/-- Characterization of `lexGeComp` on finite 2-dimensional fitness scores. -/
theorem lexGeComp_finite_iff {a b : Fin 2 → FitnessVal} {a₁ b₁ a₂ b₂ : NNReal}
    (ha0 : a 0 = FitnessVal.finite a₁) (ha1 : a 1 = FitnessVal.finite b₁)
    (hb0 : b 0 = FitnessVal.finite a₂) (hb1 : b 1 = FitnessVal.finite b₂) :
    lexGeComp a b ↔ a₂ < a₁ ∨ (a₁ = a₂ ∧ b₂ ≤ b₁) := by
  simp [lexGeComp, ha0, ha1, hb0, hb1]

/-- Fitness-optimality of a system `M*` with respect to `F = ⟨Σ, f, @, ≼, φ⟩` (Appendix A.2,
Definition `def:optimality`): `M*` satisfies `φ` and its fitness score is preferred to that of
every system satisfying `φ`. -/
def IsFitnessOptimal {Sym : Type*} {d d' : ℕ}
    (f : List Sym → (Fin d → ℕ))
    (agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ))
    (rel : ComparisonRel d')
    (spec : AbstractDenotation Sym → Prop)
    (Mstar : AbstractDenotation Sym) : Prop :=
  IsAbstractSystem Mstar ∧ spec Mstar ∧
    ∀ M : AbstractDenotation Sym, IsAbstractSystem M → spec M →
      rel (fitnessScore Mstar f agg) (fitnessScore M f agg)

/-! ### Section 3.1: Concrete Fitness and Aggregate Functions -/

/-- The binary alphabet `Σ = {0, $}` used in the running examples (Section 2, Example
`ex:two-systems`, Definition `def:income-rate`). -/
inductive DollarSym : Type
  /-- The symbol `0` (lapse in income). -/
  | zero
  /-- The symbol `$` (unit of income). -/
  | dollar
  deriving DecidableEq, Repr

instance instFintypeDollarSym : Fintype DollarSym where
  elems := {DollarSym.zero, DollarSym.dollar}
  complete x := by cases x <;> simp

/-- Number of `$` symbols occurring in a word `w` over `{0, $}`. -/
def countDollar (w : List DollarSym) : ℕ :=
  w.count DollarSym.dollar

@[simp]
theorem countDollar_nil : countDollar [] = 0 := by
  simp [countDollar]

@[simp]
theorem countDollar_cons_dollar (w : List DollarSym) :
    countDollar (DollarSym.dollar :: w) = countDollar w + 1 := by
  simp [countDollar]

@[simp]
theorem countDollar_cons_zero (w : List DollarSym) :
    countDollar (DollarSym.zero :: w) = countDollar w := by
  simp [countDollar]

@[simp]
theorem countDollar_append (w₁ w₂ : List DollarSym) :
    countDollar (w₁ ++ w₂) = countDollar w₁ + countDollar w₂ := by
  simp [countDollar]

@[simp]
theorem countDollar_replicate_dollar (n : ℕ) :
    countDollar (List.replicate n DollarSym.dollar) = n := by
  simp [countDollar]

@[simp]
theorem countDollar_replicate_zero (n : ℕ) :
    countDollar (List.replicate n DollarSym.zero) = 0 := by
  simp [countDollar, List.count_replicate]

/-- The rate-of-`$` fitness function `rate_$(w) = (#_$(w), |w|)` (Definition `def:income-rate`). -/
def rateDollar (w : List DollarSym) : Fin 2 → ℕ :=
  ![countDollar w, w.length]

@[simp]
theorem rateDollar_zero (w : List DollarSym) : rateDollar w 0 = countDollar w := by
  simp [rateDollar]

@[simp]
theorem rateDollar_one (w : List DollarSym) : rateDollar w 1 = w.length := by
  simp [rateDollar]

/-- Average rate aggregate `@_avg(X) = (1 / |X|) ∑_{(p,q) ∈_m X} m · (p / q)` on `Multiset (Fin 2
→ ℕ)` (Definition `def:avg-rate`). -/
def avgRate (X : Multiset (Fin 2 → ℕ)) : ℚ :=
  ((X.map fun x => (x 0 : ℚ) / (x 1 : ℚ)).sum) / (X.card : ℚ)

/-- Average rate packaged as a 1-dimensional aggregate function `Multiset (Fin 2 → ℕ) → Fin 1 → ℚ`.
-/
def avgRateAgg (X : Multiset (Fin 2 → ℕ)) : Fin 1 → ℚ :=
  fun _ => avgRate X

@[simp]
theorem avgRateAgg_apply (X : Multiset (Fin 2 → ℕ)) (j : Fin 1) :
    avgRateAgg X j = avgRate X := by
  simp [avgRateAgg]

/-- Evaluation of `avgRate` on a singleton multiset `{(p, q)}` equals `p / q`. -/
@[simp]
theorem avgRate_singleton (x : Fin 2 → ℕ) :
    avgRate ({x} : Multiset (Fin 2 → ℕ)) = (x 0 : ℚ) / (x 1 : ℚ) := by
  simp [avgRate]

/-- Evaluation of `avgRate` by the explicit weighted sum formula from Definition `def:avg-rate`. -/
theorem avgRate_eq_sum_div_card (X : Multiset (Fin 2 → ℕ)) :
    avgRate X = ((X.map fun x => (x 0 : ℚ) / (x 1 : ℚ)).sum) / (X.card : ℚ) := by
  simp [avgRate]

/-- Maximum rate aggregate `@_max(X) = max { p / q | (p, q) ∈ X }` on `Multiset (Fin 2 → ℕ)`
(Definition `def:max-rate`), defaulting to `0` on the empty multiset. -/
def maxRate (X : Multiset (Fin 2 → ℕ)) : ℚ :=
  if h : X = 0 then 0
  else
    let S : Finset ℚ := (X.map fun x => (x 0 : ℚ) / (x 1 : ℚ)).toFinset
    have hS : S.Nonempty := by
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h
      exact ⟨(x 0 : ℚ) / (x 1 : ℚ), Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hx)⟩
    S.max' hS

/-- Characterization of `maxRate` on a non-empty multiset `X`: `maxRate X = q` iff `q` is a rate
attained in `X` and upper-bounds all rates in `X`. -/
theorem maxRate_eq_iff {X : Multiset (Fin 2 → ℕ)} (hX : X ≠ 0) (r : ℚ) :
    maxRate X = r ↔
      (∃ x ∈ X, (x 0 : ℚ) / (x 1 : ℚ) = r) ∧ ∀ x ∈ X, (x 0 : ℚ) / (x 1 : ℚ) ≤ r := by
  unfold maxRate
  simp only [hX, ↓reduceDIte]
  set S : Finset ℚ := (X.map fun x => (x 0 : ℚ) / (x 1 : ℚ)).toFinset
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hX
    exact ⟨(x 0 : ℚ) / (x 1 : ℚ), Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hx)⟩
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hmem : r ∈ S := h ▸ S.max'_mem hS
      obtain ⟨x, hx, hxr⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hmem)
      exact ⟨x, hx, hxr⟩
    · intro x hx
      rw [← h]
      exact S.le_max' _ (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hx))
  · rintro ⟨⟨x, hx, hxr⟩, hle⟩
    apply le_antisymm
    · refine S.max'_le hS _ fun q hq => ?_
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hq)
      exact hle y hy
    · rw [← hxr]
      exact S.le_max' _ (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hx))

/-- Lexicographic 2-dimensional aggregate `(@_avg(X), @_max(X))` (Section 3.1, Definition
*Aggregate Function: Lexicographic*). -/
def lexAvgMaxAgg (X : Multiset (Fin 2 → ℕ)) : Fin 2 → ℚ :=
  ![avgRate X, maxRate X]

@[simp]
theorem lexAvgMaxAgg_zero (X : Multiset (Fin 2 → ℕ)) : lexAvgMaxAgg X 0 = avgRate X := by
  simp [lexAvgMaxAgg]

@[simp]
theorem lexAvgMaxAgg_one (X : Multiset (Fin 2 → ℕ)) : lexAvgMaxAgg X 1 = maxRate X := by
  simp [lexAvgMaxAgg]

/-! ### Section 2 & 3.2: Scalar Arithmetic Functions, Conditional Representation, and Lemma 1 -/

/-- Syntax tree for scalar arithmetic expressions built from rational constants, natural arguments
`x_1, ..., x_d`, and basic operations `+, -, ×, /` (Section 2). -/
inductive ScalarArithExpr (d : ℕ) : Type
  /-- Rational constant. -/
  | const (q : ℚ)
  /-- Projection of the `i`-th natural argument. -/
  | var (i : Fin d)
  /-- Addition. -/
  | add (e₁ e₂ : ScalarArithExpr d)
  /-- Subtraction. -/
  | sub (e₁ e₂ : ScalarArithExpr d)
  /-- Multiplication. -/
  | mul (e₁ e₂ : ScalarArithExpr d)
  /-- Division. -/
  | div (e₁ e₂ : ScalarArithExpr d)

/-- Evaluation of a scalar arithmetic expression on `x : Fin d → ℕ`. -/
def ScalarArithExpr.eval {d : ℕ} : ScalarArithExpr d → (Fin d → ℕ) → ℚ
  | .const q, _ => q
  | .var i, x => (x i : ℚ)
  | .add e₁ e₂, x => e₁.eval x + e₂.eval x
  | .sub e₁ e₂, x => e₁.eval x - e₂.eval x
  | .mul e₁ e₂, x => e₁.eval x * e₂.eval x
  | .div e₁ e₂, x => e₁.eval x / e₂.eval x

/-- The scalar arithmetic expression `x_1 / x_2` representing `@_avg` conditionally on `Ψ_rate`. -/
def rateRatioExpr : ScalarArithExpr 2 :=
  ScalarArithExpr.div (ScalarArithExpr.var 0) (ScalarArithExpr.var 1)

/-- The 1-dimensional scalar arithmetic function `h(x_1, x_2) = x_1 / x_2` (Lemmas
`thm_avg_agg_cond_comp_separable` and `thm_rate_sat_pred`). -/
def rateRatioAgg (x : Fin 2 → ℕ) : Fin 1 → ℚ :=
  fun _ => rateRatioExpr.eval x

@[simp]
theorem rateRatioAgg_apply (x : Fin 2 → ℕ) (j : Fin 1) :
    rateRatioAgg x j = (x 0 : ℚ) / (x 1 : ℚ) := by
  simp [rateRatioAgg, rateRatioExpr, ScalarArithExpr.eval]

/-- A function `h : (Fin d → ℕ) → (Fin d' → ℚ)` is a scalar arithmetic function if each
component `j : Fin d'` can be written in terms of rational constants, natural arguments
`x_1, ..., x_d`, and basic scalar arithmetic operations `+, -, ×, /` (Section 2). -/
def IsScalarArithFunc {d d' : ℕ} (h : (Fin d → ℕ) → (Fin d' → ℚ)) : Prop :=
  ∀ j : Fin d', ∃ e : ScalarArithExpr d, ∀ x : Fin d → ℕ, h x j = e.eval x

/-- Characterization of `IsScalarArithFunc`. -/
theorem isScalarArithFunc_iff {d d' : ℕ} (h : (Fin d → ℕ) → (Fin d' → ℚ)) :
    IsScalarArithFunc h ↔
      ∀ j : Fin d', ∃ e : ScalarArithExpr d, ∀ x : Fin d → ℕ, h x j = e.eval x :=
  Iff.rfl

/-- The 1-dimensional ratio function `rateRatioAgg` is a scalar arithmetic function, witnessed by
`rateRatioExpr`. -/
theorem isScalarArithFunc_rateRatioAgg : IsScalarArithFunc rateRatioAgg :=
  fun _ => ⟨rateRatioExpr, fun _ => rfl⟩

/-- Faithful representation of an aggregate function `@` by a scalar arithmetic function
`h : (Fin d → ℕ) → (Fin d' → ℚ)` (Section 3.2): `IsScalarArithFunc h` and
`@(X) = h(sum(X, 1), ..., sum(X, d))` for every multiset `X`. -/
def IsFaithfulRepr {d d' : ℕ}
    (agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ))
    (h : (Fin d → ℕ) → (Fin d' → ℚ)) : Prop :=
  IsScalarArithFunc h ∧
    ∀ X : Multiset (Fin d → ℕ), agg X = h (fun i => multisetCoordSum X i)

/-- Characterization of `IsFaithfulRepr`. -/
theorem isFaithfulRepr_iff {d d' : ℕ}
    (agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ))
    (h : (Fin d → ℕ) → (Fin d' → ℚ)) :
    IsFaithfulRepr agg h ↔
      IsScalarArithFunc h ∧
        ∀ X : Multiset (Fin d → ℕ), agg X = h (fun i => multisetCoordSum X i) :=
  Iff.rfl

/-- Conditional representation of an aggregate function `@` by a scalar arithmetic function `h`
subject to predicate `Ψ` (Definition `defcondcomposep`): `IsScalarArithFunc h` and for every `X`,
`Ψ X` implies `@(X) = h(sum(X, 1), ..., sum(X, d))`. -/
def IsConditionalRepr {d d' : ℕ}
    (Ψ : Multiset (Fin d → ℕ) → Prop)
    (agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ))
    (h : (Fin d → ℕ) → (Fin d' → ℚ)) : Prop :=
  IsScalarArithFunc h ∧
    ∀ X : Multiset (Fin d → ℕ), Ψ X → agg X = h (fun i => multisetCoordSum X i)

/-- Characterization of `IsConditionalRepr`. -/
theorem isConditionalRepr_iff {d d' : ℕ}
    (Ψ : Multiset (Fin d → ℕ) → Prop)
    (agg : Multiset (Fin d → ℕ) → (Fin d' → ℚ))
    (h : (Fin d → ℕ) → (Fin d' → ℚ)) :
    IsConditionalRepr Ψ agg h ↔
      IsScalarArithFunc h ∧
        ∀ X : Multiset (Fin d → ℕ), Ψ X → agg X = h (fun i => multisetCoordSum X i) :=
  Iff.rfl

/-- Equal-denominator predicate `Ψ_rate(X)`: all pairs `(p, q), (p', q') ∈ X` have `q = q'`
(Section 3.2, preceding Lemma `thm_avg_agg_cond_comp_separable`). -/
def psiRate (X : Multiset (Fin 2 → ℕ)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x 1 = y 1

/-- Characterization of `psiRate`. -/
theorem psiRate_iff (X : Multiset (Fin 2 → ℕ)) :
    psiRate X ↔ ∀ x ∈ X, ∀ y ∈ X, x 1 = y 1 :=
  Iff.rfl

/-- **Lemma 1 (`thm_avg_agg_cond_comp_separable`)**: If `X ∈ M(ℕ^2)` satisfies `Ψ_rate(X)`, then
`@_avg(X) = sum(X, 1) / sum(X, 2)`. -/
theorem avgRate_eq_coordSum_div {X : Multiset (Fin 2 → ℕ)} (h : psiRate X) :
    avgRate X = (multisetCoordSum X 0 : ℚ) / (multisetCoordSum X 1 : ℚ) := by
  by_cases hX : X = 0
  · subst hX
    simp [avgRate, multisetCoordSum]
  · obtain ⟨x₀, hx₀⟩ := Multiset.exists_mem_of_ne_zero hX
    set q : ℕ := x₀ 1
    have hq : ∀ x ∈ X, x 1 = q := fun x hx => h x hx x₀ hx₀
    have hnum : (X.map fun x => (x 0 : ℚ) / (x 1 : ℚ)).sum =
        (multisetCoordSum X 0 : ℚ) / (q : ℚ) := by
      have hmap : X.map (fun x => (x 0 : ℚ) / (x 1 : ℚ)) =
          X.map (fun x => (x 0 : ℚ) * (q : ℚ)⁻¹) :=
        Multiset.map_congr rfl fun x hx => by simp [hq x hx, div_eq_mul_inv]
      rw [hmap, Multiset.sum_map_mul_right, div_eq_mul_inv]
      simp [multisetCoordSum]
    have hden : multisetCoordSum X 1 = X.card * q := by
      have hmap : X.map (fun x => x 1) = Multiset.replicate X.card q := by
        rw [Multiset.eq_replicate]
        exact ⟨by simp, fun y hy => by
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
          exact hq x hx⟩
      simp [multisetCoordSum, hmap]
    rw [avgRate, hnum, hden, Nat.cast_mul, div_div, mul_comm (q : ℚ)]

/-- **Lemma 1 (`thm_avg_agg_cond_comp_separable`, conditional representation form)**:
`@_avg` is conditionally represented by `h(x_1, x_2) = x_1 / x_2`, subject to `Ψ_rate`. -/
theorem isConditionalRepr_avgRate :
    IsConditionalRepr psiRate avgRateAgg rateRatioAgg := by
  refine ⟨isScalarArithFunc_rateRatioAgg, ?_⟩
  intro X hX
  funext j
  simpa [avgRateAgg, rateRatioAgg_apply] using avgRate_eq_coordSum_div hX

end Papers.arxiv_2212_12455
