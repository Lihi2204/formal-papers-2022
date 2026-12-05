module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, "On Pitts'
   Relational Properties of Domains", arXiv:2207.07053, https://arxiv.org/abs/2207.07053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2207_07053.RelationalStructure

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ordered Families of Equivalences, COFEs, and Pitts' Banach Fixed-Point Proof

This module formalizes Section 3 (`sec:banach`, `main.tex:548-757`) of Arthur Azevedo de Amorim,
*"On Pitts' Relational Properties of Domains"* (`arXiv:2207.07053`):

- `OFE`, `IsCauchy`, `IsLimit`, `COFE`: ordered families of equivalences, Cauchy sequences,
  uniqueness of limits, and complete OFEs (`main.tex:572-599`), plus the step-indexed family
  example `StepIndexed` (`main.tex:584-588`, `601-604`).
- Theorem `thm:banach` (`main.tex:606-613`): `banach_fixedPoint`, proving that iterates of a
  contractive map on an inhabited COFE form a Cauchy sequence converging to its unique fixed point.
- Remark (Connection to metric spaces, `main.tex:615-624`): the ultrametric `OFEMetric α` with
  `d(x, y) = 2⁻ⁿ`, its completeness when `COFE α`, and `ContractingWith (1 / 2)` for contractive
  maps.
- Remark (Defining later, `main.tex:626-638`): `IsNonExpansive`, the `later` modality on
  step-indexed families, and `isContractive_comp_later`.
- `UniformRel` (`\mathcal{U} \subset \mathcal{R}_D`, `main.tex:640-646`), Lemma `lem:uniform-cofe`
  (`main.tex:656-707`), Lemma `lem:contractive-action` (`main.tex:712-740`), and the Banach
  fixed-point proof of Theorem `thm:minimal-invariant-relations` (`main.tex:745-757`), yielding
  both existence and uniqueness of `R_D = (i⁻¹)* F(R_D, R_D)`.
-/

public section

universe u v w

open CategoryTheory OmegaCompletePartialOrder Filter

namespace Papers.arxiv_2207_07053

/-! ### Ordered Families of Equivalences and COFEs (`main.tex:572-613`) -/

/-- An *ordered family of equivalences* (OFE, `main.tex:572-580`) is a type `α` equipped with a
decreasing sequence of equivalence relations `distRel n` (`x =_n y`), with `distRel 0` total
and `⋂_n distRel n = (=)`. -/
class OFE (α : Type u) where
  /-- The `n`-th equivalence relation `x =_n y`. -/
  distRel : ℕ → α → α → Prop
  /-- Each `distRel n` is an equivalence relation. -/
  equiv_rel : ∀ n : ℕ, Equivalence (distRel n)
  /-- Decreasing monotonicity: `x =_{n+1} y → x =_n y`. -/
  anti_mono : ∀ {n : ℕ} {x y : α}, distRel (n + 1) x y → distRel n x y
  /-- `distRel 0` is the total relation. -/
  zero_rel : ∀ x y : α, distRel 0 x y
  /-- Separation: `(∀ n, x =_n y) → x = y`. -/
  eq_of_forall_rel : ∀ {x y : α}, (∀ n : ℕ, distRel n x y) → x = y

namespace OFE

variable {α : Type u} [OFE α]

/-- Reflexivity of `distRel n`. -/
theorem refl (n : ℕ) (x : α) : distRel n x x :=
  (equiv_rel n).refl x

/-- Symmetry of `distRel n`. -/
theorem symm {n : ℕ} {x y : α} (h : distRel n x y) : distRel n y x :=
  (equiv_rel n).symm h

/-- Transitivity of `distRel n`. -/
theorem trans {n : ℕ} {x y z : α} (h₁ : distRel n x y) (h₂ : distRel n y z) :
    distRel n x z :=
  (equiv_rel n).trans h₁ h₂

/-- Monotonicity across indices: if `m ≤ n` and `x =_n y`, then `x =_m y`. -/
theorem mono {m n : ℕ} (hmn : m ≤ n) {x y : α} (h : distRel n x y) : distRel m x y := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (anti_mono h)

end OFE

/-- A *Cauchy sequence* in an OFE (`main.tex:591-594`): for every `n`, there exists `m` such
that `x i =_n x j` for all `i, j ≥ m`. -/
def IsCauchy {α : Type u} [OFE α] (x : ℕ → α) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ i j : ℕ, m ≤ i → m ≤ j → OFE.distRel n (x i) (x j)

/-- A *limit* of a sequence `x` in an OFE (`main.tex:595-599`): for every `n`, there exists `m`
such that `x i =_n l` for all `i ≥ m`. -/
def IsLimit {α : Type u} [OFE α] (x : ℕ → α) (l : α) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ i : ℕ, m ≤ i → OFE.distRel n (x i) l

/-- Limits in an OFE are unique (`main.tex:596`). -/
theorem IsLimit.unique {α : Type u} [OFE α] {x : ℕ → α} {l₁ l₂ : α}
    (h₁ : IsLimit x l₁) (h₂ : IsLimit x l₂) : l₁ = l₂ := by
  apply OFE.eq_of_forall_rel
  intro n
  obtain ⟨m₁, hm₁⟩ := h₁ n
  obtain ⟨m₂, hm₂⟩ := h₂ n
  let k := max m₁ m₂
  exact OFE.trans (OFE.symm (hm₁ k (le_max_left m₁ m₂))) (hm₂ k (le_max_right m₁ m₂))

/-- A *complete OFE* (COFE, `main.tex:595-599`) is an OFE in which every Cauchy sequence has a
limit. -/
class COFE (α : Type u) extends OFE α where
  /-- Every Cauchy sequence has a limit. -/
  complete : ∀ x : ℕ → α, IsCauchy x → ∃ l : α, IsLimit x l

/-- A function `f : α → α` on an OFE is *contractive* (`main.tex:608-609`) if
`x =_n y → f x =_{n+1} f y`. -/
def IsContractive {α : Type u} [OFE α] (f : α → α) : Prop :=
  ∀ {n : ℕ} {x y : α}, OFE.distRel n x y → OFE.distRel (n + 1) (f x) (f y)

/-- Characterization of `IsContractive`. -/
theorem isContractive_iff {α : Type u} [OFE α] {f : α → α} :
    IsContractive f ↔
      ∀ {n : ℕ} {x y : α}, OFE.distRel n x y → OFE.distRel (n + 1) (f x) (f y) :=
  Iff.rfl

/-- A function `g : α → β` between OFEs is *non-expansive* (`main.tex:631-632`) if
`x =_n y → g x =_n g y`. -/
def IsNonExpansive {α : Type u} {β : Type v} [OFE α] [OFE β] (g : α → β) : Prop :=
  ∀ {n : ℕ} {x y : α}, OFE.distRel n x y → OFE.distRel n (g x) (g y)

/-- Characterization of `IsNonExpansive`. -/
theorem isNonExpansive_iff {α : Type u} {β : Type v} [OFE α] [OFE β] {g : α → β} :
    IsNonExpansive g ↔
      ∀ {n : ℕ} {x y : α}, OFE.distRel n x y → OFE.distRel n (g x) (g y) :=
  Iff.rfl

/-- Iterates `i ↦ f^[i] x₀` of a contractive map satisfy `f^[i] x₀ =_n f^[j] x₀` for `i, j ≥ n`. -/
theorem iterate_distRel_of_contractive {α : Type u} [OFE α] {f : α → α} (hf : IsContractive f)
    (x₀ : α) (n : ℕ) :
    ∀ {i j : ℕ}, n ≤ i → n ≤ j → OFE.distRel n (f^[i] x₀) (f^[j] x₀) := by
  induction n with
  | zero =>
    intro _ _ _ _
    exact OFE.zero_rel _ _
  | succ n ih =>
    intro i j hi hj
    cases i with
    | zero => exact absurd hi (Nat.not_succ_le_zero n)
    | succ i =>
      cases j with
      | zero => exact absurd hj (Nat.not_succ_le_zero n)
      | succ j =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hf (ih (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj))

/-- Iterates of a contractive map form a Cauchy sequence (`thm:banach`, `main.tex:610-611`). -/
theorem isCauchy_iterate_of_contractive {α : Type u} [OFE α] {f : α → α} (hf : IsContractive f)
    (x₀ : α) : IsCauchy (fun i ↦ f^[i] x₀) :=
  fun n ↦ ⟨n, fun _ _ hi hj ↦ iterate_distRel_of_contractive hf x₀ n hi hj⟩

/-- Theorem `thm:banach` (Banach Fixed Point for COFEs, `main.tex:606-613`):
if `f : α → α` is contractive on a COFE and `x₀ : α`, then the sequence `x_i = f^[i] x₀` is
Cauchy, and its unique limit `l` is the unique fixed point of `f`. -/
theorem banach_fixedPoint {α : Type u} [COFE α] {f : α → α} (hf : IsContractive f) (x₀ : α) :
    IsCauchy (fun i ↦ f^[i] x₀) ∧
    ∃ l : α, IsLimit (fun i ↦ f^[i] x₀) l ∧ f l = l ∧ ∀ y : α, f y = y → y = l := by
  have hcauchy : IsCauchy (fun i ↦ f^[i] x₀) := isCauchy_iterate_of_contractive hf x₀
  obtain ⟨l, hl⟩ := COFE.complete (fun i ↦ f^[i] x₀) hcauchy
  refine ⟨hcauchy, l, hl, ?_, ?_⟩
  · apply OFE.eq_of_forall_rel
    intro n
    cases n with
    | zero => exact OFE.zero_rel _ _
    | succ n =>
      obtain ⟨m₁, hm₁⟩ := hl n
      obtain ⟨m₂, hm₂⟩ := hl (n + 1)
      let k := max m₁ m₂
      have hk1 : OFE.distRel n (f^[k] x₀) l := hm₁ k (le_max_left m₁ m₂)
      have hk2 : OFE.distRel (n + 1) (f^[k + 1] x₀) l :=
        hm₂ (k + 1) (le_trans (le_max_right m₁ m₂) (Nat.le_succ k))
      have hfk : OFE.distRel (n + 1) (f^[k + 1] x₀) (f l) := by
        rw [Function.iterate_succ_apply']
        exact hf hk1
      exact OFE.trans (OFE.symm hfk) hk2
  · intro y hy
    apply OFE.eq_of_forall_rel
    intro n
    induction n with
    | zero => exact OFE.zero_rel _ _
    | succ n ih =>
      have hfl : f l = l := by
        apply OFE.eq_of_forall_rel
        intro k
        cases k with
        | zero => exact OFE.zero_rel _ _
        | succ k =>
          obtain ⟨m₁, hm₁⟩ := hl k
          obtain ⟨m₂, hm₂⟩ := hl (k + 1)
          let r := max m₁ m₂
          have hr1 : OFE.distRel (k + 1) (f^[r + 1] x₀) (f l) := by
            rw [Function.iterate_succ_apply']
            exact hf (hm₁ r (le_max_left m₁ m₂))
          have hr2 : OFE.distRel (k + 1) (f^[r + 1] x₀) l :=
            hm₂ (r + 1) (le_trans (le_max_right m₁ m₂) (Nat.le_succ r))
          exact OFE.trans (OFE.symm hr1) hr2
      rw [← hy, ← hfl]
      exact hf ih

/-! ### Step-Indexed Families and the Later Modality (`main.tex:584-604`, `626-638`) -/

/-- Step-indexed families `ℕ → α` as a COFE (`main.tex:584-588`, `601-604`), where `R =_n S`
iff `R m = S m` for all `m < n`. -/
@[ext]
structure StepIndexed (α : Type u) where
  /-- The `n`-th layer of the step-indexed family. -/
  val : ℕ → α

instance instOFEStepIndexed (α : Type u) : OFE (StepIndexed α) where
  distRel n R S := ∀ m < n, R.val m = S.val m
  equiv_rel _ :=
    { refl := fun _ _ _ ↦ rfl
      symm := fun h m hm ↦ (h m hm).symm
      trans := fun h₁ h₂ m hm ↦ (h₁ m hm).trans (h₂ m hm) }
  anti_mono h m hm := h m (Nat.lt_succ_of_lt hm)
  zero_rel _ _ m hm := absurd hm (Nat.not_lt_zero m)
  eq_of_forall_rel h := StepIndexed.ext (funext fun m ↦ h (m + 1) m (Nat.lt_succ_self m))

instance instCOFEStepIndexed (α : Type u) : COFE (StepIndexed α) where
  complete x hx := by
    classical
    choose m hm using hx
    refine ⟨⟨fun k ↦ (x (m (k + 1))).val k⟩, fun n ↦ ?_⟩
    cases n with
    | zero =>
      exact ⟨0, fun _ _ k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    | succ n =>
      let M := (Finset.range (n + 1)).sup (fun k ↦ m (k + 1)) ⊔ m (n + 1)
      refine ⟨M, fun i hi k hk ↦ ?_⟩
      have hmk : m (k + 1) ≤ M :=
        le_trans (Finset.le_sup (f := fun j ↦ m (j + 1)) (Finset.mem_range.2 hk)) le_sup_left
      exact hm (k + 1) i (m (k + 1)) (le_trans hmk hi) le_rfl k (Nat.lt_succ_self k)

/-- The *later* modality `▷` on step-indexed families (`main.tex:626-630`):
`(▷ R)_0 = ⊤` and `(▷ R)_{n+1} = R_n`. -/
def later {α : Type u} [Top α] (R : StepIndexed α) : StepIndexed α where
  val
    | 0 => ⊤
    | n + 1 => R.val n

/-- `later` is contractive on `StepIndexed α`. -/
theorem isContractive_later {α : Type u} [Top α] :
    IsContractive (later : StepIndexed α → StepIndexed α) := by
  intro n R S hRS m hm
  cases m with
  | zero => rfl
  | succ m => exact hRS m (Nat.lt_of_succ_lt_succ hm)

/-- Remark (Defining later, `main.tex:630-633`): composing any non-expansive operator `g` with
`later` yields a contractive operator `R ↦ g (▷ R)`. -/
theorem isContractive_comp_later {α : Type u} [Top α]
    {g : StepIndexed α → StepIndexed α} (hg : IsNonExpansive g) :
    IsContractive (fun R ↦ g (later R)) :=
  fun hRS ↦ hg (isContractive_later hRS)

/-! ### Remark: Connection to Metric Spaces (`main.tex:615-624`) -/

section MetricSpaceConnection

/-- Wrapper equipping an `OFE` with its canonical ultrametric `d(x, y) = 2⁻ⁿ` (`main.tex:615-624`),
avoiding bare-variable global `MetricSpace` instances. -/
@[ext]
structure OFEMetric (α : Type u) where
  /-- The underlying element of the OFE. -/
  val : α

/-- The ultrametric distance `d(x, y) = 2⁻ⁿ` on an OFE (`main.tex:616-618`), where `n` is the
greatest index with `x =_n y` (and `d(x, x) = 0`). -/
noncomputable def ofeDist {α : Type u} [OFE α] (x y : α) : ℝ := by
  classical
  exact if h : x = y then 0
    else ((2 : ℝ)⁻¹) ^
      (Nat.find (Classical.not_forall.1 (fun hall ↦ h (OFE.eq_of_forall_rel hall))) - 1)

theorem ofeDist_self {α : Type u} [OFE α] (x : α) : ofeDist x x = 0 := by
  classical
  simp [ofeDist]

theorem ofeDist_nonneg {α : Type u} [OFE α] (x y : α) : 0 ≤ ofeDist x y := by
  classical
  unfold ofeDist
  split_ifs
  · exact le_rfl
  · positivity

/-- If `x =_n y`, then `ofeDist x y ≤ 2⁻ⁿ`. -/
theorem ofeDist_le_of_distRel {α : Type u} [OFE α] {x y : α} {n : ℕ}
    (h : OFE.distRel n x y) : ofeDist x y ≤ ((2 : ℝ)⁻¹) ^ n := by
  classical
  unfold ofeDist
  split_ifs with hxy
  · positivity
  · set hex : ∃ k, ¬ OFE.distRel k x y :=
      Classical.not_forall.1 (fun hall ↦ hxy (OFE.eq_of_forall_rel hall))
    set k := Nat.find hex
    have hk : ¬ OFE.distRel k x y := Nat.find_spec hex
    have hnk : n < k := by
      by_contra hle
      exact hk (OFE.mono (Nat.le_of_not_gt hle) h)
    have hle : n ≤ k - 1 := Nat.le_sub_one_of_lt hnk
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle

/-- If `ofeDist x y < 2⁻ⁿ`, then `x =_{n+1} y` (and in particular `x =_n y`). -/
theorem distRel_succ_of_ofeDist_lt {α : Type u} [OFE α] {x y : α} {n : ℕ}
    (h : ofeDist x y < ((2 : ℝ)⁻¹) ^ n) : OFE.distRel (n + 1) x y := by
  classical
  by_cases hxy : x = y
  · subst hxy
    exact OFE.refl _ _
  · unfold ofeDist at h
    rw [dite_eq_right hxy] at h
    set hex : ∃ k, ¬ OFE.distRel k x y :=
      Classical.not_forall.1 (fun hall ↦ hxy (OFE.eq_of_forall_rel hall))
    set k := Nat.find hex
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · exfalso
        have hspec : ¬ OFE.distRel k x y := Nat.find_spec hex
        rw [hk] at hspec
        exact hspec (OFE.zero_rel x y)
      · exact hk
    have hn_lt : n < k - 1 := by
      by_contra hge
      have hpow : ((2 : ℝ)⁻¹) ^ n ≤ ((2 : ℝ)⁻¹) ^ (k - 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_not_gt hge)
      exact not_lt_of_ge hpow h
    have hsucc_lt : n + 1 < k := Nat.add_lt_of_lt_sub hn_lt
    exact Classical.by_contradiction fun hnot ↦ Nat.find_min hex hsucc_lt hnot

/-- `ofeDist x y = 0 ↔ x = y`. -/
theorem ofeDist_eq_zero {α : Type u} [OFE α] {x y : α} : ofeDist x y = 0 ↔ x = y := by
  classical
  constructor
  · intro h
    by_contra hne
    unfold ofeDist at h
    rw [dite_eq_right hne] at h
    have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^
        (Nat.find (Classical.not_forall.1 (fun hall ↦ hne (OFE.eq_of_forall_rel hall))) - 1) := by
      positivity
    linarith
  · rintro rfl
    exact ofeDist_self x

/-- Symmetry of `ofeDist`. -/
theorem ofeDist_comm {α : Type u} [OFE α] (x y : α) : ofeDist x y = ofeDist y x := by
  classical
  by_cases hxy : x = y
  · subst hxy
    rfl
  · have hyx : y ≠ x := Ne.symm hxy
    unfold ofeDist
    rw [dite_eq_right hxy, dite_eq_right hyx]
    congr 2
    apply Nat.find_congr'
    intro k
    exact ⟨fun h h' ↦ h (OFE.symm h'), fun h h' ↦ h (OFE.symm h')⟩

/-- Ultrametric inequality: `ofeDist x z ≤ max (ofeDist x y) (ofeDist y z)`. -/
theorem ofeDist_le_max {α : Type u} [OFE α] (x y z : α) :
    ofeDist x z ≤ max (ofeDist x y) (ofeDist y z) := by
  classical
  by_cases hxz : x = z
  · rw [hxz, ofeDist_self]
    exact le_max_of_le_left (ofeDist_nonneg _ _)
  · by_cases hxy : x = y
    · rw [hxy]
      exact le_max_right _ _
    · by_cases hyz : y = z
      · rw [← hyz]
        exact le_max_left _ _
      · set hex₁ : ∃ k, ¬ OFE.distRel k x y :=
          Classical.not_forall.1 (fun hall ↦ hxy (OFE.eq_of_forall_rel hall))
        set hex₂ : ∃ k, ¬ OFE.distRel k y z :=
          Classical.not_forall.1 (fun hall ↦ hyz (OFE.eq_of_forall_rel hall))
        set k₁ := Nat.find hex₁
        set k₂ := Nat.find hex₂
        have hk₁ : 0 < k₁ := by
          rcases Nat.eq_zero_or_pos k₁ with h | h
          · exfalso
            have hspec : ¬ OFE.distRel k₁ x y := Nat.find_spec hex₁
            rw [h] at hspec
            exact hspec (OFE.zero_rel x y)
          · exact h
        have hk₂ : 0 < k₂ := by
          rcases Nat.eq_zero_or_pos k₂ with h | h
          · exfalso
            have hspec : ¬ OFE.distRel k₂ y z := Nat.find_spec hex₂
            rw [h] at hspec
            exact hspec (OFE.zero_rel y z)
          · exact h
        have hrel₁ : OFE.distRel (k₁ - 1) x y :=
          Classical.by_contradiction fun hnot ↦
            Nat.find_min hex₁ (Nat.sub_lt hk₁ Nat.zero_lt_one) hnot
        have hrel₂ : OFE.distRel (k₂ - 1) y z :=
          Classical.by_contradiction fun hnot ↦
            Nat.find_min hex₂ (Nat.sub_lt hk₂ Nat.zero_lt_one) hnot
        let m := min (k₁ - 1) (k₂ - 1)
        have hrel : OFE.distRel m x z :=
          OFE.trans (OFE.mono (min_le_left _ _) hrel₁) (OFE.mono (min_le_right _ _) hrel₂)
        have hbound : ofeDist x z ≤ ((2 : ℝ)⁻¹) ^ m := ofeDist_le_of_distRel hrel
        have hd₁ : ofeDist x y = ((2 : ℝ)⁻¹) ^ (k₁ - 1) := by
          unfold ofeDist
          rw [dite_eq_right hxy]
        have hd₂ : ofeDist y z = ((2 : ℝ)⁻¹) ^ (k₂ - 1) := by
          unfold ofeDist
          rw [dite_eq_right hyz]
        rw [hd₁, hd₂]
        rcases le_total (k₁ - 1) (k₂ - 1) with h | h
        · have hm : m = k₁ - 1 := min_eq_left h
          rw [hm] at hbound
          exact le_trans hbound (le_max_left _ _)
        · have hm : m = k₂ - 1 := min_eq_right h
          rw [hm] at hbound
          exact le_trans hbound (le_max_right _ _)

/-- Triangle inequality for `ofeDist`. -/
theorem ofeDist_triangle {α : Type u} [OFE α] (x y z : α) :
    ofeDist x z ≤ ofeDist x y + ofeDist y z :=
  le_trans (ofeDist_le_max x y z)
    (max_le (le_add_of_nonneg_right (ofeDist_nonneg y z))
      (le_add_of_nonneg_left (ofeDist_nonneg x y)))

/-- The metric space structure on `OFEMetric α` (`main.tex:616-618`). -/
noncomputable instance instMetricSpaceOFEMetric {α : Type u} [OFE α] :
    MetricSpace (OFEMetric α) where
  dist x y := ofeDist x.val y.val
  dist_self x := ofeDist_self x.val
  dist_comm x y := ofeDist_comm x.val y.val
  dist_triangle x y z := ofeDist_triangle x.val y.val z.val
  eq_of_dist_eq_zero h := OFEMetric.ext (ofeDist_eq_zero.1 h)

/-- Remark (`main.tex:618-619`): if `α` is a COFE, then `OFEMetric α` is a complete metric space. -/
instance instCompleteSpaceOFEMetric {α : Type u} [COFE α] :
    CompleteSpace (OFEMetric α) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy : IsCauchy (fun n ↦ (u n).val) := by
    intro n
    have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ n := by positivity
    obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.1 hu (((2 : ℝ)⁻¹) ^ n) hpos
    refine ⟨m, fun i j hi hj ↦ ?_⟩
    have hlt : ofeDist (u i).val (u j).val < ((2 : ℝ)⁻¹) ^ n := hm i hi j hj
    exact OFE.anti_mono (distRel_succ_of_ofeDist_lt hlt)
  obtain ⟨l, hl⟩ := COFE.complete (fun n ↦ (u n).val) hcauchy
  refine ⟨⟨l⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
  obtain ⟨m, hm⟩ := hl n
  refine ⟨m, fun i hi ↦ ?_⟩
  exact lt_of_le_of_lt (ofeDist_le_of_distRel (hm i hi)) hn

/-- Remark (`main.tex:619-623`): a contractive map on an OFE is `ContractingWith (1 / 2)` on
the associated metric space `OFEMetric α`. -/
theorem isContractive_contractingWith_half {α : Type u} [OFE α] {f : α → α}
    (hf : IsContractive f) :
    ContractingWith (2⁻¹ : NNReal) (fun x : OFEMetric α ↦ (⟨f x.val⟩ : OFEMetric α)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change ofeDist (f x.val) (f y.val) ≤ (2 : ℝ)⁻¹ * ofeDist x.val y.val
  classical
  by_cases hxy : x.val = y.val
  · rw [hxy, ofeDist_self, ofeDist_self, mul_zero]
  · set hex : ∃ k, ¬ OFE.distRel k x.val y.val :=
      Classical.not_forall.1 (fun hall ↦ hxy (OFE.eq_of_forall_rel hall))
    set k := Nat.find hex
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exfalso
        have hspec : ¬ OFE.distRel k x.val y.val := Nat.find_spec hex
        rw [h] at hspec
        exact hspec (OFE.zero_rel x.val y.val)
      · exact h
    have hrel : OFE.distRel (k - 1) x.val y.val :=
      Classical.by_contradiction fun hnot ↦ Nat.find_min hex (Nat.sub_lt hk Nat.zero_lt_one) hnot
    have hfrel : OFE.distRel ((k - 1) + 1) (f x.val) (f y.val) := hf hrel
    have hbound : ofeDist (f x.val) (f y.val) ≤ ((2 : ℝ)⁻¹) ^ ((k - 1) + 1) :=
      ofeDist_le_of_distRel hfrel
    have hd : ofeDist x.val y.val = ((2 : ℝ)⁻¹) ^ (k - 1) := by
      unfold ofeDist
      rw [dite_eq_right hxy]
    rw [pow_succ'] at hbound
    rw [hd]
    exact hbound

end MetricSpaceConnection

/-! ### Uniform Relations and Lemma `lem:uniform-cofe` (`main.tex:640-707`) -/

section UniformRelations

variable {C : Type u} [Category.{v} C] [PointedCpoCategory C]
variable (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F]
variable (ℛ : RelationalStructure.{u, v, w} C)
variable (D : C) (i : F.obj (Opposite.op D, D) ≅ D)

/-- A *uniform relation* (`main.tex:642-646`) on `(D, i)` is an element `R ∈ ℛ_D` such that
`π_n : R → R` for every `n ∈ ℕ`. The type `UniformRel` models `\mathcal{U} ⊂ ℛ_D`. -/
@[ext]
structure UniformRel where
  /-- The underlying relation in `ℛ_D`. -/
  val : ℛ.obj (Opposite.op D)
  /-- Uniformity: `π_n : val → val` for every `n ∈ ℕ`. -/
  uniform : ∀ n : ℕ, IsRelHom ℛ (projChain F D i n) val val

/-- Lemma `lem:uniform-cofe` (part 1, `main.tex:656-664`): for uniform relations `R` and `S` and
every `n ∈ ℕ`, `π_n* R = π_n* S ↔ (π_n : R → S ∧ π_n : S → R)`. -/
theorem uniform_rel_equiv_iff (R S : UniformRel F ℛ D i) (n : ℕ) :
    pullbackHom ℛ (projChain F D i n) R.val = pullbackHom ℛ (projChain F D i n) S.val ↔
      IsRelHom ℛ (projChain F D i n) R.val S.val ∧
      IsRelHom ℛ (projChain F D i n) S.val R.val := by
  constructor
  · intro h
    constructor
    · rw [isRelHom_iff, ← h]
      exact (isRelHom_iff ℛ).1 (R.uniform n)
    · rw [isRelHom_iff, h]
      exact (isRelHom_iff ℛ).1 (S.uniform n)
  · rintro ⟨hRS, hSR⟩
    apply le_antisymm
    · calc
        pullbackHom ℛ (projChain F D i n) R.val
            ≤ pullbackHom ℛ (projChain F D i n) (pullbackHom ℛ (projChain F D i n) S.val) :=
              pullbackHom_mono ℛ _ ((isRelHom_iff ℛ).1 hRS)
        _ = pullbackHom ℛ (projChain F D i n ≫ projChain F D i n) S.val :=
              (pullbackHom_comp ℛ _ _ _).symm
        _ = pullbackHom ℛ (projChain F D i n) S.val := by rw [projChain_idem]
    · calc
        pullbackHom ℛ (projChain F D i n) S.val
            ≤ pullbackHom ℛ (projChain F D i n) (pullbackHom ℛ (projChain F D i n) R.val) :=
              pullbackHom_mono ℛ _ ((isRelHom_iff ℛ).1 hSR)
        _ = pullbackHom ℛ (projChain F D i n ≫ projChain F D i n) R.val :=
              (pullbackHom_comp ℛ _ _ _).symm
        _ = pullbackHom ℛ (projChain F D i n) R.val := by rw [projChain_idem]

/-- Uniform relations are closed under inverse image by `π_k` (`main.tex:681`). -/
def UniformRel.pullbackProj (R : UniformRel F ℛ D i) (k : ℕ) : UniformRel F ℛ D i where
  val := pullbackHom ℛ (projChain F D i k) R.val
  uniform n := by
    rw [isRelHom_iff, ← pullbackHom_comp, projChain_comp_comm, pullbackHom_comp]
    exact pullbackHom_mono ℛ _ ((isRelHom_iff ℛ).1 (R.uniform n))

/-- Uniform relations are closed under arbitrary intersections (`main.tex:681-682`). -/
def UniformRel.iInf {ι : Sort*} (R : ι → UniformRel F ℛ D i) : UniformRel F ℛ D i where
  val := ⨅ j, (R j).val
  uniform n := by
    rw [isRelHom_iInf_iff]
    intro j
    exact isRelHom_of_le_left ℛ (iInf_le (fun k ↦ (R k).val) j) ((R j).uniform n)

/-- The top relation `⊤ ∈ ℛ_D` is uniform (`main.tex:751-756`). -/
def UniformRel.top : UniformRel F ℛ D i where
  val := ⊤
  uniform n := isRelHom_top ℛ (projChain F D i n) ⊤

variable [IsAdmissible ℛ]

/-- Lemma `lem:uniform-cofe` (part 2, `main.tex:665-707`): under the minimal invariant property,
`R =_n S ⇔ π_n* R = π_n* S` endows `UniformRel F ℛ D i` with a `COFE` structure. -/
@[instance_reducible]
def uniformRelCOFE (hmin : IsMinimalInvariant F D i) : COFE (UniformRel F ℛ D i) where
  distRel n R S :=
    pullbackHom ℛ (projChain F D i n) R.val = pullbackHom ℛ (projChain F D i n) S.val
  equiv_rel n :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }
  anti_mono {n R S} h := by
    have hcomp : projChain F D i n ≫ projChain F D i (n + 1) = projChain F D i n :=
      projChain_comp_of_le F D i (Nat.le_succ n)
    calc
      pullbackHom ℛ (projChain F D i n) R.val
          = pullbackHom ℛ (projChain F D i n ≫ projChain F D i (n + 1)) R.val := by rw [hcomp]
      _ = pullbackHom ℛ (projChain F D i n) (pullbackHom ℛ (projChain F D i (n + 1)) R.val) :=
            pullbackHom_comp ℛ _ _ _
      _ = pullbackHom ℛ (projChain F D i n) (pullbackHom ℛ (projChain F D i (n + 1)) S.val) := by
            rw [h]
      _ = pullbackHom ℛ (projChain F D i n ≫ projChain F D i (n + 1)) S.val :=
            (pullbackHom_comp ℛ _ _ _).symm
      _ = pullbackHom ℛ (projChain F D i n) S.val := by rw [hcomp]
  zero_rel R S := by
    rw [projChain_zero, pullbackHom_bot, pullbackHom_bot]
  eq_of_forall_rel {R S} h := by
    apply UniformRel.ext
    have hRS : IsRelHom ℛ (ωSup (projChain F D i)) R.val S.val :=
      isRelHom_ωSup ℛ (projChain F D i) fun n ↦
        ((uniform_rel_equiv_iff F ℛ D i R S n).1 (h n)).1
    have hSR : IsRelHom ℛ (ωSup (projChain F D i)) S.val R.val :=
      isRelHom_ωSup ℛ (projChain F D i) fun n ↦
        ((uniform_rel_equiv_iff F ℛ D i R S n).1 (h n)).2
    rw [hmin.ωSup_projChain_eq_id, isRelHom_id_iff] at hRS hSR
    exact le_antisymm hRS hSR
  complete R hR := by
    classical
    choose M hM using hR
    let m : ℕ → ℕ := Nat.rec (M 0) fun k prev ↦ max prev (M (k + 1))
    have hm_mono : Monotone m := monotone_nat_of_le_succ fun k ↦ le_max_left (m k) (M (k + 1))
    have hM_le_m : ∀ k : ℕ, M k ≤ m k := fun k ↦ by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right (m k) (M (k + 1))
    have hm_cauchy : ∀ k n : ℕ, m k ≤ n →
        pullbackHom ℛ (projChain F D i k) (R n).val =
          pullbackHom ℛ (projChain F D i k) (R (m k)).val :=
      fun k n hkn ↦ hM k n (m k) (le_trans (hM_le_m k) hkn) (hM_le_m k)
    let S : ℕ → UniformRel F ℛ D i := fun k ↦ (R (m k)).pullbackProj F ℛ D i k
    let L : UniformRel F ℛ D i := UniformRel.iInf F ℛ D i S
    have hS_pullback : ∀ {k j : ℕ}, k ≤ j →
        pullbackHom ℛ (projChain F D i k) (S j).val = (S k).val := by
      intro k j hkj
      change pullbackHom ℛ (projChain F D i k) (pullbackHom ℛ (projChain F D i j) (R (m j)).val) =
        pullbackHom ℛ (projChain F D i k) (R (m k)).val
      rw [← pullbackHom_comp, projChain_comp_of_le F D i hkj]
      exact hm_cauchy k (m j) (hm_mono hkj)
    have hS_anti : ∀ {k j : ℕ}, k ≤ j → (S j).val ≤ (S k).val := by
      intro k j hkj
      rw [← hS_pullback hkj]
      exact (isRelHom_iff ℛ).1 ((S j).uniform k)
    have hL_eq : ∀ k : ℕ, pullbackHom ℛ (projChain F D i k) L.val = (S k).val := by
      intro k
      have hinf : L.val = ⨅ j : { j : ℕ // k ≤ j }, (S j.1).val := by
        apply le_antisymm
        · exact le_iInf fun j ↦ iInf_le (fun t ↦ (S t).val) j.1
        · refine le_iInf fun j ↦ ?_
          rcases le_total k j with hkj | hjk
          · exact iInf_le (fun t : { t : ℕ // k ≤ t } ↦ (S t.1).val) ⟨j, hkj⟩
          · exact le_trans (iInf_le (fun t : { t : ℕ // k ≤ t } ↦ (S t.1).val) ⟨k, le_rfl⟩)
              (hS_anti hjk)
      rw [hinf, pullbackHom_iInf]
      apply le_antisymm
      · exact le_trans (iInf_le _ ⟨k, le_rfl⟩) (le_of_eq (hS_pullback le_rfl))
      · refine le_iInf fun j ↦ ?_
        rw [hS_pullback j.2]
    refine ⟨L, fun k ↦ ⟨m k, fun n hn ↦ ?_⟩⟩
    change pullbackHom ℛ (projChain F D i k) (R n).val = pullbackHom ℛ (projChain F D i k) L.val
    rw [hL_eq k]
    exact hm_cauchy k n hn

/-! ### Lemma `lem:contractive-action` and Banach Proof of Theorem 1.1 (`main.tex:712-757`) -/

variable (actF : RelationalAction F ℛ)

omit [IsAdmissible ℛ] in
/-- Auxiliary lemma in `lem:contractive-action` (`main.tex:721-728`): if `R =_n S` in `UniformRel`,
then `π_{n+1} : (i⁻¹)* F(R, R) → (i⁻¹)* F(S, S)`. -/
theorem projChain_succ_isRelHom_psi {R S : UniformRel F ℛ D i} {n : ℕ}
    (hRS : pullbackHom ℛ (projChain F D i n) R.val =
      pullbackHom ℛ (projChain F D i n) S.val) :
    IsRelHom ℛ (projChain F D i (n + 1))
      (pullbackHom ℛ i.inv (actF.act R.val R.val))
      (pullbackHom ℛ i.inv (actF.act S.val S.val)) := by
  obtain ⟨h1, h2⟩ := (uniform_rel_equiv_iff F ℛ D i R S n).1 hRS
  rw [projChain_succ, projStep_eq]
  have ha : IsRelHom ℛ i.inv (pullbackHom ℛ i.inv (actF.act R.val R.val))
      (actF.act R.val R.val) := isRelHom_pullback ℛ i.inv _
  have hb : IsRelHom ℛ (F.map ((projChain F D i n).op, projChain F D i n))
      (actF.act R.val R.val) (actF.act S.val S.val) := actF.map_rel h2 h1
  have hc : IsRelHom ℛ i.hom (actF.act S.val S.val)
      (pullbackHom ℛ i.inv (actF.act S.val S.val)) := by
    rw [← isRelHom_comp_iff, i.hom_inv_id, isRelHom_id_iff]
  exact isRelHom_comp ℛ ha (isRelHom_comp ℛ hb hc)

/-- Lemma `lem:contractive-action` (part 1, `main.tex:712-736`):
`Ψ(R) = (i⁻¹)* F(R, R)` maps uniform relations to uniform relations. -/
def uniformPsi (R : UniformRel F ℛ D i) : UniformRel F ℛ D i where
  val := pullbackHom ℛ i.inv (actF.act R.val R.val)
  uniform n := by
    cases n with
    | zero =>
      rw [projChain_zero]
      exact isRelHom_bot ℛ _ _
    | succ n =>
      exact projChain_succ_isRelHom_psi F ℛ D i actF (R := R) (S := R) rfl

/-- Lemma `lem:contractive-action` (part 2, `main.tex:712-740`):
`uniformPsi` is contractive on the COFE `UniformRel F ℛ D i`. -/
theorem isContractive_uniformPsi (hmin : IsMinimalInvariant F D i) :
    @IsContractive (UniformRel F ℛ D i) (uniformRelCOFE F ℛ D i hmin).toOFE
      (uniformPsi F ℛ D i actF) := by
  intro n R S hRS
  change pullbackHom ℛ (projChain F D i (n + 1)) (uniformPsi F ℛ D i actF R).val =
    pullbackHom ℛ (projChain F D i (n + 1)) (uniformPsi F ℛ D i actF S).val
  rw [uniform_rel_equiv_iff]
  exact ⟨projChain_succ_isRelHom_psi F ℛ D i actF hRS,
    projChain_succ_isRelHom_psi F ℛ D i actF hRS.symm⟩

/-- Every fixed point `R = (i⁻¹)* F(R, R)` in `ℛ_D` is automatically uniform. -/
theorem isUniform_of_fixed_eq {R : ℛ.obj (Opposite.op D)}
    (hR : R = pullbackHom ℛ i.inv (actF.act R R)) (n : ℕ) :
    IsRelHom ℛ (projChain F D i n) R R := by
  induction n with
  | zero =>
    rw [projChain_zero]
    exact isRelHom_bot ℛ _ _
  | succ n ih =>
    rw [projChain_succ, projStep_eq]
    have ha : IsRelHom ℛ i.inv R (actF.act R R) :=
      isRelHom_of_le_left ℛ (le_of_eq hR) (isRelHom_pullback ℛ i.inv _)
    have hb : IsRelHom ℛ (F.map ((projChain F D i n).op, projChain F D i n))
        (actF.act R R) (actF.act R R) := actF.map_rel ih ih
    have hc : IsRelHom ℛ i.hom (actF.act R R) R := by
      refine isRelHom_of_le_right ℛ ?_ (le_of_eq hR.symm)
      rw [← isRelHom_comp_iff, i.hom_inv_id, isRelHom_id_iff]
    exact isRelHom_comp ℛ ha (isRelHom_comp ℛ hb hc)

/-- Proof 3 of Theorem `thm:minimal-invariant-relations` via the Banach Fixed Point Theorem
(`main.tex:745-757`): applying `banach_fixedPoint` to `uniformPsi` starting from `⊤ ∈ 𝒰` yields
a unique relation `R_D ∈ ℛ_D` satisfying `R_D = (i⁻¹)* F(R_D, R_D)`. -/
theorem minimal_invariant_relations_via_banach (hmin : IsMinimalInvariant F D i) :
    ∃! R_D : ℛ.obj (Opposite.op D),
      R_D = pullbackHom ℛ i.inv (actF.act R_D R_D) := by
  let _ : COFE (UniformRel F ℛ D i) := uniformRelCOFE F ℛ D i hmin
  have hcontr : IsContractive (uniformPsi F ℛ D i actF) :=
    isContractive_uniformPsi F ℛ D i actF hmin
  obtain ⟨_, R_U, _, hfix, huniq⟩ := banach_fixedPoint hcontr (UniformRel.top F ℛ D i)
  refine ⟨R_U.val, (congrArg UniformRel.val hfix).symm, fun S hS ↦ ?_⟩
  let S_U : UniformRel F ℛ D i := ⟨S, isUniform_of_fixed_eq F ℛ D i actF hS⟩
  have hSfix : uniformPsi F ℛ D i actF S_U = S_U := UniformRel.ext hS.symm
  exact congrArg UniformRel.val (huniq S_U hSfix)

end UniformRelations

end Papers.arxiv_2207_07053
