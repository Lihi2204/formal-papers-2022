module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram Surat Chauhan, Debdas Ghosh, Qamrul
   Hasan Ansari, "Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its
   Applications to Interval Optimization", arXiv:2210.02852, https://arxiv.org/abs/2210.02852.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.IntervalCalculus.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interval Dominance Relations, Better Strict Dominance, and Comparable Maxima (`arXiv:2210.02852`)

This module formalizes Subsection 2.1 ("Arithmetic of Intervals and their Dominance Relation")
and Appendix A of Ram Surat Chauhan, Debdas Ghosh, and Qamrul
Hasan Ansari, *Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its
Applications to Interval Optimization* (`arXiv:2210.02852v1`), on `NonemptyInterval ℝ` and
`PaperLib.Analysis.IntervalCalculus.Basic`.

## Main declarations

* `markovSub_eq_iff_minkowski`: equivalence between `a = b + c ∨ b = a + (-c)` and
  `NonemptyInterval.markovSub a b`.
* `compStrictLe_iff_endpoints`, `IntervalsComparable`, `IntervalsIncomparable`,
  `intervalsIncomparable_iff_endpoints`.
* `not_compStrictLe_zero_of_compLe`, `not_compStrictLe_zero_of_add_of_compLe_zero`: dominance
  preservation and cancellation properties with respect to `0`.
* `BetterStrictDom`, `betterStrictDom_iff_compLt`: parametric better strict dominance and its
  endpoint characterization.
* `intervalMax`, `finsetIntervalMax`, `exists_mem_eq_finsetIntervalMax`: maximum of comparable
  intervals and nonempty finite pairwise-comparable families.

## Source correspondence

* `main.tex` (`arXiv:2210.02852v1`), Subsection 2.1 & Appendix A:
  * Definition at lines 309–313 -> `NonemptyInterval.markovSub`, `markovSub_eq_iff_minkowski`
  * `\label{interval_dominance}` (lines 317–329) -> `NonemptyInterval.compLe`,
    `NonemptyInterval.compStrictLe`, `compStrictLe_iff_endpoints`, `IntervalsComparable`,
    `IntervalsIncomparable`
  * `\label{forfrechet}` & `\label{nbe}` ->
    `not_compStrictLe_zero_of_compLe`, `not_compStrictLe_zero_of_add_of_compLe_zero`
  * `\label{better}` & `\label{rr}` -> `BetterStrictDom`, `betterStrictDom_iff_compLt`
  * `\label{irnorm}` & `\label{max}` -> `NonemptyInterval.instNorm`, `intervalMax`,
    `finsetIntervalMax`
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2210_02852

open NonemptyInterval
open scoped IntervalCalculus

/-! ### Generalized Hukuhara difference and interval dominance -/

/-- Equivalence between the Minkowski-equation definition of the generalized Hukuhara difference
(`a = b + c ∨ b = a + (-c)`) and the explicit endpoint formula `NonemptyInterval.markovSub a b`. -/
theorem markovSub_eq_iff_minkowski (a b c : NonemptyInterval ℝ) :
    c = markovSub a b ↔ a = b + c ∨ b = a + (-c) := by
  constructor
  · rintro rfl
    rcases le_total (a.fst - b.fst) (a.snd - b.snd) with h | h
    · left
      ext
      · simp [fst_markovSub, min_eq_left h]
      · simp [snd_markovSub, max_eq_right h]
    · right
      ext
      · simp [snd_markovSub, max_eq_left h]
      · simp [fst_markovSub, min_eq_right h]
  · rintro (rfl | h)
    · have h0 : markovSub (b + c) (b + 0) = markovSub c 0 := add_markovSub_add_left b c 0
      rw [add_zero, markovSub_zero] at h0
      exact h0.symm
    · have hsub : markovSub a (a + (-c)) = c := by
        have h0 : markovSub (0 + a) ((-c) + a) = markovSub 0 (-c) :=
          add_markovSub_add 0 (-c) a
        rw [zero_add, add_comm (-c) a] at h0
        rw [h0, zero_markovSub_eq_neg, neg_neg]
      exact (h ▸ hsub).symm

/-- Endpoint disjunction for strict interval dominance `compStrictLe`, matching `(a.fst ≤ b.fst ∧
a.snd < b.snd) ∨ (a.fst < b.fst ∧ a.snd ≤ b.snd)`. -/
theorem compStrictLe_iff_endpoints (a b : NonemptyInterval ℝ) :
    compStrictLe a b ↔ (a.fst ≤ b.fst ∧ a.snd < b.snd) ∨ (a.fst < b.fst ∧ a.snd ≤ b.snd) := by
  rw [compStrictLe_def]
  constructor
  · rintro ⟨h1, h2, hne⟩
    rcases h2.eq_or_lt with heq2 | hlt2
    · right
      refine ⟨lt_of_le_of_ne h1 fun heq1 ↦ hne ?_, h2⟩
      ext <;> assumption
    · exact .inl ⟨h1, hlt2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.le, fun h ↦ h2.ne (congrArg (fun x : NonemptyInterval ℝ ↦ x.snd) h)⟩
    · exact ⟨h1.le, h2, fun h ↦ h1.ne (congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) h)⟩

/-- Two compact real intervals are comparable when one dominates the other under `compLe`. -/
def IntervalsComparable (a b : NonemptyInterval ℝ) : Prop :=
  compLe a b ∨ compLe b a

theorem intervalsComparable_def (a b : NonemptyInterval ℝ) :
    IntervalsComparable a b ↔ compLe a b ∨ compLe b a := by rfl

@[simp]
theorem intervalsComparable_iff (a b : NonemptyInterval ℝ) :
    IntervalsComparable a b ↔ compLe a b ∨ compLe b a := by rfl

theorem intervalsComparable_refl (a : NonemptyInterval ℝ) : IntervalsComparable a a :=
  .inl (compLe_refl a)

theorem IntervalsComparable.symm {a b : NonemptyInterval ℝ} (h : IntervalsComparable a b) :
    IntervalsComparable b a :=
  Or.symm h

/-- Two compact real intervals are incomparable when neither dominates the other under `compLe`. -/
def IntervalsIncomparable (a b : NonemptyInterval ℝ) : Prop :=
  ¬ compLe a b ∧ ¬ compLe b a

theorem intervalsIncomparable_def (a b : NonemptyInterval ℝ) :
    IntervalsIncomparable a b ↔ ¬ compLe a b ∧ ¬ compLe b a := by rfl

@[simp]
theorem intervalsIncomparable_iff (a b : NonemptyInterval ℝ) :
    IntervalsIncomparable a b ↔ ¬ compLe a b ∧ ¬ compLe b a := by rfl

theorem IntervalsIncomparable.symm {a b : NonemptyInterval ℝ} (h : IntervalsIncomparable a b) :
    IntervalsIncomparable b a :=
  ⟨h.2, h.1⟩

theorem not_intervalsComparable_iff (a b : NonemptyInterval ℝ) :
    ¬ IntervalsComparable a b ↔ IntervalsIncomparable a b := by
  rw [intervalsComparable_iff, intervalsIncomparable_iff, not_or]

theorem intervalsIncomparable_iff_endpoints (a b : NonemptyInterval ℝ) :
    IntervalsIncomparable a b ↔
      (a.fst < b.fst ∧ b.snd < a.snd) ∨ (b.fst < a.fst ∧ a.snd < b.snd) := by
  simp only [intervalsIncomparable_iff, compLe_def, not_and_or, not_le]
  have ha := a.fst_le_snd
  have hb := b.fst_le_snd
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · linarith
    · exact .inr ⟨h1, h2⟩
    · exact .inl ⟨h2, h1⟩
    · linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨.inr h2, .inl h1⟩
    · exact ⟨.inl h1, .inr h2⟩

theorem not_compStrictLe_of_compLe {a b : NonemptyInterval ℝ} (h : compLe a b) :
    ¬ compStrictLe b a := by
  intro hba
  exact hba.2.2 (compLe_antisymm hba.compLe h)

theorem compStrictLe_of_compLe_of_compStrictLe {a b c : NonemptyInterval ℝ}
    (hab : compLe a b) (hbc : compStrictLe b c) : compStrictLe a c := by
  have hbcle : compLe b c := hbc.compLe
  rw [compStrictLe_def] at hbc ⊢
  exact ⟨hab.1.trans hbc.1, hab.2.trans hbc.2.1,
    fun h ↦ hbc.2.2 (compLe_antisymm hbcle (h ▸ hab))⟩

theorem compStrictLe_of_compStrictLe_of_compLe {a b c : NonemptyInterval ℝ}
    (hab : compStrictLe a b) (hbc : compLe b c) : compStrictLe a c := by
  have hable : compLe a b := hab.compLe
  rw [compStrictLe_def] at hab ⊢
  exact ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2,
    fun h ↦ hab.2.2 (compLe_antisymm hable (h ▸ hbc))⟩

theorem compStrictLe_zero_iff (a : NonemptyInterval ℝ) :
    compStrictLe a 0 ↔ a.snd < 0 ∨ (a.fst < 0 ∧ a.snd = 0) := by
  rw [compStrictLe_iff_endpoints]
  simp only [toProd_zero, Prod.fst_zero, Prod.snd_zero]
  have ha := a.fst_le_snd
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
    · exact .inl h2
    · rcases h2.eq_or_lt with heq | hlt
      · exact .inr ⟨h1, heq⟩
      · exact .inl hlt
  · rintro (h2 | ⟨h1, h2⟩)
    · exact .inl ⟨ha.trans h2.le, h2⟩
    · exact .inr ⟨h1, h2.le⟩

theorem not_compStrictLe_zero_iff (a : NonemptyInterval ℝ) :
    ¬ compStrictLe a 0 ↔ 0 < a.snd ∨ a = 0 := by
  rw [compStrictLe_zero_iff]
  have ha := a.fst_le_snd
  constructor
  · intro h
    push Not at h
    rcases h.1.eq_or_lt with heq | hlt
    · right
      have hf : a.fst = 0 := by
        by_contra hne
        exact absurd heq.symm (h.2 (lt_of_le_of_ne (ha.trans heq.symm.le) hne))
      ext <;> simp [hf, heq.symm]
    · exact .inl hlt
  · rintro (hlt | rfl)
    · rintro (h | ⟨_, h⟩) <;> linarith
    · simp

theorem zero_not_compStrictLe_iff (a : NonemptyInterval ℝ) :
    ¬ compStrictLe 0 a ↔ a.fst < 0 ∨ a = 0 := by
  rw [compStrictLe_iff_endpoints]
  simp only [toProd_zero, Prod.fst_zero, Prod.snd_zero]
  have ha := a.fst_le_snd
  constructor
  · intro h
    push Not at h
    rcases lt_trichotomy a.fst 0 with hlt | heq | hgt
    · exact .inl hlt
    · right
      have hs : a.snd ≤ 0 := h.1 heq.symm.le
      ext <;> simp [heq, le_antisymm hs (heq ▸ ha)]
    · exfalso
      linarith [h.2 hgt]
  · rintro (hlt | rfl)
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith
    · simp

/-- Monotonicity of non-strict-dominance of zero: if `¬ compStrictLe b 0` and `compLe b a`, then
`¬ compStrictLe a 0`. -/
theorem not_compStrictLe_zero_of_compLe {a b : NonemptyInterval ℝ}
    (hb : ¬ compStrictLe b 0) (hba : compLe b a) : ¬ compStrictLe a 0 :=
  fun ha ↦ hb (compStrictLe_of_compLe_of_compStrictLe hba ha)

/-- Additive cancellation of non-strict-dominance of zero against a nonpositive interval: if
`¬ compStrictLe (a + b) 0` and `compLe b 0`, then `¬ compStrictLe a 0`. -/
theorem not_compStrictLe_zero_of_add_of_compLe_zero {a b : NonemptyInterval ℝ}
    (hab : ¬ compStrictLe (a + b) 0) (hb : compLe b 0) : ¬ compStrictLe a 0 := by
  intro ha
  apply hab
  rw [compStrictLe_def] at ha ⊢
  rw [compLe_def] at hb
  simp only [fst_add, snd_add, toProd_zero, Prod.fst_zero, Prod.snd_zero] at ha hb ⊢
  refine ⟨by linarith, by linarith, fun hsum ↦ ha.2.2 ?_⟩
  have hf : a.fst + b.fst = 0 := congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) hsum
  have hs : a.snd + b.snd = 0 := congrArg (fun x : NonemptyInterval ℝ ↦ x.snd) hsum
  ext <;> simp <;> linarith

theorem compLe_add {a₁ b₁ a₂ b₂ : NonemptyInterval ℝ}
    (h₁ : compLe a₁ b₁) (h₂ : compLe a₂ b₂) : compLe (a₁ + a₂) (b₁ + b₂) :=
  ⟨add_le_add h₁.1 h₂.1, add_le_add h₁.2 h₂.2⟩

theorem compLe_sum {ι : Type*} {s : Finset ι} {f g : ι → NonemptyInterval ℝ}
    (h : ∀ i ∈ s, compLe (f i) (g i)) : compLe (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact compLe_refl 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact compLe_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem compLe_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {a b : NonemptyInterval ℝ}
    (hab : compLe a b) : compLe (c • a) (c • b) := by
  rw [smul_of_nonneg hc, smul_of_nonneg hc, compLe_def]
  exact ⟨mul_le_mul_of_nonneg_left hab.1 hc, mul_le_mul_of_nonneg_left hab.2 hc⟩

theorem compStrictLe_smul_of_pos {c : ℝ} (hc : 0 < c) {a b : NonemptyInterval ℝ}
    (hab : compStrictLe a b) : compStrictLe (c • a) (c • b) := by
  rw [compStrictLe_iff_endpoints] at hab ⊢
  rw [smul_of_nonneg hc.le, smul_of_nonneg hc.le]
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨mul_le_mul_of_nonneg_left h1 hc.le, mul_lt_mul_of_pos_left h2 hc⟩
  · exact .inr ⟨mul_lt_mul_of_pos_left h1 hc, mul_le_mul_of_nonneg_left h2 hc.le⟩

theorem markovSub_compLe_markovSub_right {a b : NonemptyInterval ℝ} (c : NonemptyInterval ℝ)
    (hab : compLe a b) : compLe (markovSub a c) (markovSub b c) := by
  rw [compLe_def, fst_markovSub, fst_markovSub, snd_markovSub, snd_markovSub]
  exact ⟨min_le_min (sub_le_sub_right hab.1 _) (sub_le_sub_right hab.2 _),
    max_le_max (sub_le_sub_right hab.1 _) (sub_le_sub_right hab.2 _)⟩

theorem compLe_iff_markovSub_compLe_zero (a b : NonemptyInterval ℝ) :
    compLe a b ↔ compLe (markovSub a b) 0 := by
  simp only [compLe_def, fst_markovSub, snd_markovSub, toProd_zero, Prod.fst_zero, Prod.snd_zero,
    min_le_iff, max_le_iff, sub_nonpos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨.inl h1, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem compStrictLe_iff_markovSub_compStrictLe_zero (a b : NonemptyInterval ℝ) :
    compStrictLe a b ↔ compStrictLe (markovSub a b) 0 := by
  constructor
  · intro h
    refine ⟨((compLe_iff_markovSub_compLe_zero a b).mp h.compLe).1,
      ((compLe_iff_markovSub_compLe_zero a b).mp h.compLe).2,
      fun hab ↦ h.2.2 (markovSub_eq_zero_iff.mp hab)⟩
  · intro h
    refine ⟨((compLe_iff_markovSub_compLe_zero a b).mpr h.compLe).1,
      ((compLe_iff_markovSub_compLe_zero a b).mpr h.compLe).2, ?_⟩
    exact fun hab ↦ h.2.2 (markovSub_eq_zero_iff.mpr hab)

theorem compLe_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {f g : α → NonemptyInterval ℝ} {a b : NonemptyInterval ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (hfg : ∀ᶠ x in l, compLe (f x) (g x)) : compLe a b := by
  rw [tendsto_iff_endpoints] at hf hg
  exact ⟨le_of_tendsto_of_tendsto hf.1 hg.1 (hfg.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto hf.2 hg.2 (hfg.mono fun _ h ↦ h.2)⟩

/-- Parametric better strict dominance relation: `a(t) < b(t)` for every `t ∈ [0, 1]`, where
`a(t) = a.fst + t * (a.snd - a.fst)`. -/
def BetterStrictDom (a b : NonemptyInterval ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, a.fst + t * (a.snd - a.fst) < b.fst + t * (b.snd - b.fst)

theorem betterStrictDom_def (a b : NonemptyInterval ℝ) :
    BetterStrictDom a b ↔
      ∀ t ∈ Icc (0 : ℝ) 1, a.fst + t * (a.snd - a.fst) < b.fst + t * (b.snd - b.fst) := by rfl

/-- Equivalence between parametric better strict dominance and strict endpoint inequality
`compLt a b` (`a.fst < b.fst ∧ a.snd < b.snd`). -/
theorem betterStrictDom_iff_compLt (a b : NonemptyInterval ℝ) :
    BetterStrictDom a b ↔ compLt a b := by
  rw [betterStrictDom_def, compLt_def]
  constructor
  · intro h
    have h0 := h 0 ⟨le_rfl, zero_le_one⟩
    have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ t ⟨ht0, ht1⟩
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hrewrite : ∀ x : NonemptyInterval ℝ,
        x.fst + t * (x.snd - x.fst) = (1 - t) * x.fst + t * x.snd := fun _ ↦ by ring
    rw [hrewrite a, hrewrite b]
    rcases ht0.eq_or_lt with rfl | htpos
    · simpa using h1
    · have hle : (1 - t) * a.fst ≤ (1 - t) * b.fst := mul_le_mul_of_nonneg_left h1.le h1t
      have hlt : t * a.snd < t * b.snd := mul_lt_mul_of_pos_left h2 htpos
      linarith

/-! ### Interval maximum on comparable families -/

/-- Endpointwise maximum of two compact intervals, which equals `b` whenever `compLe a b`. -/
def intervalMax (a b : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(max a.fst b.fst, max a.snd b.snd), max_le_max a.fst_le_snd b.fst_le_snd⟩

theorem intervalMax_def (a b : NonemptyInterval ℝ) :
    intervalMax a b =
      ⟨(max a.fst b.fst, max a.snd b.snd), max_le_max a.fst_le_snd b.fst_le_snd⟩ := by rfl

@[simp]
theorem fst_intervalMax (a b : NonemptyInterval ℝ) :
    (intervalMax a b).fst = max a.fst b.fst := by rfl

@[simp]
theorem snd_intervalMax (a b : NonemptyInterval ℝ) :
    (intervalMax a b).snd = max a.snd b.snd := by rfl

/-- When `compLe a b`, the maximum of the comparable intervals `a` and `b` is `b`. -/
theorem intervalMax_eq_right_of_compLe {a b : NonemptyInterval ℝ} (h : compLe a b) :
    intervalMax a b = b := by
  ext
  · exact max_eq_right h.1
  · exact max_eq_right h.2

theorem intervalMax_eq_left_of_compLe {a b : NonemptyInterval ℝ} (h : compLe b a) :
    intervalMax a b = a := by
  ext
  · exact max_eq_left h.1
  · exact max_eq_left h.2

/-- Endpointwise maximum of a nonempty finite family of compact intervals; on pairwise comparable
families this coincides with the unique `compLe`-greatest member of the family. -/
def finsetIntervalMax {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(s.sup' hs fun i ↦ (f i).fst, s.sup' hs fun i ↦ (f i).snd),
    Finset.sup'_le hs _ fun i hi ↦ (f i).fst_le_snd.trans (Finset.le_sup' (fun j ↦ (f j).snd) hi)⟩

@[simp]
theorem fst_finsetIntervalMax {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → NonemptyInterval ℝ) :
    (finsetIntervalMax s hs f).fst = s.sup' hs fun i ↦ (f i).fst := by rfl

@[simp]
theorem snd_finsetIntervalMax {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → NonemptyInterval ℝ) :
    (finsetIntervalMax s hs f).snd = s.sup' hs fun i ↦ (f i).snd := by rfl

theorem compLe_finsetIntervalMax {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → NonemptyInterval ℝ) {i : ι} (hi : i ∈ s) :
    compLe (f i) (finsetIntervalMax s hs f) :=
  ⟨Finset.le_sup' (fun j ↦ (f j).fst) hi, Finset.le_sup' (fun j ↦ (f j).snd) hi⟩

theorem finsetIntervalMax_compLe_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → NonemptyInterval ℝ} {b : NonemptyInterval ℝ} :
    compLe (finsetIntervalMax s hs f) b ↔ ∀ i ∈ s, compLe (f i) b := by
  simp only [compLe_def, fst_finsetIntervalMax, snd_finsetIntervalMax, Finset.sup'_le_iff]
  exact ⟨fun ⟨h1, h2⟩ i hi ↦ ⟨h1 i hi, h2 i hi⟩,
    fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩⟩

/-- Every nonempty finite pairwise-comparable family of compact intervals attains its
`finsetIntervalMax` at some index in the family. -/
theorem exists_mem_eq_finsetIntervalMax {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → NonemptyInterval ℝ}
    (hcomp : ∀ i ∈ s, ∀ j ∈ s, IntervalsComparable (f i) (f j)) :
    ∃ i₀ ∈ s, finsetIntervalMax s hs f = f i₀ ∧ ∀ j ∈ s, compLe (f j) (f i₀) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · refine ⟨a, Finset.mem_singleton_self a, ?_, ?_⟩
      · ext <;> simp
      · intro j hj
        rw [Finset.mem_singleton.mp hj]
        exact compLe_refl _
    · have hcomp_t : ∀ i ∈ t, ∀ j ∈ t, IntervalsComparable (f i) (f j) := fun i hi j hj ↦
        hcomp i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      obtain ⟨i₀, hi₀, _, hmax_t⟩ := ih ht hcomp_t
      have hcmp := hcomp a (Finset.mem_insert_self a t) i₀ (Finset.mem_insert_of_mem hi₀)
      rcases hcmp with hai₀ | hi₀a
      · have hall : ∀ j ∈ insert a t, compLe (f j) (f i₀) := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjt
          · exact hai₀
          · exact hmax_t j hjt
        refine ⟨i₀, Finset.mem_insert_of_mem hi₀, ?_, hall⟩
        exact compLe_antisymm ((finsetIntervalMax_compLe_iff hs).mpr hall)
          (compLe_finsetIntervalMax hs f (Finset.mem_insert_of_mem hi₀))
      · have hall : ∀ j ∈ insert a t, compLe (f j) (f a) := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjt
          · exact compLe_refl _
          · exact compLe_trans (hmax_t j hjt) hi₀a
        refine ⟨a, Finset.mem_insert_self a t, ?_, hall⟩
        exact compLe_antisymm ((finsetIntervalMax_compLe_iff hs).mpr hall)
          (compLe_finsetIntervalMax hs f (Finset.mem_insert_self a t))

end Papers.arxiv_2210_02852
