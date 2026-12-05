module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2205_00336.UnitRademacher

import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Countable Rational Step Approximation for Bounded-Variation and Monotone Classes

Constructs countable dense rational step-function subfamilies `ratUnitMonoClass ⊆ unitMonoClass`
and `ratUnitBVClass ⊆ unitBVClass`, proves measurability of bounded-variation functions, and
establishes simultaneous pointwise and weighted $L^1$ approximation for `unitMonoClass` and
`unitBVClass` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_00336.ratStepFun`,
  `Papers.arxiv_2205_00336.ratUnitMonoClass`, `Papers.arxiv_2205_00336.ratUnitBVClass`:
  countable rational step-function subfamilies.
- `Papers.arxiv_2205_00336.countable_ratUnitMonoClass`,
  `Papers.arxiv_2205_00336.countable_ratUnitBVClass`,
  `Papers.arxiv_2205_00336.ratUnitMonoClass_subset`,
  `Papers.arxiv_2205_00336.ratUnitBVClass_subset`: countability and inclusion properties.
- `Papers.arxiv_2205_00336.measurable_of_boundedVariationOn`: measurability of bounded-TV
  functions on `Set.univ`.
- `Papers.arxiv_2205_00336.exists_ratUnitMonoClass_approx`,
  `Papers.arxiv_2205_00336.exists_ratUnitBVClass_approx`: simultaneous pointwise and weighted
  $L^1$ approximation lemmas.

## Source correspondence

Supports the measurability and countable-supremum reduction in the empirical-process bounds of
`supplement.tex` (`\ref{thrm-pwl-rate}`, `\ref{thrm-pwc-rate}`,
and `\ref{corollary-pwc-rate}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_00336

/-! ### 2. Countable Rational Step Approximation -/

section RatStepApproximation

/-- Piecewise-constant rational step function evaluated via the number of knots `k i ≤ t`. -/
def ratStepFun {m : ℕ} (k : Fin m → ℚ) (v : Fin (m + 1) → ℚ) (t : ℝ) : ℝ :=
  v ⟨(Finset.univ.filter fun i : Fin m ↦ (k i : ℝ) ≤ t).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin m))⟩

lemma ratStepFun_def {m : ℕ} (k : Fin m → ℚ) (v : Fin (m + 1) → ℚ) (t : ℝ) :
    ratStepFun k v t =
      v ⟨(Finset.univ.filter fun i : Fin m ↦ (k i : ℝ) ≤ t).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin m))⟩ := rfl

@[simp, grind =]
theorem ratStepFun_apply {m : ℕ} (k : Fin m → ℚ) (v : Fin (m + 1) → ℚ) (t : ℝ) :
    ratStepFun k v t =
      v ⟨(Finset.univ.filter fun i : Fin m ↦ (k i : ℝ) ≤ t).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin m))⟩ := rfl

/-- Countable rational step functions inside `unitMonoClass`. -/
def ratUnitMonoClass : Set (ℝ → ℝ) :=
  {q | ∃ p : Σ m : ℕ, (Fin m → ℚ) × (Fin (m + 1) → ℚ), q = ratStepFun p.2.1 p.2.2} ∩
    unitMonoClass

/-- Countable rational step functions inside `unitBVClass`. -/
def ratUnitBVClass : Set (ℝ → ℝ) :=
  {q | ∃ p : Σ m : ℕ, (Fin m → ℚ) × (Fin (m + 1) → ℚ), q = ratStepFun p.2.1 p.2.2} ∩
    unitBVClass

theorem countable_ratUnitMonoClass : ratUnitMonoClass.Countable :=
  (Set.countable_range fun p : Σ m : ℕ, (Fin m → ℚ) × (Fin (m + 1) → ℚ) ↦
    ratStepFun p.2.1 p.2.2).mono fun _ h ↦ let ⟨p, hp⟩ := h.1; Set.mem_range.mpr ⟨p, hp.symm⟩

theorem countable_ratUnitBVClass : ratUnitBVClass.Countable :=
  (Set.countable_range fun p : Σ m : ℕ, (Fin m → ℚ) × (Fin (m + 1) → ℚ) ↦
    ratStepFun p.2.1 p.2.2).mono fun _ h ↦ let ⟨p, hp⟩ := h.1; Set.mem_range.mpr ⟨p, hp.symm⟩

theorem ratUnitMonoClass_subset : ratUnitMonoClass ⊆ unitMonoClass := Set.inter_subset_right

theorem ratUnitBVClass_subset : ratUnitBVClass ⊆ unitBVClass := Set.inter_subset_right

private lemma measurable_ratStepFun {m : ℕ} (k : Fin m → ℚ) (v : Fin (m + 1) → ℚ) :
    Measurable (ratStepFun k v) := by
  let f : ℝ → (Fin m → Bool) := fun t i ↦ if (k i : ℝ) ≤ t then true else false
  let g : (Fin m → Bool) → ℝ := fun b ↦
    v ⟨(Finset.univ.filter fun i : Fin m ↦ b i = true).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin m))⟩
  have hf : Measurable f := measurable_pi_iff.mpr fun i ↦
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hg : Measurable g := by
    have heq : g = fun b ↦ ∑ b' : Fin m → Bool, ({b'} : Set _).indicator (fun _ ↦ g b') b := by
      ext b; simp [Set.indicator_apply]
    rw [heq]
    exact Finset.measurable_sum _ fun b' _ ↦ measurable_const.indicator (measurableSet_singleton b')
  have hcomp : ratStepFun k v = g ∘ f := funext fun t ↦ by simp [ratStepFun, f, g]
  rw [hcomp]; exact hg.comp hf

private lemma monotone_ratStepFun {m : ℕ} (k : Fin m → ℚ) {v : Fin (m + 1) → ℚ}
    (hv : Monotone v) : Monotone (ratStepFun k v) := fun _ _ hle ↦ by
  refine (Rat.cast_le (K := ℝ)).mpr (hv (Fin.mk_le_mk.mpr (Finset.card_le_card fun i hi ↦ ?_)))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hle

private lemma edist_fin_le_sum {m : ℕ} (v : Fin (m + 1) → ℚ) (a b : ℕ) (hb : b ≤ m) :
    ∀ ha : a ≤ b,
      edist (v ⟨b, Nat.lt_succ_of_le hb⟩ : ℝ) (v ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩ : ℝ) ≤
        ∑ s : Fin m, if a ≤ s.1 ∧ s.1 < b then
          ENNReal.ofReal |(v s.succ : ℝ) - v s.castSucc| else 0 := by
  induction b with
  | zero =>
    intro ha; obtain rfl : a = 0 := by omega
    rw [edist_self]; exact bot_le
  | succ b' ih =>
    intro ha
    rcases eq_or_lt_of_le ha with rfl | hlt
    · rw [edist_self]; exact bot_le
    · have hb' : b' < m := hb
      let s₀ : Fin m := ⟨b', hb'⟩
      have ihb := ih (Nat.le_of_lt hb) (Nat.le_of_lt_succ hlt)
      have hsplit : ∑ s : Fin m, (if a ≤ s.1 ∧ s.1 < b' + 1 then
            ENNReal.ofReal |(v s.succ : ℝ) - v s.castSucc| else 0) =
          (∑ s : Fin m, if a ≤ s.1 ∧ s.1 < b' then
            ENNReal.ofReal |(v s.succ : ℝ) - v s.castSucc| else 0) +
          ENNReal.ofReal |(v s₀.succ : ℝ) - v s₀.castSucc| := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
        have hhead : (if a ≤ s₀.1 ∧ s₀.1 < b' + 1 then
            ENNReal.ofReal |(v s₀.succ : ℝ) - v s₀.castSucc| else 0) =
            ENNReal.ofReal |(v s₀.succ : ℝ) - v s₀.castSucc| :=
          ite_eq_left ⟨Nat.le_of_lt_succ hlt, Nat.lt_succ_self b'⟩
        have hhead0 : (if a ≤ s₀.1 ∧ s₀.1 < b' then
            ENNReal.ofReal |(v s₀.succ : ℝ) - v s₀.castSucc| else 0) = 0 :=
          ite_eq_right fun h ↦ absurd h.2 (lt_irrefl b')
        have hrest : ∑ s ∈ Finset.univ.erase s₀, (if a ≤ s.1 ∧ s.1 < b' + 1 then
              ENNReal.ofReal |(v s.succ : ℝ) - v s.castSucc| else 0) =
            ∑ s ∈ Finset.univ.erase s₀, (if a ≤ s.1 ∧ s.1 < b' then
              ENNReal.ofReal |(v s.succ : ℝ) - v s.castSucc| else 0) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hne : s.1 ≠ b' := fun heq ↦ (Finset.mem_erase.mp hs).1 (Fin.ext heq)
          simp only [show s.1 < b' + 1 ↔ s.1 < b' by omega]
        rw [hhead, hrest, add_comm, ← Finset.add_sum_erase Finset.univ
          (fun s : Fin m ↦ if a ≤ s.1 ∧ s.1 < b' then
            ENNReal.ofReal |(v s.succ : ℝ) - v s.castSucc| else 0)
          (Finset.mem_univ s₀), hhead0, zero_add]
      rw [hsplit]
      calc edist (v ⟨b' + 1, Nat.lt_succ_of_le hb⟩ : ℝ)
              (v ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩ : ℝ)
          ≤ edist (v ⟨b' + 1, Nat.lt_succ_of_le hb⟩ : ℝ) (v ⟨b', Nat.lt_succ_of_le hb'.le⟩ : ℝ) +
              edist (v ⟨b', Nat.lt_succ_of_le hb'.le⟩ : ℝ)
                (v ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩ : ℝ) := edist_triangle _ _ _
        _ = ENNReal.ofReal |(v s₀.succ : ℝ) - v s₀.castSucc| +
              edist (v ⟨b', Nat.lt_succ_of_le hb'.le⟩ : ℝ)
                (v ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩ : ℝ) := by
            rw [edist_dist, Real.dist_eq]; rfl
        _ = edist (v ⟨b', Nat.lt_succ_of_le hb'.le⟩ : ℝ)
                (v ⟨a, Nat.lt_succ_of_le (ha.trans hb)⟩ : ℝ) +
              ENNReal.ofReal |(v s₀.succ : ℝ) - v s₀.castSucc| := add_comm _ _
        _ ≤ (∑ s : Fin m, if a ≤ s.1 ∧ s.1 < b' then
                ENNReal.ofReal |(v s.succ : ℝ) - v s.castSucc| else 0) +
              ENNReal.ofReal |(v s₀.succ : ℝ) - v s₀.castSucc| := add_le_add ihb le_rfl

private lemma eVariationOn_ratStepFun_le {m : ℕ} (k : Fin m → ℚ) (v : Fin (m + 1) → ℚ) :
    eVariationOn (ratStepFun k v) Set.univ ≤
      ENNReal.ofReal (∑ s : Fin m, |(v s.succ : ℝ) - v s.castSucc|) := by
  let idx : ℝ → ℕ := fun t ↦ (Finset.univ.filter fun i : Fin m ↦ (k i : ℝ) ≤ t).card
  have hidx_le : ∀ t, idx t ≤ m := fun t ↦ (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
  have hidx_mono : Monotone idx := fun _ _ hle ↦ Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.trans hle
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  refine iSup_le fun ⟨p, u, hu, _⟩ ↦ ?_
  calc ∑ r ∈ Finset.range p, edist (ratStepFun k v (u (r + 1))) (ratStepFun k v (u r))
      ≤ ∑ r ∈ Finset.range p, ∑ s : Fin m,
          if idx (u r) ≤ s.1 ∧ s.1 < idx (u (r + 1)) then
            ENNReal.ofReal |(v s.succ : ℝ) - v s.castSucc| else 0 :=
        Finset.sum_le_sum fun r _ ↦ by
          dsimp only [ratStepFun]
          exact edist_fin_le_sum v (idx (u r)) (idx (u (r + 1))) (hidx_le _)
            (hidx_mono (hu (Nat.le_succ r)))
    _ = ∑ s : Fin m, ∑ r ∈ Finset.range p,
          if idx (u r) ≤ s.1 ∧ s.1 < idx (u (r + 1)) then
            ENNReal.ofReal |(v s.succ : ℝ) - v s.castSucc| else 0 := Finset.sum_comm
    _ ≤ ∑ s : Fin m, ENNReal.ofReal |(v s.succ : ℝ) - v s.castSucc| := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        by_cases hex : ∃ r ∈ Finset.range p, idx (u r) ≤ s.1 ∧ s.1 < idx (u (r + 1))
        · obtain ⟨r₀, hr₀, hcond⟩ := hex
          rw [Finset.sum_eq_single r₀ (fun r hr hne ↦ ite_eq_right fun hc ↦ hne (by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact absurd (lt_of_lt_of_le hc.2 (hidx_mono (hu (Nat.succ_le_of_lt hlt))))
                (not_lt_of_ge hcond.1)
            · exact absurd (lt_of_lt_of_le hcond.2 (hidx_mono (hu (Nat.succ_le_of_lt hgt))))
                (not_lt_of_ge hc.1))) (fun hn ↦ absurd hr₀ hn), ite_eq_left hcond]
        · exact (Finset.sum_eq_zero fun r hr ↦ ite_eq_right fun hc ↦ hex ⟨r, hr, hc⟩).trans_le
            bot_le

private lemma card_filter_knot_eq {N : ℕ} {knot : Fin N → ℚ} (hk : StrictMono knot)
    (s : Fin (N + 1)) {t : ℝ} (hlo : ∀ h0 : 0 < s.1, (knot ⟨s.1 - 1, by omega⟩ : ℝ) ≤ t)
    (hhi : ∀ hlt : s.1 < N, t < (knot ⟨s.1, hlt⟩ : ℝ)) :
    (Finset.univ.filter fun i : Fin N ↦ (knot i : ℝ) ≤ t).card = s.1 := by
  have hsub : (Finset.univ.filter fun i : Fin N ↦ (knot i : ℝ) ≤ t) =
      Finset.univ.filter fun i : Fin N ↦ i.1 < s.1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · by_contra! hle
      have hlt : s.1 < N := lt_of_le_of_lt hle i.isLt
      have h1 : (knot ⟨s.1, hlt⟩ : ℝ) ≤ (knot i : ℝ) :=
        Rat.cast_le.mpr (hk.monotone (Fin.mk_le_mk.mpr hle))
      linarith [hhi hlt]
    · have h0 : 0 < s.1 := Nat.zero_lt_of_lt hi
      exact (Rat.cast_le.mpr (hk.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hi)))).trans
        (hlo h0)
  have himg : (Finset.univ.filter fun i : Fin N ↦ i.1 < s.1) =
      Finset.univ.image (Fin.castLE (Nat.le_of_lt_succ s.isLt)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hsub, himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]

private lemma ratStepFun_partition_eval {m : ℕ} (hm : 0 < m) {a b : Fin m → ℚ}
    (ha_lt_b : ∀ j : Fin m, (a j : ℝ) < (b j : ℝ))
    (hb_lt_a : ∀ j : Fin (m - 1),
      (b ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ : ℝ) <
        (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ))
    (val : Fin (2 * m + 1) → ℚ) :
    ∃ k : Fin (2 * m) → ℚ,
      (∀ j : Fin m, ∀ t ∈ Set.Ico (a j : ℝ) (b j : ℝ),
        ratStepFun k val t = (val ⟨2 * j.1 + 1, by omega⟩ : ℝ)) ∧
      (∀ j : Fin (m - 1),
        ∀ t ∈ Set.Ico (b ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ : ℝ)
          (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ),
        ratStepFun k val t = (val ⟨2 * j.1 + 2, by omega⟩ : ℝ)) := by
  let knot : Fin (2 * m) → ℚ := fun k ↦
    if k.1 % 2 = 0 then a ⟨k.1 / 2, by omega⟩ else b ⟨k.1 / 2, by omega⟩
  have hknot_step : ∀ (i : ℕ) (hi : i + 1 < 2 * m),
      knot ⟨i, by omega⟩ < knot ⟨i + 1, hi⟩ := fun i hi ↦ by
    rcases Nat.mod_two_eq_zero_or_one i with heven | hodd
    · simp only [knot, heven, ↓reduceIte, show (i + 1) % 2 = 1 by omega,
        show (i + 1) / 2 = i / 2 by omega]
      exact Rat.cast_lt.mp (ha_lt_b ⟨i / 2, by omega⟩)
    · simp only [knot, hodd, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
        show (i + 1) % 2 = 0 by omega, show (i + 1) / 2 = i / 2 + 1 by omega]
      exact Rat.cast_lt.mp (hb_lt_a ⟨i / 2, by omega⟩)
  have hknot_strict : StrictMono knot := fun i j hij ↦ by
    have hnat : ∀ d a b : ℕ, ∀ ha : a < 2 * m, ∀ hb : b < 2 * m,
        b = a + d + 1 → knot ⟨a, ha⟩ < knot ⟨b, hb⟩ := fun d ↦ by
      induction d with
      | zero => intro a b ha hb h; subst h; exact hknot_step a hb
      | succ d ih =>
        intro a b ha hb h
        exact (ih a (a + d + 1) ha (by omega) rfl).trans
          (by have := hknot_step (a + d + 1) (by omega); subst h; exact this)
    exact hnat (j.1 - i.1 - 1) i.1 j.1 i.isLt j.isLt (by omega)
  refine ⟨knot, fun j t ht ↦ ?_, fun j t ht ↦ ?_⟩
  · have hc := card_filter_knot_eq hknot_strict ⟨2 * j.1 + 1, by omega⟩
      (fun _ ↦ by simpa [knot] using ht.1)
      (fun hlt ↦ by simpa [knot, show (2 * j.1 + 1) % 2 = 1 by omega,
        show (2 * j.1 + 1) / 2 = j.1 by omega] using ht.2)
    dsimp only [ratStepFun]
    exact congrArg (fun i : Fin (2 * m + 1) ↦ (val i : ℝ)) (Fin.ext (by simpa using hc))
  · have hj := j.isLt
    have hc := card_filter_knot_eq hknot_strict ⟨2 * j.1 + 2, by omega⟩
      (fun _ ↦ by
        simpa [knot, show (2 * j.1 + 1) % 2 = 1 by omega,
          show (2 * j.1 + 1) / 2 = j.1 by omega] using ht.1)
      (fun hlt ↦ by
        simpa [knot, show (2 * j.1 + 2) % 2 = 0 by omega,
          show (2 * j.1 + 2) / 2 = j.1 + 1 by omega] using ht.2)
    dsimp only [ratStepFun]
    exact congrArg (fun i : Fin (2 * m + 1) ↦ (val i : ℝ)) (Fin.ext (by simpa using hc))

private lemma abs_sub_le_varIic {v : ℝ → ℝ} (hv : BoundedVariationOn v Set.univ)
    {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    |v t₂ - v t₁| ≤
      (eVariationOn v (Set.Iic t₂)).toReal - (eVariationOn v (Set.Iic t₁)).toReal := by
  have hfin_Icc : eVariationOn v (Set.Icc t₁ t₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hv (eVariationOn.mono _ (Set.subset_univ _))
  have hfin_Iic₁ : eVariationOn v (Set.Iic t₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hv (eVariationOn.mono _ (Set.subset_univ _))
  have hunion : Set.Iic t₁ ∪ Set.Icc t₁ t₂ = Set.Iic t₂ := by
    ext z; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
    refine ⟨fun h ↦ by rcases h with h | ⟨_, h2⟩ <;> linarith, fun h ↦ ?_⟩
    rcases le_or_gt z t₁ with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1.le, h⟩
  have hadd : eVariationOn v (Set.Iic t₂) =
      eVariationOn v (Set.Iic t₁) + eVariationOn v (Set.Icc t₁ t₂) := by
    rw [← hunion]; exact eVariationOn.union v isGreatest_Iic (isLeast_Icc hle)
  have haddR : (eVariationOn v (Set.Iic t₂)).toReal =
      (eVariationOn v (Set.Iic t₁)).toReal + (eVariationOn v (Set.Icc t₁ t₂)).toReal := by
    rw [hadd, ENNReal.toReal_add hfin_Iic₁ hfin_Icc]
  have hreal : |v t₂ - v t₁| ≤ (eVariationOn v (Set.Icc t₁ t₂)).toReal := by
    simpa [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hfin_Icc
        (eVariationOn.edist_le v (Set.right_mem_Icc.mpr hle) (Set.left_mem_Icc.mpr hle))
  linarith

theorem measurable_of_boundedVariationOn {v : ℝ → ℝ} (hv : BoundedVariationOn v Set.univ) :
    Measurable v := by
  let V : ℝ → ℝ := fun t ↦ (eVariationOn v (Set.Iic t)).toReal
  have hV_mono : Monotone V := fun _ _ hle ↦
    ENNReal.toReal_mono (ne_top_of_le_ne_top hv (eVariationOn.mono _ (Set.subset_univ _)))
      (eVariationOn.mono _ (Set.Iic_subset_Iic.mpr hle))
  have hW_mono : Monotone (fun t ↦ V t - v t) := fun t₁ t₂ hle ↦ by
    have h := (le_abs_self (v t₂ - v t₁)).trans (abs_sub_le_varIic hv hle)
    dsimp only [V] at *; linarith
  have heq : v = fun t ↦ V t - (V t - v t) := funext fun _ ↦ by ring
  rw [heq]; exact hV_mono.measurable.sub hW_mono.measurable

private lemma tendsto_measure_Ioo_diff_singleton {μ : Measure ℝ} [IsFiniteMeasure μ] (y : ℝ) :
    Tendsto (fun k : ℕ ↦
      μ (Set.Ioo (y - ((k : ℝ) + 1)⁻¹) (y + ((k : ℝ) + 1)⁻¹) \ {y})) atTop (𝓝 0) := by
  let E : ℕ → Set ℝ := fun k ↦ Set.Ioo (y - ((k : ℝ) + 1)⁻¹) (y + ((k : ℝ) + 1)⁻¹) \ {y}
  have hinter : (⋂ k : ℕ, E k) = ∅ := by
    ext z; simp only [E, Set.mem_iInter, Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    intro hz
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr (hz 0).2))
    have hlt : |z - y| < ((k : ℝ) + 1)⁻¹ :=
      abs_lt.mpr ⟨by linarith [(hz k).1.1], by linarith [(hz k).1.2]⟩
    rw [one_div] at hk; linarith
  have hten := tendsto_measure_iInter_atTop (s := E)
    (fun _ ↦ (measurableSet_Ioo.diff (measurableSet_singleton y)).nullMeasurableSet)
    (fun i j hij _ hz ↦
      have hinv : ((j : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ := by gcongr
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)
    ⟨0, measure_ne_top μ _⟩
  simpa only [E, hinter, measure_empty, Function.comp_def] using hten

private lemma tendsto_measure_compl_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Tendsto (fun k : ℕ ↦ μ (Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ) atTop (𝓝 0) := by
  let E : ℕ → Set ℝ := fun k ↦ (Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ
  have hinter : (⋂ k : ℕ, E k) = ∅ := by
    ext z; simp only [E, Set.mem_iInter, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false]
    intro hz; obtain ⟨k, hk⟩ := exists_nat_ge |z|; exact hz k (abs_le.mp hk)
  have hten := tendsto_measure_iInter_atTop (s := E)
    (fun _ ↦ measurableSet_Icc.compl.nullMeasurableSet)
    (fun _ _ hij ↦ Set.compl_subset_compl.mpr
      (Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hij)) (Nat.cast_le.mpr hij)))
    ⟨0, measure_ne_top μ _⟩
  simpa only [E, hinter, measure_empty, Function.comp_def] using hten

private lemma isFiniteMeasure_sum_withDensity {n : ℕ} (ν : Fin n → Measure ℝ)
    {w : Fin n → ℝ → ℝ} (hw : ∀ i, Integrable (fun y ↦ |w i y|) (ν i)) :
    IsFiniteMeasure (Measure.sum fun i : Fin n ↦
      (ν i).withDensity (fun y ↦ ENNReal.ofReal |w i y|)) := ⟨by
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_abs] using
      (hw i).hasFiniteIntegral⟩

private lemma exists_ratMeasurePartition {n : ℕ} (x : Fin n → ℝ)
    {ν : Fin n → Measure ℝ} {w : Fin n → ℝ → ℝ} (hw : ∀ i, Integrable (fun y ↦ |w i y|) (ν i))
    (V : ℝ → ℝ) (hV_mono : Monotone V) (hV01 : ∀ t, V t ∈ Set.Icc 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    let μ := Measure.sum fun i : Fin n ↦ (ν i).withDensity (fun y ↦ ENNReal.ofReal |w i y|)
    ∃ (δ : ℝ) (m : ℕ) (hm : 0 < m) (a b : Fin m → ℚ) (ys : Fin m → ℝ)
      (mid : Fin (m - 1) → ℝ) (spt : Fin (2 * m + 1) → ℝ),
      0 < δ ∧ δ < ε ∧ 4 * δ + (δ + δ) * μ.real Set.univ < ε ∧
      (∀ j : Fin m, (a j : ℝ) < ys j ∧ ys j < (b j : ℝ)) ∧
      (∀ j : Fin (m - 1),
        (b ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ : ℝ) < mid j ∧
        mid j < (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ)) ∧
      (∀ i : Fin n, ∃ j : Fin m, ys j = x i) ∧
      μ (Set.Iio (a ⟨0, hm⟩ : ℝ)) + μ (Set.Ici (b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ)) <
        ENNReal.ofReal δ ∧
      (∑ j : Fin m, μ (Set.Ico (a j : ℝ) (b j : ℝ) \ {ys j})) < ENNReal.ofReal δ ∧
      (∀ j : Fin (m - 1),
        ∀ t ∈ Set.Ico (b ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ : ℝ)
          (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ), |V t - V (mid j)| ≤ δ) ∧
      Monotone spt ∧ (∀ j : Fin m, spt ⟨2 * j.1 + 1, by omega⟩ = ys j) ∧
      (∀ j : Fin (m - 1), spt ⟨2 * j.1 + 2, by omega⟩ = mid j) := by
  classical
  intro μ
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_sum_withDensity ν hw
  let δ : ℝ := min (ε / (2 * (5 + 2 * μ.real Set.univ))) (1 / 2)
  have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (div_lt_self hε (by
    have := measureReal_nonneg (μ := μ) (s := Set.univ); linarith))
  have hbd : 4 * δ + (δ + δ) * μ.real Set.univ < ε := by
    have h1 : (5 + 2 * μ.real Set.univ) * δ ≤ ε / 2 := by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp
        ((min_le_left _ _).trans_eq (div_div ε 2 _).symm)
    linarith [show (4 + 2 * μ.real Set.univ) * δ < (5 + 2 * μ.real Set.univ) * δ by linarith]
  have hR_ev : ∀ᶠ R : ℕ in atTop, μ (Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ < ENNReal.ofReal (δ / 2) :=
    (@tendsto_measure_compl_Icc μ hμ_fin).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨R₀, hR₀_m, _⟩ := (hR_ev.and (eventually_ge_atTop 1)).exists
  let P : Finset ℝ := Finset.univ.image x
  let P_bd : ℕ := if hP : P.Nonempty then Nat.ceil (P.sup' hP fun z ↦ |z|) + 1 else 1
  let R : ℕ := max R₀ P_bd
  have hP_sub : ∀ z ∈ P, z ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := fun z hz ↦ by
    have h1 : |z| ≤ P_bd := by
      dsimp only [P_bd]; rw [dite_eq_left ⟨z, hz⟩]
      exact (Finset.le_sup' (fun w ↦ |w|) hz).trans
        ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    exact abs_le.mp (h1.trans (by exact_mod_cast le_max_right R₀ P_bd))
  have hR_lt : μ (Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ < ENNReal.ofReal (δ / 2) :=
    (measure_mono (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc
      (neg_le_neg (by exact_mod_cast le_max_left R₀ P_bd))
      (by exact_mod_cast le_max_left R₀ P_bd)))).trans_lt hR₀_m
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_lt : (N : ℝ)⁻¹ < δ := by push_cast [N]; simpa [one_div] using hN₀
  let S_V : Finset ℝ := ((Finset.Icc 1 N).filter (fun k : ℕ ↦
      ∃ t ∈ Set.Icc (-(R : ℝ)) (R : ℝ), (k : ℝ) / N ≤ V t)).image fun k : ℕ ↦
    sInf {t ∈ Set.Icc (-(R : ℝ)) (R : ℝ) | (k : ℝ) / N ≤ V t}
  let S : Finset ℝ := P ∪ {-(R : ℝ), (R : ℝ)} ∪ S_V
  have hS_ne : S.Nonempty := ⟨(R : ℝ), Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
  let l := S.sort (· ≤ ·)
  let m := l.length
  have hm : 0 < m := by
    rw [show m = S.card from Finset.length_sort _]; exact Finset.card_pos.mpr hS_ne
  let ys : Fin m → ℝ := fun j ↦ l[j.1]
  have hys_strict : StrictMono ys := fun _ _ hij ↦
    List.pairwise_iff_getElem.mp (Finset.sortedLT_sort S).pairwise _ _ _ _ hij
  have hmem_ys : ∀ z ∈ S, ∃ j : Fin m, ys j = z := fun z hz ↦ by
    obtain ⟨i, hi, hiz⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hz)
    exact ⟨⟨i, hi⟩, hiz⟩
  have hS_sub : ∀ z ∈ S, z ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hz1 | hzV
    · rcases Finset.mem_union.mp hz1 with hzP | hzR
      · exact hP_sub z hzP
      · rcases Finset.mem_insert.mp hzR with rfl | hzR2
        · exact ⟨le_rfl, by linarith [show (0 : ℝ) ≤ R by positivity]⟩
        · rw [Finset.mem_singleton.mp hzR2]
          exact ⟨by linarith [show (0 : ℝ) ≤ R by positivity], le_rfl⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hzV
      obtain ⟨t₀, ht₀⟩ := (Finset.mem_filter.mp hk).2
      have hbdd : BddBelow {t ∈ Set.Icc (-(R : ℝ)) (R : ℝ) | (k : ℝ) / N ≤ V t} :=
        ⟨-(R : ℝ), fun _ ht ↦ ht.1.1⟩
      exact ⟨le_csInf ⟨t₀, ht₀⟩ fun _ (ht : _ ∈ Set.Icc _ _ ∧ _) ↦ ht.1.1,
        (csInf_le hbdd ht₀).trans ht₀.1.2⟩
  have hys_Icc : ∀ j : Fin m, ys j ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := fun j ↦
    hS_sub (ys j) ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
  have hR_lo : ys ⟨0, hm⟩ ≤ -(R : ℝ) := by
    obtain ⟨j₀, hj₀⟩ := hmem_ys (-(R : ℝ)) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_self _ _)))
    exact hj₀ ▸ hys_strict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j₀.1))
  have hR_hi : (R : ℝ) ≤ ys ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
    obtain ⟨j₁, hj₁⟩ := hmem_ys (R : ℝ) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    exact hj₁ ▸ hys_strict.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j₁.isLt))
  have hchoice : ∀ j : Fin m, ∃ a b : ℚ, (a : ℝ) < ys j ∧ ys j < (b : ℝ) ∧
      (∀ h0 : 0 < j.1, (ys ⟨j.1 - 1, by omega⟩ + 2 * ys j) / 3 < (a : ℝ)) ∧
      (∀ h1 : j.1 + 1 < m, (b : ℝ) < (2 * ys j + ys ⟨j.1 + 1, h1⟩) / 3) ∧
      μ (Set.Ico (a : ℝ) (b : ℝ) \ {ys j}) < ENNReal.ofReal (δ / (2 * m)) := fun j ↦ by
    let rL : ℝ := if h0 : 0 < j.1 then (ys j - ys ⟨j.1 - 1, by omega⟩) / 3 else 1
    let rR : ℝ := if h1 : j.1 + 1 < m then (ys ⟨j.1 + 1, h1⟩ - ys j) / 3 else 1
    have hrad : 0 < min rL rR := lt_min
      (by dsimp [rL]; split_ifs with h0
          · exact div_pos (sub_pos.mpr (hys_strict (Fin.mk_lt_mk.mpr (Nat.sub_lt h0 zero_lt_one))))
              (by norm_num)
          · exact one_pos)
      (by dsimp [rR]; split_ifs with h1
          · exact div_pos (sub_pos.mpr (hys_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))))
              (by norm_num)
          · exact one_pos)
    have hev_r : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 1)⁻¹ < min rL rR := by
      rw [Filter.eventually_atTop]; obtain ⟨K, hK⟩ := exists_nat_one_div_lt hrad
      exact ⟨K, fun k hk ↦ (inv_anti₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)
        (by exact_mod_cast Nat.succ_le_succ hk)).trans_lt (by simpa [one_div] using hK)⟩
    have hev_m : ∀ᶠ k : ℕ in atTop,
        μ (Set.Ioo (ys j - ((k : ℝ) + 1)⁻¹) (ys j + ((k : ℝ) + 1)⁻¹) \ {ys j}) <
          ENNReal.ofReal (δ / (2 * m)) :=
      (@tendsto_measure_Ioo_diff_singleton μ hμ_fin (ys j)).eventually
        (gt_mem_nhds (ENNReal.ofReal_pos.mpr (div_pos hδ (by positivity))))
    obtain ⟨k, hk_r, hk_m⟩ := (hev_r.and hev_m).exists
    have hkinv : 0 < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self (ys j) hkinv)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right (ys j) hkinv)
    refine ⟨a, b, ha2, hb1, fun h0 ↦ ?_, fun h1 ↦ ?_, ?_⟩
    · have : ((k : ℝ) + 1)⁻¹ < (ys j - ys ⟨j.1 - 1, by omega⟩) / 3 :=
        (hk_r.trans_le (min_le_left _ _)).trans_eq (dite_eq_left h0)
      linarith
    · have : ((k : ℝ) + 1)⁻¹ < (ys ⟨j.1 + 1, h1⟩ - ys j) / 3 :=
        (hk_r.trans_le (min_le_right _ _)).trans_eq (dite_eq_left h1)
      linarith
    · have hsub : Set.Ico (a : ℝ) (b : ℝ) ⊆
          Set.Ioo (ys j - ((k : ℝ) + 1)⁻¹) (ys j + ((k : ℝ) + 1)⁻¹) :=
        fun t ht ↦ ⟨ha1.trans_le ht.1, ht.2.trans hb2⟩
      exact (measure_mono (Set.sdiff_subset_sdiff_left hsub)).trans_lt hk_m
  choose a b hab_l hab_r ha_gap hb_gap hμ_loc using hchoice
  have hdisj : ∀ j : Fin (m - 1),
      (b ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ : ℝ) <
        (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ) := fun j ↦ by
    have hj1 : j.1 < m := Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)
    have hj2 : j.1 + 1 < m := Nat.add_lt_of_lt_sub j.isLt
    have h1 := hb_gap ⟨j.1, hj1⟩ hj2
    have h2 := ha_gap ⟨j.1 + 1, hj2⟩ (Nat.succ_pos j.1)
    have hys_eq : ys ⟨(⟨j.1 + 1, hj2⟩ : Fin m).1 - 1, hj1⟩ = ys ⟨j.1, hj1⟩ := rfl
    have hys_eq2 : ys ⟨(⟨j.1, hj1⟩ : Fin m).1 + 1, hj2⟩ = ys ⟨j.1 + 1, hj2⟩ := rfl
    rw [hys_eq] at h2; rw [hys_eq2] at h1
    have hlt := hys_strict
      (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1) : (⟨j.1, hj1⟩ : Fin m) < ⟨j.1 + 1, hj2⟩)
    linarith
  let mid : Fin (m - 1) → ℝ := fun j ↦
    ((b ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ : ℝ) +
      (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ)) / 2
  have htail_sub : Set.Iio (a ⟨0, hm⟩ : ℝ) ∪
      Set.Ici (b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ) ⊆
      (Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ := fun t ht hmem ↦ by
    rcases ht with ht | ht
    · have h1 := (hab_l ⟨0, hm⟩).trans_le hR_lo
      exact not_lt_of_ge hmem.1 ((Set.mem_Iio.mp ht).trans h1)
    · have h1 := hR_hi.trans_lt (hab_r ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
      exact not_lt_of_ge hmem.2 (h1.trans_le (Set.mem_Ici.mp ht))
  have htail_meas : μ (Set.Iio (a ⟨0, hm⟩ : ℝ)) +
      μ (Set.Ici (b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ)) < ENNReal.ofReal δ := calc
    μ (Set.Iio _) + μ (Set.Ici _)
        ≤ μ (Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ + μ (Set.Icc (-(R : ℝ)) (R : ℝ))ᶜ :=
          add_le_add (measure_mono (Set.subset_union_left.trans htail_sub))
            (measure_mono (Set.subset_union_right.trans htail_sub))
    _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := ENNReal.add_lt_add hR_lt hR_lt
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hloc_sum : ∑ j : Fin m, μ (Set.Ico (a j : ℝ) (b j : ℝ) \ {ys j}) < ENNReal.ofReal δ := calc
    ∑ j : Fin m, μ (Set.Ico (a j : ℝ) (b j : ℝ) \ {ys j})
        ≤ ∑ _j : Fin m, ENNReal.ofReal (δ / (2 * m)) := Finset.sum_le_sum fun j _ ↦ (hμ_loc j).le
    _ = ENNReal.ofReal (δ / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        congr 1; field_simp [(Nat.cast_pos.mpr hm).ne']
    _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith)
  have hmid_osc : ∀ j : Fin (m - 1),
      ∀ t ∈ Set.Ico (b ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ : ℝ)
        (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ), |V t - V (mid j)| ≤ δ := fun j t ht ↦ by
    have hj1 : j.1 < m := Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)
    have hj2 : j.1 + 1 < m := Nat.add_lt_of_lt_sub j.isLt
    have hj0 : ys ⟨j.1, hj1⟩ < t := (hab_r ⟨j.1, hj1⟩).trans_le ht.1
    have hj1' : t < ys ⟨j.1 + 1, hj2⟩ := ht.2.trans (hab_l ⟨j.1 + 1, hj2⟩)
    have hmid_in : mid j ∈ Set.Ioo (ys ⟨j.1, hj1⟩) (ys ⟨j.1 + 1, hj2⟩) :=
      ⟨by dsimp [mid]; linarith [hab_r ⟨j.1, hj1⟩, hdisj j],
       by dsimp [mid]; linarith [hab_l ⟨j.1 + 1, hj2⟩, hdisj j]⟩
    have hgap_le : ∀ {u₁ u₂ : ℝ}, ys ⟨j.1, hj1⟩ < u₁ → u₁ ≤ u₂ →
        u₂ < ys ⟨j.1 + 1, hj2⟩ → V u₂ - V u₁ ≤ δ := fun {u₁ u₂} hu₁ hu₁₂ hu₂ ↦ by
      by_contra hbig; push Not at hbig
      let k := Nat.floor ((N : ℝ) * V u₁) + 1
      have hk_lo : V u₁ < (k : ℝ) / N := by
        rw [div_eq_mul_inv, lt_mul_inv_iff₀ (Nat.cast_pos.mpr hN_pos)]
        push_cast [k]; linarith [Nat.lt_floor_add_one ((N : ℝ) * V u₁)]
      have hk_hi : (k : ℝ) / N ≤ V u₂ := by
        have h1 : (k : ℝ) ≤ (N : ℝ) * V u₁ + 1 := by
          push_cast [k]; linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hV01 u₁).1)]
        have h2 : (k : ℝ) / N ≤ V u₁ + (N : ℝ)⁻¹ := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos), add_mul,
            inv_mul_cancel₀ (Nat.cast_pos.mpr hN_pos).ne']
          linarith
        linarith
      have hkN : k ≤ N := by
        by_contra hgt; push Not at hgt
        have h1lt : (1 : ℝ) < (k : ℝ) / N := by
          rw [one_lt_div (Nat.cast_pos.mpr hN_pos)]; exact_mod_cast hgt
        linarith [(hV01 u₂).2]
      let T := {s : ℝ | s ∈ Set.Icc (-(R : ℝ)) (R : ℝ) ∧ (k : ℝ) / N ≤ V s}
      have hu2_mem : u₂ ∈ T :=
        ⟨⟨(hys_Icc ⟨j.1, hj1⟩).1.trans (hu₁.le.trans hu₁₂),
          hu₂.le.trans (hys_Icc ⟨j.1 + 1, hj2⟩).2⟩, hk_hi⟩
      obtain ⟨js, hjs⟩ := hmem_ys (sInf T) (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, hkN⟩, ⟨u₂, hu2_mem⟩⟩,
          rfl⟩))
      have hs_le : sInf T ≤ u₂ := csInf_le ⟨-(R : ℝ), fun _ (ht : _ ∈ Set.Icc _ _ ∧ _) ↦ ht.1.1⟩
        hu2_mem
      have hs_ge : u₁ ≤ sInf T := le_csInf ⟨u₂, hu2_mem⟩ fun s hs ↦ by
        by_contra hlt; push Not at hlt
        exact absurd (hk_lo.trans_le hs.2) (not_lt.mpr (hV_mono hlt.le))
      have hjs_gt : j.1 < js.1 := by
        by_contra! hle
        have hle_fin : js ≤ (⟨j.1, hj1⟩ : Fin m) := Fin.mk_le_mk.mpr hle
        linarith [hjs, hys_strict.monotone hle_fin]
      have hjs_lt : js.1 < j.1 + 1 := by
        by_contra! hle
        have hle_fin : (⟨j.1 + 1, hj2⟩ : Fin m) ≤ js := Fin.mk_le_mk.mpr hle
        linarith [hjs, hys_strict.monotone hle_fin]
      omega
    rcases le_total t (mid j) with hle | hge
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hV_mono hle))]
      exact hgap_le hj0 hle hmid_in.2
    · rw [abs_of_nonneg (sub_nonneg.mpr (hV_mono hge))]
      exact hgap_le hmid_in.1 hge hj1'
  let spt : Fin (2 * m + 1) → ℝ := fun k ↦
    if hk0 : k.1 = 0 then (a ⟨0, hm⟩ : ℝ) - 1
    else if hk2m : k.1 = 2 * m then (b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ) + 1
    else if hodd : k.1 % 2 = 1 then ys ⟨k.1 / 2, by omega⟩
    else mid ⟨k.1 / 2 - 1, by omega⟩
  have hspt_mono : Monotone spt := Fin.monotone_iff_le_succ.mpr fun k ↦ by
    have hk_lt := k.isLt; dsimp only [spt]
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · simp only [Fin.val_castSucc, Fin.val_succ, hk0, ↓reduceDIte,
        show (0 + 1 : ℕ) ≠ 0 by omega, show (0 + 1 : ℕ) ≠ 2 * m by omega,
        show (0 + 1 : ℕ) % 2 = 1 by omega]
      have h0 : ys ⟨(0 + 1) / 2, by dsimp; omega⟩ = ys ⟨0, hm⟩ := rfl
      rw [h0]; linarith [hab_l ⟨0, hm⟩]
    · by_cases hklast : k.1 + 1 = 2 * m
      · simp only [Fin.val_castSucc, Fin.val_succ, hkpos.ne', ↓reduceDIte,
          show k.1 ≠ 2 * m by omega, show k.1 % 2 = 1 by omega, hklast,
          show 2 * m ≠ 0 by omega]
        have hm1 : ys ⟨k.1 / 2, by omega⟩ = ys ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
          congrArg ys (Fin.ext (by dsimp; omega))
        rw [hm1]; linarith [hab_r ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩]
      · rcases Nat.mod_two_eq_zero_or_one k.1 with heven | hodd
        · simp only [Fin.val_castSucc, Fin.val_succ, hkpos.ne', ↓reduceDIte,
            show k.1 ≠ 2 * m by omega, heven, show (0 : ℕ) ≠ 1 by omega,
            show k.1 + 1 ≠ 0 by omega, hklast, show (k.1 + 1) % 2 = 1 by omega]
          have heq_ys : ys ⟨(k.1 + 1) / 2, by omega⟩ = ys ⟨k.1 / 2, by omega⟩ :=
            congrArg ys (Fin.ext (by dsimp; omega))
          have hd := hdisj ⟨k.1 / 2 - 1, by omega⟩
          have heq_a1 : a ⟨(⟨k.1 / 2 - 1, by omega⟩ : Fin (m - 1)).1 + 1, by omega⟩ =
              a ⟨k.1 / 2, by omega⟩ := congrArg a (Fin.ext (by dsimp; omega))
          have heq_a2 : a ⟨k.1 / 2 - 1 + 1, by omega⟩ =
              a ⟨k.1 / 2, by omega⟩ := congrArg a (Fin.ext (by dsimp; omega))
          rw [heq_ys]; dsimp only [mid]; rw [heq_a2]; rw [heq_a1] at hd
          linarith [hd, hab_l ⟨k.1 / 2, by omega⟩]
        · simp only [Fin.val_castSucc, Fin.val_succ, hkpos.ne', ↓reduceDIte,
            show k.1 ≠ 2 * m by omega, hodd, show k.1 + 1 ≠ 0 by omega, hklast,
            show (k.1 + 1) % 2 = 0 by omega, show (0 : ℕ) ≠ 1 by omega]
          have heq_mid : mid ⟨(k.1 + 1) / 2 - 1, by omega⟩ = mid ⟨k.1 / 2, by omega⟩ :=
            congrArg mid (Fin.ext (by dsimp; omega))
          have hd := hdisj ⟨k.1 / 2, by omega⟩
          rw [heq_mid]; dsimp only [mid]
          linarith [hab_r ⟨k.1 / 2, by omega⟩, hd]
  refine ⟨δ, m, hm, a, b, ys, mid, spt, hδ, hδ_lt_ε, hbd, fun j ↦ ⟨hab_l j, hab_r j⟩,
    fun j ↦ ⟨by dsimp [mid]; linarith [hdisj j], by dsimp [mid]; linarith [hdisj j]⟩,
    fun i ↦ hmem_ys (x i) (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem x (Finset.mem_univ i)))),
    htail_meas, hloc_sum, hmid_osc, hspt_mono, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hj := j.isLt; dsimp only [spt]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg ys (Fin.ext (by dsimp; omega))
  · have hj := j.isLt; dsimp only [spt]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    exact congrArg mid (Fin.ext (by dsimp; omega))

private lemma lintegral_ratStep_err_lt {μ : Measure ℝ} (hμ_top : μ Set.univ ≠ ⊤)
    {m : ℕ} (hm : 0 < m) (a b : Fin m → ℚ) (ys : Fin m → ℝ)
    (v q : ℝ → ℝ) (hv_bd : ∀ t, |v t| ≤ 1) (hq_bd : ∀ t, |q t| ≤ 1)
    {δ η ε : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hys_err : ∀ j : Fin m, |q (ys j) - v (ys j)| ≤ δ)
    (hmid_err : ∀ j : Fin (m - 1),
      ∀ t ∈ Set.Ico (b ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ : ℝ)
        (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ), |q t - v t| ≤ δ + η)
    (htail_meas : μ (Set.Iio (a ⟨0, hm⟩ : ℝ)) +
      μ (Set.Ici (b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ)) < ENNReal.ofReal δ)
    (hloc_sum : (∑ j : Fin m, μ (Set.Ico (a j : ℝ) (b j : ℝ) \ {ys j})) < ENNReal.ofReal δ)
    (hbd : 4 * δ + (δ + η) * μ.real Set.univ < ε) :
    ∫⁻ y, ENNReal.ofReal |q y - v y| ∂μ < ENNReal.ofReal ε := by
  let S₁ : Set ℝ := Set.Iio (a ⟨0, hm⟩ : ℝ)
  let S₅ : Set ℝ := Set.Ici (b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ)
  let S₂ : Set ℝ := ⋃ j : Fin m, (Set.Ico (a j : ℝ) (b j : ℝ) \ {ys j})
  have hS₁ : MeasurableSet S₁ := measurableSet_Iio
  have hS₅ : MeasurableSet S₅ := measurableSet_Ici
  have hS₂ : MeasurableSet S₂ := MeasurableSet.iUnion fun _ ↦
    measurableSet_Ico.diff (measurableSet_singleton _)
  have hpt_le : ∀ t : ℝ, ENNReal.ofReal |q t - v t| ≤
      S₁.indicator (fun _ ↦ ENNReal.ofReal 2) t + S₅.indicator (fun _ ↦ ENNReal.ofReal 2) t +
        S₂.indicator (fun _ ↦ ENNReal.ofReal 2) t + ENNReal.ofReal (δ + η) := fun t ↦ by
    have h2 : ENNReal.ofReal |q t - v t| ≤ ENNReal.ofReal 2 :=
      ENNReal.ofReal_le_ofReal ((abs_sub (q t) (v t)).trans (by linarith [hq_bd t, hv_bd t]))
    by_cases ht1 : t ∈ S₁
    · exact h2.trans (by
        rw [Set.indicator_of_mem ht1]; exact le_self_add.trans le_self_add |>.trans le_self_add)
    · by_cases ht5 : t ∈ S₅
      · exact h2.trans (by
          rw [Set.indicator_of_mem ht5]; exact le_add_self.trans le_self_add |>.trans le_self_add)
      · by_cases ht2 : t ∈ S₂
        · exact h2.trans (by rw [Set.indicator_of_mem ht2]; exact le_add_self.trans le_self_add)
        · let Sj : Finset (Fin m) := Finset.univ.filter fun j ↦ (a j : ℝ) ≤ t
          have hSj : Sj.Nonempty :=
            ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp ht1⟩⟩
          let j := Sj.max' hSj
          have haj : (a j : ℝ) ≤ t := (Finset.mem_filter.mp (Sj.max'_mem hSj)).2
          have hrem : |q t - v t| ≤ δ + η := by
            by_cases hbj : t < (b j : ℝ)
            · have heq : t = ys j := by
                by_contra hne; exact ht2 (Set.mem_iUnion.mpr ⟨j, ⟨⟨haj, hbj⟩, hne⟩⟩)
              rw [heq]; exact (hys_err j).trans (by linarith)
            · push Not at hbj
              have hj_lt : j.1 + 1 < m := by
                by_contra hge
                have hj_isLt := j.isLt
                have : j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext (by dsimp; omega)
                rw [this] at hbj; exact absurd hbj (not_le.mpr (not_le.mp ht5))
              have ha_next : t < (a ⟨j.1 + 1, hj_lt⟩ : ℝ) := by
                by_contra hle; push Not at hle
                exact absurd (Sj.le_max' ⟨j.1 + 1, hj_lt⟩
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
                  (not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1)))
              exact hmid_err ⟨j.1, by omega⟩ t ⟨hbj, ha_next⟩
          exact (ENNReal.ofReal_le_ofReal hrem).trans le_add_self
  have hS₂_le : μ S₂ ≤ ENNReal.ofReal δ :=
    (measure_iUnion_le _).trans ((Finset.sum_le_sum fun _ _ ↦ le_rfl).trans_eq'
      (tsum_fintype _).symm |>.trans hloc_sum.le)
  have hm1 : Measurable (S₁.indicator fun _ : ℝ ↦ ENNReal.ofReal 2) :=
    measurable_const.indicator hS₁
  have hm5 : Measurable (S₅.indicator fun _ ↦ ENNReal.ofReal 2) := measurable_const.indicator hS₅
  have hm2 : Measurable (S₂.indicator fun _ ↦ ENNReal.ofReal 2) := measurable_const.indicator hS₂
  have hmeas_sum : ∫⁻ t, (S₁.indicator (fun _ ↦ ENNReal.ofReal 2) t +
        S₅.indicator (fun _ ↦ ENNReal.ofReal 2) t +
        S₂.indicator (fun _ ↦ ENNReal.ofReal 2) t + ENNReal.ofReal (δ + η)) ∂μ =
      ENNReal.ofReal 2 * (μ S₁ + μ S₅) + ENNReal.ofReal 2 * μ S₂ +
        ENNReal.ofReal (δ + η) * μ Set.univ := by
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ hm2,
      lintegral_add_left hm1, lintegral_indicator hS₁, lintegral_indicator hS₅,
      lintegral_indicator hS₂, setLIntegral_const, setLIntegral_const, setLIntegral_const,
      lintegral_const]
    ring
  have huniv : μ Set.univ = ENNReal.ofReal (μ.real Set.univ) := by
    rw [Measure.real_def, ENNReal.ofReal_toReal hμ_top]
  calc ∫⁻ y, ENNReal.ofReal |q y - v y| ∂μ
      ≤ ∫⁻ t, (S₁.indicator (fun _ ↦ ENNReal.ofReal 2) t +
          S₅.indicator (fun _ ↦ ENNReal.ofReal 2) t +
          S₂.indicator (fun _ ↦ ENNReal.ofReal 2) t + ENNReal.ofReal (δ + η)) ∂μ :=
        lintegral_mono hpt_le
    _ = ENNReal.ofReal 2 * (μ S₁ + μ S₅) + ENNReal.ofReal 2 * μ S₂ +
          ENNReal.ofReal (δ + η) * ENNReal.ofReal (μ.real Set.univ) := by rw [hmeas_sum, huniv]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal δ + ENNReal.ofReal 2 * ENNReal.ofReal δ +
          ENNReal.ofReal (δ + η) * ENNReal.ofReal (μ.real Set.univ) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left htail_meas.le (by positivity))
          (mul_le_mul_of_nonneg_left hS₂_le (by positivity))) le_rfl
    _ = ENNReal.ofReal (4 * δ + (δ + η) * μ.real Set.univ) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) measureReal_nonneg)]
        congr 1; ring
    _ < ENNReal.ofReal ε :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hbd)).mpr hbd

private lemma weighted_integral_lt_of_lintegral {n : ℕ}
    (ν : Fin n → Measure ℝ) (w : Fin n → ℝ → ℝ) (hw : ∀ i, Integrable (fun y ↦ |w i y|) (ν i))
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_bd : ∀ y, |g y| ≤ 2) {ε : ℝ} (hε : 0 < ε)
    (hlin : ∫⁻ y, ENNReal.ofReal |g y| ∂(Measure.sum fun i ↦
      (ν i).withDensity (fun y ↦ ENNReal.ofReal |w i y|)) < ENNReal.ofReal ε) :
    ∀ i : Fin n, ∫ y, |g y| * |w i y| ∂(ν i) < ε := fun i ↦ by
  let fam : Fin n → Measure ℝ := fun j ↦ (ν j).withDensity (fun y ↦ ENNReal.ofReal |w j y|)
  have hw_ae : AEMeasurable (fun y ↦ ENNReal.ofReal |w i y|) (ν i) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hw i).aestronglyMeasurable.aemeasurable
  have hg_abs_meas : Measurable (fun y ↦ |g y|) := continuous_abs.measurable.comp hg_meas
  have hg_ae : AEMeasurable (fun y ↦ ENNReal.ofReal |g y|) (ν i) :=
    (ENNReal.measurable_ofReal.comp hg_abs_meas).aemeasurable
  have hlin_i : ∫⁻ y, ENNReal.ofReal (|g y| * |w i y|) ∂(ν i) < ENNReal.ofReal ε :=
    calc ∫⁻ y, ENNReal.ofReal (|g y| * |w i y|) ∂(ν i)
        = ∫⁻ y, (ENNReal.ofReal |w i y| * ENNReal.ofReal |g y|) ∂(ν i) :=
          lintegral_congr fun y ↦ by rw [ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
      _ = ∫⁻ y, ENNReal.ofReal |g y| ∂(fam i) :=
          (lintegral_withDensity_eq_lintegral_mul₀ hw_ae hg_ae).symm
      _ ≤ ∫⁻ y, ENNReal.ofReal |g y| ∂(Measure.sum fam) :=
          lintegral_mono' (Measure.le_sum fam i) le_rfl
      _ < ENNReal.ofReal ε := hlin
  have hint_prod : Integrable (fun y ↦ |g y| * |w i y|) (ν i) :=
    ((hw i).const_mul 2).mono' (hg_abs_meas.aestronglyMeasurable.mul (hw i).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hg_bd y) (abs_nonneg _))
  rwa [← ofReal_integral_eq_lintegral_ofReal hint_prod
    (ae_of_all _ fun y ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    ENNReal.ofReal_lt_ofReal_iff hε] at hlin_i

/-- Simultaneous pointwise and weighted $L^1$ approximation of `unitMonoClass` by
`ratUnitMonoClass`. -/
theorem exists_ratUnitMonoClass_approx {n : ℕ} (x : Fin n → ℝ)
    {ν : Fin n → Measure ℝ} {w : Fin n → ℝ → ℝ} (hw : ∀ i, Integrable (fun y ↦ |w i y|) (ν i))
    {u : ℝ → ℝ} (hu : u ∈ unitMonoClass) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ ratUnitMonoClass, (∀ i : Fin n, |q (x i) - u (x i)| < ε) ∧
      ∀ i : Fin n, ∫ y, |q y - u y| * |w i y| ∂(ν i) < ε := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · have h0 : ratStepFun Fin.elim0 (fun _ ↦ (0 : ℚ)) = fun _ ↦ 0 :=
      funext fun _ ↦ by simp [ratStepFun]
    exact ⟨ratStepFun Fin.elim0 (fun _ ↦ 0),
      ⟨⟨⟨0, (Fin.elim0, fun _ ↦ 0)⟩, rfl⟩,
        h0 ▸ const_mem_unitMonoClass ⟨le_rfl, zero_le_one⟩⟩,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  obtain ⟨δ, m, hm, a, b, ys, mid, spt, hδ, hδ_lt_ε, hbd, hab, hdisj, hx_mem, htail_m,
    hloc_m, hosc, hspt_mono, hspt_ys, hspt_mid⟩ := exists_ratMeasurePartition x hw u hu.2 hu.1 hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
  let roundRat : ℝ → ℚ := fun y ↦ (Nat.floor (((K : ℝ) + 1) * y) : ℚ) / ((K : ℚ) + 1)
  have hround_01 : ∀ {y : ℝ}, y ∈ Set.Icc 0 1 → roundRat y ∈ Set.Icc (0 : ℚ) 1 := fun {y} hy ↦ by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), div_le_one_of_le₀ ?_ (by positivity)⟩
    exact_mod_cast Nat.floor_le_of_le (by push_cast; nlinarith [hy.2] :
      ((K : ℝ) + 1) * y ≤ (K + 1 : ℕ))
  have hround_err : ∀ {y : ℝ}, y ∈ Set.Icc 0 1 → |(roundRat y : ℝ) - y| ≤ δ := fun {y} hy ↦ by
    have hKpos : (0 : ℝ) < K + 1 := by positivity
    have hfl := Nat.floor_le (mul_nonneg hKpos.le hy.1)
    have hlt := Nat.lt_floor_add_one (((K : ℝ) + 1) * y)
    have heq : (roundRat y : ℝ) - y =
        ((Nat.floor (((K : ℝ) + 1) * y) : ℝ) - ((K : ℝ) + 1) * y) / ((K : ℝ) + 1) := by
      push_cast [roundRat]; field_simp [hKpos.ne']
    rw [heq, abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos]
    calc |((Nat.floor (((K : ℝ) + 1) * y) : ℝ) - ((K : ℝ) + 1) * y)| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
      _ = ((K : ℝ) + 1) * ((K : ℝ) + 1)⁻¹ := (mul_inv_cancel₀ hKpos.ne').symm
      _ ≤ ((K : ℝ) + 1) * δ :=
          mul_le_mul_of_nonneg_left (by simpa [one_div] using hK.le) hKpos.le
      _ = δ * ((K : ℝ) + 1) := mul_comm _ _
  let val : Fin (2 * m + 1) → ℚ := fun k ↦ roundRat (u (spt k))
  have hval_mono : Monotone val := fun _ _ hle ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (hu.2 (hspt_mono hle)) (by positivity))))
    (by positivity)
  obtain ⟨k, hq_loc, hq_mid⟩ := ratStepFun_partition_eval hm (fun j ↦ (hab j).1.trans (hab j).2)
    (fun j ↦ (hdisj j).1.trans (hdisj j).2) val
  let q := ratStepFun k val
  have hq_01 : ∀ t, q t ∈ Set.Icc 0 1 := fun t ↦
    ⟨Rat.cast_nonneg.mpr (hround_01 (hu.1 _)).1,
      ((Rat.cast_le (K := ℝ)).mpr (hround_01 (hu.1 _)).2).trans_eq Rat.cast_one⟩
  have hys_err : ∀ j : Fin m, |q (ys j) - u (ys j)| ≤ δ := fun j ↦ by
    dsimp only [q]; rw [hq_loc j (ys j) ⟨(hab j).1.le, (hab j).2⟩]
    simpa only [val, hspt_ys j] using hround_err (hu.1 (ys j))
  have hmid_err : ∀ j : Fin (m - 1),
      ∀ t ∈ Set.Ico (b ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ : ℝ)
        (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ), |q t - u t| ≤ δ + δ := fun j t ht ↦ by
    have hj := j.isLt; dsimp only [q]; rw [hq_mid j t ht]
    have h1 : |(val ⟨2 * j.1 + 2, by omega⟩ : ℝ) - u (mid j)| ≤ δ := by
      simpa only [val, hspt_mid j] using hround_err (hu.1 (mid j))
    exact (abs_sub_le _ (u (mid j)) _).trans
      (add_le_add h1 (by rw [abs_sub_comm]; exact hosc j t ht))
  have hμ_fin := isFiniteMeasure_sum_withDensity ν hw
  have hlin := lintegral_ratStep_err_lt (@measure_ne_top _ _ _ hμ_fin Set.univ)
    hm a b ys u q (fun t ↦ abs_le.mpr ⟨by linarith [(hu.1 t).1], (hu.1 t).2⟩)
    (fun t ↦ abs_le.mpr ⟨by linarith [(hq_01 t).1], (hq_01 t).2⟩)
    hδ hδ hys_err hmid_err htail_m hloc_m hbd
  refine ⟨q, ⟨⟨⟨2 * m, (k, val)⟩, rfl⟩, ⟨hq_01, monotone_ratStepFun k hval_mono⟩⟩, fun i ↦ ?_,
    weighted_integral_lt_of_lintegral ν w hw
      ((measurable_ratStepFun k val).sub hu.2.measurable)
      (fun y ↦ (abs_sub _ _).trans (by
        have hqabs : |ratStepFun k val y| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hq_01 y).1], (hq_01 y).2⟩
        have huabs : |u y| ≤ 1 := abs_le.mpr ⟨by linarith [(hu.1 y).1], (hu.1 y).2⟩
        linarith))
      hε hlin⟩
  obtain ⟨j, hj⟩ := hx_mem i
  rw [← hj]; exact (hys_err j).trans_lt hδ_lt_ε

private lemma sum_abs_diff_le_one_of_mem_unitBVClass' {m : ℕ} {y : Fin (m + 1) → ℝ}
    (hy : Monotone y) {v : ℝ → ℝ} (hv : v ∈ unitBVClass) :
    ∑ k : Fin m, |v (y k.succ) - v (y k.castSucc)| ≤ 1 := by
  let u : ℕ → ℝ := fun k ↦ y ⟨min k m, Nat.lt_succ_of_le (min_le_right k m)⟩
  have hu : Monotone u := fun _ _ hij ↦ hy (Fin.mk_le_mk.mpr (min_le_min_right m hij))
  have hsum_edist : ∑ k ∈ Finset.range m, edist (v (u (k + 1))) (v (u k)) ≤ 1 :=
    (eVariationOn.sum_le (f := v) (s := Set.univ) (n := m) hu (fun _ ↦ trivial)).trans hv.2
  have hsum_real : ∑ k ∈ Finset.range m, |v (u (k + 1)) - v (u k)| ≤ 1 := by
    have hfin : ∑ k ∈ Finset.range m, ENNReal.ofReal |v (u (k + 1)) - v (u k)| ≤
        ENNReal.ofReal 1 := by
      simpa only [edist_dist, Real.dist_eq, ENNReal.ofReal_one] using hsum_edist
    rwa [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
      ENNReal.ofReal_le_ofReal_iff zero_le_one] at hfin
  have hfin_eq : ∑ k : Fin m, |v (y k.succ) - v (y k.castSucc)| =
      ∑ k ∈ Finset.range m, |v (u (k + 1)) - v (u k)| := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : min k.1 m = k.1 := min_eq_left k.isLt.le
    have hk2 : min (k.1 + 1) m = k.1 + 1 := min_eq_left (Nat.succ_le_of_lt k.isLt)
    simp only [u, hk1, hk2]; rfl
  exact hfin_eq.trans_le hsum_real

/-- Simultaneous pointwise and weighted $L^1$ approximation of `unitBVClass` by `ratUnitBVClass`. -/
theorem exists_ratUnitBVClass_approx {n : ℕ} (x : Fin n → ℝ)
    {ν : Fin n → Measure ℝ} {w : Fin n → ℝ → ℝ} (hw : ∀ i, Integrable (fun y ↦ |w i y|) (ν i))
    {v : ℝ → ℝ} (hv : v ∈ unitBVClass) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ ratUnitBVClass, (∀ i : Fin n, |q (x i) - v (x i)| < ε) ∧
      ∀ i : Fin n, ∫ y, |q y - v y| * |w i y| ∂(ν i) < ε := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · have h0 : ratStepFun Fin.elim0 (fun _ ↦ (0 : ℚ)) = fun _ ↦ 0 :=
      funext fun _ ↦ by simp [ratStepFun]
    exact ⟨ratStepFun Fin.elim0 (fun _ ↦ 0),
      ⟨⟨⟨0, (Fin.elim0, fun _ ↦ 0)⟩, rfl⟩, h0 ▸ unitMonoClass_subset_unitBVClass
        (const_mem_unitMonoClass ⟨le_rfl, zero_le_one⟩)⟩,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have hbv : BoundedVariationOn v Set.univ := ne_top_of_le_ne_top ENNReal.one_ne_top hv.2
  let V : ℝ → ℝ := fun t ↦ (eVariationOn v (Set.Iic t)).toReal
  have hV_mono : Monotone V := fun _ _ hle ↦
    ENNReal.toReal_mono (ne_top_of_le_ne_top hbv (eVariationOn.mono _ (Set.subset_univ _)))
      (eVariationOn.mono _ (Set.Iic_subset_Iic.mpr hle))
  have hV01 : ∀ t, V t ∈ Set.Icc 0 1 := fun t ↦ ⟨ENNReal.toReal_nonneg, by
    simpa [V, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top ((eVariationOn.mono _ (Set.subset_univ _)).trans hv.2)⟩
  obtain ⟨δ, m, hm, a, b, ys, mid, spt, hδ, hδ_lt_ε, hbd, hab, hdisj, hx_mem, htail_m,
    hloc_m, hosc, hspt_mono, hspt_ys, hspt_mid⟩ :=
    exists_ratMeasurePartition x hw V hV_mono hV01 hε
  let η : ℝ := min (δ / 2) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_half : η ≤ δ / 2 := min_le_left _ _
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  let r : ℝ := η / (2 * ((2 * m : ℝ) + 1))
  have hr : 0 < r := by positivity
  have hr_le : r ≤ η := by
    dsimp only [r]; rw [div_le_iff₀ (by positivity)]
    nlinarith [show (1 : ℝ) ≤ 2 * (2 * m + 1) by linarith [show (0 : ℝ) ≤ m by positivity]]
  have hval_ex : ∀ k : Fin (2 * m + 1), ∃ qk : ℚ,
      |(qk : ℝ) - (1 - η) * v (spt k)| < r := fun k ↦ by
    obtain ⟨qk, hq1, hq2⟩ := exists_rat_btwn
      (show (1 - η) * v (spt k) - r < (1 - η) * v (spt k) + r by linarith)
    exact ⟨qk, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose val hval_err using hval_ex
  have hval_bd : ∀ k : Fin (2 * m + 1), |(val k : ℝ)| ≤ 1 := fun k ↦ by
    have h1 : |(1 - η) * v (spt k)| ≤ 1 - η := by
      rw [abs_mul, abs_of_nonneg (by linarith)]; exact mul_le_of_le_one_right (by linarith) (hv.1 _)
    linarith [abs_sub_abs_le_abs_sub (val k : ℝ) ((1 - η) * v (spt k)), hval_err k]
  have hsum_v := sum_abs_diff_le_one_of_mem_unitBVClass' hspt_mono hv
  have htv_val : ∑ k : Fin (2 * m), |(val k.succ : ℝ) - val k.castSucc| ≤ 1 := by
    have hterm : ∀ k : Fin (2 * m), |(val k.succ : ℝ) - val k.castSucc| ≤
        (1 - η) * |v (spt k.succ) - v (spt k.castSucc)| + 2 * r := fun k ↦ by
      have h1 : (val k.succ : ℝ) - val k.castSucc = ((val k.succ : ℝ) - (1 - η) * v (spt k.succ)) +
          ((1 - η) * (v (spt k.succ) - v (spt k.castSucc)) -
            ((val k.castSucc : ℝ) - (1 - η) * v (spt k.castSucc))) := by ring
      rw [h1]
      calc |((val k.succ : ℝ) - (1 - η) * v (spt k.succ)) +
              ((1 - η) * (v (spt k.succ) - v (spt k.castSucc)) -
                ((val k.castSucc : ℝ) - (1 - η) * v (spt k.castSucc)))|
          ≤ |(val k.succ : ℝ) - (1 - η) * v (spt k.succ)| +
              (|(1 - η) * (v (spt k.succ) - v (spt k.castSucc))| +
                |(val k.castSucc : ℝ) - (1 - η) * v (spt k.castSucc)|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
        _ = |(val k.succ : ℝ) - (1 - η) * v (spt k.succ)| +
              ((1 - η) * |v (spt k.succ) - v (spt k.castSucc)| +
                |(val k.castSucc : ℝ) - (1 - η) * v (spt k.castSucc)|) := by
            rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - η by linarith)]
        _ ≤ r + ((1 - η) * |v (spt k.succ) - v (spt k.castSucc)| + r) :=
            add_le_add (hval_err k.succ).le (add_le_add le_rfl (hval_err k.castSucc).le)
        _ = (1 - η) * |v (spt k.succ) - v (spt k.castSucc)| + 2 * r := by ring
    calc ∑ k : Fin (2 * m), |(val k.succ : ℝ) - val k.castSucc|
        ≤ ∑ k : Fin (2 * m), ((1 - η) * |v (spt k.succ) - v (spt k.castSucc)| + 2 * r) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (1 - η) * (∑ k : Fin (2 * m), |v (spt k.succ) - v (spt k.castSucc)|) +
            (2 * m : ℝ) * (2 * r) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ (1 - η) * 1 + η := by
          have hr_sum : (2 * m : ℝ) * (2 * r) ≤ η := by
            rw [show (2 * m : ℝ) * (2 * r) = η * ((2 * m : ℝ) / ((2 * m : ℝ) + 1)) by
              dsimp only [r]; field_simp]
            exact mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).mpr (by linarith))
          exact add_le_add (mul_le_mul_of_nonneg_left hsum_v (by linarith)) hr_sum
      _ = 1 := by ring
  obtain ⟨k, hq_loc, hq_mid⟩ := ratStepFun_partition_eval hm (fun j ↦ (hab j).1.trans (hab j).2)
    (fun j ↦ (hdisj j).1.trans (hdisj j).2) val
  let q := ratStepFun k val
  have hq_bd : ∀ t, |q t| ≤ 1 := fun t ↦ hval_bd _
  have hq_mem : q ∈ ratUnitBVClass := ⟨⟨⟨2 * m, (k, val)⟩, rfl⟩,
    ⟨hq_bd, (eVariationOn_ratStepFun_le k val).trans (ENNReal.ofReal_le_one.mpr htv_val)⟩⟩
  have hval_v_err : ∀ k : Fin (2 * m + 1), |(val k : ℝ) - v (spt k)| ≤ δ := fun k ↦ calc
    |(val k : ℝ) - v (spt k)|
        ≤ |(val k : ℝ) - (1 - η) * v (spt k)| + |(1 - η) * v (spt k) - v (spt k)| :=
          abs_sub_le _ _ _
    _ ≤ r + η * |v (spt k)| := by
        rw [show (1 - η) * v (spt k) - v (spt k) = -(η * v (spt k)) by ring, abs_neg, abs_mul,
          abs_of_nonneg hη.le]
        exact add_le_add (hval_err k).le le_rfl
    _ ≤ η + η * 1 := add_le_add hr_le (mul_le_mul_of_nonneg_left (hv.1 _) hη.le)
    _ ≤ δ := by linarith [hη_half]
  have hys_err : ∀ j : Fin m, |q (ys j) - v (ys j)| ≤ δ := fun j ↦ by
    dsimp only [q]; rw [hq_loc j (ys j) ⟨(hab j).1.le, (hab j).2⟩]
    simpa only [hspt_ys j] using hval_v_err ⟨2 * j.1 + 1, by omega⟩
  have hmid_err : ∀ j : Fin (m - 1),
      ∀ t ∈ Set.Ico (b ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ : ℝ)
        (a ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : ℝ), |q t - v t| ≤ δ + δ := fun j t ht ↦ by
    have hj := j.isLt; dsimp only [q]; rw [hq_mid j t ht]
    have h1 : |(val ⟨2 * j.1 + 2, by omega⟩ : ℝ) - v (mid j)| ≤ δ := by
      simpa only [hspt_mid j] using hval_v_err ⟨2 * j.1 + 2, by omega⟩
    have h2 : |v (mid j) - v t| ≤ δ := by
      rcases le_total t (mid j) with hle | hge
      · exact (abs_sub_le_varIic hbv hle).trans
          ((le_abs_self (V (mid j) - V t)).trans (abs_sub_comm (V t) (V (mid j)) ▸ hosc j t ht))
      · rw [abs_sub_comm]
        exact (abs_sub_le_varIic hbv hge).trans
          ((le_abs_self (V t - V (mid j))).trans (hosc j t ht))
    exact (abs_sub_le _ (v (mid j)) _).trans (add_le_add h1 h2)
  have hμ_fin := isFiniteMeasure_sum_withDensity ν hw
  have hlin := lintegral_ratStep_err_lt (@measure_ne_top _ _ _ hμ_fin Set.univ)
    hm a b ys v q hv.1 hq_bd hδ hδ hys_err hmid_err htail_m hloc_m hbd
  refine ⟨q, hq_mem, fun i ↦ ?_, weighted_integral_lt_of_lintegral ν w hw
    ((measurable_ratStepFun k val).sub (measurable_of_boundedVariationOn hbv))
    (fun y ↦ (abs_sub _ _).trans (by
      have hqy := hq_bd y
      dsimp only [q] at hqy
      linarith [hqy, hv.1 y])) hε hlin⟩
  obtain ⟨j, hj⟩ := hx_mem i
  rw [← hj]; exact (hys_err j).trans_lt hδ_lt_ε

end RatStepApproximation

end Papers.arxiv_2205_00336
