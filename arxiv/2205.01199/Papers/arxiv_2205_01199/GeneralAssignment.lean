module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Arman Tadevosian, "On the
   maximum of a special random assignment process", arXiv:2205.01199,
   https://arxiv.org/abs/2205.01199. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.RandomAssignment.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2205_01199.AsymptoticsHelpers
public import Papers.arxiv_2205_01199.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2205_01199.GeneralAssignmentUpper
import Papers.arxiv_2205_01199.TailAndAnnealed

/-!
# General Assignment Theorem and Theorem 1 (`arXiv:2205.01199`)

This module proves:

1. `Papers.arxiv_2205_01199.general_iid_assignment_asymp`: the general i.i.d. random assignment
   asymptotic of Lifshits and Tadevosian (2022) (`\cite{Lifshits2022GenAP}`, cited at
   `main.tex:183`), stating that if $(w^{(n)}_{ij})_{1 \le i,j \le n}$ are i.i.d. non-negative
   random variables whose tail quantile function $g(p) = \inf\{r : \mathbb{P}(w \ge r) \le p\}$ is
   slowly varying at $0^+$, then $\mathbb{E}[\mathcal{M}_R] \sim n \, g(1/n)$ as $n \to \infty$.
2. `Papers.arxiv_2205_01199.special_assignment_main`: **Theorem 1** (`main.tex:159-167`,
   `\label{e:g}`, `\label{e:main}`), stating that for the special random assignment process
   $w_{ij} = \log(1 + \gamma_{ij} h_{ij})$ with i.i.d. $\gamma_{ij} \sim \mu$ supported on
   $[0, \infty)$ and independent i.i.d. $h_{ij} \sim \mathrm{Exp}(1)$, if $g(p)$ solving
   $p = \Lambda(e^r - 1)$ is slowly varying at $0^+$, then
   $\mathbb{E}[\mathcal{M}_R] \sim n \, g(1/n)$ as $n \to \infty$.

## Main declarations

- `Papers.arxiv_2205_01199.general_iid_assignment_asymp`: general i.i.d. assignment
  asymptotic under slow variation at $0^+$ of the tail quantile function.
- `Papers.arxiv_2205_01199.special_assignment_main`: Theorem 1 of `arXiv:2205.01199` via
  `tailQuantile μ`.
- `Papers.arxiv_2205_01199.special_assignment_main_of_sol`: Theorem 1 of `arXiv:2205.01199` for
  any non-negative solution $g(p)$ of $p = \Lambda(e^{g(p)} - 1)$ as $p \to 0^+$.

## Source correspondence

- `main.tex` lines 159–167 (Theorem 1, `\label{e:g}`,
  `\label{e:main}`) and lines 169–188 (proof reducing Theorem 1 to `\cite{Lifshits2022GenAP}`).
-/

public section

namespace Papers.arxiv_2205_01199

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-! ### 1. Greedy matching lower bound and `general_iid_assignment_asymp` -/

private lemma sdiff_nonempty_of_card_lt {n : ℕ} {S : Finset (Fin n)} (hS : S.card < n) :
    (Finset.univ \ S).Nonempty := by
  rw [← Finset.card_pos]
  have h1 := Finset.le_card_sdiff S Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

private noncomputable def argmaxOn {n : ℕ} (S : Finset (Fin n)) (hS : (Finset.univ \ S).Nonempty)
    (row : Fin n → ℝ) : Fin n :=
  let cands : Finset (Fin n) :=
    (Finset.univ \ S).filter (fun j ↦ row j = (Finset.univ \ S).sup' hS row)
  cands.min' (by
    obtain ⟨j, hj, hjM⟩ := Finset.exists_mem_eq_sup' hS row
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjM.symm⟩⟩)

private lemma argmaxOn_mem_filter {n : ℕ} (S : Finset (Fin n)) (hS : (Finset.univ \ S).Nonempty)
    (row : Fin n → ℝ) :
    argmaxOn S hS row ∈
      (Finset.univ \ S).filter (fun j ↦ row j = (Finset.univ \ S).sup' hS row) :=
  Finset.min'_mem _ _

private lemma argmaxOn_notMem {n : ℕ} (S : Finset (Fin n)) (hS : (Finset.univ \ S).Nonempty)
    (row : Fin n → ℝ) :
    argmaxOn S hS row ∉ S :=
  (Finset.mem_sdiff.mp (Finset.mem_filter.mp (argmaxOn_mem_filter S hS row)).1).2

private lemma le_argmaxOn {n : ℕ} (S : Finset (Fin n)) (hS : (Finset.univ \ S).Nonempty)
    (row : Fin n → ℝ) {j : Fin n} (hj : j ∉ S) :
    row j ≤ row (argmaxOn S hS row) := by
  rw [(Finset.mem_filter.mp (argmaxOn_mem_filter S hS row)).2]
  exact Finset.le_sup' row (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)

private lemma argmaxOn_eq_iff {n : ℕ} (S : Finset (Fin n)) (hS : (Finset.univ \ S).Nonempty)
    (row : Fin n → ℝ) (j₀ : Fin n) :
    argmaxOn S hS row = j₀ ↔
      j₀ ∉ S ∧ (∀ j ∉ S, row j ≤ row j₀) ∧ (∀ j < j₀, j ∉ S → row j < row j₀) := by
  constructor
  · rintro rfl
    refine ⟨argmaxOn_notMem S hS row, fun j hj ↦ le_argmaxOn S hS row hj, fun j hlt hj ↦ ?_⟩
    by_contra hle; push Not at hle
    have hmem_j : j ∈ (Finset.univ \ S).filter (fun c ↦ row c = (Finset.univ \ S).sup' hS row) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩,
        (le_antisymm (le_argmaxOn S hS row hj) hle).trans
          (Finset.mem_filter.mp (argmaxOn_mem_filter S hS row)).2⟩
    exact not_le_of_gt hlt (Finset.min'_le _ j hmem_j)
  · rintro ⟨hj₀, hmax, hfirst⟩
    have hM_eq : (Finset.univ \ S).sup' hS row = row j₀ :=
      le_antisymm ((Finset.sup'_le_iff hS row).mpr fun j hj ↦ hmax j (Finset.mem_sdiff.mp hj).2)
        (Finset.le_sup' row (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₀, hj₀⟩))
    have hmem_j₀ :
        j₀ ∈ (Finset.univ \ S).filter (fun c ↦ row c = (Finset.univ \ S).sup' hS row) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₀, hj₀⟩, hM_eq.symm⟩
    refine le_antisymm (Finset.min'_le _ j₀ hmem_j₀) ?_
    by_contra hlt; push Not at hlt
    obtain ⟨hsdiff, hrow_min⟩ := Finset.mem_filter.mp (argmaxOn_mem_filter S hS row)
    linarith [hfirst _ hlt (Finset.mem_sdiff.mp hsdiff).2, hrow_min.trans hM_eq]

private noncomputable def usedColsAux {n : ℕ} (w : Fin n → Fin n → ℝ) :
    (k : ℕ) → { S : Finset (Fin n) // S.card ≤ k }
  | 0 => ⟨∅, by simp⟩
  | k + 1 =>
    let prev := usedColsAux w k
    if hk : k < n then
      let j := argmaxOn prev.1 (sdiff_nonempty_of_card_lt (prev.2.trans_lt hk)) (w ⟨k, hk⟩)
      ⟨insert j prev.1, (Finset.card_insert_le j prev.1).trans (Nat.add_le_add_right prev.2 1)⟩
    else
      ⟨prev.1, prev.2.trans (Nat.le_succ k)⟩

private noncomputable def usedCols {n : ℕ} (w : Fin n → Fin n → ℝ) (k : ℕ) : Finset (Fin n) :=
  (usedColsAux w k).1

private lemma usedCols_card_le {n : ℕ} (w : Fin n → Fin n → ℝ) (k : ℕ) :
    (usedCols w k).card ≤ k :=
  (usedColsAux w k).2

private noncomputable def greedyCol {n : ℕ} (w : Fin n → Fin n → ℝ) (k : ℕ) (hk : k < n) : Fin n :=
  argmaxOn (usedCols w k) (sdiff_nonempty_of_card_lt ((usedCols_card_le w k).trans_lt hk))
    (w ⟨k, hk⟩)

private lemma usedCols_zero {n : ℕ} (w : Fin n → Fin n → ℝ) : usedCols w 0 = ∅ := rfl

private lemma usedCols_succ_of_lt {n : ℕ} (w : Fin n → Fin n → ℝ) {k : ℕ} (hk : k < n) :
    usedCols w (k + 1) = insert (greedyCol w k hk) (usedCols w k) := by
  simp only [usedCols, usedColsAux, dite_eq_left_of_eq_true (eq_true hk), greedyCol]

private lemma usedCols_succ_of_not_lt {n : ℕ} (w : Fin n → Fin n → ℝ) {k : ℕ} (hk : ¬ k < n) :
    usedCols w (k + 1) = usedCols w k := by
  simp only [usedCols, usedColsAux, dite_eq_right_of_eq_false (eq_false hk)]

private lemma greedyCol_notMem_usedCols {n : ℕ} (w : Fin n → Fin n → ℝ) {k : ℕ} (hk : k < n) :
    greedyCol w k hk ∉ usedCols w k :=
  argmaxOn_notMem _ _ _

private lemma le_greedyCol {n : ℕ} (w : Fin n → Fin n → ℝ) {k : ℕ} (hk : k < n)
    {j : Fin n} (hj : j ∉ usedCols w k) :
    w ⟨k, hk⟩ j ≤ w ⟨k, hk⟩ (greedyCol w k hk) :=
  le_argmaxOn _ _ _ hj

private lemma greedyCol_mem_usedCols_of_lt {n : ℕ} (w : Fin n → Fin n → ℝ)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < n) (hlt : k₁ < k₂) :
    greedyCol w k₁ hk₁ ∈ usedCols w k₂ := by
  induction k₂ with
  | zero => omega
  | succ k ih =>
    by_cases hkn : k < n
    · rw [usedCols_succ_of_lt w hkn, Finset.mem_insert]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
      · exact Or.inr (ih h)
      · exact Or.inl rfl
    · rw [usedCols_succ_of_not_lt w hkn]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
      · exact ih h
      · exact False.elim (hkn hk₁)

private lemma greedyCol_injective {n m : ℕ} (hm : m ≤ n) (w : Fin n → Fin n → ℝ) :
    Function.Injective (fun k : Fin m ↦ greedyCol w k.1 (k.2.trans_le hm)) := by
  intro k₁ k₂ heq
  dsimp only at heq
  rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq' | hgt
  · exact False.elim (greedyCol_notMem_usedCols w (k₂.2.trans_le hm)
      (heq ▸ greedyCol_mem_usedCols_of_lt w (k₁.2.trans_le hm) hlt))
  · exact Fin.ext heq'
  · exact False.elim (greedyCol_notMem_usedCols w (k₁.2.trans_le hm)
      (heq.symm ▸ greedyCol_mem_usedCols_of_lt w (k₂.2.trans_le hm) hgt))

private lemma exists_measurable_preimage_usedCols (n k : ℕ) (S : Finset (Fin n)) :
    ∃ E : Set ({ ij : Fin n × Fin n // ij.1.1 < k } → ℝ),
      MeasurableSet E ∧
      ∀ w : Fin n → Fin n → ℝ,
        usedCols w k = S ↔
          (fun ij : { ij : Fin n × Fin n // ij.1.1 < k } ↦ w ij.1.1 ij.1.2) ∈ E := by
  induction k generalizing S with
  | zero =>
    refine ⟨if S = ∅ then Set.univ else ∅, ?_, fun w ↦ ?_⟩
    · split_ifs <;> simp
    · rw [usedCols_zero]
      split_ifs with hS
      · subst hS; simp
      · simp [Ne.symm hS]
  | succ k ih =>
    let Idx := { ij : Fin n × Fin n // ij.1.1 < k }
    let Idx' := { ij : Fin n × Fin n // ij.1.1 < k + 1 }
    let proj : (Idx' → ℝ) → (Idx → ℝ) :=
      fun x ij ↦ x ⟨ij.1, Nat.lt_succ_of_lt ij.2⟩
    have hproj_meas : Measurable proj :=
      Measurable.of_eval fun ij ↦ measurable_pi_apply _
    by_cases hk : k < n
    · choose E₀ hE₀_meas hE₀_iff using ih
      let stepSet : Finset (Fin n) → Fin n → Set (Idx' → ℝ) := fun T j₀ ↦
        { x : Idx' → ℝ | j₀ ∉ T } ∩
          ((proj ⁻¹' E₀ T) ∩
            ((⋂ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ T),
              { x : Idx' → ℝ | x ⟨(⟨k, hk⟩, j), Nat.lt_succ_self k⟩ ≤
                x ⟨(⟨k, hk⟩, j₀), Nat.lt_succ_self k⟩ }) ∩
            (⋂ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < j₀ ∧ j ∉ T),
              { x : Idx' → ℝ | x ⟨(⟨k, hk⟩, j), Nat.lt_succ_self k⟩ <
                x ⟨(⟨k, hk⟩, j₀), Nat.lt_succ_self k⟩ })))
      have hstep_meas : ∀ T j₀, MeasurableSet (stepSet T j₀) := by
        intro T j₀
        refine (MeasurableSet.const (p := j₀ ∉ T)).inter
          (((hE₀_meas T).preimage hproj_meas).inter (MeasurableSet.inter ?_ ?_))
        · exact Finset.measurableSet_biInter _ fun _ _ ↦
            measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
        · exact Finset.measurableSet_biInter _ fun _ _ ↦
            measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
      let pairs : Finset (Finset (Fin n) × Fin n) :=
        Finset.univ.filter (fun p : Finset (Fin n) × Fin n ↦ insert p.2 p.1 = S)
      refine ⟨⋃ p ∈ pairs, stepSet p.1 p.2,
        Finset.measurableSet_biUnion pairs fun p _ ↦ hstep_meas p.1 p.2, fun w ↦ ?_⟩
      simp only [mem_iUnion, exists_prop, pairs, Finset.mem_filter, Finset.mem_univ, true_and,
        stepSet, mem_inter_iff, mem_preimage, mem_iInter]
      rw [usedCols_succ_of_lt w hk]
      constructor
      · intro hinsert
        exact ⟨(usedCols w k, greedyCol w k hk), hinsert, greedyCol_notMem_usedCols w hk,
          (hE₀_iff (usedCols w k) w).mp rfl, fun j hj ↦ le_greedyCol w hk hj, fun j ⟨hlt, hj⟩ ↦
            ((argmaxOn_eq_iff _ _ (w ⟨k, hk⟩) (greedyCol w k hk)).mp rfl).2.2 j hlt hj⟩
      · rintro ⟨⟨T, j₀⟩, rfl, hj₀, hT_mem, hmax, hfirst⟩
        have hT_eq : usedCols w k = T := (hE₀_iff T w).mpr hT_mem
        rw [hT_eq, show greedyCol w k hk = j₀ from (argmaxOn_eq_iff _ _ _ _).mpr
          ⟨hT_eq ▸ hj₀, fun j hj ↦ hmax j (hT_eq ▸ hj), fun j hlt hj ↦ hfirst j ⟨hlt, hT_eq ▸ hj⟩⟩]
    · obtain ⟨E₀, hE₀_meas, hE₀_iff⟩ := ih S
      exact ⟨proj ⁻¹' E₀, hE₀_meas.preimage hproj_meas,
        fun w ↦ (usedCols_succ_of_not_lt w hk).symm ▸ hE₀_iff w⟩

private lemma measurableSet_usedCols_eq (n k : ℕ) (S : Finset (Fin n)) :
    MeasurableSet { w : Fin n × Fin n → ℝ | usedCols (Function.curry w) k = S } := by
  obtain ⟨E, hE_meas, hE_iff⟩ := exists_measurable_preimage_usedCols n k S
  have hset : { w : Fin n × Fin n → ℝ | usedCols (Function.curry w) k = S } =
      (fun (w : Fin n × Fin n → ℝ) (ij : { ij : Fin n × Fin n // ij.1.1 < k }) ↦ w ij.1) ⁻¹' E := by
    ext w
    exact hE_iff (Function.curry w)
  rw [hset]
  exact hE_meas.preimage (Measurable.of_eval fun ij ↦ measurable_pi_apply ij.1)

private lemma measurableSet_greedy_step_good (n : ℕ) {k : ℕ} (hk : k < n) (r : ℝ) :
    MeasurableSet { w : Fin n × Fin n → ℝ |
      ∃ j ∉ usedCols (Function.curry w) k, r ≤ canonicalIIDEntry (Fin n) ⟨k, hk⟩ j w } := by
  have heq : { w : Fin n × Fin n → ℝ |
      ∃ j ∉ usedCols (Function.curry w) k, r ≤ canonicalIIDEntry (Fin n) ⟨k, hk⟩ j w } =
      ⋃ S ∈ (Finset.univ : Finset (Finset (Fin n))),
        ({ w : Fin n × Fin n → ℝ | usedCols (Function.curry w) k = S } ∩
          ⋃ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ S),
            { w : Fin n × Fin n → ℝ | r ≤ w (⟨k, hk⟩, j) }) := by
    ext w
    simp only [mem_ofPred_eq, canonicalIIDEntry_apply, mem_iUnion, Finset.mem_univ, true_and,
      mem_inter_iff, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨j, hj, hr⟩
      exact ⟨usedCols (Function.curry w) k, rfl, j, hj, hr⟩
    · rintro ⟨S, rfl, j, hj, hr⟩
      exact ⟨j, hj, hr⟩
  rw [heq]
  refine Finset.measurableSet_biUnion (Finset.univ : Finset (Finset (Fin n))) fun S _ ↦
    (measurableSet_usedCols_eq n k S).inter ?_
  refine Finset.measurableSet_biUnion _ fun j _ ↦ ?_
  exact measurableSet_Ici.preimage (measurable_pi_apply ((⟨k, hk⟩, j) : Fin n × Fin n))

private lemma measureReal_greedy_step_ge_canonical {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_nonneg : ν (Set.Iio 0) = 0) (n : ℕ) {k : ℕ} (hk : k < n) (r : ℝ) :
    1 - (1 - ν.real (Set.Ici r)) ^ (n - k) ≤
      (canonicalIIDMeasure (Fin n) ν).real { w : Fin n × Fin n → ℝ |
        ∃ j ∉ usedCols (Function.curry w) k, r ≤ canonicalIIDEntry (Fin n) ⟨k, hk⟩ j w } := by
  let P := canonicalIIDMeasure (Fin n) ν
  let W := canonicalIIDEntry (Fin n)
  have hW : IsIIDNonnegAssignment P W ν := isIIDNonnegAssignment_canonical (Fin n) ν hν_nonneg
  have hmeas_entry : ∀ ij : Fin n × Fin n, Measurable (fun w : Fin n × Fin n → ℝ ↦ W ij.1 ij.2 w) :=
    fun ij ↦ measurable_pi_apply ij
  let good : Set (Fin n × Fin n → ℝ) :=
    { w | ∃ j ∉ usedCols (Function.curry w) k, r ≤ W ⟨k, hk⟩ j w }
  let bad : Set (Fin n × Fin n → ℝ) :=
    { w | ∀ j ∉ usedCols (Function.curry w) k, W ⟨k, hk⟩ j w < r }
  have hgood_meas : MeasurableSet good := measurableSet_greedy_step_good n hk r
  have hcompl_eq : bad = goodᶜ := by
    ext w; simp [good, bad]
  let piece : Finset (Fin n) → Set (Fin n × Fin n → ℝ) :=
    fun S ↦ { w | usedCols (Function.curry w) k = S } ∩ { w | ∀ j ∉ S, W ⟨k, hk⟩ j w < r }
  have hbad_eq : bad = ⋃ S ∈ (Finset.univ : Finset (Finset (Fin n))), piece S := by
    ext w
    simp only [bad, piece, mem_ofPred_eq, mem_iUnion, Finset.mem_univ, true_and, mem_inter_iff,
      exists_prop]
    constructor
    · intro h; exact ⟨usedCols (Function.curry w) k, rfl, h⟩
    · rintro ⟨S, rfl, h⟩; exact h
  have hpiece_bound : ∀ S : Finset (Fin n),
      P.real (piece S) ≤
        P.real { w | usedCols (Function.curry w) k = S } * (1 - ν.real (Set.Ici r)) ^ (n - k) := by
    intro S
    obtain ⟨E, hE_meas, hE_iff⟩ := exists_measurable_preimage_usedCols n k S
    let Idx := { ij : Fin n × Fin n // ij.1.1 < k }
    let X₁ : (Fin n × Fin n → ℝ) → (Idx → ℝ) := fun w ij ↦ W ij.1.1 ij.1.2 w
    let X₂ : (Fin n × Fin n → ℝ) → (Fin n → ℝ) := fun w j ↦ W ⟨k, hk⟩ j w
    have hX₁_eq : { w | usedCols (Function.curry w) k = S } = X₁ ⁻¹' E := by
      ext w; exact hE_iff (Function.curry w)
    let box : Set (Fin n → ℝ) := Set.univ.pi fun j ↦ if j ∉ S then Set.Iio r else Set.univ
    have hbox_meas : MeasurableSet box :=
      MeasurableSet.univ_pi fun j ↦ by split_ifs <;> simp
    have hX₂_eq : { w | ∀ j ∉ S, W ⟨k, hk⟩ j w < r } = X₂ ⁻¹' box := by
      ext w; simp [X₂, box]
    let I₁ : Finset (Fin n × Fin n) := Finset.univ.image (fun ij : Idx ↦ ij.1)
    let I₂ : Finset (Fin n × Fin n) := Finset.univ.image (fun j : Fin n ↦ (⟨k, hk⟩, j))
    have hdisj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro ij hij₁ hij₂
      obtain ⟨⟨ij', hij'_lt⟩, _, rfl⟩ := Finset.mem_image.mp hij₁
      obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hij₂
      have hrow : ij'.1.1 = k := (congr_arg (fun p : Fin n × Fin n ↦ p.1.1) heq).symm
      omega
    have hind_sub := hW.iIndepFun.indepFun_finset I₁ I₂ hdisj hmeas_entry
    let φ₁ : (I₁ → ℝ) → (Idx → ℝ) := fun f ij ↦
      f ⟨ij.1, Finset.mem_image.mpr ⟨ij, Finset.mem_univ ij, rfl⟩⟩
    let φ₂ : (I₂ → ℝ) → (Fin n → ℝ) := fun f j ↦
      f ⟨(⟨k, hk⟩, j), Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
    have hφ₁_meas : Measurable φ₁ := Measurable.of_eval fun ij ↦ measurable_pi_apply _
    have hφ₂_meas : Measurable φ₂ := Measurable.of_eval fun j ↦ measurable_pi_apply _
    have hind_X : IndepFun X₁ X₂ P := hind_sub.comp hφ₁_meas hφ₂_meas
    have hprod_meas := hind_X.measure_inter_preimage_eq_mul E box hE_meas hbox_meas
    have hbox_prob : P.real (X₂ ⁻¹' box) = (1 - ν.real (Set.Ici r)) ^ (Finset.univ \ S).card := by
      have hind_row : iIndepFun (fun j : Fin n ↦ W ⟨k, hk⟩ j) P :=
        hW.iIndepFun.precomp (g := fun j : Fin n ↦ (⟨k, hk⟩, j))
          fun j₁ j₂ h ↦ (Prod.mk.inj h).2
      have hlaw_row := hind_row.hasLaw_pi (fun j ↦ hW.hasLaw ⟨k, hk⟩ j)
      have hmeas_eq : P (X₂ ⁻¹' box) = (Measure.pi fun _ : Fin n ↦ ν) box := by
        rw [← hlaw_row.map_eq, Measure.map_apply_of_aemeasurable hlaw_row.aemeasurable hbox_meas]
      dsimp only [Measure.real]
      rw [hmeas_eq, Measure.pi_pi]
      have hiio_eq : ν.real (Set.Iio r) = 1 - ν.real (Set.Ici r) := by
        have hcomp := measureReal_add_measureReal_compl (μ := ν) (measurableSet_Iio (a := r))
        rw [Set.compl_Iio, probReal_univ] at hcomp
        linarith
      rw [ENNReal.toReal_prod]
      calc ∏ i : Fin n, (ν (if i ∉ S then Set.Iio r else Set.univ)).toReal
          = ∏ i : Fin n, if i ∉ S then (1 - ν.real (Set.Ici r)) else 1 := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              by_cases hi : i ∉ S
              · simp only [hi]; exact hiio_eq
              · simp [hi]
        _ = ∏ _ ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ S), (1 - ν.real (Set.Ici r)) := by
              rw [← Finset.prod_filter]
        _ = (1 - ν.real (Set.Ici r)) ^ (Finset.univ \ S).card := by
              have hfilt : Finset.univ.filter (fun i : Fin n ↦ i ∉ S) = Finset.univ \ S := by
                ext i; simp
              rw [hfilt, Finset.prod_const]
    have hbase_nn : 0 ≤ 1 - ν.real (Set.Ici r) :=
      sub_nonneg.mpr (ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using measure_mono (μ := ν) (Set.subset_univ _)))
    have hbase_le1 : 1 - ν.real (Set.Ici r) ≤ 1 := sub_le_self 1 measureReal_nonneg
    by_cases hSk : S.card ≤ k
    · have hpow_le : (1 - ν.real (Set.Ici r)) ^ (Finset.univ \ S).card ≤
          (1 - ν.real (Set.Ici r)) ^ (n - k) := by
        refine pow_le_pow_of_le_one hbase_nn hbase_le1 ?_
        have hcard_sdiff :
            (Finset.univ : Finset (Fin n)).card - S.card ≤ (Finset.univ \ S).card :=
          Finset.le_card_sdiff S Finset.univ
        have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
        omega
      have hpiece_eq : P.real (piece S) =
          P.real { w | usedCols (Function.curry w) k = S } *
            (1 - ν.real (Set.Ici r)) ^ (Finset.univ \ S).card := by
        have hset : piece S = X₁ ⁻¹' E ∩ X₂ ⁻¹' box := by
          rw [← hX₁_eq, ← hX₂_eq]
        rw [hset, Measure.real, hprod_meas, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
          ← hX₁_eq, hbox_prob]
      rw [hpiece_eq]
      exact mul_le_mul_of_nonneg_left hpow_le measureReal_nonneg
    · have hemp : { w : Fin n × Fin n → ℝ | usedCols (Function.curry w) k = S } = ∅ := by
        ext w
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hS_eq
        exact hSk (hS_eq ▸ usedCols_card_le (Function.curry w) k)
      have hpiece0 : piece S = ∅ := by simp [piece, hemp]
      simp [hpiece0, hemp]
  have hsum_parts : ∑ S : Finset (Fin n), P.real { w | usedCols (Function.curry w) k = S } = 1 := by
    have hdisj_parts :
        ((Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
          (fun S ↦ { w | usedCols (Function.curry w) k = S }) := fun S₁ _ S₂ _ hne ↦
      Set.disjoint_left.mpr fun w h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hunion_parts : (⋃ S ∈ (Finset.univ : Finset (Finset (Fin n))),
        { w | usedCols (Function.curry w) k = S }) = Set.univ := by ext w; simp
    rw [← measureReal_biUnion_finset hdisj_parts fun S _ ↦ measurableSet_usedCols_eq n k S,
      hunion_parts, probReal_univ]
  have hbad_le : P.real bad ≤ (1 - ν.real (Set.Ici r)) ^ (n - k) := by
    rw [hbad_eq]
    calc P.real (⋃ S ∈ (Finset.univ : Finset (Finset (Fin n))), piece S)
        ≤ ∑ S : Finset (Fin n), P.real (piece S) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ S : Finset (Fin n),
            P.real { w | usedCols (Function.curry w) k = S } *
              (1 - ν.real (Set.Ici r)) ^ (n - k) :=
          Finset.sum_le_sum fun S _ ↦ hpiece_bound S
      _ = (∑ S : Finset (Fin n), P.real { w | usedCols (Function.curry w) k = S }) *
            (1 - ν.real (Set.Ici r)) ^ (n - k) :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 - ν.real (Set.Ici r)) ^ (n - k) := by rw [hsum_parts, one_mul]
  have hcomp := measureReal_add_measureReal_compl (μ := P) hgood_meas
  rw [probReal_univ, ← hcompl_eq] at hcomp
  change 1 - (1 - ν.real (Set.Ici r)) ^ (n - k) ≤ P.real good
  linarith

private lemma expected_maxAssignment_lower_bound
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)}
    {W : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {ν : Measure ℝ}
    (hW : ∀ n, IsIIDNonnegAssignment (P n) (W n) ν)
    (hg : IsSlowlyVaryingAtZero (rvTailQuantile ν id))
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) ^ 4 * ((n : ℝ) * rvTailQuantile ν id ((n : ℝ)⁻¹)) ≤
        ∫ ω, maxAssignment (fun i j ↦ W n i j ω) ∂(P n) := by
  have := (hW 0).isProbabilityMeasure_law
  have hν_nonneg : ν (Set.Iio 0) = 0 := (hW 0).measure_Iio_zero
  obtain ⟨T₀, hT₀, hpos, hpot⟩ := exists_potter_bound_rvTailQuantile hν_nonneg hg
  have hint_id : Integrable id ν := integrable_id_of_potter hν_nonneg hT₀ hpos hpot
  let M : ℕ := max 1 ⌈-Real.log ε / ε⌉₊
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hexp_le : Real.exp (-(ε * (M : ℝ))) ≤ ε := by
    have hceil : -Real.log ε / ε ≤ (M : ℝ) :=
      (Nat.le_ceil (-Real.log ε / ε)).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hmul : -Real.log ε ≤ ε * (M : ℝ) := by
      have h1 := (div_le_iff₀ hε0).mp hceil
      linarith [mul_comm (M : ℝ) ε]
    exact (Real.exp_le_exp.mpr (by linarith)).trans (Real.exp_log hε0).le
  let g : ℝ → ℝ := rvTailQuantile ν id
  have hlim : Tendsto (fun p : ℝ ↦ g ((M : ℝ) * p) / g p) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    hg.tendsto_div hM_pos
  have hIoo : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), p ∈ Set.Ioo (0 : ℝ) (M : ℝ)⁻¹ :=
    Ioo_mem_nhdsGT (inv_pos.mpr hM_pos)
  have hev_p : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ),
      (M : ℝ) * p < 1 ∧ 1 - ε < g ((M : ℝ) * p) / g p :=
    (hIoo.mono fun p hp ↦ by
      have hmul := mul_lt_mul_of_pos_left hp.2 hM_pos
      rwa [mul_inv_cancel₀ hM_pos.ne'] at hmul).and
      (hlim.eventually (lt_mem_nhds (by linarith)))
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have hev_n : ∀ᶠ n : ℕ in atTop,
      T₀ ≤ (n : ℝ) ∧ 2 / ε < (n : ℝ) ∧ (M : ℝ) * (n : ℝ)⁻¹ < 1 ∧
        1 - ε < g ((M : ℝ) * (n : ℝ)⁻¹) / g ((n : ℝ)⁻¹) :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T₀)).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / ε))).and
        (hinv_tendsto.eventually hev_p))
  filter_upwards [hev_n] with n ⟨hnT, hn_eps, hMn_lt1, hratio⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn : 0 < n := Nat.cast_pos.mp hn_pos
  have hgn_pos : 0 < g ((n : ℝ)⁻¹) := hpos (n : ℝ) hnT
  let r : ℝ := (1 - ε) * g ((n : ℝ)⁻¹)
  have hr_pos : 0 < r := mul_pos (by linarith) hgn_pos
  have hr_lt_gM : r < g ((M : ℝ) * (n : ℝ)⁻¹) := by
    have h1 := (lt_div_iff₀ hgn_pos).mp hratio
    dsimp only [r]
    linarith
  have htail_gt : (M : ℝ) / (n : ℝ) < ν.real (Set.Ici r) := by
    have h1 := lt_measureReal_Ici_of_lt_rvTailQuantile_id hν_nonneg hMn_lt1 hr_lt_gM
    simpa [div_eq_mul_inv] using h1
  let m : ℕ := ⌊(1 - ε) * (n : ℝ)⌋₊
  have hm_le_n : m ≤ n := by
    have h1 : (1 - ε) * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hm_ge : (1 - ε) ^ 2 * (n : ℝ) ≤ (m : ℝ) := by
    have hfloor : (1 - ε) * (n : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h2 : 2 < ε * (n : ℝ) := by
      have := (div_lt_iff₀ hε0).mp hn_eps
      linarith [mul_comm (n : ℝ) ε]
    have hquad : (1 - ε) ^ 2 * (n : ℝ) = (1 - ε) * (n : ℝ) - ε * (1 - ε) * (n : ℝ) := by ring
    have hslack : 1 < ε * (1 - ε) * (n : ℝ) := by nlinarith
    linarith
  rw [expected_maxAssignment_eq_canonical (hW n)]
  let Pc := canonicalIIDMeasure (Fin n) ν
  let Wc := canonicalIIDEntry (Fin n)
  have hWc : IsIIDNonnegAssignment Pc Wc ν := isIIDNonnegAssignment_canonical (Fin n) ν hν_nonneg
  have hint_max_c : Integrable (fun w : Fin n × Fin n → ℝ ↦
      maxAssignment (fun i j ↦ Wc i j w)) Pc :=
    integrable_maxAssignment hWc hint_id
  let rowMap : Fin m → Fin n := fun k ↦ ⟨k.1, k.2.trans_le hm_le_n⟩
  have hrow_inj : Function.Injective rowMap := fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)
  let indFn : Fin m → (Fin n × Fin n → ℝ) → ℝ := fun k ↦
    { w : Fin n × Fin n → ℝ |
      ∃ j ∉ usedCols (Function.curry w) k.1, r ≤ Wc (rowMap k) j w }.indicator (fun _ ↦ r)
  have hind_meas : ∀ k : Fin m, MeasurableSet
      { w : Fin n × Fin n → ℝ |
        ∃ j ∉ usedCols (Function.curry w) k.1, r ≤ Wc (rowMap k) j w } :=
    fun k ↦ measurableSet_greedy_step_good n (k.2.trans_le hm_le_n) r
  have hind_int : ∀ k : Fin m, Integrable (indFn k) Pc :=
    fun k ↦ (integrable_const r).indicator (hind_meas k)
  have hae_nonneg_all : ∀ᵐ w ∂Pc, ∀ i j : Fin n, 0 ≤ Wc i j w := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact fun j ↦ hWc.ae_nonneg i j
  have hae_dom : (fun w ↦ ∑ k : Fin m, indFn k w) ≤ᵐ[Pc]
      fun w ↦ maxAssignment (fun i j ↦ Wc i j w) := by
    filter_upwards [hae_nonneg_all] with w hw
    let colMap : Fin m → Fin n := fun k ↦ greedyCol (Function.curry w) k.1 (k.2.trans_le hm_le_n)
    have hcol_inj : Function.Injective colMap := greedyCol_injective hm_le_n (Function.curry w)
    calc ∑ k : Fin m, indFn k w
        ≤ ∑ k : Fin m, Wc (rowMap k) (colMap k) w := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp only [indFn]
          by_cases hgood : ∃ j ∉ usedCols (Function.curry w) k.1, r ≤ Wc (rowMap k) j w
          · rw [Set.indicator_of_mem hgood]
            obtain ⟨j, hj, hrj⟩ := hgood
            exact hrj.trans (le_greedyCol (Function.curry w) (k.2.trans_le hm_le_n) hj)
          · rw [Set.indicator_of_notMem hgood]
            exact hw (rowMap k) (colMap k)
      _ ≤ maxAssignment (fun i j ↦ Wc i j w) :=
          le_maxAssignment_of_injective hw hrow_inj hcol_inj
  have hsum_int :
      ∫ w, ∑ k : Fin m, indFn k w ∂Pc =
        ∑ k : Fin m, Pc.real { w : Fin n × Fin n → ℝ |
          ∃ j ∉ usedCols (Function.curry w) k.1, r ≤ Wc (rowMap k) j w } * r := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ hind_int k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [indFn]
    rw [integral_indicator_const r (hind_meas k), smul_eq_mul]
  have hstep_ge : ∀ k : Fin m,
      1 - ε ≤ Pc.real { w : Fin n × Fin n → ℝ |
        ∃ j ∉ usedCols (Function.curry w) k.1, r ≤ Wc (rowMap k) j w } := by
    intro k
    have hk_lt : k.1 < n := k.2.trans_le hm_le_n
    have h1 := measureReal_greedy_step_ge_canonical hν_nonneg n hk_lt r
    have hbase_nn : 0 ≤ 1 - ν.real (Set.Ici r) :=
      sub_nonneg.mpr (ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using measure_mono (μ := ν) (Set.subset_univ _)))
    have hbase_le_exp : 1 - ν.real (Set.Ici r) ≤ Real.exp (-((M : ℝ) / (n : ℝ))) := by
      have hlin : 1 - ν.real (Set.Ici r) ≤ -((M : ℝ) / (n : ℝ)) + 1 := by linarith
      exact hlin.trans (Real.add_one_le_exp _)
    have hnk_ge : ε * (n : ℝ) ≤ ((n - k.1 : ℕ) : ℝ) := by
      have hkm : (k.1 : ℝ) ≤ (1 - ε) * (n : ℝ) :=
        (Nat.cast_le.mpr k.2.le).trans (Nat.floor_le (mul_nonneg (by linarith) hn_pos.le))
      rw [Nat.cast_sub hk_lt.le]
      nlinarith
    have hexp_pow : ∀ d : ℕ,
        (Real.exp (-((M : ℝ) / (n : ℝ)))) ^ d = Real.exp (-(((M : ℝ) / (n : ℝ)) * (d : ℝ))) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ, ih, ← Real.exp_add, Nat.cast_succ]
        congr 1
        ring
    have hpow_le : (1 - ν.real (Set.Ici r)) ^ (n - k.1) ≤ ε := by
      calc (1 - ν.real (Set.Ici r)) ^ (n - k.1)
          ≤ (Real.exp (-((M : ℝ) / (n : ℝ)))) ^ (n - k.1) :=
            pow_le_pow_left₀ hbase_nn hbase_le_exp _
        _ = Real.exp (-(((M : ℝ) / (n : ℝ)) * ((n - k.1 : ℕ) : ℝ))) := hexp_pow (n - k.1)
        _ ≤ Real.exp (-(ε * (M : ℝ))) := by
            rw [Real.exp_le_exp]
            have hmul : ε * (M : ℝ) ≤ ((M : ℝ) / (n : ℝ)) * ((n - k.1 : ℕ) : ℝ) := by
              calc ε * (M : ℝ) = ((M : ℝ) / (n : ℝ)) * (ε * (n : ℝ)) := by
                    field_simp [hn_pos.ne']
                _ ≤ ((M : ℝ) / (n : ℝ)) * ((n - k.1 : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_left hnk_ge (by positivity)
            linarith
        _ ≤ ε := hexp_le
    linarith
  have htotal : (1 - ε) ^ 4 * ((n : ℝ) * g ((n : ℝ)⁻¹)) ≤
      ∑ k : Fin m, Pc.real { w : Fin n × Fin n → ℝ |
        ∃ j ∉ usedCols (Function.curry w) k.1, r ≤ Wc (rowMap k) j w } * r := by
    calc (1 - ε) ^ 4 * ((n : ℝ) * g ((n : ℝ)⁻¹))
        = ((1 - ε) ^ 2 * (n : ℝ)) * ((1 - ε) * r) := by dsimp only [r]; ring
      _ ≤ (m : ℝ) * ((1 - ε) * r) :=
          mul_le_mul_of_nonneg_right hm_ge (mul_nonneg (by linarith) hr_pos.le)
      _ = ∑ _ : Fin m, (1 - ε) * r := by simp
      _ ≤ ∑ k : Fin m, Pc.real { w : Fin n × Fin n → ℝ |
            ∃ j ∉ usedCols (Function.curry w) k.1, r ≤ Wc (rowMap k) j w } * r :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hstep_ge k) hr_pos.le
  calc (1 - ε) ^ 4 * ((n : ℝ) * g ((n : ℝ)⁻¹))
      ≤ ∑ k : Fin m, Pc.real { w : Fin n × Fin n → ℝ |
          ∃ j ∉ usedCols (Function.curry w) k.1, r ≤ Wc (rowMap k) j w } * r := htotal
    _ = ∫ w, ∑ k : Fin m, indFn k w ∂Pc := hsum_int.symm
    _ ≤ ∫ w, maxAssignment (fun i j ↦ Wc i j w) ∂Pc :=
        integral_mono_ae (integrable_finsetSum Finset.univ fun k _ ↦ hind_int k) hint_max_c hae_dom

/-- General i.i.d. random assignment asymptotic of Lifshits and Tadevosian (2022)
(`\cite{Lifshits2022GenAP}`, cited at `main.tex:183`): if $(w^{(n)}_{ij})_{1 \le i,j \le n}$ are
i.i.d. non-negative random variables whose tail quantile function
$g(p) = \inf\{r : \mathbb{P}(w \ge r) \le p\}$ is slowly varying at $0^+$, then
$\mathbb{E}[\mathcal{M}_R] \sim n \, g(1/n)$ as $n \to \infty$. -/
theorem general_iid_assignment_asymp
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)}
    {W : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {ν : Measure ℝ}
    (hW : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n) (W n) ν)
    (hg : IsSlowlyVaryingAtZero (rvTailQuantile ν id)) :
    (fun n : ℕ ↦ ∫ ω, maxAssignment (fun i j ↦ W n i j ω) ∂(P n)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * rvTailQuantile ν id ((n : ℝ)⁻¹)) := by
  have := (hW 0).isProbabilityMeasure_law
  have hν_nonneg : ν (Set.Iio 0) = 0 := (hW 0).measure_Iio_zero
  obtain ⟨T₀, _, hpos, _⟩ := exists_potter_bound_rvTailQuantile hν_nonneg hg
  let g : ℝ → ℝ := rvTailQuantile ν id
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * g ((n : ℝ)⁻¹) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T₀)] with n hnT
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    exact mul_pos hn_pos (hpos (n : ℝ) hnT)
  refine (isEquivalent_iff_tendsto_one (hev_pos.mono fun _ h ↦ h.ne')).mpr ?_
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := min (δ / 5) (1 / 4)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε2 : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hε1 : ε < 1 := hε2.trans (by norm_num)
  have h3ε : 3 * ε < δ := by
    have : ε ≤ δ / 5 := min_le_left _ _
    linarith
  have h4ε : 1 - (1 - ε) ^ 4 < δ := by
    have hbern : 1 - 4 * ε ≤ (1 - ε) ^ 4 := by
      have h1 : 0 ≤ ε ^ 2 * (6 - 4 * ε + ε ^ 2) := by nlinarith
      linarith [show (1 - ε) ^ 4 = 1 - 4 * ε + ε ^ 2 * (6 - 4 * ε + ε ^ 2) by ring]
    have : ε ≤ δ / 5 := min_le_left _ _
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hev_pos.and ((expected_maxAssignment_upper_bound hW hg hε0 hε1).and
      (expected_maxAssignment_lower_bound hW hg hε0 hε2)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hden_pos, hub, hlb⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  dsimp only [Pi.div_apply, g]
  constructor
  · have hdiv_gt : (1 - ε) ^ 4 ≤
        (∫ ω, maxAssignment (fun i j ↦ W n i j ω) ∂(P n)) /
          ((n : ℝ) * rvTailQuantile ν id ((n : ℝ)⁻¹)) :=
      (le_div_iff₀ hden_pos).mpr hlb
    linarith
  · have hdiv_lt :
        (∫ ω, maxAssignment (fun i j ↦ W n i j ω) ∂(P n)) /
          ((n : ℝ) * rvTailQuantile ν id ((n : ℝ)⁻¹)) ≤ 1 + 3 * ε :=
      (div_le_iff₀ hden_pos).mpr hub
    linarith

/-! ### 5. Theorem 1 (`special_assignment_main`, `main.tex:159-167`) -/

private lemma measurable_specialWeight_prod :
    Measurable (fun p : ℝ × ℝ ↦ specialWeight p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ specialWeight p.1 p.2) = fun p : ℝ × ℝ ↦ Real.log (1 + p.1 * p.2) :=
    rfl
  rw [heq]
  exact (measurable_const.add (measurable_fst.mul measurable_snd)).log

private lemma iIndepFun_prod_of_indepFun
    {Ω ι α β : Type*} [MeasurableSpace Ω] [Finite ι] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → α} {Y : ι → Ω → β}
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hX_ind : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P)
    (hY_ind : iIndepFun Y P) (hY_law : ∀ i, HasLaw (Y i) ν P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P) :
    iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P := by
  cases nonempty_fintype ι
  have hpair_aem : ∀ i : ι, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P :=
    fun i ↦ (hX_law i).aemeasurable.prodMk (hY_law i).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hpair_aem]
  have hX_all_aem : AEMeasurable (fun ω i ↦ X i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hX_law i).aemeasurable
  have hY_all_aem : AEMeasurable (fun ω i ↦ Y i ω) P :=
    AEMeasurable.of_eval fun i ↦ (hY_law i).aemeasurable
  have hpair_law : ∀ i : ι, HasLaw (fun ω ↦ (X i ω, Y i ω)) (μ.prod ν) P := by
    intro i
    have hind_i : IndepFun (X i) (Y i) P :=
      hXY.comp₀ hX_all_aem hY_all_aem
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply i).aemeasurable
    exact hind_i.hasLaw_prod (hX_law i) (hY_law i)
  have hrhs : Measure.pi (fun i : ι ↦ P.map (fun ω ↦ (X i ω, Y i ω))) =
      Measure.pi (fun _ : ι ↦ μ.prod ν) := by
    congr 1
    funext i
    exact (hpair_law i).map_eq
  rw [hrhs]
  let zip : (ι → α) × (ι → β) → (ι → α × β) := fun p i ↦ (p.1 i, p.2 i)
  have hzip_meas : Measurable zip :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  have hjoint := hXY.hasLaw_prod (hX_ind.hasLaw_pi hX_law) (hY_ind.hasLaw_pi hY_law)
  have hlhs : P.map (fun ω i ↦ (X i ω, Y i ω)) =
      ((Measure.pi fun _ : ι ↦ μ).prod (Measure.pi fun _ : ι ↦ ν)).map zip := by
    rw [← hjoint.map_eq,
      AEMeasurable.map_map_of_aemeasurable hzip_meas.aemeasurable hjoint.aemeasurable]
    rfl
  rw [hlhs]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hzip_meas (MeasurableSet.univ_pi hs),
    Measure.prod_apply ((MeasurableSet.univ_pi hs).preimage hzip_meas)]
  let f : ι → α → ℝ≥0∞ := fun i a ↦ ν (Prod.mk a ⁻¹' s i)
  have hf_meas : ∀ i : ι, Measurable (f i) :=
    fun i ↦ measurable_measure_prodMk_left (hs i)
  have hinner : ∀ x : ι → α,
      (Measure.pi fun _ : ι ↦ ν) (Prod.mk x ⁻¹' (zip ⁻¹' Set.univ.pi s)) =
        ∏ i : ι, f i (x i) := by
    intro x
    have hpre : Prod.mk x ⁻¹' (zip ⁻¹' Set.univ.pi s) =
        Set.univ.pi (fun i ↦ Prod.mk (x i) ⁻¹' s i) := by
      ext y; simp [zip]
    rw [hpre, Measure.pi_pi]
  simp_rw [hinner]
  have hind_pi : iIndepFun (fun i (x : ι → α) ↦ f i (x i)) (Measure.pi fun _ : ι ↦ μ) :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp f hf_meas
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : ι → α) ↦ f i (x i)) hind_pi fun i ↦ (hf_meas i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have heval := (measurePreserving_eval (fun _ : ι ↦ μ) i).hasLaw
  rw [heval.lintegral_comp (hf_meas i).aemeasurable, Measure.prod_apply (hs i)]

private lemma isIIDNonnegAssignment_specialWeight
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)}
    {γ h : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {μ : Measure ℝ}
    (hγ : ∀ n, IsIIDNonnegAssignment (P n) (γ n) μ)
    (hh : ∀ n, IsIIDNonnegAssignment (P n) (h n) (expMeasure 1))
    (hind : ∀ n, IndepFun
      (fun ω (ij : Fin n × Fin n) ↦ γ n ij.1 ij.2 ω)
      (fun ω (ij : Fin n × Fin n) ↦ h n ij.1 ij.2 ω) (P n)) :
    ∀ n, IsIIDNonnegAssignment (P n)
      (fun i j ω ↦ specialWeight (γ n i j ω) (h n i j ω))
      ((μ.prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ specialWeight p.1 p.2)) := by
  let ν : Measure ℝ := (μ.prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ specialWeight p.1 p.2)
  have := (hγ 0).isProbabilityMeasure_law
  have := (hh 0).isProbabilityMeasure_law
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply measurable_specialWeight_prod MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hpair_law : ∀ (n : ℕ) (i j : Fin n),
      HasLaw (fun ω ↦ (γ n i j ω, h n i j ω)) (μ.prod (expMeasure 1)) (P n) := by
    intro n i j
    have := (hγ n).isProbabilityMeasure_space
    have hγ_aem : AEMeasurable (fun ω (ij : Fin n × Fin n) ↦ γ n ij.1 ij.2 ω) (P n) :=
      AEMeasurable.of_eval fun ij ↦ ((hγ n).hasLaw ij.1 ij.2).aemeasurable
    have hh_aem : AEMeasurable (fun ω (ij : Fin n × Fin n) ↦ h n ij.1 ij.2 ω) (P n) :=
      AEMeasurable.of_eval fun ij ↦ ((hh n).hasLaw ij.1 ij.2).aemeasurable
    have hind_ij : IndepFun (γ n i j) (h n i j) (P n) :=
      (hind n).comp₀ hγ_aem hh_aem
        (measurable_pi_apply (i, j)).aemeasurable (measurable_pi_apply (i, j)).aemeasurable
    exact hind_ij.hasLaw_prod ((hγ n).hasLaw i j) ((hh n).hasLaw i j)
  have hW_law : ∀ (n : ℕ) (i j : Fin n),
      HasLaw (fun ω ↦ specialWeight (γ n i j ω) (h n i j ω)) ν (P n) :=
    fun n i j ↦ (hasLaw_map measurable_specialWeight_prod.aemeasurable).fun_comp (hpair_law n i j)
  have hν_nonneg : ν (Set.Iio 0) = 0 := by
    have hae : ∀ᵐ ω ∂P 1, 0 ≤ specialWeight (γ 1 0 0 ω) (h 1 0 0 ω) := by
      filter_upwards [(hγ 1).ae_nonneg 0 0, (hh 1).ae_nonneg 0 0] with ω hγω hhω
      exact specialWeight_nonneg hγω hhω
    rw [ae_iff] at hae
    have h0 : P 1 { ω | specialWeight (γ 1 0 0 ω) (h 1 0 0 ω) < 0 } = 0 := by
      simpa only [not_le] using hae
    exact ((hW_law 1 0 0).measure_eq measurableSet_Iio).symm.trans h0
  intro n
  have := (hγ n).isProbabilityMeasure_space
  refine ⟨inferInstance, hν_prob, hν_nonneg, ?_, hW_law n⟩
  have hpair_ind :
      iIndepFun (fun (ij : Fin n × Fin n) ω ↦ (γ n ij.1 ij.2 ω, h n ij.1 ij.2 ω)) (P n) :=
    iIndepFun_prod_of_indepFun (hγ n).iIndepFun (fun ij ↦ (hγ n).hasLaw ij.1 ij.2)
      (hh n).iIndepFun (fun ij ↦ (hh n).hasLaw ij.1 ij.2) (hind n)
  exact hpair_ind.comp (fun _ ↦ fun p : ℝ × ℝ ↦ specialWeight p.1 p.2)
    fun _ ↦ measurable_specialWeight_prod

private lemma measure_Ioi_zero_pos_of_isSlowlyVaryingAtZero_tailQuantile
    {μ : Measure ℝ} (hg : IsSlowlyVaryingAtZero (tailQuantile μ)) :
    0 < μ (Set.Ioi 0) := by
  by_contra h0
  simp only [not_lt, nonpos_iff_eq_zero] at h0
  have hzero : ∀ p : ℝ, 0 ≤ p → tailQuantile μ p = 0 := by
    intro p hp
    have hL : ∀ r : ℝ, laplaceInv μ (Real.exp r - 1) = 0 := by
      intro r
      rw [laplaceInv_def, Measure.restrict_eq_zero.mpr h0]
      simp
    rw [tailQuantile_def]
    have hset : { r : ℝ | 0 ≤ r ∧ laplaceInv μ (Real.exp r - 1) ≤ p } = Set.Ici 0 := by
      ext r
      simp [hL r, hp]
    rw [hset, csInf_Ici]
  obtain ⟨p, hp0, hqp⟩ := (eventually_mem_nhdsWithin.and hg.eventually_pos).exists
  have hp_pos : 0 < p := hp0
  linarith [hzero p hp_pos.le]

/-- **Theorem 1** (`main.tex:159-167`, `\label{e:g}`, `\label{e:main}`): for the special
random assignment process $w_{ij} = \log(1 + \gamma_{ij} h_{ij})$ with i.i.d.
$\gamma_{ij} \sim \mu$ supported on $[0, \infty)$ and independent i.i.d.
$h_{ij} \sim \mathrm{Exp}(1)$, if $g(p)$ solving $p = \Lambda(e^r - 1)$ is slowly varying at
$0^+$, then $\mathbb{E}[\mathcal{M}_R] \sim n \, g(1/n)$ as $n \to \infty$. -/
theorem special_assignment_main
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)}
    {γ h : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {μ : Measure ℝ}
    (hγ : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n) (γ n) μ)
    (hh : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n) (h n)
      (ProbabilityTheory.expMeasure 1))
    (hind : ∀ n, ProbabilityTheory.IndepFun
      (fun ω (ij : Fin n × Fin n) ↦ γ n ij.1 ij.2 ω)
      (fun ω (ij : Fin n × Fin n) ↦ h n ij.1 ij.2 ω) (P n))
    (hg : IsSlowlyVaryingAtZero (tailQuantile μ)) :
    (fun n : ℕ ↦ ∫ ω, maxAssignment
      (specialMatrix (fun i j ↦ γ n i j ω) (fun i j ↦ h n i j ω)) ∂(P n)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * tailQuantile μ ((n : ℝ)⁻¹)) := by
  have := (hγ 0).isProbabilityMeasure_law
  have := (hh 0).isProbabilityMeasure_law
  have hμ_nonneg : μ (Set.Iio 0) = 0 := (hγ 0).measure_Iio_zero
  let ν : Measure ℝ := (μ.prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ specialWeight p.1 p.2)
  have hW : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n)
      (fun i j ω ↦ specialWeight (γ n i j ω) (h n i j ω)) ν :=
    isIIDNonnegAssignment_specialWeight hγ hh hind
  have hμ_pos : 0 < μ (Set.Ioi 0) := measure_Ioi_zero_pos_of_isSlowlyVaryingAtZero_tailQuantile hg
  have hμ_real_pos : 0 < μ.real (Set.Ioi 0) := ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ _)
  have hq_eq_on : ∀ p ∈ Set.Ioo (0 : ℝ) (μ.real (Set.Ioi 0)),
      rvTailQuantile ν id p = tailQuantile μ p := by
    intro p hp
    have hmap_eq : rvTailQuantile ν id p =
        rvTailQuantile (μ.prod (expMeasure 1)) (fun x : ℝ × ℝ ↦ specialWeight x.1 x.2) p := by
      simp only [rvTailQuantile_def, ν, Measure.real]
      congr 1
      ext r
      change ((μ.prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ specialWeight p.1 p.2)
        (Set.Ici r)).toReal ≤ p ↔
        ((μ.prod (expMeasure 1)) { ω : ℝ × ℝ | r ≤ specialWeight ω.1 ω.2 }).toReal ≤ p
      rw [Measure.map_apply measurable_specialWeight_prod measurableSet_Ici]
      rfl
    rw [hmap_eq]
    exact rvTailQuantile_specialWeight_eq_tailQuantile measurePreserving_fst.hasLaw
      measurePreserving_snd.hasLaw (indepFun_prod measurable_id measurable_id)
      hμ_nonneg hp.1 hp.2
  have hev_nhds : (fun p : ℝ ↦ rvTailQuantile ν id p) =ᶠ[𝓝[>] (0 : ℝ)] tailQuantile μ := by
    filter_upwards [Ioo_mem_nhdsGT hμ_real_pos] with p hp
    exact hq_eq_on p hp
  have hg_ν : IsSlowlyVaryingAtZero (rvTailQuantile ν id) := hg.congr hev_nhds.symm
  have hasymp := general_iid_assignment_asymp hW hg_ν
  have hev_nat :
      (fun n : ℕ ↦ (n : ℝ) * rvTailQuantile ν id ((n : ℝ)⁻¹)) =ᶠ[atTop]
        (fun n : ℕ ↦ (n : ℝ) * tailQuantile μ ((n : ℝ)⁻¹)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
    filter_upwards [hinv.eventually (Ioo_mem_nhdsGT hμ_real_pos)] with n hn
    rw [hq_eq_on ((n : ℝ)⁻¹) hn]
  exact hasymp.congr_right hev_nat

/-- **Theorem 1** (`main.tex:159-167`, `\label{e:g}`, `\label{e:main}`), stated directly for any
non-negative function $g(p)$ solving $p = \Lambda(e^{g(p)} - 1)$ as $p \to 0^+$. -/
theorem special_assignment_main_of_sol
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)}
    {γ h : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {μ : Measure ℝ} {g : ℝ → ℝ}
    (hγ : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n) (γ n) μ)
    (hh : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n) (h n)
      (ProbabilityTheory.expMeasure 1))
    (hind : ∀ n, ProbabilityTheory.IndepFun
      (fun ω (ij : Fin n × Fin n) ↦ γ n ij.1 ij.2 ω)
      (fun ω (ij : Fin n × Fin n) ↦ h n ij.1 ij.2 ω) (P n))
    (hsol : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ g p ∧ laplaceInv μ (Real.exp (g p) - 1) = p)
    (hg : IsSlowlyVaryingAtZero g) :
    (fun n : ℕ ↦ ∫ ω, maxAssignment
      (specialMatrix (fun i j ↦ γ n i j ω) (fun i j ↦ h n i j ω)) ∂(P n)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * g ((n : ℝ)⁻¹)) := by
  have := (hγ 0).isProbabilityMeasure_law
  have hμ_pos : 0 < μ (Set.Ioi 0) := by
    by_contra h0
    simp only [not_lt, nonpos_iff_eq_zero] at h0
    obtain ⟨p, hp0, _, heq⟩ := (eventually_mem_nhdsWithin.and hsol).exists
    have hL0 : laplaceInv μ (Real.exp (g p) - 1) = 0 := by
      rw [laplaceInv_def, Measure.restrict_eq_zero.mpr h0]
      simp
    have hp_pos : 0 < p := hp0
    linarith
  have hev_eq : tailQuantile μ =ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [hsol] with p ⟨hg0, heq⟩
    exact tailQuantile_eq_of_laplaceInv_eq μ hμ_pos hg0 heq
  have hmain := special_assignment_main hγ hh hind (hg.congr hev_eq.symm)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  exact hmain.congr_right ((hinv.eventually hev_eq).mono fun n hn ↦ by dsimp only; rw [hn])

end Papers.arxiv_2205_01199
