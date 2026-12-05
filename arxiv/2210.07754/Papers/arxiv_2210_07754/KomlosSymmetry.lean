module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Count

/-!
# Komlós Approximate Marginal Symmetry (`arxiv-2210.07754`)

Formalization under standard Lean axioms of the Blinovsky / Bondaschi–Dalai / Komlós
approximate marginal symmetry theorem for finite sequences of $[q]$-valued
random variables (`komlos_approx_marginal_symmetry` and `approx_marginal_symmetry_fin`).

## Main declarations

- `komlos_approx_marginal_symmetry`: if all order-`L` marginals of `X : Fin M → Ω → Fin q`
  (`M ≥ 2 * L - 2`, `2 ≤ L`, `1 ≤ q`) are within `ε` of `Q` in `ℓ_∞`, then `Q` is invariant under
  every permutation `π : Equiv.Perm (Fin L)` up to
  `2 * L ^ 3 * √(2 * L / (M - (L - 2))) + 4 * L ^ 3 * √(q ^ (L - 2) * ε) + L ^ 2 * ε`.
- `approx_marginal_symmetry_fin`: finite-universe specialization for `Ω` with `[Fintype Ω]` and
  `[Nonempty Ω]`.

## Source correspondence

- `app-aux-lem.tex`:
  `komlos_approx_marginal_symmetry`, `approx_marginal_symmetry_fin`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2210_07754

section Komlos

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_fun s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) :
    ∫ ω, |f ω| ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
  let m : ℝ := ∫ ω, |f ω| ∂μ
  have hm0 : 0 ≤ m := integral_nonneg fun ω ↦ abs_nonneg (f ω)
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : Integrable (fun ω ↦ |f ω|) μ := hf.abs
  have h2 : Integrable (fun ω ↦ 2 * m * |f ω|) μ := h1.const_mul (2 * m)
  have h3 : Integrable (fun _ : Ω ↦ m ^ 2) μ := integrable_const (m ^ 2)
  have hf2_sub : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * m * |f ω|) μ := hf2.sub h2
  have hsq : 0 ≤ ∫ ω, ((f ω) ^ 2 - 2 * m * |f ω| + m ^ 2) ∂μ := by
    refine integral_nonneg fun ω ↦ ?_
    have hquad : (f ω) ^ 2 - 2 * m * |f ω| + m ^ 2 = (|f ω| - m) ^ 2 := by
      rw [← sq_abs (f ω)]; ring
    rw [hquad]
    exact sq_nonneg _
  rw [integral_add hf2_sub h3, integral_sub hf2 h2, integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hsq
  change 0 ≤ ∫ ω, (f ω) ^ 2 ∂μ - 2 * m * m + m ^ 2 at hsq
  linarith

private def komlosEmb {L M m₀ r s t : ℕ} (hL : 2 ≤ L) (hMm : (L - 2) + 2 * m₀ ≤ M)
    (hr : r ≤ L - 2) (hst : s < t) (ht : t < 2 * m₀) :
    Fin L ↪o Fin M :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ ⟨if j.1 < r then j.1
      else if j.1 = r then r + s
      else if j.1 = r + 1 then r + t
      else j.1 - 2 + 2 * m₀, by
        have hj := j.isLt
        split_ifs <;> omega⟩)
    (fun i j hij ↦ by
      have hi := i.isLt
      have hj := j.isLt
      have hij' : i.1 < j.1 := hij
      change (if i.1 < r then i.1 else if i.1 = r then r + s
        else if i.1 = r + 1 then r + t else i.1 - 2 + 2 * m₀) <
        (if j.1 < r then j.1 else if j.1 = r then r + s
          else if j.1 = r + 1 then r + t else j.1 - 2 + 2 * m₀)
      split_ifs <;> omega)

private lemma komlosEmb_apply {L M m₀ r s t : ℕ} (hL : 2 ≤ L) (hMm : (L - 2) + 2 * m₀ ≤ M)
    (hr : r ≤ L - 2) (hst : s < t) (ht : t < 2 * m₀) (j : Fin L) :
    komlosEmb hL hMm hr hst ht j =
      ⟨if j.1 < r then j.1
        else if j.1 = r then r + s
        else if j.1 = r + 1 then r + t
        else j.1 - 2 + 2 * m₀, by
          have hj := j.isLt
          split_ifs <;> omega⟩ := rfl

private def komlosOuterSet {Ω : Type*} {q L M m₀ r : ℕ} (hL : 2 ≤ L)
    (hMm : (L - 2) + 2 * m₀ ≤ M) (hr : r ≤ L - 2) (X : Fin M → Ω → Fin q)
    (c : Fin L → Fin q) : Set Ω :=
  {ω | ∀ j : Fin L, ∀ hj : j.1 < r ∨ r + 2 ≤ j.1,
    X ⟨if j.1 < r then j.1 else j.1 - 2 + 2 * m₀, by
      have hjL := j.isLt
      rcases hj with h | h <;> split_ifs <;> omega⟩ ω = c j}

private lemma measurableSet_komlosOuterSet {Ω : Type*} [MeasurableSpace Ω] {q L M m₀ r : ℕ}
    (hL : 2 ≤ L) (hMm : (L - 2) + 2 * m₀ ≤ M) (hr : r ≤ L - 2)
    {X : Fin M → Ω → Fin q} (hX : ∀ i, Measurable (X i)) (c : Fin L → Fin q) :
    MeasurableSet (komlosOuterSet hL hMm hr X c) := by
  have hA_eq : komlosOuterSet hL hMm hr X c =
      ⋂ j : Fin L, ⋂ hj : j.1 < r ∨ r + 2 ≤ j.1,
        X ⟨if j.1 < r then j.1 else j.1 - 2 + 2 * m₀, by
          have hjL := j.isLt
          rcases hj with h | h <;> split_ifs <;> omega⟩ ⁻¹' {c j} := by
    ext ω; simp [komlosOuterSet]
  rw [hA_eq]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦
    hX _ (measurableSet_singleton (c j))

private def komlosSlice {Ω : Type*} {q L M m₀ r : ℕ} (hL : 2 ≤ L)
    (hMm : (L - 2) + 2 * m₀ ≤ M) (hr : r ≤ L - 2) (hm₀ : 1 ≤ m₀)
    (X : Fin M → Ω → Fin q) (c : Fin L → Fin q) (d : Fin q) (s : ℕ) : Set Ω :=
  komlosOuterSet hL hMm hr X c ∩ {ω | X ⟨min (r + s) (M - 1), by omega⟩ ω = d}

private lemma measurableSet_komlosSlice {Ω : Type*} [MeasurableSpace Ω] {q L M m₀ r : ℕ}
    (hL : 2 ≤ L) (hMm : (L - 2) + 2 * m₀ ≤ M) (hr : r ≤ L - 2) (hm₀ : 1 ≤ m₀)
    {X : Fin M → Ω → Fin q} (hX : ∀ i, Measurable (X i)) (c : Fin L → Fin q) (d : Fin q)
    (s : ℕ) : MeasurableSet (komlosSlice hL hMm hr hm₀ X c d s) :=
  (measurableSet_komlosOuterSet hL hMm hr hX c).inter (hX _ (measurableSet_singleton d))

private lemma komlosSlice_inter_eq {Ω : Type*} {q L M m₀ r s t : ℕ} (hL : 2 ≤ L)
    (hMm : (L - 2) + 2 * m₀ ≤ M) (hr : r ≤ L - 2) (hm₀ : 1 ≤ m₀) (hst : s < t)
    (ht : t < 2 * m₀) (X : Fin M → Ω → Fin q) (c : Fin L → Fin q) (u v : Fin q) :
    komlosSlice hL hMm hr hm₀ X c u s ∩ komlosSlice hL hMm hr hm₀ X c v t =
      {ω | ∀ j : Fin L, X (komlosEmb hL hMm hr hst ht j) ω =
        Function.update (Function.update c ⟨r, by omega⟩ u) ⟨r + 1, by omega⟩ v j} := by
  ext ω
  have hrs : min (r + s) (M - 1) = r + s := min_eq_left (by omega)
  have hrt : min (r + t) (M - 1) = r + t := min_eq_left (by omega)
  simp only [komlosSlice, komlosOuterSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hA, hs⟩, ⟨_, ht'⟩⟩ j
    have hjL := j.isLt
    have hs' : X ⟨r + s, by omega⟩ ω = u := by
      simpa [Fin.ext_iff, hrs] using hs
    have ht'' : X ⟨r + t, by omega⟩ ω = v := by
      simpa [Fin.ext_iff, hrt] using ht'
    by_cases hj1 : j.1 < r
    · have hne1 : j ≠ ⟨r, by omega⟩ := by simp [Fin.ext_iff]; omega
      have hne2 : j ≠ ⟨r + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
      simpa [komlosEmb_apply, hj1, hne1, hne2] using hA j (Or.inl hj1)
    · by_cases hj2 : j.1 = r
      · have hj_eq : j = ⟨r, by omega⟩ := Fin.ext hj2
        have hne2 : j ≠ ⟨r + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
        rw [hj_eq, Function.update_of_ne (by simpa [← hj_eq] using hne2), Function.update_self]
        simpa [komlosEmb_apply, hj2] using hs'
      · by_cases hj3 : j.1 = r + 1
        · have hj_eq : j = ⟨r + 1, by omega⟩ := Fin.ext hj3
          have hn1 : ¬ (r + 1 < r) := by omega
          have hn2 : r + 1 ≠ r := by omega
          rw [hj_eq, Function.update_self]
          simpa [komlosEmb_apply, hn1, hn2] using ht''
        · have hge : r + 2 ≤ j.1 := by omega
          have hne1 : j ≠ ⟨r, by omega⟩ := by simp [Fin.ext_iff]; omega
          have hne2 : j ≠ ⟨r + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
          simpa [komlosEmb_apply, hj1, hj2, hj3, hne1, hne2] using hA j (Or.inr hge)
  · intro h
    have hA : ∀ j : Fin L, ∀ hj : j.1 < r ∨ r + 2 ≤ j.1,
        X ⟨if j.1 < r then j.1 else j.1 - 2 + 2 * m₀, by
          have hjL := j.isLt; rcases hj with h' | h' <;> split_ifs <;> omega⟩ ω = c j := by
      intro j hj
      have hjL := j.isLt
      have hne1 : j ≠ ⟨r, by omega⟩ := by simp [Fin.ext_iff]; omega
      have hne2 : j ≠ ⟨r + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
      rcases hj with hj | hj
      · simpa [komlosEmb_apply, hj, hne1, hne2] using h j
      · have hn1 : ¬ (j.1 < r) := by omega
        have hn2 : j.1 ≠ r := by omega
        have hn3 : j.1 ≠ r + 1 := by omega
        simpa [komlosEmb_apply, hn1, hn2, hn3, hne1, hne2] using h j
    have hs' : X ⟨min (r + s) (M - 1), by omega⟩ ω = u := by
      have hr0 : (⟨r, by omega⟩ : Fin L) ≠ ⟨r + 1, by omega⟩ := by simp [Fin.ext_iff]
      have h0 := h ⟨r, by omega⟩
      rw [Function.update_of_ne hr0, Function.update_self] at h0
      simpa [komlosEmb_apply, hrs] using h0
    have ht' : X ⟨min (r + t) (M - 1), by omega⟩ ω = v := by
      have hn1 : ¬ (r + 1 < r) := by omega
      have hn2 : r + 1 ≠ r := by omega
      have h0 := h ⟨r + 1, by omega⟩
      rw [Function.update_self] at h0
      simpa [komlosEmb_apply, hrt, hn1, hn2] using h0
    exact ⟨⟨hA, hs'⟩, ⟨hA, ht'⟩⟩

private lemma integral_komlosSlice_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q L M m₀ r s t : ℕ} (hL : 2 ≤ L)
    (hMm : (L - 2) + 2 * m₀ ≤ M) (hr : r ≤ L - 2) (hm₀ : 1 ≤ m₀) (hst : s < t)
    (ht : t < 2 * m₀) {X : Fin M → Ω → Fin q} (hX : ∀ i, Measurable (X i))
    (c : Fin L → Fin q) (u v : Fin q) :
    ∫ ω, (komlosSlice hL hMm hr hm₀ X c u s).indicator (1 : Ω → ℝ) ω *
        (komlosSlice hL hMm hr hm₀ X c v t).indicator (1 : Ω → ℝ) ω ∂μ =
      μ.real {ω | ∀ j : Fin L, X (komlosEmb hL hMm hr hst ht j) ω =
        Function.update (Function.update c ⟨r, by omega⟩ u) ⟨r + 1, by omega⟩ v j} := by
  have hm_set : MeasurableSet {ω | ∀ j : Fin L, X (komlosEmb hL hMm hr hst ht j) ω =
      Function.update (Function.update c ⟨r, by omega⟩ u) ⟨r + 1, by omega⟩ v j} := by
    have heq : {ω | ∀ j : Fin L, X (komlosEmb hL hMm hr hst ht j) ω =
        Function.update (Function.update c ⟨r, by omega⟩ u) ⟨r + 1, by omega⟩ v j} =
        ⋂ j : Fin L, X (komlosEmb hL hMm hr hst ht j) ⁻¹'
          {Function.update (Function.update c ⟨r, by omega⟩ u) ⟨r + 1, by omega⟩ v j} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ hX _ (measurableSet_singleton _)
  have hprod : (fun ω ↦ (komlosSlice hL hMm hr hm₀ X c u s).indicator (1 : Ω → ℝ) ω *
      (komlosSlice hL hMm hr hm₀ X c v t).indicator (1 : Ω → ℝ) ω) =
      {ω | ∀ j : Fin L, X (komlosEmb hL hMm hr hst ht j) ω =
        Function.update (Function.update c ⟨r, by omega⟩ u) ⟨r + 1, by omega⟩ v j}.indicator
        (1 : Ω → ℝ) := by
    ext ω
    rw [← Pi.mul_apply, ← Set.inter_indicator_one, komlosSlice_inter_eq]
  rw [hprod, integral_indicator_one hm_set]

private lemma komlos_integral_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q L M m₀ r : ℕ} (hL : 2 ≤ L) (hMm : (L - 2) + 2 * m₀ ≤ M)
    (hr : r ≤ L - 2) (hm₀ : 1 ≤ m₀) {X : Fin M → Ω → Fin q} (hX : ∀ i, Measurable (X i))
    (Q : (Fin L → Fin q) → ℝ) (hQ0 : ∀ a, 0 ≤ Q a) {ε : ℝ} (hε : 0 ≤ ε)
    (hmarg : ∀ (ι : Fin L ↪o Fin M) (a : Fin L → Fin q),
      |μ.real {ω | ∀ j : Fin L, X (ι j) ω = a j} - Q a| ≤ ε)
    (c : Fin L → Fin q) (d : Fin q) :
    let f : ℕ → Ω → ℝ := fun s ↦ (komlosSlice hL hMm hr hm₀ X c d s).indicator (1 : Ω → ℝ)
    ∫ ω, |∑ s ∈ Finset.range m₀, f s ω - ∑ s ∈ Finset.Ico m₀ (2 * m₀), f s ω| ∂μ ≤
      Real.sqrt (2 * (m₀ : ℝ) + 4 * (m₀ : ℝ) ^ 2 * ε) := by
  classical
  intro f
  let E := komlosSlice hL hMm hr hm₀ X c d
  have hE_meas : ∀ s, MeasurableSet (E s) := fun s ↦
    measurableSet_komlosSlice hL hMm hr hm₀ hX c d s
  have hf_int : ∀ s, Integrable (f s) μ := fun s ↦
    (integrable_const (1 : ℝ)).indicator (hE_meas s)
  have hff_int : ∀ s₁ s₂, Integrable (fun ω ↦ f s₁ ω * f s₂ ω) μ := fun s₁ s₂ ↦ by
    have hprod : (fun ω ↦ f s₁ ω * f s₂ ω) = (E s₁ ∩ E s₂).indicator (1 : Ω → ℝ) := by
      ext ω; rw [← Pi.mul_apply, ← Set.inter_indicator_one]
    rw [hprod]
    exact (integrable_const (1 : ℝ)).indicator ((hE_meas s₁).inter (hE_meas s₂))
  have hdiag_le : ∀ s, ∫ ω, f s ω * f s ω ∂μ ≤ 1 := fun s ↦ by
    have hle : (fun ω ↦ f s ω * f s ω) ≤ (fun _ ↦ (1 : ℝ)) := fun ω ↦ by
      dsimp only [f, E]
      by_cases hω : ω ∈ komlosSlice hL hMm hr hm₀ X c d s <;> simp [hω]
    have hint := integral_mono (hff_int s s) (integrable_const (1 : ℝ)) hle
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one] at hint
    exact hint
  let c' : Fin L → Fin q :=
    Function.update (Function.update c ⟨r, by omega⟩ d) ⟨r + 1, by omega⟩ d
  have hpair_eq : ∀ {s₁ s₂ : ℕ} (hs₁ : s₁ < 2 * m₀) (hs₂ : s₂ < 2 * m₀) (hne : s₁ ≠ s₂),
      ∫ ω, f s₁ ω * f s₂ ω ∂μ =
        μ.real {ω | ∀ j : Fin L,
          X (komlosEmb hL hMm hr (min_lt_max.mpr hne) (max_lt hs₁ hs₂) j) ω = c' j} := by
    intro s₁ s₂ hs₁ hs₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := integral_komlosSlice_mul (μ := μ) hL hMm hr hm₀ hlt hs₂ hX c d d
      simpa [f, c', min_eq_left hlt.le, max_eq_right hlt.le] using this
    · have := integral_komlosSlice_mul (μ := μ) hL hMm hr hm₀ hgt hs₁ hX c d d
      simpa [f, c', mul_comm, min_eq_right hgt.le, max_eq_left hgt.le] using this
  have hpair_le : ∀ {s₁ s₂ : ℕ}, s₁ < 2 * m₀ → s₂ < 2 * m₀ → s₁ ≠ s₂ →
      ∫ ω, f s₁ ω * f s₂ ω ∂μ ≤ Q c' + ε := fun hs₁ hs₂ hne ↦ by
    rw [hpair_eq hs₁ hs₂ hne]
    exact (abs_le.mp (hmarg _ c')).2 |> fun h ↦ by linarith
  have hpair_ge : ∀ {s₁ s₂ : ℕ}, s₁ < 2 * m₀ → s₂ < 2 * m₀ → s₁ ≠ s₂ →
      Q c' - ε ≤ ∫ ω, f s₁ ω * f s₂ ω ∂μ := fun hs₁ hs₂ hne ↦ by
    rw [hpair_eq hs₁ hs₂ hne]
    exact (abs_le.mp (hmarg _ c')).1 |> fun h ↦ by linarith
  let U₁ : Ω → ℝ := fun ω ↦ ∑ s ∈ Finset.range m₀, f s ω
  let U₂ : Ω → ℝ := fun ω ↦ ∑ s ∈ Finset.Ico m₀ (2 * m₀), f s ω
  have hU₁_int : Integrable U₁ μ := integrable_finset_sum_fun _ f fun s _ ↦ hf_int s
  have hU₂_int : Integrable U₂ μ := integrable_finset_sum_fun _ f fun s _ ↦ hf_int s
  have hU_sq_int : ∀ S₁ S₂ : Finset ℕ,
      Integrable (fun ω ↦ (∑ s ∈ S₁, f s ω) * (∑ t ∈ S₂, f t ω)) μ := fun S₁ S₂ ↦ by
    have heq : (fun ω ↦ (∑ s ∈ S₁, f s ω) * (∑ t ∈ S₂, f t ω)) =
        fun ω ↦ ∑ p ∈ S₁ ×ˢ S₂, f p.1 ω * f p.2 ω := by
      ext ω; rw [Finset.sum_mul, Finset.sum_product]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
    rw [heq]
    exact integrable_finset_sum_fun (S₁ ×ˢ S₂) (fun p ω ↦ f p.1 ω * f p.2 ω)
      fun p _ ↦ hff_int p.1 p.2
  have hU_sq_eq : ∀ S₁ S₂ : Finset ℕ,
      ∫ ω, (∑ s ∈ S₁, f s ω) * (∑ t ∈ S₂, f t ω) ∂μ =
        ∑ s ∈ S₁, ∑ t ∈ S₂, ∫ ω, f s ω * f t ω ∂μ := fun S₁ S₂ ↦ by
    have heq : (fun ω ↦ (∑ s ∈ S₁, f s ω) * (∑ t ∈ S₂, f t ω)) =
        fun ω ↦ ∑ p ∈ S₁ ×ˢ S₂, f p.1 ω * f p.2 ω := by
      ext ω; rw [Finset.sum_mul, Finset.sum_product]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
    rw [heq, integral_finset_sum_fun _ _ fun p _ ↦ hff_int p.1 p.2, Finset.sum_product]
  have hdiag_set_le : ∀ S : Finset ℕ, (∀ s ∈ S, s < 2 * m₀) →
      ∫ ω, (∑ s ∈ S, f s ω) * (∑ t ∈ S, f t ω) ∂μ ≤
        (S.card : ℝ) + (S.card : ℝ) * ((S.card : ℝ) - 1) * (Q c' + ε) := by
    intro S hS
    rw [hU_sq_eq S S]
    have hterm : ∀ s ∈ S,
        ∑ t ∈ S, ∫ ω, f s ω * f t ω ∂μ ≤ 1 + ((S.card : ℝ) - 1) * (Q c' + ε) := by
      intro s hs
      rw [← Finset.add_sum_erase S (fun t ↦ ∫ ω, f s ω * f t ω ∂μ) hs]
      have h1 : ∫ ω, f s ω * f s ω ∂μ ≤ 1 := hdiag_le s
      have h2 : ∑ t ∈ S.erase s, ∫ ω, f s ω * f t ω ∂μ ≤ ((S.card : ℝ) - 1) * (Q c' + ε) := by
        calc ∑ t ∈ S.erase s, ∫ ω, f s ω * f t ω ∂μ
          _ ≤ ∑ _ ∈ S.erase s, (Q c' + ε) := Finset.sum_le_sum fun t ht ↦
              hpair_le (hS s hs) (hS t (Finset.mem_of_mem_erase ht))
                (Finset.ne_of_mem_erase ht).symm
          _ = ((S.erase s).card : ℝ) * (Q c' + ε) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((S.card : ℝ) - 1) * (Q c' + ε) := by
              have hsc : 1 ≤ S.card := Finset.card_pos.mpr ⟨s, hs⟩
              rw [Finset.card_erase_of_mem hs, Nat.cast_sub hsc, Nat.cast_one]
      linarith
    calc ∑ s ∈ S, ∑ t ∈ S, ∫ ω, f s ω * f t ω ∂μ
      _ ≤ ∑ _ ∈ S, (1 + ((S.card : ℝ) - 1) * (Q c' + ε)) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (1 + ((S.card : ℝ) - 1) * (Q c' + ε)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (S.card : ℝ) + (S.card : ℝ) * ((S.card : ℝ) - 1) * (Q c' + ε) := by ring
  have h11 := hdiag_set_le (Finset.range m₀) fun s hs ↦ by
    rw [Finset.mem_range] at hs; omega
  rw [Finset.card_range] at h11
  have h22 := hdiag_set_le (Finset.Ico m₀ (2 * m₀)) fun s hs ↦ by
    rw [Finset.mem_Ico] at hs; omega
  rw [Nat.card_Ico, show 2 * m₀ - m₀ = m₀ by omega] at h22
  have h12 : (m₀ : ℝ) * (m₀ : ℝ) * (Q c' - ε) ≤ ∫ ω, U₁ ω * U₂ ω ∂μ := by
    dsimp only [U₁, U₂]
    rw [hU_sq_eq (Finset.range m₀) (Finset.Ico m₀ (2 * m₀))]
    calc (m₀ : ℝ) * (m₀ : ℝ) * (Q c' - ε)
      _ = ∑ _ ∈ Finset.range m₀, ∑ _ ∈ Finset.Ico m₀ (2 * m₀), (Q c' - ε) := by
          simp [Nat.card_Ico, show 2 * m₀ - m₀ = m₀ by omega]; ring
      _ ≤ ∑ s ∈ Finset.range m₀, ∑ t ∈ Finset.Ico m₀ (2 * m₀), ∫ ω, f s ω * f t ω ∂μ := by
          refine Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun t ht ↦ ?_
          rw [Finset.mem_range] at hs; rw [Finset.mem_Ico] at ht
          exact hpair_ge (by omega) ht.2 (by omega)
  have hexp : (fun ω ↦ (U₁ ω - U₂ ω) ^ 2) =
      fun ω ↦ U₁ ω * U₁ ω + U₂ ω * U₂ ω - 2 * (U₁ ω * U₂ ω) := by
    ext ω; ring
  have hU11_int : Integrable (fun ω ↦ U₁ ω * U₁ ω) μ := hU_sq_int _ _
  have hU22_int : Integrable (fun ω ↦ U₂ ω * U₂ ω) μ := hU_sq_int _ _
  have hU12_int : Integrable (fun ω ↦ 2 * (U₁ ω * U₂ ω)) μ := (hU_sq_int _ _).const_mul 2
  have hU_add_int : Integrable (fun ω ↦ U₁ ω * U₁ ω + U₂ ω * U₂ ω) μ := hU11_int.add hU22_int
  have hsq_int : Integrable (fun ω ↦ (U₁ ω - U₂ ω) ^ 2) μ := by
    rw [hexp]; exact hU_add_int.sub hU12_int
  have hsq_le : ∫ ω, (U₁ ω - U₂ ω) ^ 2 ∂μ ≤ 2 * (m₀ : ℝ) + 4 * (m₀ : ℝ) ^ 2 * ε := by
    rw [hexp, integral_sub hU_add_int hU12_int, integral_add hU11_int hU22_int, integral_const_mul]
    have hm0_nonneg : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
    nlinarith [hQ0 c']
  exact (integral_abs_le_sqrt_integral_sq (hU₁_int.sub hU₂_int) hsq_int).trans
    (Real.sqrt_le_sqrt hsq_le)

private lemma komlos_adj_swap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q L M : ℕ} (hL : 2 ≤ L) (hM : 2 * L - 2 ≤ M)
    {X : Fin M → Ω → Fin q} (hX : ∀ i, Measurable (X i))
    (Q : (Fin L → Fin q) → ℝ) (hQ0 : ∀ a, 0 ≤ Q a) {ε : ℝ} (hε : 0 ≤ ε)
    (hmarg : ∀ (ι : Fin L ↪o Fin M) (a : Fin L → Fin q),
      |μ.real {ω | ∀ j : Fin L, X (ι j) ω = a j} - Q a| ≤ ε)
    (k : Fin (L - 1)) (c : Fin L → Fin q) :
    let m₀ : ℕ := (M - (L - 2)) / 2
    let σ : Equiv.Perm (Fin L) := Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
    |Q c - Q (c ∘ σ)| ≤
      2 * Real.sqrt (2 / (m₀ : ℝ)) + 4 * Real.sqrt ε + 2 * ε := by
  classical
  intro m₀ σ
  let r : ℕ := k.1
  have hr : r ≤ L - 2 := by omega
  have hm₀_pos : 1 ≤ m₀ := by dsimp [m₀]; omega
  have hMm : (L - 2) + 2 * m₀ ≤ M := by dsimp [m₀]; omega
  have hm₀_real_pos : (0 : ℝ) < m₀ := by exact_mod_cast hm₀_pos
  let a : Fin q := c ⟨r, by omega⟩
  let b : Fin q := c ⟨r + 1, by omega⟩
  let f : Fin q → ℕ → Ω → ℝ := fun d s ↦
    (komlosSlice hL hMm hr hm₀_pos X c d s).indicator (1 : Ω → ℝ)
  have hf_meas : ∀ d s, MeasurableSet (komlosSlice hL hMm hr hm₀_pos X c d s) := fun d s ↦
    measurableSet_komlosSlice hL hMm hr hm₀_pos hX c d s
  have hf_int : ∀ d s, Integrable (f d s) μ := fun d s ↦
    (integrable_const (1 : ℝ)).indicator (hf_meas d s)
  have hf_nonneg : ∀ d s ω, 0 ≤ f d s ω := fun d s ω ↦ by
    dsimp only [f]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hf_le_one : ∀ d s ω, f d s ω ≤ 1 := fun d s ω ↦ by
    dsimp only [f]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hprod_int : ∀ d₁ d₂ s t, Integrable (fun ω ↦ f d₁ s ω * f d₂ t ω) μ := fun d₁ d₂ s t ↦ by
    have hprod : (fun ω ↦ f d₁ s ω * f d₂ t ω) =
        (komlosSlice hL hMm hr hm₀_pos X c d₁ s ∩
          komlosSlice hL hMm hr hm₀_pos X c d₂ t).indicator (1 : Ω → ℝ) := by
      ext ω; rw [← Pi.mul_apply, ← Set.inter_indicator_one]
    rw [hprod]
    exact (integrable_const (1 : ℝ)).indicator ((hf_meas d₁ s).inter (hf_meas d₂ t))
  let S₁ : Ω → ℝ := fun ω ↦ ∑ s ∈ Finset.range m₀, f a s ω
  let S₂ : Ω → ℝ := fun ω ↦ ∑ s ∈ Finset.Ico m₀ (2 * m₀), f a s ω
  let T₁ : Ω → ℝ := fun ω ↦ ∑ s ∈ Finset.range m₀, f b s ω
  let T₂ : Ω → ℝ := fun ω ↦ ∑ s ∈ Finset.Ico m₀ (2 * m₀), f b s ω
  have hS₁_int : Integrable S₁ μ := integrable_finset_sum_fun _ _ fun s _ ↦ hf_int a s
  have hS₂_int : Integrable S₂ μ := integrable_finset_sum_fun _ _ fun s _ ↦ hf_int a s
  have hT₁_int : Integrable T₁ μ := integrable_finset_sum_fun _ _ fun s _ ↦ hf_int b s
  have hT₂_int : Integrable T₂ μ := integrable_finset_sum_fun _ _ fun s _ ↦ hf_int b s
  have hST_int : Integrable (fun ω ↦ S₁ ω * T₂ ω) μ := by
    have heq : (fun ω ↦ S₁ ω * T₂ ω) =
        fun ω ↦ ∑ p ∈ Finset.range m₀ ×ˢ Finset.Ico m₀ (2 * m₀), f a p.1 ω * f b p.2 ω := by
      ext ω; simp only [S₁, T₂, Finset.sum_mul, Finset.sum_product]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
    rw [heq]
    exact integrable_finset_sum_fun _ _ fun p _ ↦ hprod_int a b p.1 p.2
  have hTS_int : Integrable (fun ω ↦ T₁ ω * S₂ ω) μ := by
    have heq : (fun ω ↦ T₁ ω * S₂ ω) =
        fun ω ↦ ∑ p ∈ Finset.range m₀ ×ˢ Finset.Ico m₀ (2 * m₀), f b p.1 ω * f a p.2 ω := by
      ext ω; simp only [T₁, S₂, Finset.sum_mul, Finset.sum_product]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
    rw [heq]
    exact integrable_finset_sum_fun _ _ fun p _ ↦ hprod_int b a p.1 p.2
  have hpair_cross : ∀ {s t : ℕ}, s < m₀ → m₀ ≤ t → t < 2 * m₀ →
      ∀ (u v : Fin q) (c₀ : Fin L → Fin q),
      Function.update (Function.update c ⟨r, by omega⟩ u) ⟨r + 1, by omega⟩ v = c₀ →
      |∫ ω, f u s ω * f v t ω ∂μ - Q c₀| ≤ ε := by
    intro s t hs ht1 ht2 u v c₀ hc₀
    have hst : s < t := by omega
    rw [show ∫ ω, f u s ω * f v t ω ∂μ =
        μ.real {ω | ∀ j : Fin L, X (komlosEmb hL hMm hr hst ht2 j) ω = c₀ j} from by
      simpa [f, hc₀] using integral_komlosSlice_mul hL hMm hr hm₀_pos hst ht2 hX c u v]
    exact hmarg _ c₀
  have hc_ab : Function.update (Function.update c ⟨r, by omega⟩ a) ⟨r + 1, by omega⟩ b = c := by
    ext j
    by_cases hj2 : j = ⟨r + 1, by omega⟩
    · rw [hj2, Function.update_self]
    · by_cases hj1 : j = ⟨r, by omega⟩
      · rw [Function.update_of_ne hj2, hj1, Function.update_self]
      · rw [Function.update_of_ne hj2, Function.update_of_ne hj1]
  have hc_ba :
      Function.update (Function.update c ⟨r, by omega⟩ b) ⟨r + 1, by omega⟩ a = c ∘ σ := by
    ext j
    dsimp only [Function.comp_apply, σ]
    rw [Equiv.swap_apply_def]
    by_cases hj1 : j = ⟨r, by omega⟩
    · have hj2 : j ≠ ⟨r + 1, by omega⟩ := by rw [hj1]; simp [Fin.ext_iff]
      rw [Function.update_of_ne hj2, hj1, Function.update_self]
      simp [r, b]
    · by_cases hj2 : j = ⟨r + 1, by omega⟩
      · rw [hj2, Function.update_self]
        have hj2' : (⟨r + 1, by omega⟩ : Fin L) ≠ ⟨k.1, by omega⟩ := by simp [Fin.ext_iff, r]
        simp [r, a, hj2']
      · rw [Function.update_of_ne hj2, Function.update_of_ne hj1]
        have h1' : j ≠ ⟨k.1, by omega⟩ := hj1
        have h2' : j ≠ ⟨k.1 + 1, by omega⟩ := hj2
        simp [h1', h2']
  have hint_ST : ∫ ω, S₁ ω * T₂ ω ∂μ =
      ∑ s ∈ Finset.range m₀, ∑ t ∈ Finset.Ico m₀ (2 * m₀), ∫ ω, f a s ω * f b t ω ∂μ := by
    have heq : (fun ω ↦ S₁ ω * T₂ ω) =
        fun ω ↦ ∑ p ∈ Finset.range m₀ ×ˢ Finset.Ico m₀ (2 * m₀), f a p.1 ω * f b p.2 ω := by
      ext ω; simp only [S₁, T₂, Finset.sum_mul, Finset.sum_product]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
    rw [heq, integral_finset_sum_fun _ _ fun p _ ↦ hprod_int a b p.1 p.2, Finset.sum_product]
  have hint_TS : ∫ ω, T₁ ω * S₂ ω ∂μ =
      ∑ s ∈ Finset.range m₀, ∑ t ∈ Finset.Ico m₀ (2 * m₀), ∫ ω, f b s ω * f a t ω ∂μ := by
    have heq : (fun ω ↦ T₁ ω * S₂ ω) =
        fun ω ↦ ∑ p ∈ Finset.range m₀ ×ˢ Finset.Ico m₀ (2 * m₀), f b p.1 ω * f a p.2 ω := by
      ext ω; simp only [T₁, S₂, Finset.sum_mul, Finset.sum_product]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
    rw [heq, integral_finset_sum_fun _ _ fun p _ ↦ hprod_int b a p.1 p.2, Finset.sum_product]
  have hdiff_approx :
      |(m₀ : ℝ) ^ 2 * (Q c - Q (c ∘ σ)) - ∫ ω, (S₁ ω * T₂ ω - T₁ ω * S₂ ω) ∂μ| ≤
        2 * (m₀ : ℝ) ^ 2 * ε := by
    rw [integral_sub hST_int hTS_int, hint_ST, hint_TS]
    have hm_sum : (m₀ : ℝ) ^ 2 * (Q c - Q (c ∘ σ)) =
        ∑ _ ∈ Finset.range m₀, ∑ _ ∈ Finset.Ico m₀ (2 * m₀), (Q c - Q (c ∘ σ)) := by
      simp [Nat.card_Ico, show 2 * m₀ - m₀ = m₀ by omega]; ring
    rw [hm_sum, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s ∈ Finset.range m₀,
          |∑ t ∈ Finset.Ico m₀ (2 * m₀),
            (Q c - Q (c ∘ σ) - (∫ ω, f a s ω * f b t ω ∂μ - ∫ ω, f b s ω * f a t ω ∂μ))|
      _ ≤ ∑ s ∈ Finset.range m₀, ∑ t ∈ Finset.Ico m₀ (2 * m₀),
          |Q c - Q (c ∘ σ) - (∫ ω, f a s ω * f b t ω ∂μ - ∫ ω, f b s ω * f a t ω ∂μ)| :=
          Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range m₀, ∑ _ ∈ Finset.Ico m₀ (2 * m₀), (2 * ε) := by
          refine Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun t ht ↦ ?_
          rw [Finset.mem_range] at hs; rw [Finset.mem_Ico] at ht
          have h1 := hpair_cross hs ht.1 ht.2 a b c hc_ab
          have h2 := hpair_cross hs ht.1 ht.2 b a (c ∘ σ) hc_ba
          calc |Q c - Q (c ∘ σ) - (∫ ω, f a s ω * f b t ω ∂μ - ∫ ω, f b s ω * f a t ω ∂μ)|
            _ = |(Q c - ∫ ω, f a s ω * f b t ω ∂μ) +
                  (∫ ω, f b s ω * f a t ω ∂μ - Q (c ∘ σ))| := by ring_nf
            _ ≤ |Q c - ∫ ω, f a s ω * f b t ω ∂μ| +
                  |∫ ω, f b s ω * f a t ω ∂μ - Q (c ∘ σ)| := abs_add_le _ _
            _ = |∫ ω, f a s ω * f b t ω ∂μ - Q c| +
                  |∫ ω, f b s ω * f a t ω ∂μ - Q (c ∘ σ)| := by rw [abs_sub_comm]
            _ ≤ ε + ε := add_le_add h1 h2
            _ = 2 * ε := by ring
      _ = 2 * (m₀ : ℝ) ^ 2 * ε := by
          simp [Nat.card_Ico, show 2 * m₀ - m₀ = m₀ by omega, sq]; ring
  have hS₂_bnd : ∀ ω, 0 ≤ S₂ ω ∧ S₂ ω ≤ (m₀ : ℝ) := fun ω ↦ ⟨
    Finset.sum_nonneg fun s _ ↦ hf_nonneg a s ω,
    (Finset.sum_le_sum fun s _ ↦ hf_le_one a s ω).trans (by
      simp [Nat.card_Ico, show 2 * m₀ - m₀ = m₀ by omega])⟩
  have hT₂_bnd : ∀ ω, 0 ≤ T₂ ω ∧ T₂ ω ≤ (m₀ : ℝ) := fun ω ↦ ⟨
    Finset.sum_nonneg fun s _ ↦ hf_nonneg b s ω,
    (Finset.sum_le_sum fun s _ ↦ hf_le_one b s ω).trans (by
      simp [Nat.card_Ico, show 2 * m₀ - m₀ = m₀ by omega])⟩
  have hpt_bnd : ∀ ω, |S₁ ω * T₂ ω - T₁ ω * S₂ ω| ≤
      (m₀ : ℝ) * |S₁ ω - S₂ ω| + (m₀ : ℝ) * |T₁ ω - T₂ ω| := fun ω ↦ by
    have hdecomp : S₁ ω * T₂ ω - T₁ ω * S₂ ω =
        (S₁ ω - S₂ ω) * T₂ ω + (T₂ ω - T₁ ω) * S₂ ω := by ring
    rw [hdecomp]
    have hT₂_abs : |T₂ ω| ≤ m₀ := abs_le.mpr ⟨by linarith [(hT₂_bnd ω).1], (hT₂_bnd ω).2⟩
    have hS₂_abs : |S₂ ω| ≤ m₀ := abs_le.mpr ⟨by linarith [(hS₂_bnd ω).1], (hS₂_bnd ω).2⟩
    calc |(S₁ ω - S₂ ω) * T₂ ω + (T₂ ω - T₁ ω) * S₂ ω|
      _ ≤ |(S₁ ω - S₂ ω) * T₂ ω| + |(T₂ ω - T₁ ω) * S₂ ω| := abs_add_le _ _
      _ = |S₁ ω - S₂ ω| * |T₂ ω| + |T₁ ω - T₂ ω| * |S₂ ω| := by
          rw [abs_mul, abs_mul, abs_sub_comm (T₂ ω) (T₁ ω)]
      _ ≤ |S₁ ω - S₂ ω| * (m₀ : ℝ) + |T₁ ω - T₂ ω| * (m₀ : ℝ) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hT₂_abs (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hS₂_abs (abs_nonneg _))
      _ = (m₀ : ℝ) * |S₁ ω - S₂ ω| + (m₀ : ℝ) * |T₁ ω - T₂ ω| := by ring
  have hS_int_abs : Integrable (fun ω ↦ (m₀ : ℝ) * |S₁ ω - S₂ ω|) μ :=
    (hS₁_int.sub hS₂_int).abs.const_mul _
  have hT_int_abs : Integrable (fun ω ↦ (m₀ : ℝ) * |T₁ ω - T₂ ω|) μ :=
    (hT₁_int.sub hT₂_int).abs.const_mul _
  have hint_bnd : |∫ ω, (S₁ ω * T₂ ω - T₁ ω * S₂ ω) ∂μ| ≤
      (m₀ : ℝ) * (∫ ω, |S₁ ω - S₂ ω| ∂μ) + (m₀ : ℝ) * (∫ ω, |T₁ ω - T₂ ω| ∂μ) := by
    calc |∫ ω, (S₁ ω * T₂ ω - T₁ ω * S₂ ω) ∂μ|
      _ ≤ ∫ ω, |S₁ ω * T₂ ω - T₁ ω * S₂ ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ((m₀ : ℝ) * |S₁ ω - S₂ ω| + (m₀ : ℝ) * |T₁ ω - T₂ ω|) ∂μ :=
          integral_mono (hST_int.sub hTS_int).abs (hS_int_abs.add hT_int_abs) hpt_bnd
      _ = (m₀ : ℝ) * (∫ ω, |S₁ ω - S₂ ω| ∂μ) + (m₀ : ℝ) * (∫ ω, |T₁ ω - T₂ ω| ∂μ) := by
          rw [integral_add hS_int_abs hT_int_abs, integral_const_mul, integral_const_mul]
  have hS_abs := komlos_integral_abs_sub_le hL hMm hr hm₀_pos hX Q hQ0 hε hmarg c a
  have hT_abs := komlos_integral_abs_sub_le hL hMm hr hm₀_pos hX Q hQ0 hε hmarg c b
  have hsqrt_split :
      Real.sqrt (2 * (m₀ : ℝ) + 4 * (m₀ : ℝ) ^ 2 * ε) ≤
        Real.sqrt (2 * (m₀ : ℝ)) + 2 * (m₀ : ℝ) * Real.sqrt ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq1 : (Real.sqrt (2 * (m₀ : ℝ))) ^ 2 = 2 * (m₀ : ℝ) := Real.sq_sqrt (by positivity)
    have hsq2 : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε
    have hprod : 0 ≤ 4 * (m₀ : ℝ) * Real.sqrt (2 * (m₀ : ℝ)) * Real.sqrt ε := by positivity
    nlinarith
  have hsqrt_mul : (m₀ : ℝ) * Real.sqrt (2 * (m₀ : ℝ)) =
      (m₀ : ℝ) ^ 2 * Real.sqrt (2 / (m₀ : ℝ)) := by
    have heq : 2 * (m₀ : ℝ) = (2 / (m₀ : ℝ)) * (m₀ : ℝ) ^ 2 := by
      field_simp [hm₀_real_pos.ne']
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq hm₀_real_pos.le]
    ring
  have htot : (m₀ : ℝ) ^ 2 * |Q c - Q (c ∘ σ)| ≤
      (m₀ : ℝ) ^ 2 * (2 * Real.sqrt (2 / (m₀ : ℝ)) + 4 * Real.sqrt ε + 2 * ε) := by
    calc (m₀ : ℝ) ^ 2 * |Q c - Q (c ∘ σ)|
      _ = |(m₀ : ℝ) ^ 2 * (Q c - Q (c ∘ σ))| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (m₀ : ℝ))]
      _ = |((m₀ : ℝ) ^ 2 * (Q c - Q (c ∘ σ)) - ∫ ω, (S₁ ω * T₂ ω - T₁ ω * S₂ ω) ∂μ) +
            ∫ ω, (S₁ ω * T₂ ω - T₁ ω * S₂ ω) ∂μ| := by
          rw [sub_add_cancel]
      _ ≤ |(m₀ : ℝ) ^ 2 * (Q c - Q (c ∘ σ)) - ∫ ω, (S₁ ω * T₂ ω - T₁ ω * S₂ ω) ∂μ| +
            |∫ ω, (S₁ ω * T₂ ω - T₁ ω * S₂ ω) ∂μ| := abs_add_le _ _
      _ ≤ 2 * (m₀ : ℝ) ^ 2 * ε +
            ((m₀ : ℝ) * (∫ ω, |S₁ ω - S₂ ω| ∂μ) + (m₀ : ℝ) * (∫ ω, |T₁ ω - T₂ ω| ∂μ)) :=
          add_le_add hdiff_approx hint_bnd
      _ ≤ 2 * (m₀ : ℝ) ^ 2 * ε +
            2 * (m₀ : ℝ) * (Real.sqrt (2 * (m₀ : ℝ)) + 2 * (m₀ : ℝ) * Real.sqrt ε) := by
          have h1 := mul_le_mul_of_nonneg_left (hS_abs.trans hsqrt_split) hm₀_real_pos.le
          have h2 := mul_le_mul_of_nonneg_left (hT_abs.trans hsqrt_split) hm₀_real_pos.le
          linarith
      _ = (m₀ : ℝ) ^ 2 * (2 * Real.sqrt (2 / (m₀ : ℝ)) + 4 * Real.sqrt ε + 2 * ε) := by
          linarith [hsqrt_mul]
  exact le_of_mul_le_mul_left htot (pow_pos hm₀_real_pos 2)

private def invSet {L : ℕ} (π : Equiv.Perm (Fin L)) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ π p.2 < π p.1

private lemma two_mul_invCard_le {L : ℕ} (π : Equiv.Perm (Fin L)) :
    2 * (invSet π).card ≤ L * (L - 1) := by
  let S := invSet π
  have hS_sub : S ⊆ (Finset.univ : Finset (Fin L)).offDiag := fun p hp ↦ by
    simp only [S, invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hp.1.ne⟩
  have hS_swap_sub : S.image Prod.swap ⊆ (Finset.univ : Finset (Fin L)).offDiag := fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    simp only [S, invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hp.1.ne'⟩
  have hdisj : Disjoint S (S.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp2
    simp only [S, invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hq
    have h1 : p.1 = q.2 := congrArg Prod.fst hqp.symm
    have h2 : p.2 = q.1 := congrArg Prod.snd hqp.symm
    omega
  have hcard_swap : (S.image Prod.swap).card = S.card :=
    Finset.card_image_of_injective S Prod.swap_injective
  have hunion : (S ∪ S.image Prod.swap).card ≤ (Finset.univ : Finset (Fin L)).offDiag.card :=
    Finset.card_le_card (Finset.union_subset hS_sub hS_swap_sub)
  rw [Finset.card_union_of_disjoint hdisj, hcard_swap, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin] at hunion
  have hmul : L * L - L = L * (L - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  change 2 * S.card ≤ L * (L - 1)
  rw [← hmul]
  omega

private lemma eq_one_of_invCard_eq_zero {L : ℕ} (π : Equiv.Perm (Fin L))
    (h : (invSet π).card = 0) : π = 1 := by
  have h_empty : invSet π = ∅ := Finset.card_eq_zero.mp h
  have hstrict : StrictMono π := fun i j hij ↦ by
    have hnot : (i, j) ∉ invSet π := by rw [h_empty]; simp
    simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
    exact lt_of_le_of_ne (hnot hij) (π.injective.ne hij.ne)
  have hle : ∀ i : Fin L, i.1 ≤ (π i).1 := fun i ↦ hstrict.id_le i
  have hsum : ∑ i : Fin L, (π i).1 = ∑ i : Fin L, i.1 := Equiv.sum_comp π (fun i : Fin L ↦ i.1)
  have heq : ∀ i ∈ (Finset.univ : Finset (Fin L)), i.1 = (π i).1 :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum.symm
  ext i
  exact (heq i (Finset.mem_univ i)).symm

private lemma exists_adj_inv_of_invCard_pos {L : ℕ} (hL : 2 ≤ L) (π : Equiv.Perm (Fin L))
    (h : 0 < (invSet π).card) :
    ∃ k : Fin (L - 1), π ⟨k.1 + 1, by omega⟩ < π ⟨k.1, by omega⟩ := by
  by_contra! hall
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  have hmono : Monotone π := (Fin.monotone_iff_le_succ (f := π)).mpr fun k ↦ hall ⟨k.1, by omega⟩
  obtain ⟨p, hp⟩ := Finset.card_pos.mp h
  simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact not_lt_of_ge (hmono hp.1.le) hp.2

private lemma mem_invSet {L : ℕ} (π : Equiv.Perm (Fin L)) (p : Fin L × Fin L) :
    p ∈ invSet π ↔ p.1 < p.2 ∧ π p.2 < π p.1 := by
  simp [invSet]

private lemma invCard_mul_swap {L : ℕ} (hL : 2 ≤ L) (π : Equiv.Perm (Fin L))
    {k : Fin (L - 1)} (hk : π ⟨k.1 + 1, by omega⟩ < π ⟨k.1, by omega⟩) :
    (invSet (π * Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩)).card + 1 =
      (invSet π).card := by
  let i₀ : Fin L := ⟨k.1, by omega⟩
  let j₀ : Fin L := ⟨k.1 + 1, by omega⟩
  let σ : Equiv.Perm (Fin L) := Equiv.swap i₀ j₀
  let f : Fin L × Fin L → Fin L × Fin L := fun p ↦ (σ p.1, σ p.2)
  have hf_inj : Function.Injective f := σ.injective.prodMap σ.injective
  have hswap_lt : ∀ {a b : Fin L}, a < b → ¬ (a = i₀ ∧ b = j₀) → σ a < σ b := by
    intro a b hab hne
    have hij : i₀.1 + 1 = j₀.1 := by simp [i₀, j₀]
    change (σ a).1 < (σ b).1
    have hab' : a.1 < b.1 := hab
    dsimp only [σ]
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs with ha1 ha2 hb1 hb2 <;> simp only [Fin.ext_iff, i₀, j₀] at * <;> omega
  have heq : invSet (π * σ) = ((invSet π).erase (i₀, j₀)).image f := by
    ext q
    rw [Finset.mem_image]
    simp only [mem_invSet, Finset.mem_erase, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨hq1, hq2⟩
      have hne_q : q ≠ (i₀, j₀) := by
        rintro rfl
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hq2
        exact (lt_asymm hk hq2).elim
      have hne_q' : ¬ (q.1 = i₀ ∧ q.2 = j₀) := fun ⟨h1, h2⟩ ↦ hne_q (Prod.ext h1 h2)
      refine ⟨(σ q.1, σ q.2), ⟨?_, hswap_lt hq1 hne_q', ?_⟩, ?_⟩
      · intro hpeq
        have h1 : σ q.1 = i₀ := congrArg Prod.fst hpeq
        have h2 : σ q.2 = j₀ := congrArg Prod.snd hpeq
        have hq1' : q.1 = j₀ := by simpa [σ] using congrArg σ h1
        have hq2' : q.2 = i₀ := by simpa [σ] using congrArg σ h2
        rw [hq1', hq2'] at hq1
        exact (lt_asymm (by change k.1 < k.1 + 1; omega : i₀ < j₀) hq1).elim
      · simpa [σ] using hq2
      · simp [f, σ]
    · rintro ⟨p, ⟨hpne, hp1, hp2⟩, hp_eq⟩
      subst hp_eq
      have hpne' : ¬ (p.1 = i₀ ∧ p.2 = j₀) := fun ⟨h1, h2⟩ ↦ hpne (Prod.ext h1 h2)
      exact ⟨hswap_lt hp1 hpne', by simpa [f, σ] using hp2⟩
  have hmem : (i₀, j₀) ∈ invSet π := by
    rw [mem_invSet]
    exact ⟨by change k.1 < k.1 + 1; omega, hk⟩
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_erase_of_mem hmem]
  have hpos : 1 ≤ (invSet π).card := Finset.card_pos.mpr ⟨(i₀, j₀), hmem⟩
  omega

/-- **Komlós approximate marginal symmetry theorem**:
if a finite sequence `X : Fin M → Ω → Fin q` (`M ≥ 2 * L - 2`, `2 ≤ L`, `1 ≤ q`) has every
`L`-tuple ordered marginal `μ.real {ω | ∀ j, X (ι j) ω = a j}` within `ε` of a fixed function
`Q : (Fin L → Fin q) → ℝ` with `0 ≤ Q`, then `Q` is approximately invariant under every
permutation `π : Equiv.Perm (Fin L)` with explicit error
`2 * L ^ 3 * √(2 * L / (M - (L - 2))) + 4 * L ^ 3 * √(q ^ (L - 2) * ε) + L ^ 2 * ε`. -/
theorem komlos_approx_marginal_symmetry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q L M : ℕ} (hq : 1 ≤ q) (hL : 2 ≤ L) (hM : 2 * L - 2 ≤ M)
    {X : Fin M → Ω → Fin q} (hX : ∀ i, Measurable (X i))
    (Q : (Fin L → Fin q) → ℝ) (hQ0 : ∀ a, 0 ≤ Q a)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hmarg : ∀ (ι : Fin L ↪o Fin M) (a : Fin L → Fin q),
      |μ.real {ω | ∀ j : Fin L, X (ι j) ω = a j} - Q a| ≤ ε)
    (π : Equiv.Perm (Fin L)) (c : Fin L → Fin q) :
    |Q c - Q (c ∘ π)| ≤
      2 * (L : ℝ) ^ 3 * Real.sqrt (2 * L / ((M - (L - 2) : ℕ) : ℝ)) +
        4 * (L : ℝ) ^ 3 * Real.sqrt ((q : ℝ) ^ (L - 2) * ε) + (L : ℝ) ^ 2 * ε := by
  let m₀ : ℕ := (M - (L - 2)) / 2
  let Δ : ℝ := 2 * Real.sqrt (2 / (m₀ : ℝ)) + 4 * Real.sqrt ε + 2 * ε
  have hperm_ind : ∀ (n : ℕ) (π' : Equiv.Perm (Fin L)), (invSet π').card = n →
      |Q c - Q (c ∘ π')| ≤ (n : ℝ) * Δ := by
    intro n
    induction n with
    | zero =>
      intro π' h0
      rw [eq_one_of_invCard_eq_zero π' h0]
      simp
    | succ n ih =>
      intro π' hn
      obtain ⟨k, hk⟩ := exists_adj_inv_of_invCard_pos hL π' (by omega)
      let σ : Equiv.Perm (Fin L) := Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
      let π'' : Equiv.Perm (Fin L) := π' * σ
      have hn'' : (invSet π'').card = n := by
        have hstep : (invSet (π' * σ)).card + 1 = (invSet π').card := invCard_mul_swap hL π' hk
        change (invSet (π' * σ)).card = n
        omega
      have h1 := ih π'' hn''
      have h2 := komlos_adj_swap hL hM hX Q hQ0 hε hmarg k (c ∘ π'')
      dsimp only at h2
      have hcomp : (c ∘ π'') ∘ σ = c ∘ π' := by
        ext j; simp [π'', σ, Function.comp_apply]
      rw [hcomp] at h2
      calc |Q c - Q (c ∘ π')|
        _ ≤ |Q c - Q (c ∘ π'')| + |Q (c ∘ π'') - Q (c ∘ π')| := abs_sub_le _ _ _
        _ ≤ (n : ℝ) * Δ + Δ := add_le_add h1 h2
        _ = ((n + 1 : ℕ) : ℝ) * Δ := by push_cast; ring
  have hinv_le : ((invSet π).card : ℝ) ≤ (L : ℝ) * ((L : ℝ) - 1) / 2 := by
    have hnat : (2 * (invSet π).card : ℝ) ≤ ((L * (L - 1) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_invCard_le π
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at hnat
    linarith
  have hm₀_pos : 1 ≤ m₀ := by dsimp [m₀]; omega
  have hm₀_real_pos : (0 : ℝ) < m₀ := by exact_mod_cast hm₀_pos
  have hM'_pos : (0 : ℝ) < ((M - (L - 2) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < M - (L - 2))
  have hm₀_ge : ((M - (L - 2) : ℕ) : ℝ) ≤ 3 * (m₀ : ℝ) := by
    exact_mod_cast (by dsimp [m₀]; omega : M - (L - 2) ≤ 3 * m₀)
  have hsqrt_m₀ : Real.sqrt (2 / (m₀ : ℝ)) ≤
      2 * Real.sqrt (2 * (L : ℝ) / ((M - (L - 2) : ℕ) : ℝ)) := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hratio : 2 / (m₀ : ℝ) ≤ 4 * (2 * (L : ℝ) / ((M - (L - 2) : ℕ) : ℝ)) := by
      calc 2 / (m₀ : ℝ)
        _ ≤ 6 / ((M - (L - 2) : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ hm₀_real_pos hM'_pos]; linarith
        _ ≤ 8 * (L : ℝ) / ((M - (L - 2) : ℕ) : ℝ) := by
            refine div_le_div_of_nonneg_right (by linarith) hM'_pos.le
        _ = 4 * (2 * (L : ℝ) / ((M - (L - 2) : ℕ) : ℝ)) := by ring
    calc Real.sqrt (2 / (m₀ : ℝ))
      _ ≤ Real.sqrt (2 ^ 2 * (2 * (L : ℝ) / ((M - (L - 2) : ℕ) : ℝ))) := by
          refine Real.sqrt_le_sqrt ?_; linarith
      _ = 2 * Real.sqrt (2 * (L : ℝ) / ((M - (L - 2) : ℕ) : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqrt_eps : Real.sqrt ε ≤ Real.sqrt ((q : ℝ) ^ (L - 2) * ε) := by
    refine Real.sqrt_le_sqrt ?_
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqpow : 1 ≤ (q : ℝ) ^ (L - 2) := one_le_pow₀ hq1
    nlinarith
  have hL_real : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL_sq : (L : ℝ) * ((L : ℝ) - 1) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hL_cube : (L : ℝ) * ((L : ℝ) - 1) ≤ (L : ℝ) ^ 3 := by nlinarith
  have hΔ_nonneg : 0 ≤ Δ := by positivity
  calc |Q c - Q (c ∘ π)|
    _ ≤ ((invSet π).card : ℝ) * Δ := hperm_ind (invSet π).card π rfl
    _ ≤ ((L : ℝ) * ((L : ℝ) - 1) / 2) * Δ :=
        mul_le_mul_of_nonneg_right hinv_le hΔ_nonneg
    _ = (L : ℝ) * ((L : ℝ) - 1) * Real.sqrt (2 / (m₀ : ℝ)) +
          2 * ((L : ℝ) * ((L : ℝ) - 1)) * Real.sqrt ε + (L : ℝ) * ((L : ℝ) - 1) * ε := by
        dsimp only [Δ]; ring
    _ ≤ (L : ℝ) ^ 3 * (2 * Real.sqrt (2 * (L : ℝ) / ((M - (L - 2) : ℕ) : ℝ))) +
          4 * (L : ℝ) ^ 3 * Real.sqrt ((q : ℝ) ^ (L - 2) * ε) + (L : ℝ) ^ 2 * ε := by
        have hterm1 : (L : ℝ) * ((L : ℝ) - 1) * Real.sqrt (2 / (m₀ : ℝ)) ≤
            (L : ℝ) ^ 3 * (2 * Real.sqrt (2 * (L : ℝ) / ((M - (L - 2) : ℕ) : ℝ))) :=
          mul_le_mul hL_cube hsqrt_m₀ (Real.sqrt_nonneg _) (by positivity)
        have hterm2 : 2 * ((L : ℝ) * ((L : ℝ) - 1)) * Real.sqrt ε ≤
            4 * (L : ℝ) ^ 3 * Real.sqrt ((q : ℝ) ^ (L - 2) * ε) :=
          mul_le_mul (by linarith) hsqrt_eps (Real.sqrt_nonneg _) (by positivity)
        have hterm3 : (L : ℝ) * ((L : ℝ) - 1) * ε ≤ (L : ℝ) ^ 2 * ε :=
          mul_le_mul_of_nonneg_right hL_sq hε
        linarith
    _ = 2 * (L : ℝ) ^ 3 * Real.sqrt (2 * L / ((M - (L - 2) : ℕ) : ℝ)) +
          4 * (L : ℝ) ^ 3 * Real.sqrt ((q : ℝ) ^ (L - 2) * ε) + (L : ℝ) ^ 2 * ε := by
        ring

/-- **Finite-universe specialization of Komlós's approximate marginal symmetry theorem**: for
any finite nonempty sample space `Ω` (in particular `Ω = Fin n`
for `1 ≤ n`), if every ordered `L`-subtuple of `X : Fin M → Ω → Fin q` has empirical joint
distribution within `ε` of `Q` in `ℓ_∞`, then `Q` satisfies the same approximate symmetry
bound. -/
theorem approx_marginal_symmetry_fin {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q L M : ℕ} (hq : 1 ≤ q) (hL : 2 ≤ L) (hM : 2 * L - 2 ≤ M)
    (X : Fin M → Ω → Fin q) (Q : (Fin L → Fin q) → ℝ) (hQ0 : ∀ a, 0 ≤ Q a)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hmarg : ∀ (ι : Fin L ↪o Fin M) (a : Fin L → Fin q),
      |((Finset.univ.filter fun ω : Ω ↦ ∀ j : Fin L, X (ι j) ω = a j).card : ℝ) /
        (Fintype.card Ω : ℝ) - Q a| ≤ ε)
    (π : Equiv.Perm (Fin L)) (c : Fin L → Fin q) :
    |Q c - Q (c ∘ π)| ≤
      2 * (L : ℝ) ^ 3 * Real.sqrt (2 * L / ((M - (L - 2) : ℕ) : ℝ)) +
        4 * (L : ℝ) ^ 3 * Real.sqrt ((q : ℝ) ^ (L - 2) * ε) + (L : ℝ) ^ 2 * ε := by
  classical
  let mΩ : MeasurableSpace Ω := ⊤
  let hsing : @MeasurableSingletonClass Ω mΩ :=
    @DiscreteMeasurableSpace.toMeasurableSingletonClass Ω mΩ inferInstance
  let μ : Measure Ω := ((Fintype.card Ω : ℝ≥0∞)⁻¹) • @Measure.count Ω mΩ
  have hcard_ne0 : (Fintype.card Ω : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hprob : @IsProbabilityMeasure Ω mΩ μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul,
      Measure.count_apply_finite Set.univ Set.finite_univ, Set.Finite.toFinset_univ,
      Finset.card_univ]
    exact ENNReal.inv_mul_cancel hcard_ne0 (ENNReal.natCast_ne_top _)⟩
  refine @komlos_approx_marginal_symmetry Ω mΩ μ hprob q L M hq hL hM X
    (fun _ ↦ measurable_from_top) Q hQ0 ε hε (fun ι a ↦ ?_) π c
  have hμ_real : μ.real {ω : Ω | ∀ j : Fin L, X (ι j) ω = a j} =
      ((Finset.univ.filter fun ω : Ω ↦ ∀ j : Fin L, X (ι j) ω = a j).card : ℝ) /
        (Fintype.card Ω : ℝ) := by
    rw [Measure.real_def]
    have hset : (Set.toFinite {ω : Ω | ∀ j : Fin L, X (ι j) ω = a j}).toFinset =
        Finset.univ.filter fun ω : Ω ↦ ∀ j : Fin L, X (ι j) ω = a j := by
      ext ω
      simp
    simp only [μ, smul_apply, smul_eq_mul,
      Measure.count_apply_finite _ (Set.toFinite _), hset, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
  rw [hμ_real]
  exact hmarg ι a

end Komlos

end Papers.arxiv_2210_07754
