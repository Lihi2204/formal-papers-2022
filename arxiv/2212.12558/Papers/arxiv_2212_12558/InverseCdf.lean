module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Bancal, Pavel Sekatski, "Simple
   Buehler-optimal confidence intervals on the average success probability of independent
   Bernoulli trials", arXiv:2212.12558v1, https://arxiv.org/abs/2212.12558v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12558.Defs
public import PaperLib.Probability.Distributions.PoissonBinomialExtremal.HoeffdingBound

import Mathlib.Topology.Order.IntermediateValue

/-!
# Cumulative Distribution Bound and Its Exact Inverse

This module formalizes Section 2 of Bancal and Sekatski (2022, `arXiv:2212.12558`):

- The Poisson–binomial lower-tail bound `1 - f_{\bar q}(d, n) ≤ P(n\bar T ≤ d)`
  (`\label{eq:cumulative}`) together with two-point exact achievability (`\label{eq: cumul s}`).
- Simplification of `f_{\bar q}(d, n)` via `Q_n(n - d - 1, 1 - \bar q)` (`\label{eq:maxscase3}`,
  `\label{eq:f2}`), monotonicity in `d`, continuity, and strict monotonicity on `[0, (d + 1)/n]`
  (Lemma 1, `\label{thm:fcont}`).
- The inverse `S_n(c, \alpha)` of `Q_n(c, p)` on `[c/n, (c + 1)/n]` (Lemma 2, `\label{thm:Qinv}`,
  `\label{eq:TQ}`, `\label{eq:QT}`).
- Bijectivity of `f_{\bar q}(d, n)` on `[0, (d + 1)/n]` onto `[0, 1]` with inverse `\tilde f_\alpha`
  for `0 ≤ d ≤ n - 1` (Proposition 1, `\label{prop:Inverse}`, `\label{eq:deffinverse}`), paired
  with the counterexample refuting the unguarded `d = n` endpoint.

## Main declarations

- `Papers.«arxiv-2212.12558».one_sub_fBound_le_poissonBinomial_real_Iic` and
  `Papers.«arxiv-2212.12558».iIndepFun.one_sub_fBound_le_prob_sum_le`: Hoeffding's lower bound
  `\label{eq:cumulative}`.
- `Papers.«arxiv-2212.12558».poissonBinomial_zero_prefix_eq_one_sub_qElem`,
  `Papers.«arxiv-2212.12558».exists_poissonBinomial_real_Iic_eq_one_sub_fBound`, and
  `Papers.«arxiv-2212.12558».fBound_antitone_d`: two-point tail formula `\label{eq: cumul s}`,
  tightness of `\label{eq:cumulative}`, and antitonicity of `f_{\bar q}(d, n)` in `d`.
- `Papers.«arxiv-2212.12558».qMax_sub_one_eq_regularizedIncompleteBeta` and
  `Papers.«arxiv-2212.12558».fBound_eq_qMax_of_lt`: identities `\label{eq:maxscase3}` and
  `\label{eq:f2}`.
- `Papers.«arxiv-2212.12558».continuousOn_fBound`, `strictMonoOn_fBound`, and `monotoneOn_fBound`:
  Lemma 1 (`\label{thm:fcont}`).
- `Papers.«arxiv-2212.12558».sElem_qElem_eq`, `qElem_sElem_eq`, `sMax_qMax_eq`, `qMax_sMax_eq`,
  `strictAntiOn_qMax`, and `bijOn_qMax`: Lemma 2 (`\label{thm:Qinv}`).
- `Papers.«arxiv-2212.12558».bijOn_fBound`, `fTilde_fBound_eq`, `fBound_fTilde_eq`,
  `strictMonoOn_fTilde`, `monotoneOn_fTilde`, `fTilde_fBound_le`, and `alpha_le_fBound_iff`:
  Proposition 1 (`\label{prop:Inverse}`, repaired for `0 ≤ d ≤ n - 1`).
- `Papers.«arxiv-2212.12558».prop_Inverse_d_eq_n_false`: disproof of `\label{prop:Inverse}` at
  `d = n`.

## Source correspondence

From `main.tex` (`arXiv:2212.12558`, Section 2):
- `\label{eq:cumulative}`: `one_sub_fBound_le_poissonBinomial_real_Iic`,
  `iIndepFun.one_sub_fBound_le_prob_sum_le`, `exists_poissonBinomial_real_Iic_eq_one_sub_fBound`.
- `\label{eq: cumul s}`: `poissonBinomial_zero_prefix_eq_one_sub_qElem`.
- `\label{eq:maxscase3}`, `\label{eq:f2}`: `qMax_sub_one_eq_regularizedIncompleteBeta`,
  `fBound_eq_qMax_of_lt`.
- `\label{thm:fcont}`: `continuousOn_fBound`, `strictMonoOn_fBound`, `monotoneOn_fBound`.
- `\label{thm:Qinv}`, `\label{eq:TQ}`, `\label{eq:QT}`: `sElem_qElem_eq`, `qElem_sElem_eq`,
  `sMax_qMax_eq`, `qMax_sMax_eq`, `strictAntiOn_qMax`, `bijOn_qMax`.
- `\label{prop:Inverse}`, `\label{eq:deffinverse}`: `bijOn_fBound`, `fTilde_fBound_eq`,
  `fBound_fTilde_eq`, `strictMonoOn_fTilde`, `monotoneOn_fTilde`, `prop_Inverse_d_eq_n_false`.

## Formalization notes

`prop:Inverse` in `main.tex:343-348` asserts `0 ≤ d ≤ n`; for
`d = n`, `fBound q n n = 0` identically on `[0, 1]` (`prop_Inverse_d_eq_n_false`). The repaired
results restrict to `0 ≤ d ≤ n - 1`, matching `thm:fcont` (`-1 ≤ d ≤ n - 1`) and `thm:Qinv`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2212_12558

/-! ### Helper lemmas for incomplete Beta rewrites, finite maxima, and continuity -/

section Helpers

private lemma qElem_sub_one_eq_regularizedIncompleteBeta {n d s : ℕ} (hdn : d < n)
    (hs : s ≤ n - d - 1) (q : ℝ) :
    qElem n ((n : ℤ) - d - 1) s (1 - q) =
      regularizedIncompleteBeta ((d : ℝ) + 1) (((n - s : ℕ) : ℝ) - d)
        (((n : ℝ) * q) / ((n - s : ℕ) : ℝ)) := by
  have hs_le_n : s ≤ n := by omega
  have ha : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < ((n - s : ℕ) : ℝ) - d := by
    rw [Nat.cast_sub hs_le_n]
    have : (d : ℝ) + 1 ≤ (n : ℝ) - s := by exact_mod_cast (show d + 1 ≤ n - s by omega)
    linarith
  have hns_ne : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hns_ne' : (n : ℝ) - s ≠ 0 := by rw [← Nat.cast_sub hs_le_n]; exact hns_ne
  have hcast1 : ((((n : ℤ) - d - 1 : ℤ) : ℝ) - (s : ℤ) + 1) = ((n - s : ℕ) : ℝ) - d := by
    rw [Nat.cast_sub hs_le_n]; push_cast; ring
  have hcast2 : (n : ℝ) - (((n : ℤ) - d - 1 : ℤ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  have harg : (((n : ℝ) * (1 - q) - (s : ℤ)) / ((n : ℝ) - (s : ℤ))) =
      1 - ((n : ℝ) * q) / ((n - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hs_le_n]; push_cast; field_simp [hns_ne']; ring
  rw [qElem_def, hcast1, hcast2, harg, regularizedIncompleteBeta_symm ha hb]

private lemma qElem_arg_mem_Icc {n : ℕ} (hn : 1 ≤ n) {c s : ℤ} (hsc : s ≤ c)
    (hcn : c ≤ (n : ℤ) - 1) {p : ℝ} (hp0 : (s : ℝ) / n ≤ p) (hp1 : p ≤ 1) :
    (((n : ℝ) * p - s) / ((n : ℝ) - s)) ∈ Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hns_pos : (0 : ℝ) < (n : ℝ) - s := by
    have : (s : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hsc.trans hcn
    linarith
  have hnum_nonneg : 0 ≤ (n : ℝ) * p - s := by
    have hsp : (s : ℝ) ≤ (n : ℝ) * p := (div_le_iff₀' hn_pos).mp hp0
    linarith
  have hnum_le : (n : ℝ) * p - s ≤ (n : ℝ) - s := by
    have hnp : (n : ℝ) * p ≤ n := mul_le_of_le_one_right hn_pos.le hp1
    linarith
  exact ⟨div_nonneg hnum_nonneg hns_pos.le, (div_le_one hns_pos).mpr hnum_le⟩

private lemma qElem_strictAntiOn {n : ℕ} (hn : 1 ≤ n) {c s : ℤ} (hsc : s ≤ c)
    (hcn : c ≤ (n : ℤ) - 1) :
    StrictAntiOn (fun p ↦ qElem n c s p) (Icc ((s : ℝ) / n) 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have ha : (0 : ℝ) < (c : ℝ) - s + 1 := by
    have : (s : ℝ) ≤ c := by exact_mod_cast hsc
    linarith
  have hb : (0 : ℝ) < (n : ℝ) - c := by
    have : (c : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hcn
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hns_pos : (0 : ℝ) < (n : ℝ) - s := by
    have : (s : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hsc.trans hcn
    linarith
  have hm₁ := qElem_arg_mem_Icc hn hsc hcn hp₁.1 hp₁.2
  have hm₂ := qElem_arg_mem_Icc hn hsc hcn hp₂.1 hp₂.2
  have harg_lt : ((n : ℝ) * p₁ - s) / ((n : ℝ) - s) < ((n : ℝ) * p₂ - s) / ((n : ℝ) - s) :=
    div_lt_div_of_pos_right (by linarith [mul_lt_mul_of_pos_left hlt hn_pos]) hns_pos
  have hbeta := strictMonoOn_regularizedIncompleteBeta ha hb hm₁ hm₂ harg_lt
  dsimp only
  rw [qElem_def, qElem_def]
  linarith

private lemma continuous_qElem {n : ℕ} {c s : ℤ} (hsc : s ≤ c) (hcn : c ≤ (n : ℤ) - 1) :
    Continuous (fun p ↦ qElem n c s p) := by
  have ha : (0 : ℝ) < (c : ℝ) - s + 1 := by
    have : (s : ℝ) ≤ c := by exact_mod_cast hsc
    linarith
  have hb : (0 : ℝ) < (n : ℝ) - c := by
    have : (c : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hcn
    linarith
  have hfn : (fun p ↦ qElem n c s p) =
      fun p ↦ 1 - regularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c)
        (((n : ℝ) * p - s) / ((n : ℝ) - s)) :=
    funext fun p ↦ qElem_def n c s p
  rw [hfn]
  exact continuous_const.sub
    ((continuous_regularizedIncompleteBeta ha.ne' ((n : ℝ) - c)).comp
      (by fun_prop))

private lemma continuous_finset_max' {f : ℤ → ℝ → ℝ} :
    ∀ S : Finset ℤ, (hS : S.Nonempty) → (∀ s ∈ S, Continuous (f s)) →
      Continuous (fun x ↦ (S.image fun s ↦ f s x).max' (Finset.image_nonempty.mpr hS)) := by
  classical
  intro S
  refine Finset.induction_on S ?_ ?_
  · intro hS _; exact absurd hS Finset.not_nonempty_empty
  · intro a T haT ih _ hcont
    by_cases hT : T.Nonempty
    · have hcont_a : Continuous (f a) := hcont a (Finset.mem_insert_self a T)
      have hcont_T : Continuous (fun x ↦ (T.image fun s ↦ f s x).max'
          (Finset.image_nonempty.mpr hT)) :=
        ih hT fun s hs ↦ hcont s (Finset.mem_insert_of_mem hs)
      have hfun : (fun x ↦ ((insert a T).image fun s ↦ f s x).max'
            (Finset.image_nonempty.mpr (Finset.insert_nonempty a T))) =
          fun x ↦ max (f a x) ((T.image fun s ↦ f s x).max' (Finset.image_nonempty.mpr hT)) := by
        ext x
        refine le_antisymm ?_ ?_
        · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
          rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
          rcases Finset.mem_insert.mp hs with rfl | hsT
          · exact le_max_left _ _
          · exact (Finset.le_max' _ (f _ x)
              (Finset.mem_image_of_mem (fun s ↦ f s x) hsT)).trans (le_max_right _ _)
        · refine max_le (Finset.le_max' _ (f a x)
            (Finset.mem_image_of_mem (fun s ↦ f s x) (Finset.mem_insert_self a T))) ?_
          refine Finset.max'_le _ _ _ fun y hy ↦ ?_
          rcases Finset.mem_image.mp hy with ⟨s, hsT, rfl⟩
          exact Finset.le_max' _ (f s x)
            (Finset.mem_image_of_mem (fun s ↦ f s x) (Finset.mem_insert_of_mem hsT))
      rw [hfun]
      exact hcont_a.max hcont_T
    · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst hTe
      simpa using hcont a (Finset.mem_insert_self a ∅)

private lemma strictMonoOn_finset_max' {f : ℤ → ℝ → ℝ} {S : Finset ℤ} (hS : S.Nonempty)
    {D : Set ℝ} (hf : ∀ s ∈ S, StrictMonoOn (f s) D) :
    StrictMonoOn (fun x ↦ (S.image fun s ↦ f s x).max' (Finset.image_nonempty.mpr hS)) D := by
  intro x hx y hy hxy
  have hmem := Finset.max'_mem (S.image fun s ↦ f s x) (Finset.image_nonempty.mpr hS)
  rcases Finset.mem_image.mp hmem with ⟨s, hsS, hseq⟩
  dsimp only
  rw [← hseq]
  exact (hf s hsS hx hy hxy).trans_le
    (Finset.le_max' (S.image fun s ↦ f s y) (f s y) (Finset.mem_image.mpr ⟨s, hsS, rfl⟩))

private lemma strictAntiOn_finset_max' {f : ℤ → ℝ → ℝ} {S : Finset ℤ} (hS : S.Nonempty)
    {D : Set ℝ} (hf : ∀ s ∈ S, StrictAntiOn (f s) D) :
    StrictAntiOn (fun x ↦ (S.image fun s ↦ f s x).max' (Finset.image_nonempty.mpr hS)) D := by
  intro x hx y hy hxy
  have hmem := Finset.max'_mem (S.image fun s ↦ f s y) (Finset.image_nonempty.mpr hS)
  rcases Finset.mem_image.mp hmem with ⟨s, hsS, hseq⟩
  dsimp only
  rw [← hseq]
  exact (hf s hsS hx hy hxy).trans_le
    (Finset.le_max' (S.image fun s ↦ f s x) (f s x) (Finset.mem_image.mpr ⟨s, hsS, rfl⟩))

private lemma sElem_mem_Icc {n : ℕ} (hn : 1 ≤ n) {c s : ℤ} (hsc : s ≤ c)
    (hcn : c ≤ (n : ℤ) - 1) (α : ℝ) :
    sElem n c s α ∈ Icc ((s : ℝ) / n) 1 := by
  refine ⟨?_, sElem_le_one hn ((hsc.trans hcn).trans (by omega)) α⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hns_nonneg : 0 ≤ (n : ℝ) - s := by
    have : (s : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hsc.trans hcn
    linarith
  have hterm : 0 ≤ if α ≤ 0 then (1 : ℝ)
      else inverseRegularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) (1 - α) := by
    split_ifs with hle
    · exact zero_le_one
    · by_cases hvalid :
          0 < (c : ℝ) - s + 1 ∧ 0 < (n : ℝ) - c ∧ 0 < 1 - α ∧ 1 - α < 1
      · exact (inverseRegularizedIncompleteBeta_mem_Ioo
          hvalid.1 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2).1.le
      · rw [inverseRegularizedIncompleteBeta_eq_zero hvalid]
  rw [sElem_def]
  exact div_le_div_of_nonneg_right (by linarith [mul_nonneg hns_nonneg hterm]) hn_pos.le

end Helpers

/-! ### Achievability and Hoeffding cumulative bound (`\label{eq:cumulative}`) -/

/-- Exact two-point lower-tail formula (`\label{eq: cumul s}`): assigning `0` to the first `s`
coordinates of `Fin n` and `n * q / (n - s)` to the remaining coordinates yields a mean-`q`
vector whose Poisson–binomial cumulative probability at `d` equals `1 - Q_n(n - d - 1, 1 - q, s)`.
-/
theorem poissonBinomial_zero_prefix_eq_one_sub_qElem {n d s : ℕ} (hdn : d < n)
    (hs : s ≤ n - d - 1) {q : ℝ} (hq0 : 0 ≤ q) (hqn : (n : ℝ) * q ≤ ((n - s : ℕ) : ℝ)) :
    let r : ℝ := (n : ℝ) * q / ((n - s : ℕ) : ℝ)
    have hr : r ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg n) hq0) (Nat.cast_nonneg _),
        (div_le_one (Nat.cast_pos.mpr (by omega))).mpr hqn⟩
    let p : Fin n → unitInterval := fun i ↦ if (i : ℕ) < s then 0 else ⟨r, hr⟩
    (∑ i, (p i : ℝ)) / n = q ∧
    (poissonBinomialMeasure p).real (Iic d) = 1 - qElem n ((n : ℤ) - d - 1) s (1 - q) := by
  intro r hr p
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let Z : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < s)
  have hZ_eq : Z = Finset.univ.image (Fin.castLE (by omega : s ≤ n)) := by
    ext i
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      refine ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  have hZ_card : Z.card = s := by
    rw [hZ_eq, Finset.card_image_of_injective _ (Fin.castLE_injective _),
      Finset.card_univ, Fintype.card_fin]
  have hp_eq : p = fun i ↦ if i ∈ Z then 0 else ⟨r, hr⟩ := by
    ext i
    simp [p, Z]
  have hZc_card : Zᶜ.card = n - s := by rw [Finset.card_compl, Fintype.card_fin, hZ_card]
  refine ⟨?_, ?_⟩
  · rw [hp_eq, ← Finset.sum_add_sum_compl Z (fun i ↦ ((if i ∈ Z then (0 : unitInterval)
      else ⟨r, hr⟩ : unitInterval) : ℝ))]
    have h1 : ∑ i ∈ Z, ((if i ∈ Z then (0 : unitInterval) else ⟨r, hr⟩ : unitInterval) : ℝ) =
        0 := Finset.sum_eq_zero fun i hi ↦ by simp [hi]
    have h2 : ∑ i ∈ Zᶜ, ((if i ∈ Z then (0 : unitInterval) else ⟨r, hr⟩ : unitInterval) : ℝ) =
        ((n - s : ℕ) : ℝ) * r := by
      calc ∑ i ∈ Zᶜ, ((if i ∈ Z then (0 : unitInterval) else ⟨r, hr⟩ : unitInterval) : ℝ)
          = ∑ _ ∈ Zᶜ, r := Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
        _ = (Zᶜ.card : ℝ) * r := by simp [nsmul_eq_mul]
        _ = ((n - s : ℕ) : ℝ) * r := by rw [hZc_card]
    rw [h1, zero_add, h2]
    have hmul : ((n - s : ℕ) : ℝ) * r = (n : ℝ) * q := mul_div_cancel₀ _ hns_pos.ne'
    rw [hmul, mul_div_cancel_left₀ _ hn_pos.ne']
  · rw [hp_eq, poissonBinomial_two_point_eq_binomial Z ⟨r, hr⟩, Fintype.card_fin, hZ_card,
      binomial_real_Iic]
    have hnot : ¬ n - s ≤ d := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    have ha : (0 : ℝ) < ((n - s : ℕ) : ℝ) - d := by
      have : (d : ℝ) < ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : d < n - s)
      linarith
    have hb : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [regularizedIncompleteBeta_symm ha hb, sub_sub_cancel,
      qElem_sub_one_eq_regularizedIncompleteBeta hdn hs q]

/-- Hoeffding's lower bound on the Poisson–binomial cumulative distribution
(`\label{eq:cumulative}`): for every nonempty finite trial index type `ι` and `0 ≤ d ≤ |ι|`,
`1 - f_{\bar q}(d, |ι|) ≤ P(n\bar T ≤ d)`. -/
theorem one_sub_fBound_le_poissonBinomial_real_Iic {ι : Type*} [Fintype ι]
    (hι : 0 < Fintype.card ι) (p : ι → unitInterval) {d : ℕ} (hdn : d ≤ Fintype.card ι) :
    1 - fBound ((∑ i, (p i : ℝ)) / Fintype.card ι) d (Fintype.card ι) ≤
      (poissonBinomialMeasure p).real (Iic d) := by
  let n := Fintype.card ι
  set S : ℝ := ∑ i, (p i : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hι
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ (p i).2.1
  have hSn : S ≤ n := by
    calc S = ∑ i, (p i : ℝ) := rfl
      _ ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (p i).2.2
      _ = n := by simp [n]
  have hq1 : S / n ≤ 1 := (div_le_one hn_pos).mpr hSn
  rcases eq_or_lt_of_le hdn with rfl | hd_lt
  · rw [fBound_self hq1, sub_zero]
    rw [measureReal_def, poissonBinomialMeasure_Iic_card]
    simp
  · have hnq : (n : ℝ) * (S / n) = S := mul_div_cancel₀ _ hn_pos.ne'
    rw [fBound_def]
    split_ifs with h1 h2
    · rw [sub_self]
      exact measureReal_nonneg
    · rw [hnq] at h1 h2
      have hSd1 : ∑ i, (p i : ℝ) < (d : ℝ) + 1 := by
        change S < (d : ℝ) + 1
        push_cast at h1
        linarith
      have hsub : ∀ s : ℕ, s ≤ n - d - 1 → S ≤ ((n - s : ℕ) : ℝ) →
          1 - qMax n ((n : ℤ) - d - 1) (1 - S / n) ≤
            1 - regularizedIncompleteBeta ((d : ℝ) + 1) (((n - s : ℕ) : ℝ) - d)
              (S / ((n - s : ℕ) : ℝ)) := by
        intro s hs _
        have hle : qElem n ((n : ℤ) - d - 1) s (1 - S / n) ≤
            qMax n ((n : ℤ) - d - 1) (1 - S / n) :=
          qElem_le_qMax n (Int.natCast_nonneg s) (by omega) (1 - S / n)
        have heq := qElem_sub_one_eq_regularizedIncompleteBeta hd_lt hs (S / n)
        rw [hnq] at heq
        change qElem n ((n : ℤ) - d - 1) s (1 - S / n) =
          regularizedIncompleteBeta ((d : ℝ) + 1) (((n - s : ℕ) : ℝ) - d)
            (S / ((n - s : ℕ) : ℝ)) at heq
        linarith
      exact le_poissonBinomial_real_Iic_regularizedIncompleteBeta hι hd_lt p hSd1 hsub
    · rw [hnq] at h2
      have hSd : S ≤ d := by push_cast at h2; exact not_lt.mp h2
      have heq := one_sub_regularizedIncompleteBeta_le_poissonBinomial_real_Iic hι hd_lt p hSd
      simpa using heq

/-- Random-variable version of Hoeffding's lower bound `\label{eq:cumulative}` for independent
Bernoulli random variables `X_i` with `HasLaw (X i) Ber(1, 0, p i) P`. -/
theorem iIndepFun.one_sub_fBound_le_prob_sum_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℕ} {p : ι → unitInterval} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p i) P) (hι : 0 < Fintype.card ι)
    {d : ℕ} (hdn : d ≤ Fintype.card ι) :
    1 - fBound ((∑ i, (p i : ℝ)) / Fintype.card ι) d (Fintype.card ι) ≤
      P.real {ω | ∑ i, X i ω ≤ d} := by
  have hlaw := hindep.hasLaw_sum_poissonBinomialMeasure hX
  have hmeas : P.real {ω | ∑ i, X i ω ≤ d} = (poissonBinomialMeasure p).real (Iic d) := by
    rw [measureReal_def, measureReal_def, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable .of_discrete]
    rfl
  rw [hmeas]
  exact one_sub_fBound_le_poissonBinomial_real_Iic hι p hdn

/-- Tightness of `\label{eq:cumulative}` (`main.tex:230-234`): for every `1 ≤ n`, `0 ≤ d ≤ n`,
and `q ∈ [0, 1]`, there exists `p : Fin n → unitInterval` with average `q` achieving
`(poissonBinomialMeasure p).real (Iic d) = 1 - fBound q d n`. -/
theorem exists_poissonBinomial_real_Iic_eq_one_sub_fBound {n : ℕ} (hn : 1 ≤ n)
    {d : ℕ} (hdn : d ≤ n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ p : Fin n → unitInterval, (∑ i, (p i : ℝ)) / n = q ∧
      (poissonBinomialMeasure p).real (Iic d) = 1 - fBound q d n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le hdn with hdn_eq | hd_lt
  · let p : Fin n → unitInterval := fun _ ↦ ⟨q, hq0, hq1⟩
    refine ⟨p, ?_, ?_⟩
    · simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ hn_pos.ne'
    · rw [hdn_eq, fBound_self hq1, sub_zero, measureReal_def]
      simpa [Fintype.card_fin] using congrArg ENNReal.toReal (poissonBinomialMeasure_Iic_card p)
  · rw [fBound_def]
    split_ifs with h1 h2
    · have hS_le : (n : ℝ) * q ≤ Fintype.card (Fin n) := by
        simpa using mul_le_of_le_one_right hn_pos.le hq1
      have hd1 : (d : ℝ) + 1 ≤ (n : ℝ) * q := by push_cast at h1; linarith
      obtain ⟨p, hp_sum, hp_zero⟩ :=
        exists_poissonBinomial_real_Iic_eq_zero (ι := Fin n) d hd1 hS_le
      refine ⟨p, ?_, by rw [hp_zero, sub_self]⟩
      rw [hp_sum, mul_div_cancel_left₀ _ hn_pos.ne']
    · have hc : (0 : ℤ) ≤ (n : ℤ) - d - 1 := by omega
      obtain ⟨s, hs0, hsc, hq_eq⟩ := exists_qMax_eq n hc (1 - q)
      have hsn : s.toNat ≤ n - d - 1 := by omega
      have hns_ge : (n : ℝ) * q ≤ ((n - s.toNat : ℕ) : ℝ) := by
        have h1' : (n : ℝ) * q < (d : ℝ) + 1 := by push_cast at h1; linarith
        have h2' : (d : ℝ) + 1 ≤ ((n - s.toNat : ℕ) : ℝ) := by
          exact_mod_cast (by omega : d + 1 ≤ n - s.toNat)
        linarith
      obtain ⟨hp_sum, hp_val⟩ := poissonBinomial_zero_prefix_eq_one_sub_qElem hd_lt hsn hq0 hns_ge
      let r : ℝ := (n : ℝ) * q / ((n - s.toNat : ℕ) : ℝ)
      have hr : r ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg n) hq0) (Nat.cast_nonneg _),
          (div_le_one (Nat.cast_pos.mpr (by omega))).mpr hns_ge⟩
      refine ⟨fun i ↦ if (i : ℕ) < s.toNat then 0 else ⟨r, hr⟩, hp_sum, ?_⟩
      have hscast : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs0
      rw [hp_val, hscast, ← hq_eq]
    · have hSd : (n : ℝ) * q ≤ d := by push_cast at h2; exact not_lt.mp h2
      have hS_le : (n : ℝ) * q ≤ ((Fintype.card (Fin n) - 0 : ℕ) : ℝ) := by
        simp only [Fintype.card_fin, Nat.sub_zero]
        exact mul_le_of_le_one_right hn_pos.le hq1
      have hdk : d < Fintype.card (Fin n) - 0 := by simpa using hd_lt
      obtain ⟨p, hp_sum, hp_val⟩ := exists_poissonBinomial_real_Iic_eq_regularizedIncompleteBeta
        (ι := Fin n) hdk (mul_nonneg hn_pos.le hq0) hS_le
      refine ⟨p, ?_, ?_⟩
      · rw [hp_sum, mul_div_cancel_left₀ _ hn_pos.ne']
      · rw [hp_val]
        simp only [Nat.sub_zero, Fintype.card_fin]
        rw [mul_div_cancel_left₀ _ hn_pos.ne']
        rfl

/-- Monotonicity of `fBound q d n` in `d` (`main.tex:367`): for `1 ≤ n`, `q ∈ [0, 1]`, and
`-1 ≤ d₁ ≤ d₂ ≤ n`, `fBound q d₂ n ≤ fBound q d₁ n`. -/
theorem fBound_antitone_d {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {d₁ d₂ : ℤ} (hd1 : -1 ≤ d₁) (hd12 : d₁ ≤ d₂) (hd2 : d₂ ≤ n) :
    fBound q d₂ n ≤ fBound q d₁ n := by
  rcases eq_or_lt_of_le hd1 with rfl | hd1_nonneg
  · rw [fBound_neg_one hq0]
    exact fBound_le_one q d₂ n
  · have hd1_ge : 0 ≤ d₁ := by omega
    have hd2_ge : 0 ≤ d₂ := hd1_ge.trans hd12
    let d₁Nat := d₁.toNat
    let d₂Nat := d₂.toNat
    have hd₁_cast : (d₁Nat : ℤ) = d₁ := Int.toNat_of_nonneg hd1_ge
    have hd₂_cast : (d₂Nat : ℤ) = d₂ := Int.toNat_of_nonneg hd2_ge
    have hd2_le_n : d₂Nat ≤ n := by omega
    have hd1_le_n : d₁Nat ≤ n := by omega
    have hd12_nat : d₁Nat ≤ d₂Nat := by omega
    obtain ⟨p, hp_sum, hp_val⟩ :=
      exists_poissonBinomial_real_Iic_eq_one_sub_fBound hn hd2_le_n hq0 hq1
    have hlow := one_sub_fBound_le_poissonBinomial_real_Iic (ι := Fin n)
      (by simpa using (by omega : 0 < n)) p (by simpa using hd1_le_n)
    rw [Fintype.card_fin, hp_sum, hd₁_cast] at hlow
    have hmono : (poissonBinomialMeasure p).real (Iic d₁Nat) ≤
        (poissonBinomialMeasure p).real (Iic d₂Nat) :=
      measureReal_mono (Iic_subset_Iic.mpr hd12_nat)
    rw [hp_val, hd₂_cast] at hmono
    linarith

/-! ### Simplification of `fBound` (`\label{eq:maxscase3}`, `\label{eq:f2}`) and Lemma 1 -/

/-- Equality `\label{eq:maxscase3}` (`main.tex:247-250`): when `0 ≤ d ≤ n - 1`, `0 ≤ q`, and
`n * q ≤ d`, `Q_n(n - d - 1, 1 - q) = I_q(d + 1, n - d)`. -/
theorem qMax_sub_one_eq_regularizedIncompleteBeta {n : ℕ} (hn : 1 ≤ n) {d : ℤ}
    (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1) {q : ℝ} (hq0 : 0 ≤ q) (hqd : (n : ℝ) * q ≤ d) :
    qMax n ((n : ℤ) - d - 1) (1 - q) =
      regularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) q := by
  have hc0 : 0 ≤ (n : ℤ) - d - 1 := by omega
  apply le_antisymm
  · rw [qMax_le_iff n hc0]
    intro s hs0 hsc
    let dNat := d.toNat
    let sNat := s.toNat
    have hd_cast : (dNat : ℤ) = d := Int.toNat_of_nonneg hd0
    have hs_cast : (sNat : ℤ) = s := Int.toNat_of_nonneg hs0
    have hd_castR : (dNat : ℝ) = (d : ℝ) := by exact_mod_cast hd_cast
    have hdn_nat : dNat < n := by omega
    have hsn_nat : sNat ≤ n - dNat - 1 := by omega
    have hns_ge : (n : ℝ) * q ≤ ((n - sNat : ℕ) : ℝ) := by
      have h1 : (d : ℝ) ≤ ((n - sNat : ℕ) : ℝ) := by
        rw [← hd_castR]
        exact_mod_cast (by omega : dNat ≤ n - sNat)
      linarith
    obtain ⟨hp_sum, hp_val⟩ :=
      poissonBinomial_zero_prefix_eq_one_sub_qElem hdn_nat hsn_nat hq0 hns_ge
    let r : ℝ := (n : ℝ) * q / ((n - sNat : ℕ) : ℝ)
    have hr : r ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg n) hq0) (Nat.cast_nonneg _),
        (div_le_one (Nat.cast_pos.mpr (by omega))).mpr hns_ge⟩
    let p : Fin n → unitInterval := fun i ↦ if (i : ℕ) < sNat then 0 else ⟨r, hr⟩
    have hsum_le : ∑ i, (p i : ℝ) ≤ (dNat : ℝ) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hp_sum' : (∑ i, (p i : ℝ)) / (n : ℝ) = q := hp_sum
      have hp_eq : ∑ i, (p i : ℝ) = (n : ℝ) * q := by
        simpa [mul_comm q (n : ℝ)] using (div_eq_iff hn_pos.ne').mp hp_sum'
      rw [hp_eq, hd_castR]
      exact hqd
    have hlow := one_sub_regularizedIncompleteBeta_le_poissonBinomial_real_Iic (ι := Fin n)
      (by simpa using (by omega : 0 < n)) (by simpa using hdn_nat) p hsum_le
    rw [Fintype.card_fin, hp_val, hd_castR] at hlow
    have hmean_eq : (∑ i, (p i : ℝ)) / n = q := hp_sum
    rw [hmean_eq] at hlow
    have hd_int : (dNat : ℤ) = d := hd_cast
    have hs_int : (sNat : ℤ) = s := hs_cast
    rw [hd_int, hs_int] at hlow
    linarith
  · have hle := qElem_le_qMax n (le_refl (0 : ℤ)) hc0 (1 - q)
    rwa [qElem_zero_sub_one hd0 hdn q] at hle

/-- Concise two-branch form of `fBound` (`\label{eq:f2}`): for `1 ≤ n`, `0 ≤ d ≤ n - 1`, and
`0 ≤ q`, `fBound q d n` equals `1` for `d ≤ n * q - 1` and `qMax n (n - d - 1) (1 - q)`
otherwise. -/
theorem fBound_eq_qMax_of_lt {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1)
    {q : ℝ} (hq0 : 0 ≤ q) :
    fBound q d n = if (d : ℝ) ≤ (n : ℝ) * q - 1 then 1 else qMax n ((n : ℤ) - d - 1) (1 - q) := by
  rw [fBound_def]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact (qMax_sub_one_eq_regularizedIncompleteBeta hn hd0 hdn hq0 (not_lt.mp h2)).symm

/-- Continuity of `fBound q d n` on `q ∈ [0, 1]` (Lemma 1, `\label{thm:fcont}`). -/
theorem continuousOn_fBound {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd1 : -1 ≤ d) (hdn : d ≤ (n : ℤ) - 1) :
    ContinuousOn (fun q ↦ fBound q d n) (Icc 0 1) := by
  rcases eq_or_lt_of_le hd1 with rfl | hd0_lt
  · refine (continuousOn_const (c := (1 : ℝ))).congr fun q hq ↦ ?_
    exact fBound_neg_one hq.1 n
  · have hd0 : 0 ≤ d := by omega
    have hc0 : 0 ≤ (n : ℤ) - d - 1 := by omega
    have hcn : (n : ℤ) - d - 1 ≤ (n : ℤ) - 1 := by omega
    have hqMax_cont : Continuous (fun q ↦ qMax n ((n : ℤ) - d - 1) (1 - q)) := by
      have h1 : Continuous (fun p ↦ qMax n ((n : ℤ) - d - 1) p) := by
        have hfn : (fun p ↦ qMax n ((n : ℤ) - d - 1) p) =
            fun p ↦ ((Finset.Icc (0 : ℤ) ((n : ℤ) - d - 1)).image
              (fun s ↦ qElem n ((n : ℤ) - d - 1) s p)).max'
              (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hc0)) :=
          funext fun p ↦ qMax_def_of_nonneg n hc0 p
        rw [hfn]
        exact continuous_finset_max' (Finset.Icc 0 ((n : ℤ) - d - 1))
          (Finset.nonempty_Icc.mpr hc0) fun s hs ↦
          continuous_qElem (Finset.mem_Icc.mp hs).2 hcn
      exact h1.comp (continuous_const.sub continuous_id)
    let b : ℝ := ((d : ℝ) + 1) / n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hb0 : 0 ≤ b := div_nonneg (by exact_mod_cast (by omega : 0 ≤ d + 1)) hn_pos.le
    have hb1 : b ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : d + 1 ≤ n))
    have hsplit : Icc (0 : ℝ) 1 = Icc 0 b ∪ Icc b 1 := (Icc_union_Icc_eq_Icc hb0 hb1).symm
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine hqMax_cont.continuousOn.congr fun q hq ↦ ?_
      rw [fBound_eq_qMax_of_lt hn hd0 hdn hq.1]
      split_ifs with hle
      · have hq_eq : q = b := le_antisymm hq.2 (by dsimp [b]; rw [div_le_iff₀' hn_pos]; linarith)
        subst hq_eq
        symm
        apply le_antisymm (qMax_le_one n ((n : ℤ) - d - 1) (1 - b))
        have hval : qElem n ((n : ℤ) - d - 1) ((n : ℤ) - d - 1) (1 - b) = 1 := by
          have hns_pos : (0 : ℝ) < (n : ℝ) - ((n : ℤ) - d - 1 : ℤ) := by
            push_cast; linarith [show (0 : ℝ) ≤ d by exact_mod_cast hd0]
          have h1 : (((n : ℤ) - d - 1 : ℤ) : ℝ) - (((n : ℤ) - d - 1 : ℤ) : ℝ) + 1 = 1 := by ring
          have harg0 : ((n : ℝ) * (1 - b) - (((n : ℤ) - d - 1 : ℤ) : ℝ)) /
              ((n : ℝ) - (((n : ℤ) - d - 1 : ℤ) : ℝ)) = 0 := by
            dsimp [b]; push_cast; field_simp [hn_pos.ne', hns_pos.ne']; ring
          rw [qElem_def, harg0, h1,
            regularizedIncompleteBeta_eq_zero_of_nonpos one_ne_zero _ le_rfl, sub_zero]
        calc (1 : ℝ) = qElem n ((n : ℤ) - d - 1) ((n : ℤ) - d - 1) (1 - b) := hval.symm
          _ ≤ qMax n ((n : ℤ) - d - 1) (1 - b) := qElem_le_qMax n hc0 le_rfl (1 - b)
      · rfl
    · refine (continuousOn_const (c := (1 : ℝ))).congr fun q hq ↦ ?_
      apply fBound_of_le
      have hnb : (n : ℝ) * b ≤ (n : ℝ) * q := mul_le_mul_of_nonneg_left hq.1 hn_pos.le
      have hnb_eq : (n : ℝ) * b = (d : ℝ) + 1 := by dsimp [b]; field_simp [hn_pos.ne']
      linarith

/-- Strict monotonicity of `fBound q d n` on `q ∈ [0, (d + 1)/n]` for `0 ≤ d ≤ n - 1`
(Lemma 1, `\label{thm:fcont}`). -/
theorem strictMonoOn_fBound {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1) :
    StrictMonoOn (fun q ↦ fBound q d n) (Icc 0 (((d : ℝ) + 1) / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc0 : 0 ≤ (n : ℤ) - d - 1 := by omega
  have hcn : (n : ℤ) - d - 1 ≤ (n : ℤ) - 1 := by omega
  have hqMax_mono : StrictMonoOn (fun q ↦ qMax n ((n : ℤ) - d - 1) (1 - q))
      (Icc 0 (((d : ℝ) + 1) / n)) := by
    have hfun : (fun q ↦ qMax n ((n : ℤ) - d - 1) (1 - q)) =
        fun q ↦ ((Finset.Icc (0 : ℤ) ((n : ℤ) - d - 1)).image
          (fun s ↦ qElem n ((n : ℤ) - d - 1) s (1 - q))).max'
          (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hc0)) :=
      funext fun q ↦ qMax_def_of_nonneg n hc0 (1 - q)
    rw [hfun]
    refine strictMonoOn_finset_max' (Finset.nonempty_Icc.mpr hc0) fun s hs ↦ ?_
    have hsc := (Finset.mem_Icc.mp hs).2
    have hanti := qElem_strictAntiOn hn hsc hcn
    intro q₁ hq₁ q₂ hq₂ hlt
    have hp1 : 1 - q₂ ∈ Icc ((s : ℝ) / n) 1 := by
      refine ⟨?_, by linarith [hq₂.1]⟩
      rw [div_le_iff₀ hn_pos]
      have hqs : (n : ℝ) * q₂ ≤ (d : ℝ) + 1 := (le_div_iff₀' hn_pos).mp hq₂.2
      have hs_le : (s : ℝ) ≤ (n : ℝ) - d - 1 := by exact_mod_cast hsc
      linarith
    have hp2 : 1 - q₁ ∈ Icc ((s : ℝ) / n) 1 := by
      refine ⟨?_, by linarith [hq₁.1]⟩
      rw [div_le_iff₀ hn_pos]
      have hqs : (n : ℝ) * q₁ ≤ (d : ℝ) + 1 := (le_div_iff₀' hn_pos).mp hq₁.2
      have hs_le : (s : ℝ) ≤ (n : ℝ) - d - 1 := by exact_mod_cast hsc
      linarith
    exact hanti hp1 hp2 (by linarith)
  have hagree : ∀ q ∈ Icc (0 : ℝ) (((d : ℝ) + 1) / n),
      fBound q d n = qMax n ((n : ℤ) - d - 1) (1 - q) := by
    intro q hq
    rw [fBound_eq_qMax_of_lt hn hd0 hdn hq.1]
    split_ifs with hle
    · have hq_eq : q = ((d : ℝ) + 1) / n :=
        le_antisymm hq.2 (by rw [div_le_iff₀' hn_pos]; linarith)
      subst hq_eq
      symm
      apply le_antisymm (qMax_le_one n ((n : ℤ) - d - 1) _)
      have hval : qElem n ((n : ℤ) - d - 1) ((n : ℤ) - d - 1) (1 - ((d : ℝ) + 1) / n) = 1 := by
        have hns_pos : (0 : ℝ) < (n : ℝ) - ((n : ℤ) - d - 1 : ℤ) := by
          push_cast; linarith [show (0 : ℝ) ≤ d by exact_mod_cast hd0]
        have h1 : (((n : ℤ) - d - 1 : ℤ) : ℝ) - (((n : ℤ) - d - 1 : ℤ) : ℝ) + 1 = 1 := by ring
        have harg0 : ((n : ℝ) * (1 - ((d : ℝ) + 1) / n) - (((n : ℤ) - d - 1 : ℤ) : ℝ)) /
            ((n : ℝ) - (((n : ℤ) - d - 1 : ℤ) : ℝ)) = 0 := by
          push_cast; field_simp [hn_pos.ne', hns_pos.ne']; ring
        rw [qElem_def, harg0, h1, regularizedIncompleteBeta_eq_zero_of_nonpos one_ne_zero _ le_rfl,
          sub_zero]
      calc (1 : ℝ) = qElem n ((n : ℤ) - d - 1) ((n : ℤ) - d - 1) (1 - ((d : ℝ) + 1) / n) :=
            hval.symm
        _ ≤ qMax n ((n : ℤ) - d - 1) (1 - ((d : ℝ) + 1) / n) := qElem_le_qMax n hc0 le_rfl _
    · rfl
  intro q₁ hq₁ q₂ hq₂ hlt
  dsimp only
  rw [hagree q₁ hq₁, hagree q₂ hq₂]
  exact hqMax_mono hq₁ hq₂ hlt

/-- Monotonicity of `fBound q d n` on `q ∈ [0, 1]` for `-1 ≤ d ≤ n - 1`
(Lemma 1, `\label{thm:fcont}`). -/
theorem monotoneOn_fBound {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd1 : -1 ≤ d) (hdn : d ≤ (n : ℤ) - 1) :
    MonotoneOn (fun q ↦ fBound q d n) (Icc 0 1) := by
  rcases eq_or_lt_of_le hd1 with rfl | hd0_lt
  · intro q₁ hq₁ q₂ hq₂ _
    dsimp only
    rw [fBound_neg_one hq₁.1, fBound_neg_one hq₂.1]
  · have hd0 : 0 ≤ d := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hb1 : ((d : ℝ) + 1) / n ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : d + 1 ≤ n))
    intro q₁ hq₁ q₂ hq₂ hle
    by_cases hq2_le : q₂ ≤ ((d : ℝ) + 1) / n
    · have hq1_le : q₁ ≤ ((d : ℝ) + 1) / n := hle.trans hq2_le
      exact (strictMonoOn_fBound hn hd0 hdn).monotoneOn ⟨hq₁.1, hq1_le⟩ ⟨hq₂.1, hq2_le⟩ hle
    · have hq2_gt : ((d : ℝ) + 1) / n < q₂ := not_le.mp hq2_le
      have hnb : (d : ℝ) ≤ (n : ℝ) * q₂ - 1 := by
        have := (div_lt_iff₀' hn_pos).mp hq2_gt
        linarith
      dsimp only
      rw [fBound_of_le hnb]
      exact fBound_le_one q₁ d n

/-! ### Inverse of `qMax` (`\label{thm:Qinv}`, `\label{eq:TQ}`, `\label{eq:QT}`) -/

/-- Exact left-inverse identity `\label{eq:TQ}`: `sElem n c s (qElem n c s p) = p` for
`1 ≤ n`, `s ≤ c ≤ n - 1`, and `p ∈ [s/n, 1]`. -/
theorem sElem_qElem_eq {n : ℕ} (hn : 1 ≤ n) {c s : ℤ} (hsc : s ≤ c)
    (hcn : c ≤ (n : ℤ) - 1) {p : ℝ} (hp0 : (s : ℝ) / n ≤ p) (hp1 : p ≤ 1) :
    sElem n c s (qElem n c s p) = p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hns_pos : (0 : ℝ) < (n : ℝ) - s := by
    have : (s : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hsc.trans hcn
    linarith
  have ha : (0 : ℝ) < (c : ℝ) - s + 1 := by
    have : (s : ℝ) ≤ c := by exact_mod_cast hsc
    linarith
  have hb : (0 : ℝ) < (n : ℝ) - c := by
    have : (c : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hcn
    linarith
  set x : ℝ := ((n : ℝ) * p - s) / ((n : ℝ) - s)
  have hx_mem := qElem_arg_mem_Icc hn hsc hcn hp0 hp1
  rcases eq_or_lt_of_le hx_mem.1 with hx0 | hx0_pos
  · have hnp : (n : ℝ) * p = s := by
      have hnum : (n : ℝ) * p - s = 0 := by
        have := div_eq_zero_iff.mp hx0.symm
        rcases this with h | h
        · exact h
        · exact absurd h hns_pos.ne'
      linarith
    have hq_eq : qElem n c s p = 1 := by
      rw [qElem_def]
      change 1 - regularizedIncompleteBeta _ _ x = 1
      have hx0' : x = 0 := hx0.symm
      rw [hx0', regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' _ le_rfl, sub_zero]
    rw [hq_eq, sElem_one]
    exact (eq_div_of_mul_eq hn_pos.ne' (by linarith [mul_comm (n : ℝ) p])).symm
  · rcases eq_or_lt_of_le hx_mem.2 with hx1 | hx1_lt
    · have hp_eq : p = 1 := by
        have hnum : (n : ℝ) * p - s = (n : ℝ) - s := (div_eq_one_iff_eq hns_pos.ne').mp hx1
        have hnp : (n : ℝ) * p = n := by linarith
        exact (mul_eq_left₀ hn_pos.ne').mp hnp
      have hq_eq : qElem n c s p = 0 := by
        rw [qElem_def]
        change 1 - regularizedIncompleteBeta _ _ x = 0
        have hx1' : x = 1 := hx1
        rw [hx1', regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl, sub_self]
      rw [hq_eq, sElem_of_nonpos hn c s le_rfl, hp_eq]
    · have hq_pos : 0 < qElem n c s p := by
        rw [qElem_def]
        change 0 < 1 - regularizedIncompleteBeta _ _ x
        linarith [(regularizedIncompleteBeta_lt_one_iff ha hb).mpr hx1_lt]
      have h1mq : 1 - qElem n c s p =
          regularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) x := by
        rw [qElem_def]; ring
      rw [sElem_of_pos n c s hq_pos, h1mq,
        inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb hx0_pos hx1_lt]
      change ((s : ℝ) + ((n : ℝ) - s) * (((n : ℝ) * p - s) / ((n : ℝ) - s))) / n = p
      field_simp [hn_pos.ne', hns_pos.ne']
      ring

/-- Exact right-inverse identity `\label{eq:QT}`: `qElem n c s (sElem n c s α) = α` for
`1 ≤ n`, `s ≤ c ≤ n - 1`, and `α ∈ [0, 1]`. -/
theorem qElem_sElem_eq {n : ℕ} (hn : 1 ≤ n) {c s : ℤ} (hsc : s ≤ c)
    (hcn : c ≤ (n : ℤ) - 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    qElem n c s (sElem n c s α) = α := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hns_pos : (0 : ℝ) < (n : ℝ) - s := by
    have : (s : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hsc.trans hcn
    linarith
  have ha : (0 : ℝ) < (c : ℝ) - s + 1 := by
    have : (s : ℝ) ≤ c := by exact_mod_cast hsc
    linarith
  have hb : (0 : ℝ) < (n : ℝ) - c := by
    have : (c : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hcn
    linarith
  rcases eq_or_lt_of_le hα0 with rfl | hα0_pos
  · rw [sElem_of_nonpos hn c s le_rfl, qElem_def]
    have harg1 : ((n : ℝ) * 1 - s) / ((n : ℝ) - s) = 1 := by
      field_simp [hns_pos.ne']
    rw [harg1, regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl, sub_self]
  · rcases eq_or_lt_of_le hα1 with rfl | hα1_lt
    · rw [sElem_one, qElem_def]
      have harg0 : ((n : ℝ) * ((s : ℝ) / n) - s) / ((n : ℝ) - s) = 0 := by
        field_simp [hn_pos.ne', hns_pos.ne']; ring
      rw [harg0, regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' _ le_rfl, sub_zero]
    · rw [sElem_of_pos n c s hα0_pos, qElem_def]
      have harg : ((n : ℝ) * (((s : ℝ) + ((n : ℝ) - s) *
          inverseRegularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) (1 - α)) / n) - s) /
          ((n : ℝ) - s) =
          inverseRegularizedIncompleteBeta ((c : ℝ) - s + 1) ((n : ℝ) - c) (1 - α) := by
        field_simp [hn_pos.ne', hns_pos.ne']
        ring
      rw [harg, regularizedIncompleteBeta_inverse ha hb (by linarith) (by linarith)]
      ring

/-- Boundary value `Q_n(c, c/n) = 1` for `1 ≤ n` and `0 ≤ c ≤ n - 1`. -/
lemma qMax_div_self {n : ℕ} (hn : 1 ≤ n) {c : ℤ} (hc0 : 0 ≤ c) (hcn : c ≤ (n : ℤ) - 1) :
    qMax n c ((c : ℝ) / n) = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnc_pos : (0 : ℝ) < (n : ℝ) - c := by
    have : (c : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hcn
    linarith
  apply le_antisymm (qMax_le_one n c _)
  have hval : qElem n c c ((c : ℝ) / n) = 1 := by
    rw [qElem_def]
    have h1 : (c : ℝ) - c + 1 = 1 := by ring
    have harg0 : ((n : ℝ) * ((c : ℝ) / n) - c) / ((n : ℝ) - c) = 0 := by
      field_simp [hn_pos.ne', hnc_pos.ne']; ring
    rw [harg0, h1, regularizedIncompleteBeta_eq_zero_of_nonpos one_ne_zero _ le_rfl, sub_zero]
  rw [← hval]
  exact qElem_le_qMax n hc0 le_rfl _

/-- Boundary value `Q_n(c, (c + 1)/n) = \alpha^\dagger(n - c - 1, n)` for `1 ≤ n` and
`0 ≤ c ≤ n - 1`. -/
lemma qMax_succ_div {n : ℕ} (hn : 1 ≤ n) {c : ℤ} (hc0 : 0 ≤ c) (hcn : c ≤ (n : ℤ) - 1) :
    qMax n c (((c : ℝ) + 1) / n) = alphaDag ((n : ℤ) - c - 1) n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let d : ℤ := (n : ℤ) - c - 1
  have hd0 : 0 ≤ d := by omega
  have hdn : d ≤ (n : ℤ) - 1 := by omega
  have hq0 : 0 ≤ (d : ℝ) / n := div_nonneg (by exact_mod_cast hd0) hn_pos.le
  have hqd : (n : ℝ) * ((d : ℝ) / n) ≤ d := by rw [mul_div_cancel₀ _ hn_pos.ne']
  have hc_eq : (n : ℤ) - d - 1 = c := by omega
  have harg : 1 - (d : ℝ) / n = ((c : ℝ) + 1) / n := by
    dsimp [d]; push_cast; field_simp [hn_pos.ne']; ring
  have hsub := qMax_sub_one_eq_regularizedIncompleteBeta hn hd0 hdn hq0 hqd
  rw [hc_eq, harg] at hsub
  rw [hsub, alphaDag_def]

/-- Left-inverse identity for Lemma 2 (`\label{thm:Qinv}`): for `1 ≤ n`, `0 ≤ c ≤ n - 1`, and
`p ∈ [c/n, (c + 1)/n]`, `S_n(c, Q_n(c, p)) = p`. -/
theorem sMax_qMax_eq {n : ℕ} (hn : 1 ≤ n) {c : ℤ} (hc0 : 0 ≤ c) (hcn : c ≤ (n : ℤ) - 1)
    {p : ℝ} (hp0 : (c : ℝ) / n ≤ p) (hp1 : p ≤ ((c : ℝ) + 1) / n) :
    sMax n c (qMax n c p) = p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp1' : p ≤ 1 :=
    hp1.trans ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : c + 1 ≤ n)))
  obtain ⟨s', hs'0, hs'c, hmax_eq⟩ := exists_qMax_eq n hc0 p
  set α' : ℝ := qMax n c p
  have hα'0 : 0 ≤ α' := qMax_nonneg n c p
  have hα'1 : α' ≤ 1 := qMax_le_one n c p
  apply le_antisymm
  · rw [sMax_le_iff n hc0]
    intro s'' hs''0 hs''c
    have hps'' : (s'' : ℝ) / n ≤ p :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hs''c) hn_pos.le).trans hp0
    have hq_le : qElem n c s'' p ≤ α' := qElem_le_qMax n hs''0 hs''c p
    rw [← qElem_sElem_eq hn hs''c hcn hα'0 hα'1] at hq_le
    have hanti := qElem_strictAntiOn hn hs''c hcn
    have hsElem_mem := sElem_mem_Icc hn hs''c hcn α'
    by_contra hlt
    have hgt : p < sElem n c s'' α' := lt_of_not_ge hlt
    exact (not_lt_of_ge hq_le) (hanti ⟨hps'', hp1'⟩ hsElem_mem hgt)
  · have hps' : (s' : ℝ) / n ≤ p :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hs'c) hn_pos.le).trans hp0
    have hrec : sElem n c s' (qMax n c p) = p := by
      change sElem n c s' α' = p
      rw [hmax_eq, sElem_qElem_eq hn hs'c hcn hps' hp1']
    rw [← hrec]
    exact sElem_le_sMax n hs'0 hs'c α'

/-- Strict antitonicity of `Q_n(c, ·)` on `[c/n, (c + 1)/n]` for `1 ≤ n` and `0 ≤ c ≤ n - 1`. -/
theorem strictAntiOn_qMax {n : ℕ} (hn : 1 ≤ n) {c : ℤ} (hc0 : 0 ≤ c) (hcn : c ≤ (n : ℤ) - 1) :
    StrictAntiOn (fun p ↦ qMax n c p) (Icc ((c : ℝ) / n) (((c : ℝ) + 1) / n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfun : (fun p ↦ qMax n c p) =
      fun p ↦ ((Finset.Icc (0 : ℤ) c).image (fun s ↦ qElem n c s p)).max'
        (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hc0)) :=
    funext fun p ↦ qMax_def_of_nonneg n hc0 p
  rw [hfun]
  refine strictAntiOn_finset_max' (Finset.nonempty_Icc.mpr hc0) fun s hs ↦ ?_
  have hsc := (Finset.mem_Icc.mp hs).2
  refine (qElem_strictAntiOn hn hsc hcn).mono fun p hp ↦ ?_
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hsc) hn_pos.le).trans hp.1,
    hp.2.trans ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : c + 1 ≤ n)))⟩

/-- Bijection property of `Q_n(c, ·)` on `[c/n, (c + 1)/n]` onto `[\alpha^\dagger(n - c - 1, n), 1]`
(Lemma 2, `\label{thm:Qinv}`). -/
theorem bijOn_qMax {n : ℕ} (hn : 1 ≤ n) {c : ℤ} (hc0 : 0 ≤ c) (hcn : c ≤ (n : ℤ) - 1) :
    BijOn (fun p ↦ qMax n c p) (Icc ((c : ℝ) / n) (((c : ℝ) + 1) / n))
      (Icc (alphaDag ((n : ℤ) - c - 1) n) 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hanti : StrictAntiOn (fun p ↦ qMax n c p) (Icc ((c : ℝ) / n) (((c : ℝ) + 1) / n)) :=
    strictAntiOn_qMax hn hc0 hcn
  have hcont : ContinuousOn (fun p ↦ qMax n c p) (Icc ((c : ℝ) / n) (((c : ℝ) + 1) / n)) := by
    have hfun : (fun p ↦ qMax n c p) =
        fun p ↦ ((Finset.Icc (0 : ℤ) c).image (fun s ↦ qElem n c s p)).max'
          (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr hc0)) :=
      funext fun p ↦ qMax_def_of_nonneg n hc0 p
    rw [hfun]
    exact (continuous_finset_max' (Finset.Icc (0 : ℤ) c) (Finset.nonempty_Icc.mpr hc0)
      fun s hs ↦ continuous_qElem (Finset.mem_Icc.mp hs).2 hcn).continuousOn
  have hle_dom : (c : ℝ) / n ≤ ((c : ℝ) + 1) / n :=
    div_le_div_of_nonneg_right (by linarith) hn_pos.le
  refine ⟨?_, hanti.injOn, ?_⟩
  · intro p hp
    have hlow : alphaDag ((n : ℤ) - c - 1) n ≤ qMax n c p := by
      rw [← qMax_succ_div hn hc0 hcn]
      exact hanti.antitoneOn hp ⟨hle_dom, le_rfl⟩ hp.2
    have hhigh : qMax n c p ≤ 1 := by
      rw [← qMax_div_self hn hc0 hcn]
      exact hanti.antitoneOn ⟨le_rfl, hle_dom⟩ hp hp.1
    exact ⟨hlow, hhigh⟩
  · intro α hα
    have hneg_cont : ContinuousOn (fun p ↦ -qMax n c p) (Icc ((c : ℝ) / n) (((c : ℝ) + 1) / n)) :=
      hcont.neg
    have hmem : -α ∈ Icc (-qMax n c ((c : ℝ) / n)) (-qMax n c (((c : ℝ) + 1) / n)) := by
      rw [qMax_div_self hn hc0 hcn, qMax_succ_div hn hc0 hcn]
      exact ⟨neg_le_neg hα.2, neg_le_neg hα.1⟩
    obtain ⟨p, hp, hval⟩ := intermediate_value_Icc hle_dom hneg_cont hmem
    exact ⟨p, hp, neg_inj.mp hval⟩

/-- Right-inverse identity for Lemma 2 (`\label{thm:Qinv}`): for `1 ≤ n`, `0 ≤ c ≤ n - 1`, and
`α ∈ [\alpha^\dagger(n - c - 1, n), 1]`, `Q_n(c, S_n(c, α)) = α` and
`S_n(c, α) ∈ [c/n, (c + 1)/n]`. -/
theorem qMax_sMax_eq {n : ℕ} (hn : 1 ≤ n) {c : ℤ} (hc0 : 0 ≤ c) (hcn : c ≤ (n : ℤ) - 1)
    {α : ℝ} (hα_low : alphaDag ((n : ℤ) - c - 1) n ≤ α) (hα_high : α ≤ 1) :
    sMax n c α ∈ Icc ((c : ℝ) / n) (((c : ℝ) + 1) / n) ∧ qMax n c (sMax n c α) = α := by
  obtain ⟨p, hp, hp_eq⟩ := (bijOn_qMax hn hc0 hcn).2.2 ⟨hα_low, hα_high⟩
  have hs_eq : sMax n c α = p := by
    rw [← hp_eq]
    exact sMax_qMax_eq hn hc0 hcn hp.1 hp.2
  rw [hs_eq]
  exact ⟨hp, hp_eq⟩

/-! ### Inverse of `fBound` on `0 ≤ d ≤ n - 1` (Proposition 1, `\label{prop:Inverse}`) -/

/-- Left-inverse identity for Proposition 1 (`\label{prop:Inverse}`, repaired for `0 ≤ d ≤ n - 1`):
`\tilde f_{f_{\bar q}(d, n)}(d, n) = \bar q` on `[0, (d + 1)/n]`. -/
theorem fTilde_fBound_eq {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hqd : q ≤ ((d : ℝ) + 1) / n) :
    fTilde (fBound q d n) d n = q := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha : (0 : ℝ) < (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := by exact_mod_cast hd0
    linarith
  have hb : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hdn
    linarith
  have hc0 : 0 ≤ (n : ℤ) - d - 1 := by omega
  have hcn : (n : ℤ) - d - 1 ≤ (n : ℤ) - 1 := by omega
  rcases eq_or_lt_of_le hq0 with rfl | hq0_pos
  · have hnd : (n : ℝ) * 0 ≤ d := by
      have : (0 : ℝ) ≤ d := by exact_mod_cast hd0
      linarith
    rw [fBound_of_ge hnd, regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' _ le_rfl, fTilde_zero]
  · by_cases hqd_le : q ≤ (d : ℝ) / n
    · have hnq : (n : ℝ) * q ≤ d := (le_div_iff₀' hn_pos).mp hqd_le
      have hq_lt1 : q < 1 := hqd_le.trans_lt (by
        rw [div_lt_one hn_pos]
        have : (d : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hdn
        linarith)
      have hf_eq : fBound q d n = regularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) q :=
        fBound_of_ge hnq
      have hf_le : fBound q d n ≤ alphaDag d n := by
        rw [hf_eq, alphaDag_def]
        exact regularizedIncompleteBeta_monotone _ _ hqd_le
      rw [fTilde_of_le_alphaDag hd0 hf_le, hf_eq,
        inverseRegularizedIncompleteBeta_regularizedIncompleteBeta ha hb hq0_pos hq_lt1]
    · have hqd_gt : (d : ℝ) / n < q := not_le.mp hqd_le
      have hdn_mem : (d : ℝ) / n ∈ Icc (0 : ℝ) (((d : ℝ) + 1) / n) :=
        ⟨div_nonneg (by exact_mod_cast hd0) hn_pos.le,
          div_le_div_of_nonneg_right (by linarith) hn_pos.le⟩
      have hq_mem : q ∈ Icc (0 : ℝ) (((d : ℝ) + 1) / n) := ⟨hq0, hqd⟩
      have hdag_eq : alphaDag d n = fBound ((d : ℝ) / n) d n := by
        rw [fBound_of_ge (by rw [mul_div_cancel₀ _ hn_pos.ne']), alphaDag_def]
      have hdag_lt : alphaDag d n < fBound q d n := by
        rw [hdag_eq]
        exact strictMonoOn_fBound hn hd0 hdn hdn_mem hq_mem hqd_gt
      have hfb_eq : fBound q d n = qMax n ((n : ℤ) - d - 1) (1 - q) := by
        rw [fBound_eq_qMax_of_lt hn hd0 hdn hq0]
        split_ifs with hle
        · have hq_eq : q = ((d : ℝ) + 1) / n :=
            le_antisymm hqd (by rw [div_le_iff₀' hn_pos]; linarith)
          subst hq_eq
          have h1 : fBound (((d : ℝ) + 1) / n) d n = 1 := fBound_of_le hle
          have hc_eq : (n : ℤ) - ((n : ℤ) - d - 1) - 1 = d := by omega
          have harg1 : 1 - ((d : ℝ) + 1) / n = (((n : ℤ) - d - 1 : ℤ) : ℝ) / n := by
            push_cast; field_simp [hn_pos.ne']; ring
          rw [harg1, qMax_div_self hn hc0 hcn]
        · rfl
      rw [fTilde_of_alphaDag_lt hd0 hdag_lt, hfb_eq]
      have hp0 : (((n : ℤ) - d - 1 : ℤ) : ℝ) / n ≤ 1 - q := by
        rw [div_le_iff₀ hn_pos]
        have h1 : (n : ℝ) * q ≤ (d : ℝ) + 1 := (le_div_iff₀' hn_pos).mp hqd
        push_cast; linarith
      have hp1 : 1 - q ≤ ((((n : ℤ) - d - 1 : ℤ) : ℝ) + 1) / n := by
        rw [le_div_iff₀ hn_pos]
        have h1 : (d : ℝ) < (n : ℝ) * q := (div_lt_iff₀' hn_pos).mp hqd_gt
        push_cast; linarith
      rw [sMax_qMax_eq hn hc0 hcn hp0 hp1]
      ring

/-- Right-inverse identity for Proposition 1 (`\label{prop:Inverse}`, repaired for `0 ≤ d ≤ n - 1`):
`f_{\tilde f_\alpha(d, n)}(d, n) = \alpha` and `\tilde f_\alpha(d, n) ∈ [0, (d + 1)/n]` for
`α ∈ [0, 1]`. -/
theorem fBound_fTilde_eq {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    fTilde α d n ∈ Icc (0 : ℝ) (((d : ℝ) + 1) / n) ∧ fBound (fTilde α d n) d n = α := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha : (0 : ℝ) < (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := by exact_mod_cast hd0
    linarith
  have hb : (0 : ℝ) < (n : ℝ) - d := by
    have : (d : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hdn
    linarith
  have hc0 : 0 ≤ (n : ℤ) - d - 1 := by omega
  have hcn : (n : ℤ) - d - 1 ≤ (n : ℤ) - 1 := by omega
  rcases eq_or_lt_of_le hα0 with rfl | hα0_pos
  · rw [fTilde_zero]
    have h0d : (n : ℝ) * 0 ≤ d := by
      have : (0 : ℝ) ≤ d := by exact_mod_cast hd0
      linarith
    exact ⟨⟨le_rfl, div_nonneg ha.le hn_pos.le⟩,
      by rw [fBound_of_ge h0d, regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' _ le_rfl]⟩
  · by_cases hle : α ≤ alphaDag d n
    · rw [fTilde_of_le_alphaDag hd0 hle]
      have hdag_lt1 : alphaDag d n < 1 := alphaDag_lt_one hn hd0 hdn
      have hα1_lt : α < 1 := hle.trans_lt hdag_lt1
      have hinv_mem := inverseRegularizedIncompleteBeta_mem_Ioo ha hb hα0_pos hα1_lt
      have hinv_le :
          inverseRegularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) α ≤ (d : ℝ) / n := by
        rw [inverseRegularizedIncompleteBeta_le_iff ha hb hα0_pos hα1_lt, ← alphaDag_def]
        exact hle
      have hinv_le' : inverseRegularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) α ≤
          ((d : ℝ) + 1) / n :=
        hinv_le.trans (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
      have hnq : (n : ℝ) * inverseRegularizedIncompleteBeta ((d : ℝ) + 1) ((n : ℝ) - d) α ≤ d :=
        (le_div_iff₀' hn_pos).mp hinv_le
      refine ⟨⟨hinv_mem.1.le, hinv_le'⟩, ?_⟩
      rw [fBound_of_ge hnq, regularizedIncompleteBeta_inverse ha hb hα0_pos hα1_lt]
    · have hdag_lt : alphaDag d n < α := not_le.mp hle
      rw [fTilde_of_alphaDag_lt hd0 hdag_lt]
      have hc_eq : (n : ℤ) - ((n : ℤ) - d - 1) - 1 = d := by omega
      have hs := qMax_sMax_eq hn hc0 hcn (hc_eq.symm ▸ hdag_lt.le) hα1
      have hlow : 0 ≤ 1 - sMax n ((n : ℤ) - d - 1) α := by
        have h1 : sMax n ((n : ℤ) - d - 1) α ≤ 1 :=
          hs.1.2.trans ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : n - d - 1 + 1 ≤ n)))
        linarith
      have hhigh : 1 - sMax n ((n : ℤ) - d - 1) α ≤ ((d : ℝ) + 1) / n := by
        have h1 : ((((n : ℤ) - d - 1 : ℤ) : ℝ) + 1) / n = 1 - (d : ℝ) / n := by
          push_cast; field_simp [hn_pos.ne']; ring
        have h2 : (((n : ℤ) - d - 1 : ℤ) : ℝ) / n = 1 - ((d : ℝ) + 1) / n := by
          push_cast; field_simp [hn_pos.ne']; ring
        linarith [hs.1.1, h2]
      refine ⟨⟨hlow, hhigh⟩, ?_⟩
      rw [fBound_eq_qMax_of_lt hn hd0 hdn hlow, sub_sub_cancel]
      split_ifs with hcase
      · have hq_eq : 1 - sMax n ((n : ℤ) - d - 1) α = ((d : ℝ) + 1) / n :=
          le_antisymm hhigh (by rw [div_le_iff₀' hn_pos]; linarith)
        have hs_eq : sMax n ((n : ℤ) - d - 1) α = (((n : ℤ) - d - 1 : ℤ) : ℝ) / n := by
          push_cast at *; linarith [show ((d : ℝ) + 1) / n + ((n : ℝ) - d - 1) / n = 1 by
            field_simp [hn_pos.ne']; ring]
        rw [← hs.2, hs_eq, qMax_div_self hn hc0 hcn]
      · exact hs.2

/-- Bijectivity of `fBound q d n` from `[0, (d + 1)/n]` onto `[0, 1]` for `1 ≤ n` and
`0 ≤ d ≤ n - 1` (Proposition 1, `\label{prop:Inverse}`, repaired). -/
theorem bijOn_fBound {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1) :
    BijOn (fun q ↦ fBound q d n) (Icc 0 (((d : ℝ) + 1) / n)) (Icc 0 1) := by
  refine ⟨fun q _ ↦ ⟨fBound_nonneg q d n, fBound_le_one q d n⟩,
    (strictMonoOn_fBound hn hd0 hdn).injOn, fun α hα ↦ ?_⟩
  obtain ⟨hmem, heq⟩ := fBound_fTilde_eq hn hd0 hdn hα.1 hα.2
  exact ⟨fTilde α d n, hmem, heq⟩

/-- Strict monotonicity of `fTilde α d n` on `α ∈ [0, 1]` for `1 ≤ n` and `0 ≤ d ≤ n - 1`. -/
theorem strictMonoOn_fTilde {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1) :
    StrictMonoOn (fun α ↦ fTilde α d n) (Icc 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  obtain ⟨hm₁, heq₁⟩ := fBound_fTilde_eq hn hd0 hdn hα₁.1 hα₁.2
  obtain ⟨hm₂, heq₂⟩ := fBound_fTilde_eq hn hd0 hdn hα₂.1 hα₂.2
  by_contra hnot
  have hle : fTilde α₂ d n ≤ fTilde α₁ d n := not_lt.mp hnot
  have hfb := (strictMonoOn_fBound hn hd0 hdn).monotoneOn hm₂ hm₁ hle
  rw [heq₂, heq₁] at hfb
  exact not_lt_of_ge hfb hlt

/-- Monotonicity of `fTilde α d n` on `α ∈ [0, 1]` for `1 ≤ n` and `0 ≤ d ≤ n - 1`. -/
theorem monotoneOn_fTilde {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1) :
    MonotoneOn (fun α ↦ fTilde α d n) (Icc 0 1) :=
  (strictMonoOn_fTilde hn hd0 hdn).monotoneOn

/-- On the entire domain `q ∈ [0, 1]`, `\tilde f_{f_{\bar q}(d, n)}(d, n) ≤ \bar q` for
`0 ≤ d ≤ n - 1` (`main.tex:410`). -/
theorem fTilde_fBound_le {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1)
    {q : ℝ} (hq0 : 0 ≤ q) :
    fTilde (fBound q d n) d n ≤ q := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hqd : q ≤ ((d : ℝ) + 1) / n
  · rw [fTilde_fBound_eq hn hd0 hdn hq0 hqd]
  · have hgt : ((d : ℝ) + 1) / n < q := not_le.mp hqd
    have hle : (d : ℝ) ≤ (n : ℝ) * q - 1 := by
      have := (div_lt_iff₀' hn_pos).mp hgt
      linarith
    rw [fBound_of_le hle, fTilde_one hn hd0 hdn]
    exact hgt.le

/-- Monotone threshold inversion (`main.tex:418-420`): for `0 ≤ d ≤ n - 1` and `α, q ∈ [0, 1]`,
`α ≤ fBound q d n → fTilde α d n ≤ q`. -/
theorem alpha_le_fBound_iff {n : ℕ} (hn : 1 ≤ n) {d : ℤ} (hd0 : 0 ≤ d) (hdn : d ≤ (n : ℤ) - 1)
    {α q : ℝ} (hα0 : 0 ≤ α) (hq0 : 0 ≤ q) (h : α ≤ fBound q d n) :
    fTilde α d n ≤ q := by
  have h1 : fTilde α d n ≤ fTilde (fBound q d n) d n :=
    monotoneOn_fTilde hn hd0 hdn ⟨hα0, h.trans (fBound_le_one q d n)⟩
      ⟨fBound_nonneg q d n, fBound_le_one q d n⟩ h
  exact h1.trans (fTilde_fBound_le hn hd0 hdn hq0)

/-- Counterexample refuting `prop:Inverse` (`main.tex:343-348`) at the endpoint `d = n`: for every
`n ≥ 1`, `fBound q n n = 0` identically on `[0, 1]`, so `q ↦ fBound q n n` is neither strictly
increasing nor bijective on `[0, (n + 1)/n]`. -/
theorem prop_Inverse_d_eq_n_false {n : ℕ} (hn : 1 ≤ n) :
    fBound 0 (n : ℤ) n = 0 ∧
    fBound 1 (n : ℤ) n = 0 ∧
    ¬ StrictMonoOn (fun q ↦ fBound q (n : ℤ) n) (Icc 0 (((n : ℝ) + 1) / n)) ∧
    ¬ BijOn (fun q ↦ fBound q (n : ℤ) n) (Icc 0 (((n : ℝ) + 1) / n)) (Icc 0 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (((n : ℝ) + 1) / n) :=
    ⟨le_rfl, div_nonneg (by positivity) hn_pos.le⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) (((n : ℝ) + 1) / n) :=
    ⟨zero_le_one, (one_le_div hn_pos).mpr (by linarith)⟩
  have h0 : fBound 0 (n : ℤ) n = 0 := fBound_self zero_le_one n
  have h1 : fBound 1 (n : ℤ) n = 0 := fBound_self le_rfl n
  refine ⟨h0, h1, fun hmono ↦ ?_, fun hbij ↦ ?_⟩
  · have hlt := hmono h0_mem h1_mem zero_lt_one
    linarith [h0, h1]
  · have hinj : (0 : ℝ) = 1 := hbij.injOn h0_mem h1_mem (by rw [h0, h1])
    norm_num at hinj

end Papers.arxiv_2212_12558
