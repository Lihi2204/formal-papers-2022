module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v2), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2204_10982.Defs
public import TauCeti.InformationTheory.KullbackLeibler.Finite

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import TauCeti.InformationTheory.KullbackLeibler.Projection

/-!
# Real-Valued Information Functionals for Finite-Alphabet Distributions

Real-valued Shannon entropy, conditional entropy, mutual information, conditional mutual
information, and Kullback–Leibler divergence on finite `PMF`s, bridged to `PaperLib` and
`TauCeti` information-theoretic functionals.

## Main declarations

- `entropy`, `condEntropy`, `mutualInfo`, `condMutualInfo`, `klDivReal`.
- `condEntropy_eq_condEntropyRVReal`, `condMutualInfo_eq_condMutualInfoRVReal`,
  `klDivReal_eq_toReal_klDiv`, `mutualInfo_map_le`, `condMutualInfo_eq_zero_iff`,
  `klDivReal_eq_zero_iff_of_ac`, `klDivReal_convex_comb`.

## Source correspondence

- `CAD-PID.tex` (Section 1 and Section 2 information-theoretic
  identities).

## Formalization Notes

- None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

/-- Uniform logarithmic bound `|p log(p / (q r))| ≤ -p log p` on `0 ≤ p ≤ min q r ≤ 1`. -/
lemma abs_mul_log_div_mul_le_negMulLog {p q r : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) (hpr : p ≤ r) (hr1 : r ≤ 1) :
    |p * Real.log (p / (q * r))| ≤ Real.negMulLog p := by
  rcases hp0.eq_or_lt with rfl | hp
  · simp
  · have hq : 0 < q := lt_of_lt_of_le hp hpq
    have hr : 0 < r := lt_of_lt_of_le hp hpr
    have hqr_pos : 0 < q * r := mul_pos hq hr
    have hqr_le1 : q * r ≤ 1 := (mul_le_mul hq1 hr1 hr.le zero_le_one).trans_eq (one_mul 1)
    have hp2_le : p * p ≤ q * r := mul_le_mul hpq hpr hp.le hq.le
    have hlow : Real.log p ≤ Real.log (p / (q * r)) :=
      Real.log_le_log hp ((le_div_iff₀ hqr_pos).2 (mul_le_of_le_one_right hp.le hqr_le1))
    have hhigh : Real.log (p / (q * r)) ≤ -Real.log p := by
      rw [← Real.log_inv]
      refine Real.log_le_log (div_pos hp hqr_pos) ?_
      rw [div_le_iff₀ hqr_pos, inv_mul_eq_div, le_div_iff₀ hp]
      exact hp2_le
    have habs : |Real.log (p / (q * r))| ≤ -Real.log p := abs_le.2 ⟨by linarith, hhigh⟩
    rw [abs_mul, abs_of_pos hp]
    simpa [Real.negMulLog, neg_mul] using mul_le_mul_of_nonneg_left habs hp.le

/-- Joint continuity of `x ↦ f x * log(f x / (g x * h x))` whenever
`0 ≤ f x ≤ min(g x, h x) ≤ 1`. -/
lemma continuous_mul_log_div_mul {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hf0 : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hfh : ∀ x, f x ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    Continuous (fun x ↦ f x * Real.log (f x / (g x * h x))) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases (hf0 x₀).eq_or_lt with h0 | hpos
  · rw [ContinuousAt, ← h0, zero_mul]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun x ↦ abs_mul_log_div_mul_le_negMulLog (hf0 x) (hfg x) (hg1 x) (hfh x) (hh1 x)) ?_
    have hc : ContinuousAt (fun x ↦ Real.negMulLog (f x)) x₀ :=
      (Real.continuous_negMulLog.comp hf).continuousAt
    rw [ContinuousAt, ← h0, Real.negMulLog_zero] at hc
    simpa [Real.negMulLog_eq_neg] using hc
  · have hg0 : g x₀ ≠ 0 := (lt_of_lt_of_le hpos (hfg x₀)).ne'
    have hh0 : h x₀ ≠ 0 := (lt_of_lt_of_le hpos (hfh x₀)).ne'
    fun_prop (disch := positivity)

/-- Joint continuity of `x ↦ f x * log(f x / g x)` whenever `0 ≤ f x ≤ g x ≤ 1`. -/
lemma continuous_mul_log_div {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    Continuous (fun x ↦ f x * Real.log (f x / g x)) := by
  simpa using continuous_mul_log_div_mul hf hg continuous_const hf0 hfg hg1
    (fun x ↦ (hfg x).trans (hg1 x)) (fun _ ↦ le_rfl)

section EntropyAndMI

private lemma shannonEntropyReal_pmf {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) :
    shannonEntropyReal p.toMeasure = pmfShannonEntropyReal p := by
  rw [pmfShannonEntropyReal_def, shannonEntropyReal_def]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg Real.negMulLog (prob_eq_toMeasure_real p a)

private lemma shannonEntropyReal_pmf_map {α β : Type*} [Fintype β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (f : α → β) (hf : Measurable f) :
    shannonEntropyReal (p.toMeasure.map f) = pmfShannonEntropyReal (p.map f) := by
  have hmap : p.toMeasure.map f = (p.map f).toMeasure := PMF.toMeasure_map f p hf
  rw [hmap, shannonEntropyReal_pmf]

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Real-valued Shannon entropy `H(p) = ∑ a, -p(a) log p(a)` of `p : PMF α`. -/
def entropy (p : PMF α) : ℝ := pmfShannonEntropyReal p

lemma entropy_def (p : PMF α) : entropy p = ∑ a : α, Real.negMulLog (prob p a) := rfl

lemma entropy_nonneg (p : PMF α) : 0 ≤ entropy p := pmfShannonEntropyReal_nonneg p

lemma entropy_le_log_card (p : PMF α) : entropy p ≤ Real.log (Fintype.card α) :=
  pmfShannonEntropyReal_le_log_card p

@[fun_prop]
lemma continuous_entropy : Continuous (fun p : PMF α ↦ entropy p) := by
  simp_rw [entropy_def]
  exact continuous_iff_continuousAt.2 fun _ ↦
    tendsto_sum_univ fun a ↦ (Real.continuous_negMulLog.comp (continuous_prob a)).continuousAt

lemma entropy_map_le (p : PMF α) (f : α → β) : entropy (p.map f) ≤ entropy p :=
  pmfShannonEntropyReal_map_le p f

lemma entropy_strictConcave {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {p q : PMF α} (hpq : p ≠ q) :
    (1 - t) * entropy p + t * entropy q < entropy (pmfConvexComb t ht0.le ht1.le p q) := by
  classical
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : α, prob p a₀ ≠ prob q a₀ := by
    by_contra hall
    push Not at hall
    exact hpq (pmf_ext_prob hall)
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hmem : a₀ ∈ (Finset.univ : Finset α) := Finset.mem_univ a₀
  have hle : ∀ a ∈ (Finset.univ : Finset α),
      (1 - t) * Real.negMulLog (prob p a) + t * Real.negMulLog (prob q a) ≤
        Real.negMulLog (prob (pmfConvexComb t ht0.le ht1.le p q) a) := fun a _ ↦ by
    rw [prob_pmfConvexComb]
    exact Real.strictConcaveOn_negMulLog.concaveOn.2 (prob_nonneg p a) (prob_nonneg q a)
      h1t.le ht0.le (by ring)
  have hlt : (1 - t) * Real.negMulLog (prob p a₀) + t * Real.negMulLog (prob q a₀) <
      Real.negMulLog (prob (pmfConvexComb t ht0.le ht1.le p q) a₀) := by
    rw [prob_pmfConvexComb]
    exact Real.strictConcaveOn_negMulLog.2 (prob_nonneg p a₀) (prob_nonneg q a₀) ha₀
      h1t ht0 (by ring)
  have hsum := Finset.sum_lt_sum hle ⟨a₀, hmem, hlt⟩
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← entropy_def] at hsum
  exact hsum

lemma entropy_convex_comb_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p q : PMF α) :
    (1 - t) * entropy p + t * entropy q ≤ entropy (pmfConvexComb t ht0 ht1 p q) := by
  rcases eq_or_ne p q with rfl | hpq
  · have hcc : pmfConvexComb t ht0 ht1 p p = p := pmf_ext_prob fun a ↦ by
      rw [prob_pmfConvexComb]; ring
    rw [hcc]; linarith
  · rcases ht0.eq_or_lt with rfl | ht0'
    · have hcc : pmfConvexComb 0 le_rfl ht1 p q = p := pmf_ext_prob fun a ↦ by
        rw [prob_pmfConvexComb]; ring
      rw [hcc]; ring_nf; rfl
    · rcases ht1.eq_or_lt with rfl | ht1'
      · have hcc : pmfConvexComb 1 ht0 le_rfl p q = q := pmf_ext_prob fun a ↦ by
          rw [prob_pmfConvexComb]; ring
        rw [hcc]; ring_nf; rfl
      · exact (entropy_strictConcave ht0' ht1' hpq).le

/-- Real-valued conditional Shannon entropy `H(A | B)` for a joint `PMF (α × β)`. -/
def condEntropy (p : PMF (α × β)) : ℝ :=
  ∑ b : β, ∑ a : α, prob p (a, b) * Real.log (prob (p.map Prod.snd) b / prob p (a, b))

lemma condEntropy_def (p : PMF (α × β)) :
    condEntropy p =
      ∑ b : β, ∑ a : α, prob p (a, b) * Real.log (prob (p.map Prod.snd) b / prob p (a, b)) := rfl

/-- Bridge connecting `condEntropy` to `InformationTheory.condEntropyRVReal`. -/
theorem condEntropy_eq_condEntropyRVReal [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF (α × β)) :
    condEntropy p = condEntropyRVReal Prod.fst Prod.snd p.toMeasure := by
  rw [condEntropy_def, condEntropyRVReal_def, show p.toMeasure.map (fun ω : α × β ↦ (ω.1, ω.2)) =
      p.toMeasure from Measure.map_id, condEntropyReal_def]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [prob_eq_toMeasure_real p (a, b), Measure.snd,
    prob_map_eq_toMeasure_real p Prod.snd measurable_snd b]

lemma condEntropy_nonneg (p : PMF (α × β)) : 0 ≤ condEntropy p := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  rw [condEntropy_eq_condEntropyRVReal]
  exact condEntropyRVReal_nonneg Prod.fst Prod.snd p.toMeasure

lemma condEntropy_eq_joint_sub (p : PMF (α × β)) :
    condEntropy p = entropy p - entropy (p.map Prod.snd) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  rw [condEntropy_eq_condEntropyRVReal, condEntropyRVReal_def,
    show p.toMeasure.map (fun ω : α × β ↦ (ω.1, ω.2)) = p.toMeasure from Measure.map_id]
  have h := shannonEntropyReal_eq_snd_add_condEntropyReal p.toMeasure
  have h1 : shannonEntropyReal p.toMeasure = entropy p := shannonEntropyReal_pmf p
  have h2 : shannonEntropyReal p.toMeasure.snd = entropy (p.map Prod.snd) := by
    rw [Measure.snd, shannonEntropyReal_pmf_map p Prod.snd measurable_snd, entropy]
  linarith

@[fun_prop]
lemma continuous_condEntropy : Continuous (fun p : PMF (α × β) ↦ condEntropy p) := by
  simp_rw [condEntropy_eq_joint_sub]; fun_prop

lemma condEntropy_le_entropy_fst (p : PMF (α × β)) :
    condEntropy p ≤ entropy (p.map Prod.fst) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  rw [condEntropy_eq_condEntropyRVReal]
  have h := condEntropyRVReal_le_shannonEntropyRVReal (P := p.toMeasure)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
  refine h.trans_eq ?_
  rw [shannonEntropyRVReal_def, shannonEntropyReal_pmf_map p Prod.fst measurable_fst, entropy]

/-- Real-valued mutual information `I(A; B) = H(A) + H(B) - H(A, B)` for `p : PMF (α × β)`. -/
def mutualInfo (p : PMF (α × β)) : ℝ :=
  entropy (p.map Prod.fst) + entropy (p.map Prod.snd) - entropy p

lemma mutualInfo_def (p : PMF (α × β)) :
    mutualInfo p = entropy (p.map Prod.fst) + entropy (p.map Prod.snd) - entropy p := rfl

@[fun_prop]
lemma continuous_mutualInfo : Continuous (fun p : PMF (α × β) ↦ mutualInfo p) := by
  simp_rw [mutualInfo_def]; fun_prop

lemma mutualInfo_eq_sub_condEntropy (p : PMF (α × β)) :
    mutualInfo p = entropy (p.map Prod.fst) - condEntropy p := by
  rw [mutualInfo_def, condEntropy_eq_joint_sub]; ring

lemma mutualInfo_comm (p : PMF (α × β)) :
    mutualInfo (p.map Prod.swap) = mutualInfo p := by
  classical
  have h1 : (p.map Prod.swap).map Prod.fst = p.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have h2 : (p.map Prod.swap).map Prod.snd = p.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have h3 : entropy (p.map Prod.swap) = entropy p := by
    rw [entropy, entropy, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hswap : prob (p.map Prod.swap) (b, a) = prob p (a, b) := by
      simpa using prob_map_injective p Prod.swap_injective (a, b)
    rw [prob_def, prob_def] at hswap
    rw [hswap]
  rw [mutualInfo_def, mutualInfo_def, h1, h2, h3]; ring

lemma mutualInfo_nonneg (p : PMF (α × β)) : 0 ≤ mutualInfo p := by
  linarith [mutualInfo_eq_sub_condEntropy p, condEntropy_le_entropy_fst p]

lemma mutualInfo_le_entropy_fst (p : PMF (α × β)) : mutualInfo p ≤ entropy (p.map Prod.fst) := by
  linarith [mutualInfo_eq_sub_condEntropy p, condEntropy_nonneg p]

lemma mutualInfo_le_entropy_snd (p : PMF (α × β)) : mutualInfo p ≤ entropy (p.map Prod.snd) := by
  rw [← mutualInfo_comm p]
  refine (mutualInfo_le_entropy_fst (p.map Prod.swap)).trans_eq ?_
  rw [PMF.map_comp]; rfl

lemma mutualInfo_le_min_log_card (p : PMF (α × β)) :
    mutualInfo p ≤ Real.log (min (Fintype.card α) (Fintype.card β)) := by
  rcases le_total (Fintype.card α) (Fintype.card β) with h | h
  · have hle : (Fintype.card α : ℝ) ≤ Fintype.card β := Nat.cast_le.2 h
    rw [min_eq_left hle]
    exact (mutualInfo_le_entropy_fst p).trans (entropy_le_log_card _)
  · have hle : (Fintype.card β : ℝ) ≤ Fintype.card α := Nat.cast_le.2 h
    rw [min_eq_right hle]
    exact (mutualInfo_le_entropy_snd p).trans (entropy_le_log_card _)

private lemma mutualInfo_map_id_right (q : PMF (α × β)) (h : β → γ) :
    mutualInfo (q.map (Prod.map id h)) ≤ mutualInfo q := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace γ := ⊤
  have hh : Measurable h := measurable_of_finite h
  have hidh : Measurable (Prod.map (id : α → α) h) :=
    measurable_fst.prodMk (hh.comp measurable_snd)
  rw [mutualInfo_eq_sub_condEntropy, mutualInfo_eq_sub_condEntropy]
  have hfst : (q.map (Prod.map id h)).map Prod.fst = q.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have hmap : q.toMeasure.map (Prod.map (id : α → α) h) = (q.map (Prod.map id h)).toMeasure :=
    PMF.toMeasure_map (Prod.map (id : α → α) h) q hidh
  have hce : condEntropy q ≤ condEntropy (q.map (Prod.map id h)) := by
    rw [condEntropy_eq_condEntropyRVReal, condEntropy_eq_condEntropyRVReal,
      condEntropyRVReal_def, condEntropyRVReal_def, ← hmap,
      Measure.map_map (measurable_fst.prodMk measurable_snd) hidh]
    exact condEntropyRVReal_le_comp_right measurable_fst.aemeasurable measurable_snd.aemeasurable hh
  rw [hfst]
  linarith

/-- Data processing inequality for mutual information: `I(f(A); g(B)) ≤ I(A; B)`. -/
lemma mutualInfo_map_le {α' β' : Type*} [Fintype α'] [Fintype β']
    (p : PMF (α × β)) (f : α → α') (g : β → β') :
    mutualInfo (p.map (Prod.map f g)) ≤ mutualInfo p := by
  have hcomp : p.map (Prod.map f g) =
      (((p.map (Prod.map id g)).map Prod.swap).map (Prod.map id f)).map Prod.swap := by
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  rw [hcomp, mutualInfo_comm]
  refine (mutualInfo_map_id_right ((p.map (Prod.map id g)).map Prod.swap) f).trans ?_
  rw [mutualInfo_comm]
  exact mutualInfo_map_id_right p g

lemma mutualInfo_eq_klDiv_prod (p : PMF (α × β)) :
    mutualInfo p = ∑ x : α × β, prob p x *
      Real.log (prob p x / (prob (p.map Prod.fst) x.1 * prob (p.map Prod.snd) x.2)) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have hmi := toReal_mutualInfo_eq p.toMeasure
  have he1 : shannonEntropyReal p.toMeasure.fst = entropy (p.map Prod.fst) := by
    rw [Measure.fst, shannonEntropyReal_pmf_map p Prod.fst measurable_fst, entropy]
  have he2 : shannonEntropyReal p.toMeasure.snd = entropy (p.map Prod.snd) := by
    rw [Measure.snd, shannonEntropyReal_pmf_map p Prod.snd measurable_snd, entropy]
  have he12 : shannonEntropyReal p.toMeasure = entropy p := shannonEntropyReal_pmf p
  rw [mutualInfo_def, ← he1, ← he2, ← he12, ← hmi, InformationTheory.mutualInfo_def]
  have hnu : ∀ x : α × β, (p.toMeasure.fst.prod p.toMeasure.snd) {x} ≠ 0 →
      (p.toMeasure.fst.prod p.toMeasure.snd).real {x} =
        prob (p.map Prod.fst) x.1 * prob (p.map Prod.snd) x.2 := fun ⟨a, b⟩ _ ↦ by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod, Measure.fst, Measure.snd,
      prob_map_eq_toMeasure_real p Prod.fst measurable_fst a,
      prob_map_eq_toMeasure_real p Prod.snd measurable_snd b]
  have hac : p.toMeasure ≪ p.toMeasure.fst.prod p.toMeasure.snd :=
    (klDiv_ne_top_iff.1 (InformationTheory.mutualInfo_def p.toMeasure ▸
      mutualInfo_ne_top_of_fintype p.toMeasure)).1
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (f := llr p.toMeasure (p.toMeasure.fst.prod p.toMeasure.snd))
      (μ := p.toMeasure) Integrable.of_finite]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  simp only [smul_eq_mul, prob_eq_toMeasure_real p (a, b)]
  by_cases h0 : prob p (a, b) = 0
  · simp [h0]
  · have hpos : p.toMeasure {(a, b)} ≠ 0 :=
      fun h ↦ h0 (by simp [← prob_eq_toMeasure_real p (a, b), Measure.real, h])
    have hprod_ne : (p.toMeasure.fst.prod p.toMeasure.snd) {(a, b)} ≠ 0 := fun h ↦ hpos (hac h)
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ (a, b) hprod_ne (measure_ne_top _ _),
      prob_eq_toMeasure_real p (a, b), hnu (a, b) hprod_ne]

/-- Real-valued conditional mutual information `I(A; B | C)` for `p : PMF (α × β × γ)`. -/
def condMutualInfo (p : PMF (α × β × γ)) : ℝ :=
  condEntropy (p.map fun x ↦ (x.1, x.2.2)) + condEntropy (p.map fun x ↦ (x.2.1, x.2.2)) -
    condEntropy (p.map fun x ↦ ((x.1, x.2.1), x.2.2))

lemma condMutualInfo_def (p : PMF (α × β × γ)) :
    condMutualInfo p =
      condEntropy (p.map fun x ↦ (x.1, x.2.2)) + condEntropy (p.map fun x ↦ (x.2.1, x.2.2)) -
        condEntropy (p.map fun x ↦ ((x.1, x.2.1), x.2.2)) := rfl

@[fun_prop]
lemma continuous_condMutualInfo : Continuous (fun p : PMF (α × β × γ) ↦ condMutualInfo p) := by
  simp_rw [condMutualInfo_def]; fun_prop

/-- Bridge connecting `condMutualInfo` to `InformationTheory.condMutualInfoRVReal`. -/
theorem condMutualInfo_eq_condMutualInfoRVReal [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (p : PMF (α × β × γ)) :
    condMutualInfo p =
      condMutualInfoRVReal Prod.fst (fun x ↦ x.2.1) (fun x ↦ x.2.2) p.toMeasure := by
  rw [condMutualInfo_def, condMutualInfoRVReal_def,
    condEntropy_eq_condEntropyRVReal, condEntropy_eq_condEntropyRVReal,
    condEntropy_eq_condEntropyRVReal]
  have m1 : Measurable (fun x : α × β × γ ↦ (x.1, x.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have m2 : Measurable (fun x : α × β × γ ↦ (x.2.1, x.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  have m12 : Measurable (fun x : α × β × γ ↦ ((x.1, x.2.1), x.2.2)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have h1 : p.toMeasure.map (fun x : α × β × γ ↦ (x.1, x.2.2)) =
      (p.map fun x : α × β × γ ↦ (x.1, x.2.2)).toMeasure :=
    PMF.toMeasure_map (fun x : α × β × γ ↦ (x.1, x.2.2)) p m1
  have h2 : p.toMeasure.map (fun x : α × β × γ ↦ (x.2.1, x.2.2)) =
      (p.map fun x : α × β × γ ↦ (x.2.1, x.2.2)).toMeasure :=
    PMF.toMeasure_map (fun x : α × β × γ ↦ (x.2.1, x.2.2)) p m2
  have h12 : p.toMeasure.map (fun x : α × β × γ ↦ ((x.1, x.2.1), x.2.2)) =
      (p.map fun x : α × β × γ ↦ ((x.1, x.2.1), x.2.2)).toMeasure :=
    PMF.toMeasure_map (fun x : α × β × γ ↦ ((x.1, x.2.1), x.2.2)) p m12
  rw [condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def, ← h1, ← h2, ← h12,
    Measure.map_map (measurable_fst.prodMk measurable_snd) m1,
    Measure.map_map (measurable_fst.prodMk measurable_snd) m2,
    Measure.map_map (measurable_fst.prodMk measurable_snd) m12]; rfl

lemma condMutualInfo_nonneg (p : PMF (α × β × γ)) : 0 ≤ condMutualInfo p := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace γ := ⊤
  rw [condMutualInfo_eq_condMutualInfoRVReal]
  exact condMutualInfoRVReal_nonneg measurable_fst.aemeasurable
    (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable

lemma condMutualInfo_eq_zero_iff (p : PMF (α × β × γ)) :
    condMutualInfo p = 0 ↔ ∀ a b c,
      prob p (a, b, c) * prob (p.map fun x ↦ x.2.2) c =
        prob (p.map fun x ↦ (x.1, x.2.2)) (a, c) *
          prob (p.map fun x ↦ (x.2.1, x.2.2)) (b, c) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace γ := ⊤
  rw [condMutualInfo_eq_condMutualInfoRVReal]
  refine (condMutualInfoRVReal_eq_zero_iff measurable_fst.aemeasurable
    (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable).trans ?_
  refine forall₃_congr fun a b c ↦ ?_
  have s123 : (Prod.fst ⁻¹' {a} ∩ ((fun x : α × β × γ ↦ x.2.1) ⁻¹' {b} ∩
      (fun x : α × β × γ ↦ x.2.2) ⁻¹' {c}) : Set (α × β × γ)) = {(a, b, c)} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
  have s13 : (Prod.fst ⁻¹' {a} ∩ (fun x : α × β × γ ↦ x.2.2) ⁻¹' {c} : Set (α × β × γ)) =
      (fun x : α × β × γ ↦ (x.1, x.2.2)) ⁻¹' {(a, c)} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
  have s23 : ((fun x : α × β × γ ↦ x.2.1) ⁻¹' {b} ∩
      (fun x : α × β × γ ↦ x.2.2) ⁻¹' {c} : Set (α × β × γ)) =
      (fun x : α × β × γ ↦ (x.2.1, x.2.2)) ⁻¹' {(b, c)} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
  have hm1 : p.toMeasure.real ((fun x : α × β × γ ↦ x.2.2) ⁻¹' {c}) =
      prob (p.map fun x ↦ x.2.2) c := by
    rw [Measure.real, ← Measure.map_apply (measurable_of_finite _) (measurableSet_singleton c),
      ← Measure.real]
    exact prob_map_eq_toMeasure_real p (fun x : α × β × γ ↦ x.2.2) (measurable_of_finite _) c
  have hm13 : p.toMeasure.real ((fun x : α × β × γ ↦ (x.1, x.2.2)) ⁻¹' {(a, c)}) =
      prob (p.map fun x ↦ (x.1, x.2.2)) (a, c) := by
    rw [Measure.real, ← Measure.map_apply (measurable_of_finite _) (measurableSet_singleton (a, c)),
      ← Measure.real]
    exact prob_map_eq_toMeasure_real p (fun x : α × β × γ ↦ (x.1, x.2.2))
      (measurable_of_finite _) (a, c)
  have hm23 : p.toMeasure.real ((fun x : α × β × γ ↦ (x.2.1, x.2.2)) ⁻¹' {(b, c)}) =
      prob (p.map fun x ↦ (x.2.1, x.2.2)) (b, c) := by
    rw [Measure.real, ← Measure.map_apply (measurable_of_finite _) (measurableSet_singleton (b, c)),
      ← Measure.real]
    exact prob_map_eq_toMeasure_real p (fun x : α × β × γ ↦ (x.2.1, x.2.2))
      (measurable_of_finite _) (b, c)
  simp only [Function.comp_def]
  rw [s123, s13, s23, prob_eq_toMeasure_real p (a, b, c), hm1, hm13, hm23]

lemma condMutualInfo_le_condEntropy_left (p : PMF (α × β × γ)) :
    condMutualInfo p ≤ condEntropy (p.map fun x ↦ (x.1, x.2.2)) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace γ := ⊤
  have m1 : Measurable (fun x : α × β × γ ↦ (x.1, x.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hmap : p.toMeasure.map (fun x : α × β × γ ↦ (x.1, x.2.2)) =
      (p.map fun x : α × β × γ ↦ (x.1, x.2.2)).toMeasure :=
    PMF.toMeasure_map (fun x : α × β × γ ↦ (x.1, x.2.2)) p m1
  rw [condMutualInfo_eq_condMutualInfoRVReal, condEntropy_eq_condEntropyRVReal,
    condEntropyRVReal_def, ← hmap, Measure.map_map (measurable_fst.prodMk measurable_snd) m1]
  change condMutualInfoRVReal Prod.fst (fun x ↦ x.2.1) (fun x ↦ x.2.2) p.toMeasure ≤
    condEntropyRVReal Prod.fst (fun x ↦ x.2.2) p.toMeasure
  have h := condMutualInfoRVReal_eq_cond_sub (P := p.toMeasure) measurable_fst.aemeasurable
    (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable
  have hnn := condEntropyRVReal_nonneg Prod.fst
    (fun x : α × β × γ ↦ (x.2.1, x.2.2)) p.toMeasure
  change condMutualInfoRVReal Prod.fst (fun x ↦ x.2.1) (fun x ↦ x.2.2) p.toMeasure =
    condEntropyRVReal Prod.fst (fun x ↦ x.2.2) p.toMeasure -
      condEntropyRVReal Prod.fst (fun x ↦ (x.2.1, x.2.2)) p.toMeasure at h
  linarith

lemma condMutualInfo_le_entropy_left (p : PMF (α × β × γ)) :
    condMutualInfo p ≤ entropy (p.map Prod.fst) := by
  refine (condMutualInfo_le_condEntropy_left p).trans ?_
  refine (condEntropy_le_entropy_fst _).trans_eq ?_
  rw [PMF.map_comp]; rfl

lemma condMutualInfo_comm (p : PMF (α × β × γ)) :
    condMutualInfo (p.map fun x ↦ (x.2.1, x.1, x.2.2)) = condMutualInfo p := by
  classical
  rw [condMutualInfo_def, condMutualInfo_def]
  have m1 : (p.map fun x : α × β × γ ↦ (x.2.1, x.1, x.2.2)).map (fun x ↦ (x.1, x.2.2)) =
      p.map (fun x ↦ (x.2.1, x.2.2)) := by rw [PMF.map_comp]; rfl
  have m2 : (p.map fun x : α × β × γ ↦ (x.2.1, x.1, x.2.2)).map (fun x ↦ (x.2.1, x.2.2)) =
      p.map (fun x ↦ (x.1, x.2.2)) := by rw [PMF.map_comp]; rfl
  have m3 : condEntropy ((p.map fun x : α × β × γ ↦ (x.2.1, x.1, x.2.2)).map
      (fun x ↦ ((x.1, x.2.1), x.2.2))) = condEntropy (p.map fun x ↦ ((x.1, x.2.1), x.2.2)) := by
    rw [condEntropy_eq_joint_sub, condEntropy_eq_joint_sub]
    have hm : ((p.map fun x : α × β × γ ↦ (x.2.1, x.1, x.2.2)).map
        (fun x ↦ ((x.1, x.2.1), x.2.2))).map Prod.snd =
        (p.map fun x : α × β × γ ↦ ((x.1, x.2.1), x.2.2)).map Prod.snd := by
      rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
    have hj : entropy ((p.map fun x : α × β × γ ↦ (x.2.1, x.1, x.2.2)).map
        (fun x ↦ ((x.1, x.2.1), x.2.2))) = entropy (p.map fun x ↦ ((x.1, x.2.1), x.2.2)) := by
      let g1 : α × β × γ → (β × α) × γ := fun x ↦ ((x.2.1, x.1), x.2.2)
      let g2 : α × β × γ → (α × β) × γ := fun x ↦ ((x.1, x.2.1), x.2.2)
      have hg1 : Function.Injective g1 :=
        fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h ↦ by simp only [g1, Prod.mk.injEq] at h; aesop
      have hg2 : Function.Injective g2 :=
        fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h ↦ by simp only [g2, Prod.mk.injEq] at h; aesop
      have he1 : entropy ((p.map fun x : α × β × γ ↦ (x.2.1, x.1, x.2.2)).map
          (fun x ↦ ((x.1, x.2.1), x.2.2))) = entropy p := by
        rw [PMF.map_comp, entropy_def, entropy_def]
        refine (Fintype.sum_bijective g1 ⟨hg1, fun ⟨⟨b, a⟩, c⟩ ↦ ⟨(a, b, c), rfl⟩⟩
          (fun x ↦ Real.negMulLog (prob p x))
          (fun z ↦ Real.negMulLog (prob (p.map g1) z)) fun x ↦ ?_).symm
        rw [prob_map_injective p hg1 x]
      have he2 : entropy (p.map fun x ↦ ((x.1, x.2.1), x.2.2)) = entropy p := by
        rw [entropy_def, entropy_def]
        refine (Fintype.sum_bijective g2 ⟨hg2, fun ⟨⟨a, b⟩, c⟩ ↦ ⟨(a, b, c), rfl⟩⟩
          (fun x ↦ Real.negMulLog (prob p x))
          (fun z ↦ Real.negMulLog (prob (p.map g2) z)) fun x ↦ ?_).symm
        rw [prob_map_injective p hg2 x]
      exact he1.trans he2.symm
    rw [hm, hj]
  rw [m1, m2, m3]; ring

lemma condMutualInfo_le_entropy_snd (p : PMF (α × β × γ)) :
    condMutualInfo p ≤ entropy (p.map fun x ↦ x.2.1) := by
  rw [← condMutualInfo_comm p]
  refine (condMutualInfo_le_entropy_left _).trans_eq ?_
  rw [PMF.map_comp]; rfl

lemma condMutualInfo_le_min_log_card (p : PMF (α × β × γ)) :
    condMutualInfo p ≤ Real.log (min (Fintype.card α) (Fintype.card β)) := by
  rcases le_total (Fintype.card α) (Fintype.card β) with h | h
  · have hle : (Fintype.card α : ℝ) ≤ Fintype.card β := Nat.cast_le.2 h
    rw [min_eq_left hle]
    exact (condMutualInfo_le_entropy_left p).trans (entropy_le_log_card _)
  · have hle : (Fintype.card β : ℝ) ≤ Fintype.card α := Nat.cast_le.2 h
    rw [min_eq_right hle]
    exact (condMutualInfo_le_entropy_snd p).trans (entropy_le_log_card _)

/-- Relative entropy (KL divergence) `D(p ‖ q) = ∑ a, p(a) log(p(a) / q(a))` for `p, q : PMF α`. -/
def klDivReal (p q : PMF α) : ℝ := ∑ a : α, prob p a * Real.log (prob p a / prob q a)

lemma klDivReal_def (p q : PMF α) :
    klDivReal p q = ∑ a : α, prob p a * Real.log (prob p a / prob q a) := rfl

/-- Bridge connecting `klDivReal` to `(InformationTheory.klDiv p.toMeasure q.toMeasure).toReal`. -/
theorem klDivReal_eq_toReal_klDiv [MeasurableSpace α] [MeasurableSingletonClass α]
    {p q : PMF α} (hac : ∀ a, prob q a = 0 → prob p a = 0) :
    klDivReal p q = (klDiv p.toMeasure q.toMeasure).toReal := by
  have hac_meas : p.toMeasure ≪ q.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
    rw [p.toMeasure_apply_eq_zero_iff hs, Set.disjoint_right]
    rw [q.toMeasure_apply_eq_zero_iff hs, Set.disjoint_right] at hs0
    intro a has hap
    have hqa0 : prob q a = 0 := (prob_eq_zero_iff q a).2 (not_not.1 (hs0 has))
    exact hap ((prob_eq_zero_iff p a).1 (hac a hqa0))
  rw [toReal_klDiv_of_measure_eq hac_meas (by simp),
    integral_fintype (f := llr p.toMeasure q.toMeasure) (μ := p.toMeasure) Integrable.of_finite,
    klDivReal_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_eq_mul, prob_eq_toMeasure_real p a]
  by_cases ha : prob p a = 0
  · simp [ha]
  · have hqa0 : q.toMeasure {a} ≠ 0 := by
      intro h
      apply ha
      apply hac a
      rw [prob_eq_zero_iff]
      simpa [q.toMeasure_apply_singleton a (measurableSet_singleton a)] using h
    rw [Measure.llr_eq_log_real_div_real_singleton p.toMeasure q.toMeasure a hqa0
      (measure_ne_top _ _), prob_eq_toMeasure_real p a, prob_eq_toMeasure_real q a]

lemma klDivReal_self (p : PMF α) : klDivReal p p = 0 := by
  rw [klDivReal_def]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : prob p a = 0
  · simp [ha]
  · rw [div_self ha, Real.log_one, mul_zero]

private lemma sum_prob_support_eq_one (p q : PMF α) (hac : ∀ a, prob q a = 0 → prob p a = 0) :
    ∑ a ∈ Finset.univ.filter (fun x : α ↦ 0 < prob q x), prob p a = 1 := by
  classical
  rw [← sum_prob_eq_one p]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
  rw [Finset.mem_filter, not_and, not_lt] at ha
  exact hac a (le_antisymm (ha (Finset.mem_univ a)) (prob_nonneg q a))

lemma klDivReal_nonneg_of_ac (p q : PMF α) (hac : ∀ a, prob q a = 0 → prob p a = 0) :
    0 ≤ klDivReal p q := by
  classical
  let s : Finset α := Finset.univ.filter fun a : α ↦ 0 < prob q a
  have hsq : ∑ a ∈ s, prob q a = 1 := sum_prob_support_eq_one q q fun _ h ↦ h
  have hsp : ∑ a ∈ s, prob p a = 1 := sum_prob_support_eq_one p q hac
  have hsne : s.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    simp [hem] at hsq
  have hls := sum_mul_log_div_le (s := s) hsne (fun a _ ↦ prob_nonneg p a)
    (fun a ha ↦ (Finset.mem_filter.1 ha).2)
  rw [hsp, hsq, div_one, Real.log_one, mul_zero] at hls
  refine hls.trans_eq ?_
  rw [klDivReal_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
  rw [Finset.mem_filter, not_and, not_lt] at ha
  have hp0 := hac a (le_antisymm (ha (Finset.mem_univ a)) (prob_nonneg q a))
  simp [hp0]

lemma klDivReal_eq_zero_iff_of_ac (p q : PMF α) (hac : ∀ a, prob q a = 0 → prob p a = 0) :
    klDivReal p q = 0 ↔ p = q := by
  classical
  refine ⟨fun h ↦ pmf_ext_prob fun a ↦ ?_, fun h ↦ h ▸ klDivReal_self p⟩
  let s : Finset α := Finset.univ.filter fun x : α ↦ 0 < prob q x
  have hsq : ∑ x ∈ s, prob q x = 1 := sum_prob_support_eq_one q q fun _ hx ↦ hx
  have hsp : ∑ x ∈ s, prob p x = 1 := sum_prob_support_eq_one p q hac
  have hsne : s.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    simp [hem] at hsq
  have hsum_eq : (∑ x ∈ s, prob p x) * Real.log ((∑ x ∈ s, prob p x) / ∑ x ∈ s, prob q x) =
      ∑ x ∈ s, prob p x * Real.log (prob p x / prob q x) := by
    rw [hsp, hsq, div_one, Real.log_one, mul_zero, ← h, klDivReal_def]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    rw [Finset.mem_filter, not_and, not_lt] at hx
    simp [hac x (le_antisymm (hx (Finset.mem_univ x)) (prob_nonneg q x))]
  have hprop := (sum_mul_log_div_eq_iff (s := s) hsne (fun x _ ↦ prob_nonneg p x)
    (fun x hx ↦ (Finset.mem_filter.1 hx).2)).1 hsum_eq
  by_cases ha : a ∈ s
  · have hpa := hprop a ha
    rw [hsq, hsp, mul_one, mul_one] at hpa
    exact hpa
  · rw [Finset.mem_filter, not_and, not_lt] at ha
    have hqa : prob q a = 0 := le_antisymm (ha (Finset.mem_univ a)) (prob_nonneg q a)
    rw [hqa, hac a hqa]

lemma klDivReal_convex_comb (p₁ p₂ q₁ q₂ : PMF α) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hac₁ : ∀ a, prob q₁ a = 0 → prob p₁ a = 0)
    (hac₂ : ∀ a, prob q₂ a = 0 → prob p₂ a = 0) :
    klDivReal (pmfConvexComb t ht0 ht1 p₁ p₂) (pmfConvexComb t ht0 ht1 q₁ q₂) ≤
      (1 - t) * klDivReal p₁ q₁ + t * klDivReal p₂ q₂ := by
  have hterm : ∀ a : α, prob (pmfConvexComb t ht0 ht1 p₁ p₂) a *
      Real.log (prob (pmfConvexComb t ht0 ht1 p₁ p₂) a /
        prob (pmfConvexComb t ht0 ht1 q₁ q₂) a) ≤
      (1 - t) * (prob p₁ a * Real.log (prob p₁ a / prob q₁ a)) +
        t * (prob p₂ a * Real.log (prob p₂ a / prob q₂ a)) := fun a ↦ by
    rw [prob_pmfConvexComb, prob_pmfConvexComb]
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
    rcases h1t.eq_or_lt with h1t0 | h1t_pos
    · have ht_eq : t = 1 := by linarith
      subst ht_eq; simp
    rcases ht0.eq_or_lt with rfl | ht_pos
    · simp
    by_cases hq₁ : prob q₁ a = 0
    · have hp₁ := hac₁ a hq₁
      simp only [hq₁, hp₁, mul_zero, zero_add]
      by_cases hq₂ : prob q₂ a = 0
      · simp [hq₂, hac₂ a hq₂]
      · rw [mul_div_mul_left _ _ ht_pos.ne']; ring_nf; exact le_rfl
    · by_cases hq₂ : prob q₂ a = 0
      · have hp₂ := hac₂ a hq₂
        simp only [hq₂, hp₂, mul_zero, add_zero]
        rw [mul_div_mul_left _ _ h1t_pos.ne']; ring_nf; exact le_rfl
      · have hq₁_pos : 0 < prob q₁ a := lt_of_le_of_ne (prob_nonneg q₁ a) (Ne.symm hq₁)
        have hq₂_pos : 0 < prob q₂ a := lt_of_le_of_ne (prob_nonneg q₂ a) (Ne.symm hq₂)
        have hpers := mul_klFun_div_add_le
          (x₁ := (1 - t) * prob p₁ a) (x₂ := t * prob p₂ a)
          (y₁ := (1 - t) * prob q₁ a) (y₂ := t * prob q₂ a)
          (mul_nonneg h1t (prob_nonneg p₁ a)) (mul_nonneg ht0 (prob_nonneg p₂ a))
          (mul_pos h1t_pos hq₁_pos) (mul_pos ht_pos hq₂_pos)
        have hy_pos : 0 < (1 - t) * prob q₁ a + t * prob q₂ a :=
          add_pos (mul_pos h1t_pos hq₁_pos) (mul_pos ht_pos hq₂_pos)
        rw [klFun_apply, klFun_apply, klFun_apply] at hpers
        have hl : ((1 - t) * prob q₁ a + t * prob q₂ a) *
            (((1 - t) * prob p₁ a + t * prob p₂ a) / ((1 - t) * prob q₁ a + t * prob q₂ a) *
              Real.log (((1 - t) * prob p₁ a + t * prob p₂ a) /
                ((1 - t) * prob q₁ a + t * prob q₂ a)) -
              ((1 - t) * prob p₁ a + t * prob p₂ a) / ((1 - t) * prob q₁ a + t * prob q₂ a) + 1) =
            ((1 - t) * prob p₁ a + t * prob p₂ a) *
              Real.log (((1 - t) * prob p₁ a + t * prob p₂ a) /
                ((1 - t) * prob q₁ a + t * prob q₂ a)) -
              ((1 - t) * prob p₁ a + t * prob p₂ a) +
              ((1 - t) * prob q₁ a + t * prob q₂ a) := by
          field_simp [hy_pos.ne']
        have hr₁ : (1 - t) * prob q₁ a *
            ((1 - t) * prob p₁ a / ((1 - t) * prob q₁ a) *
              Real.log ((1 - t) * prob p₁ a / ((1 - t) * prob q₁ a)) -
              (1 - t) * prob p₁ a / ((1 - t) * prob q₁ a) + 1) =
            (1 - t) * (prob p₁ a * Real.log (prob p₁ a / prob q₁ a)) -
              (1 - t) * prob p₁ a + (1 - t) * prob q₁ a := by
          have h1 : (1 - t) * prob q₁ a ≠ 0 := (mul_pos h1t_pos hq₁_pos).ne'
          rw [mul_div_mul_left _ _ h1t_pos.ne']
          field_simp [hq₁_pos.ne']
        have hr₂ : t * prob q₂ a *
            (t * prob p₂ a / (t * prob q₂ a) *
              Real.log (t * prob p₂ a / (t * prob q₂ a)) -
              t * prob p₂ a / (t * prob q₂ a) + 1) =
            t * (prob p₂ a * Real.log (prob p₂ a / prob q₂ a)) -
              t * prob p₂ a + t * prob q₂ a := by
          have h2 : t * prob q₂ a ≠ 0 := (mul_pos ht_pos hq₂_pos).ne'
          rw [mul_div_mul_left _ _ ht_pos.ne']
          field_simp [hq₂_pos.ne']
        linarith [hl, hr₁, hr₂, hpers]
  rw [klDivReal_def, klDivReal_def, klDivReal_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ hterm a

end EntropyAndMI

end Papers.arxiv_2204_10982
