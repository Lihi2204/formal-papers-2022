/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Alireza Aghasi, Themistoklis Charalambous, "Distributed Constraint-Coupled Optimization
   over Lossy Networks", arXiv:2208.14116, https://arxiv.org/abs/2208.14116. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Mohammadreza Doostmohammadian, Usman A. Khan, Alireza Aghasi,
  and Themistoklis Charalambous
Title: Distributed Constraint-Coupled Optimization over Lossy Networks
Source: arXiv:2208.14116 (v1), https://arxiv.org/abs/2208.14116
Copyright: Copyright (c) 2022 The Author(s).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
The source work is provided without warranties (see Section 5 of the CC BY 4.0 license).
Modifications: Adapted (AI-generated Lean 4 formalization) from arXiv:2208.14116 (v1).
Notice of non-endorsement: Neither the authors nor the licensor endorse this formalization.
-/

public import PaperLib.Probability.Percolation.PhaseDichotomy

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bond Percolation, Bidirectional Packet Drops, and Uniform Connectivity

This module formalizes the bond-percolation background and packet-drop uniform-connectivity theory
of `arXiv:2208.14116v1` (*Distributed Constraint-Coupled Optimization over Lossy Networks*,
Sections 2.1 and 4):

1. **Critical link-removal probability and Definition 1**: `bondRemovalCritProb`, vertex
   independence on connected countable graphs, and the two-sided Kolmogorov phase transition
   (`bondRemoval_supercritical_no_infCluster` and `bondRemoval_subcritical_infCluster`).
2. **Table 1 (`tab_perc`) threshold formulas**: `squareGridThreshold`, `erdosRenyiThreshold`,
   `smallWorldThreshold`, `hurwitzZetaSeries`, and `scaleFreeThreshold` (with positivity and
   unit-interval bounds).
3. **Bidirectional link-removal probability Eq. `eq_pl`**: `linkRemovalProb p_d = 2 * p_d - p_d ^ 2`
   and exact pushforward laws (`map_bidirectionalLink_bernoulliHomMeasure` and
   `map_unionBidirectionalLink_bernoulliHomMeasure`) from independent directional packet drops.
4. **Theorem 2 (`thm_drop` / Eq. `eq_B*`)**: drop-rate equivalence
   $1 - \sqrt{1 - p_c} < p_d < 1 \iff p_c < 2p_d - p_d^2 < 1$, existence of $B \in \mathbb{N}$
   with $(2p_d - p_d^2)^{B+1} < p_c$, infinite-graph supercritical percolation of the $(B+1)$-step
   and single-step random networks, and asymptotic connectivity of finite connected graphs.
5. **Repaired Corollary 1 (`repaired_corollary_1`) and Remark 2**: uniform-connectivity percolation
   under $B \ge B_0 (B^* + 1) - 1$ (and $B \ge (B_0 + 1)(B^* + 1) - 1$) and heterogeneous
   drop-rate stochastic domination (`remark_2_heterogeneous_drop_rates`). The counterexample to the
   unrepaired $B \ge B_0 B^*$ bound on the infinite binary tree is proved in
   `Papers/arxiv-2208.14116/PercolationCounterexample.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2208_14116

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-! ### 1. Critical Link-Removal Probability and Definition 1 -/

section DefinitionOne

variable {V : Type*} (G : SimpleGraph V)

/-- Critical link-removal probability $p_c = 1 - p_{c,\mathrm{bond}}(G, v) \in [0, 1]$ from
Definition 1: removing links independently with probability $p > p_c$ destroys the infinite
connected component almost surely, while $p < p_c$ preserves an infinite component almost surely.
-/
noncomputable def bondRemovalCritProb (v : V) : ℝ :=
  1 - G.bondCritProb v

/-- Definitional unfolding of `bondRemovalCritProb`. -/
lemma bondRemovalCritProb_def (v : V) :
    bondRemovalCritProb G v = 1 - G.bondCritProb v :=
  rfl

/-- For every graph $G$ and vertex $v$, `bondRemovalCritProb G v ∈ [0, 1]`. -/
theorem bondRemovalCritProb_mem_Icc (v : V) :
    bondRemovalCritProb G v ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := G.bondCritProb_mem_Icc v
  exact ⟨by linarith [bondRemovalCritProb_def G v], by linarith [bondRemovalCritProb_def G v]⟩

variable {G}

/-- On a connected countable graph, `bondRemovalCritProb` is independent of the base vertex. -/
theorem bondRemovalCritProb_eq [Countable V] (hconn : G.Connected) (u v : V) :
    bondRemovalCritProb G u = bondRemovalCritProb G v := by
  rw [bondRemovalCritProb_def, bondRemovalCritProb_def, G.bondCritProb_eq hconn u v]

/-- **Definition 1 (supercritical link removal)**: on a countable connected graph $G$ with
critical link-removal probability $p_c = \mathrm{bondRemovalCritProb}\, G\, v_0$, if links are
removed independently with probability $p > p_c$ (so retained with probability $1 - p$), there is
no infinite connected component with probability `1`. -/
theorem bondRemoval_supercritical_no_infCluster [Countable V] (hconn : G.Connected) {v₀ : V}
    {p : unitInterval} (hp : bondRemovalCritProb G v₀ < (p : ℝ)) :
    (G.bondMeasure (σ p)).real G.bondGlobalInfEvent = 0 := by
  have hlt : ((σ p : unitInterval) : ℝ) < G.bondCritProb v₀ := by
    rw [unitInterval.coe_symm_eq]
    linarith [bondRemovalCritProb_def G v₀]
  exact G.bondMeasure_real_bondGlobalInfEvent_eq_zero_of_lt_bondCritProb hconn hlt

/-- **Definition 1 (subcritical link removal)**: on a countable connected graph $G$ with critical
link-removal probability $p_c = \mathrm{bondRemovalCritProb}\, G\, v_0$, if links are removed
independently with probability $p < p_c$ (so retained with probability $1 - p$), an infinite
connected component exists with probability `1`. -/
theorem bondRemoval_subcritical_infCluster [Countable V] (hconn : G.Connected) {v₀ : V}
    {p : unitInterval} (hp : (p : ℝ) < bondRemovalCritProb G v₀) :
    (G.bondMeasure (σ p)).real G.bondGlobalInfEvent = 1 := by
  have hlt : G.bondCritProb v₀ < ((σ p : unitInterval) : ℝ) := by
    rw [unitInterval.coe_symm_eq]
    linarith [bondRemovalCritProb_def G v₀]
  exact G.bondMeasure_real_bondGlobalInfEvent_eq_one_of_bondCritProb_lt hconn hlt

end DefinitionOne

/-! ### 2. Table 1: Bond-Percolation Threshold Formulas -/

section TableOne

/-- Square-grid bond-percolation threshold $p_c = 0.5$ (`Table 1`). -/
noncomputable def squareGridThreshold : ℝ := 1 / 2

/-- Erdős–Rényi bond-percolation threshold $p_c = 1 / \langle \mathcal{N} \rangle$ (`Table 1`). -/
noncomputable def erdosRenyiThreshold (meanDeg : ℝ) : ℝ := 1 / meanDeg

/-- Small-World ($m = 1$) bond-percolation threshold
$\frac{-2\theta - 1 + \sqrt{4\theta^2 + 12\theta + 1}}{4\theta}$ (`Table 1`). -/
noncomputable def smallWorldThreshold (theta : ℝ) : ℝ :=
  (-2 * theta - 1 + Real.sqrt (4 * theta ^ 2 + 12 * theta + 1)) / (4 * theta)

/-- Unreduced Hurwitz zeta series $\zeta(s, a) = \sum_{n=0}^{\infty} (n + a)^{-s}$ for $s > 1$
and $a > 0$. -/
noncomputable def hurwitzZetaSeries (s a : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + a) ^ (-s)

/-- Scale-Free bond-percolation threshold
$\frac{\zeta(\sigma - 1, \mathcal{N}_m)}{\zeta(\sigma - 2, \mathcal{N}_m) -
\zeta(\sigma - 1, \mathcal{N}_m)}$ (`Table 1`). -/
noncomputable def scaleFreeThreshold (minDeg sigma : ℝ) : ℝ :=
  hurwitzZetaSeries (sigma - 1) minDeg /
    (hurwitzZetaSeries (sigma - 2) minDeg - hurwitzZetaSeries (sigma - 1) minDeg)

/-- Positivity of the Erdős–Rényi threshold for positive mean degree. -/
theorem erdosRenyiThreshold_pos {meanDeg : ℝ} (hmean : 0 < meanDeg) :
    0 < erdosRenyiThreshold meanDeg :=
  one_div_pos.mpr hmean

/-- For $\theta > 0$, the Small-World threshold lies strictly in $(0, 1)$. -/
theorem smallWorldThreshold_mem_Ioo {theta : ℝ} (htheta : 0 < theta) :
    0 < smallWorldThreshold theta ∧ smallWorldThreshold theta < 1 := by
  have h1 : (2 * theta + 1) ^ 2 < 4 * theta ^ 2 + 12 * theta + 1 := by nlinarith
  have h2 : 4 * theta ^ 2 + 12 * theta + 1 < (6 * theta + 1) ^ 2 := by nlinarith
  have hs1 : 2 * theta + 1 < Real.sqrt (4 * theta ^ 2 + 12 * theta + 1) :=
    Real.lt_sqrt_of_sq_lt h1
  have hs2 : Real.sqrt (4 * theta ^ 2 + 12 * theta + 1) < 6 * theta + 1 :=
    (Real.sqrt_lt' (by positivity)).mpr h2
  have hden : 0 < 4 * theta := by positivity
  refine ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

private lemma summable_hurwitzZetaSeries {s a : ℝ} (hs : 1 < s) (ha : 0 < a) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + a) ^ (-s)) := by
  rw [← summable_nat_add_iff 1]
  have hmaj : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ s)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hs).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hmaj
  rw [Real.rpow_neg (by positivity), inv_le_inv₀ (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith)

/-- For minimum degree $\mathcal{N}_m \ge 1$ and power-law exponent $\sigma > 3$, the Scale-Free
threshold formula is strictly positive. -/
theorem scaleFreeThreshold_pos {minDeg sigma : ℝ} (hmin : 1 ≤ minDeg) (hsigma : 3 < sigma) :
    0 < scaleFreeThreshold minDeg sigma := by
  have ha : 0 < minDeg := by linarith
  have hsum1 : Summable (fun n : ℕ ↦ ((n : ℝ) + minDeg) ^ (-(sigma - 1))) :=
    summable_hurwitzZetaSeries (by linarith) ha
  have hsum2 : Summable (fun n : ℕ ↦ ((n : ℝ) + minDeg) ^ (-(sigma - 2))) :=
    summable_hurwitzZetaSeries (by linarith) ha
  have hnum : 0 < hurwitzZetaSeries (sigma - 1) minDeg := by
    rw [hurwitzZetaSeries]
    exact hsum1.tsum_pos (fun n ↦ by positivity) 0 (by
      rw [Nat.cast_zero, zero_add]; exact Real.rpow_pos_of_pos ha _)
  have hlt : hurwitzZetaSeries (sigma - 1) minDeg < hurwitzZetaSeries (sigma - 2) minDeg := by
    rw [hurwitzZetaSeries, hurwitzZetaSeries]
    refine hsum1.tsum_lt_tsum (fun n ↦ ?_) (i := 1) ?_ hsum2
    · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    · exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num; linarith) (by linarith)
  exact div_pos hnum (sub_pos.mpr hlt)

end TableOne

/-! ### 3. Bidirectional Packet-Drop Link Model (Eq. `eq_pl`) -/

section BidirectionalPacketDrops

/-- Effective undirected link-removal probability $p_l = 2 p_d - p_d^2 = 1 - (1 - p_d)^2$ under
independent bidirectional packet drops of rate $p_d$ (`Eq. eq_pl`). -/
def linkRemovalProb (p_d : ℝ) : ℝ :=
  2 * p_d - p_d ^ 2

/-- Algebraic factorization $2 p_d - p_d^2 = 1 - (1 - p_d)^2$ (`Eq. eq_pl`). -/
theorem linkRemovalProb_eq (p_d : ℝ) :
    linkRemovalProb p_d = 1 - (1 - p_d) ^ 2 := by
  rw [linkRemovalProb]; ring

/-- For $p_d \in [0, 1]$, `linkRemovalProb p_d` lies in $[0, 1]$. -/
theorem linkRemovalProb_mem_Icc {p_d : ℝ} (hp : p_d ∈ Set.Icc (0 : ℝ) 1) :
    linkRemovalProb p_d ∈ Set.Icc (0 : ℝ) 1 := by
  rw [linkRemovalProb_eq]
  have h0 : 0 ≤ 1 - p_d := sub_nonneg.mpr hp.2
  have h1 : 1 - p_d ≤ 1 := sub_le_self 1 hp.1
  have hsq0 : 0 ≤ (1 - p_d) ^ 2 := sq_nonneg _
  have hsq1 : (1 - p_d) ^ 2 ≤ 1 := by nlinarith
  exact ⟨sub_nonneg.mpr hsq1, sub_le_self 1 hsq0⟩

/-- `unitInterval`-valued bidirectional link-removal probability $p_l = 2 p_d - p_d^2$. -/
def linkRemovalUnit (p_d : unitInterval) : unitInterval :=
  ⟨linkRemovalProb p_d, linkRemovalProb_mem_Icc p_d.2⟩

@[simp]
theorem coe_linkRemovalUnit (p_d : unitInterval) :
    (linkRemovalUnit p_d : ℝ) = 2 * p_d - p_d ^ 2 :=
  rfl

/-- Over $B + 1$ independent rounds of bidirectional packet drops, the link-removal probability
over the union graph $\mathcal{G}_B$ is $p_l^{B + 1} = (2 p_d - p_d^2)^{B + 1}$. -/
def unionLinkRemovalUnit (p_d : unitInterval) (B : ℕ) : unitInterval :=
  ⟨(linkRemovalProb p_d) ^ (B + 1),
    ⟨pow_nonneg (linkRemovalProb_mem_Icc p_d.2).1 _,
      pow_le_one₀ (linkRemovalProb_mem_Icc p_d.2).1 (linkRemovalProb_mem_Icc p_d.2).2⟩⟩

@[simp]
theorem coe_unionLinkRemovalUnit (p_d : unitInterval) (B : ℕ) :
    (unionLinkRemovalUnit p_d B : ℝ) = (2 * p_d - p_d ^ 2) ^ (B + 1) :=
  rfl

/-- Single-step common-knowledge bidirectional link survival indicator on `G.edgeSet × Bool → Bool`:
link `e` survives iff both directed transmissions `(e, true)` and `(e, false)` are delivered. -/
def bidirectionalLink {V : Type*} (G : SimpleGraph V) (ω : G.edgeSet × Bool → Bool)
    (e : G.edgeSet) : Bool :=
  ω (e, true) && ω (e, false)

/-- $(B + 1)$-step union bidirectional link survival indicator on
`G.edgeSet × Fin (B + 1) × Bool → Bool`: link `e` is active in $\mathcal{G}_B = \bigcup_{t=0}^B
\mathcal{G}(t)$ iff at least one step $t \in \mathrm{Fin}(B + 1)$ delivers both directions. -/
def unionBidirectionalLink {V : Type*} (G : SimpleGraph V) (B : ℕ)
    (ω : G.edgeSet × Fin (B + 1) × Bool → Bool) (e : G.edgeSet) : Bool :=
  decide (∃ t : Fin (B + 1), ω (e, t, true) = true ∧ ω (e, t, false) = true)

/-- Pushing forward a probability measure on `Bool` with `{true}` mass `q` gives
`bernoulliMeasure true false q`. -/
theorem measure_bool_eq_bernoulliMeasure (ν : Measure Bool) [IsProbabilityMeasure ν]
    (q : unitInterval) (hq : ν.real {true} = (q : ℝ)) :
    ν = bernoulliMeasure true false q := by
  classical
  have htrue : ν {true} = bernoulliMeasure true false q {true} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν {true}),
      ← ENNReal.ofReal_toReal (measure_ne_top (bernoulliMeasure true false q) {true})]
    change ENNReal.ofReal (ν.real {true}) =
      ENNReal.ofReal ((bernoulliMeasure true false q).real {true})
    rw [hq, measureReal_def,
      bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)]
    simp
  have hfalse : ν {false} = bernoulliMeasure true false q {false} := by
    have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
    rw [hcompl, measure_compl (measurableSet_singleton true) (measure_ne_top ν _),
      measure_compl (measurableSet_singleton true) (measure_ne_top _ _),
      measure_univ, measure_univ, htrue]
  ext s _
  have hs : s = (if true ∈ s then {true} else ∅) ∪ (if false ∈ s then {false} else ∅) := by
    ext b; cases b <;> simp
  have hdisj : Disjoint (if true ∈ s then ({true} : Set Bool) else ∅)
      (if false ∈ s then ({false} : Set Bool) else ∅) := by
    split_ifs <;> simp
  have hm1 : MeasurableSet (if true ∈ s then ({true} : Set Bool) else ∅) := by
    split_ifs <;> simp
  have hm2 : MeasurableSet (if false ∈ s then ({false} : Set Bool) else ∅) := by
    split_ifs <;> simp
  rw [hs, measure_union hdisj hm2, measure_union hdisj hm2]
  congr 1 <;> split_ifs <;> simp [htrue, hfalse]

/-- Pulling back a `bernoulliProdMeasure` along an injection `g : α → β` yields the induced
`bernoulliProdMeasure`. -/
theorem map_precomp_bernoulliProdMeasure {α β : Type*} {g : α → β}
    (hg : Function.Injective g) (p : β → unitInterval) :
    (bernoulliProdMeasure p).map (fun η a ↦ η (g a)) = bernoulliProdMeasure (fun a ↦ p (g a)) := by
  let S : Set β := Set.range g
  let e : α ≃ S := Equiv.ofInjective g hg
  let em : (S → Bool) ≃ᵐ (α → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e.symm
  have hcomp : (fun η : β → Bool ↦ fun a : α ↦ η (g a)) = em ∘ S.domRestrict := by
    ext η a; simp [em, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, e]; rfl
  rw [hcomp, ← Measure.map_map em.measurable
    (Measurable.of_eval fun x : S ↦ measurable_pi_apply x.1),
    map_domRestrict_bernoulliProdMeasure]
  have hp_eq : (fun i : S ↦ p i.1) = fun i : S ↦ p (g (e.symm i)) := by
    ext i
    have hi : g (e.symm i) = i.1 := Equiv.apply_ofInjective_symm hg i
    rw [hi]
  rw [hp_eq]
  exact map_piCongrLeft_bernoulliProdMeasure (fun a : α ↦ p (g a)) e.symm

private lemma map_fiber_bernoulliHomMeasure {V κ : Type*} [Finite κ] (G : SimpleGraph V)
    (q_d : unitInterval) (pred : (κ → Bool) → Bool) (q : unitInterval)
    (hq : ((bernoulliHomMeasure κ q_d).map pred).real {true} = (q : ℝ)) :
    (bernoulliHomMeasure (G.edgeSet × κ) q_d).map
        (fun ω : G.edgeSet × κ → Bool ↦ fun e : G.edgeSet ↦ pred (fun k ↦ ω (e, k))) =
      G.bondMeasure q := by
  have hcomp :
      (fun ω : G.edgeSet × κ → Bool ↦ fun e : G.edgeSet ↦ pred (fun k ↦ ω (e, k))) =
        (fun (η : G.edgeSet → (κ → Bool)) e ↦ pred (η e)) ∘
          (MeasurableEquiv.curry G.edgeSet κ Bool) :=
    rfl
  have hm1 : Measurable (fun (η : G.edgeSet → (κ → Bool)) e ↦ pred (η e)) :=
    Measurable.of_eval fun e ↦ (measurable_of_countable pred).comp (measurable_pi_apply e)
  rw [hcomp, ← Measure.map_map hm1 (MeasurableEquiv.curry G.edgeSet κ Bool).measurable,
    G.bondMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    bernoulliProdMeasure_def,
    Measure.infinitePi_map_curry
      (μ := fun (_ : G.edgeSet) (_ : κ) ↦ bernoulliMeasure true false q_d),
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable pred)]
  refine congrArg Measure.infinitePi (funext fun e ↦ ?_)
  exact measure_bool_eq_bernoulliMeasure _ q
    (by simpa [bernoulliHomMeasure_def, bernoulliProdMeasure_def] using hq)

/-- Pushing forward independent single-direction packet deliveries of probability $1 - p_d$ along
`bidirectionalLink G` yields the homogeneous bond percolation measure with link-removal probability
$p_l = 2 p_d - p_d^2$ (`Eq. eq_pl`). -/
theorem map_bidirectionalLink_bernoulliHomMeasure {V : Type*} (G : SimpleGraph V)
    (p_d : unitInterval) :
    (bernoulliHomMeasure (G.edgeSet × Bool) (σ p_d)).map (bidirectionalLink G) =
      G.bondMeasure (σ (linkRemovalUnit p_d)) := by
  refine map_fiber_bernoulliHomMeasure G (σ p_d) (fun b : Bool → Bool ↦ b true && b false)
    (σ (linkRemovalUnit p_d)) ?_
  rw [map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton true)]
  have hpre : (fun b : Bool → Bool ↦ b true && b false) ⁻¹' ({true} : Set Bool) =
      ({fun _ : Bool ↦ true} : Set (Bool → Bool)) := by
    ext b; simp [funext_iff, Bool.forall_bool, and_comm]
  rw [hpre, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
  simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_bool,
    unitInterval.coe_symm_eq, coe_linkRemovalUnit]
  ring

/-- Pushing forward $(B + 1)$ independent rounds of bidirectional packet drops of rate $p_d$ along
`unionBidirectionalLink G B` yields the homogeneous bond percolation measure with link-removal
probability $p_l^{B + 1} = (2 p_d - p_d^2)^{B + 1}$ (`Eq. eq_B*`). -/
theorem map_unionBidirectionalLink_bernoulliHomMeasure {V : Type*} (G : SimpleGraph V)
    (p_d : unitInterval) (B : ℕ) :
    (bernoulliHomMeasure (G.edgeSet × Fin (B + 1) × Bool) (σ p_d)).map
        (unionBidirectionalLink G B) =
      G.bondMeasure (σ (unionLinkRemovalUnit p_d B)) := by
  let pred : (Fin (B + 1) × Bool → Bool) → Bool :=
    fun b ↦ decide (∃ t : Fin (B + 1), b (t, true) = true ∧ b (t, false) = true)
  refine map_fiber_bernoulliHomMeasure G (σ p_d) pred (σ (unionLinkRemovalUnit p_d B)) ?_
  have hcompl : ({true} : Set Bool) = ({false} : Set Bool)ᶜ := by ext b; cases b <;> simp
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_singleton false),
    map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton false)]
  have hpre : pred ⁻¹' ({false} : Set Bool) =
      (MeasurableEquiv.curry (Fin (B + 1)) Bool Bool) ⁻¹'
        ((Set.univ : Set (Fin (B + 1))).pi
          (fun _ ↦ {c : Bool → Bool | ¬(c true = true ∧ c false = true)})) := by
    ext b; simp [pred]
  have hmeas_c : MeasurableSet {c : Bool → Bool | ¬(c true = true ∧ c false = true)} :=
    MeasurableSet.of_discrete
  rw [hpre, ← map_measureReal_apply (MeasurableEquiv.curry (Fin (B + 1)) Bool Bool).measurable
    (MeasurableSet.univ_pi fun _ ↦ hmeas_c), bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    Measure.infinitePi_map_curry (μ := fun (_ : Fin (B + 1)) (_ : Bool) ↦
      bernoulliMeasure true false (σ p_d)),
    measureReal_def, Measure.infinitePi_pi_univ _ (fun _ ↦ hmeas_c), tprod_fintype,
    ENNReal.toReal_prod]
  have hstep :
      (Measure.infinitePi (fun _ : Bool ↦ bernoulliMeasure true false (σ p_d))).real
        {c : Bool → Bool | ¬(c true = true ∧ c false = true)} = 2 * (p_d : ℝ) - (p_d : ℝ) ^ 2 := by
    have hc_eq : {c : Bool → Bool | ¬(c true = true ∧ c false = true)} =
        ({fun _ : Bool ↦ true} : Set (Bool → Bool))ᶜ := by
      ext c; simp [funext_iff, Bool.forall_bool, and_comm]
    rw [hc_eq, probReal_compl_eq_one_sub (measurableSet_singleton _), ← bernoulliProdMeasure_def,
      bernoulliProdMeasure_real_singleton]
    simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_bool,
      unitInterval.coe_symm_eq]
    ring
  simp only [← measureReal_def, hstep, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    unitInterval.coe_symm_eq, coe_unionLinkRemovalUnit]

end BidirectionalPacketDrops

/-! ### 4. Theorem 2 (`thm_drop` / Eq. `eq_B*`) -/

section TheoremTwo

/-- Algebraic equivalence between $1 - \sqrt{1 - p_c} < p_d$ and $p_c < 2 p_d - p_d^2$ for
$p_c, p_d \in [0, 1]$. -/
theorem dropRate_gt_threshold_iff {p_c p_d : ℝ} (hpc : p_c ∈ Set.Icc (0 : ℝ) 1)
    (hpd : p_d ∈ Set.Icc (0 : ℝ) 1) :
    1 - Real.sqrt (1 - p_c) < p_d ↔ p_c < linkRemovalProb p_d := by
  rw [linkRemovalProb_eq]
  have h1 : 1 - Real.sqrt (1 - p_c) < p_d ↔ 1 - p_d < Real.sqrt (1 - p_c) := by
    constructor <;> intro h <;> linarith
  have h2 : 1 - p_d < Real.sqrt (1 - p_c) ↔ (1 - p_d) ^ 2 < 1 - p_c :=
    ⟨fun h ↦ by
      have hnn : 0 ≤ 1 - p_d := sub_nonneg.mpr hpd.2
      calc (1 - p_d) ^ 2 < Real.sqrt (1 - p_c) ^ 2 := pow_lt_pow_left₀ h hnn two_ne_zero
        _ = 1 - p_c := Real.sq_sqrt (sub_nonneg.mpr hpc.2),
     Real.lt_sqrt_of_sq_lt⟩
  rw [h1, h2]
  constructor <;> intro h <;> linarith

/-- Algebraic equivalence between $p_d < 1 - \sqrt{1 - p_c}$ and $2 p_d - p_d^2 < p_c$ for
$p_c, p_d \in [0, 1]$. -/
theorem dropRate_lt_threshold_iff {p_c p_d : ℝ} (hpc : p_c ∈ Set.Icc (0 : ℝ) 1)
    (hpd : p_d ∈ Set.Icc (0 : ℝ) 1) :
    p_d < 1 - Real.sqrt (1 - p_c) ↔ linkRemovalProb p_d < p_c := by
  rw [linkRemovalProb_eq]
  have h1 : p_d < 1 - Real.sqrt (1 - p_c) ↔ Real.sqrt (1 - p_c) < 1 - p_d := by
    constructor <;> intro h <;> linarith
  have h2 : Real.sqrt (1 - p_c) < 1 - p_d ↔ 1 - p_c < (1 - p_d) ^ 2 :=
    ⟨fun h ↦ by
      calc 1 - p_c = Real.sqrt (1 - p_c) ^ 2 := (Real.sq_sqrt (sub_nonneg.mpr hpc.2)).symm
        _ < (1 - p_d) ^ 2 := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) two_ne_zero,
     fun h ↦ (Real.sqrt_lt' (lt_of_le_of_ne (sub_nonneg.mpr hpd.2) fun h0 ↦ by
       rw [← h0, zero_pow two_ne_zero] at h; linarith [hpc.2])).mpr h⟩
  rw [h1, h2]
  constructor <;> intro h <;> linarith

/-- Existence of a finite union window $B \in \mathbb{N}$ satisfying Eq. `eq_B*`
($(2 p_d - p_d^2)^{B + 1} < p_c$) whenever $0 < p_c \le 1$ and $1 - \sqrt{1 - p_c} < p_d < 1$. -/
theorem exists_union_horizon_of_dropRate {p_c p_d : ℝ} (hpc0 : 0 < p_c) (hpc1 : p_c ≤ 1)
    (hpd_gt : 1 - Real.sqrt (1 - p_c) < p_d) (hpd_lt : p_d < 1) :
    ∃ B : ℕ, (2 * p_d - p_d ^ 2) ^ (B + 1) < p_c := by
  have hpd0 : 0 ≤ p_d := by
    have hsq : Real.sqrt (1 - p_c) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    linarith
  have hpl_gt : p_c < 2 * p_d - p_d ^ 2 :=
    (dropRate_gt_threshold_iff ⟨hpc0.le, hpc1⟩ ⟨hpd0, hpd_lt.le⟩).mp hpd_gt
  have hpl_lt : 2 * p_d - p_d ^ 2 < 1 := by
    change linkRemovalProb p_d < 1
    rw [linkRemovalProb_eq]
    linarith [sq_pos_of_pos (sub_pos.mpr hpd_lt)]
  obtain ⟨B, hB⟩ := exists_pow_lt_of_lt_one hpc0 hpl_lt
  exact ⟨B, (pow_le_pow_of_le_one (by linarith) hpl_lt.le (Nat.le_succ B)).trans_lt hB⟩

private lemma measurable_unionBidirectionalLink {V : Type*} (G : SimpleGraph V) (B : ℕ) :
    Measurable (unionBidirectionalLink G B) := by
  refine Measurable.of_eval fun e ↦ ?_
  have hcomp : (fun ω : G.edgeSet × Fin (B + 1) × Bool → Bool ↦ unionBidirectionalLink G B ω e) =
      (fun b : Fin (B + 1) × Bool → Bool ↦
        decide (∃ t : Fin (B + 1), b (t, true) = true ∧ b (t, false) = true)) ∘
      (fun ω x ↦ ω (e, x)) :=
    rfl
  rw [hcomp]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun x ↦ measurable_pi_apply (e, x))

/-- **Theorem 2 (`thm_drop`, Part 1 — union percolation)**: for a countable connected graph $G$ with
critical link-removal probability $p_c = \mathrm{bondRemovalCritProb}\, G\, v_0 > 0$, if
$1 - \sqrt{1 - p_c} < p_d < 1$ and $B \in \mathbb{N}$ satisfies $(2 p_d - p_d^2)^{B + 1} < p_c$,
then under $(B + 1)$ i.i.d. rounds of bidirectional packet drops at rate $p_d$, the union graph
`G.bondOpenGraph (unionBidirectionalLink G B ω)` contains an infinite connected component with
probability `1`. -/
theorem thm_drop_union_percolates {V : Type*} [Countable V] (G : SimpleGraph V)
    (hconn : G.Connected) {v₀ : V} (p_d : unitInterval) (B : ℕ)
    (hB : (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B + 1) < bondRemovalCritProb G v₀) :
    (bernoulliHomMeasure (G.edgeSet × Fin (B + 1) × Bool) (σ p_d)).real
        {ω | (unionBidirectionalLink G B ω) ∈ G.bondGlobalInfEvent} = 1 := by
  change (bernoulliHomMeasure (G.edgeSet × Fin (B + 1) × Bool) (σ p_d)).real
    (unionBidirectionalLink G B ⁻¹' G.bondGlobalInfEvent) = 1
  rw [← map_measureReal_apply (measurable_unionBidirectionalLink G B)
    G.measurableSet_bondGlobalInfEvent, map_unionBidirectionalLink_bernoulliHomMeasure]
  exact bondRemoval_subcritical_infCluster hconn (by simpa [coe_unionLinkRemovalUnit] using hB)

/-- **Theorem 2 (`thm_drop`, Part 2 — single-step percolation)**: for a countable connected graph
$G$ with critical link-removal probability $p_c = \mathrm{bondRemovalCritProb}\, G\, v_0$, if
$p_d < 1 - \sqrt{1 - p_c}$, then at a single iteration $k$, the random network
`G.bondOpenGraph (bidirectionalLink G ω)` contains an infinite connected component with
probability `1`. -/
theorem thm_drop_single_step_percolates {V : Type*} [Countable V] (G : SimpleGraph V)
    (hconn : G.Connected) {v₀ : V} (p_d : unitInterval)
    (hpd : (p_d : ℝ) < 1 - Real.sqrt (1 - bondRemovalCritProb G v₀)) :
    (bernoulliHomMeasure (G.edgeSet × Bool) (σ p_d)).real
        {ω | (bidirectionalLink G ω) ∈ G.bondGlobalInfEvent} = 1 := by
  have hm : Measurable (bidirectionalLink G) := by
    refine Measurable.of_eval fun e ↦ ?_
    have hcomp : (fun ω : G.edgeSet × Bool → Bool ↦ bidirectionalLink G ω e) =
        (fun b : Bool → Bool ↦ b true && b false) ∘ (fun ω x ↦ ω (e, x)) := rfl
    rw [hcomp]
    exact (measurable_of_countable _).comp (Measurable.of_eval fun x ↦ measurable_pi_apply (e, x))
  change (bernoulliHomMeasure (G.edgeSet × Bool) (σ p_d)).real
    (bidirectionalLink G ⁻¹' G.bondGlobalInfEvent) = 1
  rw [← map_measureReal_apply hm G.measurableSet_bondGlobalInfEvent,
    map_bidirectionalLink_bernoulliHomMeasure]
  refine bondRemoval_subcritical_infCluster hconn (v₀ := v₀) ?_
  rw [coe_linkRemovalUnit]
  exact (dropRate_lt_threshold_iff (bondRemovalCritProb_mem_Icc G v₀) p_d.2).mp hpd

/-- **Theorem 2 (`thm_drop`, finite-graph connectivity bound & limit)**: on any finite connected
graph $G$ (`[Finite V]`) with bidirectional packet drop rate $p_d < 1$, the probability that the
$(B + 1)$-step union graph `G.bondOpenGraph (unionBidirectionalLink G B ω)` is connected is at
least $1 - |E(G)| (2 p_d - p_d^2)^{B + 1}$ and converges to `1` as $B \to \infty$. -/
theorem thm_drop_finite_connected_tendsto {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (p_d : unitInterval) (hpd : (p_d : ℝ) < 1) :
    (∀ B : ℕ,
      1 - (Nat.card G.edgeSet : ℝ) * (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B + 1) ≤
      (bernoulliHomMeasure (G.edgeSet × Fin (B + 1) × Bool) (σ p_d)).real
        {ω | (G.bondOpenGraph (unionBidirectionalLink G B ω)).Connected}) ∧
      Filter.Tendsto
        (fun B : ℕ ↦ (bernoulliHomMeasure (G.edgeSet × Fin (B + 1) × Bool) (σ p_d)).real
          {ω | (G.bondOpenGraph (unionBidirectionalLink G B ω)).Connected})
        Filter.atTop (nhds 1) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hbound : ∀ B : ℕ,
      1 - (Nat.card G.edgeSet : ℝ) * (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B + 1) ≤
        (bernoulliHomMeasure (G.edgeSet × Fin (B + 1) × Bool) (σ p_d)).real
          {ω | (G.bondOpenGraph (unionBidirectionalLink G B ω)).Connected} := by
    intro B
    let q : unitInterval := σ (unionLinkRemovalUnit p_d B)
    let A : Set (G.edgeSet → Bool) := {η | (G.bondOpenGraph η).Connected}
    have hm_A : MeasurableSet A := MeasurableSet.of_discrete
    have hm_all : MeasurableSet ({η : G.edgeSet → Bool | ∀ e, η e = true}) :=
      MeasurableSet.of_discrete
    have hsub_all : {η : G.edgeSet → Bool | ∀ e, η e = true} ⊆ A := by
      intro η hη
      have htop : η = fun _ ↦ true := funext hη
      simpa [A, htop] using hconn
    have hcompl_all : ({η : G.edgeSet → Bool | ∀ e, η e = true})ᶜ =
        ⋃ e : G.edgeSet, {η : G.edgeSet → Bool | η e = false} := by
      ext η; simp
    have hunion_le :
        (G.bondMeasure q).real (⋃ e : G.edgeSet, {η : G.edgeSet → Bool | η e = false}) ≤
          (Nat.card G.edgeSet : ℝ) * (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B + 1) := by
      calc (G.bondMeasure q).real (⋃ e : G.edgeSet, {η : G.edgeSet → Bool | η e = false})
            ≤ ∑ e : G.edgeSet, (G.bondMeasure q).real {η : G.edgeSet → Bool | η e = false} :=
              measureReal_iUnion_fintype_le _
        _ = ∑ _e : G.edgeSet, (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B + 1) := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [G.bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_false]
              simp [q]
        _ = (Nat.card G.edgeSet : ℝ) * (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B + 1) := by
              simp [Nat.card_eq_fintype_card]
    have hmap :
        (bernoulliHomMeasure (G.edgeSet × Fin (B + 1) × Bool) (σ p_d)).real
          {ω | (G.bondOpenGraph (unionBidirectionalLink G B ω)).Connected} =
        (G.bondMeasure q).real A := by
      change (bernoulliHomMeasure (G.edgeSet × Fin (B + 1) × Bool) (σ p_d)).real
        (unionBidirectionalLink G B ⁻¹' A) = _
      rw [← map_measureReal_apply (measurable_unionBidirectionalLink G B) hm_A,
        map_unionBidirectionalLink_bernoulliHomMeasure]
    rw [hmap]
    have h1 := probReal_compl_eq_one_sub (μ := G.bondMeasure q) hm_all
    rw [hcompl_all] at h1
    have h2 : (G.bondMeasure q).real {η : G.edgeSet → Bool | ∀ e, η e = true} ≤
        (G.bondMeasure q).real A := measureReal_mono hsub_all
    linarith
  refine ⟨hbound, ?_⟩
  have hpl0 : 0 ≤ 2 * (p_d : ℝ) - (p_d : ℝ) ^ 2 := (linkRemovalProb_mem_Icc p_d.2).1
  have hpl1 : 2 * (p_d : ℝ) - (p_d : ℝ) ^ 2 < 1 := by
    change linkRemovalProb (p_d : ℝ) < 1
    rw [linkRemovalProb_eq]
    linarith [sq_pos_of_pos (sub_pos.mpr hpd)]
  have htend_pow : Filter.Tendsto (fun B : ℕ ↦ (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B + 1))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hpl0 hpl1).comp (Filter.tendsto_add_atTop_nat 1)
  have htend_low : Filter.Tendsto
      (fun B : ℕ ↦ 1 - (Nat.card G.edgeSet : ℝ) * (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B + 1))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul htend_pow)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le htend_low tendsto_const_nhds hbound
    fun _ ↦ measureReal_le_one

end TheoremTwo

/-! ### 5. Repaired Corollary 1 and Remark 2 -/

section RepairedCorollaryOneAndRemarkTwo

/-- Random union graph over $W$ time steps starting at $k$ for a dynamic graph sequence
`H_seq : ℕ → SimpleGraph V` under bidirectional packet-drop configuration
`ω : Sym2 V × Fin W × Bool → Bool`. -/
def dynamicUnionGraph {V : Type*} (H_seq : ℕ → SimpleGraph V) (k W : ℕ)
    (ω : Sym2 V × Fin W × Bool → Bool) : SimpleGraph V where
  Adj u v := ∃ t : Fin W, (H_seq (k + t.val)).Adj u v ∧
    ω (s(u, v), t, true) = true ∧ ω (s(u, v), t, false) = true
  symm := ⟨fun _ _ ⟨t, hadj, h1, h2⟩ ↦
    ⟨t, hadj.symm, by simpa only [Sym2.eq_swap] using h1, by simpa only [Sym2.eq_swap] using h2⟩⟩
  loopless := ⟨fun v ⟨t, hadj, _⟩ ↦ (H_seq (k + t.val)).loopless.irrefl v hadj⟩

/-- **Repaired Corollary 1 (`repaired_corollary_1`)**:
Suppose `H_seq : ℕ → SimpleGraph V` is a dynamic graph sequence on a countable vertex set `V`
whose $B_0$-step union ($B_0 \ge 1$) contains a connected spanning subgraph $H$ for every starting
step $k \in \mathbb{N}$ ($H \le \bigsqcup_{s=0}^{B_0 - 1} H_{\mathrm{seq}}(k + s)$), where $H$
has critical link-removal probability $p_c = \mathrm{bondRemovalCritProb}\, H\, v_0 > 0$.
If the bidirectional packet drop rate $p_d$ satisfies $1 - \sqrt{1 - p_c} < p_d < 1$ and
$B^* \ge 1$ satisfies $(2 p_d - p_d^2)^{B^* + 1} < p_c$, then for **every** horizon
$B \ge B_0 (B^* + 1) - 1$, the $(B + 1)$-step random union network
`dynamicUnionGraph H_seq k (B + 1) ω` contains an infinite connected component with probability
`1`. -/
theorem repaired_corollary_1 {V : Type*} [Countable V] (H_seq : ℕ → SimpleGraph V)
    (H : SimpleGraph V) (hH_conn : H.Connected) {v₀ : V} (B₀ : ℕ) (hB₀ : 1 ≤ B₀)
    (hcover : ∀ k : ℕ, H ≤ ⨆ s : Fin B₀, H_seq (k + s.val))
    (p_d : unitInterval) (B_star : ℕ)
    (hB_star : (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B_star + 1) < bondRemovalCritProb H v₀)
    (k B : ℕ) (hB : B₀ * (B_star + 1) - 1 ≤ B) :
    (bernoulliHomMeasure (Sym2 V × Fin (B + 1) × Bool) (σ p_d)).real
        {ω | ∃ v : V, {u | (dynamicUnionGraph H_seq k (B + 1) ω).Reachable v u}.Infinite} = 1 := by
  have hB_mul : B₀ * (B_star + 1) ≤ B + 1 := by
    rw [← Nat.sub_add_cancel (Nat.mul_pos hB₀ (Nat.succ_pos B_star))]
    exact Nat.add_le_add_right hB 1
  have hex_step : ∀ (e : H.edgeSet) (r : Fin (B_star + 1)),
      ∃ s : Fin B₀, (H_seq (k + (r.val * B₀ + s.val))).Adj e.val.out.1 e.val.out.2 := by
    intro e r
    have hadj_H : H.Adj e.val.out.1 e.val.out.2 := by
      have hout : s(e.val.out.1, e.val.out.2) = e.val := Quot.out_eq e.val
      rw [← H.mem_edgeSet, hout]
      exact e.2
    have hsup := hcover (k + r.val * B₀) hadj_H
    rw [SimpleGraph.iSup_adj] at hsup
    obtain ⟨s, hs⟩ := hsup
    exact ⟨s, by rwa [add_assoc] at hs⟩
  choose s_of hs_of using hex_step
  let stepIdx (e : H.edgeSet) (r : Fin (B_star + 1)) : Fin (B + 1) :=
    ⟨r.val * B₀ + (s_of e r).val, by
      have hr : r.val + 1 ≤ B_star + 1 := r.isLt
      have hs : (s_of e r).val < B₀ := (s_of e r).isLt
      have hmul : (r.val + 1) * B₀ ≤ (B_star + 1) * B₀ := Nat.mul_le_mul_right B₀ hr
      rw [add_mul, one_mul, mul_comm (B_star + 1) B₀] at hmul
      omega⟩
  have hstepIdx_inj : ∀ e : H.edgeSet, Function.Injective (stepIdx e) := by
    intro e r₁ r₂ h
    have hval := congrArg Fin.val h
    simp only [stepIdx] at hval
    have hs1 : (s_of e r₁).val < B₀ := (s_of e r₁).isLt
    have hs2 : (s_of e r₂).val < B₀ := (s_of e r₂).isLt
    have hr_eq : r₁.val = r₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (r₁.val + 1) * B₀ ≤ r₂.val * B₀ := Nat.mul_le_mul_right B₀ hlt
        rw [add_mul, one_mul] at this
        omega
      · have : (r₂.val + 1) * B₀ ≤ r₁.val * B₀ := Nat.mul_le_mul_right B₀ hlt
        rw [add_mul, one_mul] at this
        omega
    exact Fin.ext hr_eq
  let emb : H.edgeSet × Fin (B_star + 1) × Bool → Sym2 V × Fin (B + 1) × Bool :=
    fun x ↦ (x.1.val, stepIdx x.1 x.2.1, x.2.2)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨e₁, r₁, d₁⟩ ⟨e₂, r₂, d₂⟩ h
    have he : e₁ = e₂ := Subtype.ext (congrArg Prod.fst h)
    subst he
    have hr : r₁ = r₂ := hstepIdx_inj e₁ (congrArg (fun p ↦ p.2.1) h)
    have hd : d₁ = d₂ := congrArg (fun p ↦ p.2.2) h
    simp [hr, hd]
  have hsub :
      ∀ ω : Sym2 V × Fin (B + 1) × Bool → Bool,
        (fun x ↦ ω (emb x)) ∈
          {η : H.edgeSet × Fin (B_star + 1) × Bool → Bool |
            (unionBidirectionalLink H B_star η) ∈ H.bondGlobalInfEvent} →
        ω ∈ {ω : Sym2 V × Fin (B + 1) × Bool → Bool |
          ∃ v : V, {u | (dynamicUnionGraph H_seq k (B + 1) ω).Reachable v u}.Infinite} := by
    intro ω hω
    obtain ⟨v, hv⟩ := hω
    refine ⟨v, hv.mono fun u hu ↦ SimpleGraph.Reachable.mono (fun x y hxy ↦ ?_) hu⟩
    obtain ⟨hadj_H, hlink⟩ := (H.bondOpenGraph_adj _ x y).mp hxy
    simp only [unionBidirectionalLink, decide_eq_true_eq] at hlink
    obtain ⟨r, h1, h2⟩ := hlink
    let e : H.edgeSet := ⟨s(x, y), H.mem_edgeSet.mpr hadj_H⟩
    have hadj_seq := hs_of e r
    refine ⟨stepIdx e r, ?_⟩
    have hout : s(e.val.out.1, e.val.out.2) = s(x, y) := Quot.out_eq s(x, y)
    rcases Sym2.eq_iff.mp hout with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have h1' : ω (emb (e, r, true)) = true := by simpa [emb, e, hx, hy] using h1
      have h2' : ω (emb (e, r, false)) = true := by simpa [emb, e, hx, hy] using h2
      have hadj_xy : (H_seq (k + (stepIdx e r).val)).Adj x y := by
        simpa [stepIdx, hx, hy] using hadj_seq
      exact ⟨hadj_xy, h1', h2'⟩
    · have h1' : ω (emb (e, r, true)) = true := by simpa [emb, e, hx, hy] using h1
      have h2' : ω (emb (e, r, false)) = true := by simpa [emb, e, hx, hy] using h2
      have hadj_yx : (H_seq (k + (stepIdx e r).val)).Adj y x := by
        simpa [stepIdx, hx, hy] using hadj_seq
      exact ⟨hadj_yx.symm, h1', h2'⟩
  have hm_pre : MeasurableSet
      {η : H.edgeSet × Fin (B_star + 1) × Bool → Bool |
        (unionBidirectionalLink H B_star η) ∈ H.bondGlobalInfEvent} :=
    H.measurableSet_bondGlobalInfEvent.preimage (measurable_unionBidirectionalLink H B_star)
  have h1 := thm_drop_union_percolates H hH_conn p_d B_star hB_star
  have hle := SimpleGraph.precomp_bernoulliHomMeasure_real_le hemb_inj (σ p_d) hm_pre hsub
  exact le_antisymm measureReal_le_one (h1 ▸ hle)

/-- **Repaired Corollary 1 ($(B_0 + 1)$-step union convention)**: when $H$ is contained in every
$(B_0 + 1)$-step union $\bigsqcup_{s=0}^{B_0} H_{\mathrm{seq}}(k + s)$, uniform percolation holds
for all $B \ge (B_0 + 1)(B^* + 1) - 1 = B_0 B^* + B_0 + B^*$. -/
theorem repaired_corollary_1_succ {V : Type*} [Countable V] (H_seq : ℕ → SimpleGraph V)
    (H : SimpleGraph V) (hH_conn : H.Connected) {v₀ : V} (B₀ : ℕ)
    (hcover : ∀ k : ℕ, H ≤ ⨆ s : Fin (B₀ + 1), H_seq (k + s.val))
    (p_d : unitInterval) (B_star : ℕ)
    (hB_star : (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B_star + 1) < bondRemovalCritProb H v₀)
    (k B : ℕ) (hB : (B₀ + 1) * (B_star + 1) - 1 ≤ B) :
    (bernoulliHomMeasure (Sym2 V × Fin (B + 1) × Bool) (σ p_d)).real
        {ω | ∃ v : V, {u | (dynamicUnionGraph H_seq k (B + 1) ω).Reachable v u}.Infinite} = 1 :=
  repaired_corollary_1 H_seq H hH_conn (B₀ + 1) (Nat.le_add_left 1 B₀) hcover p_d B_star
    hB_star k B hB

/-- **Remark 2 (heterogeneous and time-varying packet drop rates)**:
If bidirectional packet drop rates $p_{ij}(t)$ vary across edges, time steps
$t \in \mathrm{Fin}(B + 1)$, and directions with uniform upper bound $p_{ij}(t) \le p_d$, where
$(2 p_d - p_d^2)^{B + 1} < p_c$, then the $(B + 1)$-step union graph still contains an infinite
connected component with probability `1` by stochastic domination
(`bernoulliProdMeasure_real_mono_of_isUpperSet`). -/
theorem remark_2_heterogeneous_drop_rates {V : Type*} [Countable V] (G : SimpleGraph V)
    (hconn : G.Connected) {v₀ : V} (B : ℕ)
    (p_drop : G.edgeSet × Fin (B + 1) × Bool → unitInterval) (p_d : unitInterval)
    (hle : ∀ x, p_drop x ≤ p_d)
    (hB : (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B + 1) < bondRemovalCritProb G v₀) :
    (bernoulliProdMeasure (fun x ↦ σ (p_drop x))).real
        {ω | (unionBidirectionalLink G B ω) ∈ G.bondGlobalInfEvent} = 1 := by
  classical
  let E := {ω : G.edgeSet × Fin (B + 1) × Bool → Bool |
    (unionBidirectionalLink G B ω) ∈ G.bondGlobalInfEvent}
  have hmE : MeasurableSet E :=
    G.measurableSet_bondGlobalInfEvent.preimage (measurable_unionBidirectionalLink G B)
  have hupE : IsUpperSet E := by
    intro ω₁ ω₂ h12 hω₁
    refine G.isUpperSet_bondGlobalInfEvent (fun e ↦ ?_) hω₁
    rw [Bool.le_iff_imp]
    simp only [unionBidirectionalLink, decide_eq_true_eq]
    rintro ⟨t, ht, hf⟩
    exact ⟨t, Bool.le_iff_imp.mp (h12 (e, t, true)) ht, Bool.le_iff_imp.mp (h12 (e, t, false)) hf⟩
  have hq_le : (fun _ : G.edgeSet × Fin (B + 1) × Bool ↦ σ p_d) ≤ fun x ↦ σ (p_drop x) := by
    intro x
    rw [← Subtype.coe_le_coe, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    linarith [Subtype.coe_le_coe.mpr (hle x)]
  have hdom : (bernoulliHomMeasure (G.edgeSet × Fin (B + 1) × Bool) (σ p_d)).real E ≤
      (bernoulliProdMeasure (fun x ↦ σ (p_drop x))).real E := by
    rw [bernoulliHomMeasure_def]
    exact bernoulliProdMeasure_real_mono_of_isUpperSet hq_le hupE hmE
  exact le_antisymm measureReal_le_one ((thm_drop_union_percolates G hconn p_d B hB) ▸ hdom)

end RepairedCorollaryOneAndRemarkTwo

/-! ### 6. Time-Indexed Simultaneous All-Time Percolation (`∀ k : ℕ`) -/

section TimeIndexedUniformConnectivity

/-- Time-indexed single-step bidirectional link-survival configuration at iteration `k`:
edge `e` is open at step `k` iff both directional packets succeed at step `k`. -/
def timeIndexedBidirectionalLink {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (ω : G.edgeSet × ℕ × Bool → Bool) : G.edgeSet → Bool :=
  fun e ↦ ω (e, k, true) && ω (e, k, false)

/-- Time-indexed $(B + 1)$-step union bidirectional link-survival configuration starting at
iteration `k`: edge `e` is open in $\mathcal{G}_B(k) = \bigcup_{t=k}^{k+B} \mathcal{G}(t)$ iff
both directional packets succeed simultaneously at some step $k + s$ ($0 \le s \le B$). -/
def timeIndexedUnionBidirectionalLink {V : Type*} (G : SimpleGraph V) (k B : ℕ)
    (ω : G.edgeSet × ℕ × Bool → Bool) : G.edgeSet → Bool :=
  fun e ↦ decide (∃ t : Fin (B + 1), ω (e, k + t.val, true) = true ∧
    ω (e, k + t.val, false) = true)

/-- Time-indexed random union graph over $W$ time steps starting at iteration `k` for a dynamic
graph sequence `H_seq : ℕ → SimpleGraph V` under bidirectional packet-drop configuration
`ω : Sym2 V × ℕ × Bool → Bool`. -/
def timeIndexedDynamicUnionGraph {V : Type*} (H_seq : ℕ → SimpleGraph V) (k W : ℕ)
    (ω : Sym2 V × ℕ × Bool → Bool) : SimpleGraph V where
  Adj u v := ∃ t : Fin W, (H_seq (k + t.val)).Adj u v ∧
    ω (s(u, v), k + t.val, true) = true ∧ ω (s(u, v), k + t.val, false) = true
  symm := ⟨fun _ _ ⟨t, hadj, h1, h2⟩ ↦
    ⟨t, hadj.symm, by simpa only [Sym2.eq_swap] using h1,
      by simpa only [Sym2.eq_swap] using h2⟩⟩
  loopless := ⟨fun v ⟨t, hadj, _⟩ ↦ (H_seq (k + t.val)).loopless.irrefl v hadj⟩

private lemma probReal_iInter_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ℕ → Set Ω} (hS : ∀ k : ℕ, μ (S k)ᶜ = 0) :
    μ.real (⋂ k : ℕ, S k) = 1 := by
  have hcompl : μ (⋂ k : ℕ, S k)ᶜ = 0 := by
    rw [Set.compl_iInter]
    exact measure_iUnion_null hS
  have hge : (1 : ℝ≥0∞) ≤ μ (⋂ k : ℕ, S k) := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ ((⋂ k : ℕ, S k) ∪ (⋂ k : ℕ, S k)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ (⋂ k : ℕ, S k) + μ (⋂ k : ℕ, S k)ᶜ := measure_union_le _ _
      _ = μ (⋂ k : ℕ, S k) := by rw [hcompl, add_zero]
  have heq : μ (⋂ k : ℕ, S k) = 1 := le_antisymm prob_le_one hge
  simp [measureReal_def, heq]

private lemma measure_compl_eq_zero_of_real_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    (h1 : μ.real A = 1) : μ Aᶜ = 0 := by
  have hcompl : μ.real Aᶜ = 0 := by
    rw [probReal_compl_eq_one_sub hA, h1, sub_self]
  exact (measureReal_eq_zero_iff (measure_ne_top μ Aᶜ)).mp hcompl

private lemma measurable_timeIndexedBidirectionalLink {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Measurable (timeIndexedBidirectionalLink G k) := by
  refine Measurable.of_eval fun e ↦ ?_
  have hcomp : (fun ω : G.edgeSet × ℕ × Bool → Bool ↦ timeIndexedBidirectionalLink G k ω e) =
      (fun b : Bool → Bool ↦ b true && b false) ∘ (fun ω d ↦ ω (e, k, d)) := rfl
  rw [hcomp]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun d ↦ measurable_pi_apply (e, k, d))

private lemma measurable_timeIndexedUnionBidirectionalLink {V : Type*} (G : SimpleGraph V)
    (k B : ℕ) : Measurable (timeIndexedUnionBidirectionalLink G k B) := by
  refine Measurable.of_eval fun e ↦ ?_
  have hcomp :
      (fun ω : G.edgeSet × ℕ × Bool → Bool ↦ timeIndexedUnionBidirectionalLink G k B ω e) =
        (fun b : Fin (B + 1) × Bool → Bool ↦
          decide (∃ t : Fin (B + 1), b (t, true) = true ∧ b (t, false) = true)) ∘
        (fun ω x ↦ ω (e, k + x.1.val, x.2)) := rfl
  rw [hcomp]
  exact (measurable_of_countable _).comp
    (Measurable.of_eval fun x ↦ measurable_pi_apply (e, k + x.1.val, x.2))

/-- Marginal pushforward of `bernoulliHomMeasure (G.edgeSet × ℕ × Bool) (σ p_d)` at step `k`
along `timeIndexedBidirectionalLink G k` equals `G.bondMeasure (σ (linkRemovalUnit p_d))`. -/
theorem map_timeIndexedBidirectionalLink_bernoulliHomMeasure {V : Type*} (G : SimpleGraph V)
    (p_d : unitInterval) (k : ℕ) :
    (bernoulliHomMeasure (G.edgeSet × ℕ × Bool) (σ p_d)).map
        (timeIndexedBidirectionalLink G k) =
      G.bondMeasure (σ (linkRemovalUnit p_d)) := by
  let g : G.edgeSet × Bool → G.edgeSet × ℕ × Bool := fun x ↦ (x.1, k, x.2)
  have hg_inj : Function.Injective g := by
    rintro ⟨e₁, d₁⟩ ⟨e₂, d₂⟩ h
    have he : e₁ = e₂ := congrArg Prod.fst h
    have hd : d₁ = d₂ := congrArg (fun p ↦ p.2.2) h
    simp [he, hd]
  have hcomp : timeIndexedBidirectionalLink G k =
      bidirectionalLink G ∘ (fun ω x ↦ ω (g x)) := rfl
  have hm_bid : Measurable (bidirectionalLink G) := by
    refine Measurable.of_eval fun e ↦ ?_
    have hc : (fun ω : G.edgeSet × Bool → Bool ↦ bidirectionalLink G ω e) =
        (fun b : Bool → Bool ↦ b true && b false) ∘ (fun ω d ↦ ω (e, d)) := rfl
    rw [hc]
    exact (measurable_of_countable _).comp (Measurable.of_eval fun d ↦ measurable_pi_apply (e, d))
  have hm_pre : Measurable (fun ω : G.edgeSet × ℕ × Bool → Bool ↦ fun x ↦ ω (g x)) :=
    Measurable.of_eval fun x ↦ measurable_pi_apply (g x)
  rw [hcomp, ← Measure.map_map hm_bid hm_pre, bernoulliHomMeasure_def,
    map_precomp_bernoulliProdMeasure hg_inj, ← bernoulliHomMeasure_def]
  exact map_bidirectionalLink_bernoulliHomMeasure G p_d

/-- Marginal pushforward of `bernoulliHomMeasure (G.edgeSet × ℕ × Bool) (σ p_d)` over the
$(B + 1)$-step window $[k, k + B]$ along `timeIndexedUnionBidirectionalLink G k B` equals
`G.bondMeasure (σ (unionLinkRemovalUnit p_d B))`. -/
theorem map_timeIndexedUnionBidirectionalLink_bernoulliHomMeasure {V : Type*} (G : SimpleGraph V)
    (p_d : unitInterval) (k B : ℕ) :
    (bernoulliHomMeasure (G.edgeSet × ℕ × Bool) (σ p_d)).map
        (timeIndexedUnionBidirectionalLink G k B) =
      G.bondMeasure (σ (unionLinkRemovalUnit p_d B)) := by
  let g : G.edgeSet × Fin (B + 1) × Bool → G.edgeSet × ℕ × Bool :=
    fun x ↦ (x.1, k + x.2.1.val, x.2.2)
  have hg_inj : Function.Injective g := by
    rintro ⟨e₁, t₁, d₁⟩ ⟨e₂, t₂, d₂⟩ h
    have he : e₁ = e₂ := congrArg Prod.fst h
    have ht_val : k + t₁.val = k + t₂.val := congrArg (fun p ↦ p.2.1) h
    have ht : t₁ = t₂ := Fin.ext (Nat.add_left_cancel ht_val)
    have hd : d₁ = d₂ := congrArg (fun p ↦ p.2.2) h
    simp [he, ht, hd]
  have hcomp : timeIndexedUnionBidirectionalLink G k B =
      unionBidirectionalLink G B ∘ (fun ω x ↦ ω (g x)) := rfl
  have hm_pre : Measurable (fun ω : G.edgeSet × ℕ × Bool → Bool ↦ fun x ↦ ω (g x)) :=
    Measurable.of_eval fun x ↦ measurable_pi_apply (g x)
  rw [hcomp, ← Measure.map_map (measurable_unionBidirectionalLink G B) hm_pre,
    bernoulliHomMeasure_def, map_precomp_bernoulliProdMeasure hg_inj, ← bernoulliHomMeasure_def]
  exact map_unionBidirectionalLink_bernoulliHomMeasure G p_d B

/-- **Theorem 2 (`thm_drop`, simultaneous all-time uniform connectivity)**:
For a countable connected graph $G$ with critical link-removal probability
$p_c = \mathrm{bondRemovalCritProb}\, G\, v_0 > 0$ and bidirectional packet drop rate
$1 - \sqrt{1 - p_c} < p_d < 1$, there exists a finite horizon $B^* \ge 1$ satisfying Eq. `eq_B*`
($(2 p_d - p_d^2)^{B^* + 1} < p_c$) such that for **every** $B \ge B^*$, with probability `1`
on the time-indexed packet-drop space `G.edgeSet × ℕ × Bool → Bool`, **simultaneously for all**
$k \in \mathbb{N}$ the $(B + 1)$-step union graph
`G.bondOpenGraph (timeIndexedUnionBidirectionalLink G k B ω)` contains an infinite connected
component. -/
theorem thm_drop {V : Type*} [Countable V] (G : SimpleGraph V) (hconn : G.Connected)
    {v₀ : V} (hpc_pos : 0 < bondRemovalCritProb G v₀) (p_d : unitInterval)
    (hpd_gt : 1 - Real.sqrt (1 - bondRemovalCritProb G v₀) < (p_d : ℝ))
    (hpd_lt : (p_d : ℝ) < 1) :
    ∃ B_star : ℕ, 1 ≤ B_star ∧
      (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B_star + 1) < bondRemovalCritProb G v₀ ∧
      ∀ B : ℕ, B_star ≤ B →
        (bernoulliHomMeasure (G.edgeSet × ℕ × Bool) (σ p_d)).real
          {ω | ∀ k : ℕ, timeIndexedUnionBidirectionalLink G k B ω ∈ G.bondGlobalInfEvent} = 1 := by
  have hpc_mem := bondRemovalCritProb_mem_Icc G v₀
  have hpl_gt : bondRemovalCritProb G v₀ < 2 * (p_d : ℝ) - (p_d : ℝ) ^ 2 :=
    (dropRate_gt_threshold_iff hpc_mem p_d.2).mp hpd_gt
  have hpl_mem : 2 * (p_d : ℝ) - (p_d : ℝ) ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    linkRemovalProb_mem_Icc p_d.2
  obtain ⟨B_star, hB_star⟩ := exists_union_horizon_of_dropRate hpc_pos hpc_mem.2 hpd_gt hpd_lt
  have hB_star_pos : 1 ≤ B_star := by
    by_contra hlt
    have h0 : B_star = 0 := by omega
    subst h0
    simp only [zero_add, pow_one] at hB_star
    linarith
  refine ⟨B_star, hB_star_pos, hB_star, fun B hB ↦ ?_⟩
  have hB_lt : (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B + 1) < bondRemovalCritProb G v₀ :=
    (pow_le_pow_of_le_one hpl_mem.1 hpl_mem.2 (Nat.add_le_add_right hB 1)).trans_lt hB_star
  let S : ℕ → Set (G.edgeSet × ℕ × Bool → Bool) :=
    fun k ↦ timeIndexedUnionBidirectionalLink G k B ⁻¹' G.bondGlobalInfEvent
  have hset : {ω | ∀ k : ℕ, timeIndexedUnionBidirectionalLink G k B ω ∈ G.bondGlobalInfEvent} =
      ⋂ k : ℕ, S k := by
    ext ω; simp [S]
  rw [hset]
  refine probReal_iInter_eq_one fun k ↦ ?_
  have hm : MeasurableSet (S k) :=
    G.measurableSet_bondGlobalInfEvent.preimage (measurable_timeIndexedUnionBidirectionalLink G k B)
  refine measure_compl_eq_zero_of_real_eq_one hm ?_
  rw [← map_measureReal_apply (measurable_timeIndexedUnionBidirectionalLink G k B)
    G.measurableSet_bondGlobalInfEvent,
    map_timeIndexedUnionBidirectionalLink_bernoulliHomMeasure]
  exact bondRemoval_subcritical_infCluster hconn (by simpa [coe_unionLinkRemovalUnit] using hB_lt)

/-- **Theorem 2 (`thm_drop`, Part 2 — simultaneous all-time single-step percolation)**:
If $p_d < 1 - \sqrt{1 - p_c}$, then with probability `1` on the time-indexed packet-drop space,
**simultaneously for all** iterations $k \in \mathbb{N}$ the single-step network
`G.bondOpenGraph (timeIndexedBidirectionalLink G k ω)` contains an infinite connected component. -/
theorem thm_drop_single_step_all_times {V : Type*} [Countable V] (G : SimpleGraph V)
    (hconn : G.Connected) {v₀ : V} (p_d : unitInterval)
    (hpd : (p_d : ℝ) < 1 - Real.sqrt (1 - bondRemovalCritProb G v₀)) :
    (bernoulliHomMeasure (G.edgeSet × ℕ × Bool) (σ p_d)).real
      {ω | ∀ k : ℕ, timeIndexedBidirectionalLink G k ω ∈ G.bondGlobalInfEvent} = 1 := by
  let S : ℕ → Set (G.edgeSet × ℕ × Bool → Bool) :=
    fun k ↦ timeIndexedBidirectionalLink G k ⁻¹' G.bondGlobalInfEvent
  have hset : {ω | ∀ k : ℕ, timeIndexedBidirectionalLink G k ω ∈ G.bondGlobalInfEvent} =
      ⋂ k : ℕ, S k := by
    ext ω; simp [S]
  rw [hset]
  refine probReal_iInter_eq_one fun k ↦ ?_
  have hm : MeasurableSet (S k) :=
    G.measurableSet_bondGlobalInfEvent.preimage (measurable_timeIndexedBidirectionalLink G k)
  refine measure_compl_eq_zero_of_real_eq_one hm ?_
  rw [← map_measureReal_apply (measurable_timeIndexedBidirectionalLink G k)
    G.measurableSet_bondGlobalInfEvent,
    map_timeIndexedBidirectionalLink_bernoulliHomMeasure]
  refine bondRemoval_subcritical_infCluster hconn (v₀ := v₀) ?_
  rw [coe_linkRemovalUnit]
  exact (dropRate_lt_threshold_iff (bondRemovalCritProb_mem_Icc G v₀) p_d.2).mp hpd

/-- **Repaired Corollary 1 (`repaired_corollary_1_uniform`, simultaneous all-time version)**:
Under the hypotheses of `repaired_corollary_1`, for **every** horizon
$B \ge B_0 (B^* + 1) - 1$, with probability `1` on the time-indexed packet-drop space
`Sym2 V × ℕ × Bool → Bool`, **simultaneously for all** $k \in \mathbb{N}$ the $(B + 1)$-step
random union network `timeIndexedDynamicUnionGraph H_seq k (B + 1) ω` contains an infinite
connected component. -/
theorem repaired_corollary_1_uniform {V : Type*} [Countable V] (H_seq : ℕ → SimpleGraph V)
    (H : SimpleGraph V) (hH_conn : H.Connected) {v₀ : V} (B₀ : ℕ) (hB₀ : 1 ≤ B₀)
    (hcover : ∀ k : ℕ, H ≤ ⨆ s : Fin B₀, H_seq (k + s.val))
    (p_d : unitInterval) (B_star : ℕ)
    (hB_star : (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B_star + 1) < bondRemovalCritProb H v₀)
    (B : ℕ) (hB : B₀ * (B_star + 1) - 1 ≤ B) :
    (bernoulliHomMeasure (Sym2 V × ℕ × Bool) (σ p_d)).real
      {ω | ∀ k : ℕ, ∃ v : V,
        {u | (timeIndexedDynamicUnionGraph H_seq k (B + 1) ω).Reachable v u}.Infinite} = 1 := by
  let S : ℕ → Set (Sym2 V × ℕ × Bool → Bool) := fun k ↦
    {ω | ∃ v : V, {u | (timeIndexedDynamicUnionGraph H_seq k (B + 1) ω).Reachable v u}.Infinite}
  have hset : {ω | ∀ k : ℕ, ∃ v : V,
        {u | (timeIndexedDynamicUnionGraph H_seq k (B + 1) ω).Reachable v u}.Infinite} =
      ⋂ k : ℕ, S k := by
    ext ω; simp [S]
  rw [hset]
  refine probReal_iInter_eq_one fun k ↦ ?_
  have hB_mul : B₀ * (B_star + 1) ≤ B + 1 := by
    rw [← Nat.sub_add_cancel (Nat.mul_pos hB₀ (Nat.succ_pos B_star))]
    exact Nat.add_le_add_right hB 1
  have hex_step : ∀ (e : H.edgeSet) (r : Fin (B_star + 1)),
      ∃ s : Fin B₀, (H_seq (k + (r.val * B₀ + s.val))).Adj e.val.out.1 e.val.out.2 := by
    intro e r
    have hadj_H : H.Adj e.val.out.1 e.val.out.2 := by
      have hout : s(e.val.out.1, e.val.out.2) = e.val := Quot.out_eq e.val
      rw [← H.mem_edgeSet, hout]
      exact e.2
    have hsup := hcover (k + r.val * B₀) hadj_H
    rw [SimpleGraph.iSup_adj] at hsup
    obtain ⟨s, hs⟩ := hsup
    exact ⟨s, by rwa [add_assoc] at hs⟩
  choose s_of hs_of using hex_step
  let stepIdx (e : H.edgeSet) (r : Fin (B_star + 1)) : Fin (B + 1) :=
    ⟨r.val * B₀ + (s_of e r).val, by
      have hr : r.val + 1 ≤ B_star + 1 := r.isLt
      have hs : (s_of e r).val < B₀ := (s_of e r).isLt
      have hmul : (r.val + 1) * B₀ ≤ (B_star + 1) * B₀ := Nat.mul_le_mul_right B₀ hr
      rw [add_mul, one_mul, mul_comm (B_star + 1) B₀] at hmul
      omega⟩
  have hstepIdx_inj : ∀ e : H.edgeSet, Function.Injective (stepIdx e) := by
    intro e r₁ r₂ h
    have hval := congrArg Fin.val h
    simp only [stepIdx] at hval
    have hs1 : (s_of e r₁).val < B₀ := (s_of e r₁).isLt
    have hs2 : (s_of e r₂).val < B₀ := (s_of e r₂).isLt
    have hr_eq : r₁.val = r₂.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (r₁.val + 1) * B₀ ≤ r₂.val * B₀ := Nat.mul_le_mul_right B₀ hlt
        rw [add_mul, one_mul] at this
        omega
      · have : (r₂.val + 1) * B₀ ≤ r₁.val * B₀ := Nat.mul_le_mul_right B₀ hlt
        rw [add_mul, one_mul] at this
        omega
    exact Fin.ext hr_eq
  let emb : H.edgeSet × Fin (B_star + 1) × Bool → Sym2 V × ℕ × Bool :=
    fun x ↦ (x.1.val, k + (stepIdx x.1 x.2.1).val, x.2.2)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨e₁, r₁, d₁⟩ ⟨e₂, r₂, d₂⟩ h
    have he : e₁ = e₂ := Subtype.ext (congrArg Prod.fst h)
    subst he
    have hstep_val : k + (stepIdx e₁ r₁).val = k + (stepIdx e₁ r₂).val :=
      congrArg (fun p ↦ p.2.1) h
    have hr : r₁ = r₂ := hstepIdx_inj e₁ (Fin.ext (Nat.add_left_cancel hstep_val))
    have hd : d₁ = d₂ := congrArg (fun p ↦ p.2.2) h
    simp [hr, hd]
  let E : Set (H.edgeSet × Fin (B_star + 1) × Bool → Bool) :=
    unionBidirectionalLink H B_star ⁻¹' H.bondGlobalInfEvent
  let M : Set (Sym2 V × ℕ × Bool → Bool) := (fun ω x ↦ ω (emb x)) ⁻¹' E
  have hmE : MeasurableSet E :=
    H.measurableSet_bondGlobalInfEvent.preimage (measurable_unionBidirectionalLink H B_star)
  have hmM : MeasurableSet M :=
    hmE.preimage (Measurable.of_eval fun x ↦ measurable_pi_apply (emb x))
  have hM_sub : M ⊆ S k := by
    intro ω hω
    obtain ⟨v, hv⟩ := hω
    refine ⟨v, hv.mono fun u hu ↦ SimpleGraph.Reachable.mono (fun x y hxy ↦ ?_) hu⟩
    obtain ⟨hadj_H, hlink⟩ := (H.bondOpenGraph_adj _ x y).mp hxy
    simp only [unionBidirectionalLink, decide_eq_true_eq] at hlink
    obtain ⟨r, h1, h2⟩ := hlink
    let e : H.edgeSet := ⟨s(x, y), H.mem_edgeSet.mpr hadj_H⟩
    have hadj_seq := hs_of e r
    refine ⟨stepIdx e r, ?_⟩
    have hout : s(e.val.out.1, e.val.out.2) = s(x, y) := Quot.out_eq s(x, y)
    rcases Sym2.eq_iff.mp hout with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have h1' : ω (emb (e, r, true)) = true := by simpa [emb, e, hx, hy] using h1
      have h2' : ω (emb (e, r, false)) = true := by simpa [emb, e, hx, hy] using h2
      have hadj_xy : (H_seq (k + (stepIdx e r).val)).Adj x y := by
        simpa [stepIdx, hx, hy] using hadj_seq
      exact ⟨hadj_xy, h1', h2'⟩
    · have h1' : ω (emb (e, r, true)) = true := by simpa [emb, e, hx, hy] using h1
      have h2' : ω (emb (e, r, false)) = true := by simpa [emb, e, hx, hy] using h2
      have hadj_yx : (H_seq (k + (stepIdx e r).val)).Adj y x := by
        simpa [stepIdx, hx, hy] using hadj_seq
      exact ⟨hadj_yx.symm, h1', h2'⟩
  have hM_one : (bernoulliHomMeasure (Sym2 V × ℕ × Bool) (σ p_d)).real M = 1 := by
    have hpre : (bernoulliHomMeasure (Sym2 V × ℕ × Bool) (σ p_d)).real M =
        (bernoulliHomMeasure (H.edgeSet × Fin (B_star + 1) × Bool) (σ p_d)).real E := by
      have hmp := SimpleGraph.map_precomp_bernoulliHomMeasure hemb_inj (σ p_d)
      rw [← hmp, map_measureReal_apply (Measurable.of_eval fun x ↦ measurable_pi_apply (emb x)) hmE]
    rw [hpre]
    exact thm_drop_union_percolates H hH_conn p_d B_star hB_star
  exact measure_mono_null (Set.compl_subset_compl.mpr hM_sub)
    (measure_compl_eq_zero_of_real_eq_one hmM hM_one)

/-- **Repaired Corollary 1 (`repaired_corollary_1_succ_uniform`, simultaneous all-time version)**:
When $H$ is contained in every $(B_0 + 1)$-step union $\bigsqcup_{s=0}^{B_0} H_{\mathrm{seq}}(k +
s)$, simultaneous all-time uniform percolation holds with probability `1` for every
$B \ge (B_0 + 1)(B^* + 1) - 1$. -/
theorem repaired_corollary_1_succ_uniform {V : Type*} [Countable V] (H_seq : ℕ → SimpleGraph V)
    (H : SimpleGraph V) (hH_conn : H.Connected) {v₀ : V} (B₀ : ℕ)
    (hcover : ∀ k : ℕ, H ≤ ⨆ s : Fin (B₀ + 1), H_seq (k + s.val))
    (p_d : unitInterval) (B_star : ℕ)
    (hB_star : (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B_star + 1) < bondRemovalCritProb H v₀)
    (B : ℕ) (hB : (B₀ + 1) * (B_star + 1) - 1 ≤ B) :
    (bernoulliHomMeasure (Sym2 V × ℕ × Bool) (σ p_d)).real
      {ω | ∀ k : ℕ, ∃ v : V,
        {u | (timeIndexedDynamicUnionGraph H_seq k (B + 1) ω).Reachable v u}.Infinite} = 1 :=
  repaired_corollary_1_uniform H_seq H hH_conn (B₀ + 1) (Nat.le_add_left 1 B₀) hcover p_d B_star
    hB_star B hB

/-- **Remark 2 (simultaneous all-time heterogeneous and time-varying packet drop rates)**:
If bidirectional packet drop rates $p_{ij}(t)$ vary arbitrarily across edges, time steps
$t \in \mathbb{N}$, and directions with uniform upper bound $p_{ij}(t) \le p_d$, where
$(2 p_d - p_d^2)^{B + 1} < p_c$, then with probability `1` **simultaneously for all**
$k \in \mathbb{N}$ the $(B + 1)$-step union graph
`G.bondOpenGraph (timeIndexedUnionBidirectionalLink G k B ω)` contains an infinite connected
component. -/
theorem remark_2_uniform_heterogeneous_drop_rates {V : Type*} [Countable V] (G : SimpleGraph V)
    (hconn : G.Connected) {v₀ : V} (B : ℕ)
    (p_drop : G.edgeSet × ℕ × Bool → unitInterval) (p_d : unitInterval)
    (hle : ∀ x, p_drop x ≤ p_d)
    (hB : (2 * (p_d : ℝ) - (p_d : ℝ) ^ 2) ^ (B + 1) < bondRemovalCritProb G v₀) :
    (bernoulliProdMeasure (fun x ↦ σ (p_drop x))).real
      {ω | ∀ k : ℕ, timeIndexedUnionBidirectionalLink G k B ω ∈ G.bondGlobalInfEvent} = 1 := by
  classical
  let S : ℕ → Set (G.edgeSet × ℕ × Bool → Bool) :=
    fun k ↦ timeIndexedUnionBidirectionalLink G k B ⁻¹' G.bondGlobalInfEvent
  have hset : {ω | ∀ k : ℕ, timeIndexedUnionBidirectionalLink G k B ω ∈ G.bondGlobalInfEvent} =
      ⋂ k : ℕ, S k := by
    ext ω; simp [S]
  rw [hset]
  refine probReal_iInter_eq_one fun k ↦ ?_
  have hm : MeasurableSet (S k) :=
    G.measurableSet_bondGlobalInfEvent.preimage (measurable_timeIndexedUnionBidirectionalLink G k B)
  have hup : IsUpperSet (S k) := by
    intro ω₁ ω₂ h12 hω₁
    refine G.isUpperSet_bondGlobalInfEvent (fun e ↦ ?_) hω₁
    rw [Bool.le_iff_imp]
    simp only [timeIndexedUnionBidirectionalLink, decide_eq_true_eq]
    rintro ⟨t, ht, hf⟩
    exact ⟨t, Bool.le_iff_imp.mp (h12 (e, k + t.val, true)) ht,
      Bool.le_iff_imp.mp (h12 (e, k + t.val, false)) hf⟩
  have hq_le : (fun _ : G.edgeSet × ℕ × Bool ↦ σ p_d) ≤ fun x ↦ σ (p_drop x) := by
    intro x
    rw [← Subtype.coe_le_coe, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    linarith [Subtype.coe_le_coe.mpr (hle x)]
  have hhom : (bernoulliHomMeasure (G.edgeSet × ℕ × Bool) (σ p_d)).real (S k) = 1 := by
    rw [← map_measureReal_apply (measurable_timeIndexedUnionBidirectionalLink G k B)
      G.measurableSet_bondGlobalInfEvent,
      map_timeIndexedUnionBidirectionalLink_bernoulliHomMeasure]
    exact bondRemoval_subcritical_infCluster hconn (by simpa [coe_unionLinkRemovalUnit] using hB)
  have hdom : (bernoulliHomMeasure (G.edgeSet × ℕ × Bool) (σ p_d)).real (S k) ≤
      (bernoulliProdMeasure (fun x ↦ σ (p_drop x))).real (S k) := by
    rw [bernoulliHomMeasure_def]
    exact bernoulliProdMeasure_real_mono_of_isUpperSet hq_le hup hm
  exact measure_compl_eq_zero_of_real_eq_one hm (le_antisymm measureReal_le_one (hhom ▸ hdom))

end TimeIndexedUniformConnectivity

end Papers.arxiv_2208_14116
