module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Zero-sum continuous-time
   Markov games with one-side stopping", arXiv:2208.03701, https://arxiv.org/abs/2208.03701.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03701.GameValues
import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Suboptimal Feedback Strategies, Contact Stopping Times, and Verification Propositions

This module formalizes Section 4 of Yurii Averboukh, *Zero-sum continuous-time Markov games with
one-side stopping* (`arXiv:2208.03701`,
`th39_markov_stopping_e.tex`):

- Measurable feedback selectors `firstSuboptimalStrategy` ($\hat{u}_\phi$, `(163)`) and
  `secondSuboptimalStrategy` ($\tilde{v}_\phi$, `(192)`) constructed via the
  Kuratowski–Ryll-Nardzewski selection theorem (`MeasureTheory.measurableSelection`), together
  with their feedback measurability (`IsFeedbackStrategy`) and pointwise Hamiltonian optimality.
- The contact stopping time `contactStoppingTime` ($\hat{\tau}_{\phi, t_0}$, `(170)`), attainment
  of the contact condition at $\hat{\tau}_{\phi, t_0}$, and $\mathbb{F}_{t_0}$-stopping-time
  measurability (`isHorizonStoppingTime_contactStoppingTime`).
- The piecewise-constant càdlàg $\varepsilon$-suboptimal stopping rule `epsSuboptimalStoppingRule`
  ($\vartheta_{\varphi, \varepsilon}$) and its terminal suboptimality bound.
-/

public section

namespace Papers.arxiv_2208_03701

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped NNReal Topology

/-! ### 1. Measurable Feedback Selectors `(163)` and `(192)` -/

section MeasurableSelectors

private lemma tube_uniform_nhds_compact {X K : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [CompactSpace K] {Φ : X × K → ℝ}
    (hΦ : Continuous Φ) (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 x₀, ∀ x ∈ W, ∀ y : K, |Φ (x, y) - Φ (x₀, y)| < ε := by
  have hex (y : K) : ∃ W ∈ 𝓝 x₀, ∃ O ∈ 𝓝 y, ∀ p ∈ W ×ˢ O, |Φ p - Φ (x₀, y)| < ε / 2 := by
    have hmem := hΦ.continuousAt (x := (x₀, y)) (Metric.ball_mem_nhds _ (half_pos hε))
    rw [nhds_prod_eq] at hmem
    obtain ⟨W, hW, O, hO, hsub⟩ := Filter.mem_prod_iff.mp hmem
    exact ⟨W, hW, O, hO, fun p hp ↦ hsub hp⟩
  choose W hW O hO hsub using hex
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover O (fun y _ ↦ hO y)
  refine ⟨⋂ y ∈ t, W y, (Filter.biInter_mem t.finite_toSet).mpr fun y _ ↦ hW y, fun x hx y ↦ ?_⟩
  obtain ⟨y₀, hy₀, hy_mem⟩ := Set.mem_iUnion₂.mp (ht.2 (Set.mem_univ y))
  have h1 := hsub y₀ (x, y) ⟨(Set.mem_iInter₂.mp hx) y₀ hy₀, hy_mem⟩
  have h2 := hsub y₀ (x₀, y) ⟨mem_of_mem_nhds (hW y₀), hy_mem⟩
  linarith [abs_sub_le (Φ (x, y)) (Φ (x₀, y₀)) (Φ (x₀, y)), abs_sub_comm (Φ (x₀, y₀)) (Φ (x₀, y))]

private lemma continuous_iSup_compact {X K : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [CompactSpace K] [Nonempty K] {Φ : X × K → ℝ}
    (hΦ : Continuous Φ) : Continuous (fun x : X ↦ ⨆ y : K, Φ (x, y)) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff']; intro ε hε
  obtain ⟨W, hW, hW_spec⟩ := tube_uniform_nhds_compact hΦ x₀ (half_pos hε)
  have hbdd (x : X) : BddAbove (Set.range fun y : K ↦ Φ (x, y)) :=
    (isCompact_range (hΦ.comp (continuous_const.prodMk continuous_id))).bddAbove
  filter_upwards [hW] with x hx
  exact lt_of_le_of_lt (abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (ciSup_le fun y ↦ by
        linarith [(abs_sub_le_iff.mp (hW_spec x hx y).le).1, le_ciSup (hbdd x₀) y]),
      sub_le_iff_le_add'.mpr (ciSup_le fun y ↦ by
        linarith [(abs_sub_le_iff.mp (hW_spec x hx y).le).2, le_ciSup (hbdd x) y])⟩)
    (half_lt_self hε)

private lemma continuous_iInf_compact {X K : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [CompactSpace K] [Nonempty K] {Φ : X × K → ℝ}
    (hΦ : Continuous Φ) : Continuous (fun x : X ↦ ⨅ y : K, Φ (x, y)) := by
  convert (continuous_iSup_compact hΦ.neg).neg using 1; ext x
  have hbdd_s : BddAbove (Set.range fun y : K ↦ -Φ (x, y)) :=
    (isCompact_range (hΦ.neg.comp (continuous_const.prodMk continuous_id))).bddAbove
  have hbdd_i : BddBelow (Set.range fun y : K ↦ Φ (x, y)) :=
    (isCompact_range (hΦ.comp (continuous_const.prodMk continuous_id))).bddBelow
  exact le_antisymm
    (le_neg.mp (ciSup_le fun y ↦ neg_le.mp (by rw [neg_neg]; exact ciInf_le hbdd_i y)))
    (le_ciInf fun y ↦ neg_le.mp (le_ciSup hbdd_s y))

private lemma isEffrosMeasurable_argmin_of_continuous {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [CompactSpace Y]
    {F : X × Y → ℝ} (hF : Continuous F) {m : X → ℝ} (hm : Continuous m)
    (hne : ∀ x : X, ({y : Y | F (x, y) = m x}).Nonempty) :
    MeasureTheory.IsEffrosMeasurable (fun x : X ↦ {y : Y | F (x, y) = m x}) := by
  rw [MeasureTheory.isEffrosMeasurable_iff]; intro O hO
  by_cases hO_univ : O = Set.univ
  · subst hO_univ
    rw [show SetValuedMap.preimage (fun x : X ↦ {y : Y | F (x, y) = m x}) Set.univ = Set.univ by
      ext x; simp [hne x]]
    exact MeasurableSet.univ
  · have hOc_ne : Oᶜ.Nonempty := Set.nonempty_compl.mpr hO_univ
    let K : ℕ → Set Y := fun n ↦ {y : Y | 1 / ((n : ℝ) + 1) ≤ Metric.infDist y Oᶜ}
    have hO_eq : O = ⋃ n : ℕ, K n := by
      ext y; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, K]
      refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne Metric.infDist_nonneg
          (Ne.symm ((hO.isClosed_compl.mem_iff_infDist_zero hOc_ne).not.mp (by simpa using hy))))
        exact ⟨n, hn.le⟩
      · simpa using (hO.isClosed_compl.mem_iff_infDist_zero hOc_ne).not.mpr
          (lt_of_lt_of_le (by positivity) hn).ne'
    rw [hO_eq, SetValuedMap.preimage_iUnion]
    refine MeasurableSet.iUnion fun n ↦ ?_
    let E : Set (X × Y) := {p : X × Y | p.2 ∈ K n ∧ F p = m p.1}
    have hE_closed : IsClosed E :=
      ((isClosed_le continuous_const (Metric.continuous_infDist_pt Oᶜ)).preimage
        continuous_snd).inter (isClosed_eq hF (hm.comp continuous_fst))
    rw [show SetValuedMap.preimage (fun x : X ↦ {y : Y | F (x, y) = m x}) (K n) = Prod.fst '' E by
      ext x; simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, E]
      exact ⟨fun ⟨y, h1, h2⟩ ↦ ⟨y, h2, h1⟩, fun ⟨y, h1, h2⟩ ↦ ⟨y, h2, h1⟩⟩]
    exact (hE_closed.isCompact.image continuous_fst).isClosed.measurableSet

private lemma continuous_hamiltonianTerm {S U V : Type*} [Fintype S]
    [TopologicalSpace U] [TopologicalSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) (i : S) :
    Continuous (fun q : Set.Icc (0 : ℝ) T × U × V ↦
      ∑ j, Q q.1.1 q.2.1 q.2.2 i j * φ q.1.1 j + h q.1.1 i q.2.1 q.2.2) := by
  have hproj : Continuous (fun q : Set.Icc (0 : ℝ) T × U × V ↦ (q.1.1, q.2.1, q.2.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine (continuous_finsetSum _ fun j _ ↦
    ((hData.continuousOn_Q i j).comp_continuous hproj fun q ↦ ⟨q.1.2, trivial, trivial⟩).mul
      ((hφ j).comp_continuous (continuous_subtype_val.comp continuous_fst) fun q ↦ q.1.2)).add
    ((hData.continuousOn_h i).comp_continuous hproj fun q ↦ ⟨q.1.2, trivial, trivial⟩)

private lemma continuous_upperVal {S U V : Type*} [Fintype S]
    [TopologicalSpace U] [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) (i : S) :
    Continuous (fun p : Set.Icc (0 : ℝ) T × U ↦
      ⨆ v : V, (∑ j, Q p.1.1 p.2 v i j * φ p.1.1 j + h p.1.1 i p.2 v)) :=
  continuous_iSup_compact ((continuous_hamiltonianTerm hData hφ i).comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))

private lemma continuous_lowerVal {S U V : Type*} [Fintype S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U] [TopologicalSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) (i : S) :
    Continuous (fun p : Set.Icc (0 : ℝ) T × V ↦
      ⨅ u : U, (∑ j, Q p.1.1 u p.2 i j * φ p.1.1 j + h p.1.1 i u p.2)) :=
  continuous_iInf_compact ((continuous_hamiltonianTerm hData hφ i).comp
    (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd)))

private lemma argopt_measurableSelection {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {F : X × Y → ℝ} (hF : Continuous F) {m : X → ℝ} (hm : Continuous m)
    (hne : ∀ x : X, ({y : Y | F (x, y) = m x}).Nonempty) :
    ∃ s : X → Y, Measurable s ∧ ∀ x : X, F (x, s x) = m x :=
  let hcl : ∀ x : X, IsClosed {y : Y | F (x, y) = m x} :=
    fun _ ↦ isClosed_eq (hF.comp (continuous_const.prodMk continuous_id)) continuous_const
  let heff := isEffrosMeasurable_argmin_of_continuous hF hm hne
  ⟨MeasureTheory.measurableSelection hne hcl heff,
    MeasureTheory.measurable_measurableSelection hne hcl heff,
    fun x ↦ MeasureTheory.measurableSelection_mem hne hcl heff x⟩

private lemma upperVal_argmin_nonempty {S U V : Type*} [Fintype S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) (i : S)
    (t : Set.Icc (0 : ℝ) T) :
    ({u : U | (⨆ v : V, ∑ j, Q t.1 u v i j * φ t.1 j + h t.1 i u v) =
      ⨅ y : U, ⨆ v : V, ∑ j, Q t.1 y v i j * φ t.1 j + h t.1 i y v}).Nonempty := by
  have hF := (continuous_upperVal hData hφ i).comp ((continuous_const (y := t)).prodMk
    continuous_id)
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  exact ⟨u₀, le_antisymm (le_ciInf fun u ↦ hu₀ (Set.mem_univ u))
    (ciInf_le (isCompact_range hF).bddBelow u₀)⟩

private noncomputable def firstSuboptimalSelector {S U V : Type*} [Fintype S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) (i : S) :
    Set.Icc (0 : ℝ) T → U :=
  (argopt_measurableSelection (continuous_upperVal hData hφ i)
    (continuous_iInf_compact (continuous_upperVal hData hφ i))
    (upperVal_argmin_nonempty hData hφ i)).choose

private lemma firstSuboptimalSelector_spec {S U V : Type*} [Fintype S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) (i : S) :
    Measurable (firstSuboptimalSelector hData hφ i) ∧
      ∀ t : Set.Icc (0 : ℝ) T,
        (⨆ v : V, ∑ j, Q t.1 (firstSuboptimalSelector hData hφ i t) v i j * φ t.1 j +
            h t.1 i (firstSuboptimalSelector hData hφ i t) v) =
          ⨅ y : U, ⨆ v : V, ∑ j, Q t.1 y v i j * φ t.1 j + h t.1 i y v :=
  (argopt_measurableSelection (continuous_upperVal hData hφ i)
    (continuous_iInf_compact (continuous_upperVal hData hφ i))
    (upperVal_argmin_nonempty hData hφ i)).choose_spec

private lemma lowerVal_argmax_nonempty {S U V : Type*} [Fintype S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) (i : S)
    (t : Set.Icc (0 : ℝ) T) :
    ({v : V | (⨅ u : U, ∑ j, Q t.1 u v i j * φ t.1 j + h t.1 i u v) =
      ⨆ y : V, ⨅ u : U, ∑ j, Q t.1 u y i j * φ t.1 j + h t.1 i u y}).Nonempty := by
  have hG := (continuous_lowerVal hData hφ i).comp ((continuous_const (y := t)).prodMk
    continuous_id)
  obtain ⟨v₀, _, hv₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hG.continuousOn
  exact ⟨v₀, le_antisymm (le_ciSup (isCompact_range hG).bddAbove v₀)
    (ciSup_le fun v ↦ hv₀ (Set.mem_univ v))⟩

private noncomputable def secondSuboptimalSelector {S U V : Type*} [Fintype S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [MetricSpace V] [CompactSpace V] [Nonempty V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) (i : S) :
    Set.Icc (0 : ℝ) T → V :=
  (argopt_measurableSelection (continuous_lowerVal hData hφ i)
    (continuous_iSup_compact (continuous_lowerVal hData hφ i))
    (lowerVal_argmax_nonempty hData hφ i)).choose

private lemma secondSuboptimalSelector_spec {S U V : Type*} [Fintype S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [MetricSpace V] [CompactSpace V] [Nonempty V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) (i : S) :
    Measurable (secondSuboptimalSelector hData hφ i) ∧
      ∀ t : Set.Icc (0 : ℝ) T,
        (⨅ u : U, ∑ j, Q t.1 u (secondSuboptimalSelector hData hφ i t) i j * φ t.1 j +
            h t.1 i u (secondSuboptimalSelector hData hφ i t)) =
          ⨆ y : V, ⨅ u : U, ∑ j, Q t.1 u y i j * φ t.1 j + h t.1 i u y :=
  (argopt_measurableSelection (continuous_lowerVal hData hφ i)
    (continuous_iSup_compact (continuous_lowerVal hData hφ i))
    (lowerVal_argmax_nonempty hData hφ i)).choose_spec

/-- First player's suboptimal feedback strategy $\hat{u}_\phi \in \mathcal{U}_{\mathrm{fb}}$
(`(163)`, `th39_markov_stopping_e.tex`), defined via measurable
selection of a minimizer of $u \mapsto \sup_{v \in V} [\sum_j Q_{i,j}(t, u, v)\phi(t, j) +
h(t, i, u, v)]$. -/
noncomputable def firstSuboptimalStrategy {S U V : Type*} [Fintype S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    (Q : ℝ → U → V → Matrix S S ℝ) (h : ℝ → S → U → V → ℝ) (T : ℝ)
    (φ : ℝ → S → ℝ) (t : Set.Icc (0 : ℝ) T) (i : S) : U := by
  classical
  by_cases hcond : (∃ g : ℝ → S → ℝ, IsMarkovGameData Q g h T) ∧
      (∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T))
  · exact firstSuboptimalSelector hcond.1.choose_spec hcond.2 i t
  · exact Classical.arbitrary U

private lemma firstSuboptimalStrategy_eq {S U V : Type*} [Fintype S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) :
    ∃ (g' : ℝ → S → ℝ) (hData' : IsMarkovGameData Q g' h T),
      firstSuboptimalStrategy Q h T φ = fun t i ↦ firstSuboptimalSelector hData' hφ i t := by
  classical
  have hcond : (∃ g', IsMarkovGameData Q g' h T) ∧
      (∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) := ⟨⟨g, hData⟩, hφ⟩
  refine ⟨hcond.1.choose, hcond.1.choose_spec, ?_⟩
  ext t i; simp only [firstSuboptimalStrategy]; rw [dite_eq_left_of_eq_true (eq_true hcond)]

/-- `firstSuboptimalStrategy` is a measurable feedback strategy $\hat{u}_\phi \in
\mathcal{U}_{\mathrm{fb}}$. -/
theorem isFeedbackStrategy_firstSuboptimalStrategy {S U V : Type*} [Fintype S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) :
    IsFeedbackStrategy S U T (firstSuboptimalStrategy Q h T φ) := by
  obtain ⟨_, hData', heq⟩ := firstSuboptimalStrategy_eq hData hφ
  intro i; rw [heq]; exact (firstSuboptimalSelector_spec hData' hφ i).1

/-- Pointwise Hamiltonian optimality of `firstSuboptimalStrategy`: for every $t \in [0, T]$,
$i \in \mathcal{S}$, and $v \in V$,
$\sum_j Q_{i,j}(t, \hat{u}_\phi(t, i), v)\phi(t, j) + h(t, i, \hat{u}_\phi(t, i), v) \le
H_i(t, \phi(t))$. -/
theorem firstSuboptimalStrategy_optimal {S U V : Type*} [Fintype S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T))
    (t : Set.Icc (0 : ℝ) T) (i : S) (v : V) :
    ∑ j, Q t.1 (firstSuboptimalStrategy Q h T φ t i) v i j * φ t.1 j +
        h t.1 i (firstSuboptimalStrategy Q h T φ t i) v ≤
      zachrissonHamiltonian Q h T t.1 i (φ t.1) := by
  obtain ⟨_, hData', heq⟩ := firstSuboptimalStrategy_eq hData hφ
  have hmem := (firstSuboptimalSelector_spec hData' hφ i).2 t
  rw [heq, zachrissonHamiltonian_def, ← hmem]
  have hcont := (continuous_hamiltonianTerm hData hφ i).comp
    ((continuous_const (y := t)).prodMk
      ((continuous_const (y := firstSuboptimalSelector hData' hφ i t)).prodMk continuous_id))
  exact le_ciSup (isCompact_range hcont).bddAbove v

/-- Second player's suboptimal feedback strategy $\tilde{v}_\phi \in \mathcal{V}_{\mathrm{fb}}$
(`(192)`, `th39_markov_stopping_e.tex`), defined via measurable
selection of a maximizer of $v \mapsto \inf_{u \in U} [\sum_j Q_{i,j}(t, u, v)\phi(t, j) +
h(t, i, u, v)]$. -/
noncomputable def secondSuboptimalStrategy {S U V : Type*} [Fintype S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [MetricSpace V] [CompactSpace V] [Nonempty V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V] (Q : ℝ → U → V → Matrix S S ℝ)
    (h : ℝ → S → U → V → ℝ) (T : ℝ) (φ : ℝ → S → ℝ) (t : Set.Icc (0 : ℝ) T) (i : S) : V := by
  classical
  by_cases hcond : (∃ g : ℝ → S → ℝ, IsMarkovGameData Q g h T) ∧
      (∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T))
  · exact secondSuboptimalSelector hcond.1.choose_spec hcond.2 i t
  · exact Classical.arbitrary V

private lemma secondSuboptimalStrategy_eq {S U V : Type*} [Fintype S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [MetricSpace V] [CompactSpace V] [Nonempty V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) :
    ∃ (g' : ℝ → S → ℝ) (hData' : IsMarkovGameData Q g' h T),
      secondSuboptimalStrategy Q h T φ = fun t i ↦ secondSuboptimalSelector hData' hφ i t := by
  classical
  have hcond : (∃ g', IsMarkovGameData Q g' h T) ∧
      (∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) := ⟨⟨g, hData⟩, hφ⟩
  refine ⟨hcond.1.choose, hcond.1.choose_spec, ?_⟩
  ext t i; simp only [secondSuboptimalStrategy]; rw [dite_eq_left_of_eq_true (eq_true hcond)]

/-- `secondSuboptimalStrategy` is a measurable feedback strategy $\tilde{v}_\phi \in
\mathcal{V}_{\mathrm{fb}}$. -/
theorem isFeedbackStrategy_secondSuboptimalStrategy {S U V : Type*} [Fintype S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [MetricSpace V] [CompactSpace V] [Nonempty V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)) :
    IsFeedbackStrategy S V T (secondSuboptimalStrategy Q h T φ) := by
  obtain ⟨_, hData', heq⟩ := secondSuboptimalStrategy_eq hData hφ
  intro i; rw [heq]; exact (secondSuboptimalSelector_spec hData' hφ i).1

/-- Pointwise Hamiltonian optimality of `secondSuboptimalStrategy` under the Isaacs condition: for
every $t \in [0, T]$, $i \in \mathcal{S}$, and $u \in U$,
$H_i(t, \phi(t)) \le \sum_j Q_{i,j}(t, u, \tilde{v}_\phi(t, i))\phi(t, j) +
h(t, i, u, \tilde{v}_\phi(t, i))$. -/
theorem secondSuboptimalStrategy_optimal {S U V : Type*} [Fintype S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [MetricSpace V] [CompactSpace V] [Nonempty V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T : ℝ}
    (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : ∀ j, ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T))
    (t : Set.Icc (0 : ℝ) T) (i : S) (u : U) :
    zachrissonHamiltonian Q h T t.1 i (φ t.1) ≤
      ∑ j, Q t.1 u (secondSuboptimalStrategy Q h T φ t i) i j * φ t.1 j +
        h t.1 i u (secondSuboptimalStrategy Q h T φ t i) := by
  obtain ⟨_, hData', heq⟩ := secondSuboptimalStrategy_eq hData hφ
  have hmem := (secondSuboptimalSelector_spec hData' hφ i).2 t
  rw [heq, zachrissonHamiltonian_eq_sup_inf hData.isaacsCondition t.2, ← hmem]
  have hcont := (continuous_hamiltonianTerm hData hφ i).comp
    ((continuous_const (y := t)).prodMk
      (continuous_id.prodMk (continuous_const (y := secondSuboptimalSelector hData' hφ i t))))
  exact ciInf_le (isCompact_range hcont).bddBelow u

end MeasurableSelectors

/-! ### 2. Contact Stopping Time `(170)` and $\varepsilon$-Càdlàg Stopping Rule -/

section ContactAndEpsStopping

/-- Real-valued contact hitting set $\{r \in [t_0, T] : \phi(r, \omega(r)) = g(r, \omega(r))\}
\cup \{T\}$. -/
@[expose] def contactHitRealSet {S : Type*} (φ g : ℝ → S → ℝ) {T t₀ : ℝ}
    (ω : CadlagPath S T t₀) : Set ℝ :=
  {r : ℝ | ∃ (h1 : t₀ ≤ r) (h2 : r ≤ T),
    φ r (ω ⟨r, h1, h2⟩) = g r (ω ⟨r, h1, h2⟩)} ∪ {T}

lemma contactHitRealSet_def {S : Type*} (φ g : ℝ → S → ℝ) {T t₀ : ℝ}
    (ω : CadlagPath S T t₀) :
    contactHitRealSet φ g ω =
      {r : ℝ | ∃ (h1 : t₀ ≤ r) (h2 : r ≤ T),
        φ r (ω ⟨r, h1, h2⟩) = g r (ω ⟨r, h1, h2⟩)} ∪ {T} := rfl

lemma bddBelow_contactHitRealSet {S : Type*} (φ g : ℝ → S → ℝ) {T t₀ : ℝ}
    (ht₀T : t₀ ≤ T) (ω : CadlagPath S T t₀) :
    BddBelow (contactHitRealSet φ g ω) :=
  ⟨t₀, by rintro r (⟨h1, _, _⟩ | rfl); exacts [h1, ht₀T]⟩

/-- The contact stopping time $\hat{\tau}_{\phi, t_0}(\omega) = \inf(\{t \in [t_0, T] :
\phi(t, \omega(t)) = g(t, \omega(t))\} \cup \{T\})$ (`(170)`,
`th39_markov_stopping_e.tex`). -/
noncomputable def contactStoppingTime {S : Type*} (φ g : ℝ → S → ℝ) {T t₀ : ℝ}
    (ht₀T : t₀ ≤ T) (ω : CadlagPath S T t₀) : Set.Icc t₀ T :=
  ⟨sInf (contactHitRealSet φ g ω),
    ⟨le_csInf ⟨T, Or.inr rfl⟩ (by rintro r (⟨h1, _, _⟩ | rfl); exacts [h1, ht₀T]),
     csInf_le (bddBelow_contactHitRealSet φ g ht₀T ω) (Or.inr rfl)⟩⟩

lemma contactStoppingTime_le_of_eq {S : Type*} (φ g : ℝ → S → ℝ) {T t₀ : ℝ}
    (ht₀T : t₀ ≤ T) (ω : CadlagPath S T t₀) {t : Set.Icc t₀ T}
    (ht : φ t.1 (ω t) = g t.1 (ω t)) :
    contactStoppingTime φ g ht₀T ω ≤ t :=
  csInf_le (bddBelow_contactHitRealSet φ g ht₀T ω) (Or.inl ⟨t.2.1, t.2.2, ht⟩)

private lemma isRightConst_cadlagPath {S : Type*} {T t₀ : ℝ}
    (ω : CadlagPath S T t₀) (t : Set.Icc t₀ T) :
    ∃ δ > 0, ∀ s : Set.Icc t₀ T, t ≤ s → s.1 < t.1 + δ → ω s = ω t := by
  let _ : TopologicalSpace S := ⊥
  obtain ⟨δ, hδ, hprop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (ω.cadlag.1 t (@IsOpen.mem_nhds S ⊥ _ ({ω t} : Set S) trivial rfl)))
  refine ⟨δ, hδ, fun s hts hs_lt ↦ ?_⟩
  rcases eq_or_lt_of_le hts with rfl | hlt
  · rfl
  · refine hprop ?_ hlt
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt))]
    linarith

/-- Attainment of the contact identity $\phi(\hat{\tau}_{\phi, t_0}(\omega),
\omega(\hat{\tau}_{\phi, t_0}(\omega))) = g(\hat{\tau}_{\phi, t_0}(\omega),
\omega(\hat{\tau}_{\phi, t_0}(\omega)))$ when $\phi(T, \cdot) = g(T, \cdot)$ and $\phi, g$ are
continuous on $[0, T]$. -/
theorem contactStoppingTime_attained {S : Type*} {φ g : ℝ → S → ℝ} {T t₀ : ℝ}
    (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    (hTerm : ∀ i, φ T i = g T i)
    (hφ : ∀ i, ContinuousOn (fun t ↦ φ t i) (Set.Icc 0 T))
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Set.Icc 0 T))
    (ω : CadlagPath S T t₀) :
    let τ := contactStoppingTime φ g ht₀T ω
    φ τ.1 (ω τ) = g τ.1 (ω τ) := by
  intro τ
  let tT : Set.Icc t₀ T := ⟨T, Set.right_mem_Icc.mpr ht₀T⟩
  rcases eq_or_lt_of_le τ.2.2 with hτ_eq | hτ_lt
  · rw [show τ = tT from Subtype.ext hτ_eq]; exact hTerm (ω tT)
  · rcases isRightConst_cadlagPath ω τ with ⟨δ, hδ, hδ_eq⟩
    let ε : ℝ := min δ (T - τ.1)
    have hε : 0 < ε := lt_min hδ (sub_pos.mpr hτ_lt)
    have hex_seq (n : ℕ) : ∃ s : Set.Icc t₀ T,
        τ ≤ s ∧ s.1 < τ.1 + ε / ((n : ℝ) + 1) ∧ φ s.1 (ω s) = g s.1 (ω s) := by
      have hnot_lb : ¬ ∀ r ∈ contactHitRealSet φ g ω, τ.1 + ε / ((n : ℝ) + 1) ≤ r := fun hlb ↦
        not_le_of_gt (lt_add_of_pos_right _ (by positivity : 0 < ε / ((n : ℝ) + 1)))
          (le_csInf ⟨T, Or.inr rfl⟩ hlb)
      push Not at hnot_lb
      rcases hnot_lb with ⟨r, ⟨h1, h2, hr_eq⟩ | hr_eqT, hr_lt⟩
      · exact ⟨⟨r, h1, h2⟩, contactStoppingTime_le_of_eq φ g ht₀T ω hr_eq, hr_lt, hr_eq⟩
      · rw [Set.mem_singleton_iff] at hr_eqT; subst hr_eqT
        linarith [div_le_self hε.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1),
          min_le_right δ (r - τ.1)]
    choose s hs_ge hs_lt hs_eq using hex_seq
    have hs_state (n : ℕ) : ω (s n) = ω τ := hδ_eq (s n) (hs_ge n)
      (by linarith [div_le_self hε.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1),
        min_le_left δ (T - τ.1), hs_lt n])
    have htend : Tendsto (fun n : ℕ ↦ (s n).1) atTop (𝓝 τ.1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
        (fun n ↦ hs_ge n) (fun n ↦ (hs_lt n).le)
    have hlim : Tendsto (fun n : ℕ ↦ φ (s n).1 (ω τ) - g (s n).1 (ω τ)) atTop
        (𝓝 (φ τ.1 (ω τ) - g τ.1 (ω τ))) :=
      (((hφ (ω τ)).sub (hg (ω τ))) τ.1 ⟨le_trans ht₀₀ τ.2.1, τ.2.2⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
          (Filter.Eventually.of_forall fun n ↦ ⟨le_trans ht₀₀ (s n).2.1, (s n).2.2⟩))
    rw [show (fun n : ℕ ↦ φ (s n).1 (ω τ) - g (s n).1 (ω τ)) = fun _ ↦ (0 : ℝ) by
      ext n; rw [← hs_state n, hs_eq n, sub_self]] at hlim
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- The contact stopping time $\hat{\tau}_{\phi, t_0}$ is an $\mathbb{F}_{t_0}$-stopping time
$\hat{\tau}_{\phi, t_0} \in \mathcal{T}_{t_0}$. -/
theorem isHorizonStoppingTime_contactStoppingTime {S : Type*} [Fintype S]
    {φ g : ℝ → S → ℝ} {T t₀ : ℝ}
    (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    (hTerm : ∀ i, φ T i = g T i)
    (hφ : ∀ i, ContinuousOn (fun t ↦ φ t i) (Set.Icc 0 T))
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Set.Icc 0 T)) :
    IsHorizonStoppingTime S T t₀ (contactStoppingTime φ g ht₀T) := by
  rw [isHorizonStoppingTime_iff]; intro t
  have htT : t.1 ≤ T := t.2.2
  rcases eq_or_lt_of_le htT with ht_eq | ht_lt
  · rw [show {ω : CadlagPath S T t₀ | contactStoppingTime φ g ht₀T ω ≤ t} = Set.univ by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
      change (contactStoppingTime φ g ht₀T ω).1 ≤ t.1; rw [ht_eq]
      exact (contactStoppingTime φ g ht₀T ω).2.2]
    exact MeasurableSet.univ
  · have hk_pos (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have heq : {ω : CadlagPath S T t₀ | contactStoppingTime φ g ht₀T ω ≤ t} =
        {ω : CadlagPath S T t₀ | φ t.1 (ω t) = g t.1 (ω t)} ∪
          ⋃ (k : ℕ), ⋂ (m : ℕ), ⋃ (q : ℚ) (hq1 : t₀ ≤ (q : ℝ))
            (hq2 : (q : ℝ) + 1 / ((k : ℝ) + 1) ≤ t.1),
            ({ω : CadlagPath S T t₀ |
                (|φ (q : ℝ) (ω ⟨(q : ℝ), hq1, by linarith [hk_pos k]⟩) -
                  g (q : ℝ) (ω ⟨(q : ℝ), hq1, by linarith [hk_pos k]⟩)| <
                    1 / ((m : ℝ) + 1))} ∩
             ⋂ (r : ℚ) (hr1 : (q : ℝ) ≤ (r : ℝ)) (hr2 : (r : ℝ) ≤ (q : ℝ) + 1 / ((k : ℝ) + 1)),
               {ω : CadlagPath S T t₀ |
                 ω ⟨(r : ℝ), hq1.trans hr1, by linarith⟩ =
                 ω ⟨(q : ℝ), hq1, by linarith [hk_pos k]⟩}) := by
      ext ω; simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_iInter, mem_inter_iff]
      refine ⟨fun hτ_le ↦ ?_, ?_⟩
      · have hatt := contactStoppingTime_attained ht₀₀ ht₀T hTerm hφ hg ω
        dsimp only at hatt
        rcases eq_or_lt_of_le hτ_le with h_eq | h_lt
        · left; rwa [← h_eq]
        · right; let τ := contactStoppingTime φ g ht₀T ω
          rcases isRightConst_cadlagPath ω τ with ⟨δ₁, hδ₁, hδ₁_eq⟩
          obtain ⟨k, hk⟩ :=
            exists_nat_one_div_lt (lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr h_lt)))
          have hk' : 1 / ((k : ℝ) + 1) < min (δ₁ / 2) ((t.1 - τ.1) / 2) := hk
          refine ⟨k, fun m ↦ ?_⟩
          obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousWithinAt_iff.mp
            (((hφ (ω τ)).sub (hg (ω τ))) τ.1 ⟨le_trans ht₀₀ τ.2.1, τ.2.2⟩)
            (1 / ((m : ℝ) + 1)) (by positivity)
          obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right τ.1
            (lt_min (half_pos hδ₁) (lt_min hδ₂ (half_pos (sub_pos.mpr h_lt)))))
          have hq1 : t₀ ≤ (q : ℝ) := τ.2.1.trans hq_gt.le
          have hq2 : (q : ℝ) + 1 / ((k : ℝ) + 1) ≤ t.1 := by
            linarith [min_le_right (δ₁ / 2) (min δ₂ ((t.1 - τ.1) / 2)),
              min_le_right δ₂ ((t.1 - τ.1) / 2), min_le_right (δ₁ / 2) ((t.1 - τ.1) / 2), hk']
          let qI : Set.Icc t₀ T := ⟨(q : ℝ), hq1, by linarith [hk_pos k]⟩
          have hq_state : ω qI = ω τ :=
            hδ₁_eq qI hq_gt.le (by linarith [min_le_left (δ₁ / 2) (min δ₂ ((t.1 - τ.1) / 2))])
          refine ⟨q, hq1, hq2, ?_, fun r hr1 hr2 ↦ ?_⟩
          · rw [hq_state]
            have hdist : dist (q : ℝ) τ.1 < δ₂ := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]
              linarith [min_le_right (δ₁ / 2) (min δ₂ ((t.1 - τ.1) / 2)),
                min_le_left δ₂ ((t.1 - τ.1) / 2)]
            have hsub := hδ₂_spec ⟨le_trans ht₀₀ hq1, by linarith [hk_pos k]⟩ hdist
            simp only [Pi.sub_apply, Real.dist_eq] at hsub; rwa [hatt, sub_self, sub_zero] at hsub
          · let rI : Set.Icc t₀ T := ⟨(r : ℝ), hq1.trans hr1, by linarith⟩
            have hr_state : ω rI = ω τ := hδ₁_eq rI (hq_gt.le.trans hr1) (by
              linarith [min_le_left (δ₁ / 2) (min δ₂ ((t.1 - τ.1) / 2)),
                min_le_left (δ₁ / 2) ((t.1 - τ.1) / 2), hk'])
            rw [hr_state, hq_state]
      · rintro (ht_eq | ⟨k, hk_all⟩)
        · exact contactStoppingTime_le_of_eq φ g ht₀T ω ht_eq
        · choose q hq1 hq2 hq_lt hq_const using hk_all
          have hq_le_T (m : ℕ) : (q m : ℝ) ≤ T := by linarith [hq2 m, hk_pos k]
          let qI : ℕ → Set.Icc t₀ T := fun m ↦ ⟨(q m : ℝ), hq1 m, hq_le_T m⟩
          obtain ⟨i₀, hinf⟩ := Finite.exists_infinite_fiber (fun m : ℕ ↦ ω (qI m))
          have hex_gt (N : ℕ) : ∃ m : ℕ, N < m ∧ ω (qI m) = i₀ :=
            let ⟨m, hm1, hm2⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt N; ⟨m, hm2, hm1⟩
          let subIdx : ℕ → ℕ := Nat.rec (hex_gt 0).choose (fun _ prev ↦ (hex_gt prev).choose)
          have hsub_mono : StrictMono subIdx :=
            strictMono_nat_of_lt_succ fun n ↦ (hex_gt (subIdx n)).choose_spec.1
          have hsub_state (l : ℕ) : ω (qI (subIdx l)) = i₀ := by
            cases l <;> exact (hex_gt _).choose_spec.2
          obtain ⟨r_star, hr_star_mem, ρ, hρ_mono, hρ_tend⟩ := isCompact_Icc.tendsto_subseq
            (fun l : ℕ ↦ (⟨hq1 (subIdx l), by linarith [hk_pos k, hq2 (subIdx l)]⟩ :
              (q (subIdx l) : ℝ) ∈ Set.Icc t₀ t.1))
          let s_star : Set.Icc t₀ T := ⟨r_star, hr_star_mem.1, hr_star_mem.2.trans htT⟩
          have hstate_star : ω s_star = i₀ := by
            rcases isRightConst_cadlagPath ω s_star with ⟨δ_R, hδ_R, hδ_R_eq⟩
            by_cases hinf_ge : ∃ l : ℕ, r_star ≤ (q (subIdx (ρ l)) : ℝ) ∧
                (q (subIdx (ρ l)) : ℝ) < r_star + δ_R
            · rcases hinf_ge with ⟨l, hge, hlt⟩
              exact (hδ_R_eq (qI (subIdx (ρ l))) hge hlt).symm.trans (hsub_state (ρ l))
            · push Not at hinf_ge
              rcases (Metric.tendsto_atTop.mp hρ_tend) _
                (lt_min hδ_R (show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) by positivity)) with ⟨L, hL⟩
              have hdistL := hL L le_rfl; dsimp only [Function.comp_def] at hdistL
              rw [Real.dist_eq, abs_lt] at hdistL
              have hltL : (q (subIdx (ρ L)) : ℝ) < r_star := by
                by_contra! hgeL
                linarith [hinf_ge L hgeL, min_le_left δ_R (1 / (2 * ((k : ℝ) + 1)))]
              have hr_lt_end : r_star < (q (subIdx (ρ L)) : ℝ) + 1 / ((k : ℝ) + 1) := by
                have h2 : 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by
                  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
                  linarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity]
                linarith [min_le_right δ_R (1 / (2 * ((k : ℝ) + 1)))]
              obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
                (lt_min hr_lt_end (lt_add_of_pos_right r_star hδ_R))
              let rI : Set.Icc t₀ T := ⟨(r : ℝ),
                (hq1 (subIdx (ρ L))).trans (hltL.le.trans hr1.le),
                by linarith [hq2 (subIdx (ρ L)), hr2.trans_le (min_le_left _ _), htT]⟩
              have h1 := hq_const (subIdx (ρ L)) r (hltL.le.trans hr1.le)
                (hr2.trans_le (min_le_left _ _)).le
              rwa [hδ_R_eq rI hr1.le (hr2.trans_le (min_le_right _ _)), hsub_state (ρ L)] at h1
          have hlim_abs := continuous_abs.continuousAt.tendsto.comp
            ((((hφ i₀).sub (hg i₀)) r_star
              ⟨le_trans ht₀₀ hr_star_mem.1, hr_star_mem.2.trans htT⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ_tend
                (Filter.Eventually.of_forall fun l ↦
                  ⟨le_trans ht₀₀ (hq1 (subIdx (ρ l))), hq_le_T (subIdx (ρ l))⟩)))
          have hzero_abs : Tendsto (fun l : ℕ ↦
              |φ (q (subIdx (ρ l)) : ℝ) i₀ - g (q (subIdx (ρ l)) : ℝ) i₀|) atTop (𝓝 0) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le
              (h := fun l : ℕ ↦ 1 / ((Nat.cast (subIdx (ρ l)) : ℝ) + 1)) tendsto_const_nhds
              (tendsto_const_nhds.div_atTop
                ((tendsto_natCast_atTop_atTop.comp
                  (hsub_mono.comp hρ_mono).tendsto_atTop).atTop_add tendsto_const_nhds))
              (fun _ ↦ abs_nonneg _)
              (fun l ↦ by
                have h := hq_lt (subIdx (ρ l)); rw [hsub_state (ρ l)] at h; exact h.le)
          have hval_eq : φ s_star.1 (ω s_star) = g s_star.1 (ω s_star) := by
            dsimp only [s_star]; rw [hstate_star]
            exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique hlim_abs hzero_abs))
          exact (contactStoppingTime_le_of_eq φ g ht₀T ω hval_eq).trans
            ((Subtype.coe_le_coe (x := s_star) (y := t)).mpr hr_star_mem.2)
    rw [heq]
    refine (@measurable_evalPath_top_of_le _ _ _ _ _ _ le_rfl
      {i : S | φ t.1 i = g t.1 i} True.intro).union (MeasurableSet.iUnion fun k ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun q ↦
      MeasurableSet.iUnion fun hq1 ↦ MeasurableSet.iUnion fun hq2 ↦ ?_)
    have hq_le : (⟨(q : ℝ), hq1, by linarith [hk_pos k]⟩ : Set.Icc t₀ T) ≤ t :=
      Subtype.coe_le_coe.mp (by dsimp; linarith [hk_pos k])
    refine MeasurableSet.inter (@measurable_evalPath_top_of_le _ _ _ _ _ _ hq_le
      {i : S | |φ (q : ℝ) i - g (q : ℝ) i| < 1 / ((m : ℝ) + 1)} True.intro)
      (MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun hr1 ↦
        MeasurableSet.iInter fun hr2 ↦ ?_)
    have hr_le : (⟨(r : ℝ), hq1.trans hr1, by linarith⟩ : Set.Icc t₀ T) ≤ t :=
      Subtype.coe_le_coe.mp (by dsimp; linarith)
    rw [show {ω : CadlagPath S T t₀ |
        ω ⟨(r : ℝ), hq1.trans hr1, by linarith⟩ = ω ⟨(q : ℝ), hq1, by linarith [hk_pos k]⟩} =
        ⋃ i : S, ({ω | ω ⟨(r : ℝ), hq1.trans hr1, by linarith⟩ = i} ∩
          {ω | ω ⟨(q : ℝ), hq1, by linarith [hk_pos k]⟩ = i}) by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h ↦ ⟨ω _, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm⟩]
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.inter
      (@measurable_evalPath_top_of_le _ _ _ _ _ _ hr_le {i} True.intro)
      (@measurable_evalPath_top_of_le _ _ _ _ _ _ hq_le {i} True.intro)

private def EpsGridProp {S : Type*}
    (φ g : ℝ → S → ℝ) (T ε : ℝ) (N : ℕ) : Prop :=
  0 < N ∧ ∀ (i : S) (s t : ℝ),
    s ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T → |s - t| ≤ T / (N : ℝ) →
    |(g s i - φ s i) - (g t i - φ t i)| < ε / 2

private lemma exists_epsGridProp {S : Type*} [Finite S]
    {φ g : ℝ → S → ℝ} {T ε : ℝ} (hε : 0 < ε)
    (hφ : ∀ i, ContinuousOn (fun t ↦ φ t i) (Set.Icc 0 T))
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Set.Icc 0 T)) :
    ∃ N : ℕ, EpsGridProp φ g T ε N := by
  let _ := Fintype.ofFinite S
  have hδ_ex (i : S) : ∃ δ > 0, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      |s - t| < δ → |(g s i - φ s i) - (g t i - φ t i)| < ε / 2 := by
    obtain ⟨δ, hδ, hspec⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous ((hg i).sub (hφ i))) (ε / 2) (half_pos hε)
    exact ⟨δ, hδ, fun s hs t ht hst ↦ hspec s hs t ht (by simpa [Real.dist_eq] using hst)⟩
  rcases isEmpty_or_nonempty S with _ | hne
  · exact ⟨1, Nat.zero_lt_one, fun i ↦ (IsEmpty.false i).elim⟩
  · choose δ hδ hδ_spec using hδ_ex
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ i
    obtain ⟨N, hN⟩ := exists_nat_gt (T / δ₀)
    refine ⟨N + 1, Nat.succ_pos N, fun i s t hs ht hst ↦ hδ_spec i s hs t ht ?_⟩
    have hle_δ₀ : T / ((N + 1 : ℕ) : ℝ) < δ₀ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : T < (N : ℝ) * δ₀ := (div_lt_iff₀ hδ₀).mp hN
      have h2 : (N : ℝ) * δ₀ < ((N + 1 : ℕ) : ℝ) * δ₀ := by push_cast; nlinarith
      linarith
    linarith [Finset.inf'_le δ (Finset.mem_univ i)]

private noncomputable def epsGridDivisions {S : Type*} [Fintype S]
    (φ g : ℝ → S → ℝ) (T ε : ℝ) : ℕ := by
  classical
  by_cases hcond : 0 < ε ∧ 0 < T ∧
      (∀ i, ContinuousOn (fun t ↦ φ t i) (Set.Icc 0 T)) ∧
      (∀ i, ContinuousOn (fun t ↦ g t i) (Set.Icc 0 T))
  · exact (exists_epsGridProp hcond.1 hcond.2.2.1 hcond.2.2.2).choose
  · exact 1

private lemma epsGridDivisions_pos {S : Type*} [Fintype S]
    (φ g : ℝ → S → ℝ) (T ε : ℝ) : 0 < epsGridDivisions φ g T ε := by
  unfold epsGridDivisions; split_ifs with hcond
  · exact (exists_epsGridProp hcond.1 hcond.2.2.1 hcond.2.2.2).choose_spec.1
  · exact Nat.zero_lt_one

private lemma epsGridDivisions_spec {S : Type*} [Fintype S]
    {φ g : ℝ → S → ℝ} {T ε : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hφ : ∀ i, ContinuousOn (fun t ↦ φ t i) (Set.Icc 0 T))
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Set.Icc 0 T))
    (i : S) {s t : ℝ} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T)
    (hst : |s - t| ≤ T / (epsGridDivisions φ g T ε : ℝ)) :
    |(g s i - φ s i) - (g t i - φ t i)| < ε / 2 := by
  have hcond : 0 < ε ∧ 0 < T ∧ (∀ j, ContinuousOn (fun r ↦ φ r j) (Set.Icc 0 T)) ∧
      (∀ j, ContinuousOn (fun r ↦ g r j) (Set.Icc 0 T)) := ⟨hε, hT, hφ, hg⟩
  have heq : epsGridDivisions φ g T ε =
      (exists_epsGridProp hcond.1 hcond.2.2.1 hcond.2.2.2).choose := by
    simp only [epsGridDivisions]; rw [dite_eq_left_of_eq_true (eq_true hcond)]
  rw [heq] at hst
  exact (exists_epsGridProp hcond.1 hcond.2.2.1 hcond.2.2.2).choose_spec.2 i s t hs ht hst

private lemma grid_lo_le {T x : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (hx : 0 ≤ x) :
    (⌊(x / T) * (N : ℝ)⌋₊ : ℝ) * T / (N : ℝ) ≤ x := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
  have hmul := mul_le_mul_of_nonneg_right
    (Nat.floor_le (show (0 : ℝ) ≤ (x / T) * (N : ℝ) by positivity)) hT.le
  rwa [show (x / T) * (N : ℝ) * T = x * (N : ℝ) by field_simp] at hmul

private lemma lt_grid_hi {T x : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    x < ((⌊(x / T) * (N : ℝ)⌋₊ : ℝ) + 1) * T / (N : ℝ) := by
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hN)]
  have hmul := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((x / T) * (N : ℝ))) hT
  rwa [show (x / T) * (N : ℝ) * T = x * (N : ℝ) by field_simp] at hmul

private lemma floor_div_mul_eq {T x : ℝ} {N k : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hlo : (k : ℝ) * T / (N : ℝ) ≤ x) (hhi : x < ((k : ℝ) + 1) * T / (N : ℝ)) :
    ⌊(x / T) * (N : ℝ)⌋₊ = k := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx : 0 ≤ x := le_trans (by positivity) hlo
  refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hT]; linarith [(div_le_iff₀ hN_pos).mp hlo]
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hT]; linarith [(lt_div_iff₀ hN_pos).mp hhi]

/-- Piecewise-constant càdlàg $\varepsilon$-suboptimal stopping rule
$\vartheta_{\varphi, \varepsilon} \in \mathcal{T}_{\mathrm{fb}}$ on $[0, T]$. -/
noncomputable def epsSuboptimalStoppingRule {S : Type*} [Fintype S]
    (φ g : ℝ → S → ℝ) (T ε : ℝ) (t : Set.Icc (0 : ℝ) T) (i : S) : Bool := by
  classical
  by_cases hT : t.1 = T
  · exact true
  · let N := epsGridDivisions φ g T ε
    let tk := (⌊(t.1 / T) * (N : ℝ)⌋₊ : ℝ) * T / (N : ℝ)
    exact decide (g tk i - φ tk i < ε / 2)

private lemma epsSuboptimalStoppingRule_left_const {S : Type*} [Fintype S]
    {φ g : ℝ → S → ℝ} {T ε : ℝ} {t tL : Set.Icc (0 : ℝ) T}
    (htL_lt : tL < t) {k' : ℕ}
    (hfl : ∀ s ∈ Set.Ioo tL t, ⌊(s.1 / T) * (epsGridDivisions φ g T ε : ℝ)⌋₊ = k')
    (hfl_tL : ⌊(tL.1 / T) * (epsGridDivisions φ g T ε : ℝ)⌋₊ = k') (i : S) :
    ∃ L : Bool, Tendsto (fun s ↦ epsSuboptimalStoppingRule φ g T ε s i) (𝓝[<] t) (𝓝 L) := by
  refine ⟨epsSuboptimalStoppingRule φ g T ε tL i, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT htL_lt] with s hs
  have hs_lt : s.1 < t.1 := hs.2
  have htL_lt' : tL.1 < t.1 := htL_lt
  have ht_le : t.1 ≤ T := t.2.2
  simp only [epsSuboptimalStoppingRule]
  rw [dite_eq_right_of_eq_false (eq_false (by linarith : tL.1 ≠ T)),
    dite_eq_right_of_eq_false (eq_false (by linarith : s.1 ≠ T)), hfl s hs, hfl_tL]

/-- The $\varepsilon$-suboptimal stopping rule `epsSuboptimalStoppingRule` is càdlàg in time for
every state $i \in \mathcal{S}$, hence belongs to $\mathcal{T}_{\mathrm{fb}}$. -/
theorem isStoppingRule_epsSuboptimalStoppingRule {S : Type*} [Fintype S]
    {φ g : ℝ → S → ℝ} {T ε : ℝ} :
    IsStoppingRule S T (epsSuboptimalStoppingRule φ g T ε) := by
  intro i
  rcases le_or_gt T 0 with hT_le | hT_pos
  · have hconst (s : Set.Icc (0 : ℝ) T) : epsSuboptimalStoppingRule φ g T ε s i = true := by
      simp only [epsSuboptimalStoppingRule]
      rw [dite_eq_left_of_eq_true (eq_true (le_antisymm s.2.2 (s.2.1.trans' hT_le)))]
    exact ⟨fun t ↦ by
        rw [ContinuousWithinAt, hconst t]
        exact tendsto_const_nhds.congr fun s ↦ (hconst s).symm,
      fun _ ↦ ⟨true, tendsto_const_nhds.congr fun s ↦ (hconst s).symm⟩⟩
  · let N := epsGridDivisions φ g T ε
    have hN_pos : 0 < N := epsGridDivisions_pos φ g T ε
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hk_lt_N_of {t : Set.Icc (0 : ℝ) T} (ht_lt : t.1 < T) : ⌊(t.1 / T) * (N : ℝ)⌋₊ < N := by
      rw [Nat.floor_lt (mul_nonneg (div_nonneg t.2.1 hT_pos.le) hN_real.le)]
      nlinarith [(div_lt_one hT_pos).mpr ht_lt]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rcases eq_or_lt_of_le t.2.2 with ht_eq | ht_lt
      · intro U _; rw [mem_map, mem_nhdsWithin]
        exact ⟨Set.univ, isOpen_univ, trivial, fun s hs ↦ by
          linarith [Subtype.coe_lt_coe.mpr hs.2, s.2.2]⟩
      · let k := ⌊(t.1 / T) * (N : ℝ)⌋₊
        have hlo_t : (k : ℝ) * T / (N : ℝ) ≤ t.1 := grid_lo_le hT_pos hN_pos t.2.1
        have hhi_t : t.1 < ((k : ℝ) + 1) * T / (N : ℝ) := lt_grid_hi hT_pos hN_pos
        have hhi_le_T : ((k : ℝ) + 1) * T / (N : ℝ) ≤ T := by
          rw [div_le_iff₀ hN_real]
          have : ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hk_lt_N_of ht_lt
          nlinarith
        let tR : Set.Icc (0 : ℝ) T := ⟨((k : ℝ) + 1) * T / (N : ℝ), ⟨by positivity, hhi_le_T⟩⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT ((Subtype.coe_lt_coe (x := t) (y := tR)).mp hhi_t)]
          with s hs
        have hfl_s := floor_div_mul_eq hT_pos hN_pos (hlo_t.trans hs.1.le)
          (Subtype.coe_lt_coe.mpr hs.2)
        have hs_lt_T : s.1 < T := (Subtype.coe_lt_coe.mpr hs.2).trans_le hhi_le_T
        simp only [epsSuboptimalStoppingRule]
        rw [dite_eq_right_of_eq_false (eq_false ht_lt.ne),
          dite_eq_right_of_eq_false (eq_false hs_lt_T.ne)]
        dsimp only [N, k] at hfl_s ⊢; rw [hfl_s]
    · have hleft_grid {t : Set.Icc (0 : ℝ) T} {m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ N)
          (ht_eq : t.1 = (m : ℝ) * T / (N : ℝ)) :
          ∃ L : Bool, Tendsto (fun s ↦ epsSuboptimalStoppingRule φ g T ε s i) (𝓝[<] t) (𝓝 L) := by
        let tL : Set.Icc (0 : ℝ) T :=
          ⟨((m - 1 : ℕ) : ℝ) * T / (N : ℝ), ⟨by positivity, by
            rw [div_le_iff₀ hN_real]
            have hle : ((m - 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
              Nat.cast_le.mpr ((Nat.sub_le m 1).trans hm_le)
            nlinarith⟩⟩
        have htL_lt_real : tL.1 < t.1 := by
          dsimp only [tL]; rw [ht_eq, div_lt_div_iff₀ hN_real hN_real]
          have hlt_m : ((m - 1 : ℕ) : ℝ) < (m : ℝ) :=
            Nat.cast_lt.mpr (Nat.sub_lt hm_pos Nat.zero_lt_one)
          nlinarith [mul_pos hT_pos hN_real]
        have hcast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hm_pos
        exact epsSuboptimalStoppingRule_left_const (Subtype.coe_lt_coe.mp htL_lt_real)
          (fun s hs ↦ floor_div_mul_eq hT_pos hN_pos hs.1.le (by rw [hcast, ← ht_eq]; exact hs.2))
          (floor_div_mul_eq hT_pos hN_pos le_rfl (by rw [hcast, ← ht_eq]; exact htL_lt_real)) i
      rcases eq_or_lt_of_le t.2.2 with ht_eq | ht_lt
      · exact hleft_grid hN_pos le_rfl (ht_eq.trans (mul_div_cancel_left₀ T hN_real.ne').symm)
      · let k := ⌊(t.1 / T) * (N : ℝ)⌋₊
        have hlo_t : (k : ℝ) * T / (N : ℝ) ≤ t.1 := grid_lo_le hT_pos hN_pos t.2.1
        have hhi_t : t.1 < ((k : ℝ) + 1) * T / (N : ℝ) := lt_grid_hi hT_pos hN_pos
        rcases eq_or_lt_of_le t.2.1 with ht0 | _
        · refine ⟨true, fun U _ ↦ ?_⟩; rw [mem_map, mem_nhdsWithin]
          exact ⟨Set.univ, isOpen_univ, trivial, fun s hs ↦ by
            linarith [Subtype.coe_lt_coe.mpr hs.2, s.2.1]⟩
        · rcases eq_or_lt_of_le hlo_t with hlo_eq | hlo_lt
          · have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
              rw [hk0, Nat.cast_zero, zero_mul, zero_div] at hlo_eq; linarith [t.2.1]
            exact hleft_grid hk_pos (hk_lt_N_of ht_lt).le hlo_eq.symm
          · let tL : Set.Icc (0 : ℝ) T :=
              ⟨(k : ℝ) * T / (N : ℝ), ⟨by positivity, hlo_t.trans t.2.2⟩⟩
            exact epsSuboptimalStoppingRule_left_const (Subtype.coe_lt_coe.mp hlo_lt)
              (fun s hs ↦ floor_div_mul_eq hT_pos hN_pos hs.1.le
                ((Subtype.coe_lt_coe.mpr hs.2).trans hhi_t))
              (floor_div_mul_eq hT_pos hN_pos (le_rfl : (tL.1 : ℝ) ≤ tL.1) (hlo_lt.trans hhi_t)) i

private lemma epsGrid_cell_close {S : Type*} [Fintype S]
    {φ g : ℝ → S → ℝ} {T ε : ℝ} (hε : 0 < ε) (hT_pos : 0 < T)
    (hφ : ∀ i, ContinuousOn (fun t ↦ φ t i) (Set.Icc 0 T))
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Set.Icc 0 T))
    (t : Set.Icc (0 : ℝ) T) (i : S) :
    let N := epsGridDivisions φ g T ε
    let tk := (⌊(t.1 / T) * (N : ℝ)⌋₊ : ℝ) * T / (N : ℝ)
    |(g t.1 i - φ t.1 i) - (g tk i - φ tk i)| < ε / 2 := by
  intro N tk
  have hN_pos : 0 < N := epsGridDivisions_pos φ g T ε
  have hlo : tk ≤ t.1 := grid_lo_le hT_pos hN_pos t.2.1
  have hhi : t.1 < tk + T / (N : ℝ) := by
    have h1 := lt_grid_hi hT_pos hN_pos (x := t.1); dsimp only [tk, N]
    linarith [show (((⌊(t.1 / T) * (N : ℝ)⌋₊ : ℝ) + 1) * T / (N : ℝ)) =
      (⌊(t.1 / T) * (N : ℝ)⌋₊ : ℝ) * T / (N : ℝ) + T / (N : ℝ) by ring]
  exact epsGridDivisions_spec hε hT_pos hφ hg i t.2 ⟨by positivity, hlo.trans t.2.2⟩
    (by rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith)

private lemma epsSuboptimalStoppingRule_eq_true_imp {S : Type*} [Fintype S]
    {φ g : ℝ → S → ℝ} {T ε : ℝ} (hε : 0 < ε) (hTerm : ∀ i, φ T i = g T i)
    (hφ : ∀ i, ContinuousOn (fun t ↦ φ t i) (Set.Icc 0 T))
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Set.Icc 0 T))
    (t : Set.Icc (0 : ℝ) T) (i : S)
    (ht : epsSuboptimalStoppingRule φ g T ε t i = true) : g t.1 i - ε ≤ φ t.1 i := by
  by_cases hT : t.1 = T
  · rw [hT, hTerm i]; linarith
  · have hT_pos : 0 < T := lt_of_le_of_lt t.2.1 (lt_of_le_of_ne t.2.2 hT)
    simp only [epsSuboptimalStoppingRule] at ht
    rw [dite_eq_right_of_eq_false (eq_false hT), decide_eq_true_eq] at ht
    linarith [(abs_lt.mp (epsGrid_cell_close hε hT_pos hφ hg t i)).2]

private lemma epsSuboptimalStoppingRule_of_nonpos {S : Type*} [Fintype S]
    {φ g : ℝ → S → ℝ} {T ε : ℝ} (hε : 0 < ε)
    (hφ : ∀ i, ContinuousOn (fun t ↦ φ t i) (Set.Icc 0 T))
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Set.Icc 0 T))
    (t : Set.Icc (0 : ℝ) T) (i : S) (hle : g t.1 i - φ t.1 i ≤ 0) :
    epsSuboptimalStoppingRule φ g T ε t i = true := by
  by_cases hT : t.1 = T
  · simp only [epsSuboptimalStoppingRule]; rw [dite_eq_left_of_eq_true (eq_true hT)]
  · have hT_pos : 0 < T := lt_of_le_of_lt t.2.1 (lt_of_le_of_ne t.2.2 hT)
    simp only [epsSuboptimalStoppingRule]
    rw [dite_eq_right_of_eq_false (eq_false hT), decide_eq_true_eq]
    linarith [(abs_lt.mp (epsGrid_cell_close hε hT_pos hφ hg t i)).1]

/-- Terminal suboptimality bound at $\tau_\varepsilon = \bar{\tau}_{t_0}[\vartheta_{\varphi,
\varepsilon}]$: $g(\tau_\varepsilon(\omega), \omega(\tau_\varepsilon(\omega))) - \varepsilon \le
\phi(\tau_\varepsilon(\omega), \omega(\tau_\varepsilon(\omega)))$. -/
theorem epsSuboptimalStoppingRule_terminal_bound {S : Type*} [Fintype S]
    {φ g : ℝ → S → ℝ} {T ε t₀ : ℝ} (hε : 0 < ε) (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    (hTerm : ∀ i, φ T i = g T i)
    (hφ : ∀ i, ContinuousOn (fun t ↦ φ t i) (Set.Icc 0 T))
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Set.Icc 0 T))
    (ω : CadlagPath S T t₀) :
    let τ_ε := ruleStoppingTime (epsSuboptimalStoppingRule φ g T ε) ht₀₀ ht₀T ω
    g τ_ε.1 (ω τ_ε) - ε ≤ φ τ_ε.1 (ω τ_ε) := by
  intro τ_ε
  have hex : ∃ t : Set.Icc t₀ T,
      epsSuboptimalStoppingRule φ g T ε ⟨t.1, le_trans ht₀₀ t.2.1, t.2.2⟩ (ω t) = true :=
    ⟨⟨T, Set.right_mem_Icc.mpr ht₀T⟩, by simp only [epsSuboptimalStoppingRule, ↓reduceDIte]⟩
  have htrue := (isStoppingRule_epsSuboptimalStoppingRule (φ := φ) (g := g) (T := T)
    (ε := ε)).apply_ruleStoppingTime_eq_true ht₀₀ ht₀T ω hex
  exact epsSuboptimalStoppingRule_eq_true_imp hε hTerm hφ hg
    ⟨τ_ε.1, le_trans ht₀₀ τ_ε.2.1, τ_ε.2.2⟩ (ω τ_ε) htrue

private lemma ruleStoppingTime_epsSuboptimal_le_contactStoppingTime {S : Type*} [Fintype S]
    {φ g : ℝ → S → ℝ} {T ε t₀ : ℝ} (hε : 0 < ε) (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T)
    (hTerm : ∀ i, φ T i = g T i)
    (hφ : ∀ i, ContinuousOn (fun t ↦ φ t i) (Set.Icc 0 T))
    (hg : ∀ i, ContinuousOn (fun t ↦ g t i) (Set.Icc 0 T))
    (ω : CadlagPath S T t₀) :
    ruleStoppingTime (epsSuboptimalStoppingRule φ g T ε) ht₀₀ ht₀T ω ≤
      contactStoppingTime φ g ht₀T ω := by
  let τ := contactStoppingTime φ g ht₀T ω
  have hatt := contactStoppingTime_attained ht₀₀ ht₀T hTerm hφ hg ω
  dsimp only at hatt
  exact ruleStoppingTime_le_of_eq_true _ ht₀₀ ht₀T ω
    (epsSuboptimalStoppingRule_of_nonpos hε hφ hg
      ⟨τ.1, le_trans ht₀₀ τ.2.1, τ.2.2⟩ (ω τ) (by rw [hatt, sub_self]))

end ContactAndEpsStopping

/-! ### 3. Verification Propositions 4.1 and 4.2 -/

section VerificationPropositions

private lemma measurable_memoryStrategy_clamp {S U : Type*} [Fintype S]
    [MeasurableSpace U] {T t₀ : ℝ} (ht₀T : t₀ ≤ T)
    {α : Set.Icc t₀ T → CadlagPath S T t₀ → U} (hα : IsMemoryStrategy S U T t₀ α)
    (ω : CadlagPath S T t₀) : Measurable (fun s : ℝ ↦ α (clampToHorizon t₀ T ht₀T s) ω) := by
  let tT : Set.Icc t₀ T := ⟨T, Set.right_mem_Icc.mpr ht₀T⟩
  exact ((hα tT).comp (Measurable.prodMk (Measurable.subtype_mk measurable_id) measurable_const :
    @Measurable (Set.Icc t₀ T) (Set.Iic tT × CadlagPath S T t₀) Subtype.instMeasurableSpace
      (Subtype.instMeasurableSpace.prod (pathFiltration S T t₀ tT)) (fun s ↦ (⟨s, s.2.2⟩, ω)))
    ).comp (continuous_clampToHorizon t₀ T ht₀T).measurable

private lemma measurable_path_clamp {S : Type*} [Finite S]
    {t₀ T : ℝ} (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (ω : CadlagPath S T t₀) :
    @Measurable ℝ S inferInstance ⊤ (fun s ↦ ω (clampToHorizon t₀ T ht₀T s)) := by
  classical
  let _ := Fintype.ofFinite S
  let toR (i : S) : ℝ := (Fintype.equivFin S i : ℝ)
  have hm := measurable_memoryStrategy_clamp ht₀T
    (IsFeedbackStrategy.isMemoryStrategy_memoryOfFeedback (u := fun (_ : Set.Icc 0 T) ↦ toR)
      ht₀₀ (fun _ ↦ measurable_const)) ω
  intro B _; rw [show (fun s : ℝ ↦ ω (clampToHorizon t₀ T ht₀T s)) ⁻¹' B =
      (fun s : ℝ ↦ toR (ω (clampToHorizon t₀ T ht₀T s))) ⁻¹' (toR '' B) by
    ext s; simp [toR, Nat.cast_inj, Fin.val_inj]]
  exact hm (Set.toFinite _).isClosed.measurableSet

private lemma finSupCompact_bound {ι α : Type*} [Finite ι] [Nonempty ι] [TopologicalSpace α]
    {s : Set α} (hs : IsCompact s) (hs_ne : s.Nonempty) {f : ι → α → ℝ}
    (hf : ∀ i, ContinuousOn (f i) s) : ∃ C ≥ 0, ∀ i, ∀ q ∈ s, |f i q| ≤ C := by
  classical
  let _ := Fintype.ofFinite ι
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ sSup ((fun q ↦ |f i q|) '' s)
  have hle i q hq : |f i q| ≤ C :=
    (le_csSup (hs.image_of_continuousOn (hf i).norm).bddAbove ⟨q, hq, rfl⟩).trans
      (Finset.le_sup' (f := fun j : ι ↦ sSup ((fun r ↦ |f j r|) '' s)) (Finset.mem_univ i))
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨q₀, hq₀⟩ := hs_ne
  exact ⟨C, (abs_nonneg _).trans (hle i₀ q₀ hq₀), hle⟩

private lemma integrable_stopped_processes {S U V : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T t₀ : ℝ}
    (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T)
    {α : Set.Icc t₀ T → CadlagPath S T t₀ → U} (hα : IsMemoryStrategy S U T t₀ α)
    {β : Set.Icc t₀ T → CadlagPath S T t₀ → V} (hβ : IsMemoryStrategy S V T t₀ β)
    {i₀ : S} {P : MeasureTheory.Measure (CadlagPath S T t₀)}
    (hP : IsGeneratedProbability Q T t₀ ht₀T α β i₀ P)
    {φ : ℝ → S → ℝ} (hφ_ac : IsACOnHorizon T φ) (hφ_const : IsConstantOutsideHorizon T φ)
    {τ : CadlagPath S T t₀ → Set.Icc t₀ T} (hτ : IsHorizonStoppingTime S T t₀ τ) :
    (Integrable (fun ω ↦ gamePayoffProcess g h α β ht₀T (τ ω) ω) P ∧
      Integrable (fun ω ↦ dynkinProcess Q α β φ ht₀T (τ ω) ω) P) ∧
    (∀ ω : CadlagPath S T t₀,
      IntegrableOn (fun s : ℝ ↦ deriv (fun r ↦ φ r (ω (clampToHorizon t₀ T ht₀T s))) s +
        ∑ j : S, Q s (α (clampToHorizon t₀ T ht₀T s) ω) (β (clampToHorizon t₀ T ht₀T s) ω)
          (ω (clampToHorizon t₀ T ht₀T s)) j * φ s j) (Set.Icc t₀ T) ∧
      IntegrableOn (fun s : ℝ ↦ h s (ω (clampToHorizon t₀ T ht₀T s))
        (α (clampToHorizon t₀ T ht₀T s) ω) (β (clampToHorizon t₀ T ht₀T s) ω))
        (Set.Icc t₀ T)) := by
  classical
  let _ : MeasureTheory.IsProbabilityMeasure P := hP.1
  have hT : 0 ≤ T := ht₀₀.trans ht₀T
  have hK : IsCompact (Set.Icc 0 T ×ˢ (Set.univ : Set U) ×ˢ (Set.univ : Set V)) :=
    isCompact_Icc.prod (isCompact_univ.prod isCompact_univ)
  have hKne : (Set.Icc 0 T ×ˢ (Set.univ : Set U) ×ˢ (Set.univ : Set V)).Nonempty :=
    (Set.nonempty_Icc.mpr hT).prod (Set.univ_nonempty.prod Set.univ_nonempty)
  obtain ⟨M_Q, hMQ0, hMQ⟩ :=
    finSupCompact_bound hK hKne fun p : S × S ↦ hData.continuousOn_Q p.1 p.2
  obtain ⟨M_g, _, hMg⟩ :=
    finSupCompact_bound isCompact_Icc (Set.nonempty_Icc.mpr hT) hData.continuousOn_g
  obtain ⟨M_h, hMh0, hMh⟩ := finSupCompact_bound hK hKne hData.continuousOn_h
  obtain ⟨M_φ, hMφ0, hMφ⟩ := finSupCompact_bound isCompact_Icc (Set.nonempty_Icc.mpr hT)
    fun i : S ↦ by simpa [uIcc_of_le hT] using (hφ_ac i).continuousOn
  have hD_int : IntegrableOn (fun s : ℝ ↦ ∑ i : S, |deriv (fun r ↦ φ r i) s|) (Set.Icc t₀ T) :=
    integrable_finsetSum Finset.univ fun i _ ↦ (((intervalIntegrable_iff_integrableOn_Icc_of_le
      hT).mp (hφ_ac i).intervalIntegrable_deriv).mono_set (Set.Icc_subset_Icc_left ht₀₀)).norm
  have hint_path (ω : CadlagPath S T t₀) :
      IntegrableOn (fun s : ℝ ↦ deriv (fun r ↦ φ r (ω (clampToHorizon t₀ T ht₀T s))) s +
        ∑ j : S, Q s (α (clampToHorizon t₀ T ht₀T s) ω) (β (clampToHorizon t₀ T ht₀T s) ω)
          (ω (clampToHorizon t₀ T ht₀T s)) j * φ s j) (Set.Icc t₀ T) ∧
      IntegrableOn (fun s : ℝ ↦ h s (ω (clampToHorizon t₀ T ht₀T s))
        (α (clampToHorizon t₀ T ht₀T s) ω) (β (clampToHorizon t₀ T ht₀T s) ω))
        (Set.Icc t₀ T) := by
    have hω_meas := measurable_path_clamp ht₀₀ ht₀T ω
    have hα_meas := measurable_memoryStrategy_clamp ht₀T hα ω
    have hβ_meas := measurable_memoryStrategy_clamp ht₀T hβ ω
    have hstate_int {F : S → ℝ → ℝ} (hF_meas : ∀ i : S, Measurable (F i)) {B : ℝ → ℝ}
        (hB_int : IntegrableOn B (Set.Icc t₀ T))
        (hF_dom : ∀ i : S, ∀ s ∈ Set.Icc t₀ T, |F i s| ≤ B s) :
        IntegrableOn (fun s : ℝ ↦ F (ω (clampToHorizon t₀ T ht₀T s)) s) (Set.Icc t₀ T) := by
      rw [show (fun s : ℝ ↦ F (ω (clampToHorizon t₀ T ht₀T s)) s) =
          fun s : ℝ ↦ ∑ i : S, if ω (clampToHorizon t₀ T ht₀T s) = i then F i s else 0 by
        ext s; simp [Finset.sum_ite_eq]]
      refine integrable_finsetSum Finset.univ fun i _ ↦ hB_int.mono' ((hF_meas i).ite
        (hω_meas (show MeasurableSet[⊤] ({i} : Set S) from trivial))
        measurable_const).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      by_cases hsi : ω (clampToHorizon t₀ T ht₀T s) = i <;>
        simp [hsi, hF_dom i s hs, (abs_nonneg _).trans (hF_dom i s hs)]
    have hparam_meas {F : ℝ → S → U → V → ℝ}
        (hF : ∀ i, ContinuousOn (fun p : ℝ × U × V ↦ F p.1 i p.2.1 p.2.2)
          (Set.Icc 0 T ×ˢ Set.univ ×ˢ Set.univ)) (i : S) :
        Measurable (fun s : ℝ ↦ F (clampToHorizon 0 T hT s).1 i
          (α (clampToHorizon t₀ T ht₀T s) ω) (β (clampToHorizon t₀ T ht₀T s) ω)) :=
      ((hF i).comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun q ↦ ⟨q.1.2, trivial, trivial⟩).measurable.comp
        ((continuous_clampToHorizon 0 T hT).measurable.prodMk (hα_meas.prodMk hβ_meas))
    have hcl0 {s : ℝ} (hs : s ∈ Set.Icc t₀ T) : (clampToHorizon 0 T hT s).1 = s :=
      congrArg Subtype.val (clampToHorizon_of_mem ⟨ht₀₀.trans hs.1, hs.2⟩)
    refine ⟨(hstate_int (fun i ↦ measurable_deriv _) hD_int
        (fun i s _ ↦ Finset.single_le_sum (f := fun j : S ↦ |deriv (fun r ↦ φ r j) s|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))).add
      (integrable_finsetSum Finset.univ fun j _ ↦ ?_),
      (hstate_int (hparam_meas hData.continuousOn_h)
        (integrableOn_const (C := M_h) (hs := measure_Icc_lt_top.ne))
        (fun i s hs ↦ by
          rw [hcl0 hs]; exact hMh i (s, _, _) ⟨⟨ht₀₀.trans hs.1, hs.2⟩, trivial, trivial⟩)
      ).congr_fun (fun s hs ↦ by simp only [hcl0 hs]) measurableSet_Icc⟩
    have hφj_cont : ContinuousOn (fun s ↦ φ s j) (Set.Icc t₀ T) :=
      ((by simpa [uIcc_of_le hT] using (hφ_ac j).continuousOn) :
        ContinuousOn (fun s ↦ φ s j) (Set.Icc 0 T)).mono (Set.Icc_subset_Icc_left ht₀₀)
    exact ((hstate_int
      (hparam_meas (F := fun t i u v ↦ Q t u v i j) fun i ↦ hData.continuousOn_Q i j)
      (integrableOn_const (C := M_Q) (hs := measure_Icc_lt_top.ne))
      (fun i s hs ↦ by
        rw [hcl0 hs]; exact hMQ (i, j) (s, _, _) ⟨⟨ht₀₀.trans hs.1, hs.2⟩, trivial, trivial⟩)
      ).mul_continuousOn_of_subset hφj_cont measurableSet_Icc isCompact_Icc Subset.rfl
      ).congr_fun (fun s hs ↦ by simp only [hcl0 hs]) measurableSet_Icc
  let D_int : ℝ := ∫ s in Set.Icc t₀ T, ∑ i : S, |deriv (fun r ↦ φ r i) s|
  let C : ℝ := M_g + M_φ + D_int + (T - t₀) * ((Fintype.card S : ℝ) * M_Q * M_φ + M_h)
  have habs_Icc_le {f B : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc t₀ T))
      (hB : IntegrableOn B (Set.Icc t₀ T)) (hdom : ∀ s ∈ Set.Icc t₀ T, |f s| ≤ B s)
      (t : Set.Icc t₀ T) : |∫ s in t₀..t.1, f s| ≤ ∫ s in Set.Icc t₀ T, B s := by
    rw [intervalIntegral.integral_of_le t.2.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hf.mono_set (Set.Icc_subset_Icc_right t.2.2)).norm
        (hB.mono_set (Set.Icc_subset_Icc_right t.2.2)) ?_).trans
        (setIntegral_mono_set hB ?_
          (Filter.Eventually.of_forall fun _ hs ↦ Set.Icc_subset_Icc_right t.2.2 hs)))
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hdom s ⟨hs.1, hs.2.trans t.2.2⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (abs_nonneg _).trans (hdom s hs)
  have hbdd_both (t : Set.Icc t₀ T) (ω : CadlagPath S T t₀) :
      |gamePayoffProcess g h α β ht₀T t ω| ≤ C ∧ |dynkinProcess Q α β φ ht₀T t ω| ≤ C := by
    have ht0 : t.1 ∈ Set.Icc 0 T := ⟨ht₀₀.trans t.2.1, t.2.2⟩
    have hcost_abs := habs_Icc_le (hint_path ω).2
      (integrableOn_const (C := M_h) (hs := measure_Icc_lt_top.ne))
      (fun s hs ↦ hMh _ (s, _, _) ⟨⟨ht₀₀.trans hs.1, hs.2⟩, trivial, trivial⟩) t
    have hdyn_abs := habs_Icc_le (hint_path ω).1
      (hD_int.add (integrableOn_const (C := (Fintype.card S : ℝ) * M_Q * M_φ)
        (hs := measure_Icc_lt_top.ne)))
      (fun s hs ↦ (abs_add_le _ _).trans (add_le_add
        (Finset.single_le_sum (f := fun i : S ↦ |deriv (fun r ↦ φ r i) s|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _))
        ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
          (abs_mul _ _).trans_le (mul_le_mul (hMQ (i := (_, j)) (s, _, _)
            ⟨⟨ht₀₀.trans hs.1, hs.2⟩, trivial, trivial⟩) (hMφ j s ⟨ht₀₀.trans hs.1, hs.2⟩)
            (abs_nonneg _) hMQ0)).trans_eq (by simp [Finset.sum_const, mul_assoc]))))) t
    have hvol : volume.real (Set.Icc t₀ T) = T - t₀ := Real.volume_real_Icc_of_le ht₀T
    have hconst_int : (∫ _ in Set.Icc t₀ T, M_h) = (T - t₀) * M_h := by
      rw [setIntegral_const, hvol, smul_eq_mul]
    have hdyn_rhs : (∫ s in Set.Icc t₀ T,
        (∑ i : S, |deriv (fun r ↦ φ r i) s|) + (Fintype.card S : ℝ) * M_Q * M_φ) =
        D_int + (T - t₀) * ((Fintype.card S : ℝ) * M_Q * M_φ) := by
      rw [integral_add hD_int (integrableOn_const (C := (Fintype.card S : ℝ) * M_Q * M_φ)
        (hs := measure_Icc_lt_top.ne)), setIntegral_const, hvol, smul_eq_mul]
    have hD_nn : 0 ≤ D_int :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨?_, ?_⟩
    · rw [gamePayoffProcess_apply]
      linarith [abs_add_le (g t.1 (ω t)) (∫ s in t₀..t.1,
        h s (ω (clampToHorizon t₀ T ht₀T s)) (α (clampToHorizon t₀ T ht₀T s) ω)
          (β (clampToHorizon t₀ T ht₀T s) ω)), hMg (ω t) t.1 ht0,
        (abs_nonneg _).trans (hMφ (ω t) t.1 ht0),
        mul_nonneg (sub_nonneg.mpr ht₀T) (by positivity : 0 ≤ (Fintype.card S : ℝ) * M_Q * M_φ)]
    · rw [dynkinProcess_apply]
      have hsub_le : |φ t.1 (ω t) - ∫ s in t₀..t.1,
          (deriv (fun r ↦ φ r (ω (clampToHorizon t₀ T ht₀T s))) s + ∑ j : S,
            Q s (α (clampToHorizon t₀ T ht₀T s) ω) (β (clampToHorizon t₀ T ht₀T s) ω)
              (ω (clampToHorizon t₀ T ht₀T s)) j * φ s j)| ≤
          |φ t.1 (ω t)| + |∫ s in t₀..t.1,
            (deriv (fun r ↦ φ r (ω (clampToHorizon t₀ T ht₀T s))) s + ∑ j : S,
              Q s (α (clampToHorizon t₀ T ht₀T s) ω) (β (clampToHorizon t₀ T ht₀T s) ω)
                (ω (clampToHorizon t₀ T ht₀T s)) j * φ s j)| := by
        rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      have h_int_le := hdyn_abs.trans_eq hdyn_rhs
      have h_phi_le := hMφ (ω t) t.1 ht0
      have hMg_nn : 0 ≤ M_g := (abs_nonneg _).trans (hMg (ω t) t.1 ht0)
      have hMh_nn : 0 ≤ (T - t₀) * M_h := mul_nonneg (sub_nonneg.mpr ht₀T) hMh0
      linarith
  have hrc_and_meas (X : Set.Icc t₀ T → CadlagPath S T t₀ → ℝ)
      (hX_rc : ∀ ω, IsRightContinuous (fun t ↦ X t ω)) (hX_meas : ∀ t, Measurable (X t)) :
      Measurable (fun ω ↦ X (τ ω) ω) := by
    let gridPt (n k : ℕ) : Set.Icc t₀ T := ⟨min T (t₀ + (k : ℝ) / ((n : ℝ) + 1)),
      ⟨le_min ht₀T (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩⟩
    let idx (n : ℕ) (ω : CadlagPath S T t₀) : ℕ := ⌊((τ ω).1 - t₀) * ((n : ℝ) + 1)⌋₊ + 1
    let τ_n (n : ℕ) (ω : CadlagPath S T t₀) : Set.Icc t₀ T := gridPt n (idx n ω)
    have hτ_meas : Measurable (fun ω : CadlagPath S T t₀ ↦ (τ ω).1) :=
      measurable_of_Iic fun c ↦ by
        rcases lt_or_ge c t₀ with hc_lt | hc_ge
        · rw [show (fun ω : CadlagPath S T t₀ ↦ (τ ω).1) ⁻¹' Set.Iic c = ∅ by
            ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
            linarith [(τ ω).2.1]]; exact MeasurableSet.empty
        · rcases le_or_gt c T with hc_le | hc_gt
          · exact (pathFiltration S T t₀).le ⟨c, hc_ge, hc_le⟩ _
              ((isHorizonStoppingTime_iff.mp hτ) ⟨c, hc_ge, hc_le⟩)
          · rw [show (fun ω : CadlagPath S T t₀ ↦ (τ ω).1) ⁻¹' Set.Iic c = Set.univ by
              ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]; linarith [(τ ω).2.2]]
            exact MeasurableSet.univ
    have hXn_meas (n : ℕ) : Measurable (fun ω : CadlagPath S T t₀ ↦ X (τ_n n ω) ω) := by
      have hidx_meas : Measurable (idx n) :=
        ((Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp
          ((hτ_meas.sub_const t₀).mul_const ((n : ℝ) + 1))).add_const 1
      rw [show (fun ω : CadlagPath S T t₀ ↦ X (τ_n n ω) ω) = fun ω ↦ ∑ k ∈ Finset.range
          (⌊(T - t₀) * ((n : ℝ) + 1)⌋₊ + 2), if idx n ω = k then X (gridPt n k) ω else 0 by
        ext ω
        have hfl_le : ⌊((τ ω).1 - t₀) * ((n : ℝ) + 1)⌋₊ ≤ ⌊(T - t₀) * ((n : ℝ) + 1)⌋₊ :=
          Nat.floor_mono
            (mul_le_mul_of_nonneg_right (sub_le_sub_right (τ ω).2.2 t₀) (by positivity))
        have hmem : idx n ω ∈ Finset.range (⌊(T - t₀) * ((n : ℝ) + 1)⌋₊ + 2) :=
          Finset.mem_range.mpr (by dsimp only [idx]; omega)
        simp [τ_n, hmem, Finset.sum_ite_eq]]
      exact Finset.measurable_sum _ fun k _ ↦
        (hX_meas (gridPt n k)).ite (hidx_meas (measurableSet_singleton k)) measurable_const
    refine measurable_of_tendsto_metrizable hXn_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    have hge_n (n : ℕ) : τ ω ≤ τ_n n ω := le_min (τ ω).2.2 (by
      have hfl := Nat.lt_floor_add_one (((τ ω).1 - t₀) * ((n : ℝ) + 1))
      have h1 : (τ ω).1 - t₀ < ((idx n ω : ℕ) : ℝ) / ((n : ℝ) + 1) := by
        rw [lt_div_iff₀ (by positivity)]; dsimp only [idx]; push_cast; linarith
      linarith)
    have hle_n (n : ℕ) : (τ_n n ω).1 ≤ (τ ω).1 + 1 / ((n : ℝ) + 1) := (min_le_right _ _).trans (by
      have hfl := Nat.floor_le
        (mul_nonneg (sub_nonneg.mpr (τ ω).2.1) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))
      have h1 : ((idx n ω : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ (τ ω).1 - t₀ + 1 / ((n : ℝ) + 1) := by
        rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
        dsimp only [idx]; push_cast; linarith
      linarith)
    refine (continuousWithinAt_Ioi_iff_Ici.mp (hX_rc ω (τ ω))).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr ?_,
        Filter.Eventually.of_forall hge_n⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ Subtype.coe_le_coe.mpr (hge_n n)) hle_n
    simpa using (tendsto_const_nhds (x := (τ ω : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))
      ).div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))))
  have hrc_prim {F : ℝ → ℝ} (hF : IntegrableOn F (Set.Icc t₀ T)) :
      Continuous (fun s : Set.Icc t₀ T ↦ ∫ r in t₀..s.1, F r) :=
    ((intervalIntegral.continuousOn_primitive_Icc hF).comp_continuous continuous_subtype_val
      fun s ↦ s.2).congr fun s ↦ by
      dsimp only [Function.comp_def]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le s.2.1]
  have hrc_state {f : ℝ → S → ℝ} (hf : ∀ i, ContinuousOn (fun r ↦ f r i) (Set.Icc 0 T))
      (ω : CadlagPath S T t₀) : IsRightContinuous (fun t : Set.Icc t₀ T ↦ f t.1 (ω t)) := by
    intro t; let _ : TopologicalSpace S := ⊥
    have hω_rc : ∀ᶠ s in 𝓝[>] t, ω s = ω t :=
      ω.cadlag.1 t (@IsOpen.mem_nhds S ⊥ _ ({ω t} : Set S) trivial rfl)
    exact ((hf (ω t)).comp_continuous continuous_subtype_val
      fun s ↦ ⟨ht₀₀.trans s.2.1, s.2.2⟩).continuousAt.continuousWithinAt.congr'
      (hω_rc.mono fun s hs ↦ by simp [hs])
  have hmeas_cost_t (t : Set.Icc t₀ T) : Measurable (gamePayoffProcess g h α β ht₀T t) := by
    refine (Measurable.comp (mβ := ⊤) (g := fun i : S ↦ g t.1 i)
      (fun _ _ ↦ trivial) (measurable_evalPath_top t)).add ?_
    let clampT (s : ℝ) : Set.Icc t₀ T :=
      ⟨max t₀ (min s t.1), ⟨le_max_left _ _, max_le ht₀T ((min_le_right _ _).trans t.2.2)⟩⟩
    rw [show (fun ω : CadlagPath S T t₀ ↦ ∫ s in t₀..t.1, h s (ω (clampToHorizon t₀ T ht₀T s))
          (α (clampToHorizon t₀ T ht₀T s) ω) (β (clampToHorizon t₀ T ht₀T s) ω)) =
        fun ω ↦ ∫ s in Set.Ioc t₀ t.1, h (clampToHorizon 0 T hT s).1
          (ω (clampT s)) (α (clampT s) ω) (β (clampT s) ω) by
      ext ω; rw [intervalIntegral.integral_of_le t.2.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hsI : s ∈ Set.Icc t₀ T := ⟨hs.1.le, hs.2.trans t.2.2⟩
      have hclT : clampT s = ⟨s, hsI⟩ := by
        ext; simp [clampT, min_eq_left hs.2, max_eq_right hs.1.le]
      have hcl0 : (clampToHorizon 0 T hT s).1 = s :=
        congrArg Subtype.val (clampToHorizon_of_mem ⟨ht₀₀.trans hs.1.le, hs.2.trans t.2.2⟩)
      rw [hclT, hcl0, clampToHorizon_of_mem hsI]]
    let μ_s : Measure ℝ := volume.restrict (Set.Ioc t₀ t.1)
    have : SigmaFinite μ_s := inferInstance
    let mFilt := pathFiltration S T t₀ t
    let mProd := MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ) mFilt
    have hclampT_meas : Measurable clampT :=
      Continuous.measurable (Continuous.subtype_mk
        (continuous_const.max (continuous_id.min continuous_const)) _)
    have hpair : @Measurable (ℝ × CadlagPath S T t₀) (Set.Iic t × CadlagPath S T t₀) mProd
        (Subtype.instMeasurableSpace.prod mFilt)
        (fun p ↦ (⟨clampT p.1, max_le t.2.1 (min_le_right p.1 t.1)⟩, p.2)) :=
      @Measurable.prodMk (ℝ × CadlagPath S T t₀) mProd (Set.Iic t) (CadlagPath S T t₀)
        Subtype.instMeasurableSpace mFilt _ Prod.snd
        (Measurable.subtype_mk (hclampT_meas.comp
          (@measurable_fst ℝ (CadlagPath S T t₀) inferInstance mFilt)))
        (@measurable_snd ℝ (CadlagPath S T t₀) inferInstance mFilt)
    let toReal (i : S) : ℝ := (Fintype.equivFin S i : ℝ)
    have hω_joint : @Measurable (ℝ × CadlagPath S T t₀) ℝ mProd inferInstance
        (fun p ↦ toReal (p.2 (clampT p.1))) :=
      (IsFeedbackStrategy.isMemoryStrategy_memoryOfFeedback
        (u := fun (_ : Set.Icc 0 T) (i : S) ↦ toReal i) ht₀₀
        (fun _ ↦ measurable_const) t).comp hpair
    have hh_joint : @Measurable (ℝ × CadlagPath S T t₀) ℝ mProd inferInstance
        (fun p ↦ h (clampToHorizon 0 T hT p.1).1 (p.2 (clampT p.1))
          (α (clampT p.1) p.2) (β (clampT p.1) p.2)) := by
      rw [show (fun p : ℝ × CadlagPath S T t₀ ↦ h (clampToHorizon 0 T hT p.1).1
            (p.2 (clampT p.1)) (α (clampT p.1) p.2) (β (clampT p.1) p.2)) =
          fun p ↦ ∑ i : S, if p.2 (clampT p.1) = i then
            h (clampToHorizon 0 T hT p.1).1 i (α (clampT p.1) p.2) (β (clampT p.1) p.2) else 0 by
        ext p; simp [Finset.sum_ite_eq]]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hc : Continuous (fun q : Set.Icc 0 T × U × V ↦ h q.1.1 i q.2.1 q.2.2) :=
        (hData.continuousOn_h i).comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
          fun q ↦ ⟨q.1.2, trivial, trivial⟩
      have hset_i : @MeasurableSet (ℝ × CadlagPath S T t₀) mProd {p | p.2 (clampT p.1) = i} := by
        rw [show {p : ℝ × CadlagPath S T t₀ | p.2 (clampT p.1) = i} =
            (fun p ↦ toReal (p.2 (clampT p.1))) ⁻¹' {toReal i} by
          ext p; simp [toReal, Nat.cast_inj, Fin.val_inj]]
        exact hω_joint (measurableSet_singleton _)
      exact (hc.measurable.comp (((continuous_clampToHorizon 0 T hT).measurable.comp
        measurable_fst).prodMk (((hα t).comp hpair).prodMk ((hβ t).comp hpair)))).ite
        hset_i measurable_const
    exact @Measurable.mono (CadlagPath S T t₀) ℝ mFilt _ inferInstance inferInstance _
      (@MeasureTheory.StronglyMeasurable.integral_prod_left' ℝ (CadlagPath S T t₀) ℝ
        inferInstance mFilt μ_s _ _ _ _ (@Measurable.stronglyMeasurable (ℝ × CadlagPath S T t₀)
          ℝ _ mProd _ _ _ _ _ hh_joint)).measurable ((pathFiltration S T t₀).le t) le_rfl
  have hmeas_dyn_t (t : Set.Icc t₀ T) : Measurable (dynkinProcess Q α β φ ht₀T t) :=
    (((hP.2.2 φ hφ_ac hφ_const).stronglyAdapted t).mono ((pathFiltration S T t₀).le t)).measurable
  exact ⟨⟨Integrable.of_bound (hrc_and_meas _ (fun ω t ↦ Filter.Tendsto.add
        (hrc_state hData.continuousOn_g ω t)
        (hrc_prim (hint_path ω).2).continuousAt.continuousWithinAt) hmeas_cost_t
      ).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact (hbdd_both (τ ω) ω).1),
    Integrable.of_bound (hrc_and_meas _ (fun ω t ↦ Filter.Tendsto.sub
        (hrc_state (fun i ↦ by simpa [uIcc_of_le hT] using (hφ_ac i).continuousOn) ω t)
        (hrc_prim (hint_path ω).1).continuousAt.continuousWithinAt) hmeas_dyn_t
      ).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hbdd_both (τ ω) ω).2)⟩,
    hint_path⟩

private lemma integral_nonpos_of_ae_drift {S : Type*} [Finite S] {T t₀ : ℝ}
    (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) {φ : ℝ → S → ℝ} (hφ_ac : IsACOnHorizon T φ)
    {f g : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc t₀ T))
    (hg_int : IntegrableOn g (Set.Icc t₀ T)) (t_stop : Set.Icc t₀ T)
    (hfg_le : ∀ (s : ℝ), s ∈ Set.Ioo t₀ t_stop.1 → s ≠ T →
      (∀ j : S, DifferentiableAt ℝ (fun r ↦ φ r j) s) → f s + g s ≤ 0) :
    (∫ s in t₀..t_stop.1, f s) + (∫ s in t₀..t_stop.1, g s) ≤ 0 := by
  have hT : 0 ≤ T := ht₀₀.trans ht₀T
  rw [intervalIntegral.integral_of_le t_stop.2.1, intervalIntegral.integral_of_le t_stop.2.1,
    ← integral_add
      ((hf_int.mono_set (Set.Icc_subset_Icc_right t_stop.2.2)).mono_set Set.Ioc_subset_Icc_self)
      ((hg_int.mono_set (Set.Icc_subset_Icc_right t_stop.2.2)).mono_set Set.Ioc_subset_Icc_self),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_nonpos_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae ((Set.to_countable ({T} : Set ℝ)).ae_notMem volume),
    ae_restrict_of_ae (ae_all_iff.mpr fun j ↦ (hφ_ac j).ae_differentiableAt)] with s hs hneT hdiff
  exact hfg_le s hs hneT fun j ↦
    hdiff j (Set.uIcc_of_le hT ▸ ⟨ht₀₀.trans hs.1.le, hs.2.le.trans t_stop.2.2⟩)

private lemma continuousOn_of_isACOnHorizon {S : Type*} {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → S → ℝ}
    (hφ_ac : IsACOnHorizon T φ) (i : S) : ContinuousOn (fun t ↦ φ t i) (Set.Icc 0 T) := by
  simpa [uIcc_of_le hT] using (hφ_ac i).continuousOn

private lemma u_stable_expected_bound {S U V : Type*} [Fintype S] [Nonempty S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [MetricSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T t₀ η : ℝ}
    (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ_ac : IsACOnHorizon T φ) (hφ_const : IsConstantOutsideHorizon T φ)
    (hZ2 : ∀ t ∈ Set.Icc 0 T, ∀ i, φ t i ≤ g t i)
    (hZ3 : ∀ t ∈ Set.Ioo 0 T, ∀ i, DifferentiableAt ℝ (fun s ↦ φ s i) t →
      φ t i < g t i → deriv (fun s ↦ φ s i) t ≤ -zachrissonHamiltonian Q h T t i (φ t))
    {β : Set.Icc t₀ T → CadlagPath S T t₀ → V} (hβ : IsMemoryStrategy S V T t₀ β)
    {i₀ : S} {P : MeasureTheory.Measure (CadlagPath S T t₀)}
    (hP : IsGeneratedProbability Q T t₀ ht₀T
      (memoryOfFeedback (firstSuboptimalStrategy Q h T φ) ht₀₀) β i₀ P)
    {τ : CadlagPath S T t₀ → Set.Icc t₀ T} (hτ : IsHorizonStoppingTime S T t₀ τ)
    (hτ_le : ∀ ω, τ ω ≤ contactStoppingTime φ g ht₀T ω)
    (hτ_term : ∀ ω, g (τ ω).1 (ω (τ ω)) - η ≤ φ (τ ω).1 (ω (τ ω))) :
    ∫ ω, gamePayoffProcess g h
      (memoryOfFeedback (firstSuboptimalStrategy Q h T φ) ht₀₀) β ht₀T (τ ω) ω ∂P ≤
      φ t₀ i₀ + η := by
  have hφ_cont := continuousOn_of_isACOnHorizon (ht₀₀.trans ht₀T) hφ_ac
  have hα := (isFeedbackStrategy_firstSuboptimalStrategy hData hφ_cont
    ).isMemoryStrategy_memoryOfFeedback ht₀₀
  obtain ⟨hint_both, hint_path⟩ :=
    integrable_stopped_processes ht₀₀ ht₀T hData hα hβ hP hφ_ac hφ_const hτ
  have hpath_le (ω : CadlagPath S T t₀) :
      gamePayoffProcess g h (memoryOfFeedback (firstSuboptimalStrategy Q h T φ) ht₀₀) β ht₀T
        (τ ω) ω ≤
      dynkinProcess Q (memoryOfFeedback (firstSuboptimalStrategy Q h T φ) ht₀₀) β φ ht₀T
        (τ ω) ω + η := by
    have hterm := hτ_term ω
    have hint_le :=
      integral_nonpos_of_ae_drift ht₀₀ ht₀T hφ_ac (hint_path ω).2 (hint_path ω).1 (τ ω)
        fun s hs hneT hdiff ↦ by
          let sI : Set.Icc t₀ T := ⟨s, hs.1.le, hs.2.le.trans (τ ω).2.2⟩
          have hs0 : s ∈ Set.Icc 0 T := ⟨ht₀₀.trans sI.2.1, sI.2.2⟩
          have hlt : φ s (ω sI) < g s (ω sI) := lt_of_le_of_ne (hZ2 s hs0 (ω sI)) fun heq ↦
            not_lt_of_ge (Subtype.coe_le_coe.mpr
              (contactStoppingTime_le_of_eq (t := sI) φ g ht₀T ω heq))
              (lt_of_lt_of_le (show sI.1 < (τ ω).1 from hs.2) (Subtype.coe_le_coe.mpr (hτ_le ω)))
          have h1 := hZ3 s ⟨lt_of_le_of_lt ht₀₀ hs.1, lt_of_le_of_ne sI.2.2 hneT⟩ (ω sI)
            (hdiff (ω sI)) hlt
          have h2 := firstSuboptimalStrategy_optimal hData hφ_cont ⟨s, hs0⟩ (ω sI) (β sI ω)
          simp only [clampToHorizon_of_mem sI.2, sI, memoryOfFeedback_apply] at h1 h2 ⊢; linarith
    simp only [gamePayoffProcess_apply, dynkinProcess_apply] at hterm hint_le ⊢; linarith
  let _ : MeasureTheory.IsProbabilityMeasure P := hP.1
  calc ∫ ω, gamePayoffProcess g h
        (memoryOfFeedback (firstSuboptimalStrategy Q h T φ) ht₀₀) β ht₀T (τ ω) ω ∂P
    _ ≤ ∫ ω, (dynkinProcess Q (memoryOfFeedback (firstSuboptimalStrategy Q h T φ) ht₀₀) β φ ht₀T
        (τ ω) ω + η) ∂P :=
      integral_mono hint_both.1 (hint_both.2.add (integrable_const η)) hpath_le
    _ = φ t₀ i₀ + η := by
      rw [integral_add hint_both.2 (integrable_const η), integral_const, probReal_univ, one_smul,
        integral_dynkinProcess_stopped_eq ht₀₀ ht₀T hData hα hβ hP hφ_ac hφ_const hτ]

/-- **Proposition 4.1 (`\label{prop:u_stable}`)**: If $\varphi \in \mathcal{AC}$ is extended
constantly outside $[0, T]$ and satisfies `(Z1)` ($\varphi(T, \cdot) = g(T, \cdot)$), `(Z2)`
($\varphi \le g$ on $[0, T]$), and `(Z3)` ($\partial_t \varphi \le -H(t, \varphi)$ wherever
$\varphi < g$), then against any strategy with memory $\beta \in \mathcal{U}_{t_0}$, the
first player's feedback strategy $\hat{u}_\varphi$ paired with the contact stopping time
$\hat{\tau}_{\varphi, t_0}$ achieves $\mathbb{E}^{\hat{u}_\varphi, \beta}_{t_0, i_0}[
G^{\hat{u}_\varphi, \beta}_{t_0}(\hat{\tau}_{\varphi, t_0})] \le \varphi(t_0, i_0)$. -/
theorem proposition_u_stable {S U V : Type*} [Fintype S] [Nonempty S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [MetricSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T t₀ : ℝ}
    (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ_ac : IsACOnHorizon T φ) (hφ_const : IsConstantOutsideHorizon T φ)
    (hZ1 : ∀ i, φ T i = g T i) (hZ2 : ∀ t ∈ Set.Icc 0 T, ∀ i, φ t i ≤ g t i)
    (hZ3 : ∀ t ∈ Set.Ioo 0 T, ∀ i, DifferentiableAt ℝ (fun s ↦ φ s i) t →
      φ t i < g t i → deriv (fun s ↦ φ s i) t ≤ -zachrissonHamiltonian Q h T t i (φ t))
    {β : Set.Icc t₀ T → CadlagPath S T t₀ → V} (hβ : IsMemoryStrategy S V T t₀ β)
    {i₀ : S} {P : MeasureTheory.Measure (CadlagPath S T t₀)}
    (hP : IsGeneratedProbability Q T t₀ ht₀T
      (memoryOfFeedback (firstSuboptimalStrategy Q h T φ) ht₀₀) β i₀ P) :
    ∫ ω, gamePayoffProcess g h
      (memoryOfFeedback (firstSuboptimalStrategy Q h T φ) ht₀₀) β ht₀T
      (contactStoppingTime φ g ht₀T ω) ω ∂P ≤ φ t₀ i₀ := by
  have hφ_cont := continuousOn_of_isACOnHorizon (ht₀₀.trans ht₀T) hφ_ac
  exact (u_stable_expected_bound ht₀₀ ht₀T hData hφ_ac hφ_const hZ2 hZ3 hβ hP
    (isHorizonStoppingTime_contactStoppingTime ht₀₀ ht₀T hZ1 hφ_cont hData.continuousOn_g)
    (fun _ ↦ le_rfl) fun ω ↦ by
      rw [sub_zero]; exact le_of_eq
        (contactStoppingTime_attained ht₀₀ ht₀T hZ1 hφ_cont hData.continuousOn_g ω).symm
    ).trans_eq (add_zero _)

/-- **$\varepsilon$-Suboptimal Verification Bound (Proposition 4.1 variant)**: Under the
hypotheses of `proposition_u_stable`, replacing $\hat{\tau}_{\varphi, t_0}$ by the càdlàg
stopping rule $\bar{\tau}_{t_0}[\vartheta_{\varphi, \varepsilon}]$ ($\varepsilon > 0$) yields
expected payoff bounded above by $\varphi(t_0, i_0) + \varepsilon$. -/
theorem proposition_u_stable_eps {S U V : Type*} [Fintype S] [Nonempty S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [MetricSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T t₀ ε : ℝ}
    (hε : 0 < ε) (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ_ac : IsACOnHorizon T φ) (hφ_const : IsConstantOutsideHorizon T φ)
    (hZ1 : ∀ i, φ T i = g T i) (hZ2 : ∀ t ∈ Set.Icc 0 T, ∀ i, φ t i ≤ g t i)
    (hZ3 : ∀ t ∈ Set.Ioo 0 T, ∀ i, DifferentiableAt ℝ (fun s ↦ φ s i) t →
      φ t i < g t i → deriv (fun s ↦ φ s i) t ≤ -zachrissonHamiltonian Q h T t i (φ t))
    {β : Set.Icc t₀ T → CadlagPath S T t₀ → V} (hβ : IsMemoryStrategy S V T t₀ β)
    {i₀ : S} {P : MeasureTheory.Measure (CadlagPath S T t₀)}
    (hP : IsGeneratedProbability Q T t₀ ht₀T
      (memoryOfFeedback (firstSuboptimalStrategy Q h T φ) ht₀₀) β i₀ P) :
    let τ_ε := ruleStoppingTime (epsSuboptimalStoppingRule φ g T ε) ht₀₀ ht₀T
    ∫ ω, gamePayoffProcess g h
      (memoryOfFeedback (firstSuboptimalStrategy Q h T φ) ht₀₀) β ht₀T (τ_ε ω) ω ∂P ≤
      φ t₀ i₀ + ε := by
  have hφ_cont := continuousOn_of_isACOnHorizon (ht₀₀.trans ht₀T) hφ_ac
  exact u_stable_expected_bound ht₀₀ ht₀T hData hφ_ac hφ_const hZ2 hZ3 hβ hP
    ((isStoppingRule_epsSuboptimalStoppingRule (φ := φ) (g := g) (T := T) (ε := ε)
      ).isHorizonStoppingTime_ruleStoppingTime ht₀₀ ht₀T)
    (ruleStoppingTime_epsSuboptimal_le_contactStoppingTime hε ht₀₀ ht₀T hZ1 hφ_cont
      hData.continuousOn_g)
    (epsSuboptimalStoppingRule_terminal_bound hε ht₀₀ ht₀T hZ1 hφ_cont hData.continuousOn_g)

/-- **Proposition 4.2 (`\label{prop:v_suboptimal}`)**: If $\varphi \in \mathcal{AC}$ is extended
constantly outside $[0, T]$ and satisfies `(Z2)` ($\varphi \le g$ on $[0, T]$) and `(Z4)`
($-H(t, \varphi) \le \partial_t \varphi$ a.e. on $(0, T)$), then for every strategy with memory
$\alpha \in \mathcal{U}_{t_0}$ and every stopping time $\tau \in \mathcal{T}_{t_0}$, the second
player's feedback strategy $\tilde{v}_\varphi$ guarantees
$\varphi(t_0, i_0) \le \mathbb{E}^{\alpha, \tilde{v}_\varphi}_{t_0, i_0}[
G^{\alpha, \tilde{v}_\varphi}_{t_0}(\tau)]$. -/
theorem proposition_v_suboptimal {S U V : Type*} [Fintype S] [Nonempty S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [MetricSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ} {T t₀ : ℝ}
    (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ_ac : IsACOnHorizon T φ) (hφ_const : IsConstantOutsideHorizon T φ)
    (hZ2 : ∀ t ∈ Set.Icc 0 T, ∀ i, φ t i ≤ g t i)
    (hZ4 : ∀ t ∈ Set.Ioo 0 T, ∀ i, DifferentiableAt ℝ (fun s ↦ φ s i) t →
      -zachrissonHamiltonian Q h T t i (φ t) ≤ deriv (fun s ↦ φ s i) t)
    {α : Set.Icc t₀ T → CadlagPath S T t₀ → U} (hα : IsMemoryStrategy S U T t₀ α)
    {τ : CadlagPath S T t₀ → Set.Icc t₀ T} (hτ : IsHorizonStoppingTime S T t₀ τ)
    {i₀ : S} {P : MeasureTheory.Measure (CadlagPath S T t₀)}
    (hP : IsGeneratedProbability Q T t₀ ht₀T α
      (memoryOfFeedback (secondSuboptimalStrategy Q h T φ) ht₀₀) i₀ P) :
    φ t₀ i₀ ≤ ∫ ω, gamePayoffProcess g h α
      (memoryOfFeedback (secondSuboptimalStrategy Q h T φ) ht₀₀) ht₀T (τ ω) ω ∂P := by
  have hφ_cont := continuousOn_of_isACOnHorizon (ht₀₀.trans ht₀T) hφ_ac
  have hβ := (isFeedbackStrategy_secondSuboptimalStrategy hData hφ_cont
    ).isMemoryStrategy_memoryOfFeedback ht₀₀
  obtain ⟨hint_both, hint_path⟩ :=
    integrable_stopped_processes ht₀₀ ht₀T hData hα hβ hP hφ_ac hφ_const hτ
  have hpath_le (ω : CadlagPath S T t₀) :
      dynkinProcess Q α (memoryOfFeedback (secondSuboptimalStrategy Q h T φ) ht₀₀) φ ht₀T
        (τ ω) ω ≤
      gamePayoffProcess g h α (memoryOfFeedback (secondSuboptimalStrategy Q h T φ) ht₀₀) ht₀T
        (τ ω) ω := by
    have hterm := hZ2 (τ ω).1 ⟨ht₀₀.trans (τ ω).2.1, (τ ω).2.2⟩ (ω (τ ω))
    have hint_le :=
      integral_nonpos_of_ae_drift ht₀₀ ht₀T hφ_ac (hint_path ω).2.neg (hint_path ω).1.neg
        (τ ω) fun s hs hneT hdiff ↦ by
          let sI : Set.Icc t₀ T := ⟨s, hs.1.le, hs.2.le.trans (τ ω).2.2⟩
          have hs0 : s ∈ Set.Icc 0 T := ⟨ht₀₀.trans sI.2.1, sI.2.2⟩
          have h1 := hZ4 s ⟨lt_of_le_of_lt ht₀₀ hs.1, lt_of_le_of_ne sI.2.2 hneT⟩ (ω sI)
            (hdiff (ω sI))
          have h2 := secondSuboptimalStrategy_optimal hData hφ_cont ⟨s, hs0⟩ (ω sI) (α sI ω)
          simp only [Pi.neg_apply, clampToHorizon_of_mem sI.2, sI,
            memoryOfFeedback_apply] at h1 h2 ⊢; linarith
    dsimp only [Pi.neg_apply] at hint_le
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_neg] at hint_le
    simp only [gamePayoffProcess_apply, dynkinProcess_apply] at hterm hint_le ⊢; linarith
  exact (integral_dynkinProcess_stopped_eq ht₀₀ ht₀T hData hα hβ hP hφ_ac hφ_const hτ
    ).symm.trans_le (integral_mono hint_both.2 hint_both.1 hpath_le)

end VerificationPropositions

end Papers.arxiv_2208_03701
