module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Martin Bichler, Maximilian
   Fichtl, "Assignment Markets with Budget Constraints", arXiv:2205.06132,
   https://arxiv.org/abs/2205.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2205_06132.IterativeAuction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Economic Properties and Incentive-Compatibility Impossibility (Section 4.2)

Formalization of Section 4.2 and the accompanying Appendix proofs of Batziou, Bichler, and
Fichtl, *Assignment Markets with Budget Constraints* (`arXiv:2205.06132`): reachability of
bidder-dominating core outcomes, ex-post optimality under unique Step-3 choices and general
position, welfare dominance among core outcomes, and the impossibility of an incentive-compatible
core-selecting mechanism.

## Main definitions

* `Papers.arxiv_2205_06132.AssignmentMarket.IsParetoOptimalForBidders`: bidder Pareto
  optimality among core outcomes (`main.tex:542`).
* `Papers.arxiv_2205_06132.AssignmentMarket.IsBidderOptimalCoreOutcome`: bidder-optimal core
  outcome (`main.tex:543`).
* `Papers.arxiv_2205_06132.MarketProfile`, `Papers.arxiv_2205_06132.Mechanism`,
  `Papers.arxiv_2205_06132.Mechanism.IsCoreSelecting`,
  `Papers.arxiv_2205_06132.Mechanism.IsIncentiveCompatible`: direct-revelation mechanisms for
  assignment markets with budgets.

## Main results

* `Papers.arxiv_2205_06132.AssignmentMarket.aux_overdemanded`: Lemma 6 (`lem:aux_overdem`,
  generalized to any nonempty `J ⊆ O`), plus exact `J ⊂ O` specialization
  `aux_overdemanded_ssubset`.
* `Papers.arxiv_2205_06132.AssignmentMarket.reachable_coreOutcome_dominates`:
  Proposition 5 (`prop:reachable_alloc`).
* `Papers.arxiv_2205_06132.AssignmentMarket.bidderOptimal_of_unique_step3`:
  Corollary 1 (`main.tex:545-551`).
* `Papers.arxiv_2205_06132.AssignmentMarket.card_step3Bidders_eq_one_of_isGeneralPosition`:
  Proposition 6 (`prop:genpos_expost`).
* `Papers.arxiv_2205_06132.AssignmentMarket.socialWelfare_ge_of_utility_ge`:
  Proposition 7 (`prop:welfmax_among_pareto`).
* `Papers.arxiv_2205_06132.AssignmentMarket.auction_reaches_welfareMaxCoreOutcome`,
  `Papers.arxiv_2205_06132.AssignmentMarket.welfareMaxCoreOutcome_of_unique_step3`:
  Theorem 1 (`main.tex:574-578`).
* `Papers.arxiv_2205_06132.no_ic_core_mechanism`,
  `Papers.arxiv_2205_06132.no_ic_core_mechanism_3x2`: Theorem 2 (`thm:ic`).
-/

public section

namespace Papers.arxiv_2205_06132

open scoped BigOperators

universe u v

namespace AssignmentMarket

variable {B : Type u} {S : Type v}

/-! ### Lemma 6 (`lem:aux_overdem`) -/

/-- **Lemma 6 (`lem:aux_overdem`, `main.tex:1412-1414`, generalized to any nonempty `J ⊆ O`)**:
for any assignment `ν`, minimally overdemanded set `O` with respect to `(p, R)`, and nonempty
`J ⊆ O`, there exists a bidder `i*` with `D_{i*}(p, R_{i*}) ⊆ O`,
`D_{i*}(p, R_{i*}) ∩ J ≠ ∅`, and `ν(i*) ∉ J`. -/
theorem aux_overdemanded [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {ν : B → Option S} (hν : IsAssignment ν)
    {p : Option S → ℝ} {R : B → Finset (Option S)} {O J : Finset (Option S)}
    (hO : M.IsMinimallyOverdemanded p R O) (hJO : J ⊆ O) (hJne : J.Nonempty) :
    ∃ i : B,
      M.restrictedDemandSet i p (R i) ⊆ O ∧
      (∃ j ∈ M.restrictedDemandSet i p (R i), j ∈ J) ∧
      ν i ∉ J := by
  classical
  have hgt := M.overdemanded_not_underdemanded hO hJO hJne
  let E := M.exclusiveTouchingDemanders p R O J
  let AssignedToJ := Finset.univ.filter fun i : B => ν i ∈ J
  have hcard_ass : AssignedToJ.card ≤ J.card := by
    have hinj : Set.InjOn ν (AssignedToJ : Set B) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1J : ν i₁ ∈ J := (Finset.mem_filter.mp hi₁).2
      cases hμ1 : ν i₁ with
      | none =>
        rw [hμ1] at h1J
        exact False.elim (hO.1.1 (hJO h1J))
      | some s =>
        exact hν i₁ i₂ s hμ1 (heq.symm.trans hμ1)
    have hsub : AssignedToJ.image ν ⊆ J := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hi).2
    calc AssignedToJ.card = (AssignedToJ.image ν).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ J.card := Finset.card_le_card hsub
  have hne : (E \ AssignedToJ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    change E.card ≤ AssignedToJ.card at hle
    have : J.card < E.card := hgt
    omega
  obtain ⟨i, hi⟩ := hne
  obtain ⟨hiE, hiNot⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hsubO, htouch⟩ := M.mem_exclusiveTouchingDemanders.mp hiE
  refine ⟨i, hsubO, htouch, fun hmem => hiNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩

/-- Exact statement of **Lemma 6 (`lem:aux_overdem`, `main.tex:1412-1414`)** with `J ⊂ O`. -/
theorem aux_overdemanded_ssubset [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {ν : B → Option S} {q : Option S → ℝ} (hνq : M.IsOutcome ν q)
    {R : B → Finset (Option S)} {O J : Finset (Option S)}
    (hO : M.IsMinimallyOverdemanded q R O) (hJO : J ⊂ O) (hJne : J.Nonempty) :
    ∃ i : B,
      M.restrictedDemandSet i q (R i) ⊆ O ∧
      (∃ j ∈ M.restrictedDemandSet i q (R i), j ∈ J) ∧
      ν i ∉ J :=
  M.aux_overdemanded hνq.isAssignment hO hJO.subset hJne

/-! ### Proposition 5 (`prop:reachable_alloc`) and Corollary 1 -/

/-- Step-3 policy guided by a target core outcome `(ν, q)`: whenever `I^t` contains a bidder `i`
with `ν(i) ∉ J_i^t`, select such a bidder. -/
private noncomputable def guidedStep3Policy [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (ν : B → Option S) : M.Step3Policy where
  choose st h := by
    classical
    exact if hex : ∃ i ∈ M.step3Bidders st, ν i ∉ M.droppedItems st i then
      Classical.choose hex
    else
      Classical.choose h
  choose_mem st h := by
    classical
    by_cases hex : ∃ i ∈ M.step3Bidders st, ν i ∉ M.droppedItems st i
    · simp only [hex, ↓reduceDIte]
      exact (Classical.choose_spec hex).1
    · simp only [hex, ↓reduceDIte]
      exact Classical.choose_spec h

/-- Induction invariant for Proposition 5 (`main.tex:1420-1424`). -/
private structure ReachInv [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (ν : B → Option S) (q : Option S → ℝ) (st : AuctionState B S) : Prop where
  mem_restr : ∀ i : B, ν i ∈ st.restr i
  price_le_of_not_step3 : M.step3Bidders st = ∅ → ∀ j : Option S, priceReal st.price j ≤ q j
  step3_good : (M.step3Bidders st).Nonempty →
    (∀ j : Option S, priceReal st.prevPrice j ≤ q j) ∧
    ∃ i ∈ M.step3Bidders st, ν i ∉ M.droppedItems st i

private theorem guidedStep3_reachInv [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {ν : B → Option S} {q : Option S → ℝ} (hcore : M.IsCoreOutcome ν q)
    (π4 : M.Step4Policy) (k : ℕ) :
    ReachInv M ν q (M.runState (M.guidedStep3Policy ν) π4 k) := by
  classical
  let π3 := M.guidedStep3Policy ν
  induction k with
  | zero =>
    refine ⟨fun _ => by simp, fun _ j => ?_, fun h => ?_⟩
    · simpa using hcore.isOutcome.isPriceVector.nonneg j
    · obtain ⟨i, hi⟩ := h
      exact False.elim ((M.mem_step3Bidders.mp hi).1 (by simp))
  | succ k ih =>
    set st := M.runState π3 π4 k
    have htr : M.AuctionTrace st := M.runState_trace π3 π4 k
    rw [M.runState_succ]
    by_cases h3 : (M.step3Bidders st).Nonempty
    · -- Step 3 executed at `st`.
      rw [M.runStep_of_step3 π3 π4 h3]
      obtain ⟨hprev_le, hex⟩ := ih.step3_good h3
      have hchosen_not : ν (π3.choose st h3) ∉ M.droppedItems st (π3.choose st h3) := by
        simp only [π3, guidedStep3Policy, hex, ↓reduceDIte]
        exact (Classical.choose_spec hex).2
      have hI_next : M.step3Bidders (M.step3 st (π3.choose st h3)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨_, hsubO, ⟨j, hj⟩⟩ := M.mem_step3Bidders.mp hi
        rw [M.step3_prevOver] at hsubO
        exact Finset.notMem_empty j (hsubO (M.mem_droppedItems.mp hj).1)
      refine ⟨fun i => ?_, fun _ j => by rw [M.step3_price]; exact hprev_le j, fun hne =>
        False.elim (Finset.not_nonempty_empty (hI_next ▸ hne))⟩
      by_cases hi : i = π3.choose st h3
      · rw [hi, M.mem_step3_restr_self]
        exact ⟨ih.mem_restr _, hchosen_not⟩
      · rw [M.step3_restr_of_ne st hi]
        exact ih.mem_restr i
    · by_cases h4 : ∃ T, M.IsOverdemanded (priceReal st.price) st.restr T
      · -- Step 4 executed at `st` with `O := π4.choose st h4`.
        rw [M.runStep_of_step4 π3 π4 h3 h4]
        set O := π4.choose st h4
        have hO : M.IsMinimallyOverdemanded (priceReal st.price) st.restr O := π4.choose_spec st h4
        have hI_emp : M.step3Bidders st = ∅ := Finset.not_nonempty_iff_eq_empty.mp h3
        have hple : ∀ j : Option S, priceReal st.price j ≤ q j := ih.price_le_of_not_step3 hI_emp
        set st' := step4 st O
        have htr' : M.AuctionTrace st' := htr.step4 hI_emp hO
        have hrestr' : ∀ i : B, ν i ∈ st'.restr i := by simpa [st'] using ih.mem_restr
        refine ⟨hrestr', fun hI' j => ?_, fun hI' => ⟨by simpa [st'] using hple, ?_⟩⟩
        · -- Case 1: `I^{k+1} = ∅`, prove `p^{k+1} ≤ q`.
          by_contra hgt
          push Not at hgt
          let J : Finset (Option S) := O.filter fun a => q a < priceReal st'.price a
          have hJne : J.Nonempty := by
            have hjO : j ∈ O := by
              by_contra hjO
              have hpeq : st'.price j = st.price j := step4_price_of_notMem st hjO
              have := hple j
              simp only [priceReal_apply, hpeq] at hgt
              exact not_lt_of_ge this hgt
            exact ⟨j, Finset.mem_filter.mpr ⟨hjO, hgt⟩⟩
          obtain ⟨i, hiSubO, ⟨a, haD, haJ⟩, hνnotJ⟩ :=
            M.aux_overdemanded hcore.isOutcome.isAssignment hO (Finset.filter_subset _ _) hJne
          have haO : a ∈ O := (Finset.mem_filter.mp haJ).1
          have haq_lt : q a < (st.price a : ℝ) + 1 := by
            have h1 := (Finset.mem_filter.mp haJ).2
            have hpeq : st'.price a = st.price a + 1 := step4_price_of_mem st haO
            simpa only [priceReal_apply, hpeq, Nat.cast_add, Nat.cast_one] using h1
          have hap_le_b : (st.price a : ℝ) ≤ M.budget i := (M.mem_restrictedDemandSet.mp haD).2.1
          have hνp_le_b : priceReal st.price (ν i) ≤ M.budget i :=
            le_trans (hple (ν i)) (hcore.isOutcome.budget_feasible i)
          have ha_opt := (M.mem_restrictedDemandSet.mp haD).2.2 (ν i) (ih.mem_restr i) hνp_le_b
          rw [M.utility_le_utility_iff_of_le hνp_le_b hap_le_b] at ha_opt
          have hstrict_q :
              (M.itemVal i (ν i) : ℝ) - q (ν i) < (M.itemVal i a : ℝ) - q a := by
            by_cases hνO : ν i ∈ O
            · have hνq_ge : (st.price (ν i) : ℝ) + 1 ≤ q (ν i) := by
                have hnot := mt (fun h => Finset.mem_filter.mpr ⟨hνO, h⟩) hνnotJ
                push Not at hnot
                have hpeq : st'.price (ν i) = st.price (ν i) + 1 := step4_price_of_mem st hνO
                simpa only [priceReal_apply, hpeq, Nat.cast_add, Nat.cast_one] using hnot
              simp only [priceReal_apply] at ha_opt
              linarith
            · have hνnotD : ν i ∉ M.restrictedDemandSet i (priceReal st.price) (st.restr i) :=
                fun hD => hνO (hiSubO hD)
              have hstrict_p :
                  (M.itemVal i (ν i) : ℝ) - (st.price (ν i) : ℝ) <
                    (M.itemVal i a : ℝ) - (st.price a : ℝ) := by
                by_contra hge
                push Not at hge
                refine hνnotD (M.mem_restrictedDemandSet.mpr
                  ⟨ih.mem_restr i, hνp_le_b, fun l hlR hlp => ?_⟩)
                have hl_opt := (M.mem_restrictedDemandSet.mp haD).2.2 l hlR hlp
                rw [M.utility_le_utility_iff_of_le hlp hνp_le_b]
                rw [M.utility_le_utility_iff_of_le hlp hap_le_b] at hl_opt
                simp only [priceReal_apply] at hl_opt ⊢
                linarith
              have hstrictZ :
                  (M.itemVal i (ν i) : ℤ) - (st.price (ν i) : ℤ) <
                    (M.itemVal i a : ℤ) - (st.price a : ℤ) := by exact_mod_cast hstrict_p
              have hleZ :
                  (M.itemVal i (ν i) : ℤ) - (st.price (ν i) : ℤ) ≤
                    (M.itemVal i a : ℤ) - ((st.price a : ℤ) + 1) := by omega
              have hleR :
                  (M.itemVal i (ν i) : ℝ) - (st.price (ν i) : ℝ) ≤
                    (M.itemVal i a : ℝ) - ((st.price a : ℝ) + 1) := by exact_mod_cast hleZ
              have hνq := hple (ν i)
              simp only [priceReal_apply] at hνq
              linarith
          have hqa_ge_b : (M.budget i : ℝ) ≤ q a := by
            by_contra hlt
            push Not at hlt
            exact not_le_of_gt hstrict_q (hcore.val_sub_price_ge_of_lt_budget hlt)
          have hpa_lt_b_false : ¬ (st.price a < M.budget i) := by
            intro hlt
            have h1 : (st.price a : ℝ) + 1 ≤ M.budget i := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith
          have hpa_eq_b : st.price a = M.budget i := by
            have hleN : st.price a ≤ M.budget i := by exact_mod_cast hap_le_b
            omega
          have hanotD' : a ∉ M.restrictedDemandSet i (priceReal st'.price) (st'.restr i) := by
            intro haD'
            have hle' := (M.mem_restrictedDemandSet.mp haD').2.1
            have hpeq : st'.price a = st.price a + 1 := step4_price_of_mem st haO
            simp only [priceReal_apply, hpeq, hpa_eq_b, Nat.cast_add, Nat.cast_one] at hle'
            linarith
          have hiI' : i ∈ M.step3Bidders st' := by
            refine M.mem_step3Bidders.mpr ⟨by simp [st'], by simpa [st'] using hiSubO,
              ⟨a, M.mem_droppedItems.mpr ⟨by simpa [st'] using haD, hanotD'⟩⟩⟩
          rw [hI'] at hiI'
          exact Finset.notMem_empty i hiI'
        · -- Case 2: `I^{k+1} ≠ ∅`, prove `∃ i ∈ I^{k+1}, ν i ∉ J_i^{k+1}`.
          by_contra hall
          push Not at hall
          let J : Finset (Option S) := O.filter fun a => q a = priceReal st.price a
          have hsubJ : ∀ i ∈ M.step3Bidders st', ν i ∈ J := by
            intro i hi
            have hmemJ : ν i ∈ M.droppedItems st' i := hall i hi
            have hsubO := (M.mem_step3Bidders.mp hi).2.1
            have hνO : ν i ∈ O := by simpa [st'] using hsubO (M.mem_droppedItems.mp hmemJ).1
            have hpeq := htr'.prevPrice_eq_budget_of_mem_droppedItems hi hmemJ
            have hpeq' : st.price (ν i) = M.budget i := by simpa [st'] using hpeq
            have h1 : (M.budget i : ℝ) ≤ q (ν i) := by
              have := hple (ν i)
              simpa only [priceReal_apply, hpeq'] using this
            have h2 : q (ν i) ≤ M.budget i := hcore.isOutcome.budget_feasible i
            have hqeq : q (ν i) = priceReal st.price (ν i) := by
              simp only [priceReal_apply, hpeq']
              linarith
            exact Finset.mem_filter.mpr ⟨hνO, hqeq⟩
          have hJne : J.Nonempty := by
            obtain ⟨i₀, hi₀⟩ := hI'
            exact ⟨ν i₀, hsubJ i₀ hi₀⟩
          obtain ⟨i, hiSubO, ⟨a, haD, haJ⟩, hνnotJ⟩ :=
            M.aux_overdemanded hcore.isOutcome.isAssignment hO (Finset.filter_subset _ _) hJne
          have haO : a ∈ O := (Finset.mem_filter.mp haJ).1
          have haq_eq : q a = priceReal st.price a := (Finset.mem_filter.mp haJ).2
          have hap_le_b : priceReal st.price a ≤ M.budget i :=
            (M.mem_restrictedDemandSet.mp haD).2.1
          have hνp_le_b : priceReal st.price (ν i) ≤ M.budget i :=
            le_trans (hple (ν i)) (hcore.isOutcome.budget_feasible i)
          have ha_opt := (M.mem_restrictedDemandSet.mp haD).2.2 (ν i) (ih.mem_restr i) hνp_le_b
          rw [M.utility_le_utility_iff_of_le hνp_le_b hap_le_b] at ha_opt
          have hstrict_q :
              (M.itemVal i (ν i) : ℝ) - q (ν i) < (M.itemVal i a : ℝ) - q a := by
            by_cases hνO : ν i ∈ O
            · have hνq_gt : priceReal st.price (ν i) < q (ν i) := by
                have hne : q (ν i) ≠ priceReal st.price (ν i) := fun h =>
                  hνnotJ (Finset.mem_filter.mpr ⟨hνO, h⟩)
                exact lt_of_le_of_ne (hple (ν i)) hne.symm
              rw [haq_eq]
              linarith
            · have hνnotD : ν i ∉ M.restrictedDemandSet i (priceReal st.price) (st.restr i) :=
                fun hD => hνO (hiSubO hD)
              have hstrict_p :
                  (M.itemVal i (ν i) : ℝ) - priceReal st.price (ν i) <
                    (M.itemVal i a : ℝ) - priceReal st.price a := by
                by_contra hge
                push Not at hge
                refine hνnotD (M.mem_restrictedDemandSet.mpr
                  ⟨ih.mem_restr i, hνp_le_b, fun l hlR hlp => ?_⟩)
                have hl_opt := (M.mem_restrictedDemandSet.mp haD).2.2 l hlR hlp
                rw [M.utility_le_utility_iff_of_le hlp hνp_le_b]
                rw [M.utility_le_utility_iff_of_le hlp hap_le_b] at hl_opt
                linarith
              have hνq := hple (ν i)
              rw [haq_eq]
              linarith
          have hqa_ge_b : (M.budget i : ℝ) ≤ q a := by
            by_contra hlt
            push Not at hlt
            exact not_le_of_gt hstrict_q (hcore.val_sub_price_ge_of_lt_budget hlt)
          have hpa_eq_b : st.price a = M.budget i := by
            rw [haq_eq] at hqa_ge_b
            have h1 : st.price a ≤ M.budget i := Nat.cast_le.mp hap_le_b
            have h2 : M.budget i ≤ st.price a := Nat.cast_le.mp hqa_ge_b
            omega
          have hanotD' : a ∉ M.restrictedDemandSet i (priceReal st'.price) (st'.restr i) := by
            intro haD'
            have hle' := (M.mem_restrictedDemandSet.mp haD').2.1
            have hpeq : st'.price a = st.price a + 1 := step4_price_of_mem st haO
            simp only [priceReal_apply, hpeq, hpa_eq_b, Nat.cast_add, Nat.cast_one] at hle'
            linarith
          have hiI' : i ∈ M.step3Bidders st' :=
            M.mem_step3Bidders.mpr ⟨by simp [st'], by simpa [st'] using hiSubO,
              ⟨a, M.mem_droppedItems.mpr ⟨by simpa [st'] using haD, hanotD'⟩⟩⟩
          exact hνnotJ (hsubJ i hiI')
      · -- Already terminal at `st`.
        rw [M.runStep_of_isTerminal π3 π4 h3 h4]
        exact ih

/-- **Proposition 5 (`prop:reachable_alloc`, `main.tex:535-537`)**:
for any core outcome `(ν, q)` (with arbitrary real prices `q`) and any Step-4 policy `π4`,
there exists a Step-3 policy `π3` such that Algorithm 1 terminates in a core outcome `(μ, p)`
satisfying `p ≤ q` componentwise and `π_i(μ(i), p) ≥ π_i(ν(i), q)` for all bidders `i`. -/
theorem reachable_coreOutcome_dominates [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (hr : ∀ j : S, M.reserve j = 0) {ν : B → Option S} {q : Option S → ℝ}
    (hcore : M.IsCoreOutcome ν q) (π4 : M.Step4Policy) :
    ∃ (π3 : M.Step3Policy) (k : ℕ) (μ : B → Option S),
      M.IsTerminal (M.runState π3 π4 k) ∧
      M.IsCoreOutcome μ (priceReal (M.runState π3 π4 k).price) ∧
      (∀ j : Option S, priceReal (M.runState π3 π4 k).price j ≤ q j) ∧
      (∀ i : B,
        M.utility i (ν i) q ≤ M.utility i (μ i) (priceReal (M.runState π3 π4 k).price)) := by
  let π3 := M.guidedStep3Policy ν
  obtain ⟨k, μ, hterm, _, hDem, _, hCore⟩ := M.auction_correctness hr π3 π4
  have hinv := M.guidedStep3_reachInv hcore π4 k
  have hple : ∀ j : Option S, priceReal (M.runState π3 π4 k).price j ≤ q j :=
    hinv.price_le_of_not_step3 hterm.1
  refine ⟨π3, k, μ, hterm, hCore, hple, fun i => ?_⟩
  have hν_aff_p : priceReal (M.runState π3 π4 k).price (ν i) ≤ M.budget i :=
    le_trans (hple (ν i)) (hcore.isOutcome.budget_feasible i)
  have hμ_aff_p : priceReal (M.runState π3 π4 k).price (μ i) ≤ M.budget i :=
    (M.mem_restrictedDemandSet.mp (hDem i)).2.1
  have h1 : M.utility i (ν i) q ≤ M.utility i (ν i) (priceReal (M.runState π3 π4 k).price) := by
    rw [M.utility_le_utility_iff_of_le (hcore.isOutcome.budget_feasible i) hν_aff_p]
    have := hple (ν i)
    linarith
  have h2 : M.utility i (ν i) (priceReal (M.runState π3 π4 k).price) ≤
      M.utility i (μ i) (priceReal (M.runState π3 π4 k).price) :=
    (M.mem_restrictedDemandSet.mp (hDem i)).2.2 (ν i) (hinv.mem_restr i) hν_aff_p
  exact le_trans h1 h2

/-- A core outcome `(μ, p)` is *Pareto optimal for the bidders* (`main.tex:542`). -/
@[expose] def IsParetoOptimalForBidders (M : AssignmentMarket B S)
    (μ : B → Option S) (p : Option S → ℝ) : Prop :=
  M.IsCoreOutcome μ p ∧
    ∀ ν q, M.IsCoreOutcome ν q →
      (∃ i : B, M.utility i (μ i) p < M.utility i (ν i) q) →
      ∃ i' : B, M.utility i' (ν i') q < M.utility i' (μ i') p

/-- A core outcome `(μ, p)` is *bidder-optimal* (`main.tex:543`) if it gives every bidder at
least as much utility as any other core outcome. -/
@[expose] def IsBidderOptimalCoreOutcome (M : AssignmentMarket B S)
    (μ : B → Option S) (p : Option S → ℝ) : Prop :=
  M.IsCoreOutcome μ p ∧
    ∀ ν q, M.IsCoreOutcome ν q → ∀ i : B, M.utility i (ν i) q ≤ M.utility i (μ i) p

/-- **Corollary 1 (`main.tex:545-551`)**: if along an execution `(π3, π4)` terminating at
iteration `k` with Step-5 assignment `μ`, whenever Step 3 is reached we have `|I^t| = 1`,
then for every core outcome `(ν, q)` we have `p ≤ q` and `π_i(μ(i), p) ≥ π_i(ν(i), q)` for all
bidders `i`; in particular `(μ, p)` is bidder-optimal. -/
theorem bidderOptimal_of_unique_step3 [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (hr : ∀ j : S, M.reserve j = 0) (π3 : M.Step3Policy) (π4 : M.Step4Policy) {k : ℕ}
    {μ : B → Option S}
    (hterm : M.IsTerminal (M.runState π3 π4 k))
    (hAssign : IsAssignment μ)
    (hDem : ∀ i : B, μ i ∈ M.restrictedDemandSet i (priceReal (M.runState π3 π4 k).price)
      ((M.runState π3 π4 k).restr i))
    (hPos : ∀ j : S, 0 < (M.runState π3 π4 k).price (some j) → ∃ i : B, μ i = some j)
    (huniq : ∀ t < k, (M.step3Bidders (M.runState π3 π4 t)).Nonempty →
      (M.step3Bidders (M.runState π3 π4 t)).card = 1) :
    M.IsBidderOptimalCoreOutcome μ (priceReal (M.runState π3 π4 k).price) ∧
      ∀ ν q, M.IsCoreOutcome ν q →
        ∀ j : Option S, priceReal (M.runState π3 π4 k).price j ≤ q j := by
  have htr_k := M.runState_trace π3 π4 k
  have hp0 : priceReal (M.runState π3 π4 k).price none = 0 := by simp [htr_k.price_none]
  have hOut : M.IsOutcome μ (priceReal (M.runState π3 π4 k).price) := by
    refine ⟨hAssign, ⟨hp0, fun j => by simp [hr j]⟩,
      fun i => (M.mem_restrictedDemandSet.mp (hDem i)).2.1, fun j hunm => ?_⟩
    rw [hr j, Nat.cast_zero]
    by_contra hne
    have hpos : 0 < (M.runState π3 π4 k).price (some j) := by
      have : (0 : ℝ) < ((M.runState π3 π4 k).price (some j) : ℝ) :=
        lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
      exact Nat.cast_pos.mp this
    obtain ⟨i, hi⟩ := hPos j hpos
    exact hunm i hi
  have hCore : M.IsCoreOutcome μ (priceReal (M.runState π3 π4 k).price) :=
    (M.isCoreOutcome_iff_exists_restricted hOut).mpr
      ⟨(M.runState π3 π4 k).restr, fun i => ⟨htr_k.strictBudgetSet_subset_restr i, hDem i⟩⟩
  -- For any core outcome `(ν, q)`, the guided run agrees identically with `(π3, π4)` up to `k`.
  have hdom : ∀ ν q, M.IsCoreOutcome ν q →
      (∀ j : Option S, priceReal (M.runState π3 π4 k).price j ≤ q j) ∧
      (∀ i : B, M.utility i (ν i) q ≤
        M.utility i (μ i) (priceReal (M.runState π3 π4 k).price)) := by
    intro ν q hνq
    let π3' := M.guidedStep3Policy ν
    have hrun_eq : ∀ t ≤ k, M.runState π3' π4 t = M.runState π3 π4 t := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [M.runState_zero, M.runState_zero]
      | succ t ih =>
        intro ht
        have heq := ih (Nat.le_of_succ_le ht)
        rw [M.runState_succ, M.runState_succ, heq]
        by_cases h3 : (M.step3Bidders (M.runState π3 π4 t)).Nonempty
        · rw [M.runStep_of_step3 π3' π4 h3, M.runStep_of_step3 π3 π4 h3]
          have hcard : (M.step3Bidders (M.runState π3 π4 t)).card = 1 :=
            huniq t (Nat.lt_of_succ_le ht) h3
          obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
          have h1 : π3'.choose (M.runState π3 π4 t) h3 = i₀ := by
            have := π3'.choose_mem (M.runState π3 π4 t) h3
            rw [hi₀, Finset.mem_singleton] at this
            exact this
          have h2 : π3.choose (M.runState π3 π4 t) h3 = i₀ := by
            have := π3.choose_mem (M.runState π3 π4 t) h3
            rw [hi₀, Finset.mem_singleton] at this
            exact this
          rw [h1, h2]
        · by_cases h4 : ∃ T, M.IsOverdemanded (priceReal (M.runState π3 π4 t).price)
              (M.runState π3 π4 t).restr T
          · rw [M.runStep_of_step4 π3' π4 h3 h4, M.runStep_of_step4 π3 π4 h3 h4]
          · rw [M.runStep_of_isTerminal π3' π4 h3 h4, M.runStep_of_isTerminal π3 π4 h3 h4]
    have hinv := M.guidedStep3_reachInv hνq π4 k
    rw [hrun_eq k le_rfl] at hinv
    have hple := hinv.price_le_of_not_step3 hterm.1
    refine ⟨hple, fun i => ?_⟩
    have hν_aff_p : priceReal (M.runState π3 π4 k).price (ν i) ≤ M.budget i :=
      le_trans (hple (ν i)) (hνq.isOutcome.budget_feasible i)
    have h1 : M.utility i (ν i) q ≤ M.utility i (ν i) (priceReal (M.runState π3 π4 k).price) := by
      rw [M.utility_le_utility_iff_of_le (hνq.isOutcome.budget_feasible i) hν_aff_p]
      have := hple (ν i)
      linarith
    have h2 : M.utility i (ν i) (priceReal (M.runState π3 π4 k).price) ≤
        M.utility i (μ i) (priceReal (M.runState π3 π4 k).price) :=
      (M.mem_restrictedDemandSet.mp (hDem i)).2.2 (ν i) (hinv.mem_restr i) hν_aff_p
    exact le_trans h1 h2
  exact ⟨⟨hCore, fun ν q hνq => (hdom ν q hνq).2⟩, fun ν q hνq => (hdom ν q hνq).1⟩

/-! ### Proposition 6 (`prop:genpos_expost`) -/

/-- Two real goods `s₁, s₂` are connected by an exclusive-demand bidder in `O`. -/
private def DemAdj [Fintype S] (M : AssignmentMarket B S) (p : Option S → ℕ)
    (R : B → Finset (Option S)) (O : Finset (Option S)) (s₁ s₂ : S) : Prop :=
  ∃ i : B,
    M.restrictedDemandSet i (priceReal p) (R i) ⊆ O ∧
    some s₁ ∈ M.restrictedDemandSet i (priceReal p) (R i) ∧
    some s₂ ∈ M.restrictedDemandSet i (priceReal p) (R i)

/-- Every pair of goods in a minimally overdemanded set `O` is connected by a chain of
`DemAdj` steps (`main.tex:1447`). -/
private theorem demAdj_connected [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {p : Option S → ℕ} {R : B → Finset (Option S)} {O : Finset (Option S)}
    (hO : M.IsMinimallyOverdemanded (priceReal p) R O) {s₁ s₂ : S}
    (hs₁ : some s₁ ∈ O) (hs₂ : some s₂ ∈ O) :
    Relation.ReflTransGen (DemAdj M p R O) s₁ s₂ := by
  classical
  let C : Finset (Option S) := O.filter fun j =>
    match j with
    | none => False
    | some s => Relation.ReflTransGen (DemAdj M p R O) s₁ s
  have hCO : C ⊆ O := Finset.filter_subset _ _
  have hs₁C : some s₁ ∈ C := Finset.mem_filter.mpr ⟨hs₁, Relation.ReflTransGen.refl⟩
  by_contra hnot
  have hCsub : C ⊂ O := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hCO, fun heq => ?_⟩
    have hs₂C : some s₂ ∈ C := heq.symm ▸ hs₂
    exact hnot (Finset.mem_filter.mp hs₂C).2
  have hgt := M.overdemanded_not_underdemanded hO hCO ⟨some s₁, hs₁C⟩
  have hsubE : M.exclusiveTouchingDemanders (priceReal p) R O C ⊆
      M.exclusiveDemanders (priceReal p) R C := by
    intro i hi
    obtain ⟨hiSubO, a, haD, haC⟩ := M.mem_exclusiveTouchingDemanders.mp hi
    rw [M.mem_exclusiveDemanders]
    intro b hbD
    cases a with
    | none => exact False.elim (hO.1.1 (hiSubO haD))
    | some sa =>
      have hsa : Relation.ReflTransGen (DemAdj M p R O) s₁ sa := (Finset.mem_filter.mp haC).2
      cases b with
      | none => exact False.elim (hO.1.1 (hiSubO hbD))
      | some sb =>
        exact Finset.mem_filter.mpr
          ⟨hiSubO hbD, hsa.tail ⟨i, hiSubO, haD, hbD⟩⟩
  have hle := Finset.card_le_card hsubE
  have hnoneC : none ∉ C := fun h => hO.1.1 (hCO h)
  exact hO.2 C hCsub ⟨hnoneC, lt_of_lt_of_le hgt hle⟩

/-- Turning a `DemAdj` path from `s₁` to `s₂` into an `AltWalk` from any bidder `i₀` ending at
the maximum-price edge `(i_m, s₂)` with total weight `p(some s₁) - v_{i₀}(s₁)`. -/
private theorem exists_altWalk_of_demPath [Fintype S] (M : AssignmentMarket B S)
    {p : Option S → ℕ} {R : B → Finset (Option S)} {O : Finset (Option S)}
    {s₁ s₂ : S} (hpath : Relation.ReflTransGen (DemAdj M p R O) s₁ s₂)
    {i_m : B} (hbm : p (some s₂) = M.budget i_m) (i₀ : B) :
    ∃ w : AltWalk B S i₀,
      w.endEdge = .maxPrice i_m s₂ ∧
      M.altWalkWeight w = (p (some s₁) : ℤ) - (M.val i₀ s₁ : ℤ) := by
  induction hpath using Relation.ReflTransGen.head_induction_on generalizing i₀ with
  | refl =>
    refine ⟨AltWalk.step i₀ s₂ (.maxPrice i_m s₂), rfl, ?_⟩
    simp only [altWalkWeight_step, altWalkWeight_maxPrice, ← hbm]
    ring
  | @head a b hadj _ ih =>
    obtain ⟨i₁, _, haD, hbD⟩ := hadj
    obtain ⟨w', hend', hwt'⟩ := ih i₁
    have hpa : priceReal p (some a) ≤ M.budget i₁ := (M.mem_restrictedDemandSet.mp haD).2.1
    have hpb : priceReal p (some b) ≤ M.budget i₁ := (M.mem_restrictedDemandSet.mp hbD).2.1
    have hle1 := (M.mem_restrictedDemandSet.mp haD).2.2 (some b)
      (M.mem_restrictedDemandSet.mp hbD).1 hpb
    have hle2 := (M.mem_restrictedDemandSet.mp hbD).2.2 (some a)
      (M.mem_restrictedDemandSet.mp haD).1 hpa
    rw [M.utility_le_utility_iff_of_le hpb hpa] at hle1
    rw [M.utility_le_utility_iff_of_le hpa hpb] at hle2
    have heqR : (M.val i₁ a : ℝ) - (p (some a) : ℝ) = (M.val i₁ b : ℝ) - (p (some b) : ℝ) := by
      simp only [itemVal_some, priceReal_apply] at hle1 hle2
      linarith
    have heqZ : (M.val i₁ a : ℤ) - (p (some a) : ℤ) = (M.val i₁ b : ℤ) - (p (some b) : ℤ) := by
      exact_mod_cast heqR
    refine ⟨AltWalk.step i₀ a w', hend', ?_⟩
    simp only [altWalkWeight_step, hwt']
    omega

/-- **Proposition 6 (`prop:genpos_expost`, `main.tex:555-557`)**:
if the market is in general position, then in every iteration of Algorithm 1 reaching Step 3
(`I^t ≠ ∅`), we have `|I^t| = 1`, and for the unique bidder `i ∈ I^t`, `|J_i^t| = 1`. -/
theorem card_step3Bidders_eq_one_of_isGeneralPosition [Fintype B] [Fintype S]
    (M : AssignmentMarket B S) (hgp : M.IsGeneralPosition)
    {st : AuctionState B S} (htr : M.AuctionTrace st)
    (hI : (M.step3Bidders st).Nonempty) :
    (M.step3Bidders st).card = 1 ∧
      ∀ i ∈ M.step3Bidders st, (M.droppedItems st i).card = 1 := by
  obtain ⟨hOmin, _, _, _⟩ := htr.prev_step_of_step3 hI
  -- Any two `(i₁, j₁)` and `(i₂, j₂)` with `i_k ∈ I^t` and `j_k ∈ J_{i_k}^t` must coincide!
  have hpair_eq : ∀ {i₁ i₂ : B} {j₁ j₂ : Option S},
      i₁ ∈ M.step3Bidders st → j₁ ∈ M.droppedItems st i₁ →
      i₂ ∈ M.step3Bidders st → j₂ ∈ M.droppedItems st i₂ →
      i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ i₂ j₁ j₂ hi₁ hj₁ hi₂ hj₂
    have hsubO₁ := (M.mem_step3Bidders.mp hi₁).2.1
    have hsubO₂ := (M.mem_step3Bidders.mp hi₂).2.1
    have hj₁O : j₁ ∈ st.prevOver := hsubO₁ (M.mem_droppedItems.mp hj₁).1
    have hj₂O : j₂ ∈ st.prevOver := hsubO₂ (M.mem_droppedItems.mp hj₂).1
    cases j₁ with
    | none => exact False.elim (hOmin.1.1 hj₁O)
    | some s₁ =>
      cases j₂ with
      | none => exact False.elim (hOmin.1.1 hj₂O)
      | some s₂ =>
        have hb₁ := htr.prevPrice_eq_budget_of_mem_droppedItems hi₁ hj₁
        have hb₂ := htr.prevPrice_eq_budget_of_mem_droppedItems hi₂ hj₂
        have hpath := M.demAdj_connected hOmin hj₁O hj₂O
        obtain ⟨w₂, hend₂, hwt₂⟩ := M.exists_altWalk_of_demPath hpath hb₂ i₁
        let w₁ : AltWalk B S i₁ := .maxPrice i₁ s₁
        have hwt_eq : M.altWalkWeight w₁ = M.altWalkWeight w₂ := by
          rw [hwt₂]
          simp only [w₁, altWalkWeight_maxPrice, hb₁]
        have hend_eq : w₁.endEdge = w₂.endEdge := by
          by_contra hne
          exact hgp i₁ w₁ w₂ hne hwt_eq
        rw [hend₂] at hend_eq
        simp only [w₁, AltWalk.endEdge_maxPrice, EndEdge.maxPrice.injEq] at hend_eq
        exact ⟨hend_eq.1, congrArg some hend_eq.2⟩
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨j₀, hj₀⟩ := (M.mem_step3Bidders.mp hi₀).2.2
  have hI_eq : M.step3Bidders st = {i₀} := by
    ext i
    simp only [Finset.mem_singleton]
    refine ⟨fun hi => ?_, fun h => h ▸ hi₀⟩
    obtain ⟨j, hj⟩ := (M.mem_step3Bidders.mp hi).2.2
    exact (hpair_eq hi hj hi₀ hj₀).1
  refine ⟨by rw [hI_eq, Finset.card_singleton], fun i hi => ?_⟩
  have hJ_eq : M.droppedItems st i = {j₀} := by
    ext j
    simp only [Finset.mem_singleton]
    refine ⟨fun hj => (hpair_eq hi hj hi₀ hj₀).2, fun h => ?_⟩
    have hieq : i = i₀ := by rw [hI_eq, Finset.mem_singleton] at hi; exact hi
    rw [h, hieq]
    exact hj₀
  rw [hJ_eq, Finset.card_singleton]

/-! ### Proposition 7 (`prop:welfmax_among_pareto`) and Theorem 1 -/

/-- Helper: for any zero-reserve outcome `(μ, p)`, `∑_i p(μ(i)) = ∑_{j : S} p(some j)`. -/
private theorem sum_price_assigned_eq_sum_all [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (hr : ∀ j : S, M.reserve j = 0) {μ : B → Option S} {p : Option S → ℝ}
    (ho : M.IsOutcome μ p) :
    ∑ i : B, p (μ i) = ∑ j : S, p (some j) := by
  classical
  have hsplit : ∑ i : B, p (μ i) = ∑ i : B, ∑ j : S, if μ i = some j then p (some j) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : μ i with
    | none => simp [ho.isPriceVector.price_none]
    | some s =>
      simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hex : ∃ i : B, μ i = some j
  · obtain ⟨i₀, hi₀⟩ := hex
    have huniq : ∀ i : B, μ i = some j ↔ i = i₀ := fun i =>
      ⟨fun h => ho.isAssignment i i₀ j h hi₀, fun h => h ▸ hi₀⟩
    simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · push Not at hex
    have hp0 : p (some j) = 0 := by simpa [hr j] using ho.unsold_price j hex
    simp [hex, hp0]

/-- Helper: for any assignment `ν` and nonnegative price vector `p` with `p none = 0`,
`∑_i p(ν(i)) ≤ ∑_{j : S} p(some j)`. -/
private theorem sum_price_assigned_le_sum_all [Fintype B] [Fintype S]
    {ν : B → Option S} (hν : IsAssignment ν) {p : Option S → ℝ}
    (hp0 : p none = 0) (hpnn : ∀ j : S, 0 ≤ p (some j)) :
    ∑ i : B, p (ν i) ≤ ∑ j : S, p (some j) := by
  classical
  have hsplit : ∑ i : B, p (ν i) = ∑ i : B, ∑ j : S, if ν i = some j then p (some j) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : ν i with
    | none => simp [hp0]
    | some s =>
      simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsplit, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hex : ∃ i : B, ν i = some j
  · obtain ⟨i₀, hi₀⟩ := hex
    have huniq : ∀ i : B, ν i = some j ↔ i = i₀ := fun i =>
      ⟨fun h => hν i i₀ j h hi₀, fun h => h ▸ hi₀⟩
    simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_rfl]
  · push Not at hex
    simp only [hex, ↓reduceIte, Finset.sum_const_zero]
    exact hpnn j

/-- **Proposition 7 (`prop:welfmax_among_pareto`, `main.tex:563-568`)**:
let `(μ, p)` and `(ν, q)` be core outcomes (with zero reserve prices). If
`π_i(μ(i), p) ≥ π_i(ν(i), q)` for all bidders `i`, then `∑_i v_i(μ(i)) ≥ ∑_i v_i(ν(i))`. -/
theorem socialWelfare_ge_of_utility_ge [Fintype B] [Finite S] (M : AssignmentMarket B S)
    (hr : ∀ j : S, M.reserve j = 0) {μ ν : B → Option S} {p q : Option S → ℝ}
    (hμ : M.IsCoreOutcome μ p) (hν : M.IsCoreOutcome ν q)
    (hutil : ∀ i : B, M.utility i (ν i) q ≤ M.utility i (μ i) p) :
    M.socialWelfare ν ≤ M.socialWelfare μ := by
  have : Fintype S := Fintype.ofFinite S
  suffices hR : (M.socialWelfare ν : ℝ) ≤ (M.socialWelfare μ : ℝ) by exact_mod_cast hR
  rw [M.socialWelfare_eq_sum_val hr μ, M.socialWelfare_eq_sum_val hr ν]
  simp only [Int.cast_sum, Int.cast_natCast]
  have hsum_μ : ∑ i : B, (M.itemVal i (μ i) : ℝ) =
      ∑ i : B, ((M.itemVal i (μ i) : ℝ) - p (μ i)) + ∑ j : S, p (some j) := by
    rw [← M.sum_price_assigned_eq_sum_all hr hμ.isOutcome, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsum_ν : ∑ i : B, (M.itemVal i (ν i) : ℝ) =
      ∑ i : B, ((M.itemVal i (ν i) : ℝ) - q (ν i)) + ∑ i : B, q (ν i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hple : ∑ i : B, p (ν i) ≤ ∑ j : S, p (some j) :=
    sum_price_assigned_le_sum_all hν.isOutcome.isAssignment
      hμ.isOutcome.isPriceVector.price_none
      (fun j => hμ.isOutcome.isPriceVector.nonneg (some j))
  have hterm : ∀ i : B,
      ((M.itemVal i (ν i) : ℝ) - q (ν i)) + q (ν i) ≤
        ((M.itemVal i (μ i) : ℝ) - p (μ i)) + p (ν i) := by
    intro i
    have hu : (M.itemVal i (ν i) : ℝ) - q (ν i) ≤ (M.itemVal i (μ i) : ℝ) - p (μ i) := by
      have hi := hutil i
      rwa [M.utility_le_utility_iff_of_le (hν.isOutcome.budget_feasible i)
        (hμ.isOutcome.budget_feasible i)] at hi
    by_cases hpb : p (ν i) < M.budget i
    · have hnob := hμ.val_sub_price_ge_of_lt_budget hpb
      linarith
    · push Not at hpb
      have hqb := hν.isOutcome.budget_feasible i
      linarith
  have hsum_term := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_term
  linarith

/-- Every finite zero-reserve assignment market admits a welfare-maximizing core outcome. -/
theorem exists_welfareMaxCoreOutcome [Fintype B] [Finite S] (M : AssignmentMarket B S)
    (hr : ∀ j : S, M.reserve j = 0) :
    ∃ (μ : B → Option S) (p : Option S → ℝ), M.IsWelfareMaxCoreOutcome μ p := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let coreAssigns : Finset (B → Option S) :=
    Finset.univ.filter fun μ => ∃ p : Option S → ℝ, M.IsCoreOutcome μ p
  have hne : coreAssigns.Nonempty := by
    obtain ⟨μ, p, hc⟩ := M.exists_coreOutcome hr
    exact ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hc⟩⟩⟩
  obtain ⟨μ₀, hμ₀mem, hmax⟩ := coreAssigns.exists_max_image M.socialWelfare hne
  obtain ⟨p₀, hp₀⟩ := (Finset.mem_filter.mp hμ₀mem).2
  exact ⟨μ₀, p₀, hp₀, fun ν q hνq => hmax ν (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q, hνq⟩⟩)⟩

/-- **Theorem 1, part 1 (`main.tex:574-578`)**:
for any Step-4 policy `π4`, bidders in `I^t` in Step 3 of Algorithm 1 can be chosen such that
the returned outcome `(μ, p)` is a welfare-maximizing core outcome. -/
theorem auction_reaches_welfareMaxCoreOutcome [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (hr : ∀ j : S, M.reserve j = 0) (π4 : M.Step4Policy) :
    ∃ (π3 : M.Step3Policy) (k : ℕ) (μ : B → Option S),
      M.IsTerminal (M.runState π3 π4 k) ∧
      M.IsWelfareMaxCoreOutcome μ (priceReal (M.runState π3 π4 k).price) := by
  obtain ⟨ν₀, q₀, hν₀core, hν₀max⟩ := M.exists_welfareMaxCoreOutcome hr
  obtain ⟨π3, k, μ, hterm, hCore, _, hutil⟩ := M.reachable_coreOutcome_dominates hr hν₀core π4
  refine ⟨π3, k, μ, hterm, hCore, fun ν q hνq => ?_⟩
  exact le_trans (hν₀max ν q hνq) (M.socialWelfare_ge_of_utility_ge hr hCore hν₀core hutil)

/-- **Theorem 1, part 2 (`main.tex:577-578`)**:
if `|I^t| = 1` whenever Step 3 is reached during Algorithm 1, then the resulting outcome
`(μ, p)` is a welfare-maximizing core outcome. -/
theorem welfareMaxCoreOutcome_of_unique_step3 [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (hr : ∀ j : S, M.reserve j = 0) (π3 : M.Step3Policy) (π4 : M.Step4Policy) {k : ℕ}
    {μ : B → Option S}
    (hterm : M.IsTerminal (M.runState π3 π4 k))
    (hAssign : IsAssignment μ)
    (hDem : ∀ i : B, μ i ∈ M.restrictedDemandSet i (priceReal (M.runState π3 π4 k).price)
      ((M.runState π3 π4 k).restr i))
    (hPos : ∀ j : S, 0 < (M.runState π3 π4 k).price (some j) → ∃ i : B, μ i = some j)
    (huniq : ∀ t < k, (M.step3Bidders (M.runState π3 π4 t)).Nonempty →
      (M.step3Bidders (M.runState π3 π4 t)).card = 1) :
    M.IsWelfareMaxCoreOutcome μ (priceReal (M.runState π3 π4 k).price) := by
  obtain ⟨⟨hCore, hbidOpt⟩, _⟩ :=
    M.bidderOptimal_of_unique_step3 hr π3 π4 hterm hAssign hDem hPos huniq
  exact ⟨hCore, fun ν q hνq =>
    M.socialWelfare_ge_of_utility_ge hr hCore hνq (hbidOpt ν q hνq)⟩

end AssignmentMarket

/-! ### Theorem 2 (`thm:ic`): Impossibility of an IC core-selecting mechanism -/

/-- A bidder's type `(v_i, b^i)` in a zero-reserve assignment market over goods `S`. -/
@[ext]
structure BidderType (S : Type v) where
  /-- Bidder's valuation `v_i : S → ℕ`. -/
  val : S → ℕ
  /-- Bidder's positive integer budget `b^i`. -/
  budget : ℕ
  /-- Positivity of the budget. -/
  budget_pos : 0 < budget

/-- A profile of bidder types `(v_i, b^i)_{i ∈ B}` determines a zero-reserve assignment market. -/
def marketOfProfile {B : Type u} {S : Type v} (prof : B → BidderType S) :
    AssignmentMarket B S where
  val i j := (prof i).val j
  budget i := (prof i).budget
  budget_pos i := (prof i).budget_pos
  reserve _ := 0

/-- A direct-revelation mechanism mapping every bidder profile to an assignment and price vector
(`main.tex:614-615`). -/
structure Mechanism (B : Type u) (S : Type v) where
  /-- Allocation rule `μ`. -/
  assign : (B → BidderType S) → (B → Option S)
  /-- Pricing rule `p`. -/
  price : (B → BidderType S) → (Option S → ℝ)

namespace Mechanism

variable {B : Type u} {S : Type v}

/-- A mechanism is *core-selecting* if it outputs a core-stable outcome on every profile. -/
@[expose] def IsCoreSelecting (ℳ : Mechanism B S) : Prop :=
  ∀ prof : B → BidderType S,
    (marketOfProfile prof).IsCoreOutcome (ℳ.assign prof) (ℳ.price prof)

/-- A mechanism is *incentive-compatible* (dominant-strategy truthful) if no bidder can
strictly increase their true utility by unilaterally misreporting their valuation and budget. -/
@[expose] def IsIncentiveCompatible (ℳ : Mechanism B S) : Prop :=
  ∀ [DecidableEq B] (prof : B → BidderType S) (i : B) (alt : BidderType S),
    let prof' := Function.update prof i alt
    (marketOfProfile prof).utility i (ℳ.assign prof' i) (ℳ.price prof') ≤
      (marketOfProfile prof).utility i (ℳ.assign prof i) (ℳ.price prof)

end Mechanism

/-- **Theorem 2 (`thm:ic`, `main.tex:609-623`)** (general form for any `2 ≤ |S| < |B|`):
in assignment markets with payoff-maximizing, budget-constrained bidders, there is no
incentive-compatible mechanism that always terminates in a core-stable outcome. -/
theorem no_ic_core_mechanism {B : Type u} {S : Type v} [Fintype B] [Fintype S]
    (hS : 2 ≤ Fintype.card S) (hBS : Fintype.card S < Fintype.card B) :
    ¬ ∃ ℳ : Mechanism B S, ℳ.IsCoreSelecting ∧ ℳ.IsIncentiveCompatible := by
  classical
  rintro ⟨ℳ, hcore, hic⟩
  -- Profile 1: all bidders value every item at 10 with budget 1.
  let t₁ : BidderType S := ⟨fun _ => 10, 1, by omega⟩
  let t₂ : BidderType S := ⟨fun _ => 10, 2, by omega⟩
  let prof : B → BidderType S := fun _ => t₁
  let M := marketOfProfile prof
  let μ := ℳ.assign prof
  let p := ℳ.price prof
  have hc₁ : M.IsCoreOutcome μ p := hcore prof
  -- By pigeonhole (`|S| < |B|`), some bidder `i₀` receives the dummy item `none`.
  have hex_none : ∃ i₀ : B, μ i₀ = none := by
    by_contra hall
    push Not at hall
    let f : B → S := fun i => Option.get (μ i) (Option.isSome_iff_ne_none.mpr (hall i))
    have hfinj : Function.Injective f := by
      intro i₁ i₂ heq
      have h1 : μ i₁ = some (f i₁) := (Option.some_get _).symm
      have h2 : μ i₂ = some (f i₂) := (Option.some_get _).symm
      exact hc₁.isOutcome.isAssignment i₁ i₂ (f i₁) h1 (heq ▸ h2)
    have hcard := Fintype.card_le_of_injective f hfinj
    omega
  obtain ⟨i₀, hi₀_none⟩ := hex_none
  -- Profile 2: bidder `i₀` misreports budget `2`, while all other bidders report budget `1`.
  let prof' : B → BidderType S := Function.update prof i₀ t₂
  let M' := marketOfProfile prof'
  let μ' := ℳ.assign prof'
  let p' := ℳ.price prof'
  have hc₂ : M'.IsCoreOutcome μ' p' := hcore prof'
  have hb_i₀ : M'.budget i₀ = 2 := by simp [M', marketOfProfile, prof', t₂]
  have hb_other : ∀ i : B, i ≠ i₀ → M'.budget i = 1 := by
    intro i hi
    simp [M', marketOfProfile, prof', Function.update_of_ne hi, prof, t₁]
  have hval' : ∀ (i : B) (s : S), M'.val i s = 10 := by
    intro i s
    by_cases hi : i = i₀
    · subst hi; simp [M', marketOfProfile, prof', t₂]
    · simp [M', marketOfProfile, prof', Function.update_of_ne hi, prof, t₁]
  -- Step 1: Under `prof'`, bidder `i₀` must receive some real item `s₁`.
  have hi₀_some : ∃ s₁ : S, μ' i₀ = some s₁ := by
    cases hμ' : μ' i₀ with
    | some s₁ => exact ⟨s₁, rfl⟩
    | none =>
      exfalso
      have hSne : Nonempty S := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨s₀⟩ := hSne
      -- Show `p' (some s₀) ≤ 1 < 2 = M'.budget i₀`.
      have hp_le1 : p' (some s₀) ≤ 1 := by
        by_cases hex : ∃ i : B, μ' i = some s₀
        · obtain ⟨i, hi⟩ := hex
          have hne : i ≠ i₀ := fun h => by rw [h, hμ'] at hi; cases hi
          have hbud := hc₂.isOutcome.budget_feasible i
          rw [hi, hb_other i hne, Nat.cast_one] at hbud
          exact hbud
        · push Not at hex
          have hp0 : p' (some s₀) = 0 := by
            simpa [M', marketOfProfile] using hc₂.isOutcome.unsold_price s₀ hex
          linarith
      have hplt : p' (some s₀) < M'.budget i₀ := by
        rw [hb_i₀, Nat.cast_ofNat]
        linarith
      have hnob := hc₂.val_sub_price_ge_of_lt_budget hplt
      simp only [hμ', AssignmentMarket.itemVal_none, AssignmentMarket.itemVal_some, hval',
        hc₂.isOutcome.isPriceVector.price_none, Nat.cast_zero, sub_self, Nat.cast_ofNat] at hnob
      linarith
  obtain ⟨s₁, hs₁⟩ := hi₀_some
  -- Step 2: Among `B \ {i₀}` (size `≥ |S|`), some other bidder `i₂ ≠ i₀` receives `none`.
  have hex_other_none : ∃ i₂ : B, i₂ ≠ i₀ ∧ μ' i₂ = none := by
    by_contra hall
    push Not at hall
    let f : {i : B // i ≠ i₀} → {s : S // s ≠ s₁} := fun ⟨i, hi⟩ =>
      ⟨Option.get (μ' i) (Option.isSome_iff_ne_none.mpr (hall i hi)), by
        intro heq
        have h1 : μ' i = some s₁ := heq ▸ (Option.some_get _).symm
        exact hi (hc₂.isOutcome.isAssignment i i₀ s₁ h1 hs₁)⟩
    have hfinj : Function.Injective f := by
      intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
      have hvalEq : (f ⟨i₁, hi₁⟩).1 = (f ⟨i₂, hi₂⟩).1 := congrArg Subtype.val heq
      have h1 : μ' i₁ = some (f ⟨i₁, hi₁⟩).1 := (Option.some_get _).symm
      have h2 : μ' i₂ = some (f ⟨i₂, hi₂⟩).1 := (Option.some_get _).symm
      exact Subtype.ext (hc₂.isOutcome.isAssignment i₁ i₂ _ h1 (hvalEq ▸ h2))
    have hcard := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_subtype_compl, Fintype.card_unique] at hcard
    omega
  obtain ⟨i₂, hi₂_ne, hi₂_none⟩ := hex_other_none
  -- Step 3: There exists a second real item `s₂ ≠ s₁` (since `|S| ≥ 2`).
  have hex_s₂ : ∃ s₂ : S, s₂ ≠ s₁ := by
    by_contra hall
    push Not at hall
    have hle1 : Fintype.card S ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      rw [hall a, hall b]
    omega
  obtain ⟨s₂, hs₂_ne⟩ := hex_s₂
  -- Step 4: Any real item `s` has `p' (some s) ≥ 1`, because `i₂` gets `none` and has budget `1`.
  have hp_ge1 : ∀ s : S, 1 ≤ p' (some s) := by
    intro s
    by_contra hlt
    push Not at hlt
    have hplt : p' (some s) < M'.budget i₂ := by
      rw [hb_other i₂ hi₂_ne, Nat.cast_one]
      exact hlt
    have hnob := hc₂.val_sub_price_ge_of_lt_budget hplt
    simp only [hi₂_none, AssignmentMarket.itemVal_none, AssignmentMarket.itemVal_some, hval',
      hc₂.isOutcome.isPriceVector.price_none, Nat.cast_zero, sub_self, Nat.cast_ofNat] at hnob
    linarith
  -- Step 5: `p' (some s₂) ≤ 1`, since `s₂ ≠ s₁` cannot be assigned to `i₀`.
  have hp_s₂_le1 : p' (some s₂) ≤ 1 := by
    by_cases hex : ∃ i : B, μ' i = some s₂
    · obtain ⟨i, hi⟩ := hex
      have hne : i ≠ i₀ := fun h => by
        rw [h, hs₁] at hi
        exact hs₂_ne (Option.some.inj hi).symm
      have hbud := hc₂.isOutcome.budget_feasible i
      rw [hi, hb_other i hne, Nat.cast_one] at hbud
      exact hbud
    · push Not at hex
      have hp0 : p' (some s₂) = 0 := by
        simpa [M', marketOfProfile] using hc₂.isOutcome.unsold_price s₂ hex
      linarith
  have hp_s₂_eq1 : p' (some s₂) = 1 := le_antisymm hp_s₂_le1 (hp_ge1 s₂)
  -- Step 6: Since `p' (some s₂) = 1 < 2 = b^{i₀}`, `(i₀, s₂)` is not blocking, so `p'(s₁) ≤ 1`.
  have hp_s₁_le1 : p' (some s₁) ≤ 1 := by
    have hplt : p' (some s₂) < M'.budget i₀ := by
      rw [hp_s₂_eq1, hb_i₀, Nat.cast_ofNat]; norm_num
    have hnob := hc₂.val_sub_price_ge_of_lt_budget hplt
    simp only [hs₁, AssignmentMarket.itemVal_some, hval', hp_s₂_eq1, Nat.cast_ofNat] at hnob
    linarith
  have hp_s₁_eq1 : p' (some s₁) = 1 := le_antisymm hp_s₁_le1 (hp_ge1 s₁)
  -- Step 7: Bidder `i₀` strictly profits by misreporting `t₂` (utility `9 > 0` within budget `1`).
  have hic_i₀ := hic prof i₀ t₂
  have hbud_true : p' (μ' i₀) ≤ M.budget i₀ := by
    simp only [hs₁, hp_s₁_eq1, M, marketOfProfile, prof, t₁, Nat.cast_one, le_rfl]
  have hbud_orig : p (μ i₀) ≤ M.budget i₀ := hc₁.isOutcome.budget_feasible i₀
  change M.utility i₀ (μ' i₀) p' ≤ M.utility i₀ (μ i₀) p at hic_i₀
  rw [M.utility_le_utility_iff_of_le hbud_true hbud_orig] at hic_i₀
  simp only [hs₁, hi₀_none, AssignmentMarket.itemVal_some, AssignmentMarket.itemVal_none,
    hp_s₁_eq1, hc₁.isOutcome.isPriceVector.price_none, M, marketOfProfile, prof, t₁,
    Nat.cast_ofNat, Nat.cast_zero, sub_self] at hic_i₀
  linarith

/-- Concrete `3 × 2` specialization of **Theorem 2 (`thm:ic`, `main.tex:609-623`)** matching
the three bidders and two items in the paper's proof. -/
theorem no_ic_core_mechanism_3x2 :
    ¬ ∃ ℳ : Mechanism (Fin 3) (Fin 2), ℳ.IsCoreSelecting ∧ ℳ.IsIncentiveCompatible :=
  no_ic_core_mechanism (by simp) (by simp)

end Papers.arxiv_2205_06132
