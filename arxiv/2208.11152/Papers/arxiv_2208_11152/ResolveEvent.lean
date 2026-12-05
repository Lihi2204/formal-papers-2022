module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11152.Defs
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Event Resolution Lemma (`proof_resolve.tex`, `high_cost.tex:118-140`)

This module formalizes Section 6.5 (`proof_resolve.tex:1-154`) of Huacheng Yu, *Strong XOR Lemma
for Communication with Bounded Rounds* (`arXiv:2208.11152`):

* The iterative support-pruning process removing low-conditional-probability `(M_0)`, `(X, M)`,
  `(Y, M)`, odd `(X, M_{≤i})`, and even `(Y, M_{≤i})` atoms from an event `W`.
* Claim `cl_prob_drop`: the total probability mass removed into `B_0 ∪ B_1` is at most
  `γ * Pr[W]`.
* Lemma `lem_resolve_event`: partitioning `W` into `(G, B_0, B_1)` of the form `W ∩ S` for
  `S ∈ S_rec(ρ)` together with a partition `(E_0, E_1)` of `Y × M` such that conditioning
  `ρ_G := (ρ | G)` on `G_b := G ∩ E_b` bounds the $\theta$- and $\chi^2$-costs and aligns the
  majority bit of `h(X, Y)` with `b`.
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib.Probability
open scoped BigOperators ENNReal

section ResolveHelpers

variable {Ω X Y : Type*} {r : ℕ} {Msg : Fin (r + 1) → Type*}

/-- View obtained by conditioning `v.law` on a positive-probability event `G`. -/
@[expose] noncomputable def ProtocolView.filterView (v : ProtocolView Ω X Y r Msg)
    (G : Set Ω) (hG : ∃ ω ∈ G, ω ∈ v.law.support) : ProtocolView Ω X Y r Msg where
  law := v.law.filter G hG
  xOf := v.xOf
  yOf := v.yOf
  mOf := v.mOf

/-- Pushing `filterView` forward to `GenProtocol` equals filtering `v.law` then mapping. -/
theorem ProtocolView.filterView_toGenProtocol (v : ProtocolView Ω X Y r Msg)
    (G : Set Ω) (hG : ∃ ω ∈ G, ω ∈ v.law.support) :
    (v.filterView G hG).toGenProtocol =
      (v.law.filter G hG).map fun ω => (v.xOf ω, v.yOf ω, v.mOf ω) := by rfl

/-- Conditioning `filterView v G` on `{ω | (v.yOf ω, v.mOf ω) ∈ E}` agrees with conditioning on
`G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ E}`. -/
theorem evProb_filter_inter_left [Fintype Ω] (p : PMF Ω) {G E : Set Ω}
    (hG : ∃ ω ∈ G, ω ∈ p.support) :
    evProb (p.filter G hG) E = evProb p (G ∩ E) / evProb p G := by
  have h := evProb_filter_apply p G hG E
  rw [evProbCond_eq_div, Set.inter_comm] at h
  exact h

/-- `expectCond` under `p.filter G` on `E` equals `expectCond` under `p` on `G ∩ E`. -/
theorem expectCond_filter_eq_inter [Fintype Ω] (p : PMF Ω) {G E : Set Ω}
    (hG : ∃ ω ∈ G, ω ∈ p.support) (g : Ω → ℝ) :
    expectCond (p.filter G hG) E g = expectCond p (G ∩ E) g := by
  classical
  have hGpos : 0 < evProb p G := (evProb_pos_iff p G).mpr hG
  rw [expectCond_eq_sum, expectCond_eq_sum, evProb_filter_inter_left]
  have hnum : (∑ ω, if ω ∈ E then ((p.filter G hG) ω).toReal * g ω else 0) =
      (∑ ω, if ω ∈ G ∩ E then (p ω).toReal * g ω else 0) / evProb p G := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hE : ω ∈ E <;> by_cases hGω : ω ∈ G
    · rw [ite_eq_left hE, ite_eq_left ⟨hGω, hE⟩, Cslib.Probability.PMF.filter_apply_toReal,
        ite_eq_left hGω, ← evProb_eq_toOuterMeasure]
      ring
    · rw [ite_eq_left hE, ite_eq_right (fun h => hGω h.1),
        Cslib.Probability.PMF.filter_apply_toReal, ite_eq_right hGω, zero_mul, zero_div]
    · rw [ite_eq_right hE, ite_eq_right (fun h => hE h.2), zero_div]
    · rw [ite_eq_right hE, ite_eq_right (fun h => hE h.2), zero_div]
  rw [hnum, div_div_div_cancel_right₀ hGpos.ne']

/-- `expectCond` under `p.filter G` on a sub-event `A ⊆ G` equals `expectCond` under `p` on `A`. -/
theorem expectCond_filter_of_subset [Fintype Ω] (p : PMF Ω) {G A : Set Ω}
    (hG : ∃ ω ∈ G, ω ∈ p.support) (hAG : A ⊆ G) (g : Ω → ℝ) :
    expectCond (p.filter G hG) A g = expectCond p A g := by
  rw [expectCond_filter_eq_inter, Set.inter_eq_right.mpr hAG]

private theorem expectCond_toGenProtocol_preimage [Fintype Ω] [Fintype X] [Fintype Y]
    [∀ i, Fintype (Msg i)] (v : ProtocolView Ω X Y r Msg)
    (E : Set (X × Y × Transcript r Msg)) (g : X × Y × Transcript r Msg → ℝ) :
    expectCond v.toGenProtocol E g =
      expectCond v.law ((fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) ⁻¹' E)
        (fun ω => g (v.xOf ω, v.yOf ω, v.mOf ω)) := by
  classical
  rw [expectCond_eq_sum, expectCond_eq_sum]
  have hev : evProb v.toGenProtocol E =
      evProb v.law ((fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) ⁻¹' E) := by
    rw [evProb_eq_toOuterMeasure, evProb_eq_toOuterMeasure, ProtocolView.toGenProtocol_eq_map,
      PMF.toOuterMeasure_map_apply]
  rw [hev]
  congr 1
  simp_rw [ProtocolView.toGenProtocol_eq_map, Cslib.Probability.PMF.map_apply_toReal]
  have hpush : ∀ p : X × Y × Transcript r Msg,
      (if p ∈ E then (∑ ω, if p = (v.xOf ω, v.yOf ω, v.mOf ω) then (v.law ω).toReal else 0) *
          g p else 0) =
        ∑ ω, if p = (v.xOf ω, v.yOf ω, v.mOf ω) ∧ p ∈ E then (v.law ω).toReal * g p else 0 := by
    intro p
    by_cases hp : p ∈ E
    · rw [ite_eq_left hp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hω : p = (v.xOf ω, v.yOf ω, v.mOf ω)
      · subst hω; simp [hp]
      · simp [hω]
    · rw [ite_eq_right hp]
      exact (Finset.sum_eq_zero fun ω _ => by simp [hp]).symm
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (v.xOf ω, v.yOf ω, v.mOf ω)]
  · simp [Set.mem_preimage]
  · intro p _ hp; rw [ite_eq_right]; rintro ⟨h1, -⟩; exact hp h1
  · simp

/-- Pushing a `ProtocolView` forward preserves `thetaCostView` on any event that is a preimage
of an event on `X × Y × Transcript`. -/
theorem thetaCostView_toGenProtocol_preimage [Fintype Ω] [Fintype X] [Fintype Y]
    [∀ i, Fintype (Msg i)] (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    (E : Set (X × Y × Transcript r Msg)) :
    thetaCostView v.toGenProtocol.toView μ E =
      thetaCostView v μ ((fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) ⁻¹' E) := by
  rw [thetaCostView_eq, thetaCostView_eq, GenProtocol.toView_toGenProtocol]
  exact expectCond_toGenProtocol_preimage v E
    (fun p => thetaCostAt v.toGenProtocol μ p.1 p.2.1 p.2.2)

/-- Pushing a `ProtocolView` forward preserves `chiSqCostAView` on preimage events. -/
theorem chiSqCostAView_toGenProtocol_preimage [Fintype Ω] [Fintype X] [Fintype Y]
    [∀ i, Fintype (Msg i)] (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    (E : Set (X × Y × Transcript r Msg)) :
    chiSqCostAView v.toGenProtocol.toView μ E =
      chiSqCostAView v μ ((fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) ⁻¹' E) := by
  rw [chiSqCostAView_eq, chiSqCostAView_eq, GenProtocol.toView_toGenProtocol]
  exact expectCond_toGenProtocol_preimage v E
    (fun p => chiSqCostAAt v.toGenProtocol μ p.1 p.2.1 p.2.2)

/-- Pushing a `ProtocolView` forward preserves `chiSqCostBView` on preimage events. -/
theorem chiSqCostBView_toGenProtocol_preimage [Fintype Ω] [Fintype X] [Fintype Y]
    [∀ i, Fintype (Msg i)] (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    (E : Set (X × Y × Transcript r Msg)) :
    chiSqCostBView v.toGenProtocol.toView μ E =
      chiSqCostBView v μ ((fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) ⁻¹' E) := by
  rw [chiSqCostBView_eq, chiSqCostBView_eq, GenProtocol.toView_toGenProtocol]
  exact expectCond_toGenProtocol_preimage v E
    (fun p => chiSqCostBAt v.toGenProtocol μ p.1 p.2.1 p.2.2)

private theorem probEq_pos_of_mem_support {α β : Type*} [Fintype α] {p : PMF α} {a : α}
    (ha : a ∈ p.support) (φ : α → β) : 0 < probEq p φ (φ a) := by
  rw [probEq_eq_evProb, evProb_pos_iff]
  exact ⟨a, rfl, ha⟩

private theorem condProbEq_pos_of_mem_support {α β γ : Type*} [Fintype α] {p : PMF α} {a : α}
    (ha : a ∈ p.support) (φ : α → β) (ψ : α → γ) : 0 < condProbEq p φ ψ (φ a) (ψ a) := by
  rw [condProbEq_eq_div]
  exact div_pos (probEq_pos_of_mem_support ha (fun z => (φ z, ψ z)))
    (probEq_pos_of_mem_support ha ψ)

private theorem sum_ite_update_insert {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    (P : ι → Prop) [DecidablePred P] (S : ∀ j, Finset (β j)) (f : ∀ j, β j → ℝ)
    (i : ι) (hi : P i) (a : β i) (ha : a ∉ S i) [DecidableEq (β i)] :
    (∑ j : ι, if P j then ∑ p ∈ Function.update S i (insert a (S i)) j, f j p else 0) =
      (∑ j : ι, if P j then ∑ p ∈ S j, f j p else 0) + f i a := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : ∀ j ∈ Finset.univ.erase i,
      (if P j then ∑ p ∈ Function.update S i (insert a (S i)) j, f j p else 0) =
      (if P j then ∑ p ∈ S j, f j p else 0) := fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [Finset.sum_congr rfl hrest, ite_eq_left hi, ite_eq_left hi, Function.update_self,
    Finset.sum_insert ha]
  ring

private theorem expectCond_filter_mul_le [Fintype Ω] (p : PMF Ω) {G A : Set Ω}
    (hG : ∃ ω ∈ G, ω ∈ p.support) (hAG : A ⊆ G) (hA : 0 < evProb p A)
    {C : ℝ} {f₁ f₂ : Ω → ℝ}
    (hpt : ∀ ω ∈ A, ω ∈ p.support → f₁ ω ≤ C * f₂ ω) :
    expectCond (p.filter G hG) A f₁ ≤ C * expectCond p A f₂ := by
  classical
  rw [expectCond_filter_of_subset p hG hAG, expectCond_eq_sum, expectCond_eq_sum,
    ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) hA.le
  by_cases hω : ω ∈ A
  · rw [ite_eq_left hω, ite_eq_left hω]
    by_cases hs : ω ∈ p.support
    · calc
        (p ω).toReal * f₁ ω ≤ (p ω).toReal * (C * f₂ ω) :=
          mul_le_mul_of_nonneg_left (hpt ω hω hs) ENNReal.toReal_nonneg
        _ = C * ((p ω).toReal * f₂ ω) := by ring
    · simp [(PMF.apply_eq_zero_iff p ω).mpr hs]
  · simp [hω]

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hsp : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hsp (ha0.trans hag)

/-- Equivalence splitting `m_{≤i}` into `(m_{<i}, m_i)`. -/
private def msgLeSplitEquiv {r : ℕ} {Msg : Fin (r + 1) → Type*} (i : Fin (r + 1)) :
    (∀ j : {k : Fin (r + 1) // k ≤ i}, Msg j.1) ≃
      (∀ j : {k : Fin (r + 1) // k < i}, Msg j.1) × Msg i where
  toFun mle := (fun j => mle ⟨j.1, le_of_lt j.2⟩, mle ⟨i, le_rfl⟩)
  invFun p j :=
    if hlt : j.1 < i then p.1 ⟨j.1, hlt⟩
    else
      have heq : j.1 = i := le_antisymm j.2 (not_lt.mp hlt)
      heq.symm ▸ p.2
  left_inv mle := by
    funext j
    by_cases hlt : j.1 < i
    · simp [hlt]
    · have heq : j.1 = i := le_antisymm j.2 (not_lt.mp hlt)
      simp only [hlt, ↓reduceDIte]
      cases j with | mk k hk => dsimp only at heq; subst heq; rfl
  right_inv p := by
    rcases p with ⟨mlt, mi⟩
    refine Prod.ext (funext fun j => by simp [j.2]) ?_
    simp

/-- Number of positive rounds (`isOddRound i ∨ isEvenRound i`) in `Fin (r + 1)` equals `r`. -/
private theorem card_pos_rounds (r : ℕ) :
    (∑ i : Fin (r + 1), if isOddRound i then (1 : ℝ) else 0) +
      (∑ i : Fin (r + 1), if isEvenRound i then (1 : ℝ) else 0) = (r : ℝ) := by
  rw [← Finset.sum_add_distrib, Fin.sum_univ_succ]
  have h0 : isOddRound (0 : Fin (r + 1)) = false ∧ isEvenRound (0 : Fin (r + 1)) = false := by
    simp [isOddRound_eq_decide, isEvenRound_eq_decide]
  rw [h0.1, h0.2]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
  have h1 : ∀ j : Fin r,
      ((if isOddRound j.succ then (1 : ℝ) else 0) +
        if isEvenRound j.succ then (1 : ℝ) else 0) = 1 := by
    intro j
    by_cases hodd : isOddRound j.succ
    · have heven : isEvenRound j.succ = false := by
        simp only [isOddRound_eq_decide, decide_eq_true_eq] at hodd
        simp only [isEvenRound_eq_decide, decide_eq_false_iff_not]
        omega
      simp [hodd, heven]
    · have heven : isEvenRound j.succ = true := by
        simp only [isOddRound_eq_decide, decide_eq_true_eq, Fin.val_succ] at hodd
        simp only [isEvenRound_eq_decide, decide_eq_true_eq, Fin.val_succ]
        omega
      simp [hodd, heven]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end ResolveHelpers

/-! ### Iterative Support-Pruning Process (`proof_resolve.tex:20-99`) -/

section PruningProcess

variable {Ω X Y : Type*} [Fintype Ω] {r : ℕ} {Msg : Fin (r + 1) → Type*}

/-- State of the iterative pruning process (`proof_resolve.tex:22-41`), recording the accumulated
bad sets `B_XM`, `B_YM` together with the finite sets of already-removed atoms in each of the
`r + 3` pruning buckets. -/
private structure PruneState (X Y : Type*) (r : ℕ) (Msg : Fin (r + 1) → Type*) where
  B_XM : Set (X × Transcript r Msg)
  B_YM : Set (Y × Transcript r Msg)
  remM0 : Finset (Msg 0)
  remXM : Finset (X × Transcript r Msg)
  remYM : Finset (Y × Transcript r Msg)
  remOdd : ∀ i : Fin (r + 1), Finset (X × (∀ j : {k : Fin (r + 1) // k ≤ i}, Msg j.1))
  remEven : ∀ i : Fin (r + 1), Finset (Y × (∀ j : {k : Fin (r + 1) // k ≤ i}, Msg j.1))

/-- Remaining event `W_tmp = W ∩ {(X, M) ∉ B_XM ∧ (Y, M) ∉ B_YM}`. -/
private def remEvent (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (st : PruneState X Y r Msg) : Set Ω :=
  W ∩ {ω | (v.xOf ω, v.mOf ω) ∉ st.B_XM ∧ (v.yOf ω, v.mOf ω) ∉ st.B_YM}

/-- Upper-bound budget accumulated by all atoms removed so far. -/
private noncomputable def pruneBudget (v : ProtocolView Ω X Y r Msg) (W : Set Ω) (γ : ℝ)
    (st : PruneState X Y r Msg) : ℝ :=
  (γ / ((r : ℝ) + 3)) * (
    (∑ m₀ ∈ st.remM0, evProb v.law W * probEq v.law (fun ω => v.mOf ω 0) m₀) +
    (∑ xm ∈ st.remXM, evProb v.law W * probEq v.law (fun ω => (v.xOf ω, v.mOf ω)) xm) +
    (∑ ym ∈ st.remYM, evProb v.law W * probEq v.law (fun ω => (v.yOf ω, v.mOf ω)) ym) +
    (∑ i : Fin (r + 1), if isOddRound i then
      ∑ p ∈ st.remOdd i,
        probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
          (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) *
        condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
          (p.2 ⟨i, le_rfl⟩) (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩)
      else 0) +
    (∑ i : Fin (r + 1), if isEvenRound i then
      ∑ p ∈ st.remEven i,
        probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
          (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) *
        condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
          (p.2 ⟨i, le_rfl⟩) (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩)
      else 0))

/-- Loop invariant preserved at every step of the iterative pruning process. -/
private structure PruneInv (v : ProtocolView Ω X Y r Msg) (W : Set Ω) (γ : ℝ)
    (st : PruneState X Y r Msg) : Prop where
  m0_excl : ∀ m₀ ∈ st.remM0, ∀ x m, m 0 = m₀ → (x, m) ∈ st.B_XM
  xm_excl : ∀ xm ∈ st.remXM, xm ∈ st.B_XM
  ym_excl : ∀ ym ∈ st.remYM, ym ∈ st.B_YM
  odd_excl : ∀ i, isOddRound i = true → ∀ p ∈ st.remOdd i, ∀ m, msgLe m i = p.2 →
    (p.1, m) ∈ st.B_XM
  even_excl : ∀ i, isEvenRound i = true → ∀ p ∈ st.remEven i, ∀ m, msgLe m i = p.2 →
    (p.1, m) ∈ st.B_YM
  drop_le : evProb v.law (W \ remEvent v W st) ≤ pruneBudget v W γ st

/-- Initial empty pruning state. -/
private def initPruneState : PruneState X Y r Msg where
  B_XM := ∅
  B_YM := ∅
  remM0 := ∅
  remXM := ∅
  remYM := ∅
  remOdd _ := ∅
  remEven _ := ∅

private theorem initPruneInv (v : ProtocolView Ω X Y r Msg) (W : Set Ω) (γ : ℝ) :
    PruneInv v W γ (initPruneState (X := X) (Y := Y) (r := r) (Msg := Msg)) := by
  refine ⟨by simp [initPruneState], by simp [initPruneState], by simp [initPruneState],
    by simp [initPruneState], by simp [initPruneState], ?_⟩
  have hdiff : W \ remEvent v W initPruneState = ∅ := by
    ext ω; simp [remEvent, initPruneState]
  rw [hdiff, evProb_empty]
  simp [pruneBudget, initPruneState]

/-- The budget of any pruning state is at most `γ * evProb v.law W` (`cl_prob_drop`). -/
private theorem pruneBudget_le [Finite X] [Finite Y] [∀ i, Finite (Msg i)]
    (v : ProtocolView Ω X Y r Msg) (W : Set Ω) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (st : PruneState X Y r Msg) :
    pruneBudget v W γ st ≤ γ * evProb v.law W := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : ∀ i, Fintype (Msg i) := fun i => Fintype.ofFinite (Msg i)
  have hr3 : (0 : ℝ) < (r : ℝ) + 3 := by positivity
  have h1 : (∑ m₀ ∈ st.remM0, evProb v.law W * probEq v.law (fun ω => v.mOf ω 0) m₀) ≤
      evProb v.law W := by
    calc
      ∑ m₀ ∈ st.remM0, evProb v.law W * probEq v.law (fun ω => v.mOf ω 0) m₀
        ≤ ∑ m₀ : Msg 0, evProb v.law W * probEq v.law (fun ω => v.mOf ω 0) m₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            mul_nonneg (evProb_nonneg ..) (probEq_nonneg ..)
      _ = evProb v.law W * ∑ m₀ : Msg 0, probEq v.law (fun ω => v.mOf ω 0) m₀ :=
          (Finset.mul_sum ..).symm
      _ = evProb v.law W := by rw [sum_probEq, mul_one]
  have h2 : (∑ xm ∈ st.remXM, evProb v.law W * probEq v.law (fun ω => (v.xOf ω, v.mOf ω)) xm) ≤
      evProb v.law W := by
    calc
      ∑ xm ∈ st.remXM, evProb v.law W * probEq v.law (fun ω => (v.xOf ω, v.mOf ω)) xm
        ≤ ∑ xm : X × Transcript r Msg,
            evProb v.law W * probEq v.law (fun ω => (v.xOf ω, v.mOf ω)) xm :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            mul_nonneg (evProb_nonneg ..) (probEq_nonneg ..)
      _ = evProb v.law W * ∑ xm, probEq v.law (fun ω => (v.xOf ω, v.mOf ω)) xm :=
          (Finset.mul_sum ..).symm
      _ = evProb v.law W := by rw [sum_probEq, mul_one]
  have h3 : (∑ ym ∈ st.remYM, evProb v.law W * probEq v.law (fun ω => (v.yOf ω, v.mOf ω)) ym) ≤
      evProb v.law W := by
    calc
      ∑ ym ∈ st.remYM, evProb v.law W * probEq v.law (fun ω => (v.yOf ω, v.mOf ω)) ym
        ≤ ∑ ym : Y × Transcript r Msg,
            evProb v.law W * probEq v.law (fun ω => (v.yOf ω, v.mOf ω)) ym :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            mul_nonneg (evProb_nonneg ..) (probEq_nonneg ..)
      _ = evProb v.law W * ∑ ym, probEq v.law (fun ω => (v.yOf ω, v.mOf ω)) ym :=
          (Finset.mul_sum ..).symm
      _ = evProb v.law W := by rw [sum_probEq, mul_one]
  have h4 : ∀ i : Fin (r + 1),
      (∑ p ∈ st.remOdd i,
        probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
          (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) *
        condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
          (p.2 ⟨i, le_rfl⟩) (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩)) ≤ evProb v.law W := by
    intro i
    calc
      _ ≤ ∑ p : X × (∀ j : {k : Fin (r + 1) // k ≤ i}, Msg j.1),
            probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
              (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) *
            condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
              (p.2 ⟨i, le_rfl⟩) (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            mul_nonneg (probEqOn_nonneg ..) (condProbEq_nonneg ..)
      _ = ∑ q : (X × (∀ j : {k : Fin (r + 1) // k < i}, Msg j.1)) × Msg i,
            probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) q.1 *
            condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
              q.2 q.1 := by
          let e := ((Equiv.refl X).prodCongr (msgLeSplitEquiv (Msg := Msg) i)).trans
            (Equiv.prodAssoc X _ (Msg i)).symm
          exact Fintype.sum_equiv e _ _ fun _ => rfl
      _ = ∑ q₁ : X × (∀ j : {k : Fin (r + 1) // k < i}, Msg j.1),
            probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) q₁ *
            ∑ mi : Msg i, condProbEq v.law (fun ω => v.mOf ω i)
              (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) mi q₁ := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ => by dsimp only; exact (Finset.mul_sum ..).symm
      _ ≤ ∑ q₁ : X × (∀ j : {k : Fin (r + 1) // k < i}, Msg j.1),
            probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) q₁ :=
          Finset.sum_le_sum fun q₁ _ =>
            mul_le_of_le_one_right (probEqOn_nonneg ..) (sum_condProbEq_le_one v.law _ _ q₁)
      _ = evProb v.law W := sum_probEqOn v.law W _
  have h5 : ∀ i : Fin (r + 1),
      (∑ p ∈ st.remEven i,
        probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
          (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) *
        condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
          (p.2 ⟨i, le_rfl⟩) (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩)) ≤ evProb v.law W := by
    intro i
    calc
      _ ≤ ∑ p : Y × (∀ j : {k : Fin (r + 1) // k ≤ i}, Msg j.1),
            probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
              (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) *
            condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
              (p.2 ⟨i, le_rfl⟩) (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            mul_nonneg (probEqOn_nonneg ..) (condProbEq_nonneg ..)
      _ = ∑ q : (Y × (∀ j : {k : Fin (r + 1) // k < i}, Msg j.1)) × Msg i,
            probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) q.1 *
            condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
              q.2 q.1 := by
          let e := ((Equiv.refl Y).prodCongr (msgLeSplitEquiv (Msg := Msg) i)).trans
            (Equiv.prodAssoc Y _ (Msg i)).symm
          exact Fintype.sum_equiv e _ _ fun _ => rfl
      _ = ∑ q₁ : Y × (∀ j : {k : Fin (r + 1) // k < i}, Msg j.1),
            probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) q₁ *
            ∑ mi : Msg i, condProbEq v.law (fun ω => v.mOf ω i)
              (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) mi q₁ := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ => by dsimp only; exact (Finset.mul_sum ..).symm
      _ ≤ ∑ q₁ : Y × (∀ j : {k : Fin (r + 1) // k < i}, Msg j.1),
            probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) q₁ :=
          Finset.sum_le_sum fun q₁ _ =>
            mul_le_of_le_one_right (probEqOn_nonneg ..) (sum_condProbEq_le_one v.law _ _ q₁)
      _ = evProb v.law W := sum_probEqOn v.law W _
  have hodd_sum : (∑ i : Fin (r + 1), if isOddRound i then
        ∑ p ∈ st.remOdd i,
          probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
            (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) *
          condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
            (p.2 ⟨i, le_rfl⟩) (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩)
        else 0) ≤ (∑ i : Fin (r + 1), if isOddRound i then (1 : ℝ) else 0) * evProb v.law W := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · simpa using h4 i
    · simp
  have heven_sum : (∑ i : Fin (r + 1), if isEvenRound i then
        ∑ p ∈ st.remEven i,
          probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
            (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) *
          condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
            (p.2 ⟨i, le_rfl⟩) (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩)
        else 0) ≤ (∑ i : Fin (r + 1), if isEvenRound i then (1 : ℝ) else 0) * evProb v.law W := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · simpa using h5 i
    · simp
  have hsum_all :
      (∑ m₀ ∈ st.remM0, evProb v.law W * probEq v.law (fun ω => v.mOf ω 0) m₀) +
      (∑ xm ∈ st.remXM, evProb v.law W * probEq v.law (fun ω => (v.xOf ω, v.mOf ω)) xm) +
      (∑ ym ∈ st.remYM, evProb v.law W * probEq v.law (fun ω => (v.yOf ω, v.mOf ω)) ym) +
      (∑ i : Fin (r + 1), if isOddRound i then
        ∑ p ∈ st.remOdd i,
          probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
            (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) *
          condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
            (p.2 ⟨i, le_rfl⟩) (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩)
        else 0) +
      (∑ i : Fin (r + 1), if isEvenRound i then
        ∑ p ∈ st.remEven i,
          probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
            (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) *
          condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
            (p.2 ⟨i, le_rfl⟩) (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩)
        else 0) ≤ ((r : ℝ) + 3) * evProb v.law W := by
    have hr := card_pos_rounds r
    have h45 :
        (∑ i : Fin (r + 1), if isOddRound i then
          ∑ p ∈ st.remOdd i,
            probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
              (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) *
            condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
              (p.2 ⟨i, le_rfl⟩) (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩)
          else 0) +
        (∑ i : Fin (r + 1), if isEvenRound i then
          ∑ p ∈ st.remEven i,
            probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
              (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩) *
            condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
              (p.2 ⟨i, le_rfl⟩) (p.1, fun j => p.2 ⟨j.1, le_of_lt j.2⟩)
          else 0) ≤ (r : ℝ) * evProb v.law W := by
      rw [← hr, add_mul]; linarith [hodd_sum, heven_sum]
    linarith [h1, h2, h3, h45]
  unfold pruneBudget
  calc
    (γ / ((r : ℝ) + 3)) * _ ≤ (γ / ((r : ℝ) + 3)) * (((r : ℝ) + 3) * evProb v.law W) :=
      mul_le_mul_of_nonneg_left hsum_all (div_nonneg hγ0 hr3.le)
    _ = γ * evProb v.law W := by field_simp [hr3.ne']

/-- Stopping predicate: none of the 5 pruning conditions holds on `remEvent v W st`. -/
private def IsPruned (v : ProtocolView Ω X Y r Msg) (W : Set Ω) (γ : ℝ)
    (st : PruneState X Y r Msg) : Prop :=
  let G := remEvent v W st
  (∀ m₀ : Msg 0, 0 < probEqOn v.law G (fun ω => v.mOf ω 0) m₀ / evProb v.law G →
    (γ / ((r : ℝ) + 3)) * probEq v.law (fun ω => v.mOf ω 0) m₀ ≤
      probEqOn v.law G (fun ω => v.mOf ω 0) m₀ / evProb v.law G) ∧
  (∀ xm : X × Transcript r Msg,
    0 < probEqOn v.law G (fun ω => (v.xOf ω, v.mOf ω)) xm / evProb v.law G →
    (γ / ((r : ℝ) + 3)) * probEq v.law (fun ω => (v.xOf ω, v.mOf ω)) xm ≤
      probEqOn v.law G (fun ω => (v.xOf ω, v.mOf ω)) xm / evProb v.law G) ∧
  (∀ ym : Y × Transcript r Msg,
    0 < probEqOn v.law G (fun ω => (v.yOf ω, v.mOf ω)) ym / evProb v.law G →
    (γ / ((r : ℝ) + 3)) * probEq v.law (fun ω => (v.yOf ω, v.mOf ω)) ym ≤
      probEqOn v.law G (fun ω => (v.yOf ω, v.mOf ω)) ym / evProb v.law G) ∧
  (∀ (i : Fin (r + 1)), isOddRound i = true →
    ∀ (x : X) (mle : ∀ j : {k : Fin (r + 1) // k ≤ i}, Msg j.1),
      0 < condProbEqOn v.law G (fun ω => v.mOf ω i) (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
          (mle ⟨i, le_rfl⟩) (x, fun j => mle ⟨j.1, le_of_lt j.2⟩) →
      (γ / ((r : ℝ) + 3)) *
          condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
            (mle ⟨i, le_rfl⟩) (x, fun j => mle ⟨j.1, le_of_lt j.2⟩) ≤
        condProbEqOn v.law G (fun ω => v.mOf ω i) (fun ω => (v.xOf ω, msgLt (v.mOf ω) i))
          (mle ⟨i, le_rfl⟩) (x, fun j => mle ⟨j.1, le_of_lt j.2⟩)) ∧
  (∀ (i : Fin (r + 1)), isEvenRound i = true →
    ∀ (y : Y) (mle : ∀ j : {k : Fin (r + 1) // k ≤ i}, Msg j.1),
      0 < condProbEqOn v.law G (fun ω => v.mOf ω i) (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
          (mle ⟨i, le_rfl⟩) (y, fun j => mle ⟨j.1, le_of_lt j.2⟩) →
      (γ / ((r : ℝ) + 3)) *
          condProbEq v.law (fun ω => v.mOf ω i) (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
            (mle ⟨i, le_rfl⟩) (y, fun j => mle ⟨j.1, le_of_lt j.2⟩) ≤
        condProbEqOn v.law G (fun ω => v.mOf ω i) (fun ω => (v.yOf ω, msgLt (v.mOf ω) i))
          (mle ⟨i, le_rfl⟩) (y, fun j => mle ⟨j.1, le_of_lt j.2⟩))

/-- Cardinality of `remEvent` decreases strictly whenever a nonempty subset of `remEvent` is
excised. -/
private theorem card_remEvent_lt
    {A B : Set Ω} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hsub : B ⊆ A) {ω₀ : Ω} (hωA : ω₀ ∈ A) (hωB : ω₀ ∉ B) :
    (Finset.univ.filter (· ∈ B)).card < (Finset.univ.filter (· ∈ A)).card :=
  Finset.card_lt_card ⟨fun _ h => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp h).2⟩,
    fun h => hωB (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωA⟩))).2⟩

private theorem probEqOn_step_of_div_lt {α : Type*} (p : PMF Ω) {W G : Set Ω}
    (hGsubW : G ⊆ W) (φ : Ω → α) (a : α) {C : ℝ}
    (hpos : 0 < probEqOn p G φ a / evProb p G) (hlt : probEqOn p G φ a / evProb p G < C) :
    0 < probEqOn p G φ a ∧ probEqOn p G φ a ≤ C * evProb p W := by
  have hpp : 0 < probEqOn p G φ a := by
    by_contra hle
    have h0 : probEqOn p G φ a = 0 := le_antisymm (not_lt.mp hle) (probEqOn_nonneg ..)
    simp [h0] at hpos
  have hGpos : 0 < evProb p G := lt_of_lt_of_le hpp (probEqOn_le_evProb ..)
  refine ⟨hpp, ?_⟩
  calc
    probEqOn p G φ a = evProb p G * (probEqOn p G φ a / evProb p G) :=
      (mul_div_cancel₀ _ hGpos.ne').symm
    _ ≤ evProb p W * C := mul_le_mul (evProb_mono p hGsubW) hlt.le hpos.le (evProb_nonneg ..)
    _ = C * evProb p W := mul_comm _ _

/-- Existence of a terminal pruned state satisfying `PruneInv` and `IsPruned`, proved by strong
induction on `(Finset.univ.filter (· ∈ remEvent v W st)).card`. -/
private theorem exists_pruned_state (v : ProtocolView Ω X Y r Msg) (W : Set Ω) (γ : ℝ) :
    ∃ st : PruneState X Y r Msg, PruneInv v W γ st ∧ IsPruned v W γ st := by
  classical
  suffices h : ∀ (n : ℕ) (st : PruneState X Y r Msg),
      (Finset.univ.filter (· ∈ remEvent v W st)).card ≤ n →
      PruneInv v W γ st →
      ∃ st', PruneInv v W γ st' ∧ IsPruned v W γ st' from
    h (Fintype.card Ω) initPruneState (Finset.card_le_univ _) (initPruneInv v W γ)
  intro n
  induction n with
  | zero =>
    intro st hcard hinv
    have hempty : remEvent v W st = ∅ := by
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hω
      have hpos : 0 < (Finset.univ.filter (· ∈ remEvent v W st)).card :=
        Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩⟩
      omega
    refine ⟨st, hinv, ?_, ?_, ?_, ?_, ?_⟩
    · intro m₀ hpos; simp [hempty, evProb_empty] at hpos
    · intro xm hpos; simp [hempty, evProb_empty] at hpos
    · intro ym hpos; simp [hempty, evProb_empty] at hpos
    · intro i _ x mle hpos
      rw [condProbEqOn_eq_div, probEqOn_eq_evProb] at hpos
      simp [hempty, evProb_empty] at hpos
    · intro i _ y mle hpos
      rw [condProbEqOn_eq_div, probEqOn_eq_evProb] at hpos
      simp [hempty, evProb_empty] at hpos
  | succ n ih =>
    intro st hcard hinv
    by_cases hdone : IsPruned v W γ st
    · exact ⟨st, hinv, hdone⟩
    · simp only [IsPruned, not_and_or, not_forall, not_le] at hdone
      have hGsubW : remEvent v W st ⊆ W := Set.inter_subset_left
      -- Case 1: step 5-7 (`m₀`)
      rcases hdone with ⟨m₀, hpos, hlt⟩ | hrest
      · obtain ⟨hprob_pos, hstep0⟩ := probEqOn_step_of_div_lt v.law hGsubW _ m₀ hpos hlt
        obtain ⟨ω₀, ⟨hω₀G, hω₀m⟩, _⟩ :=
          (evProb_pos_iff v.law _).mp (by rwa [← probEqOn_eq_evProb])
        have hnotmem : m₀ ∉ st.remM0 := fun hm =>
          hω₀G.2.1 (hinv.m0_excl m₀ hm (v.xOf ω₀) (v.mOf ω₀) hω₀m)
        let st' : PruneState X Y r Msg :=
          { st with B_XM := st.B_XM ∪ {xm | xm.2 0 = m₀}, remM0 := insert m₀ st.remM0 }
        have hlt_card := card_remEvent_lt (A := remEvent v W st) (B := remEvent v W st')
          (fun ω h => ⟨h.1, fun hb => h.2.1 (Or.inl hb), h.2.2⟩) hω₀G
          (fun h => h.2.1 (Or.inr hω₀m))
        have hdiff_eq : W \ remEvent v W st' =
            (W \ remEvent v W st) ∪ {ω | ω ∈ remEvent v W st ∧ v.mOf ω 0 = m₀} := by
          ext ω; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, remEvent,
            Set.mem_inter_iff, st']; tauto
        have hdisj : Disjoint (W \ remEvent v W st)
            {ω | ω ∈ remEvent v W st ∧ v.mOf ω 0 = m₀} := by
          rw [Set.disjoint_left]; rintro ω ⟨-, hnot⟩ ⟨hG, -⟩; exact hnot hG
        have hinv' : PruneInv v W γ st' := by
          refine ⟨fun m' hm' x m hm0 =>
              (Finset.mem_insert.mp hm').elim (fun he => Or.inr (he ▸ hm0))
                (fun ho => Or.inl (hinv.m0_excl m' ho x m hm0)),
            fun xm hxm => Or.inl (hinv.xm_excl xm hxm), hinv.ym_excl,
            fun i hi p hp m hm => Or.inl (hinv.odd_excl i hi p hp m hm), hinv.even_excl, ?_⟩
          rw [hdiff_eq, evProb_union_of_disjoint v.law hdisj, ← probEqOn_eq_evProb]
          have hbud : pruneBudget v W γ st' = pruneBudget v W γ st +
              (γ / ((r : ℝ) + 3)) * (evProb v.law W * probEq v.law (fun ω => v.mOf ω 0) m₀) := by
            unfold pruneBudget; dsimp only [st']; rw [Finset.sum_insert hnotmem]; ring
          rw [hbud]; linarith [hinv.drop_le, hstep0]
        exact ih st' (Nat.le_of_lt_succ (lt_of_lt_of_le hlt_card hcard)) hinv'
      -- Case 2: step 8-10 (`x, m`)
      rcases hrest with ⟨xm, hpos, hlt⟩ | hrest
      · obtain ⟨hprob_pos, hstep0⟩ := probEqOn_step_of_div_lt v.law hGsubW _ xm hpos hlt
        obtain ⟨ω₀, ⟨hω₀G, hω₀xm⟩, _⟩ :=
          (evProb_pos_iff v.law _).mp (by rwa [← probEqOn_eq_evProb])
        have hnotmem : xm ∉ st.remXM := fun hm => hω₀G.2.1 (hω₀xm ▸ hinv.xm_excl xm hm)
        let st' : PruneState X Y r Msg :=
          { st with B_XM := st.B_XM ∪ {xm}, remXM := insert xm st.remXM }
        have hlt_card := card_remEvent_lt (A := remEvent v W st) (B := remEvent v W st')
          (fun ω h => ⟨h.1, fun hb => h.2.1 (Or.inl hb), h.2.2⟩) hω₀G
          (fun h => h.2.1 (Or.inr hω₀xm))
        have hdiff_eq : W \ remEvent v W st' =
            (W \ remEvent v W st) ∪ {ω | ω ∈ remEvent v W st ∧ (v.xOf ω, v.mOf ω) = xm} := by
          ext ω; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, remEvent,
            Set.mem_inter_iff, Set.mem_singleton_iff, st']; tauto
        have hdisj : Disjoint (W \ remEvent v W st)
            {ω | ω ∈ remEvent v W st ∧ (v.xOf ω, v.mOf ω) = xm} := by
          rw [Set.disjoint_left]; rintro ω ⟨-, hnot⟩ ⟨hG, -⟩; exact hnot hG
        have hinv' : PruneInv v W γ st' := by
          refine ⟨fun m₀ hm₀ x m hm => Or.inl (hinv.m0_excl m₀ hm₀ x m hm),
            fun xm' hxm' => (Finset.mem_insert.mp hxm').elim (fun he => Or.inr he)
              (fun ho => Or.inl (hinv.xm_excl xm' ho)), hinv.ym_excl,
            fun i hi p hp m hm => Or.inl (hinv.odd_excl i hi p hp m hm), hinv.even_excl, ?_⟩
          rw [hdiff_eq, evProb_union_of_disjoint v.law hdisj, ← probEqOn_eq_evProb]
          have hbud : pruneBudget v W γ st' = pruneBudget v W γ st + (γ / ((r : ℝ) + 3)) *
              (evProb v.law W * probEq v.law (fun ω => (v.xOf ω, v.mOf ω)) xm) := by
            unfold pruneBudget; dsimp only [st']; rw [Finset.sum_insert hnotmem]; ring
          rw [hbud]; linarith [hinv.drop_le, hstep0]
        exact ih st' (Nat.le_of_lt_succ (lt_of_lt_of_le hlt_card hcard)) hinv'
      -- Case 3: step 11-13 (`y, m`)
      rcases hrest with ⟨ym, hpos, hlt⟩ | hrest
      · obtain ⟨hprob_pos, hstep0⟩ := probEqOn_step_of_div_lt v.law hGsubW _ ym hpos hlt
        obtain ⟨ω₀, ⟨hω₀G, hω₀ym⟩, _⟩ :=
          (evProb_pos_iff v.law _).mp (by rwa [← probEqOn_eq_evProb])
        have hnotmem : ym ∉ st.remYM := fun hm => hω₀G.2.2 (hω₀ym ▸ hinv.ym_excl ym hm)
        let st' : PruneState X Y r Msg :=
          { st with B_YM := st.B_YM ∪ {ym}, remYM := insert ym st.remYM }
        have hlt_card := card_remEvent_lt (A := remEvent v W st) (B := remEvent v W st')
          (fun ω h => ⟨h.1, h.2.1, fun hb => h.2.2 (Or.inl hb)⟩) hω₀G
          (fun h => h.2.2 (Or.inr hω₀ym))
        have hdiff_eq : W \ remEvent v W st' =
            (W \ remEvent v W st) ∪ {ω | ω ∈ remEvent v W st ∧ (v.yOf ω, v.mOf ω) = ym} := by
          ext ω; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, remEvent,
            Set.mem_inter_iff, Set.mem_singleton_iff, st']; tauto
        have hdisj : Disjoint (W \ remEvent v W st)
            {ω | ω ∈ remEvent v W st ∧ (v.yOf ω, v.mOf ω) = ym} := by
          rw [Set.disjoint_left]; rintro ω ⟨-, hnot⟩ ⟨hG, -⟩; exact hnot hG
        have hinv' : PruneInv v W γ st' := by
          refine ⟨hinv.m0_excl, hinv.xm_excl,
            fun ym' hym' => (Finset.mem_insert.mp hym').elim (fun he => Or.inr he)
              (fun ho => Or.inl (hinv.ym_excl ym' ho)),
            hinv.odd_excl, fun i hi p hp m hm => Or.inl (hinv.even_excl i hi p hp m hm), ?_⟩
          rw [hdiff_eq, evProb_union_of_disjoint v.law hdisj, ← probEqOn_eq_evProb]
          have hbud : pruneBudget v W γ st' = pruneBudget v W γ st + (γ / ((r : ℝ) + 3)) *
              (evProb v.law W * probEq v.law (fun ω => (v.yOf ω, v.mOf ω)) ym) := by
            unfold pruneBudget; dsimp only [st']; rw [Finset.sum_insert hnotmem]; ring
          rw [hbud]; linarith [hinv.drop_le, hstep0]
        exact ih st' (Nat.le_of_lt_succ (lt_of_lt_of_le hlt_card hcard)) hinv'
      -- Case 4: step 14-16 (odd `i`, `(x, m_{≤i})`)
      rcases hrest with ⟨i, hi, x, mle, hpos, hlt⟩ | ⟨i, hi, y, mle, hpos, hlt⟩
      · let mlt : ∀ j : {k : Fin (r + 1) // k < i}, Msg j.1 := fun j => mle ⟨j.1, le_of_lt j.2⟩
        let mi : Msg i := mle ⟨i, le_rfl⟩
        have hjoint_eq : probEqOn v.law (remEvent v W st)
            (fun ω => (v.mOf ω i, (v.xOf ω, msgLt (v.mOf ω) i))) (mi, (x, mlt)) =
            probEqOn v.law (remEvent v W st) (fun ω => (v.xOf ω, msgLe (v.mOf ω) i)) (x, mle) := by
          refine probEqOn_congr v.law fun ω => ?_
          simp only [Prod.mk.injEq, and_congr_right_iff]
          intro _
          constructor
          · rintro ⟨hmi, hx, hmlt⟩
            refine ⟨hx, funext fun j => ?_⟩
            by_cases hltj : j.1 < i
            · exact congrFun hmlt ⟨j.1, hltj⟩
            · have heq : j.1 = i := le_antisymm j.2 (not_lt.mp hltj)
              cases j with | mk k hk => dsimp only at heq; subst heq; exact hmi
          · rintro ⟨hx, hmle⟩
            exact ⟨congrFun hmle ⟨i, le_rfl⟩, hx, funext fun j => congrFun hmle ⟨j.1, le_of_lt j.2⟩⟩
        have hprob_pos : 0 < probEqOn v.law (remEvent v W st)
            (fun ω => (v.xOf ω, msgLe (v.mOf ω) i)) (x, mle) := by
          rw [← hjoint_eq]
          rw [condProbEqOn_eq_div] at hpos
          by_contra hle
          have h0 : probEqOn v.law (remEvent v W st)
              (fun ω => (v.mOf ω i, (v.xOf ω, msgLt (v.mOf ω) i))) (mi, (x, mlt)) = 0 :=
            le_antisymm (not_lt.mp hle) (probEqOn_nonneg ..)
          change 0 < probEqOn v.law (remEvent v W st)
            (fun ω => (v.mOf ω i, (v.xOf ω, msgLt (v.mOf ω) i))) (mi, (x, mlt)) / _ at hpos
          rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
        obtain ⟨ω₀, ⟨hω₀G, hω₀xm⟩, _⟩ :=
          (evProb_pos_iff v.law _).mp (by rwa [← probEqOn_eq_evProb])
        simp only [Prod.mk.injEq] at hω₀xm
        have hnotmem : (x, mle) ∉ st.remOdd i := fun hm =>
          hω₀G.2.1 (hω₀xm.1 ▸ hinv.odd_excl i hi (x, mle) hm (v.mOf ω₀) hω₀xm.2)
        let st' : PruneState X Y r Msg :=
          { st with
            B_XM := st.B_XM ∪ {xm | xm.1 = x ∧ msgLe xm.2 i = mle}
            remOdd := Function.update st.remOdd i (insert (x, mle) (st.remOdd i)) }
        have hsub : remEvent v W st' ⊆ remEvent v W st := fun ω h =>
          ⟨h.1, fun hb => h.2.1 (Or.inl hb), h.2.2⟩
        have hlt_card : (Finset.univ.filter (· ∈ remEvent v W st')).card <
            (Finset.univ.filter (· ∈ remEvent v W st)).card :=
          card_remEvent_lt hsub hω₀G (fun h => h.2.1 (Or.inr hω₀xm))
        have hdiff_eq : W \ remEvent v W st' =
            (W \ remEvent v W st) ∪
              {ω | ω ∈ remEvent v W st ∧ (v.xOf ω, msgLe (v.mOf ω) i) = (x, mle)} := by
          ext ω; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, remEvent,
            Set.mem_inter_iff, Prod.mk.injEq, st']; tauto
        have hdisj : Disjoint (W \ remEvent v W st)
            {ω | ω ∈ remEvent v W st ∧ (v.xOf ω, msgLe (v.mOf ω) i) = (x, mle)} := by
          rw [Set.disjoint_left]; rintro ω ⟨-, hnot⟩ ⟨hG, -⟩; exact hnot hG
        have hpre_le : probEqOn v.law (remEvent v W st)
            (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) (x, mlt) ≤
            probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) (x, mlt) := by
          rw [probEqOn_eq_evProb, probEqOn_eq_evProb]
          exact evProb_mono v.law fun ω ⟨hG, heq⟩ => ⟨hGsubW hG, heq⟩
        have hstep_le : probEqOn v.law (remEvent v W st)
            (fun ω => (v.xOf ω, msgLe (v.mOf ω) i)) (x, mle) ≤
            (γ / ((r : ℝ) + 3)) *
              (probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) (x, mlt) *
               condProbEq v.law (fun ω => v.mOf ω i)
                 (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) mi (x, mlt)) := by
          calc
            probEqOn v.law (remEvent v W st) (fun ω => (v.xOf ω, msgLe (v.mOf ω) i)) (x, mle)
              = probEqOn v.law (remEvent v W st)
                  (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) (x, mlt) *
                condProbEqOn v.law (remEvent v W st) (fun ω => v.mOf ω i)
                  (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) mi (x, mlt) := by
                  rw [probEqOn_mul_condProbEqOn, hjoint_eq]
            _ ≤ probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) (x, mlt) *
                ((γ / ((r : ℝ) + 3)) *
                  condProbEq v.law (fun ω => v.mOf ω i)
                    (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) mi (x, mlt)) :=
                mul_le_mul hpre_le hlt.le hpos.le (probEqOn_nonneg ..)
            _ = (γ / ((r : ℝ) + 3)) *
                  (probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) (x, mlt) *
                   condProbEq v.law (fun ω => v.mOf ω i)
                     (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) mi (x, mlt)) := by ring
        have hinv' : PruneInv v W γ st' := by
          refine ⟨fun m₀ hm₀ x' m hm => Or.inl (hinv.m0_excl m₀ hm₀ x' m hm),
            fun xm hxm => Or.inl (hinv.xm_excl xm hxm),
            hinv.ym_excl,
            fun j hj p hp m hm => ?_,
            hinv.even_excl, ?_⟩
          · dsimp only [st'] at hp
            by_cases hji : j = i
            · subst hji
              simp only [Function.update_self] at hp
              rcases Finset.mem_insert.mp hp with rfl | hold
              · exact Or.inr ⟨rfl, hm⟩
              · exact Or.inl (hinv.odd_excl j hj p hold m hm)
            · simp only [Function.update_of_ne hji] at hp
              exact Or.inl (hinv.odd_excl j hj p hp m hm)
          · rw [hdiff_eq, evProb_union_of_disjoint v.law hdisj, ← probEqOn_eq_evProb]
            have hbud : pruneBudget v W γ st' = pruneBudget v W γ st +
                (γ / ((r : ℝ) + 3)) *
                  (probEqOn v.law W (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) (x, mlt) *
                   condProbEq v.law (fun ω => v.mOf ω i)
                     (fun ω => (v.xOf ω, msgLt (v.mOf ω) i)) mi (x, mlt)) := by
              unfold pruneBudget; dsimp only [st']
              rw [sum_ite_update_insert (fun j => isOddRound j = true) st.remOdd _ i hi (x, mle)
                hnotmem]
              ring
            rw [hbud]; linarith [hinv.drop_le, hstep_le]
        exact ih st' (Nat.le_of_lt_succ (lt_of_lt_of_le hlt_card hcard)) hinv'
      -- Case 5: step 17-19 (even `i`, `(y, m_{≤i})`)
      · let mlt : ∀ j : {k : Fin (r + 1) // k < i}, Msg j.1 := fun j => mle ⟨j.1, le_of_lt j.2⟩
        let mi : Msg i := mle ⟨i, le_rfl⟩
        have hjoint_eq : probEqOn v.law (remEvent v W st)
            (fun ω => (v.mOf ω i, (v.yOf ω, msgLt (v.mOf ω) i))) (mi, (y, mlt)) =
            probEqOn v.law (remEvent v W st) (fun ω => (v.yOf ω, msgLe (v.mOf ω) i)) (y, mle) := by
          refine probEqOn_congr v.law fun ω => ?_
          simp only [Prod.mk.injEq, and_congr_right_iff]
          intro _
          constructor
          · rintro ⟨hmi, hy, hmlt⟩
            refine ⟨hy, funext fun j => ?_⟩
            by_cases hltj : j.1 < i
            · exact congrFun hmlt ⟨j.1, hltj⟩
            · have heq : j.1 = i := le_antisymm j.2 (not_lt.mp hltj)
              cases j with | mk k hk => dsimp only at heq; subst heq; exact hmi
          · rintro ⟨hy, hmle⟩
            exact ⟨congrFun hmle ⟨i, le_rfl⟩, hy, funext fun j => congrFun hmle ⟨j.1, le_of_lt j.2⟩⟩
        have hprob_pos : 0 < probEqOn v.law (remEvent v W st)
            (fun ω => (v.yOf ω, msgLe (v.mOf ω) i)) (y, mle) := by
          rw [← hjoint_eq]
          rw [condProbEqOn_eq_div] at hpos
          by_contra hle
          have h0 : probEqOn v.law (remEvent v W st)
              (fun ω => (v.mOf ω i, (v.yOf ω, msgLt (v.mOf ω) i))) (mi, (y, mlt)) = 0 :=
            le_antisymm (not_lt.mp hle) (probEqOn_nonneg ..)
          change 0 < probEqOn v.law (remEvent v W st)
            (fun ω => (v.mOf ω i, (v.yOf ω, msgLt (v.mOf ω) i))) (mi, (y, mlt)) / _ at hpos
          rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
        obtain ⟨ω₀, ⟨hω₀G, hω₀ym⟩, _⟩ :=
          (evProb_pos_iff v.law _).mp (by rwa [← probEqOn_eq_evProb])
        simp only [Prod.mk.injEq] at hω₀ym
        have hnotmem : (y, mle) ∉ st.remEven i := fun hm =>
          hω₀G.2.2 (hω₀ym.1 ▸ hinv.even_excl i hi (y, mle) hm (v.mOf ω₀) hω₀ym.2)
        let st' : PruneState X Y r Msg :=
          { st with
            B_YM := st.B_YM ∪ {ym | ym.1 = y ∧ msgLe ym.2 i = mle}
            remEven := Function.update st.remEven i (insert (y, mle) (st.remEven i)) }
        have hsub : remEvent v W st' ⊆ remEvent v W st := fun ω h =>
          ⟨h.1, h.2.1, fun hb => h.2.2 (Or.inl hb)⟩
        have hlt_card : (Finset.univ.filter (· ∈ remEvent v W st')).card <
            (Finset.univ.filter (· ∈ remEvent v W st)).card :=
          card_remEvent_lt hsub hω₀G (fun h => h.2.2 (Or.inr hω₀ym))
        have hdiff_eq : W \ remEvent v W st' =
            (W \ remEvent v W st) ∪
              {ω | ω ∈ remEvent v W st ∧ (v.yOf ω, msgLe (v.mOf ω) i) = (y, mle)} := by
          ext ω; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, remEvent,
            Set.mem_inter_iff, Prod.mk.injEq, st']; tauto
        have hdisj : Disjoint (W \ remEvent v W st)
            {ω | ω ∈ remEvent v W st ∧ (v.yOf ω, msgLe (v.mOf ω) i) = (y, mle)} := by
          rw [Set.disjoint_left]; rintro ω ⟨-, hnot⟩ ⟨hG, -⟩; exact hnot hG
        have hpre_le : probEqOn v.law (remEvent v W st)
            (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) (y, mlt) ≤
            probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) (y, mlt) := by
          rw [probEqOn_eq_evProb, probEqOn_eq_evProb]
          exact evProb_mono v.law fun ω ⟨hG, heq⟩ => ⟨hGsubW hG, heq⟩
        have hstep_le : probEqOn v.law (remEvent v W st)
            (fun ω => (v.yOf ω, msgLe (v.mOf ω) i)) (y, mle) ≤
            (γ / ((r : ℝ) + 3)) *
              (probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) (y, mlt) *
               condProbEq v.law (fun ω => v.mOf ω i)
                 (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) mi (y, mlt)) := by
          calc
            probEqOn v.law (remEvent v W st) (fun ω => (v.yOf ω, msgLe (v.mOf ω) i)) (y, mle)
              = probEqOn v.law (remEvent v W st)
                  (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) (y, mlt) *
                condProbEqOn v.law (remEvent v W st) (fun ω => v.mOf ω i)
                  (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) mi (y, mlt) := by
                  rw [probEqOn_mul_condProbEqOn, hjoint_eq]
            _ ≤ probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) (y, mlt) *
                ((γ / ((r : ℝ) + 3)) *
                  condProbEq v.law (fun ω => v.mOf ω i)
                    (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) mi (y, mlt)) :=
                mul_le_mul hpre_le hlt.le hpos.le (probEqOn_nonneg ..)
            _ = (γ / ((r : ℝ) + 3)) *
                  (probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) (y, mlt) *
                   condProbEq v.law (fun ω => v.mOf ω i)
                     (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) mi (y, mlt)) := by ring
        have hinv' : PruneInv v W γ st' := by
          refine ⟨hinv.m0_excl, hinv.xm_excl,
            fun ym hym => Or.inl (hinv.ym_excl ym hym),
            hinv.odd_excl,
            fun j hj p hp m hm => ?_, ?_⟩
          · dsimp only [st'] at hp
            by_cases hji : j = i
            · subst hji
              simp only [Function.update_self] at hp
              rcases Finset.mem_insert.mp hp with rfl | hold
              · exact Or.inr ⟨rfl, hm⟩
              · exact Or.inl (hinv.even_excl j hj p hold m hm)
            · simp only [Function.update_of_ne hji] at hp
              exact Or.inl (hinv.even_excl j hj p hp m hm)
          · rw [hdiff_eq, evProb_union_of_disjoint v.law hdisj, ← probEqOn_eq_evProb]
            have hbud : pruneBudget v W γ st' = pruneBudget v W γ st +
                (γ / ((r : ℝ) + 3)) *
                  (probEqOn v.law W (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) (y, mlt) *
                   condProbEq v.law (fun ω => v.mOf ω i)
                     (fun ω => (v.yOf ω, msgLt (v.mOf ω) i)) mi (y, mlt)) := by
              unfold pruneBudget; dsimp only [st']
              rw [sum_ite_update_insert (fun j => isEvenRound j = true) st.remEven _ i hi (y, mle)
                hnotmem]
              ring
            rw [hbud]; linarith [hinv.drop_le, hstep_le]
        exact ih st' (Nat.le_of_lt_succ (lt_of_lt_of_le hlt_card hcard)) hinv'

end PruningProcess

/-! ### Main Event-Resolution Lemma (`lem_resolve_event`) -/

section MainResolve

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
variable {r : ℕ} {Msg : Fin (r + 1) → Type*} [∀ i, Fintype (Msg i)]

/-- Packaging the partition `(G, B_0, B_1)` of `W` and `(E_0, E_1)` of `Y × M` returned by
Lemma `lem_resolve_event` (`high_cost.tex:118-140`, `proof_resolve.tex:1-154`). -/
structure ResolveResult (v : ProtocolView Ω X Y r Msg) (W : Set Ω) (ν : PMF (X × Y))
    (h : X → Y → Bool) (γ : ℝ) where
  /-- Good surviving sub-event `G ⊆ W`. -/
  G : Set Ω
  /-- First bad sub-event `B_0 ⊆ W`. -/
  B₀ : Set Ω
  /-- Second bad sub-event `B_1 ⊆ W`. -/
  B₁ : Set Ω
  /-- Partition of `Y × M` indexed by `Bool` (`E false = E_0`, `E true = E_1`). -/
  E : Bool → Set (Y × Transcript r Msg)
  /-- `G`, `B_0`, `B_1` partition `W`. -/
  union_eq : G ∪ B₀ ∪ B₁ = W
  /-- `G` and `B_0` are disjoint. -/
  disj_G_B₀ : Disjoint G B₀
  /-- `G` and `B_1` are disjoint. -/
  disj_G_B₁ : Disjoint G B₁
  /-- `B_0` and `B_1` are disjoint. -/
  disj_B₀_B₁ : Disjoint B₀ B₁
  /-- `E false` and `E true` cover `Y × M`. -/
  E_union : E false ∪ E true = Set.univ
  /-- `E false` and `E true` are disjoint. -/
  E_disj : Disjoint (E false) (E true)
  /-- Item 1: `G` has the form `W ∩ S` for some `S ∈ S_rec(v)`. -/
  G_rect : ∃ S, IsRectEvent v S ∧ G = W ∩ S
  /-- Item 1: `B_0` has the form `W ∩ S` for some `S ∈ S_rec(v)`. -/
  B₀_rect : ∃ S, IsRectEvent v S ∧ B₀ = W ∩ S
  /-- Item 1: `B_1` has the form `W ∩ S` for some `S ∈ S_rec(v)`. -/
  B₁_rect : ∃ S, IsRectEvent v S ∧ B₁ = W ∩ S
  /-- Item 2 (`cl_prob_drop`): `Pr[B_0 ∪ B_1 | W] ≤ γ`. -/
  bad_prob_le : evProbCond v.law (B₀ ∪ B₁) W ≤ γ
  /-- Survival lower bound `Pr[G] ≥ (1 - γ) * Pr[W]`. -/
  G_prob_ge : (1 - γ) * evProb v.law W ≤ evProb v.law G
  /-- Nonempty support witness for `G` (enabling `v.filterView G hG_supp`). -/
  G_supp : ∃ ω ∈ G, ω ∈ v.law.support
  /-- Item 3 ($\theta$-cost, multiplicative form): for `b : Bool` and `G_b := G ∩ E_b` with
  positive probability, `θ(ρ_G | G_b) ≤ ((r+3)/γ)^{r+1} * θ(ρ | W) / ((1-γ) * Pr[G_b])`. -/
  theta_le : ∀ b : Bool,
    let Gb := G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ E b}
    0 < evProb v.law Gb →
      thetaCostView (v.filterView G G_supp) ν Gb ≤
        (((r : ℝ) + 3) / γ) ^ (r + 1) * thetaCostView v ν W / ((1 - γ) * evProb v.law Gb)
  /-- Item 3 ($\chi^2_A$-cost, multiplicative form). -/
  chiA_le : ∀ b : Bool,
    let Gb := G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ E b}
    0 < evProb v.law Gb →
      chiSqCostAView (v.filterView G G_supp) ν Gb ≤
        (((r : ℝ) + 3) / γ) * chiSqCostAView v ν W / ((1 - γ) * evProb v.law Gb)
  /-- Item 3 ($\chi^2_B$-cost, multiplicative form). -/
  chiB_le : ∀ b : Bool,
    let Gb := G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ E b}
    0 < evProb v.law Gb →
      chiSqCostBView (v.filterView G G_supp) ν Gb ≤
        (((r : ℝ) + 3) / γ) * chiSqCostBView v ν W / ((1 - γ) * evProb v.law Gb)
  /-- Item 4: on `G_b`, whenever `Pr[Y = y, M = m | G_b] > 0`,
  `Pr[h(X, Y) = b | Y, M, G_b] ≥ 1/2`. -/
  majority_ge : ∀ (b : Bool) (y : Y) (m : Transcript r Msg),
    let Gb := G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ E b}
    0 < probEqOn v.law Gb (fun ω => (v.yOf ω, v.mOf ω)) (y, m) →
      1 / 2 ≤ condProbEqOn v.law Gb (fun ω => h (v.xOf ω) (v.yOf ω))
        (fun ω => (v.yOf ω, v.mOf ω)) b (y, m)

private theorem logb_le_of_mul_div_le {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 < d) (hle : a ≤ c * b / d) :
    Real.logb 2 a ≤ Real.logb 2 b + Real.logb 2 c + Real.logb 2 (1 / d) := by
  have hbpos : 0 < b := by
    by_contra hnot
    have h0 : b = 0 := le_antisymm (not_lt.mp hnot) hb
    rw [h0, mul_zero, zero_div] at hle; linarith
  calc
    Real.logb 2 a ≤ Real.logb 2 (c * b / d) := Real.logb_le_logb_of_le (by norm_num) ha hle
    _ = Real.logb 2 (b * (c * (1 / d))) := by congr 1; ring
    _ = Real.logb 2 b + Real.logb 2 c + Real.logb 2 (1 / d) := by
        rw [Real.logb_mul hbpos.ne' (by positivity), Real.logb_mul hc.ne' (by positivity)]; ring

/-- Base-2 logarithmic form of Item 3 ($\theta$-cost) in `lem_resolve_event`
(`high_cost.tex:127`). -/
theorem ResolveResult.log_theta_le {v : ProtocolView Ω X Y r Msg} {W : Set Ω} {ν : PMF (X × Y)}
    {h : X → Y → Bool} {γ : ℝ} (res : ResolveResult v W ν h γ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (b : Bool) (hGb : 0 < evProb v.law (res.G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ res.E b}))
    (htpos : 0 < thetaCostView (v.filterView res.G res.G_supp) ν
      (res.G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ res.E b})) :
    Real.logb 2 (thetaCostView (v.filterView res.G res.G_supp) ν
      (res.G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ res.E b})) ≤
      Real.logb 2 (thetaCostView v ν W) + ((r : ℝ) + 1) * Real.logb 2 (((r : ℝ) + 3) / γ) +
        Real.logb 2
          (1 / ((1 - γ) * evProb v.law (res.G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ res.E b}))) := by
  have hWnn : 0 ≤ thetaCostView v ν W := by
    rw [thetaCostView_eq]; exact expectCond_nonneg v.law W fun _ _ => thetaCostAt_nonneg ..
  have h1 := logb_le_of_mul_div_le htpos hWnn (by positivity) (mul_pos (by linarith) hGb)
    (res.theta_le b hGb)
  rwa [Real.logb_pow, Nat.cast_add, Nat.cast_one] at h1

/-- Base-2 logarithmic form of Item 3 ($\chi^2_A$-cost) in `lem_resolve_event`
(`high_cost.tex:128`). -/
theorem ResolveResult.log_chiA_le {v : ProtocolView Ω X Y r Msg} {W : Set Ω} {ν : PMF (X × Y)}
    {h : X → Y → Bool} {γ : ℝ} (res : ResolveResult v W ν h γ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (b : Bool) (hGb : 0 < evProb v.law (res.G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ res.E b}))
    (hcpos : 0 < chiSqCostAView (v.filterView res.G res.G_supp) ν
      (res.G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ res.E b})) :
    Real.logb 2 (chiSqCostAView (v.filterView res.G res.G_supp) ν
      (res.G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ res.E b})) ≤
      Real.logb 2 (chiSqCostAView v ν W) + Real.logb 2 (((r : ℝ) + 3) / γ) +
        Real.logb 2
          (1 / ((1 - γ) * evProb v.law (res.G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ res.E b}))) := by
  have hWnn : 0 ≤ chiSqCostAView v ν W := by
    rw [chiSqCostAView_eq]; exact expectCond_nonneg v.law W fun _ _ => chiSqCostAAt_nonneg ..
  exact logb_le_of_mul_div_le hcpos hWnn (by positivity) (mul_pos (by linarith) hGb)
    (res.chiA_le b hGb)

/-- Base-2 logarithmic form of Item 3 ($\chi^2_B$-cost) in `lem_resolve_event`
(`high_cost.tex:129`). -/
theorem ResolveResult.log_chiB_le {v : ProtocolView Ω X Y r Msg} {W : Set Ω} {ν : PMF (X × Y)}
    {h : X → Y → Bool} {γ : ℝ} (res : ResolveResult v W ν h γ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (b : Bool) (hGb : 0 < evProb v.law (res.G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ res.E b}))
    (hcpos : 0 < chiSqCostBView (v.filterView res.G res.G_supp) ν
      (res.G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ res.E b})) :
    Real.logb 2 (chiSqCostBView (v.filterView res.G res.G_supp) ν
      (res.G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ res.E b})) ≤
      Real.logb 2 (chiSqCostBView v ν W) + Real.logb 2 (((r : ℝ) + 3) / γ) +
        Real.logb 2
          (1 / ((1 - γ) * evProb v.law (res.G ∩ {ω | (v.yOf ω, v.mOf ω) ∈ res.E b}))) := by
  have hWnn : 0 ≤ chiSqCostBView v ν W := by
    rw [chiSqCostBView_eq]; exact expectCond_nonneg v.law W fun _ _ => chiSqCostBAt_nonneg ..
  exact logb_le_of_mul_div_le hcpos hWnn (by positivity) (mul_pos (by linarith) hGb)
    (res.chiB_le b hGb)

/-- Lemma `lem_resolve_event` (`high_cost.tex:118-140`, `proof_resolve.tex:1-154`): for any
generalized protocol view `v`, positive-probability event `W`, input distribution `ν`, Boolean
function `h`, and `γ ∈ (0, 1/2)`, there exists a `ResolveResult` satisfying Items 1–4. -/
theorem lem_resolve_event (v : ProtocolView Ω X Y r Msg) (W : Set Ω) (hW : 0 < evProb v.law W)
    (ν : PMF (X × Y)) (h : X → Y → Bool) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    Nonempty (ResolveResult v W ν h γ) := by
  classical
  obtain ⟨st, hinv, hpruned⟩ := exists_pruned_state v W γ
  rcases hpruned with ⟨hm0_ok, hxm_ok, hym_ok, hodd_ok, heven_ok⟩
  let G : Set Ω := remEvent v W st
  let B₀ : Set Ω := W ∩ {ω | (v.xOf ω, v.mOf ω) ∈ st.B_XM}
  let B₁ : Set Ω := W ∩ {ω | (v.xOf ω, v.mOf ω) ∉ st.B_XM ∧ (v.yOf ω, v.mOf ω) ∈ st.B_YM}
  have hBunion : B₀ ∪ B₁ = W \ G := by
    ext ω; simp only [B₀, B₁, G, remEvent, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_ofPred_eq]; tauto
  have hdrop : evProb v.law (B₀ ∪ B₁) ≤ γ * evProb v.law W := by
    rw [hBunion]
    exact hinv.drop_le.trans (pruneBudget_le v W hγ0.le st)
  have hGsubW : G ⊆ W := Set.inter_subset_left
  have hGunion : G ∪ (B₀ ∪ B₁) = W := by
    rw [hBunion]; exact Set.union_sdiff_cancel hGsubW
  have hGdisj : Disjoint G (B₀ ∪ B₁) := by
    rw [hBunion]; exact disjoint_sdiff_self_right
  have hGprob_ge : (1 - γ) * evProb v.law W ≤ evProb v.law G := by
    have hadd := evProb_union_of_disjoint v.law hGdisj
    rw [hGunion] at hadd
    linarith
  have hGpos : 0 < evProb v.law G :=
    lt_of_lt_of_le (mul_pos (by linarith) hW) hGprob_ge
  have hGsupp : ∃ ω ∈ G, ω ∈ v.law.support := (evProb_pos_iff v.law G).mp hGpos
  let vG := v.filterView G hGsupp
  let E : Bool → Set (Y × Transcript r Msg) := fun b =>
    if b then
      {ym | 0 < probEqOn v.law G (fun ω => (v.yOf ω, v.mOf ω)) ym ∧
        1 / 2 < condProbEqOn v.law G (fun ω => h (v.xOf ω) (v.yOf ω))
          (fun ω => (v.yOf ω, v.mOf ω)) true ym}
    else
      {ym | probEqOn v.law G (fun ω => (v.yOf ω, v.mOf ω)) ym = 0 ∨
        1 / 2 ≤ condProbEqOn v.law G (fun ω => h (v.xOf ω) (v.yOf ω))
          (fun ω => (v.yOf ω, v.mOf ω)) false ym}
  have hE_union : E false ∪ E true = Set.univ := by
    ext ym
    simp only [E, Bool.false_eq_true, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]
    by_cases h0 : probEqOn v.law G (fun ω => (v.yOf ω, v.mOf ω)) ym = 0
    · exact Or.inl (Or.inl h0)
    · have hp : 0 < probEqOn v.law G (fun ω => (v.yOf ω, v.mOf ω)) ym :=
        lt_of_le_of_ne (probEqOn_nonneg ..) (Ne.symm h0)
      have hsum : condProbEqOn v.law G (fun ω => h (v.xOf ω) (v.yOf ω))
            (fun ω => (v.yOf ω, v.mOf ω)) false ym +
          condProbEqOn v.law G (fun ω => h (v.xOf ω) (v.yOf ω))
            (fun ω => (v.yOf ω, v.mOf ω)) true ym = 1 := by
        simpa [Fintype.sum_bool, add_comm] using
          sum_condProbEqOn v.law G (fun ω => h (v.xOf ω) (v.yOf ω))
            (fun ω => (v.yOf ω, v.mOf ω)) hp
      by_cases hgt : 1 / 2 < condProbEqOn v.law G (fun ω => h (v.xOf ω) (v.yOf ω))
          (fun ω => (v.yOf ω, v.mOf ω)) true ym
      · exact Or.inr ⟨hp, hgt⟩
      · exact Or.inl (Or.inr (by linarith))
  have hE_disj : Disjoint (E false) (E true) := by
    rw [Set.disjoint_left]
    intro ym hf ht
    simp only [E, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hf ht
    rcases hf with h0 | hge
    · linarith [ht.1]
    · have hsum : condProbEqOn v.law G (fun ω => h (v.xOf ω) (v.yOf ω))
            (fun ω => (v.yOf ω, v.mOf ω)) false ym +
          condProbEqOn v.law G (fun ω => h (v.xOf ω) (v.yOf ω))
            (fun ω => (v.yOf ω, v.mOf ω)) true ym = 1 := by
        simpa [Fintype.sum_bool, add_comm] using
          sum_condProbEqOn v.law G (fun ω => h (v.xOf ω) (v.yOf ω))
            (fun ω => (v.yOf ω, v.mOf ω)) ht.1
      linarith [ht.2]
  have hCpos : 0 < ((r : ℝ) + 3) / γ := by positivity
  have hinvC : (γ / ((r : ℝ) + 3))⁻¹ = ((r : ℝ) + 3) / γ := inv_div _ _
  -- Pointwise bounds on `vG.toGenProtocol` over `G ∩ v.law.support`.
  have hG_supp_mem : ∀ {ω}, ω ∈ G → ω ∈ v.law.support → ω ∈ vG.law.support := by
    intro ω hωG hωsupp
    rw [PMF.mem_support_iff]
    intro h0
    have hpos' : 0 < (vG.law ω).toReal := by
      dsimp only [vG, ProtocolView.filterView]
      rw [Cslib.Probability.PMF.filter_apply_toReal, ite_eq_left hωG, ← evProb_eq_toOuterMeasure]
      exact div_pos (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hωsupp)
        (PMF.apply_ne_top _ _)) hGpos
    simp [h0] at hpos'
  have hmass_le : ∀ x y m,
      (vG.toGenProtocol (x, y, m)).toReal ≤
        (v.toGenProtocol (x, y, m)).toReal / evProb v.law G := by
    intro x y m
    rw [← probEq_id vG.toGenProtocol, ← probEq_id v.toGenProtocol,
      ProtocolView.toGenProtocol_eq_map, ProtocolView.toGenProtocol_eq_map, probEq_map, probEq_map]
    dsimp only [vG, ProtocolView.filterView]
    rw [probEq_filter, probEqOn_eq_evProb, probEq_eq_evProb]
    exact div_le_div_of_nonneg_right
      (evProb_mono v.law fun ω ⟨_, h1⟩ => h1) hGpos.le
  have htheta_pt : ∀ ω ∈ G, ω ∈ v.law.support →
      thetaCostAt vG.toGenProtocol ν (v.xOf ω) (v.yOf ω) (v.mOf ω) ≤
        (((r : ℝ) + 3) / γ) ^ (r + 1) / evProb v.law G *
          thetaCostAt v.toGenProtocol ν (v.xOf ω) (v.yOf ω) (v.mOf ω) := by
    intro ω hωG hωsupp
    let x := v.xOf ω
    let y := v.yOf ω
    let m := v.mOf ω
    rw [thetaCostAt_eq, thetaCostAt_eq]
    by_cases hμ0 : (ν (x, y)).toReal = 0
    · have hsw0 : standardizeWeight vG.toGenProtocol ν x y m = 0 := by
        rw [standardizeWeight_eq, hμ0, mul_zero, zero_mul]
      rw [hsw0, div_zero]
      exact mul_nonneg (by positivity)
        (div_nonneg ENNReal.toReal_nonneg (standardizeWeight_nonneg ..))
    · have hμpos : 0 < (ν (x, y)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
      have hωG_supp : ω ∈ vG.law.support := hG_supp_mem hωG hωsupp
      have hm0_ge : (γ / ((r : ℝ) + 3)) * probEq v.toGenProtocol (fun p => p.2.2 0) (m 0) ≤
          probEq vG.toGenProtocol (fun p => p.2.2 0) (m 0) := by
        rw [ProtocolView.toGenProtocol_eq_map, ProtocolView.toGenProtocol_eq_map,
          probEq_map, probEq_map]
        dsimp only [vG, ProtocolView.filterView]
        rw [probEq_filter]
        refine hm0_ok (m 0) ?_
        rw [← probEq_filter v.law G hGsupp]
        exact probEq_pos_of_mem_support hωG_supp (fun z => v.mOf z 0)
      have hprod_ge : (γ / ((r : ℝ) + 3)) ^ r *
          (∏ i : Fin (r + 1),
            if isOddRound i then
              condProbEq v.toGenProtocol (fun p => p.2.2 i) (fun p => (p.1, msgLt p.2.2 i))
                (m i) (x, msgLt m i)
            else if isEvenRound i then
              condProbEq v.toGenProtocol (fun p => p.2.2 i) (fun p => (p.2.1, msgLt p.2.2 i))
                (m i) (y, msgLt m i)
            else 1) ≤
          ∏ i : Fin (r + 1),
            if isOddRound i then
              condProbEq vG.toGenProtocol (fun p => p.2.2 i) (fun p => (p.1, msgLt p.2.2 i))
                (m i) (x, msgLt m i)
            else if isEvenRound i then
              condProbEq vG.toGenProtocol (fun p => p.2.2 i) (fun p => (p.2.1, msgLt p.2.2 i))
                (m i) (y, msgLt m i)
            else 1 := by
        have hfac_ge : ∀ i : Fin (r + 1),
            ((if isOddRound i ∨ isEvenRound i then γ / ((r : ℝ) + 3) else 1) *
              (if isOddRound i then
                condProbEq v.toGenProtocol (fun p => p.2.2 i) (fun p => (p.1, msgLt p.2.2 i))
                  (m i) (x, msgLt m i)
              else if isEvenRound i then
                condProbEq v.toGenProtocol (fun p => p.2.2 i) (fun p => (p.2.1, msgLt p.2.2 i))
                  (m i) (y, msgLt m i)
              else 1)) ≤
            (if isOddRound i then
              condProbEq vG.toGenProtocol (fun p => p.2.2 i) (fun p => (p.1, msgLt p.2.2 i))
                (m i) (x, msgLt m i)
            else if isEvenRound i then
              condProbEq vG.toGenProtocol (fun p => p.2.2 i) (fun p => (p.2.1, msgLt p.2.2 i))
                (m i) (y, msgLt m i)
            else 1) := by
          intro i
          by_cases hodd : isOddRound i
          · simp only [hodd, true_or, ↓reduceIte]
            rw [ProtocolView.toGenProtocol_eq_map, ProtocolView.toGenProtocol_eq_map,
              condProbEq_map, condProbEq_map]
            dsimp only [vG, ProtocolView.filterView]
            rw [condProbEq_filter]
            refine hodd_ok i hodd x (msgLe m i) ?_
            rw [← condProbEq_filter v.law G hGsupp]
            exact condProbEq_pos_of_mem_support hωG_supp (fun z => v.mOf z i)
              (fun z => (v.xOf z, msgLt (v.mOf z) i))
          · by_cases heven : isEvenRound i
            · simp only [hodd, heven, Bool.false_eq_true, false_or, ↓reduceIte]
              rw [ProtocolView.toGenProtocol_eq_map, ProtocolView.toGenProtocol_eq_map,
                condProbEq_map, condProbEq_map]
              dsimp only [vG, ProtocolView.filterView]
              rw [condProbEq_filter]
              refine heven_ok i heven y (msgLe m i) ?_
              rw [← condProbEq_filter v.law G hGsupp]
              exact condProbEq_pos_of_mem_support hωG_supp (fun z => v.mOf z i)
                (fun z => (v.yOf z, msgLt (v.mOf z) i))
            · simp [hodd, heven]
        have hpow_eq : (∏ i : Fin (r + 1),
            if isOddRound i ∨ isEvenRound i then γ / ((r : ℝ) + 3) else 1) =
            (γ / ((r : ℝ) + 3)) ^ r := by
          rw [Fin.prod_univ_succ]
          have h0 : isOddRound (0 : Fin (r + 1)) = false ∧
              isEvenRound (0 : Fin (r + 1)) = false := by
            simp [isOddRound_eq_decide, isEvenRound_eq_decide]
          rw [h0.1, h0.2]
          simp only [Bool.false_eq_true, or_self, ↓reduceIte, one_mul]
          have hall : ∀ j : Fin r,
              isOddRound j.succ = true ∨ isEvenRound j.succ = true := fun j => by
            simp only [isOddRound_eq_decide, isEvenRound_eq_decide, decide_eq_true_eq,
              Fin.val_succ]
            omega
          have hite : ∀ j : Fin r,
              (if isOddRound j.succ = true ∨ isEvenRound j.succ = true then
                γ / ((r : ℝ) + 3) else 1) = γ / ((r : ℝ) + 3) := fun j => ite_eq_left (hall j)
          simp_rw [hite]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← hpow_eq, ← Finset.prod_mul_distrib]
        refine prod_le_prod_nonneg _ _ _ (fun i _ => ?_) (fun i _ => hfac_ge i)
        exact mul_nonneg (by split_ifs <;> positivity) (by split_ifs <;> simp [condProbEq_nonneg])
      have hsw_v_pos : 0 < standardizeWeight v.toGenProtocol ν x y m := by
        rw [standardizeWeight_eq]
        have hsupp_gen : (x, y, m) ∈ v.toGenProtocol.support := by
          rw [ProtocolView.toGenProtocol_eq_map, PMF.mem_support_map_iff]
          exact ⟨ω, hωsupp, rfl⟩
        refine mul_pos (mul_pos (probEq_pos_of_mem_support hsupp_gen (fun p => p.2.2 0)) hμpos)
          (Finset.prod_pos fun i _ => ?_)
        split_ifs
        · exact condProbEq_pos_of_mem_support hsupp_gen (fun p => p.2.2 i)
            (fun p => (p.1, msgLt p.2.2 i))
        · exact condProbEq_pos_of_mem_support hsupp_gen (fun p => p.2.2 i)
            (fun p => (p.2.1, msgLt p.2.2 i))
        · exact zero_lt_one
      have hsw_ge : (γ / ((r : ℝ) + 3)) ^ (r + 1) * standardizeWeight v.toGenProtocol ν x y m ≤
          standardizeWeight vG.toGenProtocol ν x y m := by
        rw [standardizeWeight_eq, standardizeWeight_eq, pow_succ]
        have hstep := mul_le_mul (mul_le_mul_of_nonneg_right hm0_ge hμpos.le) hprod_ge
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by
            split_ifs <;> simp [condProbEq_nonneg]))
          (mul_nonneg (probEq_nonneg ..) hμpos.le)
        linarith
      calc
        (vG.toGenProtocol (x, y, m)).toReal / standardizeWeight vG.toGenProtocol ν x y m
          ≤ ((v.toGenProtocol (x, y, m)).toReal / evProb v.law G) /
              ((γ / ((r : ℝ) + 3)) ^ (r + 1) * standardizeWeight v.toGenProtocol ν x y m) :=
            div_le_div₀ (div_nonneg ENNReal.toReal_nonneg hGpos.le) (hmass_le x y m)
              (mul_pos (by positivity) hsw_v_pos) hsw_ge
        _ = (((r : ℝ) + 3) / γ) ^ (r + 1) / evProb v.law G *
              ((v.toGenProtocol (x, y, m)).toReal / standardizeWeight v.toGenProtocol ν x y m) := by
            rw [← hinvC, inv_pow]; field_simp [hGpos.ne', hsw_v_pos.ne']
  have hchiA_pt : ∀ ω ∈ G, ω ∈ v.law.support →
      chiSqCostAAt vG.toGenProtocol ν (v.xOf ω) (v.yOf ω) (v.mOf ω) ≤
        (((r : ℝ) + 3) / γ) / evProb v.law G *
          chiSqCostAAt v.toGenProtocol ν (v.xOf ω) (v.yOf ω) (v.mOf ω) := by
    intro ω hωG hωsupp
    let x := v.xOf ω
    let y := v.yOf ω
    let m := v.mOf ω
    change chiSqCostAAt vG.toGenProtocol ν x y m ≤
      (((r : ℝ) + 3) / γ) / evProb v.law G * chiSqCostAAt v.toGenProtocol ν x y m
    rw [chiSqCostAAt_eq, chiSqCostAAt_eq]
    by_cases hν0 : condProbEq ν Prod.fst Prod.snd x y = 0
    · rw [hν0, div_zero, div_zero, mul_zero]
    · have hνpos : 0 < condProbEq ν Prod.fst Prod.snd x y :=
        lt_of_le_of_ne (condProbEq_nonneg ..) (Ne.symm hν0)
      have hωG_supp : ω ∈ vG.law.support := hG_supp_mem hωG hωsupp
      have hden_ge : (γ / ((r : ℝ) + 3)) *
          probEq v.toGenProtocol (fun p => (p.2.1, p.2.2)) (y, m) ≤
          probEq vG.toGenProtocol (fun p => (p.2.1, p.2.2)) (y, m) := by
        rw [ProtocolView.toGenProtocol_eq_map, ProtocolView.toGenProtocol_eq_map,
          probEq_map, probEq_map]
        dsimp only [vG, ProtocolView.filterView]
        rw [probEq_filter]
        refine hym_ok (y, m) ?_
        rw [← probEq_filter v.law G hGsupp]
        exact probEq_pos_of_mem_support hωG_supp (fun z => (v.yOf z, v.mOf z))
      have hsupp_gen : (x, y, m) ∈ v.toGenProtocol.support := by
        rw [ProtocolView.toGenProtocol_eq_map, PMF.mem_support_map_iff]
        exact ⟨ω, hωsupp, rfl⟩
      have hden_pos : 0 < probEq v.toGenProtocol (fun p => (p.2.1, p.2.2)) (y, m) :=
        probEq_pos_of_mem_support hsupp_gen (fun p => (p.2.1, p.2.2))
      have hnum_vG : probEq vG.toGenProtocol (fun p => (p.1, (p.2.1, p.2.2))) (x, (y, m)) =
          (vG.toGenProtocol (x, y, m)).toReal := by
        rw [← probEq_id vG.toGenProtocol]
        exact probEq_congr vG.toGenProtocol fun ⟨a, b, c⟩ => by simp
      have hnum_v : probEq v.toGenProtocol (fun p => (p.1, (p.2.1, p.2.2))) (x, (y, m)) =
          (v.toGenProtocol (x, y, m)).toReal := by
        rw [← probEq_id v.toGenProtocol]
        exact probEq_congr v.toGenProtocol fun ⟨a, b, c⟩ => by simp
      rw [condProbEq_eq_div (p := vG.toGenProtocol), condProbEq_eq_div (p := v.toGenProtocol),
        hnum_vG, hnum_v, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hνpos.le
      calc
        (vG.toGenProtocol (x, y, m)).toReal /
            probEq vG.toGenProtocol (fun p => (p.2.1, p.2.2)) (y, m)
          ≤ ((v.toGenProtocol (x, y, m)).toReal / evProb v.law G) /
              ((γ / ((r : ℝ) + 3)) * probEq v.toGenProtocol (fun p => (p.2.1, p.2.2)) (y, m)) :=
            div_le_div₀ (div_nonneg ENNReal.toReal_nonneg hGpos.le) (hmass_le x y m)
              (mul_pos (by positivity) hden_pos) hden_ge
        _ = (((r : ℝ) + 3) / γ) / evProb v.law G *
              ((v.toGenProtocol (x, y, m)).toReal /
                probEq v.toGenProtocol (fun p => (p.2.1, p.2.2)) (y, m)) := by
            rw [← hinvC]; field_simp [hGpos.ne', hden_pos.ne']
  have hchiB_pt : ∀ ω ∈ G, ω ∈ v.law.support →
      chiSqCostBAt vG.toGenProtocol ν (v.xOf ω) (v.yOf ω) (v.mOf ω) ≤
        (((r : ℝ) + 3) / γ) / evProb v.law G *
          chiSqCostBAt v.toGenProtocol ν (v.xOf ω) (v.yOf ω) (v.mOf ω) := by
    intro ω hωG hωsupp
    let x := v.xOf ω
    let y := v.yOf ω
    let m := v.mOf ω
    change chiSqCostBAt vG.toGenProtocol ν x y m ≤
      (((r : ℝ) + 3) / γ) / evProb v.law G * chiSqCostBAt v.toGenProtocol ν x y m
    rw [chiSqCostBAt_eq, chiSqCostBAt_eq]
    by_cases hν0 : condProbEq ν Prod.snd Prod.fst y x = 0
    · rw [hν0, div_zero, div_zero, mul_zero]
    · have hνpos : 0 < condProbEq ν Prod.snd Prod.fst y x :=
        lt_of_le_of_ne (condProbEq_nonneg ..) (Ne.symm hν0)
      have hωG_supp : ω ∈ vG.law.support := hG_supp_mem hωG hωsupp
      have hden_ge : (γ / ((r : ℝ) + 3)) *
          probEq v.toGenProtocol (fun p => (p.1, p.2.2)) (x, m) ≤
          probEq vG.toGenProtocol (fun p => (p.1, p.2.2)) (x, m) := by
        rw [ProtocolView.toGenProtocol_eq_map, ProtocolView.toGenProtocol_eq_map,
          probEq_map, probEq_map]
        dsimp only [vG, ProtocolView.filterView]
        rw [probEq_filter]
        refine hxm_ok (x, m) ?_
        rw [← probEq_filter v.law G hGsupp]
        exact probEq_pos_of_mem_support hωG_supp (fun z => (v.xOf z, v.mOf z))
      have hsupp_gen : (x, y, m) ∈ v.toGenProtocol.support := by
        rw [ProtocolView.toGenProtocol_eq_map, PMF.mem_support_map_iff]
        exact ⟨ω, hωsupp, rfl⟩
      have hden_pos : 0 < probEq v.toGenProtocol (fun p => (p.1, p.2.2)) (x, m) :=
        probEq_pos_of_mem_support hsupp_gen (fun p => (p.1, p.2.2))
      have hnum_vG : probEq vG.toGenProtocol (fun p => (p.2.1, (p.1, p.2.2))) (y, (x, m)) =
          (vG.toGenProtocol (x, y, m)).toReal := by
        rw [← probEq_id vG.toGenProtocol]
        exact probEq_congr vG.toGenProtocol fun ⟨a, b, c⟩ => by simp [and_left_comm]
      have hnum_v : probEq v.toGenProtocol (fun p => (p.2.1, (p.1, p.2.2))) (y, (x, m)) =
          (v.toGenProtocol (x, y, m)).toReal := by
        rw [← probEq_id v.toGenProtocol]
        exact probEq_congr v.toGenProtocol fun ⟨a, b, c⟩ => by simp [and_left_comm]
      rw [condProbEq_eq_div (p := vG.toGenProtocol), condProbEq_eq_div (p := v.toGenProtocol),
        hnum_vG, hnum_v, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hνpos.le
      calc
        (vG.toGenProtocol (x, y, m)).toReal /
            probEq vG.toGenProtocol (fun p => (p.1, p.2.2)) (x, m)
          ≤ ((v.toGenProtocol (x, y, m)).toReal / evProb v.law G) /
              ((γ / ((r : ℝ) + 3)) * probEq v.toGenProtocol (fun p => (p.1, p.2.2)) (x, m)) :=
            div_le_div₀ (div_nonneg ENNReal.toReal_nonneg hGpos.le) (hmass_le x y m)
              (mul_pos (by positivity) hden_pos) hden_ge
        _ = (((r : ℝ) + 3) / γ) / evProb v.law G *
              ((v.toGenProtocol (x, y, m)).toReal /
                probEq v.toGenProtocol (fun p => (p.1, p.2.2)) (x, m)) := by
            rw [← hinvC]; field_simp [hGpos.ne', hden_pos.ne']
  have hcomb : ∀ {cW cG cGb K pGb : ℝ}, cGb ≤ K / evProb v.law G * cG →
      cG ≤ cW / (pGb / evProb v.law W) → 0 ≤ K → 0 ≤ cW → 0 < pGb →
      cGb ≤ K * cW / ((1 - γ) * pGb) := fun {cW cG cGb K pGb} h1 h2 hK hWnn hGb => by
    calc
      _ ≤ K / evProb v.law G * (cW / (pGb / evProb v.law W)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = K * cW / ((evProb v.law G / evProb v.law W) * pGb) := by
        field_simp [hGpos.ne', hW.ne', hGb.ne']
      _ ≤ K * cW / ((1 - γ) * pGb) :=
        div_le_div_of_nonneg_left (mul_nonneg hK hWnn) (mul_pos (by linarith) hGb)
          (mul_le_mul_of_nonneg_right ((le_div_iff₀ hW).mpr hGprob_ge) hGb.le)
  -- Assemble the `ResolveResult`.
  refine ⟨⟨G, B₀, B₁, E, ?_, ?_, ?_, ?_, hE_union, hE_disj, ?_, ?_, ?_, ?_, hGprob_ge, hGsupp,
    ?_, ?_, ?_, ?_⟩⟩
  · rw [Set.union_assoc, hGunion]
  · rw [Set.disjoint_left]; rintro ω hGω hB0; exact hGω.2.1 hB0.2
  · rw [Set.disjoint_left]; rintro ω hGω hB1; exact hGω.2.2 hB1.2.2
  · rw [Set.disjoint_left]; rintro ω hB0 hB1; exact hB1.2.1 hB0.2
  · exact ⟨{ω | (v.xOf ω, v.mOf ω) ∉ st.B_XM ∧ (v.yOf ω, v.mOf ω) ∉ st.B_YM},
      ⟨st.B_XMᶜ, st.B_YMᶜ, rfl⟩, rfl⟩
  · exact ⟨{ω | (v.xOf ω, v.mOf ω) ∈ st.B_XM},
      ⟨st.B_XM, Set.univ, by ext ω; simp⟩, rfl⟩
  · exact ⟨{ω | (v.xOf ω, v.mOf ω) ∉ st.B_XM ∧ (v.yOf ω, v.mOf ω) ∈ st.B_YM},
      ⟨st.B_XMᶜ, st.B_YM, rfl⟩, rfl⟩
  · rw [evProbCond_eq_div, Set.inter_eq_left.mpr (by rw [hBunion]; exact Set.sdiff_subset),
      div_le_iff₀ hW]
    exact hdrop
  · intro b Gb hGb
    have hsubG : Gb ⊆ G := Set.inter_subset_left
    have hsubW : Gb ⊆ W := hsubG.trans hGsubW
    refine hcomb (cG := thetaCostView v ν Gb) ?_ ?_ (by positivity) (by
      rw [thetaCostView_eq]; exact expectCond_nonneg v.law W fun _ _ => thetaCostAt_nonneg ..) hGb
    · rw [thetaCostView_eq, thetaCostView_eq]
      exact expectCond_filter_mul_le v.law hGsupp hsubG hGb
        fun ω hω hs => htheta_pt ω (hsubG hω) hs
    · have h := prop_thec_condition_increase v ν (W₁ := W) (W₂ := Gb)
        (by rwa [Set.inter_eq_right.mpr hsubW])
      rw [Set.inter_eq_right.mpr hsubW, evProbCond_eq_div, Set.inter_eq_left.mpr hsubW] at h
      exact h
  · intro b Gb hGb
    have hsubG : Gb ⊆ G := Set.inter_subset_left
    have hsubW : Gb ⊆ W := hsubG.trans hGsubW
    refine hcomb (cG := chiSqCostAView v ν Gb) ?_ ?_ (by positivity) (by
      rw [chiSqCostAView_eq]; exact expectCond_nonneg v.law W fun _ _ => chiSqCostAAt_nonneg ..) hGb
    · rw [chiSqCostAView_eq, chiSqCostAView_eq]
      exact expectCond_filter_mul_le v.law hGsupp hsubG hGb
        fun ω hω hs => hchiA_pt ω (hsubG hω) hs
    · have h := prop_chis_condition_increase_A v ν (W₁ := W) (W₂ := Gb)
        (by rwa [Set.inter_eq_right.mpr hsubW])
      rw [Set.inter_eq_right.mpr hsubW, evProbCond_eq_div, Set.inter_eq_left.mpr hsubW] at h
      exact h
  · intro b Gb hGb
    have hsubG : Gb ⊆ G := Set.inter_subset_left
    have hsubW : Gb ⊆ W := hsubG.trans hGsubW
    refine hcomb (cG := chiSqCostBView v ν Gb) ?_ ?_ (by positivity) (by
      rw [chiSqCostBView_eq]; exact expectCond_nonneg v.law W fun _ _ => chiSqCostBAt_nonneg ..) hGb
    · rw [chiSqCostBView_eq, chiSqCostBView_eq]
      exact expectCond_filter_mul_le v.law hGsupp hsubG hGb
        fun ω hω hs => hchiB_pt ω (hsubG hω) hs
    · have h := prop_chis_condition_increase_B v ν (W₁ := W) (W₂ := Gb)
        (by rwa [Set.inter_eq_right.mpr hsubW])
      rw [Set.inter_eq_right.mpr hsubW, evProbCond_eq_div, Set.inter_eq_left.mpr hsubW] at h
      exact h
  · intro b y m Gb hpos
    obtain ⟨ω₀, ⟨⟨hω₀G, hω₀E⟩, hω₀ym⟩, _⟩ :=
      (evProb_pos_iff v.law _).mp (by rwa [← probEqOn_eq_evProb])
    have hymE : (y, m) ∈ E b := hω₀ym ▸ hω₀E
    have heq_cond : condProbEqOn v.law Gb (fun ω => h (v.xOf ω) (v.yOf ω))
        (fun ω => (v.yOf ω, v.mOf ω)) b (y, m) =
        condProbEqOn v.law G (fun ω => h (v.xOf ω) (v.yOf ω))
          (fun ω => (v.yOf ω, v.mOf ω)) b (y, m) := by
      rw [condProbEqOn_eq_div, condProbEqOn_eq_div]
      congr 1
      · refine probEqOn_congr v.law fun ω => ?_
        simp only [Gb, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hG, _⟩, hh, hy, hm⟩ => ⟨hG, hh, hy, hm⟩,
          fun ⟨hG, hh, hy, hm⟩ => ⟨⟨hG, by rwa [hy, hm]⟩, hh, hy, hm⟩⟩
      · refine probEqOn_congr v.law fun ω => ?_
        simp only [Gb, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨hG, _⟩, heq⟩ => ⟨hG, heq⟩,
          fun ⟨hG, heq⟩ => ⟨⟨hG, heq.symm ▸ hymE⟩, heq⟩⟩
    rw [heq_cond]
    have hGpos_ym : 0 < probEqOn v.law G (fun ω => (v.yOf ω, v.mOf ω)) (y, m) := by
      rw [probEqOn_eq_evProb] at hpos ⊢
      exact lt_of_lt_of_le hpos (evProb_mono v.law fun ω ⟨⟨hG, _⟩, heq⟩ => ⟨hG, heq⟩)
    cases b
    · simp only [E, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hymE
      rcases hymE with h0 | hge
      · linarith
      · exact hge
    · simp only [E, ↓reduceIte, Set.mem_ofPred_eq] at hymE
      exact hymE.2.le

end MainResolve

end Papers.arxiv_2208_11152
