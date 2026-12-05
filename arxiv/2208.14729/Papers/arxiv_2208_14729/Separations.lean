module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto,
   "Non-Returning Finite Automata With Translucent Letters", arXiv:2208.14729,
   https://arxiv.org/abs/2208.14729, DOI: https://doi.org/10.4204/EPTCS.367.10. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14729.BlockSweep
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Proposition 14: `L_vee ∉ L(nrDFAwtl)`

This module formalizes **Proposition 14 (`Prop1GlobalDet`, `main.tex:820-917`)** and its
embedded Claim (`main.tex:831-832`): the rational trace language
`L_vee = { w ∈ {a, b}* | ∃ n ≥ 0, |w|_a = n ∧ (|w|_b = n ∨ |w|_b = 2n) }`
is not accepted by any deterministic non-returning finite automaton with translucent letters.
-/

public section

namespace Papers.arxiv_2208_14729

open NrNFAwtl

/-- The rational trace language
`L_vee = { w ∈ {a, b}* | ∃ n ≥ 0, |w|_a = n ∧ (|w|_b = n ∨ |w|_b = 2n) }` (`main.tex:816`). -/
def langVee : Language AB :=
  { w | ∃ n : ℕ, w.count .a = n ∧ (w.count .b = n ∨ w.count .b = 2 * n) }

/-- Membership characterization for `langVee`. -/
theorem mem_langVee_iff {w : List AB} :
    w ∈ langVee ↔ ∃ n : ℕ, w.count .a = n ∧ (w.count .b = n ∨ w.count .b = 2 * n) := Iff.rfl

private theorem mem_langVee_ab (r s : ℕ) :
    List.replicate r .a ++ List.replicate s .b ∈ langVee ↔ s = r ∨ s = 2 * r := by
  simp only [mem_langVee_iff, List.count_append, List.count_replicate,
    beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero, zero_add]
  constructor
  · rintro ⟨n, rfl, h⟩; exact h
  · intro h; exact ⟨r, rfl, h⟩

/-- Helper: in any `BlockCycles` + accepting sweep of `A` with `A.language = langVee` on
`a^n b^n` or `a^n b^{2n}`, every single sweep deletes at most `|Q|` copies of `a` and at most
`|Q|` copies of `b` (Claim inside Proposition 14, `main.tex:831-832`). -/
theorem prop1GlobalDet_claim {Q : Type*} [Fintype Q] {A : NrNFAwtl Q AB}
    (hlang : A.language = langVee)
    {n m_b r s r₁ s₁ : ℕ} {q₀ q_i q_j : Q}
    (hm_b : m_b = n ∨ m_b = 2 * n)
    (hq₀ : q₀ ∈ A.init)
    (hpre : ∃ k, BlockCycles A k q₀ [(.a, n), (.b, m_b)] q_i [(.a, r), (.b, s)])
    (hsw : BlocksRun A q_i [(.a, r), (.b, s)] q_j [(.a, r - r₁), (.b, s - s₁)])
    (hr₁ : r₁ ≤ r) (hs₁ : s₁ ≤ s)
    (hpost : (∃ S q_next, A.deltaEnd q_j = .cont S ∧ q_next ∈ S ∧
        A.Steps (.running [] q_next (evalBlocks [(.a, r - r₁), (.b, s - s₁)])) .accept) ∨
      A.deltaEnd q_j = .accept) :
    r₁ ≤ Fintype.card Q ∧ s₁ ≤ Fintype.card Q := by
  obtain ⟨k, hbc⟩ := hpre
  cases hsw with
  | cons hba hrest =>
    cases hrest with
    | cons hbb hnil =>
      cases hnil
      have hpost_steps : ∀ (r' s' : ℕ),
          BlocksRun A q_i [(.a, r'), (.b, s')] q_j [(.a, r - r₁), (.b, s - s₁)] →
          A.Steps (.running [] q_i (evalBlocks [(.a, r'), (.b, s')])) .accept := by
        intro r' s' hsw'
        rcases hpost with ⟨S, q_next, hEnd, hq_next, hacc⟩ | hEnd
        · exact (BlockCycle.toSteps (blockCycle_iff.mpr ⟨q_j, S, hsw', hEnd, hq_next⟩)).trans hacc
        · obtain ⟨x', u', hl, hu', _⟩ := blocksRun_to_sweepBuf hsw' [] [] (by simp)
          simp only [List.nil_append] at hl
          exact (letterSteps_to_steps hl).tail (.acceptEnd hu' hEnd)
      constructor
      · by_contra hgt
        push Not at hgt
        obtain ⟨t, ht_pos, _, hpump⟩ := hba.pump_of_gt_card (by omega)
        let μ := 2 * n + 1
        have hsw' : BlocksRun A q_i [(.a, r + μ * t), (.b, s)] q_j
            [(.a, r - r₁), (.b, s - s₁)] := .cons (hpump μ) (.cons hbb .nil)
        have hpos_r : 0 < r := by omega
        have hbc' : BlockCycles A k q₀ [(.a, n + μ * t), (.b, m_b)] q_i
            [(.a, r + μ * t), (.b, s)] := by
          simpa using hbc.add_at_pos 0 (μ * t) (by simp) (by simpa using hpos_r)
        have hmem : evalBlocks [(.a, n + μ * t), (.b, m_b)] ∈ langVee := by
          rw [← hlang, NrNFAwtl.mem_language_iff, NrNFAwtl.accepts_iff]
          exact ⟨q₀, hq₀, hbc'.toSteps.trans (hpost_steps _ _ hsw')⟩
        simp only [evalBlocks_cons, evalBlocks_nil, List.append_nil] at hmem
        have hv := (mem_langVee_ab (n + μ * t) m_b).mp hmem
        have hμt : 2 * n + 1 ≤ μ * t := by
          have : μ * 1 ≤ μ * t := Nat.mul_le_mul_left μ ht_pos
          rw [mul_one] at this; exact this
        omega
      · by_contra hgt
        push Not at hgt
        obtain ⟨t, ht_pos, _, hpump⟩ := hbb.pump_of_gt_card (by omega)
        let μ := 2 * n + 1
        have hsw' : BlocksRun A q_i [(.a, r), (.b, s + μ * t)] q_j
            [(.a, r - r₁), (.b, s - s₁)] := .cons hba (.cons (hpump μ) .nil)
        have hpos_s : 0 < s := by omega
        have hbc' : BlockCycles A k q₀ [(.a, n), (.b, m_b + μ * t)] q_i
            [(.a, r), (.b, s + μ * t)] := by
          simpa using hbc.add_at_pos 1 (μ * t) (by simp) (by simpa using hpos_s)
        have hmem : evalBlocks [(.a, n), (.b, m_b + μ * t)] ∈ langVee := by
          rw [← hlang, NrNFAwtl.mem_language_iff, NrNFAwtl.accepts_iff]
          exact ⟨q₀, hq₀, hbc'.toSteps.trans (hpost_steps _ _ hsw')⟩
        simp only [evalBlocks_cons, evalBlocks_nil, List.append_nil] at hmem
        have hv := (mem_langVee_ab n (m_b + μ * t)).mp hmem
        have hμt : 2 * n + 1 ≤ μ * t := by
          have : μ * 1 ≤ μ * t := Nat.mul_le_mul_left μ ht_pos
          rw [mul_one] at this; exact this
        omega

private theorem blockCycles_ab_shape {Q : Type*} {A : NrNFAwtl Q AB} {k : ℕ} {q₁ q₂ : Q}
    {r s : ℕ} {bs' : List (AB × ℕ)}
    (h : BlockCycles A k q₁ [(.a, r), (.b, s)] q₂ bs') :
    ∃ r' s', r' ≤ r ∧ s' ≤ s ∧ bs' = [(.a, r'), (.b, s')] := by
  have hlen := h.length_eq
  have hfst := h.fst_eq
  cases bs' with
  | nil => simp at hlen
  | cons p₁ rest =>
    cases rest with
    | nil => simp at hlen
    | cons p₂ rest₂ =>
      cases rest₂ with
      | cons _ _ => simp at hlen
      | nil =>
        rcases p₁ with ⟨c₁, r'⟩
        rcases p₂ with ⟨c₂, s'⟩
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfst
        obtain ⟨rfl, rfl⟩ := hfst
        have hr' : r' ≤ r := by simpa using h.snd_le 0 (by simp)
        have hs' : s' ≤ s := by simpa using h.snd_le 1 (by simp)
        exact ⟨r', s', hr', hs', rfl⟩

/-- **Proposition 14 (`Prop1GlobalDet`, `main.tex:820-917`)**:
`L_vee ∉ L(nrDFAwtl)`. -/
theorem prop1GlobalDet : ¬ InNrDFAwtl langVee := by
  intro h
  obtain ⟨Q₀, hfin₀, A₀, hdet₀, hlang₀⟩ := inNrDFAwtl_iff.mp h
  obtain ⟨Q, hfin, A, hlangA, hnoInf, hemp, hdet_imp⟩ := lemNFnrNFAwtl A₀
  have hdet : A.IsDet := hdet_imp hdet₀
  have hlang : A.language = langVee := hlangA.trans hlang₀
  classical
  have _ : Fintype Q := Fintype.ofFinite Q
  let m := Fintype.card Q
  let n := 3 * m ^ 2 + 1
  have hmem_nn : evalBlocks [(.a, n), (.b, n)] ∈ A.language := by
    rw [hlang]
    simpa [evalBlocks_cons, evalBlocks_nil] using (mem_langVee_ab n n).mpr (Or.inl rfl)
  rw [NrNFAwtl.mem_language_iff, NrNFAwtl.accepts_iff] at hmem_nn
  obtain ⟨q₀, hq₀, hacc_nn⟩ := hmem_nn
  obtain ⟨k, q_last, qf, bs_last, bsf, hcycs, hsw_last, hEnd_f⟩ :=
    steps_accept_evalBlocks hacc_nn
  obtain ⟨rl, sl, _, _, rfl⟩ := blockCycles_ab_shape hcycs
  have hbsf_zero : bsf = [(.a, 0), (.b, 0)] := by
    obtain ⟨x', u', hl, hu', heq⟩ := blocksRun_to_sweepBuf hsw_last [] [] (by simp)
    simp only [List.nil_append] at hl heq
    have hreach : A.Steps (.running [] q₀ (evalBlocks [(.a, n), (.b, n)]))
        (.running x' qf u') := hcycs.toSteps.trans (letterSteps_to_steps hl)
    have ⟨hx', hu'nil⟩ := NrNFAwtl.acceptsOnlyEmpty_iff.mp hemp q₀ hq₀ _ x' qf u' hreach
      (.acceptEnd hu' hEnd_f)
    rw [hx', hu'nil, List.nil_append] at heq
    cases hsw_last with
    | @cons _ _ ka _ _ _ _ _ ha htmp =>
      cases htmp with
      | @cons _ _ kb _ _ _ _ _ hb hnil =>
        cases hnil
        simp only [evalBlocks_cons, evalBlocks_nil, List.append_nil] at heq
        have ha0 : (List.replicate ka AB.a ++ List.replicate kb AB.b).count .a = 0 := by
          rw [← heq]; rfl
        have hb0 : (List.replicate ka AB.a ++ List.replicate kb AB.b).count .b = 0 := by
          rw [← heq]; rfl
        simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq,
          ↓reduceIte, add_zero, zero_add] at ha0 hb0
        simp [ha0, hb0]
  have hbound_step : ∀ j (hj : j < k) qj rj sj qj' rj' sj',
      BlockCycles A j q₀ [(.a, n), (.b, n)] qj [(.a, rj), (.b, sj)] →
      BlockCycle A qj [(.a, rj), (.b, sj)] qj' [(.a, rj'), (.b, sj')] →
      BlockCycles A (k - (j + 1)) qj' [(.a, rj'), (.b, sj')] q_last [(.a, rl), (.b, sl)] →
      rj - rj' ≤ m ∧ sj - sj' ≤ m := by
    intro j _ qj rj sj qj' rj' sj' hpre hc hrem
    rcases blockCycle_iff.mp hc with ⟨qe, S, hrun, hEnd, hqj'⟩
    have hrle : rj' ≤ rj := by simpa using hrun.snd_le 0 (by simp)
    have hsle : sj' ≤ sj := by simpa using hrun.snd_le 1 (by simp)
    have hacc_rem : A.Steps (.running [] qj' (evalBlocks [(.a, rj'), (.b, sj')])) .accept := by
      obtain ⟨x', u', hl, hu', _⟩ := blocksRun_to_sweepBuf hsw_last [] [] (by simp)
      simp only [List.nil_append] at hl
      exact hrem.toSteps.trans ((letterSteps_to_steps hl).tail (.acceptEnd hu' hEnd_f))
    exact prop1GlobalDet_claim hlang (Or.inl rfl) hq₀ ⟨j, hpre⟩
      (by simpa [Nat.sub_sub_self hrle, Nat.sub_sub_self hsle] using hrun)
      (Nat.sub_le rj rj') (Nat.sub_le sj sj')
      (Or.inl ⟨S, qj', hEnd, hqj',
        by simpa [Nat.sub_sub_self hrle, Nat.sub_sub_self hsle] using hacc_rem⟩)
  have hdel_le : ∀ j (hj : j ≤ k) qj rj sj,
      BlockCycles A j q₀ [(.a, n), (.b, n)] qj [(.a, rj), (.b, sj)] →
      BlockCycles A (k - j) qj [(.a, rj), (.b, sj)] q_last [(.a, rl), (.b, sl)] →
      n - rj ≤ j * m ∧ n - sj ≤ j * m := by
    intro j
    induction j with
    | zero =>
      intro _ qj rj sj h0 _
      cases h0
      simp
    | succ j ih =>
      intro hj qj' rj' sj' hpre hrem
      obtain ⟨qj, bsj, hpre_j, h1⟩ := blockCycles_split hpre j (Nat.le_succ j)
      obtain ⟨rj, sj, _, _, rfl⟩ := blockCycles_ab_shape hpre_j
      have h1' : BlockCycle A qj [(.a, rj), (.b, sj)] qj' [(.a, rj'), (.b, sj')] := by
        have : j + 1 - j = 1 := by omega
        rw [this] at h1
        cases h1 with
        | succ hc h0 => cases h0; exact hc
      have hrem_j : BlockCycles A (k - j) qj [(.a, rj), (.b, sj)] q_last [(.a, rl), (.b, sl)] := by
        have hkeq : 1 + (k - (j + 1)) = k - j := by omega
        rw [← hkeq]
        exact BlockCycles.trans (.succ h1' .zero) hrem
      obtain ⟨hr_prev, hs_prev⟩ := ih (by omega) qj rj sj hpre_j hrem_j
      obtain ⟨hr_step, hs_step⟩ := hbound_step j (by omega) qj rj sj qj' rj' sj' hpre_j h1' hrem
      have hr_le : rj' ≤ rj := by
        rcases blockCycle_iff.mp h1' with ⟨_, _, hr, _, _⟩; simpa using hr.snd_le 0 (by simp)
      have hs_le : sj' ≤ sj := by
        rcases blockCycle_iff.mp h1' with ⟨_, _, hr, _, _⟩; simpa using hr.snd_le 1 (by simp)
      have hrj_le : rj ≤ n := by simpa using hpre_j.snd_le 0 (by simp)
      have hsj_le : sj ≤ n := by simpa using hpre_j.snd_le 1 (by simp)
      rw [Nat.succ_mul]
      exact ⟨by omega, by omega⟩
  have hfinal_del : rl ≤ m ∧ sl ≤ m := by
    have hsw' : BlocksRun A q_last [(.a, rl), (.b, sl)] qf [(.a, rl - rl), (.b, sl - sl)] := by
      simpa [Nat.sub_self, hbsf_zero] using hsw_last
    exact prop1GlobalDet_claim hlang (Or.inl rfl) hq₀ ⟨k, hcycs⟩ hsw' le_rfl le_rfl (Or.inr hEnd_f)
  have hk_gt : m + 1 ≤ k := by
    obtain ⟨hrk, _⟩ := hdel_le k le_rfl q_last rl sl hcycs (by simpa using BlockCycles.zero)
    have hrl_le : rl ≤ m := hfinal_del.1
    have hrl_n : rl ≤ n := by simpa using hcycs.snd_le 0 (by simp)
    have : 3 * m ^ 2 + 1 ≤ (k + 1) * m := by
      have : n ≤ k * m + rl := by omega
      dsimp only [n] at this
      nlinarith
    by_contra hlt
    push Not at hlt
    have : (k + 1) * m ≤ (m + 1) * m := Nat.mul_le_mul_right m (by omega)
    nlinarith
  have hprefix_ex : ∀ j : Fin (m + 1),
      ∃ qj rj sj,
        BlockCycles A j.1 q₀ [(.a, n), (.b, n)] qj [(.a, rj), (.b, sj)] ∧
        BlockCycles A (k - j.1) qj [(.a, rj), (.b, sj)] q_last [(.a, rl), (.b, sl)] := by
    intro j
    obtain ⟨qj, bsj, h1, h2⟩ := blockCycles_split hcycs j.1 (by omega)
    obtain ⟨rj, sj, _, _, rfl⟩ := blockCycles_ab_shape h1
    exact ⟨qj, rj, sj, h1, h2⟩
  choose qs rs ss hpre_f hrem_f using hprefix_ex
  have hcard : Fintype.card Q < Fintype.card (Fin (m + 1)) := by simp [m]
  obtain ⟨α, β, hne, hq_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt qs hcard
  wlog hαβ : α < β generalizing α β
  · exact this β α hne.symm hq_eq.symm (lt_of_le_of_ne (not_lt.mp hαβ) hne.symm)
  obtain ⟨q_mid, bs_mid, h0α, hαβ_run⟩ := blockCycles_split (hpre_f β) α.1 (by omega)
  obtain ⟨hq_mid, hbs_mid⟩ := h0α.det hdet (hpre_f α)
  subst hq_mid hbs_mid
  rw [← hq_eq] at hαβ_run
  have hdel_α := hdel_le α.1 (by omega) (qs α) (rs α) (ss α) (hpre_f α) (hrem_f α)
  have hdel_β := hdel_le β.1 (by omega) (qs β) (rs β) (ss β) (hpre_f β) (hrem_f β)
  have hrβ_le_α : rs β ≤ rs α := by simpa using hαβ_run.snd_le 0 (by simp)
  have hsβ_le_α : ss β ≤ ss α := by simpa using hαβ_run.snd_le 1 (by simp)
  have hrα_le_n : rs α ≤ n := by simpa using (hpre_f α).snd_le 0 (by simp)
  have hsα_le_n : ss α ≤ n := by simpa using (hpre_f α).snd_le 1 (by simp)
  let c := rs α - rs β
  let c' := ss α - ss β
  have hβm : β.1 * m ≤ m ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right m (by omega)
  have hc_le : c ≤ m ^ 2 := by
    have := hdel_β.1
    omega
  have hc'_le : c' ≤ m ^ 2 := by
    have := hdel_β.2
    omega
  have hrβ_pos : 0 < rs β := by
    have := hdel_β.1
    dsimp only [n] at this ⊢
    omega
  have hsβ_pos : 0 < ss β := by
    have := hdel_β.2
    dsimp only [n] at this ⊢
    omega
  have hpos_β : ∀ p ∈ [(AB.a, rs β), (AB.b, ss β)], 0 < p.2 := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
  have hpos_α : ∀ p ∈ [(AB.a, rs α), (AB.b, ss α)], 0 < p.2 :=
    hαβ_run.pos_of_end_pos hpos_β
  have hacc_α : A.Steps (.running [] (qs α) (evalBlocks [(.a, rs α), (.b, ss α)])) .accept := by
    obtain ⟨x', u', hl, hu', _⟩ := blocksRun_to_sweepBuf hsw_last [] [] (by simp)
    simp only [List.nil_append] at hl
    exact (hrem_f α).toSteps.trans ((letterSteps_to_steps hl).tail (.acceptEnd hu' hEnd_f))
  have hmem_cc' : evalBlocks [(.a, n + c), (.b, n + c')] ∈ langVee := by
    rw [← hlang, NrNFAwtl.mem_language_iff, NrNFAwtl.accepts_iff]
    have h1 := (hpre_f α).add_of_pos hpos_α [c, c']
    simp only [addBlocks_cons_cons, addBlocks_nil] at h1
    have h2 := hαβ_run.add_of_pos hpos_β [c, c']
    simp only [addBlocks_cons_cons, addBlocks_nil] at h2
    have heq : [(AB.a, rs β + c), (AB.b, ss β + c')] = [(AB.a, rs α), (AB.b, ss α)] := by
      simp [c, c', Nat.add_sub_of_le hrβ_le_α, Nat.add_sub_of_le hsβ_le_α]
    rw [heq] at h2
    exact ⟨q₀, hq₀, (h1.toSteps.trans h2.toSteps).trans hacc_α⟩
  simp only [evalBlocks_cons, evalBlocks_nil, List.append_nil] at hmem_cc'
  have hcc'_eq : c = c' := by
    have hv := (mem_langVee_ab (n + c) (n + c')).mp hmem_cc'
    rcases hv with h1 | h2
    · omega
    · exfalso; dsimp only [n] at h2; nlinarith
  have hc_pos : 1 ≤ c := by
    by_contra h0
    have hr_eq : rs β = rs α := by omega
    have hs_eq : ss β = ss α := by omega
    rw [hr_eq, hs_eq] at hαβ_run
    exact noInfiniteComp_not_self_blockCycles hnoInf (by omega) hαβ_run
  have hmem_n2n : evalBlocks [(.a, n), (.b, 2 * n)] ∈ A.language := by
    rw [hlang]
    simpa [evalBlocks_cons, evalBlocks_nil] using (mem_langVee_ab n (2 * n)).mpr (Or.inr rfl)
  rw [NrNFAwtl.mem_language_iff, NrNFAwtl.accepts_iff] at hmem_n2n
  obtain ⟨q₀', hq₀', hacc_n2n⟩ := hmem_n2n
  have hq₀_eq : q₀' = q₀ := by
    obtain ⟨qi, _, huniq⟩ := (NrNFAwtl.isDet_iff.mp hdet).1
    exact (huniq q₀' hq₀').trans (huniq q₀ hq₀).symm
  subst q₀'
  have h1_n2n : BlockCycles A α.1 q₀ [(.a, n), (.b, 2 * n)]
      (qs α) [(.a, rs α), (.b, ss α + n)] := by
    have hadd := (hpre_f α).add_of_pos hpos_α [0, n]
    simpa [addBlocks_cons_cons, addBlocks_nil, two_mul] using hadd
  have hacc_n2n_α :
      A.Steps (.running [] (qs α) (evalBlocks [(.a, rs α), (.b, ss α + n)])) .accept :=
    h1_n2n.toSteps.det_to_halting hdet hacc_n2n (fun _ => NrNFAwtl.not_step_accept)
  have hmem_bad : evalBlocks [(.a, n + c), (.b, 2 * n + c)] ∈ langVee := by
    rw [← hlang, NrNFAwtl.mem_language_iff, NrNFAwtl.accepts_iff]
    have hp1 : BlockCycles A α.1 q₀ [(.a, n + c), (.b, 2 * n + c)]
        (qs α) [(.a, rs α + c), (.b, ss α + n + c)] := by
      have hadd := (hpre_f α).add_of_pos hpos_α [c, n + c]
      have h2n : n + (n + c) = 2 * n + c := by omega
      have hss : ss α + (n + c) = ss α + n + c := by omega
      simpa [addBlocks_cons_cons, addBlocks_nil, h2n, hss] using hadd
    have hp2 : BlockCycles A (β.1 - α.1) (qs α) [(.a, rs α + c), (.b, ss α + n + c)]
        (qs α) [(.a, rs α), (.b, ss α + n)] := by
      have hadd := hαβ_run.add_of_pos hpos_β [c, n + c]
      have h1 : rs β + c = rs α := by omega
      have h2 : ss β + (n + c) = ss α + n := by omega
      have h3 : ss α + (n + c) = ss α + n + c := by omega
      simpa [addBlocks_cons_cons, addBlocks_nil, h1, h2, h3] using hadd
    exact ⟨q₀, hq₀, (hp1.toSteps.trans hp2.toSteps).trans hacc_n2n_α⟩
  simp only [evalBlocks_cons, evalBlocks_nil, List.append_nil] at hmem_bad
  have hv_bad := (mem_langVee_ab (n + c) (2 * n + c)).mp hmem_bad
  omega

end Papers.arxiv_2208_14729
