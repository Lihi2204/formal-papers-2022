module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Lenzen, Julian Loss, "Optimal
   Clock Synchronization with Signatures", arXiv:2203.02553, https://arxiv.org/abs/2203.02553.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2203_02553.LowerBoundModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Skew Lower Bound for 3 Nodes and General Execution Semantics (`sec:lower`, `thm:lb`)

This module formalizes Section 4 (`lemma:lbinduction2`, `thm:lb` for `n = 3, f = 1`) and the
constructive general-`P` continuous-time execution semantics of Lenzen and Loss
(`arXiv:2203.02553`):

- **Lemma `lemma:lbinduction2`** (`main.tex:532-536`, `685-701`): constructive epoch-based
  existence of globally indistinguishable, causally well-defined Property `P` execution triples
  `(Ex^0, Ex^1, Ex^2)` for any `n = 3` deterministic pulse synchronization protocol.
- **Theorem `thm:lb` for `n = 3, f = 1`** (`main.tex:209-211`, `542-568`): both deterministic
  (`thm_lb_three_det`) and randomized (`thm_lb_three_rand`) skew lower bounds `S ≥ 2 * uTilde / 3`
  and `E[S] ≥ 2 * uTilde / 3`, holding unconditionally for all `0 ≤ u ≤ uTilde ≤ d`.
- **General continuous-time execution semantics** (`genExecHist`, `mem_genExecHist_iff`,
  `genExecHist_eq_of_fixpoint`): used in `LowerBoundGeneral.lean` for the 3-block simulation
  reduction (`thm_lb_general_det`, `thm_lb_general_rand`) and the `n = 6, f = 2, u = 0`
  counterexample (`counterexample_thm_lb_n6_u0`).
-/

public section

namespace Papers.arxiv_2203_02553

/-! ### Lemma `lemma:lbinduction2`: globally indistinguishable limit triple (`main.tex:532-536`) -/

section LimitTriple

variable {Msg : Type*} (proto : DetPulseProtocol (Fin 3) Msg)
  (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde)

/-- Epoch-`m` common reception history `H_j^{(m)}` shared by honest node `j` in both `Ex^{j+1}`
and `Ex^{j+2}`, constructed inductively over local-time epochs `m * Δ`. -/
noncomputable def lbCommonEpoch : ℕ → Fin 3 → Set (RecvEvent (Fin 3) Msg)
  | 0, _ => ∅
  | m + 1, j =>
    histLt (lbHonestDeliveries proto ϑ d uTilde hϑ hu0 (j + 1)
              (lbCommonEpoch m) j ∪
            lbHonestDeliveries proto ϑ d uTilde hϑ hu0 (j + 2)
              (lbCommonEpoch m) j)
      (((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde)

/-- Full common reception history `H_j = ⋃ m, H_j^{(m)}` of honest node `j` in the limit triple. -/
noncomputable def lbCommonHist (j : Fin 3) : Set (RecvEvent (Fin 3) Msg) :=
  ⋃ m : ℕ, lbCommonEpoch proto ϑ d uTilde hϑ hu0 m j

/-- Limit faulty schedule `adv i r` for execution `Ex^i`: faulty node `i` delivers to `i + 1`
every message it honestly sends to `i + 1` in `Ex^{i+2}`, and to `i + 2` every message it honestly
sends to `i + 2` in `Ex^{i+1}`. -/
noncomputable def lbLimitAdv (i : Fin 3) : FaultySchedule Msg := fun r ↦
  if r = i + 1 then
    lbHonestDeliveries proto ϑ d uTilde hϑ hu0 (i + 2)
      (lbCommonHist proto ϑ d uTilde hϑ hu0) (i + 1)
  else if r = i + 2 then
    lbHonestDeliveries proto ϑ d uTilde hϑ hu0 (i + 1)
      (lbCommonHist proto ϑ d uTilde hϑ hu0) (i + 2)
  else
    ∅

private theorem lbCommonEpoch_lt (m : ℕ) (j : Fin 3) {e : RecvEvent (Fin 3) Msg}
    (he : e ∈ lbCommonEpoch proto ϑ d uTilde hϑ hu0 m j) :
    e.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde := by
  cases m with
  | zero => exact False.elim he
  | succ m =>
    simp only [lbCommonEpoch, mem_histLt_iff] at he
    exact he.2

private theorem lbHonestDeliveries_histLt_congr (hd : 0 < d)
    (k v : Fin 3) (hists₁ hists₂ : Fin 3 → Set (RecvEvent (Fin 3) Msg))
    (h : ℝ)
    (heq : ∀ a ∈ lbHonest k, histLt (hists₁ a) h = histLt (hists₂ a) h)
    {e : RecvEvent (Fin 3) Msg} (hlt : e.localTime < h + lbEpochStep d uTilde) :
    e ∈ lbHonestDeliveries proto ϑ d uTilde hϑ hu0 k hists₁ v ↔
      e ∈ lbHonestDeliveries proto ϑ d uTilde hϑ hu0 k hists₂ v := by
  simp only [mem_lbHonestDeliveries_iff]
  constructor
  · rintro ⟨a, ha, s, hs, hdst, hne, rfl⟩
    have hs0 := proto.sends_nonneg a _ s hs
    have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 k a s.dst hs0
    simp only [lbDeliver_localTime] at hlt
    have hslt : s.localTime < h := by linarith
    exact ⟨a, ha, s, (proto.sends_causal_lt a _ _ h (heq a ha) s hslt).mp hs, hdst, hne, rfl⟩
  · rintro ⟨a, ha, s, hs, hdst, hne, rfl⟩
    have hs0 := proto.sends_nonneg a _ s hs
    have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 k a s.dst hs0
    simp only [lbDeliver_localTime] at hlt
    have hslt : s.localTime < h := by linarith
    exact ⟨a, ha, s, (proto.sends_causal_lt a _ _ h (heq a ha) s hslt).mpr hs, hdst, hne, rfl⟩

private theorem lbHonestDeliveries_localTime_ge (hd : 0 < d)
    (k v : Fin 3) (hists : Fin 3 → Set (RecvEvent (Fin 3) Msg))
    {e : RecvEvent (Fin 3) Msg}
    (he : e ∈ lbHonestDeliveries proto ϑ d uTilde hϑ hu0 k hists v) :
    lbEpochStep d uTilde ≤ e.localTime := by
  rw [mem_lbHonestDeliveries_iff] at he
  rcases he with ⟨a, _, s, hs, _, _, rfl⟩
  have hs0 := proto.sends_nonneg a _ s hs
  have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 k a s.dst hs0
  simp only [lbDeliver_localTime]
  linarith

private theorem lbCommonEpoch_succ_histLt (hd : 0 < d) (hud : uTilde ≤ d) (m : ℕ) :
    ∀ j, histLt (lbCommonEpoch proto ϑ d uTilde hϑ hu0 (m + 1) j)
        (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) =
      lbCommonEpoch proto ϑ d uTilde hϑ hu0 m j := by
  have hΔ := lbEpochStep_pos hd hud
  induction m with
  | zero =>
    intro j
    ext e
    simp only [mem_histLt_iff, lbCommonEpoch, Set.mem_union, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro ⟨h1 | h2, _⟩ hlt
    · have hge := lbHonestDeliveries_localTime_ge proto ϑ d uTilde hϑ hu0 hd (j + 1) j _ h1
      simp only [Nat.zero_add, Nat.cast_one, one_mul] at hlt
      linarith
    · have hge := lbHonestDeliveries_localTime_ge proto ϑ d uTilde hϑ hu0 hd (j + 2) j _ h2
      simp only [Nat.zero_add, Nat.cast_one, one_mul] at hlt
      linarith
  | succ m ih =>
    intro j
    have hstep : ((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde <
        ((m + 3 : ℕ) : ℝ) * lbEpochStep d uTilde := by
      push_cast; linarith
    have heq_hist : ∀ a : Fin 3,
        histLt (lbCommonEpoch proto ϑ d uTilde hϑ hu0 (m + 1) a)
          (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) =
        histLt (lbCommonEpoch proto ϑ d uTilde hϑ hu0 m a)
          (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) := by
      intro a
      rw [ih a]
      ext x
      simp only [mem_histLt_iff]
      exact ⟨fun hx ↦ ⟨hx, lbCommonEpoch_lt proto ϑ d uTilde hϑ hu0 m a hx⟩, fun hx ↦ hx.1⟩
    ext e
    simp only [mem_histLt_iff, lbCommonEpoch, Set.mem_union]
    constructor
    · rintro ⟨⟨h1 | h2, _⟩, hlt⟩
      · have hlt' : e.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde +
            lbEpochStep d uTilde := by push_cast at hlt ⊢; linarith
        refine ⟨Or.inl ((lbHonestDeliveries_histLt_congr proto ϑ d uTilde hϑ hu0 hd
          (j + 1) j _ _ _ (fun a _ ↦ heq_hist a) hlt').mp h1), hlt⟩
      · have hlt' : e.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde +
            lbEpochStep d uTilde := by push_cast at hlt ⊢; linarith
        refine ⟨Or.inr ((lbHonestDeliveries_histLt_congr proto ϑ d uTilde hϑ hu0 hd
          (j + 2) j _ _ _ (fun a _ ↦ heq_hist a) hlt').mp h2), hlt⟩
    · rintro ⟨h1 | h2, hlt⟩
      · have hlt' : e.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde +
            lbEpochStep d uTilde := by push_cast at hlt ⊢; linarith
        refine ⟨⟨Or.inl ((lbHonestDeliveries_histLt_congr proto ϑ d uTilde hϑ hu0 hd
          (j + 1) j _ _ _ (fun a _ ↦ heq_hist a) hlt').mpr h1), hlt.trans hstep⟩, hlt⟩
      · have hlt' : e.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde +
            lbEpochStep d uTilde := by push_cast at hlt ⊢; linarith
        refine ⟨⟨Or.inr ((lbHonestDeliveries_histLt_congr proto ϑ d uTilde hϑ hu0 hd
          (j + 2) j _ _ _ (fun a _ ↦ heq_hist a) hlt').mpr h2), hlt.trans hstep⟩, hlt⟩

private theorem lbCommonEpoch_mono (hd : 0 < d) (hud : uTilde ≤ d)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (j : Fin 3) :
    lbCommonEpoch proto ϑ d uTilde hϑ hu0 m₁ j ⊆
      lbCommonEpoch proto ϑ d uTilde hϑ hu0 m₂ j := by
  induction hle with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    intro e he
    have hmem := ih he
    rw [← lbCommonEpoch_succ_histLt proto ϑ d uTilde hϑ hu0 hd hud _ j] at hmem
    exact (mem_histLt_iff.mp hmem).1

private theorem histLt_lbCommonHist_eq_epoch (hd : 0 < d) (hud : uTilde ≤ d)
    (m : ℕ) (j : Fin 3) :
    histLt (lbCommonHist proto ϑ d uTilde hϑ hu0 j)
        (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) =
      lbCommonEpoch proto ϑ d uTilde hϑ hu0 m j := by
  ext e
  simp only [mem_histLt_iff, lbCommonHist, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨k, hk⟩, hlt⟩
    rcases le_total k m with hkm | hmk
    · exact lbCommonEpoch_mono proto ϑ d uTilde hϑ hu0 hd hud hkm j hk
    · induction hmk with
      | refl => exact hk
      | @step k' hmk' ih =>
        have hΔ := le_of_lt (lbEpochStep_pos hd hud)
        have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right hmk' 1
        have hk' : e ∈ histLt (lbCommonEpoch proto ϑ d uTilde hϑ hu0 (k' + 1) j)
            (((k' + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) :=
          mem_histLt_iff.mpr ⟨hk, lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hcast hΔ)⟩
        rw [lbCommonEpoch_succ_histLt proto ϑ d uTilde hϑ hu0 hd hud k' j] at hk'
        exact ih hk'
  · intro hm
    exact ⟨⟨m, hm⟩, lbCommonEpoch_lt proto ϑ d uTilde hϑ hu0 m j hm⟩

private theorem lbCommonEpoch_finite (hd : 0 < d) (hud : uTilde ≤ d) (m : ℕ) :
    ∀ j, (lbCommonEpoch proto ϑ d uTilde hϑ hu0 m j).Finite := by
  have hΔ := lbEpochStep_pos hd hud
  induction m with
  | zero =>
    intro j
    exact Set.finite_empty
  | succ m ih =>
    intro j
    have hlf : ∀ a, LocallyFiniteRecv (lbCommonEpoch proto ϑ d uTilde hϑ hu0 m a) :=
      fun a ↦ locallyFiniteRecv_of_forall_finite fun _ ↦
        (ih a).subset fun _ hx ↦ (mem_histLe_iff.mp hx).1
    have hfin_del : ∀ k : Fin 3,
        (histLt (lbHonestDeliveries proto ϑ d uTilde hϑ hu0 k
          (lbCommonEpoch proto ϑ d uTilde hϑ hu0 m) j)
          (((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde)).Finite := by
      intro k
      have hsub : histLt (lbHonestDeliveries proto ϑ d uTilde hϑ hu0 k
          (lbCommonEpoch proto ϑ d uTilde hϑ hu0 m) j)
          (((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde) ⊆
          ⋃ a : Fin 3, (lbDeliver ϑ d uTilde hϑ hu0 k a) ''
            {s ∈ proto.sends a (lbCommonEpoch proto ϑ d uTilde hϑ hu0 m a) |
              s.localTime ≤ ((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde} := by
        intro e he
        rw [mem_histLt_iff, mem_lbHonestDeliveries_iff] at he
        rcases he with ⟨⟨a, _, s, hs, _, _, rfl⟩, hlt⟩
        rw [Set.mem_iUnion]
        refine ⟨a, s, ⟨hs, ?_⟩, rfl⟩
        have hs0 := proto.sends_nonneg a _ s hs
        have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 k a s.dst hs0
        simp only [lbDeliver_localTime] at hlt
        linarith
      refine (Set.finite_iUnion fun a ↦ ?_).subset hsub
      exact (proto.sends_finite a _ (hlf a) _).image _
    refine ((hfin_del (j + 1)).union (hfin_del (j + 2))).subset ?_
    intro e he
    simp only [lbCommonEpoch, mem_histLt_iff, Set.mem_union] at he
    rcases he with ⟨h1 | h2, hlt⟩
    · exact Or.inl (mem_histLt_iff.mpr ⟨h1, hlt⟩)
    · exact Or.inr (mem_histLt_iff.mpr ⟨h2, hlt⟩)

private theorem lbCommonHist_locallyFinite (hd : 0 < d) (hud : uTilde ≤ d) (j : Fin 3) :
    LocallyFiniteRecv (lbCommonHist proto ϑ d uTilde hϑ hu0 j) := by
  refine locallyFiniteRecv_of_forall_finite fun B ↦ ?_
  have hΔ := lbEpochStep_pos hd hud
  obtain ⟨m, hm⟩ : ∃ m : ℕ, B < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde := by
    obtain ⟨n, hn⟩ := exists_nat_gt (B / lbEpochStep d uTilde)
    refine ⟨n, ?_⟩
    have h1 := (div_lt_iff₀ hΔ).mp hn
    push_cast; linarith
  refine (lbCommonEpoch_finite proto ϑ d uTilde hϑ hu0 hd hud m j).subset ?_
  intro e he
  rw [mem_histLe_iff] at he
  rw [← histLt_lbCommonHist_eq_epoch proto ϑ d uTilde hϑ hu0 hd hud m j, mem_histLt_iff]
  exact ⟨he.1, lt_of_le_of_lt he.2 hm⟩

private theorem lbEpochHist_lbLimitAdv_eq_common (hd : 0 < d) (hud : uTilde ≤ d) (m : ℕ) :
    ∀ i v, v ∈ lbHonest i →
      lbEpochHist proto ϑ d uTilde hϑ hu0 i
        (lbLimitAdv proto ϑ d uTilde hϑ hu0 i) m v =
      lbCommonEpoch proto ϑ d uTilde hϑ hu0 m v := by
  have hΔ := lbEpochStep_pos hd hud
  induction m with
  | zero =>
    intro i v _
    rw [lbEpochHist_zero]
    ext e
    simp only [mem_histLt_iff, lbCommonEpoch, Set.mem_empty_iff_false, iff_false, not_and]
    intro hadv hlt
    simp only [lbLimitAdv] at hadv
    split_ifs at hadv with h1 h2
    · have hge := lbHonestDeliveries_localTime_ge proto ϑ d uTilde hϑ hu0 hd (i + 2) (i + 1) _ hadv
      linarith
    · have hge := lbHonestDeliveries_localTime_ge proto ϑ d uTilde hϑ hu0 hd (i + 1) (i + 2) _ hadv
      linarith
    · exact False.elim hadv
  | succ m ih =>
    intro i v hv
    rw [lbEpochHist_succ]
    have hne : v ≠ i := mem_lbHonest_iff.mp hv
    have heq_common : ∀ a : Fin 3,
        histLt (lbCommonHist proto ϑ d uTilde hϑ hu0 a)
          (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) =
        histLt (lbCommonEpoch proto ϑ d uTilde hϑ hu0 m a)
          (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) := by
      intro a
      rw [histLt_lbCommonHist_eq_epoch proto ϑ d uTilde hϑ hu0 hd hud m a]
      ext x
      simp only [mem_histLt_iff]
      exact ⟨fun hx ↦ ⟨hx, lbCommonEpoch_lt proto ϑ d uTilde hϑ hu0 m a hx⟩, fun hx ↦ hx.1⟩
    have hhon_eq : lbHonestDeliveries proto ϑ d uTilde hϑ hu0 i
        (lbEpochHist proto ϑ d uTilde hϑ hu0 i (lbLimitAdv proto ϑ d uTilde hϑ hu0 i) m) v =
        lbHonestDeliveries proto ϑ d uTilde hϑ hu0 i
          (lbCommonEpoch proto ϑ d uTilde hϑ hu0 m) v := by
      ext e
      simp only [mem_lbHonestDeliveries_iff]
      constructor
      · rintro ⟨a, ha, s, hs, hdst, hne_av, rfl⟩
        rw [ih i a ha] at hs
        exact ⟨a, ha, s, hs, hdst, hne_av, rfl⟩
      · rintro ⟨a, ha, s, hs, hdst, hne_av, rfl⟩
        rw [← ih i a ha] at hs
        exact ⟨a, ha, s, hs, hdst, hne_av, rfl⟩
    rw [hhon_eq]
    rcases fin3_eq_add_one_or_add_two hne with rfl | rfl
    · have h1 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
      have h2 : (i + 1) + 2 = i := by fin_cases i <;> decide
      ext e
      simp only [mem_histLt_iff, lbCommonEpoch, Set.mem_union, lbLimitAdv, ↓reduceIte, h1, h2]
      constructor
      · rintro ⟨hL | hR, hlt⟩
        · have hlt' : e.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde +
              lbEpochStep d uTilde := by push_cast at hlt ⊢; linarith
          exact ⟨Or.inl ((lbHonestDeliveries_histLt_congr proto ϑ d uTilde hϑ hu0 hd
            (i + 2) (i + 1) _ _ _ (fun a _ ↦ heq_common a) hlt').mp hL), hlt⟩
        · exact ⟨Or.inr hR, hlt⟩
      · rintro ⟨hL | hR, hlt⟩
        · have hlt' : e.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde +
              lbEpochStep d uTilde := by push_cast at hlt ⊢; linarith
          exact ⟨Or.inl ((lbHonestDeliveries_histLt_congr proto ϑ d uTilde hϑ hu0 hd
            (i + 2) (i + 1) _ _ _ (fun a _ ↦ heq_common a) hlt').mpr hL), hlt⟩
        · exact ⟨Or.inr hR, hlt⟩
    · have hne12 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
      have h1 : (i + 2) + 1 = i := by fin_cases i <;> decide
      have h2 : (i + 2) + 2 = i + 1 := by fin_cases i <;> decide
      ext e
      simp only [mem_histLt_iff, lbCommonEpoch, Set.mem_union, lbLimitAdv, hne12, ↓reduceIte,
        h1, h2]
      constructor
      · rintro ⟨hL | hR, hlt⟩
        · have hlt' : e.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde +
              lbEpochStep d uTilde := by push_cast at hlt ⊢; linarith
          exact ⟨Or.inr ((lbHonestDeliveries_histLt_congr proto ϑ d uTilde hϑ hu0 hd
            (i + 1) (i + 2) _ _ _ (fun a _ ↦ heq_common a) hlt').mp hL), hlt⟩
        · exact ⟨Or.inl hR, hlt⟩
      · rintro ⟨hL | hR, hlt⟩
        · exact ⟨Or.inr hL, hlt⟩
        · have hlt' : e.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde +
              lbEpochStep d uTilde := by push_cast at hlt ⊢; linarith
          exact ⟨Or.inl ((lbHonestDeliveries_histLt_congr proto ϑ d uTilde hϑ hu0 hd
            (i + 1) (i + 2) _ _ _ (fun a _ ↦ heq_common a) hlt').mpr hR), hlt⟩

/-- In the limit triple `(Ex^0, Ex^1, Ex^2)`, every honest node `v ∈ lbHonest i` observes the
exact common history `lbCommonHist v`. -/
theorem lbExecHist_lbLimitAdv_eq_common (hd : 0 < d) (hud : uTilde ≤ d)
    (i v : Fin 3) (hv : v ∈ lbHonest i) :
    lbExecHist proto ϑ d uTilde hϑ hu0 i (lbLimitAdv proto ϑ d uTilde hϑ hu0 i) v =
      lbCommonHist proto ϑ d uTilde hϑ hu0 v := by
  ext e
  rw [mem_lbExecHist_iff_exists_epoch]
  simp only [lbCommonHist, Set.mem_iUnion]
  constructor
  · rintro ⟨m, hm⟩
    rw [lbEpochHist_lbLimitAdv_eq_common proto ϑ d uTilde hϑ hu0 hd hud m i v hv] at hm
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    rw [← lbEpochHist_lbLimitAdv_eq_common proto ϑ d uTilde hϑ hu0 hd hud m i v hv] at hm
    exact ⟨m, hm⟩

/-- The limit faulty schedule `lbLimitAdv i` is a valid faulty schedule for `Ex^i`. -/
theorem lbLimitAdv_valid (hd : 0 < d) (hud : uTilde ≤ d) (i : Fin 3) :
    ValidFaultySchedule i (lbLimitAdv proto ϑ d uTilde hϑ hu0 i) := by
  have hΔ := lbEpochStep_pos hd hud
  refine ⟨?_, ?_, ?_⟩
  · intro v e he
    simp only [lbLimitAdv] at he
    split_ifs at he with h1 h2
    · rw [mem_lbHonestDeliveries_iff] at he
      rcases he with ⟨a, ha, _, _, _, hne, rfl⟩
      rw [mem_lbHonest_iff] at ha
      simp only [lbDeliver_src]
      fin_cases i <;> fin_cases a <;> simp_all
    · rw [mem_lbHonestDeliveries_iff] at he
      rcases he with ⟨a, ha, _, _, _, hne, rfl⟩
      rw [mem_lbHonest_iff] at ha
      simp only [lbDeliver_src]
      fin_cases i <;> fin_cases a <;> simp_all
    · exact False.elim he
  · intro v e he
    simp only [lbLimitAdv] at he
    split_ifs at he with h1 h2
    · have hge := lbHonestDeliveries_localTime_ge proto ϑ d uTilde hϑ hu0 hd (i + 2) (i + 1) _ he
      linarith
    · have hge := lbHonestDeliveries_localTime_ge proto ϑ d uTilde hϑ hu0 hd (i + 1) (i + 2) _ he
      linarith
    · exact False.elim he
  · intro v
    have hsub : lbLimitAdv proto ϑ d uTilde hϑ hu0 i v ⊆
        lbCommonHist proto ϑ d uTilde hϑ hu0 v := by
      intro e he
      have hne_vi : v ≠ i := by
        simp only [lbLimitAdv] at he
        split_ifs at he with h1 h2
        · rw [h1]; fin_cases i <;> decide
        · rw [h2]; fin_cases i <;> decide
        · exact False.elim he
      have hv_hon : v ∈ lbHonest i := mem_lbHonest_iff.mpr hne_vi
      rw [← lbExecHist_lbLimitAdv_eq_common proto ϑ d uTilde hϑ hu0 hd hud i v hv_hon,
        mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud]
      exact Or.inl he
    exact (lbCommonHist_locallyFinite proto ϑ d uTilde hϑ hu0 hd hud v).subset hsub

/-- **Lemma `lemma:lbinduction2` (`main.tex:532-536`, `685-701`)**: for every deterministic
3-node protocol `proto`, there exists a triple of Property `P` faulty schedules `lbLimitAdv`
such that:
1. Each `lbLimitAdv i` is a valid (locally finite, sender-`i`, nonnegative) faulty schedule.
2. Honest node `j` cannot distinguish `Ex^{j+1}` and `Ex^{j+2}` at any time.
3. Every faulty message delivered by `lbLimitAdv` is causally well-defined
   (`FaultyMsgCausallyValid`), so the adversary can realize each `Ex^i` online without forging
   signatures or predicting future honest randomness. -/
theorem lemma_lbinduction2 (hd : 0 < d) (hud : uTilde ≤ d) :
    let adv := lbLimitAdv proto ϑ d uTilde hϑ hu0
    (∀ i : Fin 3, ValidFaultySchedule i (adv i)) ∧
    (∀ j : Fin 3,
      lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv (j + 1)) j =
        lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv (j + 2)) j) ∧
    (∀ i r : Fin 3, ∀ e ∈ adv i r,
      FaultyMsgCausallyValid proto ϑ d uTilde hϑ hu0 adv i r e) := by
  intro adv
  have hvalid : ∀ i : Fin 3, ValidFaultySchedule i (adv i) :=
    fun i ↦ lbLimitAdv_valid proto ϑ d uTilde hϑ hu0 hd hud i
  have hind : ∀ j : Fin 3,
      lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv (j + 1)) j =
        lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv (j + 2)) j := by
    intro j
    have hj1 : j ∈ lbHonest (j + 1) := mem_lbHonest_iff.mpr (by fin_cases j <;> decide)
    have hj2 : j ∈ lbHonest (j + 2) := mem_lbHonest_iff.mpr (by fin_cases j <;> decide)
    rw [lbExecHist_lbLimitAdv_eq_common proto ϑ d uTilde hϑ hu0 hd hud (j + 1) j hj1,
      lbExecHist_lbLimitAdv_eq_common proto ϑ d uTilde hϑ hu0 hd hud (j + 2) j hj2]
  refine ⟨hvalid, hind, ?_⟩
  intro i r e he
  have hind_lt : ∀ j : Fin 3,
      histLt (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv (j + 1)) j) e.localTime =
        histLt (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv (j + 2)) j) e.localTime :=
    fun j ↦ by rw [hind j]
  have hri : r ∈ lbHonest i := by
    simp only [adv, lbLimitAdv] at he
    split_ifs at he with h1 h2
    · rw [h1]; exact add_one_mem_lbHonest i
    · rw [h2]; exact add_two_mem_lbHonest i
    · exact False.elim he
  have horig :
      let k : Fin 3 := if r = i + 2 then i + 1 else i + 2
      ∃ s ∈ proto.sends i (lbExecHist proto ϑ d uTilde hϑ hu0 k (adv k) i),
        s.dst = r ∧ s.msg = e.msg ∧
        lbClock ϑ uTilde (le_of_lt hϑ) hu0 k r
          ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 k i).inv s.localTime + d) = e.localTime := by
    dsimp only
    simp only [adv, lbLimitAdv] at he
    split_ifs at he with h1 h2
    · subst h1
      have hne12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
      simp only [hne12, ↓reduceIte]
      rw [mem_lbHonestDeliveries_iff] at he
      rcases he with ⟨a, ha, s, hs, hdst, hne_a, heq⟩
      rw [mem_lbHonest_iff] at ha
      have ha_eq : a = i := by fin_cases i <;> fin_cases a <;> simp_all
      subst a
      have hi_hon : i ∈ lbHonest (i + 2) := mem_lbHonest_iff.mpr (by fin_cases i <;> decide)
      rw [← lbExecHist_lbLimitAdv_eq_common proto ϑ d uTilde hϑ hu0 hd hud (i + 2) i hi_hon] at hs
      refine ⟨s, hs, hdst, ?_, ?_⟩
      · rw [heq, lbDeliver_msg]
      · rw [heq, lbDeliver_localTime, hdst]
    · subst h2
      simp only [↓reduceIte]
      rw [mem_lbHonestDeliveries_iff] at he
      rcases he with ⟨a, ha, s, hs, hdst, hne_a, heq⟩
      rw [mem_lbHonest_iff] at ha
      have ha_eq : a = i := by fin_cases i <;> fin_cases a <;> simp_all
      subst a
      have hi_hon : i ∈ lbHonest (i + 1) := mem_lbHonest_iff.mpr (by fin_cases i <;> decide)
      rw [← lbExecHist_lbLimitAdv_eq_common proto ϑ d uTilde hϑ hu0 hd hud (i + 1) i hi_hon] at hs
      refine ⟨s, hs, hdst, ?_, ?_⟩
      · rw [heq, lbDeliver_msg]
      · rw [heq, lbDeliver_localTime, hdst]
    · exact False.elim he
  exact faultyMsg_causallyValid_of_indist proto ϑ d uTilde hϑ hu0 hd hud adv e.localTime
    hind_lt (fun a b y hy ↦ (hvalid a).src_eq b y hy) hri (le_refl _) horig

/-! ### Theorem `thm:lb` for `n = 3, f = 1` (deterministic & randomized, `main.tex:542-568`) -/

/-- Real time `p_v^{i, r}` at which node `v` emits its `(r + 1)`-th pulse in Property `P`
execution `Ex^i` with faulty schedule `adv`. -/
noncomputable def lbPulseRealTime (i : Fin 3) (adv : FaultySchedule Msg) (v : Fin 3)
    (r : ℕ) : ℝ :=
  (lbClock ϑ uTilde (le_of_lt hϑ) hu0 i v).inv
    (proto.pulseLocalTime v (lbExecHist proto ϑ d uTilde hϑ hu0 i adv v) r)

/-- Evaluation equation for `lbPulseRealTime`. -/
theorem lbPulseRealTime_eq (i : Fin 3) (adv : FaultySchedule Msg) (v : Fin 3) (r : ℕ) :
    lbPulseRealTime proto ϑ d uTilde hϑ hu0 i adv v r =
      (lbClock ϑ uTilde (le_of_lt hϑ) hu0 i v).inv
        (proto.pulseLocalTime v (lbExecHist proto ϑ d uTilde hϑ hu0 i adv v) r) := by
  rfl

/-- Core 3-execution telescoping sum (`main.tex:550-561`): if the three limit Property `P`
executions achieve per-execution skews `S_exec 0, S_exec 1, S_exec 2` with common positive
minimum period `Pmin > 0`, then `2 * uTilde ≤ S_exec 0 + S_exec 1 + S_exec 2`. -/
theorem lbLimit_skew_sum_ge (hd : 0 < d) (hud : uTilde ≤ d)
    {S_exec : Fin 3 → ℝ} {Pmin Pmax : ℝ} (hPmin : 0 < Pmin)
    (hsync : ∀ i : Fin 3, IsPulseSyncSchedule (lbHonest i) (lbHonest_nonempty i)
      (S_exec i) Pmin Pmax
      (lbPulseRealTime proto ϑ d uTilde hϑ hu0 i (lbLimitAdv proto ϑ d uTilde hϑ hu0 i))) :
    2 * uTilde ≤ S_exec 0 + S_exec 1 + S_exec 2 := by
  let adv := lbLimitAdv proto ϑ d uTilde hϑ hu0
  have hind := (lemma_lbinduction2 proto ϑ d uTilde hϑ hu0 hd hud).2.1
  have hϑ1 : 0 < ϑ - 1 := sub_pos.mpr hϑ
  obtain ⟨r, hr⟩ := exists_nat_gt (uTilde / (Pmin * (ϑ - 1)))
  have hr_bound : 2 * uTilde / (3 * (ϑ - 1)) ≤ (r : ℝ) * Pmin := by
    have h1 : uTilde < (r : ℝ) * (Pmin * (ϑ - 1)) := (div_lt_iff₀ (mul_pos hPmin hϑ1)).mp hr
    have h2 : 2 * uTilde / 3 ≤ (r : ℝ) * Pmin * (ϑ - 1) := by linarith
    rw [div_le_iff₀ (by positivity : 0 < 3 * (ϑ - 1))]
    linarith
  let p : Fin 3 → Fin 3 → ℝ :=
    fun i v ↦ lbPulseRealTime proto ϑ d uTilde hϑ hu0 i (adv i) v r
  have hp_diff : ∀ i : Fin 3, p (i + 2) i - p (i + 1) i = 2 * uTilde / 3 := by
    intro i
    have hi_hon1 : i ∈ lbHonest (i + 1) := mem_lbHonest_iff.mpr (by fin_cases i <;> decide)
    have hp1_ge : 2 * uTilde / (3 * (ϑ - 1)) ≤ p (i + 1) i :=
      hr_bound.trans ((hsync (i + 1)).mul_min_period_le_node r hi_hon1)
    have hloc_eq : proto.pulseLocalTime i
        (lbExecHist proto ϑ d uTilde hϑ hu0 (i + 1) (adv (i + 1)) i) r =
        proto.pulseLocalTime i
          (lbExecHist proto ϑ d uTilde hϑ hu0 (i + 2) (adv (i + 2)) i) r := by
      rw [hind i]
    set h_i := proto.pulseLocalTime i
      (lbExecHist proto ϑ d uTilde hϑ hu0 (i + 1) (adv (i + 1)) i) r
    have hhi0 : 0 ≤ h_i := proto.pulse_nonneg i _ r
    have hp2_eq : p (i + 2) i = h_i := by
      change (lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 2) i).inv _ = h_i
      rw [← hloc_eq]
      exact lbClock_add_two_self_inv ϑ uTilde (le_of_lt hϑ) hu0 i hhi0
    have happ1 : lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) i (p (i + 1) i) = h_i := by
      have h0 : lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) i 0 ≤ h_i := by
        rw [lbClock_zero]; exact hhi0
      exact HardwareClock.apply_inv _ (by linarith) h0
    rw [lbClock_add_one_self] at happ1
    have hmin_eq : min (ϑ * p (i + 1) i) (p (i + 1) i + 2 * uTilde / 3) =
        p (i + 1) i + 2 * uTilde / 3 := by
      apply min_eq_right
      have hmul : 2 * uTilde ≤ p (i + 1) i * (3 * (ϑ - 1)) :=
        (div_le_iff₀ (by positivity : 0 < 3 * (ϑ - 1))).mp hp1_ge
      linarith
    rw [hmin_eq] at happ1
    linarith
  have hsp : ∀ i : Fin 3, p i (i + 1) - p i (i + 2) ≤ S_exec i := fun i ↦
    (sub_le_spread (lbHonest i) (lbHonest_nonempty i) (p i)
      (add_one_mem_lbHonest i) (add_two_mem_lbHonest i)).trans ((hsync i).skew_bound r)
  have h0 := hsp 0
  have h1 := hsp 1
  have h2 := hsp 2
  have hd0 := hp_diff 0
  have hd1 := hp_diff 1
  have hd2 := hp_diff 2
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h12 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  rw [h01, h02] at h0 hd0
  rw [h11, h12] at h1 hd1
  rw [h21, h22] at h2 hd2
  linarith

/-- **Theorem `thm:lb` for `n = 3, f = 1`, deterministic case (`main.tex:209-211`, `542-562`)**:
for any `1 < ϑ`, `0 < d`, `0 ≤ uTilde ≤ d` (allowing any `0 ≤ u ≤ uTilde`, including `u = 0`),
every deterministic `1`-secure pulse synchronization protocol on `3` nodes with positive minimum
period `Pmin > 0` has worst-case skew `S ≥ 2 * uTilde / 3`. -/
theorem thm_lb_three_det (hd : 0 < d) (hud : uTilde ≤ d)
    {S Pmin Pmax : ℝ} (hPmin : 0 < Pmin)
    (hsync : ∀ i : Fin 3, IsPulseSyncSchedule (lbHonest i) (lbHonest_nonempty i) S Pmin Pmax
      (lbPulseRealTime proto ϑ d uTilde hϑ hu0 i (lbLimitAdv proto ϑ d uTilde hϑ hu0 i))) :
    2 * uTilde / 3 ≤ S := by
  have hsum := lbLimit_skew_sum_ge proto ϑ d uTilde hϑ hu0 hd hud (S_exec := fun _ ↦ S) hPmin hsync
  linarith

end LimitTriple

/-- **Theorem `thm:lb` for `n = 3, f = 1`, randomized case (`main.tex:209-211`, `564-568`)**:
for any finite-support probability distribution `(supp, w)` over deterministic `3`-node protocols
`proto ω`, if each realized Property `P` execution `Ex^i(ω)` (which is causally realizable online
by `lemma_lbinduction2`) achieves skew `S ω i` with minimum period `Pmin ω > 0`, then:
1. The expected skew against the uniform static adversary (`i ~ Unif(Fin 3)`) is at least
   `2 * uTilde / 3`.
2. There exists a single fixed corrupted node `i₀ : Fin 3` whose expected skew is at least
   `2 * uTilde / 3`. -/
theorem thm_lb_three_rand {Ω Msg : Type*}
    (supp : Finset Ω) (w : Ω → ℝ) (hw_nonneg : ∀ ω ∈ supp, 0 ≤ w ω)
    (hw_sum : ∑ ω ∈ supp, w ω = 1)
    (proto : Ω → DetPulseProtocol (Fin 3) Msg)
    {ϑ d uTilde : ℝ} (hϑ : 1 < ϑ) (hd : 0 < d) (hu0 : 0 ≤ uTilde) (hud : uTilde ≤ d)
    {S : Ω → Fin 3 → ℝ} {Pmin Pmax : Ω → ℝ}
    (hPmin : ∀ ω ∈ supp, 0 < Pmin ω)
    (hsync : ∀ ω ∈ supp, ∀ i : Fin 3,
      IsPulseSyncSchedule (lbHonest i) (lbHonest_nonempty i) (S ω i) (Pmin ω) (Pmax ω)
        (lbPulseRealTime (proto ω) ϑ d uTilde hϑ hu0 i
          (lbLimitAdv (proto ω) ϑ d uTilde hϑ hu0 i))) :
    2 * uTilde / 3 ≤ ∑ ω ∈ supp, w ω * ((1 / 3 : ℝ) * ∑ i : Fin 3, S ω i) ∧
    ∃ i₀ : Fin 3, 2 * uTilde / 3 ≤ ∑ ω ∈ supp, w ω * S ω i₀ := by
  have hpoint : ∀ ω ∈ supp, 2 * uTilde / 3 ≤ (1 / 3 : ℝ) * ∑ i : Fin 3, S ω i := by
    intro ω hω
    have hsum := lbLimit_skew_sum_ge (proto ω) ϑ d uTilde hϑ hu0 hd hud (hPmin ω hω) (hsync ω hω)
    rw [Fin.sum_univ_three]
    linarith
  have hexp : 2 * uTilde / 3 ≤ ∑ ω ∈ supp, w ω * ((1 / 3 : ℝ) * ∑ i : Fin 3, S ω i) := by
    calc 2 * uTilde / 3 = (∑ ω ∈ supp, w ω) * (2 * uTilde / 3) := by rw [hw_sum, one_mul]
      _ = ∑ ω ∈ supp, w ω * (2 * uTilde / 3) := Finset.sum_mul supp w _
      _ ≤ ∑ ω ∈ supp, w ω * ((1 / 3 : ℝ) * ∑ i : Fin 3, S ω i) :=
          Finset.sum_le_sum fun ω hω ↦ mul_le_mul_of_nonneg_left (hpoint ω hω) (hw_nonneg ω hω)
  refine ⟨hexp, ?_⟩
  have hswap : ∑ ω ∈ supp, w ω * ((1 / 3 : ℝ) * ∑ i : Fin 3, S ω i) =
      (1 / 3 : ℝ) * ∑ i : Fin 3, ∑ ω ∈ supp, w ω * S ω i := by
    calc ∑ ω ∈ supp, w ω * ((1 / 3 : ℝ) * ∑ i : Fin 3, S ω i)
        = ∑ ω ∈ supp, (1 / 3 : ℝ) * ∑ i : Fin 3, w ω * S ω i := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [mul_left_comm, Finset.mul_sum]
      _ = (1 / 3 : ℝ) * ∑ ω ∈ supp, ∑ i : Fin 3, w ω * S ω i := (Finset.mul_sum _ _ _).symm
      _ = (1 / 3 : ℝ) * ∑ i : Fin 3, ∑ ω ∈ supp, w ω * S ω i := by rw [Finset.sum_comm]
  rw [hswap, Fin.sum_univ_three] at hexp
  by_contra hcontra
  push Not at hcontra
  have h0 := hcontra 0
  have h1 := hcontra 1
  have h2 := hcontra 2
  linarith

/-! ### General `P`-node continuous-time execution semantics (`main.tex:223-234`, `540`) -/

section GeneralExecution

variable {P Msg : Type*} {ϑ : ℝ} (proto : DetPulseProtocol P Msg)
  (clocks : P → HardwareClock ϑ) (delay : P → P → ℝ → ℝ)

/-- Honest-to-honest delivery mapping in a general `P`-node execution. -/
noncomputable def genDeliver (a : P) (s : SendEvent P Msg) : RecvEvent P Msg :=
  { localTime := clocks s.dst ((clocks a).inv s.localTime + delay a s.dst s.localTime)
    src := a
    msg := s.msg }

/-- Local reception time of `genDeliver`. -/
@[simp] theorem genDeliver_localTime (a : P) (s : SendEvent P Msg) :
    (genDeliver clocks delay a s).localTime =
      clocks s.dst ((clocks a).inv s.localTime + delay a s.dst s.localTime) := by
  rfl

/-- Authenticated sender of `genDeliver`. -/
@[simp] theorem genDeliver_src (a : P) (s : SendEvent P Msg) :
    (genDeliver clocks delay a s).src = a := by
  rfl

/-- Message payload of `genDeliver`. -/
@[simp] theorem genDeliver_msg (a : P) (s : SendEvent P Msg) :
    (genDeliver clocks delay a s).msg = s.msg := by
  rfl

/-- Honest deliveries to node `v` from honest nodes `a ∈ H` in a general execution. -/
noncomputable def genHonestDeliveries (H : Finset P)
    (hists : P → Set (RecvEvent P Msg)) (v : P) : Set (RecvEvent P Msg) :=
  {e | ∃ a ∈ H, ∃ s ∈ proto.sends a (hists a),
    s.dst = v ∧ a ≠ v ∧ e = genDeliver clocks delay a s}

/-- Membership characterization for `genHonestDeliveries`. -/
theorem mem_genHonestDeliveries_iff (H : Finset P)
    (hists : P → Set (RecvEvent P Msg)) (v : P) (e : RecvEvent P Msg) :
    e ∈ genHonestDeliveries proto clocks delay H hists v ↔
      ∃ a ∈ H, ∃ s ∈ proto.sends a (hists a),
        s.dst = v ∧ a ≠ v ∧ e = genDeliver clocks delay a s :=
  Iff.rfl

/-- Real-time epoch `m` reception history (events arriving strictly before real time
`(m + 1) * δ_min`) in a general execution with positive minimum honest delay `δ_min`. -/
noncomputable def genEpochHist (H : Finset P) (adv : P → Set (RecvEvent P Msg))
    (δ_min : ℝ) : ℕ → P → Set (RecvEvent P Msg)
  | 0, v => histLt (adv v) (clocks v δ_min)
  | m + 1, v =>
    histLt (adv v ∪ genHonestDeliveries proto clocks delay H
      (genEpochHist H adv δ_min m) v)
      (clocks v (((m + 2 : ℕ) : ℝ) * δ_min))

/-- Full reception history of a general `P`-node execution. -/
noncomputable def genExecHist (H : Finset P) (adv : P → Set (RecvEvent P Msg))
    (δ_min : ℝ) (v : P) : Set (RecvEvent P Msg) :=
  ⋃ m : ℕ, genEpochHist proto clocks delay H adv δ_min m v

/-- Real time at which node `v` emits its `(r + 1)`-th pulse in a general `P`-node execution. -/
noncomputable def genPulseRealTime (H : Finset P) (adv : P → Set (RecvEvent P Msg))
    (δ_min : ℝ) (v : P) (r : ℕ) : ℝ :=
  (clocks v).inv (proto.pulseLocalTime v (genExecHist proto clocks delay H adv δ_min v) r)

/-- Evaluation equation for `genPulseRealTime`. -/
theorem genPulseRealTime_eq (H : Finset P) (adv : P → Set (RecvEvent P Msg))
    (δ_min : ℝ) (v : P) (r : ℕ) :
    genPulseRealTime proto clocks delay H adv δ_min v r =
      (clocks v).inv (proto.pulseLocalTime v (genExecHist proto clocks delay H adv δ_min v) r) := by
  rfl

private theorem genEpochHist_lt (H : Finset P) (adv : P → Set (RecvEvent P Msg))
    (δ_min : ℝ) (m : ℕ) (v : P) {e : RecvEvent P Msg}
    (he : e ∈ genEpochHist proto clocks delay H adv δ_min m v) :
    e.localTime < clocks v (((m + 1 : ℕ) : ℝ) * δ_min) := by
  cases m with
  | zero =>
    simp only [genEpochHist, mem_histLt_iff] at he
    have h1 : ((0 + 1 : ℕ) : ℝ) * δ_min = δ_min := by simp
    rw [h1]; exact he.2
  | succ m =>
    simp only [genEpochHist, mem_histLt_iff] at he
    exact he.2

private theorem genDeliver_send_lt_of_recv_lt (hϑ : 0 < ϑ) (hzero : ∀ v, clocks v 0 = 0)
    {δ_min : ℝ} (hδ : 0 < δ_min) (hdelay : ∀ a b h_s, δ_min ≤ delay a b h_s)
    {a : P} {s : SendEvent P Msg} (hs0 : 0 ≤ s.localTime) {t : ℝ} (ht : 0 ≤ t)
    (hlt : (genDeliver clocks delay a s).localTime < clocks s.dst (t + δ_min)) :
    s.localTime < clocks a t := by
  simp only [genDeliver_localTime] at hlt
  have hta : 0 ≤ (clocks a).inv s.localTime := (clocks a).inv_nonneg _
  have htr : 0 ≤ (clocks a).inv s.localTime + delay a s.dst s.localTime := by
    linarith [hdelay a s.dst s.localTime]
  have ht_lt : (clocks a).inv s.localTime + delay a s.dst s.localTime < t + δ_min :=
    (clocks s.dst).lt_of_apply_lt htr (by linarith) hlt
  have hta_lt : (clocks a).inv s.localTime < t := by linarith [hdelay a s.dst s.localTime]
  have happ : clocks a ((clocks a).inv s.localTime) = s.localTime :=
    (clocks a).apply_inv hϑ (by rw [hzero a]; exact hs0)
  rw [← happ]
  exact (clocks a).strictMonoOn_Ici hta ht hta_lt

private theorem genDeliver_not_lt_step
    {δ_min : ℝ} (hδ : 0 < δ_min) (hdelay : ∀ a b h_s, δ_min ≤ delay a b h_s)
    (a : P) (s : SendEvent P Msg) :
    ¬ (genDeliver clocks delay a s).localTime < clocks s.dst δ_min := by
  simp only [genDeliver_localTime, not_lt]
  have hta : 0 ≤ (clocks a).inv s.localTime := (clocks a).inv_nonneg _
  have hle : δ_min ≤ (clocks a).inv s.localTime + delay a s.dst s.localTime := by
    linarith [hdelay a s.dst s.localTime]
  exact (clocks s.dst).monotoneOn_Ici (Set.mem_Ici.mpr (le_of_lt hδ))
    (Set.mem_Ici.mpr (le_trans (le_of_lt hδ) hle)) hle

private theorem genEpochHist_succ_histLt (hϑ : 0 < ϑ) (hzero : ∀ v, clocks v 0 = 0)
    (H : Finset P) (adv : P → Set (RecvEvent P Msg))
    {δ_min : ℝ} (hδ : 0 < δ_min) (hdelay : ∀ a b h_s, δ_min ≤ delay a b h_s) (m : ℕ) :
    ∀ v, histLt (genEpochHist proto clocks delay H adv δ_min (m + 1) v)
        (clocks v (((m + 1 : ℕ) : ℝ) * δ_min)) =
      genEpochHist proto clocks delay H adv δ_min m v := by
  induction m with
  | zero =>
    intro v
    ext e
    have h01 : ((0 + 1 : ℕ) : ℝ) * δ_min = δ_min := by simp
    have h02 : ((0 + 2 : ℕ) : ℝ) * δ_min = 2 * δ_min := by norm_num
    have hstep : clocks v δ_min < clocks v (2 * δ_min) :=
      (clocks v).strictMonoOn_Ici (Set.mem_Ici.mpr (le_of_lt hδ))
        (Set.mem_Ici.mpr (by linarith)) (by linarith)
    simp only [mem_histLt_iff, genEpochHist, Set.mem_union, h01, h02]
    constructor
    · rintro ⟨⟨hadv | ⟨a, _, s, _, hdst, _, rfl⟩, _⟩, hlt⟩
      · exact ⟨hadv, hlt⟩
      · exfalso
        rw [← hdst] at hlt
        exact genDeliver_not_lt_step clocks delay hδ hdelay a s hlt
    · rintro ⟨hadv, hlt⟩
      exact ⟨⟨Or.inl hadv, hlt.trans hstep⟩, hlt⟩
  | succ m ih =>
    intro v
    have hstep : clocks v (((m + 2 : ℕ) : ℝ) * δ_min) <
        clocks v (((m + 3 : ℕ) : ℝ) * δ_min) :=
      (clocks v).strictMonoOn_Ici (Set.mem_Ici.mpr (by positivity))
        (Set.mem_Ici.mpr (by positivity)) (by push_cast; linarith)
    have heq_a : ∀ a : P,
        histLt (genEpochHist proto clocks delay H adv δ_min (m + 1) a)
          (clocks a (((m + 1 : ℕ) : ℝ) * δ_min)) =
        histLt (genEpochHist proto clocks delay H adv δ_min m a)
          (clocks a (((m + 1 : ℕ) : ℝ) * δ_min)) := by
      intro a
      rw [ih a]
      ext x
      simp only [mem_histLt_iff]
      exact ⟨fun hx ↦ ⟨hx, genEpochHist_lt proto clocks delay H adv δ_min m a hx⟩, fun hx ↦ hx.1⟩
    ext e
    simp only [mem_histLt_iff, genEpochHist, Set.mem_union]
    constructor
    · rintro ⟨⟨hadv | ⟨a, ha, s, hs, hdst, hne, rfl⟩, _⟩, hlt⟩
      · exact ⟨Or.inl hadv, hlt⟩
      · have hs0 := proto.sends_nonneg a _ s hs
        have hlt' : (genDeliver clocks delay a s).localTime <
            clocks s.dst (((m + 1 : ℕ) : ℝ) * δ_min + δ_min) := by
          rw [hdst]; convert hlt using 2; push_cast; ring
        have hslt := genDeliver_send_lt_of_recv_lt clocks delay hϑ hzero hδ hdelay hs0
          (by positivity) hlt'
        exact ⟨Or.inr ⟨a, ha, s, (proto.sends_causal_lt a _ _ _ (heq_a a) s hslt).mp hs,
          hdst, hne, rfl⟩, hlt⟩
    · rintro ⟨hadv | ⟨a, ha, s, hs, hdst, hne, rfl⟩, hlt⟩
      · exact ⟨⟨Or.inl hadv, hlt.trans hstep⟩, hlt⟩
      · have hs0 := proto.sends_nonneg a _ s hs
        have hlt' : (genDeliver clocks delay a s).localTime <
            clocks s.dst (((m + 1 : ℕ) : ℝ) * δ_min + δ_min) := by
          rw [hdst]; convert hlt using 2; push_cast; ring
        have hslt := genDeliver_send_lt_of_recv_lt clocks delay hϑ hzero hδ hdelay hs0
          (by positivity) hlt'
        exact ⟨⟨Or.inr ⟨a, ha, s, (proto.sends_causal_lt a _ _ _ (heq_a a) s hslt).mpr hs,
          hdst, hne, rfl⟩, hlt.trans hstep⟩, hlt⟩

private theorem genEpochHist_mono (hϑ : 0 < ϑ) (hzero : ∀ v, clocks v 0 = 0)
    (H : Finset P) (adv : P → Set (RecvEvent P Msg))
    {δ_min : ℝ} (hδ : 0 < δ_min) (hdelay : ∀ a b h_s, δ_min ≤ delay a b h_s)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (v : P) :
    genEpochHist proto clocks delay H adv δ_min m₁ v ⊆
      genEpochHist proto clocks delay H adv δ_min m₂ v := by
  induction hle with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    intro e he
    have hmem := ih he
    rw [← genEpochHist_succ_histLt proto clocks delay hϑ hzero H adv hδ hdelay _ v] at hmem
    exact (mem_histLt_iff.mp hmem).1

private theorem histLt_genExecHist_eq_epoch (hϑ : 0 < ϑ) (hzero : ∀ v, clocks v 0 = 0)
    (H : Finset P) (adv : P → Set (RecvEvent P Msg))
    {δ_min : ℝ} (hδ : 0 < δ_min) (hdelay : ∀ a b h_s, δ_min ≤ delay a b h_s)
    (m : ℕ) (v : P) :
    histLt (genExecHist proto clocks delay H adv δ_min v)
        (clocks v (((m + 1 : ℕ) : ℝ) * δ_min)) =
      genEpochHist proto clocks delay H adv δ_min m v := by
  ext e
  simp only [mem_histLt_iff, genExecHist, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨k, hk⟩, hlt⟩
    rcases le_total k m with hkm | hmk
    · exact genEpochHist_mono proto clocks delay hϑ hzero H adv hδ hdelay hkm v hk
    · induction hmk with
      | refl => exact hk
      | @step k' hmk' ih =>
        have hcast : ((m + 1 : ℕ) : ℝ) * δ_min ≤ ((k' + 1 : ℕ) : ℝ) * δ_min := by
          have : ((m + 1 : ℕ) : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right hmk' 1
          exact mul_le_mul_of_nonneg_right this (le_of_lt hδ)
        have hcle := (clocks v).monotoneOn_Ici (Set.mem_Ici.mpr (by positivity))
          (Set.mem_Ici.mpr (by positivity)) hcast
        have hk' : e ∈ histLt (genEpochHist proto clocks delay H adv δ_min (k' + 1) v)
            (clocks v (((k' + 1 : ℕ) : ℝ) * δ_min)) :=
          mem_histLt_iff.mpr ⟨hk, lt_of_lt_of_le hlt hcle⟩
        rw [genEpochHist_succ_histLt proto clocks delay hϑ hzero H adv hδ hdelay k' v] at hk'
        exact ih hk'
  · intro hm
    exact ⟨⟨m, hm⟩, genEpochHist_lt proto clocks delay H adv δ_min m v hm⟩

/-- **Exact fixpoint characterization of `genExecHist`**: a reception event `e` belongs to
`genExecHist ... v` iff either `e ∈ adv v` or `e` is delivered from an honest node `a ∈ H`. -/
theorem mem_genExecHist_iff (hϑ : 0 < ϑ) (hzero : ∀ v, clocks v 0 = 0)
    (H : Finset P) (adv : P → Set (RecvEvent P Msg))
    {δ_min : ℝ} (hδ : 0 < δ_min) (hdelay : ∀ a b h_s, δ_min ≤ delay a b h_s)
    (v : P) (e : RecvEvent P Msg) :
    e ∈ genExecHist proto clocks delay H adv δ_min v ↔
      e ∈ adv v ∨ e ∈ genHonestDeliveries proto clocks delay H
        (genExecHist proto clocks delay H adv δ_min) v := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, e.localTime < clocks v (((m + 1 : ℕ) : ℝ) * δ_min) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (e.localTime / δ_min)
    refine ⟨n, ?_⟩
    have h1 : e.localTime < ((n + 1 : ℕ) : ℝ) * δ_min := by
      have := (div_lt_iff₀ hδ).mp hn
      push_cast; linarith
    have h2 : ((n + 1 : ℕ) : ℝ) * δ_min ≤ clocks v (((n + 1 : ℕ) : ℝ) * δ_min) := by
      have := (clocks v).rate_lower' (le_refl 0) (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) * δ_min)
      rw [hzero v] at this; linarith
    linarith
  have hlt2 : e.localTime < clocks v (((m + 2 : ℕ) : ℝ) * δ_min) := by
    have hstep : clocks v (((m + 1 : ℕ) : ℝ) * δ_min) <
        clocks v (((m + 2 : ℕ) : ℝ) * δ_min) :=
      (clocks v).strictMonoOn_Ici (Set.mem_Ici.mpr (by positivity))
        (Set.mem_Ici.mpr (by positivity)) (by push_cast; linarith)
    exact hm.trans hstep
  have hmem_iff : e ∈ genExecHist proto clocks delay H adv δ_min v ↔
      e ∈ genEpochHist proto clocks delay H adv δ_min (m + 1) v := by
    rw [← histLt_genExecHist_eq_epoch proto clocks delay hϑ hzero H adv hδ hdelay (m + 1) v,
      mem_histLt_iff]
    exact ⟨fun h ↦ ⟨h, hlt2⟩, fun h ↦ h.1⟩
  rw [hmem_iff]
  simp only [genEpochHist, mem_histLt_iff, Set.mem_union, hlt2, and_true]
  have heq_a : ∀ a : P,
      histLt (genExecHist proto clocks delay H adv δ_min a)
        (clocks a (((m + 1 : ℕ) : ℝ) * δ_min)) =
      histLt (genEpochHist proto clocks delay H adv δ_min m a)
        (clocks a (((m + 1 : ℕ) : ℝ) * δ_min)) := by
    intro a
    rw [histLt_genExecHist_eq_epoch proto clocks delay hϑ hzero H adv hδ hdelay m a]
    ext x
    simp only [mem_histLt_iff]
    exact ⟨fun hx ↦ ⟨hx, genEpochHist_lt proto clocks delay H adv δ_min m a hx⟩, fun hx ↦ hx.1⟩
  constructor
  · rintro (hadv | ⟨a, ha, s, hs, hdst, hne, rfl⟩)
    · exact Or.inl hadv
    · right
      have hs0 := proto.sends_nonneg a _ s hs
      have hlt' : (genDeliver clocks delay a s).localTime <
          clocks s.dst (((m + 1 : ℕ) : ℝ) * δ_min + δ_min) := by
        rw [hdst]; convert hlt2 using 2; push_cast; ring
      have hslt := genDeliver_send_lt_of_recv_lt clocks delay hϑ hzero hδ hdelay hs0
        (by positivity) hlt'
      exact ⟨a, ha, s, (proto.sends_causal_lt a _ _ _ (heq_a a) s hslt).mpr hs, hdst, hne, rfl⟩
  · rintro (hadv | ⟨a, ha, s, hs, hdst, hne, rfl⟩)
    · exact Or.inl hadv
    · right
      have hs0 := proto.sends_nonneg a _ s hs
      have hlt' : (genDeliver clocks delay a s).localTime <
          clocks s.dst (((m + 1 : ℕ) : ℝ) * δ_min + δ_min) := by
        rw [hdst]; convert hlt2 using 2; push_cast; ring
      have hslt := genDeliver_send_lt_of_recv_lt clocks delay hϑ hzero hδ hdelay hs0
        (by positivity) hlt'
      exact ⟨a, ha, s, (proto.sends_causal_lt a _ _ _ (heq_a a) s hslt).mp hs, hdst, hne, rfl⟩

/-- **Uniqueness of the execution fixpoint on `H`**: any history profile `hists` satisfying the
honest-plus-faulty fixpoint equation on every `v ∈ H` agrees identically with `genExecHist` on
`H`. -/
theorem genExecHist_eq_of_fixpoint (hϑ : 0 < ϑ) (hzero : ∀ v, clocks v 0 = 0)
    (H : Finset P) (adv : P → Set (RecvEvent P Msg))
    {δ_min : ℝ} (hδ : 0 < δ_min) (hdelay : ∀ a b h_s, δ_min ≤ delay a b h_s)
    (hists : P → Set (RecvEvent P Msg))
    (hfix : ∀ v ∈ H, ∀ e : RecvEvent P Msg,
      e ∈ hists v ↔ e ∈ adv v ∨ e ∈ genHonestDeliveries proto clocks delay H hists v) :
    ∀ v ∈ H, hists v = genExecHist proto clocks delay H adv δ_min v := by
  have hepoch : ∀ m : ℕ, ∀ v ∈ H,
      histLt (hists v) (clocks v (((m + 1 : ℕ) : ℝ) * δ_min)) =
        genEpochHist proto clocks delay H adv δ_min m v := by
    intro m
    induction m with
    | zero =>
      intro v hv
      ext e
      have h01 : ((0 + 1 : ℕ) : ℝ) * δ_min = δ_min := by simp
      simp only [mem_histLt_iff, genEpochHist, h01, hfix v hv]
      constructor
      · rintro ⟨hadv | ⟨a, _, s, _, hdst, _, rfl⟩, hlt⟩
        · exact ⟨hadv, hlt⟩
        · exfalso
          rw [← hdst] at hlt
          exact genDeliver_not_lt_step clocks delay hδ hdelay a s hlt
      · rintro ⟨hadv, hlt⟩
        exact ⟨Or.inl hadv, hlt⟩
    | succ m ih =>
      intro v hv
      have heq_a : ∀ a ∈ H,
          histLt (hists a) (clocks a (((m + 1 : ℕ) : ℝ) * δ_min)) =
          histLt (genEpochHist proto clocks delay H adv δ_min m a)
            (clocks a (((m + 1 : ℕ) : ℝ) * δ_min)) := by
        intro a ha
        rw [ih a ha]
        ext x
        simp only [mem_histLt_iff]
        exact ⟨fun hx ↦ ⟨hx, genEpochHist_lt proto clocks delay H adv δ_min m a hx⟩, fun hx ↦ hx.1⟩
      ext e
      simp only [mem_histLt_iff, genEpochHist, Set.mem_union, hfix v hv]
      constructor
      · rintro ⟨hadv | ⟨a, ha, s, hs, hdst, hne, rfl⟩, hlt⟩
        · exact ⟨Or.inl hadv, hlt⟩
        · have hs0 := proto.sends_nonneg a _ s hs
          have hlt' : (genDeliver clocks delay a s).localTime <
              clocks s.dst (((m + 1 : ℕ) : ℝ) * δ_min + δ_min) := by
            rw [hdst]; convert hlt using 2; push_cast; ring
          have hslt := genDeliver_send_lt_of_recv_lt clocks delay hϑ hzero hδ hdelay hs0
            (by positivity) hlt'
          exact ⟨Or.inr ⟨a, ha, s, (proto.sends_causal_lt a _ _ _ (heq_a a ha) s hslt).mp hs,
            hdst, hne, rfl⟩, hlt⟩
      · rintro ⟨hadv | ⟨a, ha, s, hs, hdst, hne, rfl⟩, hlt⟩
        · exact ⟨Or.inl hadv, hlt⟩
        · have hs0 := proto.sends_nonneg a _ s hs
          have hlt' : (genDeliver clocks delay a s).localTime <
              clocks s.dst (((m + 1 : ℕ) : ℝ) * δ_min + δ_min) := by
            rw [hdst]; convert hlt using 2; push_cast; ring
          have hslt := genDeliver_send_lt_of_recv_lt clocks delay hϑ hzero hδ hdelay hs0
            (by positivity) hlt'
          exact ⟨Or.inr ⟨a, ha, s, (proto.sends_causal_lt a _ _ _ (heq_a a ha) s hslt).mpr hs,
            hdst, hne, rfl⟩, hlt⟩
  intro v hv
  ext e
  obtain ⟨m, hm⟩ : ∃ m : ℕ, e.localTime < clocks v (((m + 1 : ℕ) : ℝ) * δ_min) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (e.localTime / δ_min)
    refine ⟨n, ?_⟩
    have h1 : e.localTime < ((n + 1 : ℕ) : ℝ) * δ_min := by
      have := (div_lt_iff₀ hδ).mp hn
      push_cast; linarith
    have h2 : ((n + 1 : ℕ) : ℝ) * δ_min ≤ clocks v (((n + 1 : ℕ) : ℝ) * δ_min) := by
      have := (clocks v).rate_lower' (le_refl 0) (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) * δ_min)
      rw [hzero v] at this; linarith
    linarith
  have h1 := Set.ext_iff.mp (hepoch m v hv) e
  have h2 := Set.ext_iff.mp
    (histLt_genExecHist_eq_epoch proto clocks delay hϑ hzero H adv hδ hdelay m v) e
  simp only [mem_histLt_iff, hm, and_true] at h1 h2
  exact h1.trans h2.symm

end GeneralExecution

end Papers.arxiv_2203_02553

end
