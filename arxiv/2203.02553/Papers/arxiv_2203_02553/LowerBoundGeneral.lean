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
public import Papers.arxiv_2203_02553.LowerBound

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-`n` Skew Lower Bound Simulation and `n = 6, u = 0` Counterexample (`thm:lb`)

This module formalizes the general-`n` 3-block simulation reduction of Theorem `thm:lb`
(`main.tex:209-211`, `540`) and its sharp `u = 0` boundary counterexample:

- **3-block simulation** (`blockOf`, `blockSet`, `blockRep`, `blockSimProto`, `simClocks`,
  `simDelay`, `simAdv`, `simHist_eq_genExecHist`): reduces any `⌈n/3⌉`-secure `n`-node pulse
  synchronization protocol (`n ≥ 3`) to a `1`-secure `3`-node protocol whenever the simulated
  same-block delay `[d / ϑ, d]` lies within `[d - u, d]`, i.e., `(1 - 1 / ϑ) * d ≤ u`.
- **General-`n` Theorem `thm:lb`** (`thm_lb_general_det`, `thm_lb_general_rand`): proves
  `S ≥ 2 * uTilde / 3` (deterministic) and `E[S] ≥ 2 * uTilde / 3` (randomized) for all `n ≥ 3`
  under `(1 - 1 / ϑ) * d ≤ u`.
- **Sharpness counterexample for `n = 6, f = 2 = ⌈6/3⌉, u = 0`**
  (`zeroSkewPingPong6`, `counterexample_thm_lb_n6_u0`): when honest-link delay is exact (`u = 0`),
  a deterministic 3rd-PONG protocol achieves exact skew `0 < 2 * uTilde / 3` with period `2 * d`
  for arbitrary `1 < ϑ`, `0 < d`, `0 < uTilde ≤ d`, arbitrary clock profiles with `H_v(0) = 0`,
  and arbitrary Byzantine delivery schedules.
-/

public section

namespace Papers.arxiv_2203_02553

/-! ### General `n ≥ 3` 3-block simulation reduction (`main.tex:540`) -/

section ThreeBlockSimulation

/-- Canonical 3-block partition `v ↦ v mod 3` of `Fin n` (`main.tex:540`). -/
def blockOf (n : ℕ) (v : Fin n) : Fin 3 :=
  ⟨v.val % 3, Nat.mod_lt _ (by omega)⟩

/-- Block `b ∈ Fin 3` in the 3-block partition of `Fin n`. -/
def blockSet (n : ℕ) (b : Fin 3) : Finset (Fin n) :=
  Finset.univ.filter (fun v ↦ blockOf n v = b)

/-- Lexicographically first node in block `b` when `3 ≤ n`. -/
def blockRep {n : ℕ} (hn : 3 ≤ n) (b : Fin 3) : Fin n :=
  ⟨b.val, lt_of_lt_of_le b.isLt hn⟩

/-- `blockRep hn b` belongs to block `b`. -/
@[simp] theorem blockOf_blockRep {n : ℕ} (hn : 3 ≤ n) (b : Fin 3) :
    blockOf n (blockRep hn b) = b := by
  ext
  simp only [blockOf, blockRep]
  exact Nat.mod_eq_of_lt b.isLt

/-- Every block in the 3-block partition has size at most `thirdFaultBound n = ⌈n / 3⌉`. -/
theorem blockSet_card_le_thirdFaultBound (n : ℕ) (b : Fin 3) :
    (blockSet n b).card ≤ thirdFaultBound n := by
  have hle : (blockSet n b).card ≤ (Finset.range (thirdFaultBound n)).card := by
    refine Finset.card_le_card_of_injOn (fun v ↦ v.val / 3) ?_ ?_
    · intro v _
      simp only [Finset.mem_coe, Finset.mem_range]
      exact div_three_lt_thirdFaultBound v.isLt
    · intro v₁ hv₁ v₂ hv₂ hdiv
      dsimp only at hdiv
      simp only [Finset.mem_coe, blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      have hmod : v₁.val % 3 = v₂.val % 3 := by
        have := congrArg Fin.val (hv₁.trans hv₂.symm)
        simpa only [blockOf] using this
      ext
      omega
  simpa only [Finset.card_range] using hle

/-- The complement of `blockSet n i` is nonempty whenever `3 ≤ n`. -/
theorem blockHonest_nonempty {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) :
    (Finset.univ \ blockSet n i).Nonempty := by
  refine ⟨blockRep hn (i + 1), ?_⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, blockSet, Finset.mem_filter,
    blockOf_blockRep]
  fin_cases i <;> decide

/-- External cross-block receptions mapped from super-node `b`'s history `hist` to simulated node
`v` inside block `b`. -/
def blockExtRecv {n : ℕ} {Msg : Type*} (b : Fin 3)
    (hist : Set (RecvEvent (Fin 3) (Fin n × Fin n × Msg))) (v : Fin n) :
    Set (RecvEvent (Fin n) Msg) :=
  {e' | blockOf n v = b ∧ ∃ e ∈ hist, e.msg = (e'.src, v, e'.msg) ∧
    blockOf n e'.src = e.src ∧ e'.localTime = e.localTime ∧ e.src ≠ b}

/-- Internal same-block deliveries inside block `b` with constant local-clock delay `d`. -/
def blockIntDeliveries {n : ℕ} {Msg : Type*} (protoN : DetPulseProtocol (Fin n) Msg)
    (d : ℝ) (b : Fin 3) (hists : Fin n → Set (RecvEvent (Fin n) Msg)) (v : Fin n) :
    Set (RecvEvent (Fin n) Msg) :=
  {e' | blockOf n v = b ∧ ∃ a : Fin n, blockOf n a = b ∧
    ∃ s ∈ protoN.sends a (hists a), s.dst = v ∧ a ≠ v ∧
    e' = { localTime := s.localTime + d, src := a, msg := s.msg }}

/-- Local-time epoch `m` simulated reception history inside block `b`. -/
noncomputable def blockSimEpoch {n : ℕ} {Msg : Type*} (protoN : DetPulseProtocol (Fin n) Msg)
    (d : ℝ) (b : Fin 3) (hist : Set (RecvEvent (Fin 3) (Fin n × Fin n × Msg))) :
    ℕ → Fin n → Set (RecvEvent (Fin n) Msg)
  | 0, v => histLt (blockExtRecv b hist v) d
  | m + 1, v =>
    histLt (blockExtRecv b hist v ∪
      blockIntDeliveries protoN d b (blockSimEpoch protoN d b hist m) v)
      (((m + 2 : ℕ) : ℝ) * d)

/-- Full locally simulated reception history of node `v` inside super-node `b`. -/
noncomputable def blockSimHist {n : ℕ} {Msg : Type*} (protoN : DetPulseProtocol (Fin n) Msg)
    (d : ℝ) (b : Fin 3) (hist : Set (RecvEvent (Fin 3) (Fin n × Fin n × Msg))) (v : Fin n) :
    Set (RecvEvent (Fin n) Msg) :=
  ⋃ m : ℕ, blockSimEpoch protoN d b hist m v

private theorem blockSimEpoch_lt {n : ℕ} {Msg : Type*} (protoN : DetPulseProtocol (Fin n) Msg)
    (d : ℝ) (b : Fin 3) (hist : Set (RecvEvent (Fin 3) (Fin n × Fin n × Msg)))
    (m : ℕ) (v : Fin n) {e : RecvEvent (Fin n) Msg}
    (he : e ∈ blockSimEpoch protoN d b hist m v) :
    e.localTime < ((m + 1 : ℕ) : ℝ) * d := by
  cases m with
  | zero =>
    simp only [blockSimEpoch, mem_histLt_iff] at he
    simpa only [Nat.zero_add, Nat.cast_one, one_mul] using he.2
  | succ m =>
    simp only [blockSimEpoch, mem_histLt_iff] at he
    exact he.2

private theorem blockSimEpoch_succ_histLt {n : ℕ} {Msg : Type*}
    (protoN : DetPulseProtocol (Fin n) Msg) {d : ℝ} (hd : 0 < d) (b : Fin 3)
    (hist : Set (RecvEvent (Fin 3) (Fin n × Fin n × Msg))) (m : ℕ) :
    ∀ v, histLt (blockSimEpoch protoN d b hist (m + 1) v) (((m + 1 : ℕ) : ℝ) * d) =
      blockSimEpoch protoN d b hist m v := by
  induction m with
  | zero =>
    intro v
    ext e
    simp only [mem_histLt_iff, blockSimEpoch, Set.mem_union, Nat.zero_add, Nat.cast_one, one_mul]
    have h02 : ((0 + 2 : ℕ) : ℝ) * d = 2 * d := by norm_num
    rw [h02]
    constructor
    · rintro ⟨⟨hext | ⟨_, a, _, s, hs, _, _, rfl⟩, _⟩, hlt⟩
      · exact ⟨hext, hlt⟩
      · have hs0 := protoN.sends_nonneg a _ s hs
        linarith
    · rintro ⟨hext, hlt⟩
      exact ⟨⟨Or.inl hext, by linarith⟩, hlt⟩
  | succ m ih =>
    intro v
    have hstep : ((m + 2 : ℕ) : ℝ) * d < ((m + 3 : ℕ) : ℝ) * d := by push_cast; linarith
    have heq_a : ∀ a : Fin n,
        histLt (blockSimEpoch protoN d b hist (m + 1) a) (((m + 1 : ℕ) : ℝ) * d) =
        histLt (blockSimEpoch protoN d b hist m a) (((m + 1 : ℕ) : ℝ) * d) := by
      intro a
      rw [ih a]
      ext x
      simp only [mem_histLt_iff]
      exact ⟨fun hx ↦ ⟨hx, blockSimEpoch_lt protoN d b hist m a hx⟩, fun hx ↦ hx.1⟩
    ext e
    simp only [mem_histLt_iff, blockSimEpoch, Set.mem_union]
    constructor
    · rintro ⟨⟨hext | ⟨hv, a, ha, s, hs, hdst, hne, rfl⟩, _⟩, hlt⟩
      · exact ⟨Or.inl hext, hlt⟩
      · have hslt : s.localTime < ((m + 1 : ℕ) : ℝ) * d := by push_cast at hlt ⊢; linarith
        exact ⟨Or.inr ⟨hv, a, ha, s, (protoN.sends_causal_lt a _ _ _ (heq_a a) s hslt).mp hs,
          hdst, hne, rfl⟩, hlt⟩
    · rintro ⟨hext | ⟨hv, a, ha, s, hs, hdst, hne, rfl⟩, hlt⟩
      · exact ⟨⟨Or.inl hext, hlt.trans hstep⟩, hlt⟩
      · have hslt : s.localTime < ((m + 1 : ℕ) : ℝ) * d := by push_cast at hlt ⊢; linarith
        exact ⟨⟨Or.inr ⟨hv, a, ha, s, (protoN.sends_causal_lt a _ _ _ (heq_a a) s hslt).mpr hs,
          hdst, hne, rfl⟩, hlt.trans hstep⟩, hlt⟩

private theorem blockSimEpoch_mono {n : ℕ} {Msg : Type*} (protoN : DetPulseProtocol (Fin n) Msg)
    {d : ℝ} (hd : 0 < d) (b : Fin 3) (hist : Set (RecvEvent (Fin 3) (Fin n × Fin n × Msg)))
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (v : Fin n) :
    blockSimEpoch protoN d b hist m₁ v ⊆ blockSimEpoch protoN d b hist m₂ v := by
  induction hle with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    intro e he
    have hmem := ih he
    rw [← blockSimEpoch_succ_histLt protoN hd b hist _ v] at hmem
    exact (mem_histLt_iff.mp hmem).1

private theorem histLt_blockSimHist_eq_epoch {n : ℕ} {Msg : Type*}
    (protoN : DetPulseProtocol (Fin n) Msg) {d : ℝ} (hd : 0 < d) (b : Fin 3)
    (hist : Set (RecvEvent (Fin 3) (Fin n × Fin n × Msg))) (m : ℕ) (v : Fin n) :
    histLt (blockSimHist protoN d b hist v) (((m + 1 : ℕ) : ℝ) * d) =
      blockSimEpoch protoN d b hist m v := by
  ext e
  simp only [mem_histLt_iff, blockSimHist, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨k, hk⟩, hlt⟩
    rcases le_total k m with hkm | hmk
    · exact blockSimEpoch_mono protoN hd b hist hkm v hk
    · induction hmk with
      | refl => exact hk
      | @step k' hmk' ih =>
        have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right hmk' 1
        have hlt_k' : e.localTime < ((k' + 1 : ℕ) : ℝ) * d :=
          lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hcast (le_of_lt hd))
        have hk' : e ∈ histLt (blockSimEpoch protoN d b hist (k' + 1) v)
            (((k' + 1 : ℕ) : ℝ) * d) :=
          mem_histLt_iff.mpr ⟨hk, hlt_k'⟩
        rw [blockSimEpoch_succ_histLt protoN hd b hist k' v] at hk'
        exact ih hk'
  · intro hm
    exact ⟨⟨m, hm⟩, blockSimEpoch_lt protoN d b hist m v hm⟩

private theorem mem_blockSimHist_iff {n : ℕ} {Msg : Type*}
    (protoN : DetPulseProtocol (Fin n) Msg) {d : ℝ} (hd : 0 < d) (b : Fin 3)
    (hist : Set (RecvEvent (Fin 3) (Fin n × Fin n × Msg))) (v : Fin n)
    (e : RecvEvent (Fin n) Msg) :
    e ∈ blockSimHist protoN d b hist v ↔
      e ∈ blockExtRecv b hist v ∨
        e ∈ blockIntDeliveries protoN d b (blockSimHist protoN d b hist) v := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, e.localTime < ((m + 1 : ℕ) : ℝ) * d := by
    obtain ⟨k, hk⟩ := exists_nat_gt (e.localTime / d)
    refine ⟨k, ?_⟩
    have := (div_lt_iff₀ hd).mp hk
    push_cast; linarith
  have hlt2 : e.localTime < ((m + 2 : ℕ) : ℝ) * d := by push_cast at hm ⊢; linarith
  have hmem : e ∈ blockSimHist protoN d b hist v ↔ e ∈ blockSimEpoch protoN d b hist (m + 1) v := by
    rw [← histLt_blockSimHist_eq_epoch protoN hd b hist (m + 1) v, mem_histLt_iff]
    exact ⟨fun h ↦ ⟨h, hlt2⟩, fun h ↦ h.1⟩
  rw [hmem]
  simp only [blockSimEpoch, mem_histLt_iff, Set.mem_union, hlt2, and_true]
  have heq_a : ∀ a : Fin n,
      histLt (blockSimHist protoN d b hist a) (((m + 1 : ℕ) : ℝ) * d) =
      histLt (blockSimEpoch protoN d b hist m a) (((m + 1 : ℕ) : ℝ) * d) := by
    intro a
    rw [histLt_blockSimHist_eq_epoch protoN hd b hist m a]
    ext x
    simp only [mem_histLt_iff]
    exact ⟨fun hx ↦ ⟨hx, blockSimEpoch_lt protoN d b hist m a hx⟩, fun hx ↦ hx.1⟩
  constructor
  · rintro (hext | ⟨hv, a, ha, s, hs, hdst, hne, rfl⟩)
    · exact Or.inl hext
    · have hslt : s.localTime < ((m + 1 : ℕ) : ℝ) * d := by push_cast at hlt2 ⊢; linarith
      exact Or.inr ⟨hv, a, ha, s, (protoN.sends_causal_lt a _ _ _ (heq_a a) s hslt).mpr hs,
        hdst, hne, rfl⟩
  · rintro (hext | ⟨hv, a, ha, s, hs, hdst, hne, rfl⟩)
    · exact Or.inl hext
    · have hslt : s.localTime < ((m + 1 : ℕ) : ℝ) * d := by push_cast at hlt2 ⊢; linarith
      exact Or.inr ⟨hv, a, ha, s, (protoN.sends_causal_lt a _ _ _ (heq_a a) s hslt).mp hs,
        hdst, hne, rfl⟩

private theorem blockSimEpoch_causal_le {n : ℕ} {Msg : Type*}
    (protoN : DetPulseProtocol (Fin n) Msg) {d : ℝ} (hd : 0 < d) (b : Fin 3)
    (hist₁ hist₂ : Set (RecvEvent (Fin 3) (Fin n × Fin n × Msg))) (h : ℝ)
    (heq : histLe hist₁ h = histLe hist₂ h) (m : ℕ) :
    ∀ v, histLe (blockSimEpoch protoN d b hist₁ m v) h =
      histLe (blockSimEpoch protoN d b hist₂ m v) h := by
  have hext_iff : ∀ v (e' : RecvEvent (Fin n) Msg), e'.localTime ≤ h →
      (e' ∈ blockExtRecv b hist₁ v ↔ e' ∈ blockExtRecv b hist₂ v) := by
    intro v e' hle
    have hmem : ∀ e : RecvEvent (Fin 3) (Fin n × Fin n × Msg), e.localTime ≤ h →
        (e ∈ hist₁ ↔ e ∈ hist₂) := fun e he ↦ by
      have := Set.ext_iff.mp heq e
      simpa only [mem_histLe_iff, he, and_true] using this
    constructor
    · rintro ⟨hv, e, he1, hmsg, hsrc, htime, hne⟩
      exact ⟨hv, e, (hmem e (by linarith)).mp he1, hmsg, hsrc, htime, hne⟩
    · rintro ⟨hv, e, he2, hmsg, hsrc, htime, hne⟩
      exact ⟨hv, e, (hmem e (by linarith)).mpr he2, hmsg, hsrc, htime, hne⟩
  induction m with
  | zero =>
    intro v
    ext e'
    simp only [mem_histLe_iff, blockSimEpoch, mem_histLt_iff]
    constructor <;> rintro ⟨⟨hext, hlt⟩, hle⟩
    · exact ⟨⟨(hext_iff v e' hle).mp hext, hlt⟩, hle⟩
    · exact ⟨⟨(hext_iff v e' hle).mpr hext, hlt⟩, hle⟩
  | succ m ih =>
    intro v
    ext e'
    simp only [mem_histLe_iff, blockSimEpoch, mem_histLt_iff, Set.mem_union]
    constructor <;> rintro ⟨⟨hext | ⟨hv, a, ha, s, hs, hdst, hne, rfl⟩, hlt⟩, hle⟩
    · exact ⟨⟨Or.inl ((hext_iff v e' hle).mp hext), hlt⟩, hle⟩
    · exact ⟨⟨Or.inr ⟨hv, a, ha, s, (protoN.sends_causal a _ _ h (ih a) s (by linarith)).mp hs,
        hdst, hne, rfl⟩, hlt⟩, hle⟩
    · exact ⟨⟨Or.inl ((hext_iff v e' hle).mpr hext), hlt⟩, hle⟩
    · exact ⟨⟨Or.inr ⟨hv, a, ha, s, (protoN.sends_causal a _ _ h (ih a) s (by linarith)).mpr hs,
        hdst, hne, rfl⟩, hlt⟩, hle⟩

private theorem blockSimEpoch_causal_lt {n : ℕ} {Msg : Type*}
    (protoN : DetPulseProtocol (Fin n) Msg) {d : ℝ} (hd : 0 < d) (b : Fin 3)
    (hist₁ hist₂ : Set (RecvEvent (Fin 3) (Fin n × Fin n × Msg))) (h : ℝ)
    (heq : histLt hist₁ h = histLt hist₂ h) (m : ℕ) :
    ∀ v, histLt (blockSimEpoch protoN d b hist₁ m v) h =
      histLt (blockSimEpoch protoN d b hist₂ m v) h := by
  have hext_iff : ∀ v (e' : RecvEvent (Fin n) Msg), e'.localTime < h →
      (e' ∈ blockExtRecv b hist₁ v ↔ e' ∈ blockExtRecv b hist₂ v) := by
    intro v e' hlt
    have hmem : ∀ e : RecvEvent (Fin 3) (Fin n × Fin n × Msg), e.localTime < h →
        (e ∈ hist₁ ↔ e ∈ hist₂) := fun e he ↦ by
      have := Set.ext_iff.mp heq e
      simpa only [mem_histLt_iff, he, and_true] using this
    constructor
    · rintro ⟨hv, e, he1, hmsg, hsrc, htime, hne⟩
      exact ⟨hv, e, (hmem e (by linarith)).mp he1, hmsg, hsrc, htime, hne⟩
    · rintro ⟨hv, e, he2, hmsg, hsrc, htime, hne⟩
      exact ⟨hv, e, (hmem e (by linarith)).mpr he2, hmsg, hsrc, htime, hne⟩
  induction m with
  | zero =>
    intro v
    ext e'
    simp only [mem_histLt_iff, blockSimEpoch]
    constructor <;> rintro ⟨⟨hext, hlt1⟩, hlt2⟩
    · exact ⟨⟨(hext_iff v e' hlt2).mp hext, hlt1⟩, hlt2⟩
    · exact ⟨⟨(hext_iff v e' hlt2).mpr hext, hlt1⟩, hlt2⟩
  | succ m ih =>
    intro v
    ext e'
    simp only [mem_histLt_iff, blockSimEpoch, Set.mem_union]
    constructor <;> rintro ⟨⟨hext | ⟨hv, a, ha, s, hs, hdst, hne, rfl⟩, hlt1⟩, hlt2⟩
    · exact ⟨⟨Or.inl ((hext_iff v e' hlt2).mp hext), hlt1⟩, hlt2⟩
    · exact ⟨⟨Or.inr ⟨hv, a, ha, s, (protoN.sends_causal_lt a _ _ h (ih a) s (by linarith)).mp hs,
        hdst, hne, rfl⟩, hlt1⟩, hlt2⟩
    · exact ⟨⟨Or.inl ((hext_iff v e' hlt2).mpr hext), hlt1⟩, hlt2⟩
    · exact ⟨⟨Or.inr ⟨hv, a, ha, s, (protoN.sends_causal_lt a _ _ h (ih a) s (by linarith)).mpr hs,
        hdst, hne, rfl⟩, hlt1⟩, hlt2⟩

private theorem blockExtRecv_locallyFinite {n : ℕ} {Msg : Type*} (b : Fin 3)
    (hist : Set (RecvEvent (Fin 3) (Fin n × Fin n × Msg)))
    (hlf : LocallyFiniteRecv hist) (v : Fin n) :
    LocallyFiniteRecv (blockExtRecv b hist v) := by
  refine locallyFiniteRecv_of_forall_finite fun B ↦ ?_
  have hsub : histLe (blockExtRecv b hist v) B ⊆
      (fun e : RecvEvent (Fin 3) (Fin n × Fin n × Msg) ↦
        ({ localTime := e.localTime, src := e.msg.1, msg := e.msg.2.2 } : RecvEvent (Fin n) Msg)) ''
        histLe hist B := by
    intro e' he'
    rw [mem_histLe_iff] at he'
    rcases he' with ⟨⟨_, e, he, hmsg, _, htime, _⟩, hle⟩
    refine ⟨e, mem_histLe_iff.mpr ⟨he, by linarith⟩, ?_⟩
    ext <;> simp [hmsg, htime]
  exact ((hlf.finite_histLe B).image _).subset hsub

private theorem blockSimEpoch_finite {n : ℕ} {Msg : Type*}
    (protoN : DetPulseProtocol (Fin n) Msg) {d : ℝ} (hd : 0 < d) (b : Fin 3)
    (hist : Set (RecvEvent (Fin 3) (Fin n × Fin n × Msg)))
    (hlf : LocallyFiniteRecv hist) (m : ℕ) :
    ∀ v, (blockSimEpoch protoN d b hist m v).Finite := by
  induction m with
  | zero =>
    intro v
    exact ((blockExtRecv_locallyFinite b hist hlf v).finite_histLe d).subset fun _ hx ↦
      mem_histLe_iff.mpr ⟨(mem_histLt_iff.mp hx).1, le_of_lt (mem_histLt_iff.mp hx).2⟩
  | succ m ih =>
    intro v
    have hlf_m : ∀ a, LocallyFiniteRecv (blockSimEpoch protoN d b hist m a) :=
      fun a ↦ locallyFiniteRecv_of_forall_finite fun _ ↦
        (ih a).subset fun _ hx ↦ (mem_histLe_iff.mp hx).1
    have hExt : (histLt (blockExtRecv b hist v) (((m + 2 : ℕ) : ℝ) * d)).Finite :=
      ((blockExtRecv_locallyFinite b hist hlf v).finite_histLe (((m + 2 : ℕ) : ℝ) * d)).subset
        fun _ hx ↦ mem_histLe_iff.mpr ⟨(mem_histLt_iff.mp hx).1, le_of_lt (mem_histLt_iff.mp hx).2⟩
    have hInt : (histLt (blockIntDeliveries protoN d b (blockSimEpoch protoN d b hist m) v)
        (((m + 2 : ℕ) : ℝ) * d)).Finite := by
      have hsub : histLt (blockIntDeliveries protoN d b (blockSimEpoch protoN d b hist m) v)
          (((m + 2 : ℕ) : ℝ) * d) ⊆
          ⋃ a : Fin n,
            (fun s : SendEvent (Fin n) Msg ↦
              ({ localTime := s.localTime + d, src := a, msg := s.msg } :
                RecvEvent (Fin n) Msg)) ''
              {s ∈ protoN.sends a (blockSimEpoch protoN d b hist m a) |
                s.localTime ≤ ((m + 2 : ℕ) : ℝ) * d} := by
        intro e he
        rw [mem_histLt_iff] at he
        rcases he with ⟨⟨_, a, _, s, hs, _, _, rfl⟩, hlt⟩
        rw [Set.mem_iUnion]
        exact ⟨a, s, ⟨hs, by linarith⟩, rfl⟩
      refine (Set.finite_iUnion fun a ↦ ?_).subset hsub
      exact (protoN.sends_finite a _ (hlf_m a) _).image _
    refine (hExt.union hInt).subset ?_
    intro e he
    simp only [blockSimEpoch, mem_histLt_iff, Set.mem_union] at he
    rcases he with ⟨h1 | h2, hlt⟩
    · exact Or.inl (mem_histLt_iff.mpr ⟨h1, hlt⟩)
    · exact Or.inr (mem_histLt_iff.mpr ⟨h2, hlt⟩)

private theorem blockSimHist_locallyFinite {n : ℕ} {Msg : Type*}
    (protoN : DetPulseProtocol (Fin n) Msg) {d : ℝ} (hd : 0 < d) (b : Fin 3)
    (hist : Set (RecvEvent (Fin 3) (Fin n × Fin n × Msg)))
    (hlf : LocallyFiniteRecv hist) (v : Fin n) :
    LocallyFiniteRecv (blockSimHist protoN d b hist v) := by
  refine locallyFiniteRecv_of_forall_finite fun B ↦ ?_
  obtain ⟨m, hm⟩ : ∃ m : ℕ, B < ((m + 1 : ℕ) : ℝ) * d := by
    obtain ⟨k, hk⟩ := exists_nat_gt (B / d)
    refine ⟨k, ?_⟩
    have := (div_lt_iff₀ hd).mp hk
    push_cast; linarith
  refine (blockSimEpoch_finite protoN hd b hist hlf m v).subset ?_
  intro e he
  rw [mem_histLe_iff] at he
  rw [← histLt_blockSimHist_eq_epoch protoN hd b hist m v, mem_histLt_iff]
  exact ⟨he.1, lt_of_le_of_lt he.2 hm⟩

/-- **3-block simulated protocol (`main.tex:540`)**: given an `n`-node deterministic protocol
`protoN` (`n ≥ 3`), super-node `b ∈ Fin 3` simulates all nodes in `blockSet n b` locally using its
own hardware clock (delivering internal messages after local time `d`), forwards cross-block
messages, and outputs the pulses of `blockRep hn b`. -/
noncomputable def blockSimProto {n : ℕ} {Msg : Type*} (hn : 3 ≤ n) (d : ℝ) (hd : 0 < d)
    (protoN : DetPulseProtocol (Fin n) Msg) :
    DetPulseProtocol (Fin 3) (Fin n × Fin n × Msg) where
  sends b hist :=
    {s3 | ∃ a : Fin n, blockOf n a = b ∧
      ∃ s ∈ protoN.sends a (blockSimHist protoN d b hist a),
        blockOf n s.dst ≠ b ∧
        s3 = { localTime := s.localTime, dst := blockOf n s.dst, msg := (a, s.dst, s.msg) }}
  pulseLocalTime b hist r :=
    protoN.pulseLocalTime (blockRep hn b) (blockSimHist protoN d b hist (blockRep hn b)) r
  sends_nonneg b hist s3 hs3 := by
    rcases hs3 with ⟨a, _, s, hs, _, rfl⟩
    exact protoN.sends_nonneg a _ s hs
  pulse_nonneg b hist r := protoN.pulse_nonneg _ _ r
  sends_causal b hist₁ hist₂ h heq s3 hs3 := by
    have hsim : ∀ a, histLe (blockSimHist protoN d b hist₁ a) h =
        histLe (blockSimHist protoN d b hist₂ a) h := by
      intro a
      ext e'
      simp only [mem_histLe_iff, blockSimHist, Set.mem_iUnion]
      constructor <;> rintro ⟨⟨m, hm⟩, hle⟩
      · have h1 := Set.ext_iff.mp (blockSimEpoch_causal_le protoN hd b hist₁ hist₂ h heq m a) e'
        simp only [mem_histLe_iff, hle, and_true] at h1
        exact ⟨⟨m, h1.mp hm⟩, hle⟩
      · have h1 := Set.ext_iff.mp (blockSimEpoch_causal_le protoN hd b hist₁ hist₂ h heq m a) e'
        simp only [mem_histLe_iff, hle, and_true] at h1
        exact ⟨⟨m, h1.mpr hm⟩, hle⟩
    constructor
    · rintro ⟨a, ha, s, hs, hdst, rfl⟩
      exact ⟨a, ha, s, (protoN.sends_causal a _ _ h (hsim a) s hs3).mp hs, hdst, rfl⟩
    · rintro ⟨a, ha, s, hs, hdst, rfl⟩
      exact ⟨a, ha, s, (protoN.sends_causal a _ _ h (hsim a) s hs3).mpr hs, hdst, rfl⟩
  sends_causal_lt b hist₁ hist₂ h heq s3 hs3 := by
    have hsim : ∀ a, histLt (blockSimHist protoN d b hist₁ a) h =
        histLt (blockSimHist protoN d b hist₂ a) h := by
      intro a
      ext e'
      simp only [mem_histLt_iff, blockSimHist, Set.mem_iUnion]
      constructor <;> rintro ⟨⟨m, hm⟩, hlt⟩
      · have h1 := Set.ext_iff.mp (blockSimEpoch_causal_lt protoN hd b hist₁ hist₂ h heq m a) e'
        simp only [mem_histLt_iff, hlt, and_true] at h1
        exact ⟨⟨m, h1.mp hm⟩, hlt⟩
      · have h1 := Set.ext_iff.mp (blockSimEpoch_causal_lt protoN hd b hist₁ hist₂ h heq m a) e'
        simp only [mem_histLt_iff, hlt, and_true] at h1
        exact ⟨⟨m, h1.mpr hm⟩, hlt⟩
    constructor
    · rintro ⟨a, ha, s, hs, hdst, rfl⟩
      exact ⟨a, ha, s, (protoN.sends_causal_lt a _ _ h (hsim a) s hs3).mp hs, hdst, rfl⟩
    · rintro ⟨a, ha, s, hs, hdst, rfl⟩
      exact ⟨a, ha, s, (protoN.sends_causal_lt a _ _ h (hsim a) s hs3).mpr hs, hdst, rfl⟩
  sends_finite b hist hlf B := by
    have hsub : {s3 | (∃ a : Fin n, blockOf n a = b ∧
        ∃ s ∈ protoN.sends a (blockSimHist protoN d b hist a),
          blockOf n s.dst ≠ b ∧
          s3 = { localTime := s.localTime, dst := blockOf n s.dst, msg := (a, s.dst, s.msg) }) ∧
        s3.localTime ≤ B} ⊆
        ⋃ a : Fin n,
          (fun s : SendEvent (Fin n) Msg ↦
            ({ localTime := s.localTime, dst := blockOf n s.dst, msg := (a, s.dst, s.msg) } :
              SendEvent (Fin 3) (Fin n × Fin n × Msg))) ''
            {s ∈ protoN.sends a (blockSimHist protoN d b hist a) | s.localTime ≤ B} := by
      rintro s3 ⟨⟨a, _, s, hs, _, rfl⟩, hle⟩
      rw [Set.mem_iUnion]
      exact ⟨a, s, ⟨hs, hle⟩, rfl⟩
    refine (Set.finite_iUnion fun a ↦ ?_).subset hsub
    exact (protoN.sends_finite a _ (blockSimHist_locallyFinite protoN hd b hist hlf a) B).image _

/-- Hardware clocks induced on `Fin n` by assigning block `b`'s Property `P` clock to every node
in `blockSet n b`. -/
noncomputable def simClocks (n : ℕ) (ϑ uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde)
    (i : Fin 3) (v : Fin n) : HardwareClock ϑ :=
  lbClock ϑ uTilde (le_of_lt hϑ) hu0 i (blockOf n v)

/-- Evaluation equation for `simClocks`. -/
theorem simClocks_eq (n : ℕ) (ϑ uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde)
    (i : Fin 3) (v : Fin n) :
    simClocks n ϑ uTilde hϑ hu0 i v = lbClock ϑ uTilde (le_of_lt hϑ) hu0 i (blockOf n v) := by
  rfl

/-- Real-time honest-link delay induced by the 3-block simulation: cross-block messages have real
delay `d`, while same-block messages delivered after local duration `d` have real delay in
`[d / ϑ, d]`. -/
noncomputable def simDelay (n : ℕ) (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde)
    (i : Fin 3) (a b : Fin n) (h_s : ℝ) : ℝ :=
  if blockOf n a = blockOf n b then
    (simClocks n ϑ uTilde hϑ hu0 i a).inv (max h_s 0 + d) -
      (simClocks n ϑ uTilde hϑ hu0 i a).inv (max h_s 0)
  else
    d

/-- Every simulated honest-link delay lies in `[d / ϑ, d]`. -/
theorem simDelay_bounds (n : ℕ) {ϑ d uTilde : ℝ} (hϑ : 1 < ϑ) (hd : 0 < d) (hu0 : 0 ≤ uTilde)
    (i : Fin 3) (a b : Fin n) (h_s : ℝ) :
    d / ϑ ≤ simDelay n ϑ d uTilde hϑ hu0 i a b h_s ∧
    simDelay n ϑ d uTilde hϑ hu0 i a b h_s ≤ d := by
  have hϑ0 : 0 < ϑ := by linarith
  unfold simDelay
  split_ifs with hblk
  · have h0 : simClocks n ϑ uTilde hϑ hu0 i a 0 ≤ max h_s 0 := by
      simp only [simClocks, lbClock_zero]
      exact le_max_right h_s 0
    have hlo := (simClocks n ϑ uTilde hϑ hu0 i a).div_le_inv_sub hϑ0 h0
      (by linarith : max h_s 0 ≤ max h_s 0 + d)
    have hhi := (simClocks n ϑ uTilde hϑ hu0 i a).inv_sub_le hϑ0 h0
      (by linarith : max h_s 0 ≤ max h_s 0 + d)
    have hsub : max h_s 0 + d - max h_s 0 = d := by ring
    rw [hsub] at hlo hhi
    exact ⟨hlo, hhi⟩
  · have hdiv : d / ϑ ≤ d := (div_le_iff₀ hϑ0).mpr (by nlinarith)
    exact ⟨hdiv, le_refl d⟩

/-- Whenever `(1 - 1 / ϑ) * d ≤ u`, every simulated honest-link delay lies in `[d - u, d]`. -/
theorem simDelay_mem_Icc (n : ℕ) {ϑ d u uTilde : ℝ} (hϑ : 1 < ϑ) (hd : 0 < d) (hu0 : 0 ≤ uTilde)
    (h_sim : (1 - 1 / ϑ) * d ≤ u) (i : Fin 3) (a b : Fin n) (h_s : ℝ) :
    d - u ≤ simDelay n ϑ d uTilde hϑ hu0 i a b h_s ∧
    simDelay n ϑ d uTilde hϑ hu0 i a b h_s ≤ d := by
  have hϑ0 : 0 < ϑ := by linarith
  have hdu : d - u ≤ d / ϑ := by
    have : d - d / ϑ = (1 - 1 / ϑ) * d := by field_simp
    linarith
  obtain ⟨hlo, hhi⟩ := simDelay_bounds n hϑ hd hu0 i a b h_s
  exact ⟨hdu.trans hlo, hhi⟩

/-- Faulty reception schedule on `Fin n` induced by a 3-node faulty schedule `adv3`. -/
def simAdv {n : ℕ} {Msg : Type*} (i : Fin 3)
    (adv3 : FaultySchedule (Fin n × Fin n × Msg)) (v : Fin n) : Set (RecvEvent (Fin n) Msg) :=
  {e' | ∃ e ∈ adv3 (blockOf n v), e.msg = (e'.src, v, e'.msg) ∧
    blockOf n e'.src = i ∧ e'.localTime = e.localTime}

/-- Every event in `simAdv i adv3` has sender in `blockSet n i`, nonnegative local time, and
forms a locally finite schedule whenever `adv3` is valid. -/
theorem simAdv_valid {n : ℕ} {Msg : Type*} {i : Fin 3}
    {adv3 : FaultySchedule (Fin n × Fin n × Msg)} (hval : ValidFaultySchedule i adv3) :
    (∀ v, ∀ e' ∈ simAdv i adv3 v, e'.src ∈ blockSet n i ∧ 0 ≤ e'.localTime) ∧
    (∀ v, LocallyFiniteRecv (simAdv i adv3 v)) := by
  refine ⟨?_, ?_⟩
  · intro v e' ⟨e, he, _, hblk, htime⟩
    refine ⟨?_, ?_⟩
    · simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, hblk]
    · rw [htime]; exact hval.nonneg (blockOf n v) e he
  · intro v
    refine locallyFiniteRecv_of_forall_finite fun B ↦ ?_
    have hsub : histLe (simAdv i adv3 v) B ⊆
        (fun e : RecvEvent (Fin 3) (Fin n × Fin n × Msg) ↦
          ({ localTime := e.localTime, src := e.msg.1, msg := e.msg.2.2 } :
            RecvEvent (Fin n) Msg)) ''
          histLe (adv3 (blockOf n v)) B := by
      intro e' he'
      rw [mem_histLe_iff] at he'
      rcases he' with ⟨⟨e, he, hmsg, _, htime⟩, hle⟩
      refine ⟨e, mem_histLe_iff.mpr ⟨he, by linarith⟩, ?_⟩
      ext <;> simp [hmsg, htime]
    exact (((hval.locallyFinite (blockOf n v)).finite_histLe B).image _).subset hsub

/-- **Simulation equivalence**: for every honest node `v ∈ univ \ blockSet n i`, the locally
simulated history inside super-node `blockOf n v` in `Ex^i` of `blockSimProto` equals the exact
`n`-node execution history `genExecHist` of `protoN`. -/
theorem simHist_eq_genExecHist {n : ℕ} {Msg : Type*} (hn : 3 ≤ n)
    (protoN : DetPulseProtocol (Fin n) Msg)
    {ϑ d uTilde : ℝ} (hϑ : 1 < ϑ) (hd : 0 < d) (hu0 : 0 ≤ uTilde) (hud : uTilde ≤ d)
    (i : Fin 3) (adv3 : FaultySchedule (Fin n × Fin n × Msg)) (hval : ValidFaultySchedule i adv3) :
    let H := Finset.univ \ blockSet n i
    let proto3 := blockSimProto hn d hd protoN
    ∀ v ∈ H,
      blockSimHist protoN d (blockOf n v)
        (lbExecHist proto3 ϑ d uTilde hϑ hu0 i adv3 (blockOf n v)) v =
      genExecHist protoN (simClocks n ϑ uTilde hϑ hu0 i) (simDelay n ϑ d uTilde hϑ hu0 i)
        H (simAdv i adv3) (d / ϑ) v := by
  intro H proto3
  have hϑ0 : 0 < ϑ := by linarith
  have hδ : 0 < d / ϑ := div_pos hd hϑ0
  have hzero : ∀ v : Fin n, simClocks n ϑ uTilde hϑ hu0 i v 0 = 0 :=
    fun v ↦ lbClock_zero ϑ uTilde (le_of_lt hϑ) hu0 i (blockOf n v)
  have hdelay : ∀ a b h_s, d / ϑ ≤ simDelay n ϑ d uTilde hϑ hu0 i a b h_s :=
    fun a b h_s ↦ (simDelay_bounds n hϑ hd hu0 i a b h_s).1
  let histsN : Fin n → Set (RecvEvent (Fin n) Msg) := fun v ↦
    blockSimHist protoN d (blockOf n v)
      (lbExecHist proto3 ϑ d uTilde hϑ hu0 i adv3 (blockOf n v)) v
  refine genExecHist_eq_of_fixpoint protoN (simClocks n ϑ uTilde hϑ hu0 i)
    (simDelay n ϑ d uTilde hϑ hu0 i) hϑ0 hzero H (simAdv i adv3) hδ hdelay histsN ?_
  intro v hv e'
  have hv_ne : blockOf n v ≠ i := by
    simp only [H, Finset.mem_sdiff, Finset.mem_univ, true_and, blockSet, Finset.mem_filter] at hv
    exact hv
  have hmem_H : ∀ a : Fin n, a ∈ H ↔ blockOf n a ≠ i := fun a ↦ by
    simp only [H, Finset.mem_sdiff, Finset.mem_univ, true_and, blockSet, Finset.mem_filter]
  have hfix_sim := mem_blockSimHist_iff protoN hd (blockOf n v)
    (lbExecHist proto3 ϑ d uTilde hϑ hu0 i adv3 (blockOf n v)) v e'
  change e' ∈ histsN v ↔ _
  rw [hfix_sim, mem_genHonestDeliveries_iff]
  constructor
  · rintro (⟨_, e, he, hmsg, hsrc, htime, _⟩ | ⟨_, a, ha_blk, s, hs, hdst, hne_av, rfl⟩)
    · rw [mem_lbExecHist_iff proto3 ϑ d uTilde hϑ hu0 hd hud] at he
      rcases he with hadv | hhon
      · left
        have he_src : e.src = i := hval.src_eq (blockOf n v) e hadv
        exact ⟨e, hadv, hmsg, by rw [hsrc, he_src], htime⟩
      · right
        rw [mem_lbHonestDeliveries_iff] at hhon
        rcases hhon with ⟨b', hb', s3, hs3, hdst3, hne3, heq3⟩
        rcases hs3 with ⟨a, ha_blk, s, hs_n, _, hs3_eq⟩
        have ha_mem : a ∈ H := (hmem_H a).mpr (by rw [ha_blk]; exact mem_lbHonest_iff.mp hb')
        have hmsg' : (a, s.dst, s.msg) = (e'.src, v, e'.msg) := by
          have := congrArg RecvEvent.msg heq3
          rw [lbDeliver_msg, hs3_eq] at this
          exact this.symm.trans hmsg
        rcases Prod.mk.inj hmsg' with ⟨ha_eq, hrest⟩
        rcases Prod.mk.inj hrest with ⟨hv_eq, hmsg_eq⟩
        have ha_ne_v : a ≠ v := by
          intro h
          rw [h] at ha_blk
          exact hne3 ha_blk.symm
        refine ⟨a, ha_mem, s, ?_, hv_eq, ha_ne_v, ?_⟩
        · simpa only [histsN, ha_blk] using hs_n
        · refine RecvEvent.ext ?_ ?_ ?_
          · simp only [genDeliver_localTime, simDelay, simClocks, ha_blk, hv_eq, hne3, ↓reduceIte]
            have hloc3 := congrArg RecvEvent.localTime heq3
            rw [lbDeliver_localTime, hs3_eq] at hloc3
            simpa only [hv_eq] using htime.trans hloc3
          · simp only [genDeliver_src]; exact ha_eq.symm
          · simp only [genDeliver_msg]; exact hmsg_eq.symm
    · right
      have ha_mem : a ∈ H := (hmem_H a).mpr (by rw [ha_blk]; exact hv_ne)
      refine ⟨a, ha_mem, s, ?_, hdst, hne_av, ?_⟩
      · simpa only [histsN, ha_blk] using hs
      · have hs0 := protoN.sends_nonneg a _ s hs
        have hmax : max s.localTime 0 = s.localTime := max_eq_left hs0
        have hblk_eq : blockOf n a = blockOf n s.dst := by rw [hdst, ha_blk]
        refine RecvEvent.ext ?_ ?_ ?_
        · simp only [genDeliver_localTime, simDelay, hblk_eq, ↓reduceIte, hmax, add_sub_cancel]
          have hclk_eq : simClocks n ϑ uTilde hϑ hu0 i s.dst =
              simClocks n ϑ uTilde hϑ hu0 i a := by
            simp only [simClocks, hblk_eq]
          rw [hclk_eq]
          symm
          exact (simClocks n ϑ uTilde hϑ hu0 i a).apply_inv hϑ0 (by rw [hzero a]; linarith)
        · simp only [genDeliver_src]
        · simp only [genDeliver_msg]
  · rintro (⟨e, hadv, hmsg, hblk_src, htime⟩ | ⟨a, ha_mem, s, hs, hdst, hne_av, rfl⟩)
    · left
      have he_src : e.src = i := hval.src_eq (blockOf n v) e hadv
      refine ⟨rfl, e, ?_, hmsg, by rw [hblk_src, he_src], htime, by rw [he_src]; exact hv_ne.symm⟩
      rw [mem_lbExecHist_iff proto3 ϑ d uTilde hϑ hu0 hd hud]
      exact Or.inl hadv
    · by_cases hblk : blockOf n a = blockOf n v
      · right
        have hs0 := protoN.sends_nonneg a _ s hs
        have hmax : max s.localTime 0 = s.localTime := max_eq_left hs0
        have hblk_s : blockOf n a = blockOf n s.dst := by rw [hdst, hblk]
        refine ⟨rfl, a, hblk, s, ?_, hdst, hne_av, ?_⟩
        · simpa only [histsN, hblk] using hs
        · refine RecvEvent.ext ?_ ?_ ?_
          · simp only [genDeliver_localTime, simDelay, hblk_s, ↓reduceIte, hmax, add_sub_cancel]
            have hclk_eq : simClocks n ϑ uTilde hϑ hu0 i s.dst =
                simClocks n ϑ uTilde hϑ hu0 i a := by
              simp only [simClocks, hblk_s]
            rw [hclk_eq]
            exact (simClocks n ϑ uTilde hϑ hu0 i a).apply_inv hϑ0 (by rw [hzero a]; linarith)
          · simp only [genDeliver_src]
          · simp only [genDeliver_msg]
      · left
        let s3 : SendEvent (Fin 3) (Fin n × Fin n × Msg) :=
          { localTime := s.localTime, dst := blockOf n s.dst, msg := (a, s.dst, s.msg) }
        let e : RecvEvent (Fin 3) (Fin n × Fin n × Msg) :=
          lbDeliver ϑ d uTilde hϑ hu0 i (blockOf n a) s3
        have hs3_mem : s3 ∈ proto3.sends (blockOf n a)
            (lbExecHist proto3 ϑ d uTilde hϑ hu0 i adv3 (blockOf n a)) :=
          ⟨a, rfl, s, hs, by rw [hdst]; exact Ne.symm hblk, rfl⟩
        have he_mem : e ∈ lbExecHist proto3 ϑ d uTilde hϑ hu0 i adv3 (blockOf n v) := by
          rw [mem_lbExecHist_iff proto3 ϑ d uTilde hϑ hu0 hd hud]
          right
          rw [mem_lbHonestDeliveries_iff]
          exact ⟨blockOf n a, mem_lbHonest_iff.mpr ((hmem_H a).mp ha_mem), s3, hs3_mem,
            by simp only [s3, hdst], hblk, rfl⟩
        refine ⟨rfl, e, he_mem, ?_, ?_, ?_, ?_⟩
        · simp only [e, lbDeliver_msg, s3, genDeliver_src, genDeliver_msg, hdst]
        · simp only [e, lbDeliver_src, genDeliver_src]
        · have hblk_s : blockOf n a ≠ blockOf n s.dst := by rw [hdst]; exact hblk
          simp only [e, lbDeliver_localTime, s3, genDeliver_localTime, simDelay, hblk_s,
            ↓reduceIte, simClocks]
        · simp only [e, lbDeliver_src]; exact hblk

private theorem blockSim_isPulseSync {n : ℕ} {Msg : Type*} (hn : 3 ≤ n)
    (protoN : DetPulseProtocol (Fin n) Msg)
    {ϑ d uTilde : ℝ} (hϑ : 1 < ϑ) (hd : 0 < d) (hu0 : 0 ≤ uTilde) (hud : uTilde ≤ d)
    (i : Fin 3) {S Pmin Pmax : ℝ}
    (hsync_i :
      let H := Finset.univ \ blockSet n i
      let adv3 := lbLimitAdv (blockSimProto hn d hd protoN) ϑ d uTilde hϑ hu0 i
      IsPulseSyncSchedule H (blockHonest_nonempty hn i) S Pmin Pmax
        (genPulseRealTime protoN (simClocks n ϑ uTilde hϑ hu0 i)
          (simDelay n ϑ d uTilde hϑ hu0 i) H (simAdv i adv3) (d / ϑ))) :
    let proto3 := blockSimProto hn d hd protoN
    IsPulseSyncSchedule (lbHonest i) (lbHonest_nonempty i) S Pmin Pmax
      (lbPulseRealTime proto3 ϑ d uTilde hϑ hu0 i (lbLimitAdv proto3 ϑ d uTilde hϑ hu0 i)) := by
  let proto3 := blockSimProto hn d hd protoN
  have hval := lbLimitAdv_valid proto3 ϑ d uTilde hϑ hu0 hd hud i
  let H := Finset.univ \ blockSet n i
  let adv3 := lbLimitAdv proto3 ϑ d uTilde hϑ hu0 i
  have hrep_mem : ∀ b ∈ lbHonest i, blockRep hn b ∈ H := by
    intro b hb
    simp only [H, Finset.mem_sdiff, Finset.mem_univ, true_and, blockSet, Finset.mem_filter,
      blockOf_blockRep]
    exact mem_lbHonest_iff.mp hb
  let pN : Fin n → ℕ → ℝ := genPulseRealTime protoN (simClocks n ϑ uTilde hϑ hu0 i)
    (simDelay n ϑ d uTilde hϑ hu0 i) H (simAdv i adv3) (d / ϑ)
  have hpulse_eq : ∀ b ∈ lbHonest i, ∀ r : ℕ,
      lbPulseRealTime proto3 ϑ d uTilde hϑ hu0 i adv3 b r = pN (blockRep hn b) r := by
    intro b hb r
    have hsim_v := simHist_eq_genExecHist hn protoN hϑ hd hu0 hud i adv3 hval
      (blockRep hn b) (hrep_mem b hb)
    simp only [blockOf_blockRep] at hsim_v
    simp only [pN]
    rw [lbPulseRealTime_eq, genPulseRealTime_eq]
    change (lbClock ϑ uTilde (le_of_lt hϑ) hu0 i b).inv
        (protoN.pulseLocalTime (blockRep hn b)
          (blockSimHist protoN d b (lbExecHist proto3 ϑ d uTilde hϑ hu0 i adv3 b) (blockRep hn b))
          r) =
      (simClocks n ϑ uTilde hϑ hu0 i (blockRep hn b)).inv
        (protoN.pulseLocalTime (blockRep hn b)
          (genExecHist protoN (simClocks n ϑ uTilde hϑ hu0 i) (simDelay n ϑ d uTilde hϑ hu0 i)
            H (simAdv i adv3) (d / ϑ) (blockRep hn b)) r)
    simp only [simClocks, blockOf_blockRep]
    rw [hsim_v]
  refine ⟨?_, ?_, hsync_i.min_period_pos, ?_, ?_⟩
  · intro b hb r
    rw [hpulse_eq b hb r]
    exact hsync_i.nonneg (blockRep hn b) (hrep_mem b hb) r
  · intro r
    rw [spread_le_iff]
    intro b₁ hb₁ b₂ hb₂
    rw [hpulse_eq b₁ hb₁ r, hpulse_eq b₂ hb₂ r]
    exact (sub_le_spread H (blockHonest_nonempty hn i) (fun v ↦ pN v r)
      (hrep_mem b₁ hb₁) (hrep_mem b₂ hb₂)).trans (hsync_i.skew_bound r)
  · intro r
    have hmin_le : honestMin H (blockHonest_nonempty hn i) (fun v ↦ pN v (r + 1)) ≤
        honestMin (lbHonest i) (lbHonest_nonempty i)
          (fun b ↦ lbPulseRealTime proto3 ϑ d uTilde hϑ hu0 i adv3 b (r + 1)) := by
      refine le_honestMin fun b hb ↦ ?_
      rw [hpulse_eq b hb (r + 1)]
      exact honestMin_le H (blockHonest_nonempty hn i) (fun v ↦ pN v (r + 1)) (hrep_mem b hb)
    have hmax_le : honestMax (lbHonest i) (lbHonest_nonempty i)
        (fun b ↦ lbPulseRealTime proto3 ϑ d uTilde hϑ hu0 i adv3 b r) ≤
        honestMax H (blockHonest_nonempty hn i) (fun v ↦ pN v r) := by
      refine honestMax_le fun b hb ↦ ?_
      rw [hpulse_eq b hb r]
      exact le_honestMax H (blockHonest_nonempty hn i) (fun v ↦ pN v r) (hrep_mem b hb)
    linarith [hsync_i.min_period r]
  · intro r
    have hmax_le : honestMax (lbHonest i) (lbHonest_nonempty i)
        (fun b ↦ lbPulseRealTime proto3 ϑ d uTilde hϑ hu0 i adv3 b (r + 1)) ≤
        honestMax H (blockHonest_nonempty hn i) (fun v ↦ pN v (r + 1)) := by
      refine honestMax_le fun b hb ↦ ?_
      rw [hpulse_eq b hb (r + 1)]
      exact le_honestMax H (blockHonest_nonempty hn i) (fun v ↦ pN v (r + 1)) (hrep_mem b hb)
    have hmin_le : honestMin H (blockHonest_nonempty hn i) (fun v ↦ pN v r) ≤
        honestMin (lbHonest i) (lbHonest_nonempty i)
          (fun b ↦ lbPulseRealTime proto3 ϑ d uTilde hϑ hu0 i adv3 b r) := by
      refine le_honestMin fun b hb ↦ ?_
      rw [hpulse_eq b hb r]
      exact honestMin_le H (blockHonest_nonempty hn i) (fun v ↦ pN v r) (hrep_mem b hb)
    linarith [hsync_i.max_period r]

/-- **Theorem `thm:lb` for general `n ≥ 3, f = ⌈n/3⌉`, deterministic case (`main.tex:209-211`,
`540`)**: under the internal-simulation delay condition `(1 - 1 / ϑ) * d ≤ u` (so simulated
same-block delays `[d / ϑ, d]` lie within the honest-link uncertainty band `[d - u, d]`), every
`⌈n/3⌉`-secure deterministic pulse synchronization protocol on `n ≥ 3` nodes that synchronizes
across all admissible honest-link delay functions in `[d - u, d]` has worst-case skew
`S ≥ 2 * uTilde / 3`. -/
theorem thm_lb_general_det {n : ℕ} {Msg : Type*} (hn : 3 ≤ n)
    (protoN : DetPulseProtocol (Fin n) Msg)
    {ϑ d u uTilde : ℝ} (hϑ : 1 < ϑ) (hd : 0 < d) (hu0 : 0 ≤ uTilde) (hud : uTilde ≤ d)
    (h_sim : (1 - 1 / ϑ) * d ≤ u)
    {S Pmin Pmax : ℝ} (hPmin : 0 < Pmin)
    (hsync : ∀ (i : Fin 3) (delay : Fin n → Fin n → ℝ → ℝ) (δ_min : ℝ),
      0 < δ_min →
      (∀ a b h_s, δ_min ≤ delay a b h_s) →
      (∀ a b h_s, d - u ≤ delay a b h_s ∧ delay a b h_s ≤ d) →
      let H := Finset.univ \ blockSet n i
      let adv3 := lbLimitAdv (blockSimProto hn d hd protoN) ϑ d uTilde hϑ hu0 i
      IsPulseSyncSchedule H (blockHonest_nonempty hn i) S Pmin Pmax
        (genPulseRealTime protoN (simClocks n ϑ uTilde hϑ hu0 i)
          delay H (simAdv i adv3) δ_min)) :
    2 * uTilde / 3 ≤ S :=
  thm_lb_three_det (blockSimProto hn d hd protoN) ϑ d uTilde hϑ hu0 hd hud (Pmax := Pmax) hPmin
    fun i ↦ blockSim_isPulseSync hn protoN hϑ hd hu0 hud i
      (hsync i (simDelay n ϑ d uTilde hϑ hu0 i) (d / ϑ) (div_pos hd (by linarith))
        (fun a b h_s ↦ (simDelay_bounds n hϑ hd hu0 i a b h_s).1)
        (fun a b h_s ↦ simDelay_mem_Icc n hϑ hd hu0 h_sim i a b h_s))

/-- **Theorem `thm:lb` for general `n ≥ 3, f = ⌈n/3⌉`, randomized case (`main.tex:209-211`,
`540`, `564-568`)**: under `(1 - 1 / ϑ) * d ≤ u`, any finite-support randomized `⌈n/3⌉`-secure
pulse synchronization protocol on `n ≥ 3` nodes synchronizing over all admissible honest-link
delays in `[d - u, d]` incurs expected skew at least `2 * uTilde / 3`. -/
theorem thm_lb_general_rand {n : ℕ} {Ω Msg : Type*} (hn : 3 ≤ n)
    (supp : Finset Ω) (w : Ω → ℝ) (hw_nonneg : ∀ ω ∈ supp, 0 ≤ w ω)
    (hw_sum : ∑ ω ∈ supp, w ω = 1)
    (protoN : Ω → DetPulseProtocol (Fin n) Msg)
    {ϑ d u uTilde : ℝ} (hϑ : 1 < ϑ) (hd : 0 < d) (hu0 : 0 ≤ uTilde) (hud : uTilde ≤ d)
    (h_sim : (1 - 1 / ϑ) * d ≤ u)
    {S : Ω → Fin 3 → ℝ} {Pmin Pmax : Ω → ℝ}
    (hPmin : ∀ ω ∈ supp, 0 < Pmin ω)
    (hsync : ∀ ω ∈ supp, ∀ (i : Fin 3) (delay : Fin n → Fin n → ℝ → ℝ) (δ_min : ℝ),
      0 < δ_min →
      (∀ a b h_s, δ_min ≤ delay a b h_s) →
      (∀ a b h_s, d - u ≤ delay a b h_s ∧ delay a b h_s ≤ d) →
      let H := Finset.univ \ blockSet n i
      let adv3 := lbLimitAdv (blockSimProto hn d hd (protoN ω)) ϑ d uTilde hϑ hu0 i
      IsPulseSyncSchedule H (blockHonest_nonempty hn i) (S ω i) (Pmin ω) (Pmax ω)
        (genPulseRealTime (protoN ω) (simClocks n ϑ uTilde hϑ hu0 i)
          delay H (simAdv i adv3) δ_min)) :
    2 * uTilde / 3 ≤ ∑ ω ∈ supp, w ω * ((1 / 3 : ℝ) * ∑ i : Fin 3, S ω i) ∧
    ∃ i₀ : Fin 3, 2 * uTilde / 3 ≤ ∑ ω ∈ supp, w ω * S ω i₀ :=
  thm_lb_three_rand supp w hw_nonneg hw_sum (fun ω ↦ blockSimProto hn d hd (protoN ω))
    hϑ hd hu0 hud hPmin
    fun ω hω i ↦ blockSim_isPulseSync hn (protoN ω) hϑ hd hu0 hud i
      (hsync ω hω i (simDelay n ϑ d uTilde hϑ hu0 i) (d / ϑ) (div_pos hd (by linarith))
        (fun a b h_s ↦ (simDelay_bounds n hϑ hd hu0 i a b h_s).1)
        (fun a b h_s ↦ simDelay_mem_Icc n hϑ hd hu0 h_sim i a b h_s))

end ThreeBlockSimulation

/-! ### Sharpness counterexample: `n = 6, f = 2 = ⌈6/3⌉, u = 0` achieves zero skew -/

section ZeroSkewCounterexample

/-- Distinct other senders `w ≠ v` from whom node `v : Fin 6` has received `(true, r)` (a round-`r`
PONG) by local time `h`. -/
noncomputable def pongSenders (v : Fin 6) (hist : Set (RecvEvent (Fin 6) (Bool × ℕ)))
    (r : ℕ) (h : ℝ) : Finset (Fin 6) := by
  classical
  exact Finset.univ.filter (fun w ↦
    w ≠ v ∧ ∃ e ∈ hist, e.src = w ∧ e.msg = (true, r) ∧ e.localTime ≤ h)

/-- Local time `h` is the exact 3rd-PONG trigger for round `r` at node `v`: `0 ≤ h`, at least `3`
distinct other senders have delivered `(true, r)` by time `h`, strictly fewer than `3` had done so
at every `0 ≤ h' < h`, and some `(true, r)` event arrives at exact time `h`. -/
def isPongTrigger (v : Fin 6) (hist : Set (RecvEvent (Fin 6) (Bool × ℕ)))
    (r : ℕ) (h : ℝ) : Prop :=
  0 ≤ h ∧
  3 ≤ (pongSenders v hist r h).card ∧
  (∀ h' : ℝ, 0 ≤ h' → h' < h → (pongSenders v hist r h').card < 3) ∧
  (∃ e ∈ hist, e.msg = (true, r) ∧ e.localTime = h)

private theorem isPongTrigger_unique {v : Fin 6} {hist : Set (RecvEvent (Fin 6) (Bool × ℕ))}
    {r : ℕ} {h₁ h₂ : ℝ} (ht₁ : isPongTrigger v hist r h₁) (ht₂ : isPongTrigger v hist r h₂) :
    h₁ = h₂ := by
  rcases lt_trichotomy h₁ h₂ with hlt | heq | hgt
  · exact absurd ht₁.2.1 (not_le.mpr (ht₂.2.2.1 h₁ ht₁.1 hlt))
  · exact heq
  · exact absurd ht₂.2.1 (not_le.mpr (ht₁.2.2.1 h₂ ht₂.1 hgt))

private theorem pongSenders_congr_le {v : Fin 6}
    {hist₁ hist₂ : Set (RecvEvent (Fin 6) (Bool × ℕ))} {h₀ h : ℝ}
    (heq : histLe hist₁ h₀ = histLe hist₂ h₀) (hle : h ≤ h₀) (r : ℕ) :
    pongSenders v hist₁ r h = pongSenders v hist₂ r h := by
  classical
  ext w
  simp only [pongSenders, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem : ∀ e : RecvEvent (Fin 6) (Bool × ℕ), e.localTime ≤ h → (e ∈ hist₁ ↔ e ∈ hist₂) := by
    intro e he
    have := Set.ext_iff.mp heq e
    simpa only [mem_histLe_iff, he.trans hle, and_true] using this
  constructor
  · rintro ⟨hne, e, he1, hsrc, hmsg, hel⟩
    exact ⟨hne, e, (hmem e hel).mp he1, hsrc, hmsg, hel⟩
  · rintro ⟨hne, e, he2, hsrc, hmsg, hel⟩
    exact ⟨hne, e, (hmem e hel).mpr he2, hsrc, hmsg, hel⟩

private theorem pongSenders_congr_lt {v : Fin 6}
    {hist₁ hist₂ : Set (RecvEvent (Fin 6) (Bool × ℕ))} {h₀ h : ℝ}
    (heq : histLt hist₁ h₀ = histLt hist₂ h₀) (hlt : h < h₀) (r : ℕ) :
    pongSenders v hist₁ r h = pongSenders v hist₂ r h := by
  classical
  ext w
  simp only [pongSenders, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem : ∀ e : RecvEvent (Fin 6) (Bool × ℕ), e.localTime ≤ h → (e ∈ hist₁ ↔ e ∈ hist₂) := by
    intro e he
    have := Set.ext_iff.mp heq e
    simpa only [mem_histLt_iff, lt_of_le_of_lt he hlt, and_true] using this
  constructor
  · rintro ⟨hne, e, he1, hsrc, hmsg, hel⟩
    exact ⟨hne, e, (hmem e hel).mp he1, hsrc, hmsg, hel⟩
  · rintro ⟨hne, e, he2, hsrc, hmsg, hel⟩
    exact ⟨hne, e, (hmem e hel).mpr he2, hsrc, hmsg, hel⟩

/-- Deterministic 3rd-PONG protocol on `6` nodes (`Msg := Bool × ℕ`, `false = PING`, `true = PONG`):
at local time `0` broadcast `(false, 0)` to all other nodes; immediately reply `(true, r)` to every
received `(false, r)` from another node; upon receiving the 3rd distinct `(true, r)` at trigger
time `h`, emit pulse `r` and broadcast `(false, r + 1)` to all other nodes. -/
noncomputable def zeroSkewPingPong6 : DetPulseProtocol (Fin 6) (Bool × ℕ) where
  sends v hist :=
    {s | (s.localTime = 0 ∧ s.dst ≠ v ∧ s.msg = (false, 0)) ∨
         (∃ r : ℕ, 0 ≤ s.localTime ∧ s.dst ≠ v ∧ s.msg = (true, r) ∧
           ∃ e ∈ hist, e.src = s.dst ∧ e.msg = (false, r) ∧ e.localTime = s.localTime) ∨
         (∃ r : ℕ, s.dst ≠ v ∧ s.msg = (false, r + 1) ∧ isPongTrigger v hist r s.localTime)}
  pulseLocalTime v hist r := by
    classical
    exact if hex : ∃ h : ℝ, isPongTrigger v hist r h then Classical.choose hex else 0
  sends_nonneg v hist s hs := by
    rcases hs with ⟨h0, _, _⟩ | ⟨_, h0, _, _, _⟩ | ⟨_, _, _, htrig⟩
    · linarith
    · exact h0
    · exact htrig.1
  pulse_nonneg v hist r := by
    classical
    split_ifs with hex
    · exact (Classical.choose_spec hex).1
    · exact le_refl 0
  sends_causal v hist₁ hist₂ h₀ heq s hsle := by
    have hmem : ∀ e : RecvEvent (Fin 6) (Bool × ℕ), e.localTime ≤ h₀ → (e ∈ hist₁ ↔ e ∈ hist₂) := by
      intro e he
      have := Set.ext_iff.mp heq e
      simpa only [mem_histLe_iff, he, and_true] using this
    have htrig_iff : ∀ r, isPongTrigger v hist₁ r s.localTime ↔
        isPongTrigger v hist₂ r s.localTime := by
      intro r
      simp only [isPongTrigger, pongSenders_congr_le heq hsle r]
      constructor
      · rintro ⟨h0, hc, hlt, e, he1, hmsg, htime⟩
        refine ⟨h0, hc, fun h' hh' hlt' ↦ ?_, e, (hmem e (by linarith)).mp he1, hmsg, htime⟩
        rw [← pongSenders_congr_le heq (le_of_lt (lt_of_lt_of_le hlt' hsle)) r]
        exact hlt h' hh' hlt'
      · rintro ⟨h0, hc, hlt, e, he2, hmsg, htime⟩
        refine ⟨h0, hc, fun h' hh' hlt' ↦ ?_, e, (hmem e (by linarith)).mpr he2, hmsg, htime⟩
        rw [pongSenders_congr_le heq (le_of_lt (lt_of_lt_of_le hlt' hsle)) r]
        exact hlt h' hh' hlt'
    constructor
    · rintro (hinit | ⟨r, h0, hdst, hmsg, e, he1, hsrc, hems, htime⟩ | ⟨r, hdst, hmsg, htr⟩)
      · exact Or.inl hinit
      · exact Or.inr (Or.inl ⟨r, h0, hdst, hmsg, e, (hmem e (by linarith)).mp he1,
          hsrc, hems, htime⟩)
      · exact Or.inr (Or.inr ⟨r, hdst, hmsg, (htrig_iff r).mp htr⟩)
    · rintro (hinit | ⟨r, h0, hdst, hmsg, e, he2, hsrc, hems, htime⟩ | ⟨r, hdst, hmsg, htr⟩)
      · exact Or.inl hinit
      · exact Or.inr (Or.inl ⟨r, h0, hdst, hmsg, e, (hmem e (by linarith)).mpr he2,
          hsrc, hems, htime⟩)
      · exact Or.inr (Or.inr ⟨r, hdst, hmsg, (htrig_iff r).mpr htr⟩)
  sends_causal_lt v hist₁ hist₂ h₀ heq s hslt := by
    have hmem : ∀ e : RecvEvent (Fin 6) (Bool × ℕ), e.localTime < h₀ → (e ∈ hist₁ ↔ e ∈ hist₂) := by
      intro e he
      have := Set.ext_iff.mp heq e
      simpa only [mem_histLt_iff, he, and_true] using this
    have htrig_iff : ∀ r, isPongTrigger v hist₁ r s.localTime ↔
        isPongTrigger v hist₂ r s.localTime := by
      intro r
      simp only [isPongTrigger, pongSenders_congr_lt heq hslt r]
      constructor
      · rintro ⟨h0, hc, hlt, e, he1, hmsg, htime⟩
        refine ⟨h0, hc, fun h' hh' hlt' ↦ ?_, e, (hmem e (by linarith)).mp he1, hmsg, htime⟩
        rw [← pongSenders_congr_lt heq (hlt'.trans hslt) r]
        exact hlt h' hh' hlt'
      · rintro ⟨h0, hc, hlt, e, he2, hmsg, htime⟩
        refine ⟨h0, hc, fun h' hh' hlt' ↦ ?_, e, (hmem e (by linarith)).mpr he2, hmsg, htime⟩
        rw [pongSenders_congr_lt heq (hlt'.trans hslt) r]
        exact hlt h' hh' hlt'
    constructor
    · rintro (hinit | ⟨r, h0, hdst, hmsg, e, he1, hsrc, hems, htime⟩ | ⟨r, hdst, hmsg, htr⟩)
      · exact Or.inl hinit
      · exact Or.inr (Or.inl ⟨r, h0, hdst, hmsg, e, (hmem e (by linarith)).mp he1,
          hsrc, hems, htime⟩)
      · exact Or.inr (Or.inr ⟨r, hdst, hmsg, (htrig_iff r).mp htr⟩)
    · rintro (hinit | ⟨r, h0, hdst, hmsg, e, he2, hsrc, hems, htime⟩ | ⟨r, hdst, hmsg, htr⟩)
      · exact Or.inl hinit
      · exact Or.inr (Or.inl ⟨r, h0, hdst, hmsg, e, (hmem e (by linarith)).mpr he2,
          hsrc, hems, htime⟩)
      · exact Or.inr (Or.inr ⟨r, hdst, hmsg, (htrig_iff r).mpr htr⟩)
  sends_finite v hist hlf B := by
    have hfinB : (histLe hist B).Finite := hlf.finite_histLe B
    have hS1 : ({s : SendEvent (Fin 6) (Bool × ℕ) |
        s.localTime = 0 ∧ s.dst ≠ v ∧ s.msg = (false, 0)}).Finite := by
      have hsub : {s : SendEvent (Fin 6) (Bool × ℕ) |
          s.localTime = 0 ∧ s.dst ≠ v ∧ s.msg = (false, 0)} ⊆
          (fun w : Fin 6 ↦ ({ localTime := 0, dst := w, msg := (false, 0) } :
            SendEvent (Fin 6) (Bool × ℕ))) '' (Set.univ : Set (Fin 6)) := by
        rintro s ⟨h0, _, hmsg⟩
        refine ⟨s.dst, Set.mem_univ _, ?_⟩
        ext <;> simp [h0, hmsg]
      exact (Set.finite_univ.image _).subset hsub
    have hS2 : ({s : SendEvent (Fin 6) (Bool × ℕ) |
        (∃ r : ℕ, 0 ≤ s.localTime ∧ s.dst ≠ v ∧ s.msg = (true, r) ∧
          ∃ e ∈ hist, e.src = s.dst ∧ e.msg = (false, r) ∧ e.localTime = s.localTime) ∧
        s.localTime ≤ B}).Finite := by
      have hsub : {s : SendEvent (Fin 6) (Bool × ℕ) |
          (∃ r : ℕ, 0 ≤ s.localTime ∧ s.dst ≠ v ∧ s.msg = (true, r) ∧
            ∃ e ∈ hist, e.src = s.dst ∧ e.msg = (false, r) ∧ e.localTime = s.localTime) ∧
          s.localTime ≤ B} ⊆
          (fun e : RecvEvent (Fin 6) (Bool × ℕ) ↦
            ({ localTime := e.localTime, dst := e.src, msg := (true, e.msg.2) } :
              SendEvent (Fin 6) (Bool × ℕ))) '' histLe hist B := by
        rintro s ⟨⟨r, _, _, hmsg, e, he, hsrc, hems, htime⟩, hle⟩
        refine ⟨e, mem_histLe_iff.mpr ⟨he, by linarith⟩, ?_⟩
        ext <;> simp [hmsg, hsrc, hems, htime]
      exact (hfinB.image _).subset hsub
    have hS3 : ({s : SendEvent (Fin 6) (Bool × ℕ) |
        (∃ r : ℕ, s.dst ≠ v ∧ s.msg = (false, r + 1) ∧ isPongTrigger v hist r s.localTime) ∧
        s.localTime ≤ B}).Finite := by
      have hsub : {s : SendEvent (Fin 6) (Bool × ℕ) |
          (∃ r : ℕ, s.dst ≠ v ∧ s.msg = (false, r + 1) ∧ isPongTrigger v hist r s.localTime) ∧
          s.localTime ≤ B} ⊆
          ⋃ w : Fin 6,
            (fun e : RecvEvent (Fin 6) (Bool × ℕ) ↦
              ({ localTime := e.localTime, dst := w, msg := (false, e.msg.2 + 1) } :
                SendEvent (Fin 6) (Bool × ℕ))) '' histLe hist B := by
        rintro s ⟨⟨r, _, hmsg, _, _, _, e, he, hems, htime⟩, hle⟩
        rw [Set.mem_iUnion]
        refine ⟨s.dst, e, mem_histLe_iff.mpr ⟨he, by linarith⟩, ?_⟩
        ext <;> simp [hmsg, hems, htime]
      exact (Set.finite_iUnion fun _ ↦ hfinB.image _).subset hsub
    refine ((hS1.union hS2).union hS3).subset ?_
    rintro s ⟨h1 | h2 | h3, hle⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨h2, hle⟩)
    · exact Or.inr ⟨h3, hle⟩

/-- Any subset `F ⊆ Fin 6` of size `≤ thirdFaultBound 6 = 2` has nonempty honest complement. -/
theorem fin6_honest_nonempty {F : Finset (Fin 6)} (hF : F.card ≤ thirdFaultBound 6) :
    (Finset.univ \ F).Nonempty := by
  have hF2 : F.card ≤ 2 := by rwa [thirdFaultBound_six] at hF
  have hcard : (Finset.univ \ F).card = 6 - F.card := by
    simp only [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  exact Finset.card_pos.mp (by omega)

/-- **Sharpness counterexample to literal `thm:lb` for `n = 6, f = 2 = ⌈6/3⌉, u = 0`
(`main.tex:209-211`, `540`)**: when honest-link delay is exact (`u = 0`, delay `≡ d > 0`), the
deterministic `6`-node 3rd-PONG protocol `zeroSkewPingPong6` tolerates any `F` of size
`≤ thirdFaultBound 6` (`= 2`), arbitrary `HardwareClock ϑ` profiles with `clocks v 0 = 0`, and
arbitrary Byzantine delivery schedules `adv` (even zero-delay Byzantine messages), emitting every
honest node's `(r + 1)`-th pulse at exact real time `2 * (r + 1) * d` — achieving skew
`0 < 2 * uTilde / 3` and period `Pmin = Pmax = 2 * d`. -/
theorem counterexample_thm_lb_n6_u0 {ϑ d uTilde : ℝ} (hϑ : 1 < ϑ) (hd : 0 < d) (hu : 0 < uTilde)
    (F : Finset (Fin 6)) (hF : F.card ≤ thirdFaultBound 6)
    (clocks : Fin 6 → HardwareClock ϑ) (hzero : ∀ v, clocks v 0 = 0)
    (adv : Fin 6 → Set (RecvEvent (Fin 6) (Bool × ℕ)))
    (hadv_src : ∀ v, ∀ e ∈ adv v, e.src ∈ F) :
    let H := Finset.univ \ F
    let p := genPulseRealTime zeroSkewPingPong6 clocks (fun _ _ _ ↦ d) H adv d
    (∀ v ∈ H, ∀ r : ℕ, p v r = 2 * ((r : ℝ) + 1) * d) ∧
    IsPulseSyncSchedule H (fin6_honest_nonempty hF) 0 (2 * d) (2 * d) p ∧
    (0 : ℝ) < 2 * uTilde / 3 := by
  intro H p
  let hH := fin6_honest_nonempty hF
  have hϑ0 : 0 < ϑ := by linarith
  have hF2 : F.card ≤ 2 := by rwa [thirdFaultBound_six] at hF
  have hH_card : 4 ≤ H.card := by
    have : H.card = 6 - F.card := by
      simp only [H, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let hist : Fin 6 → Set (RecvEvent (Fin 6) (Bool × ℕ)) :=
    genExecHist zeroSkewPingPong6 clocks (fun _ _ _ ↦ d) H adv d
  have hmem_hist : ∀ v e, e ∈ hist v ↔
      e ∈ adv v ∨ e ∈ genHonestDeliveries zeroSkewPingPong6 clocks (fun _ _ _ ↦ d) H hist v :=
    fun v e ↦ mem_genExecHist_iff zeroSkewPingPong6 clocks (fun _ _ _ ↦ d) hϑ0 hzero H adv hd
      (fun _ _ _ ↦ le_refl d) v e
  have hinv_apply : ∀ v {t : ℝ}, 0 ≤ t → (clocks v).inv (clocks v t) = t :=
    fun v {_} ht ↦ (clocks v).inv_apply ht
  have hround : ∀ r : ℕ,
      (∀ v ∈ H, ∀ dst : Fin 6, dst ≠ v →
        SendEvent.mk (clocks v (2 * (r : ℝ) * d)) dst (false, r) ∈
          zeroSkewPingPong6.sends v (hist v)) ∧
      (∀ v ∈ H, ∀ s ∈ zeroSkewPingPong6.sends v (hist v),
        s.msg = (false, r) → clocks v (2 * (r : ℝ) * d) ≤ s.localTime) := by
    intro r
    induction r with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro v _ dst hne
        left
        refine ⟨?_, hne, rfl⟩
        simp only [Nat.cast_zero, mul_zero, zero_mul, hzero v]
      · intro v _ s hs _
        simp only [Nat.cast_zero, mul_zero, zero_mul, hzero v]
        exact zeroSkewPingPong6.sends_nonneg v (hist v) s hs
    | succ r ih =>
      have hping_recv_at : ∀ v ∈ H, ∀ w ∈ H, w ≠ v →
          RecvEvent.mk (clocks w ((2 * (r : ℝ) + 1) * d)) v (false, r) ∈ hist w := by
        intro v hv w _ hne
        rw [hmem_hist w, mem_genHonestDeliveries_iff]
        right
        refine ⟨v, hv, SendEvent.mk (clocks v (2 * (r : ℝ) * d)) w (false, r),
          ih.1 v hv w hne, rfl, hne.symm, ?_⟩
        refine RecvEvent.ext ?_ ?_ ?_
        · simp only [genDeliver_localTime, hinv_apply v (by positivity : 0 ≤ 2 * (r : ℝ) * d)]
          congr 1; ring
        · simp only [genDeliver_src]
        · simp only [genDeliver_msg]
      have hping_recv_ge : ∀ v ∈ H, ∀ w ∈ H, ∀ e ∈ hist w,
          e.src = v → e.msg = (false, r) → clocks w ((2 * (r : ℝ) + 1) * d) ≤ e.localTime := by
        intro v hv w _ e he hsrc hmsg
        rw [hmem_hist w, mem_genHonestDeliveries_iff] at he
        rcases he with hadv | ⟨a, ha, s, hs, hdst, _, rfl⟩
        · exfalso
          have hmemF : v ∈ F := hsrc ▸ hadv_src w e hadv
          exact (Finset.mem_sdiff.mp hv).2 hmemF
        · simp only [genDeliver_src, genDeliver_msg, genDeliver_localTime] at hsrc hmsg ⊢
          subst hsrc; subst hdst
          have hs_ge := ih.2 a ha s hs hmsg
          have ht_ge : 2 * (r : ℝ) * d ≤ (clocks a).inv s.localTime := by
            have hs0 := zeroSkewPingPong6.sends_nonneg a (hist a) s hs
            have happ := (clocks a).apply_inv hϑ0 (h := s.localTime) (by rw [hzero a]; exact hs0)
            exact (clocks a).le_of_apply_le (by positivity) ((clocks a).inv_nonneg _)
              (by rw [happ]; exact hs_ge)
          exact (clocks s.dst).monotoneOn_Ici (Set.mem_Ici.mpr (by positivity))
            (Set.mem_Ici.mpr (add_nonneg ((clocks a).inv_nonneg _) (le_of_lt hd))) (by linarith)
      have hpong_recv_at : ∀ v ∈ H, ∀ w ∈ H, w ≠ v →
          RecvEvent.mk (clocks v (2 * ((r : ℝ) + 1) * d)) w (true, r) ∈ hist v := by
        intro v hv w hw hne
        have hs_pong : SendEvent.mk (clocks w ((2 * (r : ℝ) + 1) * d)) v (true, r) ∈
            zeroSkewPingPong6.sends w (hist w) := by
          right; left
          exact ⟨r, (clocks w).nonneg _ (by positivity), hne.symm, rfl,
            _, hping_recv_at v hv w hw hne, rfl, rfl, rfl⟩
        rw [hmem_hist v, mem_genHonestDeliveries_iff]
        right
        refine ⟨w, hw, _, hs_pong, rfl, hne, ?_⟩
        refine RecvEvent.ext ?_ ?_ ?_
        · simp only [genDeliver_localTime, hinv_apply w (by positivity : 0 ≤ (2 * (r : ℝ) + 1) * d)]
          congr 1; ring
        · simp only [genDeliver_src]
        · simp only [genDeliver_msg]
      have hpong_recv_ge : ∀ v ∈ H, ∀ e ∈ hist v,
          e.src ∈ H → e.msg = (true, r) → clocks v (2 * ((r : ℝ) + 1) * d) ≤ e.localTime := by
        intro v hv e he hsrcH hmsg
        rw [hmem_hist v, mem_genHonestDeliveries_iff] at he
        rcases he with hadv | ⟨w, hw, s, hs, hdst, _, rfl⟩
        · exfalso
          exact (Finset.mem_sdiff.mp hsrcH).2 (hadv_src v e hadv)
        · simp only [genDeliver_msg, genDeliver_localTime] at hmsg ⊢
          subst hdst
          have hs0 := zeroSkewPingPong6.sends_nonneg w (hist w) s hs
          rcases hs with ⟨_, _, hfalse⟩ | ⟨r', _, _, htrue, e', he', hsrc', hmsg', htime'⟩ |
              ⟨_, _, hfalse, _⟩
          · rw [hfalse] at hmsg; exact absurd (congrArg Prod.fst hmsg) Bool.false_ne_true
          · have hr' : r' = r := congrArg Prod.snd (htrue.symm.trans hmsg)
            subst r'
            have hge_w := hping_recv_ge s.dst hv w hw e' he' hsrc' hmsg'
            rw [htime'] at hge_w
            have ht_ge : (2 * (r : ℝ) + 1) * d ≤ (clocks w).inv s.localTime := by
              have happ := (clocks w).apply_inv hϑ0 (h := s.localTime) (by rw [hzero w]; exact hs0)
              exact (clocks w).le_of_apply_le (by positivity) ((clocks w).inv_nonneg _)
                (by rw [happ]; exact hge_w)
            exact (clocks s.dst).monotoneOn_Ici (Set.mem_Ici.mpr (by positivity))
              (Set.mem_Ici.mpr (add_nonneg ((clocks w).inv_nonneg _) (le_of_lt hd)))
              (by linarith)
          · rw [hfalse] at hmsg; exact absurd (congrArg Prod.fst hmsg) Bool.false_ne_true
      have htrig : ∀ v ∈ H, isPongTrigger v (hist v) r (clocks v (2 * ((r : ℝ) + 1) * d)) := by
        intro v hv
        have hnonneg : 0 ≤ clocks v (2 * ((r : ℝ) + 1) * d) := (clocks v).nonneg _ (by positivity)
        have herase_card : 3 ≤ (H.erase v).card := by
          rw [Finset.card_erase_of_mem hv]; omega
        have herase_sub : H.erase v ⊆
            pongSenders v (hist v) r (clocks v (2 * ((r : ℝ) + 1) * d)) := by
          classical
          intro w hw
          rcases Finset.mem_erase.mp hw with ⟨hne, hwH⟩
          simp only [pongSenders, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hne, _, hpong_recv_at v hv w hwH hne, rfl, rfl, le_refl _⟩
        have hcard3 : 3 ≤ (pongSenders v (hist v) r (clocks v (2 * ((r : ℝ) + 1) * d))).card :=
          herase_card.trans (Finset.card_le_card herase_sub)
        have hlt3 : ∀ h' : ℝ, 0 ≤ h' → h' < clocks v (2 * ((r : ℝ) + 1) * d) →
            (pongSenders v (hist v) r h').card < 3 := by
          classical
          intro h' _ hh'
          have hsubF : pongSenders v (hist v) r h' ⊆ F := by
            intro w hw
            simp only [pongSenders, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            rcases hw with ⟨_, e, he, hsrc, hmsg, hle⟩
            by_contra hwF
            have hwH : w ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwF⟩
            have hge := hpong_recv_ge v hv e he (hsrc.symm ▸ hwH) hmsg
            linarith
          have hc := Finset.card_le_card hsubF
          omega
        obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < (H.erase v).card)
        rcases Finset.mem_erase.mp hw₀ with ⟨hne₀, hw₀H⟩
        exact ⟨hnonneg, hcard3, hlt3, _, hpong_recv_at v hv w₀ hw₀H hne₀, rfl, rfl⟩
      refine ⟨?_, ?_⟩
      · intro v hv dst hne
        right; right
        refine ⟨r, hne, rfl, ?_⟩
        convert htrig v hv using 2
        push_cast; ring
      · intro v hv s hs hmsg
        rcases hs with ⟨_, _, h0⟩ | ⟨_, _, _, htrue, _⟩ | ⟨r', _, hsucc, htr⟩
        · exact absurd (congrArg Prod.snd (h0.symm.trans hmsg)) (Nat.succ_ne_zero r).symm
        · exact absurd (congrArg Prod.fst (htrue.symm.trans hmsg)) Bool.false_ne_true.symm
        · have hr' : r' = r := Nat.succ.inj (congrArg Prod.snd (hsucc.symm.trans hmsg))
          subst r'
          have heq := isPongTrigger_unique htr (htrig v hv)
          rw [heq]
          apply le_of_eq
          congr 1; push_cast; ring
  have hpulse : ∀ v ∈ H, ∀ r : ℕ, p v r = 2 * ((r : ℝ) + 1) * d := by
    intro v hv r
    have hping_next := (hround (r + 1)).1 v hv
    obtain ⟨dst, hdst⟩ : ∃ dst : Fin 6, dst ≠ v :=
      ⟨v + 1, by fin_cases v <;> decide⟩
    have hs := hping_next dst hdst
    rcases hs with ⟨_, _, h0⟩ | ⟨_, _, _, htrue, _⟩ | ⟨r', _, hsucc, htr⟩
    · exact absurd (congrArg Prod.snd h0) (Nat.succ_ne_zero r)
    · exact absurd (congrArg Prod.fst htrue) Bool.false_ne_true
    · have hr' : r' = r := (Nat.succ.inj (congrArg Prod.snd hsucc)).symm
      subst r'
      have hhex : ∃ h : ℝ, isPongTrigger v (hist v) r h :=
        ⟨clocks v (2 * ((r + 1 : ℕ) : ℝ) * d), htr⟩
      have hloc_eq : zeroSkewPingPong6.pulseLocalTime v (hist v) r =
          clocks v (2 * ((r : ℝ) + 1) * d) := by
        classical
        simp only [zeroSkewPingPong6, hhex, ↓reduceDIte]
        have heq := isPongTrigger_unique (Classical.choose_spec hhex) htr
        rw [heq]; push_cast; ring
      simp only [p]
      rw [genPulseRealTime_eq, hloc_eq]
      exact hinv_apply v (by positivity)
  refine ⟨hpulse, ⟨?_, ?_, by linarith, ?_, ?_⟩, by linarith⟩
  · intro v hv r
    rw [hpulse v hv r]
    positivity
  · intro r
    rw [spread_le_iff]
    intro v hv w hw
    rw [hpulse v hv r, hpulse w hw r]
    linarith
  · intro r
    have hmin : honestMin H hH (fun v ↦ p v (r + 1)) = 2 * (((r + 1 : ℕ) : ℝ) + 1) * d := by
      apply le_antisymm
      · have ⟨v, hv⟩ := hH
        exact (honestMin_le H hH _ hv).trans (le_of_eq (hpulse v hv (r + 1)))
      · exact le_honestMin fun v hv ↦ le_of_eq (hpulse v hv (r + 1)).symm
    have hmax : honestMax H hH (fun v ↦ p v r) = 2 * ((r : ℝ) + 1) * d := by
      apply le_antisymm
      · exact honestMax_le fun v hv ↦ le_of_eq (hpulse v hv r)
      · have ⟨v, hv⟩ := hH
        exact (le_of_eq (hpulse v hv r).symm).trans (le_honestMax H hH (fun x ↦ p x r) hv)
    rw [hmin, hmax]; push_cast; linarith
  · intro r
    have hmax : honestMax H hH (fun v ↦ p v (r + 1)) = 2 * (((r + 1 : ℕ) : ℝ) + 1) * d := by
      apply le_antisymm
      · exact honestMax_le fun v hv ↦ le_of_eq (hpulse v hv (r + 1))
      · have ⟨v, hv⟩ := hH
        exact (le_of_eq (hpulse v hv (r + 1)).symm).trans
          (le_honestMax H hH (fun x ↦ p x (r + 1)) hv)
    have hmin : honestMin H hH (fun v ↦ p v r) = 2 * ((r : ℝ) + 1) * d := by
      apply le_antisymm
      · have ⟨v, hv⟩ := hH
        exact (honestMin_le H hH _ hv).trans (le_of_eq (hpulse v hv r))
      · exact le_honestMin fun v hv ↦ le_of_eq (hpulse v hv r).symm
    rw [hmax, hmin]; push_cast; linarith

end ZeroSkewCounterexample

end Papers.arxiv_2203_02553

end
