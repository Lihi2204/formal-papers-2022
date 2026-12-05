module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.XSLPMachineFwdCore
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness and Invariants of the `BinCSPTD` AROSM (`fwdStep`)

This module establishes the dual-rail stack invariants, cap and bit-width bounds, and
unconditional soundness (`fwdTree_sound`) of the `BinCSPTD` AROSM program `fwdStep` defined in
`XSLPMachineFwdCore.lean`. Completeness, resource bounds, and compilation live in
`XSLPMachineFwd.lean`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### `TypedProgTree` transport helper -/

/-- Transport a `TypedProgTree` along register and stack equalities. -/
@[expose] def TypedProgTree.cast {ρ : Type} {step : ρ → AROSMCmd ρ}
    {r₁ r₂ : ρ} {s₁ s₂ : List Bool} (hr : r₁ = r₂) (hs : s₁ = s₂)
    (T : TypedProgTree step r₁ s₁) : TypedProgTree step r₂ s₂ :=
  hr ▸ hs ▸ T

theorem TypedProgTree.Accepting_cast {ρ : Type} {step : ρ → AROSMCmd ρ}
    {r₁ r₂ : ρ} {s₁ s₂ : List Bool} (hr : r₁ = r₂) (hs : s₁ = s₂)
    {T : TypedProgTree step r₁ s₁} (h : T.Accepting) : (T.cast hr hs).Accepting := by
  subst hr; subst hs; exact h

/-! ### Dual-rail stack encoding helpers -/

/-- Dual-rail MSB-first encoding of the low `r` bits of `acc`: for each position `pos < r`,
emits `[bit, !bit]` where `bit = acc.testBit (r - 1 - pos)`. -/
@[expose] def dualRailPrefix (r acc : ℕ) : List Bool :=
  (List.range r).flatMap fun pos =>
    [acc.testBit (r - 1 - pos), !(acc.testBit (r - 1 - pos))]

theorem dualRailPrefix_zero (acc : ℕ) : dualRailPrefix 0 acc = [] := rfl

theorem dualRailPrefix_length (r acc : ℕ) : (dualRailPrefix r acc).length = 2 * r := by
  unfold dualRailPrefix
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
    List.length_range, smul_eq_mul]
  ring

theorem testBit_two_mul_add_bit_zero (acc : ℕ) (b : Bool) :
    (2 * acc + if b then 1 else 0).testBit 0 = b := by
  cases b <;> simp [Nat.testBit_zero]

theorem testBit_two_mul_add_bit_succ (acc : ℕ) (b : Bool) (k : ℕ) :
    (2 * acc + if b then 1 else 0).testBit (k + 1) = acc.testBit k := by
  have heq : 2 * acc + (if b then 1 else 0) = Nat.bit b acc := by
    cases b <;> simp [Nat.bit_val]
  rw [heq, Nat.testBit_bit_succ]

theorem dualRailPrefix_step (r acc : ℕ) (b : Bool) :
    dualRailPrefix (r + 1) (2 * acc + if b then 1 else 0) =
      dualRailPrefix r acc ++ [b, !b] := by
  unfold dualRailPrefix
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  congr 1
  · refine List.flatMap_congr fun pos hpos => ?_
    rw [List.mem_range] at hpos
    have hsub : r + 1 - 1 - pos = (r - 1 - pos) + 1 := by omega
    rw [hsub, testBit_two_mul_add_bit_succ]
  · simp only [Nat.add_sub_cancel, Nat.sub_self, testBit_two_mul_add_bit_zero]

theorem dualRailPrefix_getElem? (r acc pos : ℕ) (hpos : pos < r) (bit : Bool) :
    (dualRailPrefix r acc)[2 * pos + if bit then 0 else 1]? =
      some (if bit then acc.testBit (r - 1 - pos) else !(acc.testBit (r - 1 - pos))) := by
  induction r generalizing acc pos with
  | zero => omega
  | succ r ih =>
    set b := decide (acc % 2 = 1)
    have hacc : acc = 2 * (acc / 2) + if b then 1 else 0 := by
      simp only [b, decide_eq_true_eq]; split_ifs <;> omega
    conv_lhs => rw [hacc, dualRailPrefix_step]
    by_cases hlt : pos < r
    · have hidx_lt : 2 * pos + (if bit then 0 else 1) < (dualRailPrefix r (acc / 2)).length := by
        rw [dualRailPrefix_length]; split_ifs <;> omega
      rw [List.getElem?_append_left hidx_lt, ih (acc / 2) pos hlt]
      have hsub : r + 1 - 1 - pos = (r - 1 - pos) + 1 := by omega
      conv_rhs => rw [hacc, hsub, testBit_two_mul_add_bit_succ]
    · have hpeq : pos = r := by omega
      subst pos
      have hge : (dualRailPrefix r (acc / 2)).length ≤ 2 * r + (if bit then 0 else 1) := by
        rw [dualRailPrefix_length]; omega
      rw [List.getElem?_append_right hge, dualRailPrefix_length]
      have hsub0 : r + 1 - 1 - r = 0 := by omega
      conv_rhs => rw [hacc, hsub0, testBit_two_mul_add_bit_zero]
      cases bit <;> simp

theorem dualRailPrefix_eq_of_all_true {B j j' : ℕ} (hj : j < 2 ^ B) (hj' : j' < 2 ^ B)
    (h : ∀ pos < B,
      (dualRailPrefix B j)[2 * pos + if j'.testBit (B - 1 - pos) then 0 else 1]? = some true) :
    j' = j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < B
  · have hpos : B - 1 - k < B := by omega
    have h1 := h (B - 1 - k) hpos
    rw [dualRailPrefix_getElem? B j (B - 1 - k) hpos] at h1
    have heq : B - 1 - (B - 1 - k) = k := by omega
    rw [heq, Option.some.injEq] at h1
    cases h' : j'.testBit k <;> cases h'' : j.testBit k <;> simp [h', h''] at h1 ⊢
  · rw [Nat.testBit_lt_two_pow (hj'.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ### Cap, bit-width, and encoding-length bounds -/

theorem fwdBitWidth_pos (I : BinCSPTDInstance) : 1 ≤ fwdBitWidth I := by
  simp only [fwdBitWidth_eq]; omega

theorem domLen_lt_two_pow_fwdBitWidth (I : BinCSPTDInstance) :
    I.csp.domains.length < 2 ^ fwdBitWidth I := by
  simp only [fwdBitWidth_eq]
  have h1 : I.csp.domains.length < 2 ^ Nat.size I.csp.domains.length := Nat.lt_size_self _
  have h2 : 2 ^ Nat.size I.csp.domains.length ≤ 2 ^ (Nat.size I.csp.domains.length + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem two_pow_fwdBitWidth_lt_fwdCap (I : BinCSPTDInstance) :
    2 ^ fwdBitWidth I < fwdCap I := by
  simp only [fwdBitWidth_eq, fwdCap_eq]
  set n := I.csp.domains.length
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; simp; omega
  · have hsz : 1 ≤ Nat.size n := by
      have : 0 < Nat.size n := Nat.size_pos.2 hpos
      omega
    have hpow : 2 ^ (Nat.size n - 1) ≤ n := by
      by_contra hlt
      have hlt' : n < 2 ^ (Nat.size n - 1) := by omega
      have := Nat.size_le.2 hlt'
      omega
    have hmul : 2 ^ (Nat.size n + 1) = 4 * 2 ^ (Nat.size n - 1) := by
      rw [show Nat.size n + 1 = (Nat.size n - 1) + 2 by omega, pow_add]; ring
    omega

theorem fwdBitWidth_lt_fwdCap (I : BinCSPTDInstance) :
    fwdBitWidth I < fwdCap I :=
  (Nat.lt_two_pow_self (n := fwdBitWidth I)).trans (two_pow_fwdBitWidth_lt_fwdCap I)

theorem vertices_length_le_encBinCSPTD (I : BinCSPTDInstance) :
    I.csp.graph.vertices.length ≤ (encBinCSPTD I).length := by
  have h1 : I.csp.graph.vertices.length ≤ (encList encNat I.csp.graph.vertices).length :=
    length_le_length_encList encNat _
  have h2 : (encList encNat I.csp.graph.vertices).length ≤ (encGraph I.csp.graph).length := by
    change _ ≤ (encPair (encList encNat) (encList (encPair encNat encNat))
      (I.csp.graph.vertices, I.csp.graph.edges)).length
    rw [length_encPair]; dsimp only; omega
  have h3 : (encGraph I.csp.graph).length ≤ (encBinCSP I.csp).length := by
    change _ ≤ (encPair encGraph (encPair (encList (encPair encNat encNat))
      (encList (encPair (encPair encNat encNat) (encPair encNat encNat))))
      (I.csp.graph, I.csp.domains, I.csp.constraints)).length
    rw [length_encPair]; dsimp only; omega
  have h4 : (encBinCSP I.csp).length ≤ (encBinCSPTD I).length := by
    change _ ≤ (encPair encBinCSP encElimForestData (I.csp, I.forest)).length
    rw [length_encPair]; dsimp only; omega
  omega

theorem domains_length_le_encBinCSPTD (I : BinCSPTDInstance) :
    I.csp.domains.length ≤ (encBinCSPTD I).length := by
  have h1 : I.csp.domains.length ≤ (encList (encPair encNat encNat) I.csp.domains).length :=
    length_le_length_encList (encPair encNat encNat) _
  have h2 : (encList (encPair encNat encNat) I.csp.domains).length ≤ (encBinCSP I.csp).length := by
    change _ ≤ (encPair encGraph (encPair (encList (encPair encNat encNat))
      (encList (encPair (encPair encNat encNat) (encPair encNat encNat))))
      (I.csp.graph, I.csp.domains, I.csp.constraints)).length
    rw [length_encPair, length_encPair]; dsimp only; omega
  have h3 : (encBinCSP I.csp).length ≤ (encBinCSPTD I).length := by
    change _ ≤ (encPair encBinCSP encElimForestData (I.csp, I.forest)).length
    rw [length_encPair]; dsimp only; omega
  omega

theorem fwdBitWidth_le_log (I : BinCSPTDInstance) :
    fwdBitWidth I ≤ Nat.log2 (encBinCSPTD I).length + 3 := by
  simp only [fwdBitWidth_eq]
  have h1 := domains_length_le_encBinCSPTD I
  have h2 : Nat.size I.csp.domains.length ≤ Nat.size (encBinCSPTD I).length :=
    Nat.size_le_size h1
  have h3 : Nat.size (encBinCSPTD I).length ≤ Nat.log2 (encBinCSPTD I).length + 1 := by
    rw [Nat.size_le]; exact Nat.lt_log2_self
  omega

theorem encNat_le_of_le_fwdCap (I : BinCSPTDInstance) {x : ℕ} (hx : x ≤ fwdCap I) :
    (encNat x).length ≤ Nat.log2 (encBinCSPTD I).length + 7 := by
  have hV := vertices_length_le_encBinCSPTD I
  have hD := domains_length_le_encBinCSPTD I
  have hcap : fwdCap I ≤ 8 * ((encBinCSPTD I).length + 2) := by
    simp only [fwdCap_eq]; omega
  have hlt : x < 2 ^ (Nat.log2 (encBinCSPTD I).length + 7) := by
    have hlog : (encBinCSPTD I).length < 2 ^ (Nat.log2 (encBinCSPTD I).length + 1) :=
      Nat.lt_log2_self
    have hpos : 1 ≤ 2 ^ (Nat.log2 (encBinCSPTD I).length + 1) := Nat.two_pow_pos _
    have hpow : 2 ^ (Nat.log2 (encBinCSPTD I).length + 7) =
        64 * 2 ^ (Nat.log2 (encBinCSPTD I).length + 1) := by
      rw [show Nat.log2 (encBinCSPTD I).length + 7 =
        (Nat.log2 (encBinCSPTD I).length + 1) + 6 by omega, pow_add]; ring
    omega
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  exact hlt

/-- Register well-formedness predicate bounding all 7 fields by `16` / `fwdCap I`. -/
@[expose] def fwdRegOk (I : BinCSPTDInstance) : FwdReg → Prop
  | none => True
  | some (((tag, a), (b, c)), ((d, e), f)) =>
    tag ≤ 16 ∧ a ≤ fwdCap I ∧ b ≤ fwdCap I ∧ c ≤ fwdCap I ∧
      d ≤ fwdCap I ∧ e ≤ fwdCap I ∧ f ≤ fwdCap I

theorem encFwdReg_length_le {I : BinCSPTDInstance} {r : FwdReg} (hr : fwdRegOk I r) :
    (encFwdReg r).length ≤ 64 * (Nat.log2 (encBinCSPTD I).length + 7) + 20 := by
  cases r with
  | none => simp [encFwdReg_eq]
  | some p =>
    rcases p with ⟨⟨⟨tag, a⟩, ⟨b, c⟩⟩, ⟨⟨d, e⟩, f⟩⟩
    obtain ⟨ht, ha, hb, hc, hd, he, hf⟩ := hr
    have hcap16 : 16 ≤ fwdCap I := by simp only [fwdCap_eq]; omega
    have h0 := encNat_le_of_le_fwdCap I (ht.trans hcap16)
    have h1 := encNat_le_of_le_fwdCap I ha
    have h2 := encNat_le_of_le_fwdCap I hb
    have h3 := encNat_le_of_le_fwdCap I hc
    have h4 := encNat_le_of_le_fwdCap I hd
    have h5 := encNat_le_of_le_fwdCap I he
    have h6 := encNat_le_of_le_fwdCap I hf
    simp only [encFwdReg_eq, encFwdPayload_eq, encOption_some, List.length_cons, length_encPair]
    omega

/-! ### Ancestor-chain stack invariant -/

/-- Stack invariant holding on a root-to-node chain `anc` of `(uIdx, dIdx)` pairs. -/
structure AncStack (I : BinCSPTDInstance) (anc : List (ℕ × ℕ)) (stk : List Bool) : Prop where
  stk_eq : stk = [true, false] ++ anc.flatMap fun p => dualRailPrefix (fwdBitWidth I) p.2
  all_canon : ∀ p ∈ anc, fwdIsCanon I p.1 = true
  all_dom : ∀ p ∈ anc, p.2 < I.csp.domains.length ∧
    ((I.csp.domains[p.2]?).getD (0, 0)).1 = (I.csp.graph.vertices[p.1]?).getD 0
  root_ok : ∀ h : 0 < anc.length, fwdIsRoot I anc[0].1 = true
  chain_ok : ∀ s (hs : s + 1 < anc.length), fwdIsChild I anc[s].1 anc[s + 1].1 = true

theorem AncStack.empty (I : BinCSPTDInstance) : AncStack I [] [true, false] where
  stk_eq := rfl
  all_canon _ h := by simp at h
  all_dom _ h := by simp at h
  root_ok h := by simp at h
  chain_ok _ h := by simp at h

theorem AncStack.stk_zero {I : BinCSPTDInstance} {anc : List (ℕ × ℕ)} {stk : List Bool}
    (h : AncStack I anc stk) : stk.getD 0 false = true := by
  rw [h.stk_eq]; rfl

theorem AncStack.stk_one {I : BinCSPTDInstance} {anc : List (ℕ × ℕ)} {stk : List Bool}
    (h : AncStack I anc stk) : stk.getD 1 false = false := by
  rw [h.stk_eq]; rfl

theorem flatMap_dualRail_length (B : ℕ) (anc : List (ℕ × ℕ)) :
    (anc.flatMap fun p => dualRailPrefix B p.2).length = anc.length * (2 * B) := by
  induction anc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, dualRailPrefix_length, ih]
    ring

theorem AncStack.length_stk {I : BinCSPTDInstance} {anc : List (ℕ × ℕ)} {stk : List Bool}
    (h : AncStack I anc stk) : stk.length = 2 + anc.length * (2 * fwdBitWidth I) := by
  rw [h.stk_eq, List.length_append, flatMap_dualRail_length]; rfl

theorem AncStack.get_dualRail {I : BinCSPTDInstance} {anc : List (ℕ × ℕ)} {stk : List Bool}
    (h : AncStack I anc stk) {s pos : ℕ} (hs : s < anc.length) (hpos : pos < fwdBitWidth I)
    (bit : Bool) :
    stk.getD (2 + s * (2 * fwdBitWidth I) + 2 * pos + if bit then 0 else 1) false =
      if bit then anc[s].2.testBit (fwdBitWidth I - 1 - pos)
      else !(anc[s].2.testBit (fwdBitWidth I - 1 - pos)) := by
  rw [List.getD_eq_getElem?_getD, h.stk_eq]
  have hge2 : ([true, false] : List Bool).length ≤
      2 + s * (2 * fwdBitWidth I) + 2 * pos + if bit then 0 else 1 := by
    simp only [List.length_cons, List.length_nil]; omega
  rw [List.getElem?_append_right hge2]
  simp only [List.length_cons, List.length_nil]
  have hsub2 : 2 + s * (2 * fwdBitWidth I) + 2 * pos + (if bit then 0 else 1) - 2 =
      s * (2 * fwdBitWidth I) + (2 * pos + if bit then 0 else 1) := by omega
  rw [hsub2]
  set B := fwdBitWidth I
  have hsplit : anc = anc.take s ++ [anc[s]] ++ anc.drop (s + 1) := by
    conv_lhs => rw [← List.take_append_drop s anc]
    rw [List.drop_eq_getElem_cons hs]; simp
  conv_lhs => rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hlen_take : (anc.take s |>.flatMap fun p => dualRailPrefix B p.2).length =
      s * (2 * B) := by
    rw [flatMap_dualRail_length, List.length_take_of_le (le_of_lt hs)]
  have hge_take : (anc.take s |>.flatMap fun p => dualRailPrefix B p.2).length ≤
      s * (2 * B) + (2 * pos + if bit then 0 else 1) := by omega
  have hlt_cur : 2 * pos + (if bit then 0 else 1) < (dualRailPrefix B anc[s].2).length := by
    rw [dualRailPrefix_length]; split_ifs <;> omega
  rw [List.append_assoc, List.getElem?_append_right hge_take, hlen_take,
    Nat.add_sub_cancel_left, List.getElem?_append_left hlt_cur,
    dualRailPrefix_getElem? B anc[s].2 pos hpos bit, Option.getD_some]

theorem AncStack.extend {I : BinCSPTDInstance} {anc : List (ℕ × ℕ)} {stk : List Bool}
    (h : AncStack I anc stk) {uIdx dIdx : ℕ}
    (hu_can : fwdIsCanon I uIdx = true)
    (hd_lt : dIdx < I.csp.domains.length)
    (hd_v : ((I.csp.domains[dIdx]?).getD (0, 0)).1 = (I.csp.graph.vertices[uIdx]?).getD 0)
    (hlink : (anc = [] ∧ fwdIsRoot I uIdx = true) ∨
      ∃ hp : 0 < anc.length, fwdIsChild I anc[anc.length - 1].1 uIdx = true) :
    AncStack I (anc ++ [(uIdx, dIdx)]) (stk ++ dualRailPrefix (fwdBitWidth I) dIdx) where
  stk_eq := by
    rw [h.stk_eq, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  all_canon p hp := by
    rw [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact h.all_canon p hp
    · exact hu_can
  all_dom p hp := by
    rw [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact h.all_dom p hp
    · exact ⟨hd_lt, hd_v⟩
  root_ok hpos := by
    cases anc with
    | nil =>
      rcases hlink with ⟨_, hrt⟩ | ⟨h0, _⟩
      · simpa using hrt
      · simp at h0
    | cons x xs =>
      have h0 : 0 < (x :: xs).length := by simp
      have hget : ((x :: xs) ++ [(uIdx, dIdx)])[0] = (x :: xs)[0] := List.getElem_append_left h0
      rw [hget]; exact h.root_ok h0
  chain_ok s hs := by
    simp only [List.length_append, List.length_singleton] at hs
    by_cases hslt : s + 1 < anc.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hslt]
      exact h.chain_ok s hslt
    · have hseq : s + 1 = anc.length := by omega
      have h0 : 0 < anc.length := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hsub : s + 1 - anc.length = 0 := by omega
      simp only [hsub, List.getElem_cons_zero]
      rcases hlink with ⟨hni, _⟩ | ⟨_, hch⟩
      · simp [hni] at h0
      · have hseq' : s = anc.length - 1 := by omega
        subst hseq'; exact hch

theorem ancStack_parent_and_depth {I : BinCSPTDInstance}
    (hF : I.forest.IsValidFor I.csp.graph) {anc : List (ℕ × ℕ)} {stk : List Bool}
    (h : AncStack I anc stk) {uIdx : ℕ}
    (hu_can : fwdIsCanon I uIdx = true)
    (hlink : (anc = [] ∧ fwdIsRoot I uIdx = true) ∨
      ∃ hp : 0 < anc.length, fwdIsChild I anc[anc.length - 1].1 uIdx = true) :
    anc.length < min I.forest.depth I.csp.graph.vertices.length ∧
    ∀ s (hs : s < anc.length),
      (parentIdxOf I.forest I.csp.graph)^[anc.length - s] uIdx = anc[s].1 := by
  set G := I.csp.graph; set V := G.vertices; set L := V.length; set F := I.forest
  have hu_lt : uIdx < L := by
    simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq] at hu_can; exact hu_can.1
  have hstep_child : ∀ {p c : ℕ}, fwdIsChild I p c = true →
      parentIdxOf F G c = p ∧ F.parentOf ((V[c]?).getD 0) ≠ (V[c]?).getD 0 := by
    intro p c hc
    simp only [fwdIsChild_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hc
    exact ⟨hc.2, hc.1.2⟩
  have hiter_anc : ∀ d (hd : d < anc.length), ∀ (hpos : 0 < anc.length),
        (parentIdxOf F G)^[d] anc[anc.length - 1].1 = anc[anc.length - 1 - d].1 := by
    intro d
    induction d with
    | zero => intro _ _; simp
    | succ d ih =>
      intro hd hpos
      rw [Function.iterate_succ_apply', ih (by omega) hpos]
      have hch := h.chain_ok (anc.length - 1 - (d + 1)) (by omega)
      have heq : anc[anc.length - 1 - (d + 1) + 1]'(by omega) =
          anc[anc.length - 1 - d]'(by omega) := by congr 1; omega
      rw [heq] at hch
      exact (hstep_child hch).1
  have hiter_u : ∀ s (hs : s < anc.length), (parentIdxOf F G)^[anc.length - s] uIdx = anc[s].1 := by
    intro s hs
    rcases hlink with ⟨rfl, _⟩ | ⟨hpos, hch⟩
    · simp at hs
    · have h1 : parentIdxOf F G uIdx = anc[anc.length - 1].1 := (hstep_child hch).1
      have hsub : anc.length - s = (anc.length - 1 - s) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply, h1]
      have h2 := hiter_anc (anc.length - 1 - s) (by omega) hpos
      have heq : anc[anc.length - 1 - (anc.length - 1 - s)]'(by omega) = anc[s] := by
        congr 1; omega
      rw [heq] at h2; exact h2
  have hdep_lt : anc.length < min F.depth L := by
    rcases hlink with ⟨rfl, _⟩ | ⟨hpos, hch⟩
    · have hvm : (V[uIdx]?).getD 0 ∈ V := by
        rw [List.getElem?_eq_getElem hu_lt, Option.getD_some]; exact List.getElem_mem hu_lt
      obtain ⟨m, hm, _⟩ := hF.2.1 _ hvm
      simp; omega
    · have hvm : (V[uIdx]?).getD 0 ∈ V := by
        rw [List.getElem?_eq_getElem hu_lt, Option.getD_some]; exact List.getElem_mem hu_lt
      have hnonroot : ∀ t < anc.length, F.parentOf ((F.parentOf)^[t] ((V[uIdx]?).getD 0)) ≠
            (F.parentOf)^[t] ((V[uIdx]?).getD 0) := by
        intro t ht
        rw [← (iter_parentIdxOf_valid_fwd hF hu_lt t).2.1]
        rcases t with _ | t'
        · exact (hstep_child hch).2
        · have hidx_eq : (parentIdxOf F G)^[t' + 1] uIdx = anc[anc.length - (t' + 1)].1 := by
            have := hiter_u (anc.length - (t' + 1)) (by omega)
            have heq : anc.length - (anc.length - (t' + 1)) = t' + 1 := by omega
            rwa [heq] at this
          rw [hidx_eq]
          have hch' := h.chain_ok (anc.length - (t' + 1) - 1) (by omega)
          have heq' : anc[anc.length - (t' + 1) - 1 + 1]'(by omega) =
              anc[anc.length - (t' + 1)]'(by omega) := by congr 1; omega
          rw [heq'] at hch'
          exact (hstep_child hch').2
      obtain ⟨m, hm, hfix⟩ := hF.2.1 _ hvm
      have hlt_depth : anc.length < F.depth := by
        by_contra hge
        exact hnonroot m (by omega) hfix
      have hinj : Set.InjOn (fun t => (F.parentOf)^[t] ((V[uIdx]?).getD 0))
          (Finset.range (anc.length + 1) : Set ℕ) := by
        intro a ha b hb hab
        by_contra hne
        have hlt_case : ∀ x y, x < y → y ≤ anc.length →
            (F.parentOf)^[x] ((V[uIdx]?).getD 0) = (F.parentOf)^[y] ((V[uIdx]?).getD 0) →
            False := by
          intro x y hxy hy hxy_eq
          have hcyc : (F.parentOf)^[y - x] ((F.parentOf)^[x] ((V[uIdx]?).getD 0)) =
              (F.parentOf)^[x] ((V[uIdx]?).getD 0) := by
            rw [← Function.iterate_add_apply, show y - x + x = y by omega, hxy_eq]
          have hxm : (F.parentOf)^[x] ((V[uIdx]?).getD 0) ∈ V := by
            have := (iter_parentIdxOf_valid_fwd hF hu_lt x)
            rw [← this.2.1, List.getElem?_eq_getElem this.1, Option.getD_some]
            exact List.getElem_mem this.1
          exact hnonroot x (by omega) (no_nontrivial_cycle_fwd hF hxm (by omega) hcyc)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt_case a b hlt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)) hab
        · exact hlt_case b a hgt (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) hab.symm
      have hcard : anc.length + 1 ≤ L := by
        calc anc.length + 1 = ((Finset.range (anc.length + 1)).image
              fun t => (F.parentOf)^[t] ((V[uIdx]?).getD 0)).card := by
              rw [Finset.card_image_of_injOn hinj, Finset.card_range]
          _ ≤ V.toFinset.card := Finset.card_le_card fun x hx => by
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx
              have ht := iter_parentIdxOf_valid_fwd hF hu_lt t
              rw [List.mem_toFinset, ← ht.2.1, List.getElem?_eq_getElem ht.1, Option.getD_some]
              exact List.getElem_mem ht.1
          _ ≤ L := List.toFinset_card_le _
      exact lt_min hlt_depth (by omega)
  exact ⟨hdep_lt, hiter_u⟩

theorem fwdCandList_elem_canon_link {I : BinCSPTDInstance} {anc : List (ℕ × ℕ)} {stk : List Bool}
    (hAnc : AncStack I anc stk) {p idx : ℕ}
    (hp : (anc = [] ∧ p = I.csp.graph.vertices.length) ∨
      ∃ hp0 : 0 < anc.length, p = anc[anc.length - 1].1)
    (hidx : idx < (fwdCandList I p).length) :
    fwdIsCanon I (((fwdCandList I p)[idx]?).getD 0) = true ∧
    ((anc = [] ∧ fwdIsRoot I (((fwdCandList I p)[idx]?).getD 0) = true) ∨
      ∃ h0 : 0 < anc.length,
        fwdIsChild I anc[anc.length - 1].1 (((fwdCandList I p)[idx]?).getD 0) = true) := by
  set c := ((fwdCandList I p)[idx]?).getD 0
  have hc_mem : c ∈ fwdCandList I p := by
    dsimp only [c]
    rw [List.getElem?_eq_getElem hidx, Option.getD_some]
    exact List.getElem_mem hidx
  rcases hp with ⟨rfl, rfl⟩ | ⟨h0, rfl⟩
  · have hm : c ∈ (List.range I.csp.graph.vertices.length).filter (fwdIsRoot I) := by
      simpa [fwdCandList_eq] using hc_mem
    have hrt : fwdIsRoot I c = true := (List.mem_filter.1 hm).2
    exact ⟨(Bool.and_eq_true_iff.1 hrt).1, Or.inl ⟨rfl, hrt⟩⟩
  · have hplt : anc[anc.length - 1].1 < I.csp.graph.vertices.length := by
      have := hAnc.all_canon anc[anc.length - 1] (List.getElem_mem (by omega))
      simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
    have hne : anc[anc.length - 1].1 ≠ I.csp.graph.vertices.length := by omega
    have hm : c ∈ (List.range I.csp.graph.vertices.length).filter
        (fwdIsChild I anc[anc.length - 1].1) := by
      simpa [fwdCandList_eq, hne] using hc_mem
    have hch : fwdIsChild I anc[anc.length - 1].1 c = true := (List.mem_filter.1 hm).2
    exact ⟨(Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hch).1).1, Or.inr ⟨h0, hch⟩⟩

/-! ### Unconditional soundness of `fwdStep` -/

private theorem tag6_sound {I : BinCSPTDInstance} {anc : List (ℕ × ℕ)} {stk extra : List Bool}
    (hAnc : AncStack I anc stk) {s jAcc lo hi : ℕ}
    (hs : s < anc.length) (hj : jAcc < 2 ^ fwdBitWidth I)
    (hlo : lo ≤ hi) (hhi : hi < fwdBitWidth I)
    (hs_cap : s ≤ fwdCap I)
    (T : TypedProgTree (fun r => fwdStep (r, I)) (mkFwdReg 6 s jAcc lo hi 0 0) (stk ++ extra))
    (hacc : T.Accepting) :
    ∀ pos, lo ≤ pos → pos ≤ hi →
      (dualRailPrefix (fwdBitWidth I) anc[s].2)[2 * pos +
        if jAcc.testBit (fwdBitWidth I - 1 - pos) then 0 else 1]? = some true := by
  have hj_cap : jAcc ≤ fwdCap I := le_of_lt (hj.trans (two_pow_fwdBitWidth_lt_fwdCap I))
  have hB_cap : fwdBitWidth I < fwdCap I := fwdBitWidth_lt_fwdCap I
  have hlo_cap : lo ≤ fwdCap I := by omega
  have hhi_cap : hi ≤ fwdCap I := by omega
  by_cases hlt : lo < hi
  · have hcmd : fwdStep (mkFwdReg 6 s jAcc lo hi 0 0, I) =
        .univ none (mkFwdReg 6 s jAcc lo ((lo + hi) / 2) 0 0)
          none (mkFwdReg 6 s jAcc ((lo + hi) / 2 + 1) hi 0 0) := by
      simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hs_cap, Nat.min_eq_left hj_cap,
        Nat.min_eq_left hlo_cap, Nat.min_eq_left hhi_cap, hlt]
    cases T with
    | halt h => rw [hcmd] at h; cases h
    | det h _ => rw [hcmd] at h; cases h
    | exist h _ _ => rw [hcmd] at h; cases h
    | univ h Tl Tr =>
      rw [hcmd] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := AROSMCmd.univ.inj h
      obtain ⟨haccL, haccR⟩ := hacc
      intro pos h1 h2
      by_cases hmid : pos ≤ (lo + hi) / 2
      · exact tag6_sound hAnc hs hj (by omega) (by omega) hs_cap
          (Tl.cast rfl (List.append_nil _))
          (TypedProgTree.Accepting_cast rfl (List.append_nil _) haccL) pos h1 hmid
      · exact tag6_sound hAnc hs hj (by omega) hhi hs_cap
          (Tr.cast rfl (List.append_nil _))
          (TypedProgTree.Accepting_cast rfl (List.append_nil _) haccR) pos (by omega) h2
  · have heq : hi = lo := by omega
    subst hi
    have hcmd : fwdStep (mkFwdReg 6 s jAcc lo lo 0 0, I) =
        .halt (2 + s * (2 * fwdBitWidth I) + 2 * lo +
          if jAcc.testBit (fwdBitWidth I - 1 - lo) then 0 else 1) := by
      simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hs_cap, Nat.min_eq_left hj_cap,
        Nat.min_eq_left hlo_cap]
    cases T with
    | det h _ => rw [hcmd] at h; cases h
    | exist h _ _ => rw [hcmd] at h; cases h
    | univ h _ _ => rw [hcmd] at h; cases h
    | halt h =>
      rw [hcmd] at h
      obtain rfl := AROSMCmd.halt.inj h
      intro pos h1 h2
      have hpeq : pos = lo := by omega
      subst pos
      have hidx_lt : 2 + s * (2 * fwdBitWidth I) + 2 * lo +
          (if jAcc.testBit (fwdBitWidth I - 1 - lo) then 0 else 1) < stk.length := by
        rw [hAnc.length_stk]
        have hmul : (s + 1) * (2 * fwdBitWidth I) ≤ anc.length * (2 * fwdBitWidth I) :=
          Nat.mul_le_mul_right _ (by omega)
        have hdist : (s + 1) * (2 * fwdBitWidth I) =
            s * (2 * fwdBitWidth I) + 2 * fwdBitWidth I := by ring
        split_ifs <;> omega
      have hget := hAnc.get_dualRail hs hhi (jAcc.testBit (fwdBitWidth I - 1 - lo))
      simp only [TypedProgTree.Accepting_halt, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hidx_lt] at hacc
      rw [List.getD_eq_getElem?_getD] at hget
      rw [hacc] at hget
      rw [dualRailPrefix_getElem? (fwdBitWidth I) anc[s].2 lo hhi]
      exact congrArg some hget.symm
termination_by hi - lo
decreasing_by all_goals omega

private theorem tag5_sound {I : BinCSPTDInstance} (hF : I.forest.IsValidFor I.csp.graph)
    {anc : List (ℕ × ℕ)} {stk extra : List Bool}
    (hAnc : AncStack I anc stk) {uIdx idx_u s r f : ℕ}
    (hu_can : fwdIsCanon I uIdx = true)
    (hlink : ∃ hp : 0 < anc.length, fwdIsChild I anc[anc.length - 1].1 uIdx = true)
    (hs : s < anc.length) (hr : r ≤ fwdBitWidth I) (hf : f < 2 ^ r)
    (hidx_u : idx_u < I.csp.domains.length)
    (T : TypedProgTree (fun reg => fwdStep (reg, I))
      (mkFwdReg 5 uIdx anc.length idx_u s r f) (stk ++ extra))
    (hacc : T.Accepting) :
    I.csp.allows ((I.csp.graph.vertices[anc[s].1]?).getD 0) ((I.csp.graph.vertices[uIdx]?).getD 0)
      ((I.csp.domains[anc[s].2]?).getD (0, 0)).2 ((I.csp.domains[idx_u]?).getD (0, 0)).2 := by
  have ⟨hdep_lt, hiter_u⟩ := ancStack_parent_and_depth hF hAnc hu_can (Or.inr hlink)
  have hu_cap : uIdx ≤ fwdCap I := by
    simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq] at hu_can
    simp only [fwdCap_eq]; omega
  have hdep_cap : anc.length ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hidx_cap : idx_u ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hs_cap : s ≤ fwdCap I := by omega
  have hr_cap : r ≤ fwdCap I := le_of_lt (hr.trans_lt (fwdBitWidth_lt_fwdCap I))
  have hf_cap : f ≤ fwdCap I := by
    have : 2 ^ r ≤ 2 ^ fwdBitWidth I := Nat.pow_le_pow_right (by norm_num) hr
    have := two_pow_fwdBitWidth_lt_fwdCap I; omega
  by_cases hlt : r < fwdBitWidth I
  · have hcmd : fwdStep (mkFwdReg 5 uIdx anc.length idx_u s r f, I) =
        .exist none (mkFwdReg 5 uIdx anc.length idx_u s (r + 1) (2 * f))
          none (mkFwdReg 5 uIdx anc.length idx_u s (r + 1) (2 * f + 1)) := by
      simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap,
        Nat.min_eq_left hidx_cap, Nat.min_eq_left hs_cap, Nat.min_eq_left hr_cap,
        Nat.min_eq_left hf_cap, hlt]
    cases T with
    | halt h => rw [hcmd] at h; cases h
    | det h _ => rw [hcmd] at h; cases h
    | univ h _ _ => rw [hcmd] at h; cases h
    | exist h b ch =>
      rw [hcmd] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := AROSMCmd.exist.inj h
      cases b
      · exact tag5_sound hF hAnc hu_can hlink hs (by omega)
          (by rw [pow_succ]; omega) hidx_u
          (ch.cast rfl (List.append_nil _))
          (TypedProgTree.Accepting_cast rfl (List.append_nil _) hacc)
      · exact tag5_sound hF hAnc hu_can hlink hs (by omega)
          (by rw [pow_succ]; omega) hidx_u
          (ch.cast rfl (List.append_nil _))
          (TypedProgTree.Accepting_cast rfl (List.append_nil _) hacc)
  · have hreq : r = fwdBitWidth I := by omega
    subst r
    have hancIdx : (parentIdxOf I.forest I.csp.graph)^[min (anc.length - s)
        I.csp.graph.vertices.length] (min uIdx I.csp.graph.vertices.length) = anc[s].1 := by
      have hu_lt : uIdx < I.csp.graph.vertices.length := by
        simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq] at hu_can; exact hu_can.1
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (le_of_lt hu_lt)]
      exact hiter_u s hs
    have hcmd : fwdStep (mkFwdReg 5 uIdx anc.length idx_u s (fwdBitWidth I) f, I) =
        if decide (f < I.csp.domains.length) &&
            decide (((I.csp.domains[f]?).getD (0, 0)).1 =
              (I.csp.graph.vertices[anc[s].1]?).getD 0) &&
            allowsB I.csp ((I.csp.graph.vertices[anc[s].1]?).getD 0)
              ((I.csp.graph.vertices[uIdx]?).getD 0)
              ((I.csp.domains[f]?).getD (0, 0)).2
              ((I.csp.domains[idx_u]?).getD (0, 0)).2 then
          .det none (mkFwdReg 6 s f 0 (fwdBitWidth I - 1) 0 0)
        else .halt 1 := by
      simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap,
        Nat.min_eq_left hidx_cap, Nat.min_eq_left hs_cap, Nat.min_eq_left hr_cap,
        Nat.min_eq_left hf_cap, hancIdx]
    split_ifs at hcmd with hok
    · cases T with
      | halt h => rw [hcmd] at h; cases h
      | exist h _ _ => rw [hcmd] at h; cases h
      | univ h _ _ => rw [hcmd] at h; cases h
      | det h ch =>
        rw [hcmd] at h
        obtain ⟨rfl, rfl⟩ := AROSMCmd.det.inj h
        have hBpos := fwdBitWidth_pos I
        have hall := tag6_sound hAnc hs hf (Nat.zero_le _) (by omega) hs_cap
          (ch.cast rfl (List.append_nil _))
          (TypedProgTree.Accepting_cast rfl (List.append_nil _) hacc)
        have hanc_lt : anc[s].2 < 2 ^ fwdBitWidth I :=
          (hAnc.all_dom anc[s] (List.getElem_mem hs)).1.trans (domLen_lt_two_pow_fwdBitWidth I)
        have hfeq : f = anc[s].2 := dualRailPrefix_eq_of_all_true hanc_lt hf
          fun pos hpos => hall pos (Nat.zero_le _) (by omega)
        subst f
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        exact (allowsB_eq_true_iff I.csp _ _ _ _).1 hok.2
    · cases T with
      | det h _ => rw [hcmd] at h; cases h
      | exist h _ _ => rw [hcmd] at h; cases h
      | univ h _ _ => rw [hcmd] at h; cases h
      | halt h =>
        rw [hcmd] at h
        obtain rfl := AROSMCmd.halt.inj h
        have h1 : (stk ++ extra).getD 1 false = false := by rw [hAnc.stk_eq]; rfl
        simp only [TypedProgTree.Accepting_halt, h1] at hacc
        exact absurd hacc (by decide)
termination_by fwdBitWidth I - r
decreasing_by all_goals omega

private theorem tag4_sound {I : BinCSPTDInstance} (hF : I.forest.IsValidFor I.csp.graph)
    {anc : List (ℕ × ℕ)} {stk extra : List Bool}
    (hAnc : AncStack I anc stk) {uIdx idx_u lo hi : ℕ}
    (hu_can : fwdIsCanon I uIdx = true)
    (hlink : ∃ hp : 0 < anc.length, fwdIsChild I anc[anc.length - 1].1 uIdx = true)
    (hidx_u : idx_u < I.csp.domains.length)
    (hlo : lo ≤ hi) (hhi : hi < anc.length)
    (T : TypedProgTree (fun reg => fwdStep (reg, I))
      (mkFwdReg 4 uIdx anc.length idx_u lo hi 0) (stk ++ extra))
    (hacc : T.Accepting) :
    ∀ s, lo ≤ s → ∀ (h2 : s ≤ hi),
      I.csp.graph.toSimpleGraph.Adj ((I.csp.graph.vertices[(anc[s]'(by omega)).1]?).getD 0)
        ((I.csp.graph.vertices[uIdx]?).getD 0) →
      I.csp.allows ((I.csp.graph.vertices[(anc[s]'(by omega)).1]?).getD 0)
        ((I.csp.graph.vertices[uIdx]?).getD 0)
        ((I.csp.domains[(anc[s]'(by omega)).2]?).getD (0, 0)).2
        ((I.csp.domains[idx_u]?).getD (0, 0)).2 := by
  have ⟨hdep_lt, hiter_u⟩ := ancStack_parent_and_depth hF hAnc hu_can (Or.inr hlink)
  have hu_lt : uIdx < I.csp.graph.vertices.length := by
    simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq] at hu_can; exact hu_can.1
  have hu_cap : uIdx ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hdep_cap : anc.length ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hidx_cap : idx_u ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hlo_cap : lo ≤ fwdCap I := by omega
  have hhi_cap : hi ≤ fwdCap I := by omega
  by_cases hlt : lo < hi
  · have hcmd : fwdStep (mkFwdReg 4 uIdx anc.length idx_u lo hi 0, I) =
        .univ none (mkFwdReg 4 uIdx anc.length idx_u lo ((lo + hi) / 2) 0)
          none (mkFwdReg 4 uIdx anc.length idx_u ((lo + hi) / 2 + 1) hi 0) := by
      simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap,
        Nat.min_eq_left hidx_cap, Nat.min_eq_left hlo_cap, Nat.min_eq_left hhi_cap, hlt]
    cases T with
    | halt h => rw [hcmd] at h; cases h
    | det h _ => rw [hcmd] at h; cases h
    | exist h _ _ => rw [hcmd] at h; cases h
    | univ h Tl Tr =>
      rw [hcmd] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := AROSMCmd.univ.inj h
      obtain ⟨haccL, haccR⟩ := hacc
      intro s h1 h2 hadj
      by_cases hmid : s ≤ (lo + hi) / 2
      · exact tag4_sound hF hAnc hu_can hlink hidx_u (by omega) (by omega)
          (Tl.cast rfl (List.append_nil _))
          (TypedProgTree.Accepting_cast rfl (List.append_nil _) haccL) s h1 hmid hadj
      · exact tag4_sound hF hAnc hu_can hlink hidx_u (by omega) hhi
          (Tr.cast rfl (List.append_nil _))
          (TypedProgTree.Accepting_cast rfl (List.append_nil _) haccR) s (by omega) h2 hadj
  · have heq : hi = lo := by omega
    subst hi
    have hancIdx : (parentIdxOf I.forest I.csp.graph)^[min (anc.length - lo)
        I.csp.graph.vertices.length] (min uIdx I.csp.graph.vertices.length) = anc[lo].1 := by
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (le_of_lt hu_lt)]
      exact hiter_u lo hhi
    intro s h1 h2 hadj
    have hseq : s = lo := by omega
    subst s
    have hadjB : isAdjB I.csp.graph ((I.csp.graph.vertices[anc[lo].1]?).getD 0)
        ((I.csp.graph.vertices[uIdx]?).getD 0) = true :=
      (isAdjB_eq_true_iff _ _ _).2 hadj
    have hcmd : fwdStep (mkFwdReg 4 uIdx anc.length idx_u lo lo 0, I) =
        .det none (mkFwdReg 5 uIdx anc.length idx_u lo 0 0) := by
      simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap,
        Nat.min_eq_left hidx_cap, Nat.min_eq_left hlo_cap, hancIdx, hadjB]
    cases T with
    | halt h => rw [hcmd] at h; cases h
    | exist h _ _ => rw [hcmd] at h; cases h
    | univ h _ _ => rw [hcmd] at h; cases h
    | det h ch =>
      rw [hcmd] at h
      obtain ⟨rfl, rfl⟩ := AROSMCmd.det.inj h
      exact tag5_sound hF hAnc hu_can hlink hhi (Nat.zero_le _) (by simp) hidx_u
        (ch.cast rfl (List.append_nil _))
        (TypedProgTree.Accepting_cast rfl (List.append_nil _) hacc)
termination_by hi - lo
decreasing_by all_goals omega

private def SubtreeSat (I : BinCSPTDInstance) (anc : List (ℕ × ℕ)) (uIdx : ℕ) : Prop :=
  ∃ η : ℕ → ℕ, (∀ vIdx < I.csp.graph.vertices.length, fwdIsCanon I vIdx = true →
      I.forest.IsAncestor ((I.csp.graph.vertices[uIdx]?).getD 0)
        ((I.csp.graph.vertices[vIdx]?).getD 0) →
      (((I.csp.graph.vertices[vIdx]?).getD 0), η ((I.csp.graph.vertices[vIdx]?).getD 0)) ∈
        I.csp.domains ∧
      (∀ p ∈ anc, I.csp.graph.toSimpleGraph.Adj ((I.csp.graph.vertices[p.1]?).getD 0)
          ((I.csp.graph.vertices[vIdx]?).getD 0) →
        I.csp.allows ((I.csp.graph.vertices[p.1]?).getD 0)
          ((I.csp.graph.vertices[vIdx]?).getD 0)
          ((I.csp.domains[p.2]?).getD (0, 0)).2
          (η ((I.csp.graph.vertices[vIdx]?).getD 0))) ∧
      (∀ wIdx < I.csp.graph.vertices.length, fwdIsCanon I wIdx = true →
        I.forest.IsAncestor ((I.csp.graph.vertices[uIdx]?).getD 0)
          ((I.csp.graph.vertices[wIdx]?).getD 0) →
        I.csp.graph.toSimpleGraph.Adj ((I.csp.graph.vertices[vIdx]?).getD 0)
          ((I.csp.graph.vertices[wIdx]?).getD 0) →
        I.csp.allows ((I.csp.graph.vertices[vIdx]?).getD 0)
          ((I.csp.graph.vertices[wIdx]?).getD 0)
          (η ((I.csp.graph.vertices[vIdx]?).getD 0))
          (η ((I.csp.graph.vertices[wIdx]?).getD 0))))

private theorem desc_child_unique {I : BinCSPTDInstance} (hF : I.forest.IsValidFor I.csp.graph)
    {uIdx vIdx : ℕ} (hu_can : fwdIsCanon I uIdx = true) (hv_can : fwdIsCanon I vIdx = true)
    (hne : vIdx ≠ uIdx)
    (hanc : I.forest.IsAncestor ((I.csp.graph.vertices[uIdx]?).getD 0)
      ((I.csp.graph.vertices[vIdx]?).getD 0)) :
    ∃ c ∈ fwdCandList I uIdx, I.forest.IsAncestor ((I.csp.graph.vertices[c]?).getD 0)
        ((I.csp.graph.vertices[vIdx]?).getD 0) := by
  set G := I.csp.graph; set V := G.vertices; set L := V.length; set F := I.forest
  have hu_lt : uIdx < L := by
    simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq] at hu_can; exact hu_can.1
  have hv_lt : vIdx < L := by
    simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq] at hv_can; exact hv_can.1
  classical
  have hex : ∃ m, (F.parentOf)^[m] ((V[vIdx]?).getD 0) = (V[uIdx]?).getD 0 := hanc
  set m := Nat.find hex
  have hm_eq : (F.parentOf)^[m] ((V[vIdx]?).getD 0) = (V[uIdx]?).getD 0 := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have h0' : m = 0 := by omega
    rw [h0'] at hm_eq
    exact hne (fwdIsCanon_eq_of_val_eq hv_can hu_can hm_eq)
  set c := (parentIdxOf F G)^[m - 1] vIdx
  have hc_valid := iter_parentIdxOf_valid_fwd hF hv_lt (m - 1)
  have hc_lt : c < L := hc_valid.1
  have hc_val : (V[c]?).getD 0 = (F.parentOf)^[m - 1] ((V[vIdx]?).getD 0) := hc_valid.2.1
  have hc_can : fwdIsCanon I c = true := by
    rcases Nat.eq_zero_or_pos (m - 1) with h0 | hp
    · simp only [c, h0, Function.iterate_zero_apply]; exact hv_can
    · simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hc_lt, hc_valid.2.2 hp⟩
  have hc_par_val : F.parentOf ((V[c]?).getD 0) = (V[uIdx]?).getD 0 := by
    rw [hc_val, ← Function.iterate_succ_apply' F.parentOf (m - 1), show (m - 1).succ = m by omega,
      hm_eq]
  have hc_nrt : F.parentOf ((V[c]?).getD 0) ≠ (V[c]?).getD 0 := by
    intro hfix
    rw [hc_par_val] at hfix
    have := Nat.find_min hex (by omega : m - 1 < m)
    exact this (by rw [← hc_val, ← hfix])
  have hc_par : parentIdxOf F G c = uIdx := by
    have h1 := iter_parentIdxOf_valid_fwd hF hc_lt 1
    have hcan_p : fwdIsCanon I (parentIdxOf F G c) = true := by
      simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1.1, h1.2.2 (by omega)⟩
    have hval_eq : (V[parentIdxOf F G c]?).getD 0 = (V[uIdx]?).getD 0 := by
      simpa [V, G, F, hc_par_val] using h1.2.1
    exact fwdIsCanon_eq_of_val_eq hcan_p hu_can hval_eq
  refine ⟨c, ?_, m - 1, hc_val.symm⟩
  have hneL : uIdx ≠ I.csp.graph.vertices.length := by dsimp only [L, V, G] at hu_lt; omega
  simp only [fwdCandList_eq]
  simp only [hneL, ↓reduceIte, List.mem_filter, List.mem_range]
  refine ⟨hc_lt, ?_⟩
  simp only [fwdIsChild_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  exact ⟨⟨hc_can, hc_nrt⟩, hc_par⟩

private theorem isAncestor_trans {F : ElimForestData} {a b c : ℕ}
    (h1 : F.IsAncestor a b) (h2 : F.IsAncestor b c) : F.IsAncestor a c := by
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  exact ⟨m1 + m2, by rw [Function.iterate_add_apply, hm2, hm1]⟩

private theorem cand_subtrees_disjoint {I : BinCSPTDInstance} (hF : I.forest.IsValidFor I.csp.graph)
    {p c1 c2 vIdx : ℕ} (hc1 : c1 ∈ fwdCandList I p) (hc2 : c2 ∈ fwdCandList I p)
    (_hv_lt : vIdx < I.csp.graph.vertices.length)
    (h1 : I.forest.IsAncestor ((I.csp.graph.vertices[c1]?).getD 0)
      ((I.csp.graph.vertices[vIdx]?).getD 0))
    (h2 : I.forest.IsAncestor ((I.csp.graph.vertices[c2]?).getD 0)
      ((I.csp.graph.vertices[vIdx]?).getD 0)) :
    c1 = c2 := by
  set G := I.csp.graph; set V := G.vertices; set L := V.length; set F := I.forest
  have hmem_info : ∀ c ∈ fwdCandList I p, c < L ∧ fwdIsCanon I c = true ∧
      (if p = L then F.parentOf ((V[c]?).getD 0) = (V[c]?).getD 0
       else F.parentOf ((V[c]?).getD 0) ≠ (V[c]?).getD 0 ∧ parentIdxOf F G c = p) := by
    intro c hc
    simp only [fwdCandList_eq] at hc
    split_ifs at hc with hpL
    · rw [List.mem_filter, List.mem_range] at hc
      simp only [fwdIsRoot_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1, hc.2.1, by simp [L, F, G, V, hpL, hc.2.2]⟩
    · rw [List.mem_filter, List.mem_range] at hc
      simp only [fwdIsChild_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at hc
      exact ⟨hc.1, hc.2.1.1, by simp [L, F, G, V, hpL, hc.2.1.2, hc.2.2]⟩
  obtain ⟨h1lt, h1can, h1info⟩ := hmem_info c1 hc1
  obtain ⟨h2lt, h2can, h2info⟩ := hmem_info c2 hc2
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  have hord : ∀ {a b ma mb : ℕ}, a < L → b < L → fwdIsCanon I a = true → fwdIsCanon I b = true →
      (if p = L then F.parentOf ((V[a]?).getD 0) = (V[a]?).getD 0
       else F.parentOf ((V[a]?).getD 0) ≠ (V[a]?).getD 0 ∧ parentIdxOf F G a = p) →
      (if p = L then F.parentOf ((V[b]?).getD 0) = (V[b]?).getD 0
       else F.parentOf ((V[b]?).getD 0) ≠ (V[b]?).getD 0 ∧ parentIdxOf F G b = p) →
      ma ≤ mb →
      (F.parentOf)^[ma] ((V[vIdx]?).getD 0) = (V[a]?).getD 0 →
      (F.parentOf)^[mb] ((V[vIdx]?).getD 0) = (V[b]?).getD 0 → a = b := by
    intro a b ma mb hal hbl hca hcb ha hb hle hma hmb
    have hdiff : (F.parentOf)^[mb - ma] ((V[a]?).getD 0) = (V[b]?).getD 0 := by
      rw [← hma, ← Function.iterate_add_apply, show mb - ma + ma = mb by omega, hmb]
    by_cases h0 : mb - ma = 0
    · rw [h0] at hdiff; exact fwdIsCanon_eq_of_val_eq hca hcb hdiff
    · split_ifs at ha hb with hpL
      · have hfix : ∀ t, (F.parentOf)^[t] ((V[a]?).getD 0) = (V[a]?).getD 0 := by
          intro t; induction t with
          | zero => rfl
          | succ t ih => rw [Function.iterate_succ_apply', ih, ha]
        rw [hfix] at hdiff; exact fwdIsCanon_eq_of_val_eq hca hcb hdiff
      · have hva : F.parentOf ((V[a]?).getD 0) = (V[p]?).getD 0 := by
          have := (iter_parentIdxOf_valid_fwd hF hal 1).2.1
          simpa [ha.2] using this.symm
        have hvb : F.parentOf ((V[b]?).getD 0) = (V[p]?).getD 0 := by
          have := (iter_parentIdxOf_valid_fwd hF hbl 1).2.1
          simpa [hb.2] using this.symm
        have hcyc : (F.parentOf)^[mb - ma] ((V[b]?).getD 0) = (V[b]?).getD 0 := by
          rw [show mb - ma = (mb - ma - 1) + 1 by omega, Function.iterate_succ_apply, hvb, ← hva,
            ← Function.iterate_succ_apply, show (mb - ma - 1).succ = mb - ma by omega, hdiff]
        have hbm : (V[b]?).getD 0 ∈ V := by
          rw [List.getElem?_eq_getElem hbl, Option.getD_some]; exact List.getElem_mem hbl
        exact False.elim (hb.1 (no_nontrivial_cycle_fwd hF hbm (by omega) hcyc))
  rcases le_total m1 m2 with hle | hle
  · exact hord h1lt h2lt h1can h2can h1info h2info hle hm1 hm2
  · exact (hord h2lt h1lt h2can h1can h2info h1info hle hm2 hm1).symm

private theorem glue_subtreeSat {I : BinCSPTDInstance} (hF : I.forest.IsValidFor I.csp.graph)
    {anc : List (ℕ × ℕ)} {uIdx acc : ℕ} (hu_can : fwdIsCanon I uIdx = true)
    (hacc_lt : acc < I.csp.domains.length)
    (hacc_v : ((I.csp.domains[acc]?).getD (0, 0)).1 = (I.csp.graph.vertices[uIdx]?).getD 0)
    (hanc_compat : ∀ p ∈ anc, I.csp.graph.toSimpleGraph.Adj ((I.csp.graph.vertices[p.1]?).getD 0)
        ((I.csp.graph.vertices[uIdx]?).getD 0) →
      I.csp.allows ((I.csp.graph.vertices[p.1]?).getD 0) ((I.csp.graph.vertices[uIdx]?).getD 0)
        ((I.csp.domains[p.2]?).getD (0, 0)).2 ((I.csp.domains[acc]?).getD (0, 0)).2)
    (hchildren : ∀ c ∈ fwdCandList I uIdx, SubtreeSat I (anc ++ [(uIdx, acc)]) c) :
    SubtreeSat I anc uIdx := by
  set G := I.csp.graph; set V := G.vertices; set D := I.csp.domains
  classical
  choose ηc hηc using fun (c : {c // c ∈ fwdCandList I uIdx}) => hchildren c.1 c.2
  let η : ℕ → ℕ := fun v =>
    if v = (V[uIdx]?).getD 0 then ((D[acc]?).getD (0, 0)).2
    else if h : ∃ c : {c // c ∈ fwdCandList I uIdx}, I.forest.IsAncestor ((V[c.1]?).getD 0) v then
      ηc (Classical.choose h) v
    else 0
  refine ⟨η, fun vIdx hv_lt hv_can hv_anc => ?_⟩
  by_cases hvu : vIdx = uIdx
  · subst hvu
    have hηu : η ((V[vIdx]?).getD 0) = ((D[acc]?).getD (0, 0)).2 := by simp [η]
    refine ⟨?_, fun p hp hadj => by rw [hηu]; exact hanc_compat p hp hadj,
      fun wIdx hw_lt hw_can hw_anc hadj => ?_⟩
    · rw [hηu, ← hacc_v, List.getElem?_eq_getElem hacc_lt, Option.getD_some]
      exact List.getElem_mem hacc_lt
    · by_cases hwu : wIdx = vIdx
      · subst hwu; exact absurd hadj (G.toSimpleGraph.loopless.irrefl _)
      · obtain ⟨c, hc, hcw⟩ := desc_child_unique hF hu_can hw_can hwu hw_anc
        have hex : ∃ c' : {c // c ∈ fwdCandList I vIdx},
            I.forest.IsAncestor ((V[c'.1]?).getD 0) ((V[wIdx]?).getD 0) := ⟨⟨c, hc⟩, hcw⟩
        have hne_val : (V[wIdx]?).getD 0 ≠ (V[vIdx]?).getD 0 :=
          fun he => hwu (fwdIsCanon_eq_of_val_eq hw_can hu_can he)
        have hηw : η ((V[wIdx]?).getD 0) = ηc (Classical.choose hex) ((V[wIdx]?).getD 0) := by
          dsimp only [η]; simp only [hne_val, hex, ↓reduceIte, ↓reduceDIte]
        have hsat_w := hηc (Classical.choose hex) wIdx hw_lt hw_can (Classical.choose_spec hex)
        rw [hηu, hηw]
        exact hsat_w.2.1 (vIdx, acc) (by simp) hadj
  · obtain ⟨c, hc, hcv⟩ := desc_child_unique hF hu_can hv_can hvu hv_anc
    have hexv : ∃ c' : {c // c ∈ fwdCandList I uIdx},
        I.forest.IsAncestor ((V[c'.1]?).getD 0) ((V[vIdx]?).getD 0) := ⟨⟨c, hc⟩, hcv⟩
    have hne_v : (V[vIdx]?).getD 0 ≠ (V[uIdx]?).getD 0 :=
      fun he => hvu (fwdIsCanon_eq_of_val_eq hv_can hu_can he)
    have hηv : η ((V[vIdx]?).getD 0) = ηc (Classical.choose hexv) ((V[vIdx]?).getD 0) := by
      dsimp only [η]; simp only [hne_v, hexv, ↓reduceIte, ↓reduceDIte]
    have hsat_v := hηc (Classical.choose hexv) vIdx hv_lt hv_can (Classical.choose_spec hexv)
    refine ⟨by rw [hηv]; exact hsat_v.1,
      fun p hp hadj => by rw [hηv]; exact hsat_v.2.1 p (List.mem_append_left _ hp) hadj,
      fun wIdx hw_lt hw_can hw_anc hadj => ?_⟩
    by_cases hwu : wIdx = uIdx
    · subst hwu
      have hηu : η ((V[wIdx]?).getD 0) = ((D[acc]?).getD (0, 0)).2 := by simp [η]
      rw [hηv, hηu]
      exact I.csp.allows_symm.1 (hsat_v.2.1 (wIdx, acc) (by simp) hadj.symm)
    · obtain ⟨cw, hcw_mem, hcw⟩ := desc_child_unique hF hu_can hw_can hwu hw_anc
      have hexw : ∃ c' : {c // c ∈ fwdCandList I uIdx},
          I.forest.IsAncestor ((V[c'.1]?).getD 0) ((V[wIdx]?).getD 0) := ⟨⟨cw, hcw_mem⟩, hcw⟩
      have hne_w : (V[wIdx]?).getD 0 ≠ (V[uIdx]?).getD 0 :=
        fun he => hwu (fwdIsCanon_eq_of_val_eq hw_can hu_can he)
      have hηw : η ((V[wIdx]?).getD 0) = ηc (Classical.choose hexw) ((V[wIdx]?).getD 0) := by
        dsimp only [η]; simp only [hne_w, hexw, ↓reduceIte, ↓reduceDIte]
      have hvm : (V[vIdx]?).getD 0 ∈ V := by
        rw [List.getElem?_eq_getElem hv_lt, Option.getD_some]; exact List.getElem_mem hv_lt
      have hwm : (V[wIdx]?).getD 0 ∈ V := by
        rw [List.getElem?_eq_getElem hw_lt, Option.getD_some]; exact List.getElem_mem hw_lt
      have hsame : Classical.choose hexv = Classical.choose hexw := by
        apply Subtype.ext
        rcases hF.2.2 _ hvm _ hwm hadj with hvw | hwv
        · exact cand_subtrees_disjoint hF (Classical.choose hexv).2 (Classical.choose hexw).2 hw_lt
            (isAncestor_trans (Classical.choose_spec hexv) hvw)
            (Classical.choose_spec hexw)
        · exact cand_subtrees_disjoint hF (Classical.choose hexv).2 (Classical.choose hexw).2 hv_lt
            (Classical.choose_spec hexv)
            (isAncestor_trans (Classical.choose_spec hexw) hwv)
      rw [hηv, hηw, ← hsame]
      exact hsat_v.2.2 wIdx hw_lt hw_can (by rw [hsame]; exact Classical.choose_spec hexw) hadj

private theorem tag1_sound_of_tag2 {I : BinCSPTDInstance} {anc : List (ℕ × ℕ)} {stk : List Bool}
    {p : ℕ} (hp_cap : p ≤ fwdCap I) (hdep_cap : anc.length ≤ fwdCap I)
    (htag2 : ∀ idx < (fwdCandList I p).length, ∀ (T : TypedProgTree (fun reg => fwdStep (reg, I))
        (mkFwdReg 2 (((fwdCandList I p)[idx]?).getD 0) anc.length 0 0 0 0) stk),
        T.Accepting → SubtreeSat I anc (((fwdCandList I p)[idx]?).getD 0))
    {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < (fwdCandList I p).length)
    (T : TypedProgTree (fun reg => fwdStep (reg, I))
      (mkFwdReg 1 p lo hi anc.length 0 0) stk)
    (hacc : T.Accepting) :
    ∀ idx, lo ≤ idx → idx ≤ hi → SubtreeSat I anc (((fwdCandList I p)[idx]?).getD 0) := by
  have hclen_le : (fwdCandList I p).length ≤ I.csp.graph.vertices.length := by
    simp only [fwdCandList_eq]
    split_ifs <;> exact (List.length_filter_le _ _).trans (by simp)
  have hlo_cap : lo ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hhi_cap : hi ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  by_cases hlt : lo < hi
  · set m := weightedMid (fwdCandWeight I p) lo hi
    have hm_spec := weightedMid_spec (fwdCandWeight I p) (le_of_lt hlt)
    have hcmd : fwdStep (mkFwdReg 1 p lo hi anc.length 0 0, I) =
        if m = lo then
          .univ none (mkFwdReg 1 p lo lo anc.length 0 0)
            none (mkFwdReg 1 p (lo + 1) hi anc.length 0 0)
        else if m = hi then
          .univ none (mkFwdReg 1 p hi hi anc.length 0 0)
            none (mkFwdReg 1 p lo (hi - 1) anc.length 0 0)
        else
          .univ none (mkFwdReg 1 p lo (m - 1) anc.length 0 0)
            none (mkFwdReg 10 p m hi anc.length 0 0) := by
      simp [fwdStep_some, mkFwdReg_eq, m, Nat.min_eq_left hp_cap, Nat.min_eq_left hlo_cap,
        Nat.min_eq_left hhi_cap, Nat.min_eq_left hdep_cap, hlt]
    split_ifs at hcmd with hml hmh
    · cases T with
      | halt h => rw [hcmd] at h; cases h
      | det h _ => rw [hcmd] at h; cases h
      | exist h _ _ => rw [hcmd] at h; cases h
      | univ h Tl Tr =>
        rw [hcmd] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := AROSMCmd.univ.inj h
        obtain ⟨haccL, haccR⟩ := hacc
        intro idx h1 h2
        by_cases hidx : idx = lo
        · subst idx
          exact tag1_sound_of_tag2 hp_cap hdep_cap htag2 le_rfl (by omega)
            (Tl.cast rfl (List.append_nil _))
            (TypedProgTree.Accepting_cast rfl (List.append_nil _) haccL) lo le_rfl le_rfl
        · exact tag1_sound_of_tag2 hp_cap hdep_cap htag2 (by omega) hhi
            (Tr.cast rfl (List.append_nil _))
            (TypedProgTree.Accepting_cast rfl (List.append_nil _) haccR) idx (by omega) h2
    · cases T with
      | halt h => rw [hcmd] at h; cases h
      | det h _ => rw [hcmd] at h; cases h
      | exist h _ _ => rw [hcmd] at h; cases h
      | univ h Tl Tr =>
        rw [hcmd] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := AROSMCmd.univ.inj h
        obtain ⟨haccL, haccR⟩ := hacc
        intro idx h1 h2
        by_cases hidx : idx = hi
        · subst idx
          exact tag1_sound_of_tag2 hp_cap hdep_cap htag2 le_rfl hhi
            (Tl.cast rfl (List.append_nil _))
            (TypedProgTree.Accepting_cast rfl (List.append_nil _) haccL) hi le_rfl le_rfl
        · exact tag1_sound_of_tag2 hp_cap hdep_cap htag2 (by omega) (by omega)
            (Tr.cast rfl (List.append_nil _))
            (TypedProgTree.Accepting_cast rfl (List.append_nil _) haccR) idx h1 (by omega)
    · cases T with
      | halt h => rw [hcmd] at h; cases h
      | det h _ => rw [hcmd] at h; cases h
      | exist h _ _ => rw [hcmd] at h; cases h
      | univ h Tl Tr10 =>
        rw [hcmd] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := AROSMCmd.univ.inj h
        obtain ⟨haccL, haccR10⟩ := hacc
        have hm_cap : m ≤ fwdCap I := by omega
        have hcmd10 : fwdStep (mkFwdReg 10 p m hi anc.length 0 0, I) =
            .univ none (mkFwdReg 1 p m m anc.length 0 0)
              none (mkFwdReg 1 p (m + 1) hi anc.length 0 0) := by
          simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hp_cap, Nat.min_eq_left hm_cap,
            Nat.min_eq_left hhi_cap, Nat.min_eq_left hdep_cap]
        cases Tr10 with
        | halt h10 => rw [hcmd10] at h10; cases h10
        | det h10 _ => rw [hcmd10] at h10; cases h10
        | exist h10 _ _ => rw [hcmd10] at h10; cases h10
        | univ h10 Tm Tr =>
          rw [hcmd10] at h10
          obtain ⟨rfl, rfl, rfl, rfl⟩ := AROSMCmd.univ.inj h10
          obtain ⟨haccM, haccR⟩ := haccR10
          intro idx h1 h2
          by_cases hjm : idx < m
          · exact tag1_sound_of_tag2 hp_cap hdep_cap htag2 (by omega) (by omega)
              (Tl.cast rfl (List.append_nil _))
              (TypedProgTree.Accepting_cast rfl (List.append_nil _) haccL) idx h1 (by omega)
          · by_cases hjmeq : idx = m
            · subst idx
              exact tag1_sound_of_tag2 hp_cap hdep_cap htag2 le_rfl (by omega)
                (Tm.cast rfl (by simp))
                (TypedProgTree.Accepting_cast rfl (by simp) haccM) m le_rfl le_rfl
            · exact tag1_sound_of_tag2 hp_cap hdep_cap htag2 (by omega) hhi
                (Tr.cast rfl (by simp))
                (TypedProgTree.Accepting_cast rfl (by simp) haccR) idx (by omega) h2
  · have heq : hi = lo := by omega
    subst hi
    have hcmd : fwdStep (mkFwdReg 1 p lo lo anc.length 0 0, I) =
        .det none (mkFwdReg 2 (((fwdCandList I p)[lo]?).getD 0) anc.length 0 0 0 0) := by
      simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hp_cap, Nat.min_eq_left hlo_cap,
        Nat.min_eq_left hdep_cap]
    cases T with
    | halt h => rw [hcmd] at h; cases h
    | exist h _ _ => rw [hcmd] at h; cases h
    | univ h _ _ => rw [hcmd] at h; cases h
    | det h T2 =>
      rw [hcmd] at h
      obtain ⟨rfl, rfl⟩ := AROSMCmd.det.inj h
      intro idx h1 h2
      have hidx : idx = lo := by omega
      subst idx
      exact htag2 lo hhi (T2.cast rfl (List.append_nil _))
        (TypedProgTree.Accepting_cast rfl (List.append_nil _) hacc)
termination_by hi - lo
decreasing_by all_goals omega

private theorem tag2_and_tag1_sound {I : BinCSPTDInstance} (hF : I.forest.IsValidFor I.csp.graph) :
    ∀ (rem : ℕ) {anc : List (ℕ × ℕ)} {stk : List Bool},
      I.csp.graph.vertices.length - anc.length ≤ rem →
      AncStack I anc stk →
      (∀ {uIdx r acc : ℕ}, fwdIsCanon I uIdx = true →
        ((anc = [] ∧ fwdIsRoot I uIdx = true) ∨
          ∃ hp : 0 < anc.length, fwdIsChild I anc[anc.length - 1].1 uIdx = true) →
        r ≤ fwdBitWidth I → acc < 2 ^ r →
        ∀ (T : TypedProgTree (fun reg => fwdStep (reg, I))
          (mkFwdReg 2 uIdx anc.length r acc 0 0) (stk ++ dualRailPrefix r acc)),
          T.Accepting → SubtreeSat I anc uIdx) ∧
      (∀ {p lo hi : ℕ}, ((anc = [] ∧ p = I.csp.graph.vertices.length) ∨
          ∃ hp : 0 < anc.length, p = anc[anc.length - 1].1) →
        lo ≤ hi → hi < (fwdCandList I p).length →
        ∀ (T : TypedProgTree (fun reg => fwdStep (reg, I))
          (mkFwdReg 1 p lo hi anc.length 0 0) stk), T.Accepting →
          ∀ idx, lo ≤ idx → idx ≤ hi →
            SubtreeSat I anc (((fwdCandList I p)[idx]?).getD 0)) := by
  intro rem
  induction rem with
  | zero =>
    intro anc stk hrem hAnc
    have hge : I.csp.graph.vertices.length ≤ anc.length := by omega
    refine ⟨?_, ?_⟩
    · intro uIdx r acc hu_can hlink _ _ _ _
      have ⟨hdep_lt, _⟩ := ancStack_parent_and_depth hF hAnc hu_can hlink
      omega
    · intro p lo hi hp hlo hhi _ _ idx _ _
      obtain ⟨hc_can, hlink⟩ := fwdCandList_elem_canon_link hAnc hp (by omega : lo < _)
      have ⟨hdep_lt, _⟩ := ancStack_parent_and_depth hF hAnc hc_can hlink
      omega
  | succ rem ih =>
    intro anc stk hrem hAnc
    have htag2 : ∀ {uIdx : ℕ}, fwdIsCanon I uIdx = true →
        ((anc = [] ∧ fwdIsRoot I uIdx = true) ∨
          ∃ hp : 0 < anc.length, fwdIsChild I anc[anc.length - 1].1 uIdx = true) →
        ∀ {r acc : ℕ}, r ≤ fwdBitWidth I → acc < 2 ^ r →
        ∀ (T : TypedProgTree (fun reg => fwdStep (reg, I))
          (mkFwdReg 2 uIdx anc.length r acc 0 0) (stk ++ dualRailPrefix r acc)),
          T.Accepting → SubtreeSat I anc uIdx := by
      intro uIdx hu_can hlink
      have ⟨hdep_lt, _⟩ := ancStack_parent_and_depth hF hAnc hu_can hlink
      have hu_lt : uIdx < I.csp.graph.vertices.length := by
        simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq] at hu_can; exact hu_can.1
      have hu_cap : uIdx ≤ fwdCap I := by simp only [fwdCap_eq]; omega
      have hdep_cap : anc.length ≤ fwdCap I := by simp only [fwdCap_eq]; omega
      intro r
      suffices ∀ (k : ℕ) {r acc : ℕ}, fwdBitWidth I - r = k → r ≤ fwdBitWidth I → acc < 2 ^ r →
          ∀ (T : TypedProgTree (fun reg => fwdStep (reg, I))
            (mkFwdReg 2 uIdx anc.length r acc 0 0) (stk ++ dualRailPrefix r acc)),
            T.Accepting → SubtreeSat I anc uIdx from fun {acc} hr ha T hacc =>
        this (fwdBitWidth I - r) rfl hr ha T hacc
      intro k
      induction k with
      | zero =>
        intro r acc hkr hr ha T hacc
        have hreq : r = fwdBitWidth I := by omega
        subst r
        have hr_cap : fwdBitWidth I ≤ fwdCap I := le_of_lt (fwdBitWidth_lt_fwdCap I)
        have ha_cap : acc ≤ fwdCap I := le_of_lt (ha.trans (two_pow_fwdBitWidth_lt_fwdCap I))
        have hcmd : fwdStep (mkFwdReg 2 uIdx anc.length (fwdBitWidth I) acc 0 0, I) =
            if decide (acc < I.csp.domains.length) &&
                decide (((I.csp.domains[acc]?).getD (0, 0)).1 =
                  (I.csp.graph.vertices[uIdx]?).getD 0)
            then
              if anc.length = 0 then
                .univ none (mkFwdReg 8 0 0 0 0 0 0) none (mkFwdReg 7 uIdx anc.length 0 0 0 0)
              else
                .univ none (mkFwdReg 4 uIdx anc.length acc 0 (anc.length - 1) 0)
                  none (mkFwdReg 7 uIdx anc.length 0 0 0 0)
            else .halt 1 := by
          simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap,
            Nat.min_eq_left hr_cap, Nat.min_eq_left ha_cap]
        have hdesc : ∀ (hok : acc < I.csp.domains.length ∧
              ((I.csp.domains[acc]?).getD (0, 0)).1 = (I.csp.graph.vertices[uIdx]?).getD 0)
            (Tdesc : TypedProgTree (fun reg => fwdStep (reg, I))
              (mkFwdReg 7 uIdx anc.length 0 0 0 0) (stk ++ dualRailPrefix (fwdBitWidth I) acc)),
            Tdesc.Accepting → ∀ c ∈ fwdCandList I uIdx, SubtreeSat I (anc ++ [(uIdx, acc)]) c := by
          intro hok Tdesc haccD
          have hAnc' : AncStack I (anc ++ [(uIdx, acc)])
              (stk ++ dualRailPrefix (fwdBitWidth I) acc) :=
            hAnc.extend hu_can hok.1 hok.2 hlink
          have hcmd7 : fwdStep (mkFwdReg 7 uIdx anc.length 0 0 0 0, I) =
              if (fwdCandList I uIdx).length = 0 then .halt 0
              else .det none (mkFwdReg 1 uIdx 0 ((fwdCandList I uIdx).length - 1)
                (anc.length + 1) 0 0) := by
            simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap]
          split_ifs at hcmd7 with hcl0
          · intro c hc; rw [List.length_eq_zero_iff] at hcl0; rw [hcl0] at hc; simp at hc
          · cases Tdesc with
            | halt h => rw [hcmd7] at h; cases h
            | exist h _ _ => rw [hcmd7] at h; cases h
            | univ h _ _ => rw [hcmd7] at h; cases h
            | det h T1 =>
              rw [hcmd7] at h
              obtain ⟨rfl, rfl⟩ := AROSMCmd.det.inj h
              have hlen' : anc.length + 1 = (anc ++ [(uIdx, acc)]).length := by simp
              have hrem' : I.csp.graph.vertices.length - (anc ++ [(uIdx, acc)]).length ≤ rem := by
                rw [← hlen']; omega
              have hp' : ∃ hp0 : 0 < (anc ++ [(uIdx, acc)]).length,
                  uIdx = (anc ++ [(uIdx, acc)])[(anc ++ [(uIdx, acc)]).length - 1].1 :=
                ⟨by omega, by simp⟩
              have hreg_eq : mkFwdReg 1 uIdx 0 ((fwdCandList I uIdx).length - 1)
                  (anc.length + 1) 0 0 =
                  mkFwdReg 1 uIdx 0 ((fwdCandList I uIdx).length - 1)
                    (anc ++ [(uIdx, acc)]).length 0 0 := by rw [hlen']
              have h1 := (ih hrem' hAnc').2 (p := uIdx) (lo := 0)
                (hi := (fwdCandList I uIdx).length - 1) (Or.inr hp') (Nat.zero_le _)
                (by omega) (T1.cast hreg_eq (List.append_nil _))
                (TypedProgTree.Accepting_cast hreg_eq (List.append_nil _) haccD)
              intro c hc
              obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hc
              have hsat := h1 idx (Nat.zero_le _) (by omega)
              rwa [List.getElem?_eq_getElem hidx, Option.getD_some, hget] at hsat
        split_ifs at hcmd with hok h0
        · cases T with
          | halt h => rw [hcmd] at h; cases h
          | det h _ => rw [hcmd] at h; cases h
          | exist h _ _ => rw [hcmd] at h; cases h
          | univ h _ Tdesc =>
            rw [hcmd] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := AROSMCmd.univ.inj h
            obtain ⟨_, haccD⟩ := hacc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            have hnil : anc = [] := List.eq_nil_of_length_eq_zero h0
            exact glue_subtreeSat hF hu_can hok.1 hok.2 (fun p hp => by simp [hnil] at hp)
              (hdesc hok (Tdesc.cast rfl (List.append_nil _))
                (TypedProgTree.Accepting_cast rfl (List.append_nil _) haccD))
        · cases T with
          | halt h => rw [hcmd] at h; cases h
          | det h _ => rw [hcmd] at h; cases h
          | exist h _ _ => rw [hcmd] at h; cases h
          | univ h Tver Tdesc =>
            rw [hcmd] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := AROSMCmd.univ.inj h
            obtain ⟨haccV, haccD⟩ := hacc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            have hlink_pos : ∃ hp : 0 < anc.length,
                fwdIsChild I anc[anc.length - 1].1 uIdx = true := by
              rcases hlink with ⟨rfl, _⟩ | hpos
              · simp at h0
              · exact hpos
            have h4 := tag4_sound hF hAnc hu_can hlink_pos hok.1 (Nat.zero_le _) (by omega)
              (Tver.cast rfl (List.append_nil _))
              (TypedProgTree.Accepting_cast rfl (List.append_nil _) haccV)
            refine glue_subtreeSat hF hu_can hok.1 hok.2 (fun p hp hadj => ?_)
              (hdesc hok (Tdesc.cast rfl (List.append_nil _))
                (TypedProgTree.Accepting_cast rfl (List.append_nil _) haccD))
            obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hp
            exact h4 s (Nat.zero_le _) (by omega) hadj
        · cases T with
          | det h _ => rw [hcmd] at h; cases h
          | exist h _ _ => rw [hcmd] at h; cases h
          | univ h _ _ => rw [hcmd] at h; cases h
          | halt h =>
            rw [hcmd] at h
            obtain rfl := AROSMCmd.halt.inj h
            have hstk1 : (stk ++ dualRailPrefix (fwdBitWidth I) acc).getD 1 false = false := by
              rw [hAnc.stk_eq]; rfl
            simp only [TypedProgTree.Accepting_halt, hstk1] at hacc
            exact absurd hacc (by decide)
      | succ k ihk =>
        intro r acc hkr hr ha T hacc
        have hlt : r < fwdBitWidth I := by omega
        have hr_cap : r ≤ fwdCap I := le_of_lt (hlt.trans (fwdBitWidth_lt_fwdCap I))
        have ha_cap : acc ≤ fwdCap I := by
          have : 2 ^ r ≤ 2 ^ fwdBitWidth I := Nat.pow_le_pow_right (by norm_num) hr
          have := two_pow_fwdBitWidth_lt_fwdCap I; omega
        have hcmd : fwdStep (mkFwdReg 2 uIdx anc.length r acc 0 0, I) =
            .exist (some false) (mkFwdReg 3 uIdx anc.length r (2 * acc) 0 0)
              (some true) (mkFwdReg 3 uIdx anc.length r (2 * acc + 1) 0 0) := by
          simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap,
            Nat.min_eq_left hr_cap, Nat.min_eq_left ha_cap, hlt]
        cases T with
        | halt h => rw [hcmd] at h; cases h
        | det h _ => rw [hcmd] at h; cases h
        | univ h _ _ => rw [hcmd] at h; cases h
        | exist h b T3 =>
          rw [hcmd] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := AROSMCmd.exist.inj h
          have hacc'_cap : 2 * acc + (if b then 1 else 0) ≤ fwdCap I := by
            have : 2 ^ (r + 1) ≤ 2 ^ fwdBitWidth I :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have : 2 * acc + (if b then 1 else 0) < 2 ^ (r + 1) := by
              rw [pow_succ]; split_ifs <;> omega
            have := two_pow_fwdBitWidth_lt_fwdCap I; omega
          simp only [TypedProgTree.Accepting_exist] at hacc
          cases b
          · let hT3 : TypedProgTree (fun r0 => fwdStep (r0, I))
                (mkFwdReg 3 uIdx anc.length r (2 * acc) 0 0)
                (stk ++ dualRailPrefix r acc ++ (some false).toList) :=
              T3.cast (by simp) (by simp)
            have hacc3 : hT3.Accepting := TypedProgTree.Accepting_cast (by simp) (by simp) hacc
            have hcmd3 : fwdStep (mkFwdReg 3 uIdx anc.length r (2 * acc) 0 0, I) =
                .det (some true) (mkFwdReg 2 uIdx anc.length (r + 1) (2 * acc) 0 0) := by
              simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap,
                Nat.min_eq_left hr_cap,
                Nat.min_eq_left (by simpa using hacc'_cap : 2 * acc ≤ fwdCap I)]
            generalize hT3' : hT3 = T3' at hacc3
            cases T3' with
            | halt h3 => rw [hcmd3] at h3; cases h3
            | exist h3 _ _ => rw [hcmd3] at h3; cases h3
            | univ h3 _ _ => rw [hcmd3] at h3; cases h3
            | det h3 T2 =>
              rw [hcmd3] at h3
              obtain ⟨rfl, rfl⟩ := AROSMCmd.det.inj h3
              have hstk_eq : stk ++ dualRailPrefix r acc ++ (some false).toList ++
                  (some true).toList = stk ++ dualRailPrefix (r + 1) (2 * acc) := by
                have := dualRailPrefix_step r acc false
                simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false] at this
                rw [this, List.append_assoc, List.append_assoc]; rfl
              exact ihk (r := r + 1) (acc := 2 * acc) (by omega) (by omega)
                (by rw [pow_succ]; omega) (T2.cast rfl hstk_eq)
                (TypedProgTree.Accepting_cast rfl hstk_eq hacc3)
          · let hT3 : TypedProgTree (fun r0 => fwdStep (r0, I))
                (mkFwdReg 3 uIdx anc.length r (2 * acc + 1) 0 0)
                (stk ++ dualRailPrefix r acc ++ (some true).toList) :=
              T3.cast (by simp) (by simp)
            have hacc3 : hT3.Accepting := TypedProgTree.Accepting_cast (by simp) (by simp) hacc
            have hcmd3 : fwdStep (mkFwdReg 3 uIdx anc.length r (2 * acc + 1) 0 0, I) =
                .det (some false) (mkFwdReg 2 uIdx anc.length (r + 1) (2 * acc + 1) 0 0) := by
              simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap,
                Nat.min_eq_left hr_cap,
                Nat.min_eq_left (by simpa using hacc'_cap : 2 * acc + 1 ≤ fwdCap I)]
            generalize hT3' : hT3 = T3' at hacc3
            cases T3' with
            | halt h3 => rw [hcmd3] at h3; cases h3
            | exist h3 _ _ => rw [hcmd3] at h3; cases h3
            | univ h3 _ _ => rw [hcmd3] at h3; cases h3
            | det h3 T2 =>
              rw [hcmd3] at h3
              obtain ⟨rfl, rfl⟩ := AROSMCmd.det.inj h3
              have hstk_eq : stk ++ dualRailPrefix r acc ++ (some true).toList ++
                  (some false).toList = stk ++ dualRailPrefix (r + 1) (2 * acc + 1) := by
                have := dualRailPrefix_step r acc true
                simp only [↓reduceIte, Bool.not_true] at this
                rw [this, List.append_assoc, List.append_assoc]; rfl
              exact ihk (r := r + 1) (acc := 2 * acc + 1) (by omega) (by omega)
                (by rw [pow_succ]; omega) (T2.cast rfl hstk_eq)
                (TypedProgTree.Accepting_cast rfl hstk_eq hacc3)
    refine ⟨fun hu_can hlink hr ha T hacc => htag2 hu_can hlink hr ha T hacc, ?_⟩
    intro p lo hi hp hlo hhi T hacc
    have hp_cap : p ≤ fwdCap I := by
      rcases hp with ⟨_, rfl⟩ | ⟨h0, rfl⟩
      · simp only [fwdCap_eq]; omega
      · have := hAnc.all_canon anc[anc.length - 1] (List.getElem_mem (by omega))
        simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq] at this
        simp only [fwdCap_eq]; omega
    have hdep_cap : anc.length ≤ fwdCap I := by
      obtain ⟨hc_can, hlink⟩ := fwdCandList_elem_canon_link hAnc hp (by omega : lo < _)
      have ⟨hdep_lt, _⟩ := ancStack_parent_and_depth hF hAnc hc_can hlink
      simp only [fwdCap_eq]; omega
    refine tag1_sound_of_tag2 hp_cap hdep_cap (fun idx hidx T2 hacc2 => ?_) hlo hhi T hacc
    obtain ⟨hc_can, hlink⟩ := fwdCandList_elem_canon_link hAnc hp hidx
    have hstk0 : stk = stk ++ dualRailPrefix 0 0 := (List.append_nil stk).symm
    exact htag2 hc_can hlink (Nat.zero_le _) (by simp)
      (T2.cast rfl hstk0) (TypedProgTree.Accepting_cast rfl hstk0 hacc2)

/-- Unconditional soundness of the `BinCSPTD` AROSM program `fwdStep`. -/
theorem fwdTree_sound (I : BinCSPTDInstance)
    (T : TypedProgTree (fun r => fwdStep (r, I)) none []) (hacc : T.Accepting) :
    I ∈ BinCSPTD := by
  have hcmd0 : fwdStep (none, I) =
      if checkValidForest I.forest I.csp.graph then .det (some true) (mkFwdReg 0 0 0 0 0 0 0)
      else .halt 0 := rfl
  split_ifs at hcmd0 with hvf
  · have hF : I.forest.IsValidFor I.csp.graph := (checkValidForest_eq_true_iff _ _).1 hvf
    cases T with
    | halt h => rw [hcmd0] at h; cases h
    | exist h _ _ => rw [hcmd0] at h; cases h
    | univ h _ _ => rw [hcmd0] at h; cases h
    | det h T0 =>
      rw [hcmd0] at h
      obtain ⟨rfl, rfl⟩ := AROSMCmd.det.inj h
      set G := I.csp.graph; set V := G.vertices; set L := V.length
      have hcmd_tag0 : fwdStep (mkFwdReg 0 0 0 0 0 0 0, I) =
          if (fwdCandList I L).length = 0 then .det (some false) (mkFwdReg 8 0 0 0 0 0 0)
          else .det (some false) (mkFwdReg 1 L 0 ((fwdCandList I L).length - 1) 0 0 0) := by
        simp [fwdStep_some, mkFwdReg_eq, L, V, G]
      have hroots : ∀ r ∈ fwdCandList I L, SubtreeSat I [] r := by
        split_ifs at hcmd_tag0 with hr0
        · intro r hr; rw [List.length_eq_zero_iff] at hr0; rw [hr0] at hr; simp at hr
        · cases T0 with
          | halt h0 => rw [hcmd_tag0] at h0; cases h0
          | exist h0 _ _ => rw [hcmd_tag0] at h0; cases h0
          | univ h0 _ _ => rw [hcmd_tag0] at h0; cases h0
          | det h0 T1 =>
            rw [hcmd_tag0] at h0
            obtain ⟨rfl, rfl⟩ := AROSMCmd.det.inj h0
            have h1 := (tag2_and_tag1_sound hF L (anc := []) (stk := [true, false])
              (by dsimp only [L, V, G]; omega) (AncStack.empty I)).2 (p := L) (lo := 0)
              (hi := (fwdCandList I L).length - 1) (Or.inl ⟨rfl, rfl⟩) (Nat.zero_le _)
              (by omega) T1 hacc
            intro r hr
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hr
            have hsat := h1 idx (Nat.zero_le _) (by omega)
            rwa [List.getElem?_eq_getElem hidx, Option.getD_some, hget] at hsat
      refine ⟨hF, ?_⟩
      have hex_root : ∀ v ∈ V, ∃ r ∈ fwdCandList I L, I.forest.IsAncestor ((V[r]?).getD 0) v := by
        intro v hv
        obtain ⟨m, hm, hfix⟩ := hF.2.1 v hv
        have hmem_m : (I.forest.parentOf)^[m] v ∈ V := by
          clear hm hfix; induction m with
          | zero => exact hv
          | succ m ihm => rw [Function.iterate_succ_apply']; exact hF.1 _ ihm
        set r := fwdFirstIdx V ((I.forest.parentOf)^[m] v)
        have hr_sp := fwdFirstIdx_spec hmem_m
        refine ⟨r, ?_, m, hr_sp.2.1.symm⟩
        simp only [fwdCandList_eq]
        simp only [L, V, G, ↓reduceIte, List.mem_filter, List.mem_range]
        refine ⟨hr_sp.1, ?_⟩
        simp only [fwdIsRoot_eq, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fwdIsCanon_firstIdx hmem_m, by rw [hr_sp.2.1]; exact hfix⟩
      classical
      choose ηr hηr using fun (r : {r // r ∈ fwdCandList I L}) => hroots r.1 r.2
      let η : ℕ → ℕ := fun v =>
        if h : ∃ r : {r // r ∈ fwdCandList I L}, I.forest.IsAncestor ((V[r.1]?).getD 0) v then
          ηr (Classical.choose h) v
        else 0
      refine ⟨η, fun u hu => ?_, fun u hu v hv hadj => ?_⟩
      · obtain ⟨r, hr, hru⟩ := hex_root u hu
        have hex : ∃ r' : {r // r ∈ fwdCandList I L}, I.forest.IsAncestor ((V[r'.1]?).getD 0) u :=
          ⟨⟨r, hr⟩, hru⟩
        have hηu : η u = ηr (Classical.choose hex) u := by
          dsimp only [η]; simp only [hex, ↓reduceDIte]
        set uIdx := fwdFirstIdx V u
        have hu_sp := fwdFirstIdx_spec hu
        have hu_can : fwdIsCanon I uIdx = true := fwdIsCanon_firstIdx hu
        have hsat := hηr (Classical.choose hex) uIdx hu_sp.1 hu_can
          (by rw [hu_sp.2.1]; exact Classical.choose_spec hex)
        have h1 := hsat.1
        rw [hu_sp.2.1] at h1
        rw [hηu]; exact h1
      · obtain ⟨ru, hru_m, hru⟩ := hex_root u hu
        obtain ⟨rv, hrv_m, hrv⟩ := hex_root v hv
        have hexu : ∃ r' : {r // r ∈ fwdCandList I L}, I.forest.IsAncestor ((V[r'.1]?).getD 0) u :=
          ⟨⟨ru, hru_m⟩, hru⟩
        have hexv : ∃ r' : {r // r ∈ fwdCandList I L}, I.forest.IsAncestor ((V[r'.1]?).getD 0) v :=
          ⟨⟨rv, hrv_m⟩, hrv⟩
        have hηu : η u = ηr (Classical.choose hexu) u := by
          dsimp only [η]; simp only [hexu, ↓reduceDIte]
        have hηv : η v = ηr (Classical.choose hexv) v := by
          dsimp only [η]; simp only [hexv, ↓reduceDIte]
        set uIdx := fwdFirstIdx V u; set vIdx := fwdFirstIdx V v
        have hu_sp := fwdFirstIdx_spec hu; have hv_sp := fwdFirstIdx_spec hv
        have hsame : Classical.choose hexu = Classical.choose hexv := by
          apply Subtype.ext
          rcases hF.2.2 u hu v hv hadj with huv | hvu
          · exact cand_subtrees_disjoint hF (Classical.choose hexu).2 (Classical.choose hexv).2
              hv_sp.1
              (by rw [hv_sp.2.1]; exact isAncestor_trans (Classical.choose_spec hexu) huv)
              (by rw [hv_sp.2.1]; exact Classical.choose_spec hexv)
          · exact cand_subtrees_disjoint hF (Classical.choose hexu).2 (Classical.choose hexv).2
              hu_sp.1
              (by rw [hu_sp.2.1]; exact Classical.choose_spec hexu)
              (by rw [hu_sp.2.1]; exact isAncestor_trans (Classical.choose_spec hexv) hvu)
        have hsat := hηr (Classical.choose hexu) uIdx hu_sp.1 (fwdIsCanon_firstIdx hu)
          (by rw [hu_sp.2.1]; exact Classical.choose_spec hexu)
        have h2 := hsat.2.2 vIdx hv_sp.1 (fwdIsCanon_firstIdx hv)
          (by rw [hv_sp.2.1, hsame]; exact Classical.choose_spec hexv)
          (by rw [hu_sp.2.1, hv_sp.2.1]; exact hadj)
        rw [hu_sp.2.1, hv_sp.2.1] at h2
        rw [hηu, hηv, ← hsame]; exact h2
  · cases T with
    | det h _ => rw [hcmd0] at h; cases h
    | exist h _ _ => rw [hcmd0] at h; cases h
    | univ h _ _ => rw [hcmd0] at h; cases h
    | halt h =>
      rw [hcmd0] at h
      obtain rfl := AROSMCmd.halt.inj h
      simp [TypedProgTree.Accepting_halt] at hacc

end

end Papers.arxiv_2208_12543
