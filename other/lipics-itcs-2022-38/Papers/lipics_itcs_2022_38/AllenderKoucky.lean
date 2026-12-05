module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brynmor Chapman and R. Ryan Williams,
   "Smaller ACC0 Circuits for Symmetric Functions", lipics-itcs-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.lipics_itcs_2022_38.SymCircuits
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Allender–Koucký Threshold Reduction and Multiplicative `CC⁰` Tradeoff (Theorem 3)
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- **Allender–Koucký threshold downward self-reduction**: for `B ≥ 2`, `h ≥ 0`, `n ≤ B ^ h`, and
any threshold `T`, `decide (T ≤ weight x)` is computed by a symmetric-gate circuit of depth
`≤ 5 * h + 4`, fan-in `≤ max (B ^ 2) (h + 3)`, and size `≤ 15 * (h + 2) ^ 2 * B ^ (h + 2)`. -/
theorem allender_koucky_threshold_reduction {B : ℕ} (hB : 2 ≤ B) (h n T : ℕ) (hn : n ≤ B ^ h) :
    ∃ (g : ℕ) (P : Program symSignature n g) (outW : Wire n g),
      g ≤ 15 * (h + 2) ^ 2 * B ^ (h + 2) ∧
      P.depth ≤ 5 * h + 4 ∧
      SymFanInLe P (max (B ^ 2) (h + 3)) ∧
      ∀ x : BitString n,
        P.trace symInterpretation x outW = decide (T ≤ BitString.weight x) := by
  classical
  by_cases hT_big : B ^ (h + 1) ≤ T
  · -- Always `false` since `weight x ≤ n ≤ B ^ h < B ^ (h + 1) ≤ T`.
    let constFalse : Line symSignature n 0 := ⟨⟨0, fun _ => false⟩, fun i => i.elim0⟩
    refine ⟨1, Program.gate Program.empty constFalse, .gate ⟨0, by omega⟩, ?_, ?_, ?_, fun x => ?_⟩
    · have h1 : 1 ≤ B ^ (h + 2) := Nat.one_le_pow _ B (by omega)
      have h2 : 1 ≤ 15 * (h + 2) ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
      exact (show 1 = 1 * 1 from rfl).trans_le (Nat.mul_le_mul h2 h1)
    · rw [Program.depth_gate, Program.depth_empty]
      simp only [Line.depth, constFalse, Fin.foldl_zero]; omega
    · intro j
      have hj : j = Fin.last 0 := Fin.eq_zero j
      rw [hj, Program.lines_gate_last]; simp [constFalse, Line.mapWires]
    · have h1 : BitString.weight x ≤ n := by simpa using BitString.weight_le x
      have h2 : B ^ h < B ^ (h + 1) := by
        rw [pow_succ']; have := pow_pos (by omega : 0 < B) h; nlinarith
      have hnot : ¬ T ≤ BitString.weight x := by omega
      have hev : (Program.gate Program.empty constFalse).eval symInterpretation x 0 = false :=
        Program.eval_gate_last Program.empty constFalse symInterpretation x
      rw [decide_eq_false hnot]
      exact hev
  have hT_lt : T < B ^ (h + 1) := by omega
  obtain ⟨g0, P0, out0, hg0, hP0_dep, hP0_fan, hP0_sum⟩ := exists_sym_baseB_adder hB h n hn
  let tDig (r : Fin (h + 1)) : ℕ := (T / B ^ r.val) % B
  -- Layer A (depth +1): `GT_r := [d_r > tDig r]` and `EQ_r := [d_r = tDig r]` (`2 * (h + 1)`
  -- gates).
  let LAKey := Bool × Fin (h + 1) -- `false` = GT, `true` = EQ
  let NA := Fintype.card LAKey
  let eA : Fin NA ≃ LAKey := (Fintype.equivFinOfCardEq rfl).symm
  let lineA (idx : Fin NA) : Line symSignature n g0 :=
    let ⟨isEq, r⟩ := eA idx
    ⟨⟨B - 1, fun w => if isEq then decide (w.val = tDig r) else decide (tDig r < w.val)⟩,
      fun u => out0 r u⟩
  let PA : Program symSignature n (g0 + NA) := addSymLayer P0 lineA NA le_rfl
  -- Layer B (depth +1): `h + 2` AND gates:
  -- index `r < h + 1`: `GT_r ∧ ⋀_{r < i < h + 1} EQ_i`; index `h + 1`: `⋀_{i < h + 1} EQ_i`.
  let NB := h + 2
  let lineB (k : Fin NB) : Line symSignature n (g0 + NA) :=
    if hk : k.val < h + 1 then
      let arity := h + 1 - k.val
      ⟨⟨arity, fun w => decide (w.val = arity)⟩,
        fun pos =>
          if h0 : pos.val = 0 then
            .gate (Fin.natAdd g0 (eA.symm (false, ⟨k.val, hk⟩)))
          else
            .gate (Fin.natAdd g0 (eA.symm (true,
              ⟨k.val + pos.val, by have hp : pos.val < arity := pos.isLt; omega⟩)))⟩
    else
      ⟨⟨h + 1, fun w => decide (w.val = h + 1)⟩,
        fun pos => .gate (Fin.natAdd g0 (eA.symm (true, pos)))⟩
  let PB : Program symSignature n (g0 + NA + NB) := addSymLayer PA lineB NB le_rfl
  -- Layer C (depth +1): 1 OR gate over all `NB = h + 2` outputs of `PB`.
  let lineC : Line symSignature n (g0 + NA + NB) :=
    ⟨⟨NB, fun w => decide (1 ≤ w.val)⟩, fun k => .gate (Fin.natAdd (g0 + NA) k)⟩
  let PC : Program symSignature n (g0 + NA + NB + 1) := Program.gate PB lineC
  have hPA_dep : PA.depth ≤ 5 * h + 2 := (addSymLayer_depth_le P0 lineA NA le_rfl).trans (by omega)
  have hPB_dep : PB.depth ≤ 5 * h + 3 := (addSymLayer_depth_le PA lineB NB le_rfl).trans (by omega)
  have hPC_dep : PC.depth ≤ 5 * h + 4 := by
    rw [Program.depth_gate, max_le_iff]
    refine ⟨by omega, (Line.depth_le_add_one_iff _ _).2 fun a => ?_⟩
    exact (Program.wireDepths_le_depth PB _).trans hPB_dep
  have hPA_fan : SymFanInLe PA (max (B ^ 2) (h + 3)) :=
    addSymLayer_fanIn P0 lineA NA le_rfl (fun j => (hP0_fan j).trans (by omega)) fun idx => by
      have hB1 : B - 1 ≤ B ^ 2 := by
        rw [sq]; exact (Nat.sub_le B 1).trans (Nat.le_mul_of_pos_right B (by omega))
      dsimp only [lineA]
      rcases eA idx with ⟨isEq, r⟩
      exact hB1.trans (le_max_left _ _)
  have hPB_fan : SymFanInLe PB (max (B ^ 2) (h + 3)) :=
    addSymLayer_fanIn PA lineB NB le_rfl hPA_fan fun k => by
      dsimp only [lineB]; split_ifs <;> dsimp only <;> omega
  have hPC_fan : SymFanInLe PC (max (B ^ 2) (h + 3)) := by
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Program.lines_gate_last]; simp only [lineC, NB, Line.mapWires]; omega
    · simpa [PC] using hPB_fan j'
  have hsz : g0 + NA + NB + 1 ≤ 15 * (h + 2) ^ 2 * B ^ (h + 2) := by
    have hNA : NA = 2 * (h + 1) := by simp [NA, LAKey, Fintype.card_prod]
    have hB2 : 1 ≤ B ^ (h + 2) := Nat.one_le_pow _ B (by omega)
    have h1 : g0 ≤ 12 * (h + 2) ^ 2 * B ^ (h + 2) :=
      hg0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (by omega) 2)))
    have h2 : NA + NB + 1 ≤ 3 * (h + 2) ^ 2 * B ^ (h + 2) := by
      have : NA + NB + 1 ≤ 3 * (h + 2) ^ 2 := by rw [hNA]; dsimp [NB]; nlinarith
      exact this.trans (Nat.le_mul_of_pos_right _ hB2)
    calc g0 + NA + NB + 1 = g0 + (NA + NB + 1) := by ring
      _ ≤ 12 * (h + 2) ^ 2 * B ^ (h + 2) + 3 * (h + 2) ^ 2 * B ^ (h + 2) := Nat.add_le_add h1 h2
      _ = 15 * (h + 2) ^ 2 * B ^ (h + 2) := by ring
  refine ⟨g0 + NA + NB + 1, PC, .gate (Fin.last _), hsz, hPC_dep, hPC_fan, fun x => ?_⟩
  let dVal (r : Fin (h + 1)) : ℕ :=
    BitString.weight (fun u : Fin (B - 1) => P0.trace symInterpretation x (out0 r u))
  have hd_lt : ∀ r : Fin (h + 1), dVal r < B := fun r => by
    have : dVal r ≤ B - 1 := by
      simpa using BitString.weight_le (fun u : Fin (B -
        1) => P0.trace symInterpretation x (out0 r u))
    omega
  have ht_lt : ∀ r : Fin (h + 1), tDig r < B := fun r => Nat.mod_lt _ (by omega)
  have hT_sum : ∑ r : Fin (h + 1), tDig r * B ^ r.val = T := by
    have hgen : ∀ k : ℕ, ∀ m : ℕ, m < B ^ k →
        ∑ r : Fin k, ((m / B ^ r.val) % B) * B ^ r.val = m := by
      intro k
      induction k with
      | zero => intro m hm; simp at hm; simp [hm]
      | succ k ihk =>
        intro m hm
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
        have hlt_div : m / B < B ^ k := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hm)
        have hrest : ∑ r : Fin k, (m / (B * B ^ r.val) % B) * (B * B ^ r.val) =
            B * ∑ r : Fin k, ((m / B) / B ^ r.val % B) * B ^ r.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Nat.div_div_eq_div_mul]; ring
        rw [hrest, ihk (m / B) hlt_div, add_comm, Nat.div_add_mod]
    exact hgen (h + 1) T hT_lt
  -- Lexicographic comparison lemma for base-`B` expansions.
  have hlex : T ≤ BitString.weight x ↔
      (∀ r : Fin (h + 1), dVal r = tDig r) ∨
      ∃ k : Fin (h + 1), tDig k < dVal k ∧ ∀ i : Fin (h + 1), k.val < i.val → dVal i = tDig i := by
    rw [← hP0_sum x, ← hT_sum]
    have hbound_all : ∀ (k : ℕ) (c : Fin k → ℕ), (∀ r, c r < B) →
        ∑ r : Fin k, c r * B ^ r.val < B ^ k := by
      intro k
      induction k with
      | zero => intro _ _; simp
      | succ k' ihk' =>
        intro c hc
        rw [Fin.sum_univ_castSucc]
        have h1 := ihk' (fun r => c r.castSucc) (fun r => hc r.castSucc)
        have h2 : c (Fin.last k') < B := hc (Fin.last k')
        simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
        calc ∑ x : Fin k', c x.castSucc * B ^ x.val + c (Fin.last k') * B ^ k'
            < B ^ k' + c (Fin.last k') * B ^ k' := Nat.add_lt_add_right h1 _
          _ = (1 + c (Fin.last k')) * B ^ k' := by ring
          _ ≤ B * B ^ k' := Nat.mul_le_mul_right _ (by omega)
          _ = B ^ (k' + 1) := (pow_succ' B k').symm
    have hgen : ∀ (k : ℕ) (a b : Fin k → ℕ), (∀ r, a r < B) → (∀ r, b r < B) →
        (∑ r : Fin k, a r * B ^ r.val ≤ ∑ r : Fin k, b r * B ^ r.val ↔
          (∀ r : Fin k, b r = a r) ∨
          ∃ j : Fin k, a j < b j ∧ ∀ i : Fin k, j.val < i.val → b i = a i) := by
      intro k
      induction k with
      | zero => intro a b _ _; simp
      | succ k ihk =>
        intro a b ha hb
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hA_lt := hbound_all k (fun r => a r.castSucc) (fun r => ha r.castSucc)
        have hB_lt := hbound_all k (fun r => b r.castSucc) (fun r => hb r.castSucc)
        simp only [Fin.val_castSucc, Fin.val_last] at hA_lt hB_lt ⊢
        rcases lt_trichotomy (a (Fin.last k)) (b (Fin.last k)) with hlt | heq | hgt
        · constructor
          · intro _; right; exact ⟨Fin.last k, hlt, fun i hi => by simp at hi; omega⟩
          · intro _
            have hdiff : a (Fin.last k) + 1 ≤ b (Fin.last k) := hlt
            have hstep : a (Fin.last k) * B ^ k + B ^ k ≤ b (Fin.last k) * B ^ k := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hdiff
            omega
        · rw [heq, Nat.add_le_add_iff_right,
          ihk _ _ (fun r => ha r.castSucc) (fun r => hb r.castSucc)]
          constructor
          · rintro (hall | ⟨j, hj1, hj2⟩)
            · left; intro r; refine Fin.lastCases heq.symm hall r
            · right; refine ⟨j.castSucc, hj1, fun i hi => ?_⟩
              refine Fin.lastCases (fun _ => heq.symm)
                (fun i' hi' => hj2 i' (by simpa using hi')) i hi
          · rintro (hall | ⟨j, hj1, hj2⟩)
            · left; intro r; exact hall r.castSucc
            · right
              refine Fin.lastCases (fun h1 _ => absurd heq h1.ne) (fun j' h1 h2 =>
                ⟨j', h1, fun i' hi' => h2 i'.castSucc (by simpa using hi')⟩) j hj1 hj2
        · constructor
          · intro hle
            have hdiff : b (Fin.last k) + 1 ≤ a (Fin.last k) := hgt
            have hstep : b (Fin.last k) * B ^ k + B ^ k ≤ a (Fin.last k) * B ^ k := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hdiff
            omega
          · rintro (hall | ⟨j, hj1, hj2⟩)
            · have := hall (Fin.last k); omega
            · by_cases hjl : j = Fin.last k
              · subst hjl; omega
              · have hne : j.val ≠ k := fun h => hjl (Fin.ext h)
                have hlt_j : j.val < k := by have := j.isLt; omega
                have := hj2 (Fin.last k) (by simpa [Fin.val_last] using hlt_j)
                omega
    exact hgen (h + 1) tDig dVal ht_lt hd_lt
  -- Relate `PC.trace` to `hlex`.
  have hPC_iff : PC.trace symInterpretation x (.gate (Fin.last _)) = true ↔
      (∀ r : Fin (h + 1), dVal r = tDig r) ∨
      ∃ k : Fin (h + 1), tDig k < dVal k ∧ ∀ i : Fin (h + 1), k.val < i.val → dVal i = tDig i := by
    simp only [PC, Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last,
      lineC, Line.eval, symInterpretation_apply, decide_eq_true_eq]
    have hor : ∀ (m : ℕ) (v : BitString m), 1 ≤ BitString.weight v ↔ ∃ a : Fin m, v a = true := by
      intro m v
      rw [BitString.weight_eq_sum_toNat]
      constructor
      · intro h1; by_contra hall; push Not at hall
        have h0 : ∑ a : Fin m, (v a).toNat = 0 := Finset.sum_eq_zero fun a _ => by
          have : v a = false := by cases hv : v a <;> simp_all
          simp [this]
        omega
      · rintro ⟨a, ha⟩
        have := Finset.single_le_sum (f := fun b : Fin m => (v b).toNat)
          (fun _ _ => Nat.zero_le _) (mem_univ a)
        simpa [ha] using this
    have hand : ∀ (m : ℕ) (v : BitString m), BitString.weight v = m ↔ ∀ a : Fin m, v a = true := by
      intro m v
      rw [BitString.weight_eq_sum_toNat]
      constructor
      · intro h a; by_contra ha
        have haf : v a = false := by cases hv : v a <;> simp_all
        have hlt : ∑ b : Fin m, (v b).toNat < m := by
          rw [← Finset.add_sum_erase _ _ (mem_univ a), haf, Bool.toNat_false, zero_add]
          calc ∑ b ∈ univ.erase a, (v b).toNat
              ≤ ∑ _b ∈ univ.erase a, 1 := Finset.sum_le_sum fun b _ => by cases v b <;> decide
            _ = #(univ.erase a) := by simp
            _ = m - 1 := by simp [Finset.card_erase_of_mem]
            _ < m := Nat.sub_lt (Nat.pos_of_ne_zero (Fin.pos a).ne') one_pos
        omega
      · intro hall; simp [hall]
    have hPA_GT : ∀ r : Fin (h + 1),
        PA.trace symInterpretation x (.gate (Fin.natAdd g0 (eA.symm (false, r)))) =
          decide (tDig r < dVal r) := fun r => by
      rw [addSymLayer_trace_new]
      simp only [Fin.eta, lineA]
      rw [eA.apply_symm_apply]
      simp only [Line.eval, symInterpretation_apply, dVal, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hPA_EQ : ∀ r : Fin (h + 1),
        PA.trace symInterpretation x (.gate (Fin.natAdd g0 (eA.symm (true, r)))) =
          decide (dVal r = tDig r) := fun r => by
      rw [addSymLayer_trace_new]
      simp only [Fin.eta, lineA]
      rw [eA.apply_symm_apply]
      simp only [Line.eval, symInterpretation_apply, dVal, ↓reduceIte]
      rfl
    rw [hor]
    simp only [Function.comp_apply]
    constructor
    · rintro ⟨k, hk⟩
      have htrB : PB.trace symInterpretation x (.gate (Fin.natAdd (g0 + NA) k)) = true := hk
      rw [addSymLayer_trace_new] at htrB
      simp only [Fin.eta, lineB] at htrB
      by_cases hkl : k.val < h + 1
      · simp only [hkl, ↓reduceDIte] at htrB
        simp only [Line.eval, symInterpretation_apply, decide_eq_true_eq] at htrB
        rw [hand] at htrB
        simp only [Function.comp_apply] at htrB
        right
        refine ⟨⟨k.val, hkl⟩, ?_, fun i hi => ?_⟩
        · have h0 := htrB ⟨0, by omega⟩
          simp only [↓reduceDIte] at h0
          change PA.trace symInterpretation x
            (.gate (Fin.natAdd g0 (eA.symm (false, ⟨k.val, hkl⟩)))) = true at h0
          rw [hPA_GT, decide_eq_true_iff] at h0
          exact h0
        · have hik : k.val < i.val := hi
          have hp := htrB ⟨i.val - k.val, by omega⟩
          have hne : ¬ i.val - k.val = 0 := by omega
          simp only [hne, ↓reduceDIte] at hp
          have hidx : (⟨k.val + (i.val - k.val), by omega⟩ : Fin (h + 1)) = i := by
            ext; dsimp; omega
          rw [hidx] at hp
          change PA.trace symInterpretation x
            (.gate (Fin.natAdd g0 (eA.symm (true, i)))) = true at hp
          rw [hPA_EQ, decide_eq_true_iff] at hp
          exact hp
      · simp only [hkl, ↓reduceDIte] at htrB
        simp only [Line.eval, symInterpretation_apply, decide_eq_true_eq] at htrB
        rw [hand] at htrB
        simp only [Function.comp_apply] at htrB
        left
        intro r
        have hr := htrB r
        change PA.trace symInterpretation x
          (.gate (Fin.natAdd g0 (eA.symm (true, r)))) = true at hr
        rw [hPA_EQ, decide_eq_true_iff] at hr
        exact hr
    · rintro (hall | ⟨k, hk1, hk2⟩)
      · refine ⟨Fin.last (h + 1), ?_⟩
        change PB.trace symInterpretation x (.gate (Fin.natAdd (g0 + NA) (Fin.last (h + 1)))) = true
        rw [addSymLayer_trace_new]
        simp only [lineB, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
        simp only [Line.eval, symInterpretation_apply, decide_eq_true_eq]
        rw [hand]
        simp only [Function.comp_apply]
        intro r
        change PA.trace symInterpretation x (.gate (Fin.natAdd g0 (eA.symm (true, r)))) = true
        rw [hPA_EQ, decide_eq_true_iff]
        exact hall r
      · refine ⟨k.castSucc, ?_⟩
        change PB.trace symInterpretation x (.gate (Fin.natAdd (g0 + NA) k.castSucc)) = true
        rw [addSymLayer_trace_new]
        simp only [Fin.eta, lineB, Fin.val_castSucc, k.isLt, ↓reduceDIte]
        simp only [Line.eval, symInterpretation_apply, decide_eq_true_eq]
        rw [hand]
        simp only [Function.comp_apply]
        intro pos
        by_cases h0 : pos.val = 0
        · simp only [h0, ↓reduceDIte]
          change PA.trace symInterpretation x
            (.gate (Fin.natAdd g0 (eA.symm (false, ⟨k.val, k.isLt⟩)))) = true
          rw [hPA_GT, decide_eq_true_iff]
          exact hk1
        · simp only [h0, ↓reduceDIte]
          have hpos : pos.val < h + 1 - k.val := pos.isLt
          change PA.trace symInterpretation x
            (.gate (Fin.natAdd g0 (eA.symm (true, ⟨k.val + pos.val, by omega⟩)))) = true
          rw [hPA_EQ, decide_eq_true_iff]
          exact hk2 ⟨k.val + pos.val, by omega⟩ (by dsimp; omega)
  cases hres : PC.trace symInterpretation x (.gate (Fin.last _))
  · symm
    simp only [decide_eq_false_iff_not]
    intro hle
    have := hPC_iff.2 (hlex.1 hle)
    rw [hres] at this; cases this
  · symm
    simp only [decide_eq_true_eq]
    exact hlex.2 (hPC_iff.1 hres)

/-! ### Generic Substitution of Symmetric Gates by Depth-3 `MOD_m` Circuits -/

private def embedModWire {n gQ a k : ℕ} (args : Fin a → Wire n gQ) :
    Wire a k → Wire n (gQ + k)
  | .input i => (args i).castAdd k
  | .gate j => .gate (Fin.natAdd gQ j)

private def embedModProg {n gQ a : ℕ} (Q : Program modSignature n gQ) (args : Fin a → Wire n gQ) :
    {k : ℕ} → Program modSignature a k → Program modSignature n (gQ + k)
  | _, .empty => Q
  | _, .gate R l => .gate (embedModProg Q args R) (l.mapWires (embedModWire args))

/-- Substitute every gate in `P : Program symSignature n g` (with fan-in `≤ S`) by a depth-`≤ dG`
size-`≤ M` `MOD_m` circuit, yielding a `MOD_m` circuit of depth `≤ dG * P.depth` and size `≤ g * M`.
-/
theorem substitute_symProgram_mod {n g S m dG M : ℕ} (hm : 2 ≤ m) (hdG : 1 ≤ dG) (hM : 1 ≤ M)
    (P : Program symSignature n g) (hfan : SymFanInLe P S)
    (hsim : ∀ (a : ℕ), 1 ≤ a → a ≤ S → ∀ (f : BitString a → Bool),
      BooleanFunction.IsSymmetric f →
      ∃ (g' : ℕ) (Q : Program modSignature a (g' + 1)),
        g' + 1 ≤ M ∧ Q.depth ≤ dG ∧ UsesModulus Q m ∧
        Circuit.Computes ⟨Q, fun _ : Fin 1 => .gate (Fin.last g')⟩ modInterpretation
          (fun x (_ : Fin 1) => f x)) :
    ∃ (G : ℕ) (Q : Program modSignature n G) (mapW : Wire n g → Wire n G),
      G ≤ g * M ∧
      Q.depth ≤ dG * P.depth ∧
      UsesModulus Q m ∧
      (∀ w : Wire n g, Q.wireDepths (mapW w) ≤ dG * P.wireDepths w) ∧
      (∀ (x : BitString n) (w : Wire n g),
        Q.trace modInterpretation x (mapW w) = P.trace symInterpretation x w) := by
  classical
  have hembed_cs : ∀ {gQ a k : ℕ} (args : Fin a → Wire n gQ) (w : Wire a k),
      embedModWire args w.castSucc = (embedModWire args w).castSucc := by
    intro gQ a k args w
    cases w with
    | input i => simp only [Wire.castSucc, embedModWire]; cases args i <;> rfl
    | gate j => simp only [embedModWire, Wire.castSucc]; congr 1
  have hembed_old_tr : ∀ {gQ a k : ℕ} (Q : Program modSignature n gQ) (args : Fin a → Wire n gQ)
      (R : Program modSignature a k) (x : BitString n) (w : Wire n gQ),
      (embedModProg Q args R).trace modInterpretation x (w.castAdd k) =
        Q.trace modInterpretation x w := by
    intro gQ a k Q args R x
    induction R with
    | empty => intro w; cases w <;> simp [embedModProg, Wire.castAdd]
    | @gate k' R l ih =>
      intro w
      have hcast : w.castAdd (k' + 1) = (w.castAdd k').castSucc := by cases w <;> rfl
      rw [hcast, embedModProg]
      exact (Program.trace_gate_castSucc (embedModProg Q args R)
        (l.mapWires (embedModWire args)) modInterpretation x (w.castAdd k')).trans (ih w)
  have hembed_old_dep : ∀ {gQ a k : ℕ} (Q : Program modSignature n gQ) (args : Fin a → Wire n gQ)
      (R : Program modSignature a k) (w : Wire n gQ),
      (embedModProg Q args R).wireDepths (w.castAdd k) = Q.wireDepths w := by
    intro gQ a k Q args R
    induction R with
    | empty => intro w; cases w <;> simp [embedModProg, Wire.castAdd]
    | @gate k' R l ih =>
      intro w
      have hcast : w.castAdd (k' + 1) = (w.castAdd k').castSucc := by cases w <;> rfl
      rw [hcast, embedModProg]
      exact (Program.wireDepths_gate_castSucc (embedModProg Q args R)
        (l.mapWires (embedModWire args)) (w.castAdd k')).trans (ih w)
  have hembed_new_tr : ∀ {gQ a k : ℕ} (Q : Program modSignature n gQ) (args : Fin a → Wire n gQ)
      (R : Program modSignature a k) (x : BitString n) (w : Wire a k),
      (embedModProg Q args R).trace modInterpretation x (embedModWire args w) =
        R.trace modInterpretation (fun i => Q.trace modInterpretation x (args i)) w := by
    intro gQ a k Q args R x
    induction R with
    | empty =>
      intro w
      cases w with
      | input i =>
        simp only [embedModProg, embedModWire, Program.trace_input]
        have : (args i).castAdd 0 = args i := by cases args i <;> simp [Wire.castAdd]
        rw [this]
      | gate j => exact j.elim0
    | @gate k' R l ih =>
      intro w
      cases w with
      | input i =>
        have hcs : embedModWire (k := k' + 1) args (.input i) =
            (embedModWire (k := k') args (.input i)).castSucc :=
          hembed_cs args (.input i)
        rw [hcs, embedModProg, Program.trace_gate_castSucc, ih (.input i)]
        rfl
      | gate j =>
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · have hlast : embedModWire (k := k' + 1) args (.gate (Fin.last k')) =
              .gate (Fin.last (gQ + k')) :=
            congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
          rw [hlast, embedModProg]
          refine (Program.eval_gate_last (embedModProg Q args R)
            (l.mapWires (embedModWire args)) modInterpretation x).trans ?_
          refine Eq.trans ?_ (Program.eval_gate_last R l modInterpretation _).symm
          simp only [Line.eval, Line.mapWires, Function.comp_def]
          congr 1; funext pos; exact ih (l.wires pos)
        · have hcs : embedModWire (k := k' + 1) args (.gate j'.castSucc) =
              (embedModWire (k := k') args (.gate j')).castSucc :=
            hembed_cs args (.gate j')
          rw [hcs, embedModProg, Program.trace_gate_castSucc, ih (.gate j')]
          exact (Program.trace_gate_castSucc R l modInterpretation _ (.gate j')).symm
  have hembed_new_dep : ∀ {gQ a k D0 : ℕ} (Q : Program modSignature n gQ) (args : Fin a → Wire n gQ)
      (R : Program modSignature a k), (∀ i, Q.wireDepths (args i) ≤ D0) →
      ∀ w : Wire a k, (embedModProg Q args R).wireDepths (embedModWire args w) ≤
        D0 + R.wireDepths w := by
    intro gQ a k D0 Q args R hargs
    induction R with
    | empty =>
      intro w
      cases w with
      | input i =>
        simp only [embedModProg, embedModWire, Program.wireDepths_input, add_zero]
        have : (args i).castAdd 0 = args i := by cases args i <;> simp [Wire.castAdd]
        rw [this]; exact hargs i
      | gate j => exact j.elim0
    | @gate k' R l ih =>
      intro w
      cases w with
      | input i =>
        have hcs : embedModWire (k := k' + 1) args (.input i) =
            (embedModWire (k := k') args (.input i)).castSucc :=
          hembed_cs args (.input i)
        rw [hcs, embedModProg, Program.wireDepths_gate_castSucc]
        simpa [Program.wireDepths_input] using ih (.input i)
      | gate j =>
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · have hlast : embedModWire (k := k' + 1) args (.gate (Fin.last k')) =
              .gate (Fin.last (gQ + k')) :=
            congrArg Wire.gate (Fin.ext (by simp [Fin.natAdd]))
          rw [hlast]
          have hlhs : (embedModProg Q args (R.gate l)).wireDepths (.gate (Fin.last (gQ + k'))) =
              (l.mapWires (embedModWire args)).depth (embedModProg Q args R).wireDepths :=
            Program.depths_gate_last (embedModProg Q args R) (l.mapWires (embedModWire args))
          have hrhs : (R.gate l).wireDepths (.gate (Fin.last k')) = l.depth R.wireDepths :=
            Program.depths_gate_last R l
          rw [hlhs, hrhs]
          set d := l.depth R.wireDepths - 1
          have hd : l.depth R.wireDepths = d + 1 :=
            (Nat.sub_add_cancel (Line.depth_pos l R.wireDepths)).symm
          rw [hd, ← Nat.add_assoc, Line.depth_le_add_one_iff]
          intro pos
          simp only [Line.mapWires, Function.comp_def]
          exact (ih (l.wires pos)).trans
            (Nat.add_le_add_left ((Line.depth_le_add_one_iff l R.wireDepths).1 (le_of_eq hd) pos) _)
        · have hcs : embedModWire (k := k' + 1) args (.gate j'.castSucc) =
              (embedModWire (k := k') args (.gate j')).castSucc :=
            hembed_cs args (.gate j')
          rw [hcs, embedModProg, Program.wireDepths_gate_castSucc]
          have hrhs : (R.gate l).wireDepths (.gate j'.castSucc) = R.wireDepths (.gate j') :=
            Program.wireDepths_gate_castSucc R l (.gate j')
          rw [hrhs]
          exact ih (.gate j')
  have hembed_depth_le : ∀ {gQ a k D0 : ℕ} (Q : Program modSignature n gQ)
      (args : Fin a → Wire n gQ) (R : Program modSignature a k),
      (∀ i, Q.wireDepths (args i) ≤ D0) →
      (embedModProg Q args R).depth ≤ max Q.depth (D0 + R.depth) := by
    intro gQ a k D0 Q args R hargs
    induction R with
    | empty => simp [embedModProg]
    | @gate k' R l ih =>
      rw [embedModProg, Program.depth_gate, max_le_iff]
      have hR_le : R.depth ≤ (R.gate l).depth := by rw [Program.depth_gate]; exact le_max_left _ _
      refine ⟨ih.trans (max_le_max le_rfl (Nat.add_le_add_left hR_le D0)), ?_⟩
      have hld : (l.mapWires (embedModWire args)).depth (embedModProg Q args R).wireDepths ≤
          D0 + l.depth R.wireDepths := by
        set d := l.depth R.wireDepths - 1
        have hd : l.depth R.wireDepths = d + 1 :=
          (Nat.sub_add_cancel (Line.depth_pos l R.wireDepths)).symm
        rw [hd, ← Nat.add_assoc, Line.depth_le_add_one_iff]
        intro pos
        simp only [Line.mapWires, Function.comp_def]
        exact (hembed_new_dep Q args R hargs (l.wires pos)).trans
          (Nat.add_le_add_left ((Line.depth_le_add_one_iff l R.wireDepths).1 (le_of_eq hd) pos) _)
      have hl_le : l.depth R.wireDepths ≤ (R.gate l).depth := by
        rw [Program.depth_gate]; exact le_max_right _ _
      exact (hld.trans (Nat.add_le_add_left hl_le D0)).trans (le_max_right _ _)
  have hembed_mod : ∀ {gQ a k : ℕ} (Q : Program modSignature n gQ) (args : Fin a → Wire n gQ)
      (R : Program modSignature a k), UsesModulus Q m → UsesModulus R m →
      UsesModulus (embedModProg Q args R) m := by
    intro gQ a k Q args R hQ hR
    induction R with
    | empty => exact hQ
    | gate R l ih =>
      intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simpa [embedModProg, Line.mapWires] using hR (Fin.last _)
      · simpa [embedModProg] using ih (fun i => by simpa using hR i.castSucc) j'
  -- Now induct on `P`.
  induction P with
  | empty =>
    refine ⟨0, Program.empty, id, by simp, by simp, fun j => j.elim0,
      fun w => by
        cases w with
        | input _ => simp [Program.wireDepths_input]
        | gate j => exact j.elim0,
      fun x w => by cases w with | input _ => rfl | gate j => exact j.elim0⟩
  | @gate g' P l ih =>
    have hfan_P : SymFanInLe P S := fun j => by simpa using hfan j.castSucc
    have hfan_l : l.op.arity ≤ S := by simpa using hfan (Fin.last g')
    obtain ⟨G, Q, mapW, hG, hQdepth, hQmod, hQdep, hQtr⟩ := ih hfan_P
    let d_in := l.depth P.wireDepths - 1
    have hd_in : l.depth P.wireDepths = d_in + 1 :=
      (Nat.sub_add_cancel (Line.depth_pos l P.wireDepths)).symm
    have harg_dep : ∀ i : Fin l.op.arity, Q.wireDepths (mapW (l.wires i)) ≤ dG * d_in := fun i =>
      (hQdep (l.wires i)).trans
        (Nat.mul_le_mul_left dG ((Line.depth_le_add_one_iff l P.wireDepths).1 (le_of_eq hd_in) i))
    -- Obtain a depth-`≤ dG`, size-`≤ M` `MOD_m` gadget for `l.op`.
    have hgad : ∃ (k : ℕ) (R : Program modSignature l.op.arity (k + 1)),
        k + 1 ≤ M ∧ R.depth ≤ dG ∧ UsesModulus R m ∧
        Circuit.Computes ⟨R, fun _ : Fin 1 => .gate (Fin.last k)⟩ modInterpretation
          (fun y (_ : Fin 1) => symInterpretation l.op y) := by
      by_cases ha0 : l.op.arity = 0
      · -- 0-arity constant gate: 1 `MOD_m` gate with `constOnes = (l.op.table 0).toNat`.
        let c0 := (l.op.table ⟨0, Nat.zero_lt_succ _⟩).toNat
        let R0 : Program modSignature l.op.arity 1 :=
          Program.gate Program.empty ⟨⟨m, 0, c0⟩, fun i => i.elim0⟩
        refine ⟨0, R0, hM, ?_, ?_, fun y => ?_⟩
        · rw [Program.depth_gate, Program.depth_empty]
          simp only [zero_le, sup_of_le_right]; exact hdG
        · intro j; fin_cases j; rfl
        · funext o; fin_cases o
          simp only [circuit_eval_apply, R0, Program.trace_gateWire,
            Program.gateFunction, Program.eval_gate_last, Line.eval, modInterpretation_apply,
            symInterpretation_apply]
          have hwt0 : BitString.weight y = 0 := by
            have : BitString.weight y ≤ 0 := by simpa [ha0] using BitString.weight_le y
            omega
          have hfin0 : (⟨BitString.weight y,
            Nat.lt_succ_of_le (by simpa using BitString.weight_le y)⟩ :
              Fin (l.op.arity + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hwt0
          rw [hfin0]
          simp only [BitString.weight_eq_sum_toNat, Finset.univ_eq_empty, Finset.sum_empty,
            zero_add, c0]
          cases l.op.table ⟨0, Nat.zero_lt_succ _⟩
          · simp
          · simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
      · exact hsim l.op.arity (Nat.pos_of_ne_zero ha0) hfan_l (symInterpretation l.op)
          (isSymmetric_symInterpretation l.op)
    obtain ⟨k, R, hkM, hRdep, hRmod, hRcomp⟩ := hgad
    let args : Fin l.op.arity → Wire n G := fun i => mapW (l.wires i)
    let Q' : Program modSignature n (G + (k + 1)) := embedModProg Q args R
    let outW : Wire n (G + (k + 1)) := embedModWire args (.gate (Fin.last k))
    let mapW' : Wire n (g' + 1) → Wire n (G + (k + 1))
      | .input i => (mapW (.input i)).castAdd (k + 1)
      | .gate j => Fin.lastCases outW (fun j' => (mapW (.gate j')).castAdd (k + 1)) j
    refine ⟨G + (k + 1), Q', mapW', ?_, ?_, hembed_mod Q args R hQmod hRmod, ?_, ?_⟩
    · calc G + (k + 1) ≤ g' * M + M := Nat.add_le_add hG hkM
        _ = (g' + 1) * M := by ring
    · refine (hembed_depth_le Q args R harg_dep).trans ?_
      rw [Program.depth_gate, max_le_iff]
      refine ⟨hQdepth.trans (Nat.mul_le_mul_left dG (le_max_left _ _)), ?_⟩
      have h2 : dG * d_in + R.depth ≤ dG * (d_in + 1) := by
        calc dG * d_in + R.depth ≤ dG * d_in + dG := Nat.add_le_add_left hRdep _
          _ = dG * (d_in + 1) := by ring
      rw [← hd_in] at h2
      exact h2.trans (Nat.mul_le_mul_left dG (le_max_right _ _))
    · intro w
      cases w with
      | input i =>
        simp only [mapW', Q', hembed_old_dep]
        exact hQdep (.input i)
      | gate j =>
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [mapW', Fin.lastCases_last, Q', outW, Program.wireDepths_gateWire,
            Program.depths_gate_last, hd_in]
          have h1 := hembed_new_dep Q args R harg_dep (.gate (Fin.last k))
          have h2 : R.wireDepths (.gate (Fin.last k)) ≤ dG :=
            (Program.wireDepths_le_depth R _).trans hRdep
          calc Q'.wireDepths outW ≤ dG * d_in + R.wireDepths (.gate (Fin.last k)) := h1
            _ ≤ dG * d_in + dG := Nat.add_le_add_left h2 _
            _ = dG * (d_in + 1) := by ring
        · simp only [mapW', Fin.lastCases_castSucc, Q', hembed_old_dep,
            Program.wireDepths_gateWire, Program.depths_gate_castSucc]
          exact hQdep (.gate j')
    · intro x w
      cases w with
      | input i =>
        simp only [mapW', Q', hembed_old_tr]
        exact hQtr x (.input i)
      | gate j =>
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [mapW', Fin.lastCases_last, Q', outW, hembed_new_tr]
          have hc := congrFun (hRcomp (fun i => Q.trace modInterpretation x (args i))) 0
          simp only [circuit_eval_apply] at hc
          rw [hc]
          simp only [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last,
            Line.eval]
          congr 1; funext i; exact hQtr x (l.wires i)
        · simp only [mapW', Fin.lastCases_castSucc, Q', hembed_old_tr]
          exact (hQtr x (.gate j')).trans
            (Program.trace_gate_castSucc P l symInterpretation x (.gate j')).symm

/-! ### Theorem 3: Multiplicative Depth-Modulus Tradeoff in `CC⁰` -/

/-- Analytic size-bound helper for Theorem 3. -/
private theorem theorem3_size_bound {r k n m_t gBot gTop G : ℕ} {C3 α_tgt : ℝ}
    (hr2 : 2 ≤ r) (hk3 : 3 ≤ k) (hn : 1 ≤ n) (hm_t : m_t ≤ n + 1) (hC3 : 0 < C3)
    (hα_lt : (2 : ℝ) / ((k : ℝ) * (r : ℝ)) < α_tgt)
    (hgBot : gBot ≤ m_t * (15 * (k + 2) ^ 2 *
      (max 2 (Nat.ceil (((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))))) ^ (k + 2) + 1))
    (hgTop : gTop ≤ 15 * (k + 2) ^ 2 *
      (max 2 (Nat.ceil (((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))))) ^ (k + 2))
    (hG_le : G ≤ (gBot + gTop) *
      (Nat.ceil (Real.exp (C3 *
        ((max ((max 2 (Nat.ceil (((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))))) ^ 2) (k + 3) : ℕ) : ℝ) ^
          (1 / (r : ℝ)) *
        Real.log ((max ((max 2 (Nat.ceil (((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))))) ^ 2) (k + 3) + 2 :
          ℕ) : ℝ))) + 1)) :
    let α_act : ℝ := 2 / ((k : ℝ) * (r : ℝ))
    let δ : ℝ := α_tgt - α_act
    let K_fan : ℝ := (k : ℝ) + 12
    let K_poly : ℝ := 48 * ((k : ℝ) + 2) ^ 2 * (3 : ℝ) ^ (k + 2) + 1
    let C_main : ℝ :=
      C3 * K_fan ^ (1 / (r : ℝ)) * (Real.log (K_fan + 2) + 1 / δ) +
        Real.log K_poly + 3 / δ + 2
    (G : ℝ) ≤ Real.exp (C_main * (n : ℝ) ^ α_tgt) := by
  intro α_act δ K_fan K_poly C_main
  let B : ℕ := max 2 (Nat.ceil (((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))))
  let S : ℕ := max (B ^ 2) (k + 3)
  let E_gad : ℝ := C3 * (S : ℝ) ^ (1 / (r : ℝ)) * Real.log ((S + 2 : ℕ) : ℝ)
  let M_nat : ℕ := Nat.ceil (Real.exp E_gad) + 1
  have hB2 : 2 ≤ B := le_max_left _ _
  have hδ : 0 < δ := sub_pos.2 hα_lt
  have hδ_le : δ ≤ α_tgt := by
    dsimp only [δ, α_act]
    have : (0 : ℝ) ≤ 2 / ((k : ℝ) * (r : ℝ)) := by positivity
    linarith
  have hK_fan_ge1 : (1 : ℝ) ≤ K_fan := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp only [K_fan]; linarith
  have hlog_Kfan_nn : 0 ≤ Real.log (K_fan + 2) := Real.log_nonneg (by linarith)
  have hlog_Kpoly_nn : 0 ≤ Real.log K_poly := by
    apply Real.log_nonneg
    have hnn : (0 : ℝ) ≤ 48 * ((k : ℝ) + 2) ^ 2 * (3 : ℝ) ^ (k + 2) := by positivity
    dsimp only [K_poly]; linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1k_le1 : 1 / (k : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ k by omega)) (by positivity)
  have h2k_le1 : 2 / (k : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show 2 ≤ k by omega)) (by positivity)
  have hn1k_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hn2k_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / (k : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  have hnδ_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ.le
  have hα_pos : 0 < α_tgt := lt_trans (by positivity) hα_lt
  have hnα_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α_tgt := Real.one_le_rpow hn1 hα_pos.le
  have hB_le : (B : ℝ) ≤ 3 * (n : ℝ) ^ (1 / (k : ℝ)) := by
    have hn1_le_2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
    have hrp : ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ)) ≤ 2 * (n : ℝ) ^ (1 / (k : ℝ)) := by
      calc ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))
          ≤ (2 * (n : ℝ)) ^ (1 / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hn1_le_2n (by positivity)
        _ = (2 : ℝ) ^ (1 / (k : ℝ)) * (n : ℝ) ^ (1 / (k : ℝ)) :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1k_le1) (by positivity)
        _ = 2 * (n : ℝ) ^ (1 / (k : ℝ)) := by rw [Real.rpow_one]
    have hceil_lt : (Nat.ceil (((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))) : ℝ) <
        ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    simp only [B]
    rcases le_total 2 (Nat.ceil (((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ)))) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; push_cast; linarith
  have hS_le : (S : ℝ) ≤ K_fan * (n : ℝ) ^ (2 / (k : ℝ)) := by
    have hB2_le : ((B ^ 2 : ℕ) : ℝ) ≤ 9 * (n : ℝ) ^ (2 / (k : ℝ)) := by
      calc ((B ^ 2 : ℕ) : ℝ) = (B : ℝ) ^ 2 := Nat.cast_pow B 2
        _ ≤ (3 * (n : ℝ) ^ (1 / (k : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) hB_le 2
        _ = 9 * ((n : ℝ) ^ (1 / (k : ℝ))) ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two]; ring
        _ = 9 * (n : ℝ) ^ (2 / (k : ℝ)) := by
            rw [← Real.rpow_mul (by positivity)]; congr 2; ring
    simp only [S]
    rcases le_total (B ^ 2) (k + 3) with h | h
    · rw [max_eq_right h]; simp only [K_fan]; push_cast; nlinarith
    · rw [max_eq_left h]; simp only [K_fan]; nlinarith
  have hlog_n_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ δ / δ := by
    have h1 : Real.log ((n : ℝ) ^ δ) ≤ (n : ℝ) ^ δ :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [Real.log_rpow (by positivity)] at h1
    exact (le_div_iff₀ hδ).2 (by linarith)
  have hEgad_le : E_gad ≤ C3 * K_fan ^ (1 / (r : ℝ)) * (Real.log (K_fan + 2) + 1 / δ) *
      (n : ℝ) ^ α_tgt := by
    have hSr : (S : ℝ) ^ (1 / (r : ℝ)) ≤ K_fan ^ (1 / (r : ℝ)) * (n : ℝ) ^ α_act := by
      calc (S : ℝ) ^ (1 / (r : ℝ))
          ≤ (K_fan * (n : ℝ) ^ (2 / (k : ℝ))) ^ (1 / (r : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hS_le (by positivity)
        _ = K_fan ^ (1 / (r : ℝ)) * ((n : ℝ) ^ (2 / (k : ℝ))) ^ (1 / (r : ℝ)) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = K_fan ^ (1 / (r : ℝ)) * (n : ℝ) ^ α_act := by
            rw [← Real.rpow_mul (by positivity)]; congr 2; simp only [α_act]; ring
    have hlogS : Real.log ((S + 2 : ℕ) : ℝ) ≤ (Real.log (K_fan + 2) + 1 / δ) * (n : ℝ) ^ δ := by
      have hS2_le : ((S + 2 : ℕ) : ℝ) ≤ (K_fan + 2) * (n : ℝ) := by
        have hn2k_le_n : (n : ℝ) ^ (2 / (k : ℝ)) ≤ (n : ℝ) := by
          calc (n : ℝ) ^ (2 / (k : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hn1 h2k_le1
            _ = (n : ℝ) := Real.rpow_one _
        push_cast; nlinarith
      calc Real.log ((S + 2 : ℕ) : ℝ)
          ≤ Real.log ((K_fan + 2) * (n : ℝ)) := Real.log_le_log (by positivity) hS2_le
        _ = Real.log (K_fan + 2) + Real.log (n : ℝ) :=
          Real.log_mul (by positivity) (by positivity)
        _ ≤ Real.log (K_fan + 2) * (n : ℝ) ^ δ + (n : ℝ) ^ δ / δ := by nlinarith
        _ = (Real.log (K_fan + 2) + 1 / δ) * (n : ℝ) ^ δ := by ring
    have hprod_exp : (n : ℝ) ^ α_act * (n : ℝ) ^ δ = (n : ℝ) ^ α_tgt := by
      rw [← Real.rpow_add (by positivity)]; congr 1; simp only [δ]; ring
    calc E_gad = C3 * (S : ℝ) ^ (1 / (r : ℝ)) * Real.log ((S + 2 : ℕ) : ℝ) := rfl
      _ ≤ C3 * (K_fan ^ (1 / (r : ℝ)) * (n : ℝ) ^ α_act) *
            ((Real.log (K_fan + 2) + 1 / δ) * (n : ℝ) ^ δ) := by
          have h1 : (S : ℝ) ^ (1 / (r : ℝ)) * Real.log ((S + 2 : ℕ) : ℝ) ≤
              (K_fan ^ (1 / (r : ℝ)) * (n : ℝ) ^ α_act) *
                ((Real.log (K_fan + 2) + 1 / δ) * (n : ℝ) ^ δ) :=
            mul_le_mul hSr hlogS (Real.log_nonneg (by exact_mod_cast (show 1 ≤ S + 2 by omega)))
              (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 hC3.le
          linarith
      _ = C3 * K_fan ^ (1 / (r : ℝ)) * (Real.log (K_fan + 2) + 1 / δ) *
            ((n : ℝ) ^ α_act * (n : ℝ) ^ δ) := by ring
      _ = C3 * K_fan ^ (1 / (r : ℝ)) * (Real.log (K_fan + 2) + 1 / δ) * (n : ℝ) ^ α_tgt := by
          rw [hprod_exp]
  have hM_le_exp : (M_nat : ℝ) ≤ Real.exp (E_gad + 2) := by
    have hEgad_nn : 0 ≤ E_gad := by
      have : 0 ≤ Real.log ((S + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ S + 2 by omega))
      positivity
    have h1_le_exp : (1 : ℝ) ≤ Real.exp E_gad := Real.one_le_exp hEgad_nn
    have hceil_lt : (Nat.ceil (Real.exp E_gad) : ℝ) < Real.exp E_gad + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3_le_e2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h4 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1 h1 (by norm_num) (by positivity)
      linarith
    calc (M_nat : ℝ) = (Nat.ceil (Real.exp E_gad) : ℝ) + 1 := by simp [M_nat]
      _ ≤ 3 * Real.exp E_gad := by linarith
      _ ≤ Real.exp 2 * Real.exp E_gad := mul_le_mul_of_nonneg_right h3_le_e2 (by positivity)
      _ = Real.exp (E_gad + 2) := by rw [← Real.exp_add, add_comm]
  have hsym_le : ((gBot + gTop : ℕ) : ℝ) ≤ K_poly * (n : ℝ) ^ 3 := by
    have hgBot_nat : gBot ≤ (n + 1) * (15 * (k + 2) ^ 2 * B ^ (k + 2) + 1) :=
      hgBot.trans (Nat.mul_le_mul_right _ hm_t)
    have htot_nat : gBot + gTop ≤ (n + 2) * (16 * (k + 2) ^ 2 * B ^ (k + 2)) := by
      have hpos : 1 ≤ (k + 2) ^ 2 * B ^ (k + 2) :=
        Nat.mul_pos (by nlinarith) (Nat.one_le_pow _ _ (by omega))
      have h16 : 15 * (k + 2) ^ 2 * B ^ (k + 2) + 1 ≤ 16 * (k + 2) ^ 2 * B ^ (k + 2) := by
        calc 15 * (k + 2) ^ 2 * B ^ (k + 2) + 1
            = 15 * ((k + 2) ^ 2 * B ^ (k + 2)) + 1 := by ring
          _ ≤ 15 * ((k + 2) ^ 2 * B ^ (k + 2)) + (k + 2) ^ 2 * B ^ (k + 2) := by omega
          _ = 16 * (k + 2) ^ 2 * B ^ (k + 2) := by ring
      calc gBot + gTop
          ≤ (n + 1) * (16 * (k + 2) ^ 2 * B ^ (k + 2)) + 15 * (k + 2) ^ 2 * B ^ (k + 2) :=
            Nat.add_le_add (hgBot_nat.trans (Nat.mul_le_mul_left _ h16)) hgTop
        _ ≤ (n + 1) * (16 * (k + 2) ^ 2 * B ^ (k + 2)) + 16 * (k + 2) ^ 2 * B ^ (k + 2) :=
            Nat.add_le_add_left (by omega) _
        _ = (n + 2) * (16 * (k + 2) ^ 2 * B ^ (k + 2)) := by ring
    have hBk2 : ((B ^ (k + 2) : ℕ) : ℝ) ≤ (3 : ℝ) ^ (k + 2) * (n : ℝ) ^ 2 := by
      have hk2_le2 : ((k + 2 : ℕ) : ℝ) / (k : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hk_pos]; push_cast
        linarith [show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk3]
      calc ((B ^ (k + 2) : ℕ) : ℝ) = (B : ℝ) ^ (k + 2) := Nat.cast_pow B (k + 2)
        _ ≤ (3 * (n : ℝ) ^ (1 / (k : ℝ))) ^ (k + 2) := pow_le_pow_left₀ (by positivity) hB_le _
        _ = (3 : ℝ) ^ (k + 2) * ((n : ℝ) ^ (1 / (k : ℝ))) ^ ((k + 2 : ℕ) : ℝ) := by
            rw [mul_pow, Real.rpow_natCast]
        _ = (3 : ℝ) ^ (k + 2) * (n : ℝ) ^ (((k + 2 : ℕ) : ℝ) / (k : ℝ)) := by
            rw [← Real.rpow_mul (by positivity)]; congr 2; ring
        _ ≤ (3 : ℝ) ^ (k + 2) * (n : ℝ) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hk2_le2) (by positivity)
        _ = (3 : ℝ) ^ (k + 2) * (n : ℝ) ^ 2 := by rw [Real.rpow_two]
    have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by push_cast; linarith
    calc ((gBot + gTop : ℕ) : ℝ)
        ≤ (((n + 2) * (16 * (k + 2) ^ 2 * B ^ (k + 2)) : ℕ) : ℝ) := by exact_mod_cast htot_nat
      _ = ((n + 2 : ℕ) : ℝ) * (16 * ((k + 2 : ℝ) ^ 2) * ((B ^ (k + 2) : ℕ) : ℝ)) := by
          push_cast; ring
      _ ≤ (3 * (n : ℝ)) * (16 * ((k + 2 : ℝ) ^ 2) * ((3 : ℝ) ^ (k + 2) * (n : ℝ) ^ 2)) := by
          gcongr
      _ = (48 * ((k + 2 : ℝ) ^ 2) * (3 : ℝ) ^ (k + 2)) * (n : ℝ) ^ 3 := by ring
      _ ≤ K_poly * (n : ℝ) ^ 3 := by
          have : 48 * ((k + 2 : ℝ) ^ 2) * (3 : ℝ) ^ (k + 2) ≤ K_poly := by
            dsimp only [K_poly]; linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
  have hsym_exp : ((gBot + gTop : ℕ) : ℝ) ≤
      Real.exp ((Real.log K_poly + 3 / δ) * (n : ℝ) ^ α_tgt) := by
    have hKpoly_pos : 0 < K_poly := by dsimp only [K_poly]; positivity
    have h1 : K_poly * (n : ℝ) ^ 3 = Real.exp (Real.log K_poly + 3 * Real.log (n : ℝ)) := by
      rw [Real.exp_add, Real.exp_log hKpoly_pos, mul_comm (3 : ℝ), Real.exp_mul,
        Real.exp_log (by positivity), Real.rpow_ofNat]
    refine hsym_le.trans (h1.le.trans (Real.exp_le_exp.2 ?_))
    have hnδ_le : (n : ℝ) ^ δ ≤ (n : ℝ) ^ α_tgt := Real.rpow_le_rpow_of_exponent_le hn1 hδ_le
    have hlogK_le : Real.log K_poly ≤ Real.log K_poly * (n : ℝ) ^ α_tgt :=
      le_mul_of_one_le_right hlog_Kpoly_nn hnα_ge1
    have h3log_le : 3 * Real.log (n : ℝ) ≤ (3 / δ) * (n : ℝ) ^ α_tgt := by
      calc 3 * Real.log (n : ℝ) ≤ 3 * ((n : ℝ) ^ δ / δ) :=
            mul_le_mul_of_nonneg_left hlog_n_le (by norm_num)
        _ = (3 / δ) * (n : ℝ) ^ δ := by ring
        _ ≤ (3 / δ) * (n : ℝ) ^ α_tgt := mul_le_mul_of_nonneg_left hnδ_le (by positivity)
    linarith
  calc (G : ℝ) ≤ (((gBot + gTop) * M_nat : ℕ) : ℝ) := by exact_mod_cast hG_le
    _ = ((gBot + gTop : ℕ) : ℝ) * (M_nat : ℝ) := Nat.cast_mul _ _
    _ ≤ Real.exp ((Real.log K_poly + 3 / δ) * (n : ℝ) ^ α_tgt) * Real.exp (E_gad + 2) :=
        mul_le_mul hsym_exp hM_le_exp (by positivity) (by positivity)
    _ = Real.exp ((Real.log K_poly + 3 / δ) * (n : ℝ) ^ α_tgt + (E_gad + 2)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (C_main * (n : ℝ) ^ α_tgt) := by
        apply Real.exp_le_exp.2
        have h2_le : (2 : ℝ) ≤ 2 * (n : ℝ) ^ α_tgt := by linarith
        dsimp only [C_main]
        linarith

/-- **Theorem 3**: There is a universal constant `c ≥ 1` (specifically `c = 120`) such that for
all depths `d ≥ c + 1` and every composite modulus `m` which is a product of `r ≥ 2` distinct
primes, every symmetric Boolean function on `n ≥ 1` bits is computed by a depth-`≤ d` `MOD_m`
circuit of size `exp(O(n ^ (c / ((d - c) * (r - 1)))))`. -/
theorem theorem3_cc0_multiplicative_tradeoff :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (d : ℕ), c + 1 ≤ d →
      ∀ (m : ℕ) (Qm : Finset ℕ),
        (∀ q ∈ Qm, q.Prime) → 2 ≤ #Qm → m = ∏ q ∈ Qm, q →
        ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 1 ≤ n) (f : BitString n → Bool),
          BooleanFunction.IsSymmetric f →
          ∃ (G : ℕ) (Q : Program modSignature n G) (outW : Wire n G),
            (G : ℝ) ≤ Real.exp (C * (n : ℝ) ^ ((c : ℝ) / (((d - c : ℕ) : ℝ) * ((#Qm -
              1 : ℕ) : ℝ)))) ∧
            Q.depth ≤ d ∧
            UsesModulus Q m ∧
            Circuit.Computes ⟨Q, fun _ : Fin 1 => outW⟩ modInterpretation
              (fun x (_ : Fin 1) => f x) := by
  classical
  refine ⟨120, by decide, fun d hd m Qm hQm hr2 hm_eq => ?_⟩
  set r := #Qm
  have hm_ge2 : 2 ≤ m := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < #Qm)
    have hpdvd : p ∣ m := hm_eq ▸ Finset.dvd_prod_of_mem id hp
    have hm_pos : 0 < m := hm_eq ▸ Finset.prod_pos fun x hx => (hQm x hx).pos
    exact (hQm p hp).two_le.trans (Nat.le_of_dvd hm_pos hpdvd)
  -- Obtain the depth-3 `MOD_m` circuit theorem from Theorem 2 (`d = 3`).
  obtain ⟨C3, hC3, hthm2⟩ := theorem2_depth_d_cc0_symmetric (d := 3) le_rfl Qm hQm hr2 hm_eq
  -- Choose recursion depth `k = (d - 27) / 30 ≥ 3` so `3 * (10 * k + 9) ≤ d`.
  set k := (d - 27) / 30
  have hk3 : 3 ≤ k := by omega
  have hdepth_ok : 3 * (10 * k + 9) ≤ d := by omega
  -- Exponent comparison: `2 / (k * r) < 120 / ((d - 120) * (r - 1))`.
  set α_act : ℝ := 2 / ((k : ℝ) * (r : ℝ))
  set α_tgt : ℝ := (120 : ℝ) / (((d - 120 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ))
  have hα_lt : α_act < α_tgt := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hd_pos : (0 : ℝ) < ((d - 120 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 120 by omega)
    have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
    rw [div_lt_div_iff₀ (mul_pos hk_pos hr_pos) (mul_pos hd_pos hr1_pos)]
    have hnat : 2 * (d - 120) * (r - 1) < 120 * k * r := by
      have h1 : 2 * (d - 120) ≤ 60 * k := by omega
      have h2 : r - 1 ≤ r := by omega
      have hkr : 0 < k * r := Nat.mul_pos (by omega) (by omega)
      calc 2 * (d - 120) * (r - 1) ≤ (60 * k) * r := Nat.mul_le_mul h1 h2
        _ = 60 * (k * r) := by ring
        _ < 120 * (k * r) := by omega
        _ = 120 * k * r := by ring
    have hreal : (2 : ℝ) * (((d - 120 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) <
        120 * ((k : ℝ) * (r : ℝ)) := by
      have : ((2 * (d - 120) * (r - 1) : ℕ) : ℝ) < ((120 * k * r : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at this
      linarith
    exact hreal
  set δ : ℝ := α_tgt - α_act
  have hδ : 0 < δ := sub_pos.2 hα_lt
  have hδ_le : δ ≤ α_tgt := by
    have : 0 ≤ α_act := by positivity
    linarith
  -- Choose a clean constant `C_main` depending only on `d, m, C3, k, r, δ`.
  set K_fan : ℝ := (k + 12 : ℝ)
  set K_poly : ℝ := 48 * ((k + 2 : ℝ) ^ 2) * (3 : ℝ) ^ (k + 2) + 1
  set C_main : ℝ := C3 * K_fan ^ (1 / (r : ℝ)) * (Real.log (K_fan + 2) + 1 / δ) +
    Real.log K_poly + 3 / δ + 2
  have hK_fan_ge1 : (1 : ℝ) ≤ K_fan := by
    dsimp only [K_fan]; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have hlog_Kfan_nn : 0 ≤ Real.log (K_fan + 2) := Real.log_nonneg (by linarith)
  have hlog_Kpoly_nn : 0 ≤ Real.log K_poly := by
    apply Real.log_nonneg; dsimp only [K_poly]
    have : (0 : ℝ) ≤ 48 * ((k + 2 : ℝ) ^ 2) * (3 : ℝ) ^ (k + 2) := by positivity
    linarith
  refine ⟨C_main, by positivity, fun n hn f hf => ?_⟩
  -- Branching factor `B = max 2 (Nat.ceil ((n + 1 : ℝ) ^ (1 / k)))`, so `n + 1 ≤ B ^ k`.
  set B := max 2 (Nat.ceil (((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))))
  have hB2 : 2 ≤ B := le_max_left 2 _
  have hn_le_Bk : n + 1 ≤ B ^ k := by
    suffices ((n + 1 : ℕ) : ℝ) ≤ ((B ^ k : ℕ) : ℝ) by exact_mod_cast this
    have h1 : ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ)) ≤ (B : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    calc ((n + 1 : ℕ) : ℝ) = (((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))) ^ (k : ℝ) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
      _ = (((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))) ^ k := Real.rpow_natCast _ k
      _ ≤ (B : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = ((B ^ k : ℕ) : ℝ) := (Nat.cast_pow B k).symm
  -- Step 1: Decompose `f` into `m_t ≤ n + 1` threshold/negated-threshold tests + 1 top threshold.
  obtain ⟨m_t, hm_t, T_top, thresh, pol, hdecomp⟩ := exists_threshold_decomp_of_isSymmetric f hf
  -- Step 2: For each `j : Fin m_t`, build a symmetric-gate circuit computing the `j`-th test
  -- of depth `≤ 5 * k + 5` (adding 1 NOT symmetric gate if `pol j = false`).
  have htest : ∀ j : Fin m_t,
      ∃ (gj : ℕ) (Pj : Program symSignature n gj) (wj : Wire n gj),
        gj ≤ 15 * (k + 2) ^ 2 * B ^ (k + 2) + 1 ∧
        Pj.depth ≤ 5 * k + 5 ∧
        SymFanInLe Pj (max (B ^ 2) (k + 3)) ∧
        ∀ x : BitString n,
          Pj.trace symInterpretation x wj =
            if pol j then decide (thresh j ≤ BitString.weight x)
            else decide (BitString.weight x < thresh j) := by
    intro j
    obtain ⟨g0, P0, w0, hg0, hdep0, hfan0, htr0⟩ :=
      allender_koucky_threshold_reduction hB2 k n (thresh j) (by omega)
    by_cases hpj : pol j = true
    · refine ⟨g0, P0, w0, by omega, by omega, hfan0, fun x => by simp [hpj, htr0 x]⟩
    · have hpjf : pol j = false := by cases h' : pol j <;> simp_all
      let notLine : Line symSignature n g0 :=
        ⟨⟨1, fun w => decide (w.val = 0)⟩, fun _ => w0⟩
      let P1 : Program symSignature n (g0 + 1) := Program.gate P0 notLine
      refine ⟨g0 + 1, P1, .gate (Fin.last g0), by omega, ?_, ?_, fun x => ?_⟩
      · rw [Program.depth_gate, max_le_iff]
        refine ⟨by omega, (Line.depth_le_add_one_iff _ _).2 fun _ =>
          (Program.wireDepths_le_depth P0 _).trans hdep0⟩
      · intro i
        refine Fin.lastCases
          (by rw [Program.lines_gate_last]; simp only [notLine, Line.mapWires]; omega)
          (fun i' => by simpa [P1] using hfan0 i') i
      · simp only [P1, Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last,
          notLine, Line.eval, symInterpretation_apply, hpjf, Bool.false_eq_true, ↓reduceIte]
        have hwt1 : BitString.weight (fun _ : Fin 1 => P0.trace symInterpretation x w0) =
            (decide (thresh j ≤ BitString.weight x)).toNat := by
          rw [BitString.weight_eq_sum_toNat, Fin.sum_univ_one, htr0 x]
        change decide (BitString.weight (fun _ : Fin 1 => P0.trace symInterpretation x w0) = 0) = _
        rw [hwt1]
        by_cases hle : thresh j ≤ BitString.weight x
        · have hnot : ¬ BitString.weight x < thresh j := by omega
          simp [hle, hnot]
        · have hlt : BitString.weight x < thresh j := by omega
          simp [hle, hlt]
  choose gj Pj wj hgj hPj_dep hPj_fan hPj_tr using htest
  let gBot := ∑ j : Fin m_t, gj j
  obtain ⟨botP, embBot, htrBot, hdepBot, hfanBot⟩ := exists_concatSymPrograms gj Pj
  -- Step 3: Build the top threshold circuit on `m_t ≤ n + 1 ≤ B ^ k` bits.
  obtain ⟨gTop, topP, wTop, hgTop, htop_dep, htop_fan, htop_tr⟩ :=
    allender_koucky_threshold_reduction hB2 k m_t T_top (hm_t.trans hn_le_Bk)
  let args : Fin m_t → Wire n gBot := fun j => embBot j (wj j)
  let fullSym : Program symSignature n (gBot + gTop) := embedSymProgram botP args topP
  let fullOut : Wire n (gBot + gTop) := embedSymWire args wTop
  have hfull_dep : fullSym.depth ≤ 10 * k + 9 := by
    have h1 := embedSymProgram_depth_le botP args topP
    have h2 : botP.depth ≤ 5 * k + 5 := hdepBot (5 * k + 5) hPj_dep
    exact h1.trans (by omega)
  -- Step 4: Substitute every symmetric gate of fan-in `≤ S := max (B ^ 2) (k + 3)` with a
  -- depth-3 `MOD_m` circuit from Theorem 2.
  let S := max (B ^ 2) (k + 3)
  have hfull_fan : SymFanInLe fullSym S :=
    embedSymProgram_fanIn botP args topP (hfanBot S hPj_fan) htop_fan
  let E_gad : ℝ := C3 * (S : ℝ) ^ (1 / (r : ℝ)) * Real.log ((S + 2 : ℕ) : ℝ)
  let M_nat : ℕ := Nat.ceil (Real.exp E_gad) + 1
  have hM_ge1 : 1 ≤ M_nat := by omega
  have hsim_gad : ∀ (a : ℕ), 1 ≤ a → a ≤ S → ∀ (f_a : BitString a → Bool),
      BooleanFunction.IsSymmetric f_a →
      ∃ (g' : ℕ) (Q : Program modSignature a (g' + 1)),
        g' + 1 ≤ M_nat ∧ Q.depth ≤ 3 ∧ UsesModulus Q m ∧
        Circuit.Computes ⟨Q, fun _ : Fin 1 => .gate (Fin.last g')⟩ modInterpretation
          (fun y (_ : Fin 1) => f_a y) := by
    intro a ha1 haS f_a hfa
    obtain ⟨g', Q, hsz', hdep', hmod', hcomp'⟩ := hthm2 a ha1 f_a hfa
    have hr_eq : #Qm + 3 - 3 = r := by omega
    rw [hr_eq] at hsz'
    have hsz_le_M : g' + 1 ≤ M_nat := by
      have hreal : ((g' + 1 : ℕ) : ℝ) ≤ Real.exp E_gad := by
        refine hsz'.trans (Real.exp_le_exp.2 ?_)
        dsimp only [E_gad]
        have haS_r : (a : ℝ) ≤ (S : ℝ) := by exact_mod_cast haS
        have ha2S2 : ((a + 2 : ℕ) : ℝ) ≤ ((S + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show a + 2 ≤ S + 2 by omega)
        have hpow_le : (a : ℝ) ^ (1 / (r : ℝ)) ≤ (S : ℝ) ^ (1 / (r : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg a) haS_r (by positivity)
        have hlog_le : Real.log ((a + 2 : ℕ) : ℝ) ≤ Real.log ((S + 2 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) ha2S2
        have hlog_nn : 0 ≤ Real.log ((a + 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ a + 2 by omega))
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC3.le) hlog_le hlog_nn
          (by positivity)
      have hceil : g' + 1 ≤ Nat.ceil (Real.exp E_gad) := by
        exact_mod_cast (hreal.trans (Nat.le_ceil _))
      omega
    exact ⟨g', Q, hsz_le_M, hdep', hmod', hcomp'⟩
  obtain ⟨G, Q, mapW, hG_le, hQdepth, hQmod, _hQdep, hQtr⟩ :=
    substitute_symProgram_mod hm_ge2 (by decide : 1 ≤ 3) hM_ge1 fullSym hfull_fan hsim_gad
  refine ⟨G, Q, mapW fullOut, ?_, ?_, hQmod, fun x => ?_⟩
  · -- Size bound: `G ≤ (gBot + gTop) * M_nat ≤ exp(C_main * n ^ α_tgt)`.
    have hgBot_le : gBot ≤ m_t * (15 * (k + 2) ^ 2 * B ^ (k + 2) + 1) := by
      calc gBot = ∑ j : Fin m_t, gj j := rfl
        _ ≤ ∑ _j : Fin m_t, (15 * (k + 2) ^ 2 * B ^ (k + 2) + 1) :=
            Finset.sum_le_sum fun j _ => hgj j
        _ = m_t * (15 * (k + 2) ^ 2 * B ^ (k + 2) + 1) := by simp
    exact theorem3_size_bound hr2 hk3 hn hm_t hC3 hα_lt hgBot_le hgTop hG_le
  · -- Depth bound: `Q.depth ≤ 3 * fullSym.depth ≤ 3 * (10 * k + 9) ≤ d`.
    exact hQdepth.trans ((Nat.mul_le_mul_left 3 hfull_dep).trans hdepth_ok)
  · -- Correctness: `Q` evaluates `fullSym` which computes `f`.
    funext o
    fin_cases o
    simp only [circuit_eval_apply]
    rw [hQtr x fullOut]
    simp only [fullSym, fullOut, embedSymProgram_trace_new, htop_tr]
    have harg_eq : (fun j : Fin m_t => botP.trace symInterpretation x (args j)) =
        fun j : Fin m_t =>
          if pol j then decide (thresh j ≤ BitString.weight x)
          else decide (BitString.weight x < thresh j) := by
      funext j
      simp only [args]
      rw [htrBot, hPj_tr]
    rw [harg_eq, hdecomp x]

end Papers.lipics_itcs_2022_38
