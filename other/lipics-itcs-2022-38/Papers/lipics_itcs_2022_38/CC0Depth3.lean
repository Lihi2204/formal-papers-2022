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

public import Papers.lipics_itcs_2022_38.ModProgramOps
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Depth-3 `CC⁰` Circuits for Symmetric Functions (Theorem 15 & Corollary 18)

This module constructs the master depth-3 `MOD_p ∘ MOD_{m'} ∘ MOD_p` circuits for symmetric
Boolean functions and derives:

* `IsThreeLayerMod`: exact 3-layer modular circuit certification (`MOD_{pOut} ∘ MOD_{pMid} ∘
  MOD_{pBot}`).
* `exists_depth3_mod_of_symmetric` and `exists_depth3_mod_exp_bound`: for any prime `p` and
  nonempty prime set `Q` (`p ∉ Q`), every symmetric Boolean function on `n ≥ 1` bits has a
  depth-3 `MOD_p ∘ MOD_{∏ Q} ∘ MOD_p` circuit of size `exp(O(n^{1 / (#Q + 1)} log n))` whose
  output gate's linear sum always evaluates to `0` or `1` modulo `p`.
* **Theorem 15** (`theorem15_depth3_cc0_symmetric`): `MOD_5 ∘ MOD_6 ∘ MOD_5` circuits of size
  `exp(O(n^{1/3} log n))` for arbitrary symmetric functions.
* **Corollary 18** (`corollary18_depth3_cc0_mod6`): `MOD_5 ∘ MOD_6 ∘ MOD_5` simulation of
  `MOD_5 ∘ SYM` circuits of size `exp(O(n^{1/3} log n))`.
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Exact 3-layer modular circuit predicate `MOD_{pOut} ∘ MOD_{pMid} ∘ MOD_{pBot}`:
gates `< gBot` are `MOD_{pBot}` of depth `≤ 1` wired directly from inputs, gates in
`[gBot, gBot + gMid)` are `MOD_{pMid}` of depth `≤ 2` wired only from inputs or gates `< gBot`,
and the output gate `Fin.last (gBot + gMid)` is `MOD_{pOut}` of depth `≤ 3`. -/
@[expose] def IsThreeLayerMod {n gBot gMid : ℕ} (pOut pMid pBot : ℕ)
    (prog : Program modSignature n (gBot + gMid + 1)) : Prop :=
  prog.depth ≤ 3 ∧
  (prog.lines (Fin.last (gBot + gMid))).op.modulus = pOut ∧
  (∀ j : Fin (gBot + gMid),
    if j.val < gBot then
      (prog.lines j.castSucc).op.modulus = pBot ∧ prog.depths j.castSucc ≤ 1 ∧
      ∀ a, ∃ v : Fin n, (prog.lines j.castSucc).wires a = .input v
    else
      (prog.lines j.castSucc).op.modulus = pMid ∧ prog.depths j.castSucc ≤ 2 ∧
      ∀ a, match (prog.lines j.castSucc).wires a with
        | .input _ => True
        | .gate g' => g'.val < gBot)

/-- Lift a wire in `Wire n 0` (necessarily an input wire) to `Wire n k`. -/
@[expose] def liftInputWire {n : ℕ} (k : ℕ) : Wire n 0 → Wire n k
  | .input i => .input i
  | .gate j => j.elim0

/-- Build a depth-1 layer of `k ≤ N` input-only `MOD` lines without `0 + k` index shift. -/
@[expose] def mkInputModLayer {n N : ℕ} (ls : Fin N → Line modSignature n 0) :
    (k : ℕ) → k ≤ N → Program modSignature n k
  | 0, _ => Program.empty
  | k + 1, hk =>
    Program.gate (mkInputModLayer ls k (Nat.le_of_succ_le hk))
      ((ls ⟨k, hk⟩).mapWires (liftInputWire k))

theorem mkInputModLayer_trace {n N : ℕ} (ls : Fin N → Line modSignature n 0)
    (k : ℕ) (hk : k ≤ N) (x : BitString n) (j : Fin k) :
    (mkInputModLayer ls k hk).trace modInterpretation x (.gate j) =
      (ls ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).eval modInterpretation x Fin.elim0 := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · refine (Program.eval_gate_last (mkInputModLayer ls k (Nat.le_of_succ_le hk))
        ((ls ⟨k, hk⟩).mapWires (liftInputWire k)) modInterpretation x).trans ?_
      simp only [Line.eval, Line.mapWires, Function.comp_def, Fin.val_last]
      congr 1; funext a
      cases hw : (ls ⟨k, hk⟩).wires a with
      | input i => rfl
      | gate g => exact g.elim0
    · refine (Program.trace_gate_castSucc (mkInputModLayer ls k (Nat.le_of_succ_le hk))
        ((ls ⟨k, hk⟩).mapWires (liftInputWire k)) modInterpretation x (.gate j')).trans ?_
      exact ih (Nat.le_of_succ_le hk) j'

theorem mkInputModLayer_depth_le {n N : ℕ} (ls : Fin N → Line modSignature n 0)
    (k : ℕ) (hk : k ≤ N) : (mkInputModLayer ls k hk).depth ≤ 1 := by
  induction k with
  | zero => simp [mkInputModLayer]
  | succ k ih =>
    rw [mkInputModLayer, Program.depth_gate, max_le_iff]
    refine ⟨ih (Nat.le_of_succ_le hk), (Line.depth_le_add_one_iff _ _).2 fun a => ?_⟩
    simp only [Line.mapWires, Function.comp_def]
    cases hw : (ls ⟨k, hk⟩).wires a with
    | input i => rfl
    | gate g => exact g.elim0

theorem mkInputModLayer_lines_spec {n N : ℕ} (ls : Fin N → Line modSignature n 0)
    (k : ℕ) (hk : k ≤ N) (j : Fin k) :
    ((mkInputModLayer ls k hk).lines j).op = (ls ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).op ∧
    ∀ a, ∃ v : Fin n, ((mkInputModLayer ls k hk).lines j).wires a = .input v := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [mkInputModLayer, Program.lines_gate_last]
      refine ⟨rfl, fun a => ?_⟩
      simp only [Line.mapWires, Function.comp_def]
      cases hw : (ls ⟨k, hk⟩).wires a with
      | input v => exact ⟨v, rfl⟩
      | gate g => exact g.elim0
    · rw [mkInputModLayer, Program.lines_gate_castSucc]
      obtain ⟨hop, hw⟩ := ih (Nat.le_of_succ_le hk) j'
      refine ⟨hop, fun a => ?_⟩
      obtain ⟨v, hv⟩ := hw a
      refine ⟨v, ?_⟩
      change Wire.Renaming.castSucc.apply
          (((mkInputModLayer ls k (Nat.le_of_succ_le hk)).lines j').wires a) = Wire.input v
      rw [hv]; rfl

/-- Certify `IsThreeLayerMod pOut pMid pBot` directly from bottom input-only lines, middle lines,
and top line. -/
theorem isThreeLayerMod_of_layers {n gBot gMid pOut pMid pBot : ℕ}
    (botLine : Fin gBot → Line modSignature n 0)
    (midLine : Fin gMid → Line modSignature n gBot)
    (topLine : Line modSignature n (gBot + gMid))
    (hbotMod : ∀ i, (botLine i).op.modulus = pBot)
    (hmidMod : ∀ i, (midLine i).op.modulus = pMid)
    (htopMod : topLine.op.modulus = pOut) :
    IsThreeLayerMod pOut pMid pBot
      (Program.gate (addModLayer (mkInputModLayer botLine gBot le_rfl) midLine gMid le_rfl)
        topLine) := by
  let botProg := mkInputModLayer botLine gBot le_rfl
  let baseProg := addModLayer botProg midLine gMid le_rfl
  have hbot_dep : botProg.depth ≤ 1 := mkInputModLayer_depth_le botLine gBot le_rfl
  have hbase_dep : baseProg.depth ≤ 2 :=
    (addModLayer_depth_le botProg midLine gMid le_rfl).trans (Nat.add_le_add_right hbot_dep 1)
  have hfull_dep : (Program.gate baseProg topLine).depth ≤ 3 := by
    rw [Program.depth_gate, max_le_iff]
    refine ⟨hbase_dep.trans (by omega), (Line.depth_le_add_one_iff _ _).2 fun a => ?_⟩
    exact (Program.wireDepths_le_depth baseProg _).trans hbase_dep
  have hbase_spec : ∀ (k : ℕ) (hk : k ≤ gMid) (j : Fin (gBot + k)),
      if j.val < gBot then
        ((addModLayer botProg midLine k hk).lines j).op.modulus = pBot ∧
        (addModLayer botProg midLine k hk).depths j ≤ 1 ∧
        ∀ a, ∃ v : Fin n, ((addModLayer botProg midLine k hk).lines j).wires a = .input v
      else
        ((addModLayer botProg midLine k hk).lines j).op.modulus = pMid ∧
        (addModLayer botProg midLine k hk).depths j ≤ 2 ∧
        ∀ a, match ((addModLayer botProg midLine k hk).lines j).wires a with
          | .input _ => True
          | .gate g' => g'.val < gBot := by
    intro k hk
    induction k with
    | zero =>
      intro j
      have hj : j.val < gBot := j.isLt
      simp only [hj, ↓reduceIte, addModLayer_zero]
      obtain ⟨hop, hw⟩ := mkInputModLayer_lines_spec botLine gBot le_rfl j
      refine ⟨by rw [hop]; exact hbotMod _,
        (Program.wireDepths_le_depth botProg (.gate j)).trans hbot_dep, hw⟩
    | succ k ih =>
      intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · split_ifs with hlt
        · exact absurd hlt (by simp)
        · have hdep : (addModLayer botProg midLine (k + 1) hk).depths (Fin.last (gBot + k)) ≤ 2 :=
            (Program.wireDepths_le_depth _ (.gate (Fin.last _))).trans
              ((addModLayer_depth_le botProg midLine (k + 1) hk).trans
                (Nat.add_le_add_right hbot_dep 1))
          rw [addModLayer_succ]
          rw [Program.lines_gate_last]
          refine ⟨hmidMod ⟨k, hk⟩, hdep, fun a => ?_⟩
          simp only [Line.mapWires, Function.comp_def]
          cases hw : (midLine ⟨k, hk⟩).wires a with
          | input _ => trivial
          | gate g' => exact g'.isLt
      · have hprev := ih (Nat.le_of_succ_le hk) j'
        simp only [Fin.val_castSucc]
        rw [addModLayer_succ]
        rw [Program.lines_gate_castSucc, Program.depths_gate_castSucc]
        split_ifs with hj
        · simp only [hj, ↓reduceIte] at hprev
          refine ⟨hprev.1, hprev.2.1, fun a => ?_⟩
          obtain ⟨v, hv⟩ := hprev.2.2 a
          refine ⟨v, ?_⟩
          change Wire.Renaming.castSucc.apply
              (((addModLayer botProg midLine k (Nat.le_of_succ_le hk)).lines j').wires a) =
            Wire.input v
          rw [hv]; rfl
        · simp only [hj, ↓reduceIte] at hprev
          refine ⟨hprev.1, hprev.2.1, fun a => ?_⟩
          have ha := hprev.2.2 a
          simp only [Line.mapWires, Function.comp_def]
          cases hw : ((addModLayer botProg midLine k (Nat.le_of_succ_le hk)).lines j').wires a with
          | input _ => trivial
          | gate g' => rw [hw] at ha; exact ha
  refine ⟨hfull_dep, by simp [htopMod], fun j => ?_⟩
  rw [Program.lines_gate_castSucc, Program.depths_gate_castSucc]
  have hsp := hbase_spec gMid le_rfl j
  split_ifs with hj
  · simp only [hj, ↓reduceIte] at hsp
    refine ⟨hsp.1, hsp.2.1, fun a => ?_⟩
    obtain ⟨v, hv⟩ := hsp.2.2 a
    refine ⟨v, ?_⟩
    change Wire.Renaming.castSucc.apply ((baseProg.lines j).wires a) = Wire.input v
    rw [hv]; rfl
  · simp only [hj, ↓reduceIte] at hsp
    refine ⟨hsp.1, hsp.2.1, fun a => ?_⟩
    have ha := hsp.2.2 a
    simp only [Line.mapWires, Function.comp_def]
    cases hw : (baseProg.lines j).wires a with
    | input _ => trivial
    | gate g' => rw [hw] at ha; exact ha

/-- **Master Depth-3 `MOD_p ∘ MOD_{m'} ∘ MOD_p` Construction**:
Let `p` be a prime, `Q` a nonempty finite set of primes not containing `p`, and `m' = ∏ q ∈ Q, q`.
For any `n ≥ 1`, `t ≥ 1` with block size `v = (n + t - 1) / t`, exponents `exp` satisfying
`v < ∏ q ∈ Q, q ^ exp q`, and degree bound `D = Q.sup (fun q => q ^ exp q - 1)`, every symmetric
Boolean function `f : BitString n → Bool` is computed by a depth-3 `MOD_p ∘ MOD_{m'} ∘ MOD_p`
circuit with:
* `gBot ≤ t * ((v + 1) * p) ^ D` bottom `MOD_p` gates,
* `gMid ≤ ((v + 1) * m') ^ t` middle `MOD_{m'}` gates,
* one top `MOD_p` gate whose input linear sum is congruent modulo `p` to `(f x).toNat` (always `0`
  or `1` modulo `p`). -/
theorem exists_depth3_mod_of_symmetric {p : ℕ} (hp : p.Prime)
    (Q : Finset ℕ) (hQne : Q.Nonempty) (hQ : ∀ q ∈ Q, q.Prime) (hpQ : p ∉ Q)
    (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) (exp : ℕ → ℕ)
    (hprod : (n + t - 1) / t < ∏ q ∈ Q, q ^ exp q)
    (f : BitString n → Bool) (hf : BooleanFunction.IsSymmetric f) :
    let v := (n + t - 1) / t
    let m' := ∏ q ∈ Q, q
    let D := Q.sup (fun q => q ^ exp q - 1)
    ∃ (gBot gMid : ℕ) (base : Program modSignature n (gBot + gMid))
      (topLine : Line modSignature n (gBot + gMid)),
      gBot ≤ t * ((v + 1) * p) ^ D ∧
      gMid ≤ ((v + 1) * m') ^ t ∧
      IsThreeLayerMod p m' p (Program.gate base topLine) ∧
      (∀ x : BitString n,
        (BitString.weight (fun i => base.trace modInterpretation x (topLine.wires i)) +
          topLine.op.constOnes) % p = (f x).toNat) := by
  classical
  set v := (n + t - 1) / t
  set m' := ∏ q ∈ Q, q
  set D := Q.sup (fun q => q ^ exp q - 1)
  have hm'_ge2 : 2 ≤ m' := by
    obtain ⟨q₀, hq₀⟩ := hQne
    have hq₀_ge2 : 2 ≤ q₀ := (hQ q₀ hq₀).two_le
    have hpos : 0 < ∏ q ∈ Q.erase q₀, q :=
      Finset.prod_pos fun q hq => (hQ q (Finset.mem_of_mem_erase hq)).pos
    have hm'eq : m' = q₀ * ∏ q ∈ Q.erase q₀, q := (Finset.mul_prod_erase Q id hq₀).symm
    rw [hm'eq]
    exact hq₀_ge2.trans (Nat.le_mul_of_pos_right q₀ hpos)
  have hcop : Nat.Coprime p m' :=
    Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hQ q hq)).2 (fun heq => hpQ (heq ▸ hq))
  have : NeZero m' := ⟨by omega⟩
  let g : ℕ → Bool := fun w =>
    if hw : w ≤ n then f (fun i => decide (i.val < w)) else false
  have hfg : ∀ x : BitString n, f x = g (BitString.weight x) := by
    intro x
    have hle : BitString.weight x ≤ n := by simpa using BitString.weight_le x
    simp only [g, hle, ↓reduceDIte]
    apply hf
    have hwt : BitString.weight (fun i : Fin n => decide (i.val < BitString.weight x)) =
        BitString.weight x := by
      rw [BitString.weight_eq_sum_toNat]
      have hcard : #(univ.filter (fun i : Fin n => i.val < BitString.weight x)) =
          BitString.weight x := by
        calc #(univ.filter (fun i : Fin n => i.val < BitString.weight x))
            = #(Finset.range (BitString.weight x)) := by
              refine Finset.card_bij (fun (i : Fin n) _ => i.val) (fun i hi => ?_)
                (fun _ _ _ _ h => Fin.ext h) (fun m hm => ?_)
              · exact Finset.mem_range.2 (mem_filter.1 hi).2
              · have hm' : m < BitString.weight x := Finset.mem_range.1 hm
                exact ⟨⟨m, lt_of_lt_of_le hm' hle⟩, mem_filter.2 ⟨mem_univ _, hm'⟩, rfl⟩
          _ = BitString.weight x := Finset.card_range _
      have hsum_f : ∑ i : Fin n, (decide (i.val < BitString.weight x)).toNat =
          #(univ.filter (fun i : Fin n => i.val < BitString.weight x)) := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i.val < BitString.weight x <;> simp [h]
      rw [hsum_f, hcard]
    exact hwt.symm
  let subIdx (j : Fin t) := {S : Finset (Fin (blockSize n t j)) // #S ≤ D}
  let botKey := Σ j : Fin t, Σ S : subIdx j, (Fin #S.1 → Fin p)
  let gBot := Fintype.card botKey
  have hgBot_le : gBot ≤ t * ((v + 1) * p) ^ D := by
    unfold gBot botKey
    rw [Fintype.card_sigma]
    have hblock : ∀ j : Fin t,
        Fintype.card (Σ S : subIdx j, (Fin #S.1 → Fin p)) ≤ ((v + 1) * p) ^ D := by
      intro j
      rw [Fintype.card_sigma]
      have h1 : ∀ S : subIdx j, Fintype.card (Fin #S.1 → Fin p) ≤ p ^ D := fun S => by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        exact Nat.pow_le_pow_right hp.pos S.2
      refine (Finset.sum_le_sum fun S _ => h1 S).trans ?_
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_pow]
      refine Nat.mul_le_mul_right (p ^ D) ?_
      have hcard_sub : Fintype.card (subIdx j) =
          #((univ : Finset (Fin (blockSize n t j))).powerset.filter (fun S => #S ≤ D)) := by
        rw [Fintype.card_subtype]
        refine congrArg Finset.card ?_
        ext S; simp
      rw [hcard_sub]
      exact (card_powerset_le (blockSize n t j) D).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right (blockSize_le j) 1) D)
    calc ∑ j : Fin t, Fintype.card (Σ S : subIdx j, (Fin #S.1 → Fin p))
        ≤ ∑ _j : Fin t, ((v + 1) * p) ^ D := Finset.sum_le_sum fun j _ => hblock j
      _ = t * ((v + 1) * p) ^ D := by simp
  let eBot : Fin gBot ≃ botKey := (Fintype.equivFinOfCardEq rfl).symm
  let eSet {j : Fin t} (S : subIdx j) : Fin #S.1 ≃ {i : Fin (blockSize n t j) // i ∈ S.1} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S.1)).symm
  let botLine (idx : Fin gBot) : Line modSignature n 0 :=
    let ⟨j, S, c⟩ := eBot idx
    weightedModLine p 0 (fun a : Fin #S.1 => (c a).val)
      (fun a => Wire.input ⟨j.val * v + (eSet S a).1.val, blockIdx_lt j (eSet S a).1⟩)
  let botProg : Program modSignature n gBot := mkInputModLayer botLine gBot le_rfl
  have hbot_eval : ∀ (x : BitString n) (j : Fin t) (S : subIdx j) (c : Fin #S.1 → Fin p),
      botProg.trace modInterpretation x (.gate (eBot.symm ⟨j, S, c⟩)) =
        decide ((∑ a : Fin #S.1, (c a).val *
          (x ⟨j.val * v + (eSet S a).1.val, blockIdx_lt j (eSet S a).1⟩).toNat) % p ≠ 0) := by
    intro x j S c
    rw [mkInputModLayer_trace]
    simp only [Fin.eta]
    dsimp only [botLine]
    rw [Equiv.apply_symm_apply]
    simp only [Line.eval, modInterpretation_apply]
    change decide ((BitString.weight (fun pos =>
      Program.empty.trace modInterpretation x
        ((weightedModLine p 0 (fun a : Fin #S.1 => (c a).val)
          (fun a => Wire.input
            ⟨j.val * v + (eSet S a).1.val, blockIdx_lt j (eSet S a).1⟩)).wires pos)) +
      0) % p ≠ 0) = _
    rw [weightedModLine_weight, add_zero]
    rfl
  have hmon_lin : ∀ (j : Fin t) (S : subIdx j),
      ∃ (u0 : Fin m') (u : (Fin #S.1 → Fin p) → Fin m'),
        ∀ x : BitString n,
          (u0.val + ∑ c : Fin #S.1 → Fin p,
            (u c).val * (botProg.trace modInterpretation x (.gate (eBot.symm ⟨j, S, c⟩))).toNat) %
            m' =
            ∏ i ∈ S.1, (x ⟨j.val * v + i.val, blockIdx_lt j i⟩).toNat := by
    intro j S
    obtain ⟨u0, u, hu⟩ := proposition10_linearization_not_dvd hm'_ge2 hp.two_le hcop.symm
      #S.1 (fun _ => true)
    refine ⟨u0, u, fun x => ?_⟩
    have hspec := hu (fun a => (x ⟨j.val * v + (eSet S a).1.val, blockIdx_lt j (eSet S a).1⟩).toNat)
    have hsum_eq : ∑ c : Fin #S.1 → Fin p,
        (u c).val * (botProg.trace modInterpretation x (.gate (eBot.symm ⟨j, S, c⟩))).toNat =
        ∑ c : Fin #S.1 → Fin p, (u c).val *
          (if (∑ a, (c a).val *
            (x ⟨j.val * v + (eSet S a).1.val, blockIdx_lt j (eSet S a).1⟩).toNat) % p ≠ 0
          then 1 else 0) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hbot_eval x j S c]
      by_cases h : (∑ a : Fin #S.1, (c a).val *
          (x ⟨j.val * v + (eSet S a).1.val, blockIdx_lt j (eSet S a).1⟩).toNat) % p ≠ 0 <;>
        simp [h]
    rw [hsum_eq, hspec]
    have hall_iff : (∀ a : Fin #S.1,
          decide ((x ⟨j.val * v + (eSet S a).1.val, blockIdx_lt j (eSet S a).1⟩).toNat % p ≠ 0) =
            true) ↔
        (∀ i ∈ S.1, x ⟨j.val * v + i.val, blockIdx_lt j i⟩ = true) := by
      constructor
      · intro h i hi
        have ha := h ((eSet S).symm ⟨i, hi⟩)
        simp only [Equiv.apply_symm_apply, decide_eq_true_eq] at ha
        cases hx : x ⟨j.val * v + i.val, blockIdx_lt j i⟩
        · simp [hx] at ha
        · rfl
      · intro h a
        have hx := h (eSet S a).1 (eSet S a).2
        simp [hx, Nat.mod_eq_of_lt hp.one_lt]
    by_cases h : ∀ i ∈ S.1, x ⟨j.val * v + i.val, blockIdx_lt j i⟩ = true
    · have hite : (if (∀ a : Fin #S.1,
          decide ((x ⟨j.val * v + (eSet S a).1.val, blockIdx_lt j (eSet S a).1⟩).toNat % p ≠ 0) =
            true) then 1 else 0) = 1 :=
        ite_eq_left_iff.2 fun hnot => absurd (hall_iff.2 h) hnot
      rw [hite]
      symm
      exact Finset.prod_eq_one fun i hi => by simp [h i hi]
    · have hite : (if (∀ a : Fin #S.1,
          decide ((x ⟨j.val * v + (eSet S a).1.val, blockIdx_lt j (eSet S a).1⟩).toNat % p ≠ 0) =
            true) then 1 else 0) = 0 :=
        ite_eq_right_iff.2 fun ha => absurd (hall_iff.1 ha) h
      rw [hite]
      push Not at h
      obtain ⟨i, hiS, hif⟩ := h
      have hfalse : x ⟨j.val * v + i.val, blockIdx_lt j i⟩ = false := by
        cases hx : x ⟨j.val * v + i.val, blockIdx_lt j i⟩ <;> simp_all
      symm
      exact Finset.prod_eq_zero hiS (by simp [hfalse])
  have hblock_lin : ∀ (j : Fin t) (Tj : Fin (v + 1)),
      ∃ (c0 : ℕ) (coef : Fin gBot → ℕ),
        ∀ x : BitString n,
          (c0 + ∑ idx : Fin gBot,
            coef idx * (botProg.trace modInterpretation x (.gate idx)).toNat) % m' = 0 ↔
            BitString.weight (fun i : Fin (blockSize n t j) =>
              x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = Tj.val := by
    intro j Tj
    by_cases hTj_le : Tj.val ≤ blockSize n t j
    · have hprod_j : blockSize n t j < ∏ q ∈ Q, q ^ exp q :=
        lt_of_le_of_lt (blockSize_le j) hprod
      set P := crtEmajPoly Q exp (blockSize n t j) Tj.val
      have hdegP : P.totalDegree ≤ D := totalDegree_crtEmajPoly_le Q hQ exp _ _
      obtain ⟨coeff, hcoeff⟩ := exists_multilinear_rep P hdegP
      choose u0 u hu using fun S : subIdx j => hmon_lin j S
      let coefMod (S : subIdx j) : ℕ := ((coeff S.1 : ZMod m')).val
      let c0 : ℕ := ∑ S : subIdx j, coefMod S * (u0 S).val
      let coef : Fin gBot → ℕ := fun idx =>
        match eBot idx with
        | ⟨j', S, c⟩ =>
          if hjj : j' = j then
            by subst hjj; exact coefMod S * (u S c).val
          else 0
      refine ⟨c0, coef, fun x => ?_⟩
      let xj : BitString (blockSize n t j) :=
        fun i => x ⟨j.val * v + i.val, blockIdx_lt j i⟩
      have hcast : (((c0 + ∑ idx : Fin gBot,
            coef idx * (botProg.trace modInterpretation x (.gate idx)).toNat) : ℕ) : ZMod m') =
          ((MvPolynomial.eval (fun i => ((xj i).toNat : ℤ)) P : ℤ) : ZMod m') := by
        rw [hcoeff xj, Nat.cast_add, Nat.cast_sum, Int.cast_sum]
        have hsum_bot : (∑ idx : Fin gBot,
              ((coef idx * (botProg.trace modInterpretation x (.gate idx)).toNat : ℕ) : ZMod m')) =
            ∑ S : subIdx j, ∑ c : Fin #S.1 → Fin p,
              ((coefMod S * (u S c).val *
                (botProg.trace modInterpretation x (.gate (eBot.symm ⟨j, S, c⟩))).toNat : ℕ) :
                ZMod m') := by
          rw [← Equiv.sum_comp eBot.symm]
          simp only [botKey, Fintype.sum_sigma]
          rw [Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun c _ => ?_
            simp only [coef, Equiv.apply_symm_apply, ↓reduceDIte]
            rfl
          · intro j' _ hj'
            refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun c _ => ?_
            simp [coef, hj']
          · intro hj; exact absurd (mem_univ j) hj
        rw [Nat.cast_sum, hsum_bot, ← Finset.sum_add_distrib]
        have hsub_sum : ∑ S ∈ (univ : Finset (Fin (blockSize n t j))).powerset.filter
              (fun S => #S ≤ D),
              (((coeff S * ∏ i ∈ S, ((xj i).toNat : ℤ)) : ℤ) : ZMod m') =
            ∑ S : subIdx j,
              (((coeff S.1 * ∏ i ∈ S.1, ((xj i).toNat : ℤ)) : ℤ) : ZMod m') := by
          refine Finset.sum_bij (fun S hS => ⟨S, (mem_filter.1 hS).2⟩)
            (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun S _ => ⟨S.1, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), S.2⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hsub_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        have huS := congrArg (fun k : ℕ => (k : ZMod m')) (hu S x)
        rw [ZMod.natCast_mod] at huS
        have hLHS : ((coefMod S * (u0 S).val : ℕ) : ZMod m') +
            ∑ c : Fin #S.1 → Fin p, ((coefMod S * (u S c).val *
              (botProg.trace modInterpretation x (.gate (eBot.symm ⟨j, S, c⟩))).toNat : ℕ) :
              ZMod m') =
            (coefMod S : ZMod m') * (((u0 S).val + ∑ c : Fin #S.1 → Fin p,
              (u S c).val *
                (botProg.trace modInterpretation x (.gate (eBot.symm ⟨j, S, c⟩))).toNat : ℕ) :
              ZMod m') := by
          rw [Nat.cast_add, Nat.cast_sum, mul_add, Finset.mul_sum]
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun c _ => ?_; push_cast; ring
        rw [hLHS, huS]
        simp only [coefMod, ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_prod,
          Int.cast_natCast, Nat.cast_prod, xj]
      rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, hcast,
        ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
      exact eval_crtEmajPoly_mod_eq_zero_iff Q hQ exp (blockSize n t j) Tj.val hTj_le hprod_j xj
    · refine ⟨1, fun _ => 0, fun x => ?_⟩
      simp only [zero_mul, sum_const_zero, add_zero, Nat.mod_eq_of_lt (by omega : 1 < m'),
        one_ne_zero, false_iff]
      have hle : BitString.weight (fun i : Fin (blockSize n t j) =>
          x ⟨j.val * v + i.val, blockIdx_lt j i⟩) ≤ blockSize n t j := by
        simpa using BitString.weight_le (fun i : Fin (blockSize n t j) =>
          x ⟨j.val * v + i.val, blockIdx_lt j i⟩)
      omega
  choose c0_b coef_b hblock_eq using hblock_lin
  obtain ⟨w0_top, w_top, hw_top⟩ :=
    proposition10_linearization_not_dvd hp.two_le hm'_ge2 hcop t (fun _ => false)
  let validTuples : Finset (Fin t → Fin (v + 1)) :=
    univ.filter fun Tvec => g (∑ j, (Tvec j).val) = true
  let midKey := {Tvec : Fin t → Fin (v + 1) // Tvec ∈ validTuples} × (Fin t → Fin m')
  let gMid := Fintype.card midKey
  have hgMid_le : gMid ≤ ((v + 1) * m') ^ t := by
    unfold gMid midKey
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      mul_pow]
    refine Nat.mul_le_mul_right (m' ^ t) ?_
    calc #validTuples ≤ #(univ : Finset (Fin t → Fin (v + 1))) := Finset.card_le_univ _
      _ = (v + 1) ^ t := by simp
  let eMid : Fin gMid ≃ midKey := (Fintype.equivFinOfCardEq rfl).symm
  let midLine (idx : Fin gMid) : Line modSignature n gBot :=
    let ⟨Tvec, c⟩ := eMid idx
    weightedModLine m' (∑ j : Fin t, (c j).val * c0_b j (Tvec.1 j))
      (fun bIdx : Fin gBot => ∑ j : Fin t, (c j).val * coef_b j (Tvec.1 j) bIdx)
      (fun bIdx => Wire.gate bIdx)
  let baseProg : Program modSignature n (gBot + gMid) :=
    addModLayer botProg midLine gMid le_rfl
  let topLine : Line modSignature n (gBot + gMid) :=
    weightedModLine p (#validTuples * w0_top.val)
      (fun mIdx : Fin gMid => (w_top (eMid mIdx).2).val)
      (fun mIdx => Wire.gate (Fin.natAdd gBot mIdx))
  refine ⟨gBot, gMid, baseProg, topLine, hgBot_le, hgMid_le, ?_, ?_⟩
  · exact isThreeLayerMod_of_layers botLine midLine topLine
      (fun idx => by dsimp only [botLine]; obtain ⟨j, S, c⟩ := eBot idx; rfl)
      (fun idx => by dsimp only [midLine]; obtain ⟨Tvec, c⟩ := eMid idx; rfl)
      rfl
  · intro x
    rw [weightedModLine_weight]
    have hmid_eval : ∀ (Tvec : {Tvec : Fin t → Fin (v + 1) // Tvec ∈ validTuples})
        (c : Fin t → Fin m'),
        baseProg.trace modInterpretation x (.gate (Fin.natAdd gBot (eMid.symm (Tvec, c)))) =
          decide ((∑ j : Fin t, (c j).val *
            (c0_b j (Tvec.1 j) + ∑ bIdx : Fin gBot,
              coef_b j (Tvec.1 j) bIdx *
                (botProg.trace modInterpretation x (.gate bIdx)).toNat)) % m' ≠ 0) := by
      intro Tvec c
      rw [addModLayer_trace_new]
      simp only [Fin.eta]
      dsimp only [midLine]
      rw [Equiv.apply_symm_apply]
      simp only [Line.eval, modInterpretation_apply]
      change decide ((BitString.weight (fun pos =>
        botProg.trace modInterpretation x
          ((weightedModLine m' (∑ j : Fin t, (c j).val * c0_b j (Tvec.1 j))
            (fun bIdx : Fin gBot => ∑ j : Fin t, (c j).val * coef_b j (Tvec.1 j) bIdx)
            (fun bIdx => Wire.gate bIdx)).wires pos)) +
        ∑ j : Fin t, (c j).val * c0_b j (Tvec.1 j)) % m' ≠ 0) = _
      rw [weightedModLine_weight]
      congr 1; congr 1; congr 1
      rw [add_comm]
      have hswap : (∑ bIdx : Fin gBot,
            (∑ j : Fin t, (c j).val * coef_b j (Tvec.1 j) bIdx) *
              (botProg.trace modInterpretation x (.gate bIdx)).toNat) =
          ∑ j : Fin t, (c j).val * ∑ bIdx : Fin gBot,
            coef_b j (Tvec.1 j) bIdx *
              (botProg.trace modInterpretation x (.gate bIdx)).toNat := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun bIdx _ => by ring
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_group : (∑ mIdx : Fin gMid, (w_top (eMid mIdx).2).val *
          (baseProg.trace modInterpretation x (.gate (Fin.natAdd gBot mIdx))).toNat) +
          #validTuples * w0_top.val =
        ∑ Tvec ∈ validTuples, (w0_top.val + ∑ c : Fin t → Fin m', (w_top c).val *
          (if (∑ j : Fin t, (c j).val *
            (c0_b j (Tvec j) + ∑ bIdx : Fin gBot,
              coef_b j (Tvec j) bIdx *
                (botProg.trace modInterpretation x (.gate bIdx)).toNat)) % m' ≠ 0
          then 1 else 0)) := by
      rw [← Equiv.sum_comp eMid.symm]
      simp only [midKey, Fintype.sum_prod_type, Equiv.apply_symm_apply]
      rw [Finset.sum_coe_sort_eq_attach]
      have hconst : #validTuples * w0_top.val = ∑ _Tvec ∈ validTuples.attach, w0_top.val := by
        simp [Finset.sum_const, smul_eq_mul]
      rw [hconst, add_comm, ← Finset.sum_add_distrib]
      rw [← Finset.sum_attach (s := validTuples)]
      refine Finset.sum_congr rfl fun Tvec _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hmid_eval Tvec c]
      congr 1
      cases hdec : decide ((∑ j : Fin t, (c j).val *
          (c0_b j (Tvec.1 j) + ∑ bIdx : Fin gBot,
            coef_b j (Tvec.1 j) bIdx *
              (botProg.trace modInterpretation x (.gate bIdx)).toNat)) % m' ≠ 0) with
      | false =>
        have hf' : ¬ ((∑ j : Fin t, (c j).val *
            (c0_b j (Tvec.1 j) + ∑ bIdx : Fin gBot,
              coef_b j (Tvec.1 j) bIdx *
                (botProg.trace modInterpretation x (.gate bIdx)).toNat)) % m' ≠ 0) :=
          of_decide_eq_false hdec
        rw [ite_eq_right_iff.2 fun h => absurd h hf']; rfl
      | true =>
        have ht' : (∑ j : Fin t, (c j).val *
            (c0_b j (Tvec.1 j) + ∑ bIdx : Fin gBot,
              coef_b j (Tvec.1 j) bIdx *
                (botProg.trace modInterpretation x (.gate bIdx)).toNat)) % m' ≠ 0 :=
          of_decide_eq_true hdec
        rw [ite_eq_left_iff.2 fun h => absurd ht' h]; rfl
    have htop_c : topLine.op.constOnes = #validTuples * w0_top.val := rfl
    rw [htop_c, hsum_group, Finset.sum_nat_mod]
    have hterm_mod : ∀ Tvec ∈ validTuples,
        (w0_top.val + ∑ c : Fin t → Fin m', (w_top c).val *
          (if (∑ j : Fin t, (c j).val *
            (c0_b j (Tvec j) + ∑ bIdx : Fin gBot,
              coef_b j (Tvec j) bIdx *
                (botProg.trace modInterpretation x (.gate bIdx)).toNat)) % m' ≠ 0
          then 1 else 0)) % p =
        if ∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
            x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val then 1 else 0 := by
      intro Tvec _
      rw [hw_top]
      have hiff : (∀ j : Fin t,
            decide ((c0_b j (Tvec j) + ∑ bIdx : Fin gBot,
              coef_b j (Tvec j) bIdx *
                (botProg.trace modInterpretation x (.gate bIdx)).toNat) % m' ≠ 0) = false) ↔
          (∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
            x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val) := by
        refine forall_congr' fun j => ?_
        simp only [decide_eq_false_iff_not, not_not, hblock_eq j (Tvec j) x]
      by_cases h : ∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
          x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val
      · rw [ite_eq_left_iff.2 fun hn => absurd (hiff.2 h) hn,
          ite_eq_left_iff.2 fun hn => absurd h hn]
      · rw [ite_eq_right_iff.2 fun ha => absurd (hiff.1 ha) h,
          ite_eq_right_iff.2 fun ha => absurd ha h]
    rw [Finset.sum_congr rfl hterm_mod]
    let Tx : Fin t → Fin (v + 1) := fun j =>
      ⟨BitString.weight (fun i : Fin (blockSize n t j) =>
          x ⟨j.val * v + i.val, blockIdx_lt j i⟩),
        Nat.lt_succ_of_le (le_trans
          (by
            have hw := BitString.weight_le (fun i : Fin (blockSize n t j) =>
              x ⟨j.val * v + i.val, blockIdx_lt j i⟩)
            simpa only [Fintype.card_fin] using hw)
          (blockSize_le j))⟩
    have hTx_sum : ∑ j : Fin t, (Tx j).val = BitString.weight x := sum_blockWeight hn ht x
    have hmatch : ∀ Tvec : Fin t → Fin (v + 1),
        (∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
          x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val) ↔ Tvec = Tx := by
      intro Tvec
      constructor
      · intro h; funext j; exact Fin.ext (h j).symm
      · intro h j; rw [h]
    have hsum_ind : (∑ Tvec ∈ validTuples,
          if ∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
              x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val then 1 else 0) =
        (f x).toNat := by
      have hconv : ∀ Tvec ∈ validTuples,
          (if ∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
              x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val then 1 else 0) =
          (if Tvec = Tx then 1 else 0) := fun Tvec _ => by
        by_cases h : Tvec = Tx
        · have h' := (hmatch Tvec).2 h
          rw [ite_eq_left_iff.2 fun ha => absurd h' ha, ite_eq_left_iff.2 fun ha => absurd h ha]
        · have h' : ¬ ∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
              x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val :=
            fun ha => h ((hmatch Tvec).1 ha)
          rw [ite_eq_right_iff.2 fun ha => absurd ha h',
            ite_eq_right_iff.2 fun ha => absurd ha h]
      rw [Finset.sum_congr rfl hconv, Finset.sum_ite_eq']
      by_cases hfx : f x = true
      · have hTx_mem : Tx ∈ validTuples := by
          rw [mem_filter]
          exact ⟨mem_univ _, by rw [hTx_sum, ← hfg x, hfx]⟩
        simp only [hTx_mem, ↓reduceIte, hfx, Bool.toNat_true]
      · have hTx_nmem : Tx ∉ validTuples := by
          rw [mem_filter]
          intro ⟨_, hg⟩
          rw [hTx_sum, ← hfg x] at hg
          exact hfx hg
        have hfalse : f x = false := Bool.eq_false_iff.2 hfx
        simp only [hTx_nmem, ↓reduceIte, hfalse, Bool.toNat_false]
    rw [hsum_ind]
    have hlt : (f x).toNat < p := lt_of_le_of_lt (by cases f x <;> decide) hp.one_lt
    exact Nat.mod_eq_of_lt hlt

/-- **Depth-3 size bound for any prime `p` and nonempty prime set `Q` (`p ∉ Q`)**:
every symmetric function on `n ≥ 1` bits has a depth-3 `MOD_p ∘ MOD_{m'} ∘ MOD_p` circuit
(with output sum always `0` or `1` modulo `p`) of size
`≤ exp(C * n^{1 / (#Q + 1)} * log (n + 2))`. -/
theorem exists_depth3_mod_exp_bound {p : ℕ} (hp : p.Prime)
    (Q : Finset ℕ) (hQne : Q.Nonempty) (hQ : ∀ q ∈ Q, q.Prime) (hpQ : p ∉ Q) :
    let m' := ∏ q ∈ Q, q
    let r := #Q + 1
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 1 ≤ n) (f : BitString n → Bool),
      BooleanFunction.IsSymmetric f →
      ∃ (gBot gMid : ℕ) (base : Program modSignature n (gBot + gMid))
        (topLine : Line modSignature n (gBot + gMid)),
        ((gBot + gMid + 1 : ℕ) : ℝ) ≤
          Real.exp (C * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ)) ∧
        IsThreeLayerMod p m' p (Program.gate base topLine) ∧
        (∀ x : BitString n,
          (BitString.weight (fun i => base.trace modInterpretation x (topLine.wires i)) +
            topLine.op.constOnes) % p = (f x).toNat) := by
  classical
  set m' := ∏ q ∈ Q, q
  set k := #Q
  set r := k + 1
  have hk_pos : 1 ≤ k := Finset.Nonempty.card_pos hQne
  have hm'_pos : 1 ≤ m' := Finset.prod_pos fun q hq => (hQ q hq).pos
  set qMax := Q.sup id
  have hqMax_ge : ∀ q ∈ Q, q ≤ qMax := fun q hq => Finset.le_sup (f := id) hq
  have hqMax_pos : 2 ≤ qMax := by
    obtain ⟨q₀, hq₀⟩ := hQne
    exact (hQ q₀ hq₀).two_le.trans (hqMax_ge q₀ hq₀)
  set C₀ : ℝ := 4 * (qMax : ℝ) * (Real.log (p : ℝ) + Real.log (m' : ℝ) + 4) + 10
  refine ⟨C₀, by positivity, fun n hn f hf => ?_⟩
  have hα0 : (0 : ℝ) < 1 / (r : ℝ) := by positivity
  have hα1 : (1 : ℝ) / (r : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < r by omega)
  set t := max 1 (Nat.floor ((n : ℝ) ^ (1 / (r : ℝ))))
  have ht : 1 ≤ t := le_max_left 1 _
  set v := (n + t - 1) / t
  have ⟨ht_le, hv_le⟩ := block_size_bound_rpow hn hα0 hα1
  let M : ℕ := max 1 (Nat.floor ((v : ℝ) ^ (1 / (k : ℝ))))
  let exp : ℕ → ℕ := fun q => if 2 ≤ q then Nat.log q M + 1 else 0
  have hq_pow_gt : ∀ q ∈ Q, (v : ℝ) ^ (1 / (k : ℝ)) < ((q ^ exp q : ℕ) : ℝ) := by
    intro q hq
    have hq2 : 2 ≤ q := (hQ q hq).two_le
    simp only [exp, hq2, ↓reduceIte]
    have hlt : M < q ^ (Nat.log q M + 1) := Nat.lt_pow_succ_log_self (by omega) M
    have hM_ge : (v : ℝ) ^ (1 / (k : ℝ)) < (M : ℝ) + 1 := by
      have h1 := Nat.lt_floor_add_one ((v : ℝ) ^ (1 / (k : ℝ)))
      have h2 : (Nat.floor ((v : ℝ) ^ (1 / (k : ℝ))) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_max_right 1 _
      linarith
    have hlt_real : (M : ℝ) + 1 ≤ ((q ^ (Nat.log q M + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    exact lt_of_lt_of_le hM_ge hlt_real
  have hprod_gt : v < ∏ q ∈ Q, q ^ exp q := by
    suffices (v : ℝ) < ((∏ q ∈ Q, q ^ exp q : ℕ) : ℝ) by exact_mod_cast this
    rw [Nat.cast_prod]
    have h1 : (v : ℝ) ≤ ∏ _q ∈ Q, (v : ℝ) ^ (1 / (k : ℝ)) := by
      rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hkk : (1 / (k : ℝ)) * (k : ℝ) = 1 := by
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        field_simp
      rw [hkk, Real.rpow_one]
    have hprod_lt' : ∏ _q ∈ Q, (v : ℝ) ^ (1 / (k : ℝ)) < ∏ q ∈ Q, ((q ^ exp q : ℕ) : ℝ) := by
      obtain ⟨q0, hq0⟩ := hQne
      rw [← Finset.mul_prod_erase Q _ hq0, ← Finset.mul_prod_erase Q _ hq0]
      have hrest : ∏ _q ∈ Q.erase q0, (v : ℝ) ^ (1 / (k : ℝ)) ≤
          ∏ q ∈ Q.erase q0, ((q ^ exp q : ℕ) : ℝ) := by
        gcongr with q hq
        exact (hq_pow_gt q (Finset.mem_of_mem_erase hq)).le
      have hpos : (0 : ℝ) < ∏ q ∈ Q.erase q0, ((q ^ exp q : ℕ) : ℝ) :=
        Finset.prod_pos fun q hq => by
          exact_mod_cast pow_pos (hQ q (Finset.mem_of_mem_erase hq)).pos _
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hq_pow_gt q0 hq0) hrest (by positivity) hpos
    exact lt_of_le_of_lt h1 hprod_lt'
  obtain ⟨gBot, gMid, base, topLine, hgBot, hgMid, h3, hsum⟩ :=
    exists_depth3_mod_of_symmetric hp Q hQne hQ hpQ n t hn ht exp hprod_gt f hf
  refine ⟨gBot, gMid, base, topLine, ?_, h3, hsum⟩
  set D := Q.sup (fun q => q ^ exp q - 1)
  have hD_le : (D : ℝ) ≤ 3 * (qMax : ℝ) * (n : ℝ) ^ (1 / (r : ℝ)) := by
    have hM_le : (M : ℝ) ≤ 3 * (n : ℝ) ^ (1 / (r : ℝ)) := by
      have hv_rpow : (v : ℝ) ^ (1 / (k : ℝ)) ≤ 3 * (n : ℝ) ^ (1 / (r : ℝ)) := by
        have hexp_eq : (1 - 1 / (r : ℝ)) * (1 / (k : ℝ)) = 1 / (r : ℝ) := by
          have hr_eq : (r : ℝ) = (k : ℝ) + 1 := by exact_mod_cast (rfl : r = k + 1)
          have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
          have hr0 : (r : ℝ) ≠ 0 := by positivity
          rw [hr_eq]; field_simp; ring
        calc (v : ℝ) ^ (1 / (k : ℝ))
            ≤ (3 * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (1 / (k : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hv_le (by positivity)
          _ = (3 : ℝ) ^ (1 / (k : ℝ)) * ((n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (1 / (k : ℝ)) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 3 * (n : ℝ) ^ ((1 - 1 / (r : ℝ)) * (1 / (k : ℝ))) := by
              rw [← Real.rpow_mul (by positivity)]
              gcongr
              calc (3 : ℝ) ^ (1 / (k : ℝ)) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num)
                      (div_le_one_of_le₀ (by exact_mod_cast hk_pos) (by positivity))
                _ = 3 := Real.rpow_one 3
          _ = 3 * (n : ℝ) ^ (1 / (r : ℝ)) := by rw [hexp_eq]
      have h1 : (1 : ℝ) ≤ 3 * (n : ℝ) ^ (1 / (r : ℝ)) := by
        have := Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)) hα0.le
        linarith
      simp only [M]
      rcases le_total 1 (Nat.floor ((v : ℝ) ^ (1 / (k : ℝ)))) with h | h
      · rw [max_eq_right h]; exact (Nat.floor_le (by positivity)).trans hv_rpow
      · rw [max_eq_left h]; exact_mod_cast h1
    have hD_nat : D ≤ qMax * M := by
      rw [Finset.sup_le_iff]
      intro q hq
      have hq2 : 2 ≤ q := (hQ q hq).two_le
      simp only [exp, hq2, ↓reduceIte]
      have hpow : q ^ (Nat.log q M + 1) ≤ q * M := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left q (Nat.pow_log_le_self q (by omega))
      exact (Nat.sub_le _ 1).trans (hpow.trans (Nat.mul_le_mul_right M (hqMax_ge q hq)))
    calc (D : ℝ) ≤ ((qMax * M : ℕ) : ℝ) := by exact_mod_cast hD_nat
      _ = (qMax : ℝ) * (M : ℝ) := Nat.cast_mul _ _
      _ ≤ (qMax : ℝ) * (3 * (n : ℝ) ^ (1 / (r : ℝ))) := by gcongr
      _ = 3 * (qMax : ℝ) * (n : ℝ) ^ (1 / (r : ℝ)) := by ring
  have hv_le_n : v ≤ n := by
    have : n + t - 1 ≤ n * t := by
      have h1 : n + t - 1 ≤ n + (t - 1) := by omega
      have h2 : n + (t - 1) ≤ n + n * (t - 1) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hn) n
      have h3 : n + n * (t - 1) = n * t := by
        have hsub := Nat.mul_sub_left_distrib n t 1
        rw [mul_one] at hsub
        have hnt : n ≤ n * t := Nat.le_mul_of_pos_right n ht
        omega
      omega
    exact Nat.div_le_of_le_mul (by rwa [mul_comm])
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
    have he : Real.exp 1 ≤ ((n + 2 : ℕ) : ℝ) := by
      have h3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
      exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hn) hα0.le
  set E : ℝ := C₀ * (n : ℝ) ^ (1 / (r : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ)
  have hlog_v1 : Real.log ((v + 1 : ℕ) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show v + 1 ≤ n + 2 by omega))
  have hlog_t : Real.log (t : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
    have ht_le_n : (t : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      calc (t : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ)) := ht_le
        _ ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hα1.le
        _ = (n : ℝ) := Real.rpow_one _
        _ ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ n + 2 by omega)
    exact Real.log_le_log (by exact_mod_cast (show 0 < t by omega)) ht_le_n
  have hBot_exp : (gBot : ℝ) ≤ Real.exp (E - 2) := by
    have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h1 : (gBot : ℝ) ≤ (t : ℝ) * (((v + 1 : ℕ) : ℝ) * (p : ℝ)) ^ D := by exact_mod_cast hgBot
    have h2 : (t : ℝ) * (((v + 1 : ℕ) : ℝ) * (p : ℝ)) ^ D =
        Real.exp (Real.log (t : ℝ) +
          (D : ℝ) * (Real.log ((v + 1 : ℕ) : ℝ) + Real.log (p : ℝ))) := by
      rw [Real.exp_add, Real.exp_log (by exact_mod_cast (show 0 < t by omega)),
        ← Real.log_mul (by positivity) hp_pos_r.ne',
        mul_comm (D : ℝ), Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]
    refine h1.trans (h2.le.trans (Real.exp_le_exp.2 ?_))
    have hp_log_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hm'_log_nn : 0 ≤ Real.log (m' : ℝ) := Real.log_nonneg (by exact_mod_cast hm'_pos)
    have hlog_vp : Real.log ((v + 1 : ℕ) : ℝ) + Real.log (p : ℝ) ≤
        (Real.log (p : ℝ) + Real.log (m' : ℝ) + 4) * Real.log ((n + 2 : ℕ) : ℝ) := by nlinarith
    have hD_prod : (D : ℝ) * (Real.log ((v + 1 : ℕ) : ℝ) + Real.log (p : ℝ)) ≤
        3 * (qMax : ℝ) * (Real.log (p : ℝ) + Real.log (m' : ℝ) + 4) *
          (n : ℝ) ^ (1 / (r : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ) := by
      calc (D : ℝ) * (Real.log ((v + 1 : ℕ) : ℝ) + Real.log (p : ℝ))
          ≤ (3 * (qMax : ℝ) * (n : ℝ) ^ (1 / (r : ℝ))) *
              ((Real.log (p : ℝ) + Real.log (m' : ℝ) + 4) * Real.log ((n + 2 : ℕ) : ℝ)) :=
            mul_le_mul hD_le hlog_vp (by positivity) (by positivity)
        _ = 3 * (qMax : ℝ) * (Real.log (p : ℝ) + Real.log (m' : ℝ) + 4) *
              (n : ℝ) ^ (1 / (r : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ) := by ring
    have hterm_ge : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ) :=
      one_le_mul_of_one_le_of_one_le hnr_ge1 hlog_ge1
    have hqM_nn : (0 : ℝ) ≤ (qMax : ℝ) * (Real.log (p : ℝ) + Real.log (m' : ℝ) + 4) := by
      positivity
    have hE_def : E = (4 * (qMax : ℝ) * (Real.log (p : ℝ) + Real.log (m' : ℝ) + 4) + 10) *
        ((n : ℝ) ^ (1 / (r : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ)) := by simp only [E, C₀]; ring
    nlinarith
  have hMid_exp : (gMid : ℝ) ≤ Real.exp (E - 2) := by
    have hm'_pos_r : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (show 0 < m' by omega)
    have h1 : (gMid : ℝ) ≤ (((v + 1 : ℕ) : ℝ) * (m' : ℝ)) ^ t := by exact_mod_cast hgMid
    have h2 : (((v + 1 : ℕ) : ℝ) * (m' : ℝ)) ^ t =
        Real.exp ((t : ℝ) * (Real.log ((v + 1 : ℕ) : ℝ) + Real.log (m' : ℝ))) := by
      rw [← Real.log_mul (by positivity) hm'_pos_r.ne',
        mul_comm (t : ℝ), Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]
    refine h1.trans (h2.le.trans (Real.exp_le_exp.2 ?_))
    have hp_log_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hm'_log_nn : 0 ≤ Real.log (m' : ℝ) := Real.log_nonneg (by exact_mod_cast hm'_pos)
    have hlog_vm : Real.log ((v + 1 : ℕ) : ℝ) + Real.log (m' : ℝ) ≤
        (Real.log (p : ℝ) + Real.log (m' : ℝ) + 4) * Real.log ((n + 2 : ℕ) : ℝ) := by nlinarith
    have hqMax_ge1 : (1 : ℝ) ≤ (qMax : ℝ) := by exact_mod_cast (show 1 ≤ qMax by omega)
    have hprod_le : (t : ℝ) * (Real.log ((v + 1 : ℕ) : ℝ) + Real.log (m' : ℝ)) ≤
        (n : ℝ) ^ (1 / (r : ℝ)) *
          ((Real.log (p : ℝ) + Real.log (m' : ℝ) + 4) * Real.log ((n + 2 : ℕ) : ℝ)) :=
      mul_le_mul ht_le hlog_vm (by positivity) (by positivity)
    have hterm_ge : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ) :=
      one_le_mul_of_one_le_of_one_le hnr_ge1 hlog_ge1
    set A := Real.log (p : ℝ) + Real.log (m' : ℝ) + 4
    set T := (n : ℝ) ^ (1 / (r : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ)
    have hA_nn : 0 ≤ A := by positivity
    have hT_ge1 : 1 ≤ T := hterm_ge
    have h1_le_4q : (1 : ℝ) ≤ 4 * (qMax : ℝ) := by linarith
    have hE_def : E = (4 * (qMax : ℝ) * A + 10) * T := by simp only [E, C₀, A, T]; ring
    have hprod_le' : (t : ℝ) * (Real.log ((v + 1 : ℕ) : ℝ) + Real.log (m' : ℝ)) ≤ A * T := by
      linarith [show (n : ℝ) ^ (1 / (r : ℝ)) * (A * Real.log ((n + 2 : ℕ) : ℝ)) = A * T by
        simp only [T]; ring]
    have hA_le : A * T ≤ 4 * (qMax : ℝ) * A * T := by
      have : 1 * (A * T) ≤ (4 * (qMax : ℝ)) * (A * T) :=
        mul_le_mul_of_nonneg_right h1_le_4q (by positivity)
      linarith
    nlinarith
  have h1_exp : (1 : ℝ) ≤ Real.exp (E - 2) := by
    rw [Real.one_le_exp_iff]
    have hterm_ge : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ) :=
      one_le_mul_of_one_le_of_one_le hnr_ge1 hlog_ge1
    have hC0_ge : (10 : ℝ) ≤ C₀ := by
      have : (0 : ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      have : (0 : ℝ) ≤ Real.log (m' : ℝ) := Real.log_nonneg (by exact_mod_cast hm'_pos)
      simp only [C₀]; nlinarith
    have hE_ge : 10 ≤ E := by
      calc (10 : ℝ) = 10 * 1 := by ring
        _ ≤ C₀ * ((n : ℝ) ^ (1 / (r : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ)) :=
          mul_le_mul hC0_ge hterm_ge zero_le_one (by positivity)
        _ = E := by simp only [E]; ring
    linarith
  have h3_le_e2 : (3 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith
    linarith
  calc ((gBot + gMid + 1 : ℕ) : ℝ)
      = (gBot : ℝ) + (gMid : ℝ) + 1 := by push_cast; ring
    _ ≤ Real.exp (E - 2) + Real.exp (E - 2) + Real.exp (E - 2) := by linarith
    _ = 3 * Real.exp (E - 2) := by ring
    _ ≤ Real.exp 2 * Real.exp (E - 2) := mul_le_mul_of_nonneg_right h3_le_e2 (by positivity)
    _ = Real.exp E := by rw [← Real.exp_add]; congr 1; ring

/-- **Theorem 15**: Every symmetric Boolean function on `n ≥ 1` variables has a depth-3 circuit of
the form `MOD_5 ∘ MOD_6 ∘ MOD_5` of size `exp(O(n^{1/3} log n))`, whose output gate is a linear
sum always evaluating to `0` or `1` modulo `5`. -/
theorem theorem15_depth3_cc0_symmetric :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 1 ≤ n) (f : BitString n → Bool),
      BooleanFunction.IsSymmetric f →
      ∃ (gBot gMid : ℕ) (base : Program modSignature n (gBot + gMid))
        (topLine : Line modSignature n (gBot + gMid)),
        ((gBot + gMid + 1 : ℕ) : ℝ) ≤
          Real.exp (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) ∧
        IsThreeLayerMod 5 6 5 (Program.gate base topLine) ∧
        (∀ x : BitString n,
          (BitString.weight (fun i => base.trace modInterpretation x (topLine.wires i)) +
            topLine.op.constOnes) % 5 = (f x).toNat) ∧
        Circuit.Computes ⟨Program.gate base topLine, fun _ : Fin 1 => .gate (Fin.last _)⟩
          modInterpretation (fun x (_ : Fin 1) => f x) := by
  have hQne : ({2, 3} : Finset ℕ).Nonempty := ⟨2, by simp⟩
  have hQ : ∀ q ∈ ({2, 3} : Finset ℕ), q.Prime := by
    intro q hq; simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  have hpQ : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  obtain ⟨C, hC, hmain⟩ := exists_depth3_mod_exp_bound Nat.prime_five {2, 3} hQne hQ hpQ
  have hm' : ∏ q ∈ ({2, 3} : Finset ℕ), q = 6 := by decide
  have hr : (#({2, 3} : Finset ℕ) + 1 : ℕ) = 3 := by decide
  refine ⟨C, hC, fun n hn f hf => ?_⟩
  obtain ⟨gBot, gMid, base, topLine, hsize, h3, hsum⟩ := hmain n hn f hf
  rw [hm'] at h3
  rw [hr] at hsize
  refine ⟨gBot, gMid, base, topLine, by simpa using hsize, h3, hsum, fun x => ?_⟩
  funext i
  fin_cases i
  have hmod5 : topLine.op.modulus = 5 := by simpa [Line.mapWires] using h3.2.1
  simp only [circuit_eval_apply, Program.trace_gateWire, Program.gateFunction,
    Program.eval_gate_last, Line.eval, modInterpretation_apply, hmod5]
  change decide ((BitString.weight (fun a => base.trace modInterpretation x (topLine.wires a)) +
    topLine.op.constOnes) % 5 ≠ 0) = f x
  rw [hsum x]
  cases f x <;> decide

/-- **Corollary 18**: Every `MOD_5 ∘ SYM` circuit of fan-in `k ≤ exp(A * n^{1/3} * log (n + 2))`
(applying a `MOD_5` gate to `k` symmetric Boolean functions `f_1, ..., f_k` on `n` bits) is
simulated by a depth-3 `MOD_5 ∘ MOD_6 ∘ MOD_5` circuit of size `exp(O(n^{1/3} * log (n + 2)))`. -/
theorem corollary18_depth3_cc0_mod6 (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 1 ≤ n) (k : ℕ)
      (_hk : (k : ℝ) ≤ Real.exp (A * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)))
      (c0 : ℕ) (fs : Fin k → BitString n → Bool),
      (∀ j, BooleanFunction.IsSymmetric (fs j)) →
      ∃ (gBot gMid : ℕ) (prog : Program modSignature n (gBot + gMid + 1)),
        ((gBot + gMid + 1 : ℕ) : ℝ) ≤
          Real.exp (C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) ∧
        IsThreeLayerMod 5 6 5 prog ∧
        Circuit.Computes ⟨prog, fun _ : Fin 1 => .gate (Fin.last _)⟩ modInterpretation
          (fun x (_ : Fin 1) => modInterpretation ⟨5, k, c0⟩ (fun j => fs j x)) := by
  classical
  obtain ⟨C15, hC15, h15⟩ := theorem15_depth3_cc0_symmetric
  refine ⟨A + C15 + 3, by linarith, fun n hn k hk c0 fs hfs => ?_⟩
  choose gB gM base topL hsz h3 hsum _ using fun j : Fin k => h15 n hn (fs j) (hfs j)
  let botSize := ∑ j : Fin k, gB j
  let midSize := ∑ j : Fin k, gM j
  let eBotAll : Fin botSize ≃ Σ j : Fin k, Fin (gB j) :=
    (Fintype.equivFinOfCardEq (by simp [botSize])).symm
  let eMidAll : Fin midSize ≃ Σ j : Fin k, Fin (gM j) :=
    (Fintype.equivFinOfCardEq (by simp [midSize])).symm
  -- Extract bottom-layer input wires from `IsThreeLayerMod`.
  have hbot_in : ∀ (j : Fin k) (i : Fin (gB j))
      (a : Fin ((base j).lines ⟨i.val, by omega⟩).op.arity),
      ∃ v : Fin n, ((base j).lines ⟨i.val, by omega⟩).wires a = .input v := by
    intro j i a
    have hsp := (h3 j).2.2 ⟨i.val, by omega⟩
    have hlin : ((base j).gate (topL j)).lines (⟨i.val, by omega⟩ : Fin (gB j + gM j)).castSucc =
        ((base j).lines ⟨i.val, by omega⟩).mapWires Wire.Renaming.castSucc :=
      Program.lines_gate_castSucc (base j) (topL j) ⟨i.val, by omega⟩
    simp only [i.isLt, ↓reduceIte] at hsp
    rw [hlin] at hsp
    obtain ⟨v, hv⟩ := hsp.2.2 a
    change Wire.Renaming.castSucc.apply
        (((base j).lines ⟨i.val, by omega⟩).wires a) = .input v at hv
    cases hw : ((base j).lines ⟨i.val, by omega⟩).wires a with
    | input u => exact ⟨u, rfl⟩
    | gate g' => rw [hw] at hv; cases hv
  have hmid_lt : ∀ (j : Fin k) (i : Fin (gM j))
      (a : Fin ((base j).lines ⟨gB j + i.val, by omega⟩).op.arity),
      match ((base j).lines ⟨gB j + i.val, by omega⟩).wires a with
      | .input _ => True
      | .gate g' => g'.val < gB j := by
    intro j i a
    have hsp := (h3 j).2.2 ⟨gB j + i.val, by omega⟩
    have hnot : ¬ gB j + i.val < gB j := by omega
    have hlin : ((base j).gate (topL j)).lines
          (⟨gB j + i.val, by omega⟩ : Fin (gB j + gM j)).castSucc =
        ((base j).lines ⟨gB j + i.val, by omega⟩).mapWires Wire.Renaming.castSucc :=
      Program.lines_gate_castSucc (base j) (topL j) ⟨gB j + i.val, by omega⟩
    simp only [hnot, ↓reduceIte] at hsp
    rw [hlin] at hsp
    have ha := hsp.2.2 a
    simp only [Line.mapWires, Function.comp_apply] at ha
    cases hw : ((base j).lines ⟨gB j + i.val, by omega⟩).wires a with
    | input _ => trivial
    | gate g' => rw [hw] at ha; exact ha
  -- Build unified bottom layer (depth ≤ 1, modulus 5) and middle layer (depth ≤ 2, modulus 6).
  let botLineAll (idx : Fin botSize) : Line modSignature n 0 :=
    let ⟨j, i⟩ := eBotAll idx
    let l := (base j).lines ⟨i.val, by omega⟩
    ⟨l.op, fun a => .input (Classical.choose (hbot_in j i a))⟩
  let botProgAll : Program modSignature n botSize := mkInputModLayer botLineAll botSize le_rfl
  let mapBotWire (j : Fin k) (i : Fin (gM j))
      (a : Fin ((base j).lines ⟨gB j + i.val, by omega⟩).op.arity) : Wire n botSize :=
    match hw : ((base j).lines ⟨gB j + i.val, by omega⟩).wires a with
    | .input v => .input v
    | .gate g' =>
      have hlt : g'.val < gB j := by have := hmid_lt j i a; rw [hw] at this; exact this
      .gate (eBotAll.symm ⟨j, ⟨g'.val, hlt⟩⟩)
  let midLineAll (idx : Fin midSize) : Line modSignature n botSize :=
    let ⟨j, i⟩ := eMidAll idx
    let l := (base j).lines ⟨gB j + i.val, by omega⟩
    ⟨l.op, fun a => mapBotWire j i a⟩
  let baseAll : Program modSignature n (botSize + midSize) :=
    addModLayer botProgAll midLineAll midSize le_rfl
  -- Map any wire of `base j` into `baseAll`.
  let mapFullWire (j : Fin k) : Wire n (gB j + gM j) → Wire n (botSize + midSize)
    | .input v => .input v
    | .gate g' =>
      if h : g'.val < gB j then
        .gate (Fin.castAdd midSize (eBotAll.symm ⟨j, ⟨g'.val, h⟩⟩))
      else
        .gate (Fin.natAdd botSize (eMidAll.symm ⟨j, ⟨g'.val - gB j, by omega⟩⟩))
  -- Verify `botProgAll` matches every bottom gate of `base j`.
  have hbot_trace : ∀ (x : BitString n) (j : Fin k) (i : Fin (gB j)),
      botProgAll.trace modInterpretation x (.gate (eBotAll.symm ⟨j, i⟩)) =
        (base j).trace modInterpretation x (.gate ⟨i.val, by omega⟩) := by
    intro x j i
    rw [mkInputModLayer_trace]
    simp only [Fin.eta]
    dsimp only [botLineAll]
    rw [Equiv.apply_symm_apply]
    rw [Program.trace_gateWire, Program.gateFunction, ← Program.lines_eval]
    simp only [Line.eval]
    congr 1; funext a
    have hspec := Classical.choose_spec (hbot_in j i a)
    change x (Classical.choose (hbot_in j i a)) =
      Wire.elim x ((base j).eval modInterpretation x) (((base j).lines ⟨i.val, by omega⟩).wires a)
    conv_rhs => rw [hspec]
    rfl
  -- Verify `baseAll` matches every middle gate of `base j`.
  have hmid_trace : ∀ (x : BitString n) (j : Fin k) (i : Fin (gM j)),
      baseAll.trace modInterpretation x (.gate (Fin.natAdd botSize (eMidAll.symm ⟨j, i⟩))) =
        (base j).trace modInterpretation x (.gate ⟨gB j + i.val, by omega⟩) := by
    intro x j i
    rw [addModLayer_trace_new]
    simp only [Fin.eta]
    dsimp only [midLineAll]
    rw [Equiv.apply_symm_apply]
    rw [Program.trace_gateWire, Program.gateFunction, ← Program.lines_eval]
    simp only [Line.eval]
    congr 1; funext a
    change Wire.elim x (botProgAll.eval modInterpretation x) (mapBotWire j i a) =
      Wire.elim x ((base j).eval modInterpretation x)
        (((base j).lines ⟨gB j + i.val, by omega⟩).wires a)
    dsimp only [mapBotWire]
    split
    · rename_i v hv; conv_rhs => rw [hv]
      rfl
    · rename_i g0 hg0
      have hlt0 : g0.val < gB j := by
        have := hmid_lt j i a; rw [hg0] at this; exact this
      conv_rhs => rw [hg0]
      exact hbot_trace x j ⟨g0.val, hlt0⟩
  -- Verify `baseAll` matches every wire of `base j`.
  have hfull_trace : ∀ (x : BitString n) (j : Fin k) (w : Wire n (gB j + gM j)),
      baseAll.trace modInterpretation x (mapFullWire j w) =
        (base j).trace modInterpretation x w := by
    intro x j w
    cases w with
    | input v => rfl
    | gate g' =>
      dsimp only [mapFullWire]
      split_ifs with hlt
      · have hw_cast :
            (Wire.gate (Fin.castAdd midSize (eBotAll.symm ⟨j, ⟨g'.val, hlt⟩⟩)) :
              Wire n (botSize + midSize)) =
            (Wire.gate (eBotAll.symm ⟨j, ⟨g'.val, hlt⟩⟩) : Wire n botSize).castAdd midSize := rfl
        rw [hw_cast, addModLayer_trace_base, hbot_trace]
      · have hge : gB j ≤ g'.val := Nat.le_of_not_lt hlt
        have hg_eq : (⟨gB j + (g'.val - gB j), by omega⟩ : Fin (gB j + gM j)) = g' := by
          ext; dsimp only; omega
        rw [hmid_trace, hg_eq]
  -- Build the single merged top `MOD_5` gate summing all `topL j` wires + `c0`.
  let topLineAll : Line modSignature n (botSize + midSize) :=
    weightedModLine 5 (c0 + ∑ j : Fin k, (topL j).op.constOnes)
      (fun _ : Σ j : Fin k, Fin (topL j).op.arity => 1)
      (fun p => mapFullWire p.1 ((topL p.1).wires p.2))
  let fullProg := Program.gate baseAll topLineAll
  refine ⟨botSize, midSize, fullProg, ?_, ?_, ?_⟩
  · -- Size bound: `botSize + midSize + 1 ≤ exp((A + C15 + 3) * n^{1/3} * log(n + 2))`.
    set F : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
      have he : Real.exp 1 ≤ ((n + 2 : ℕ) : ℝ) := by
        have h3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
        exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h3
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) he
    have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have hF_ge1 : (1 : ℝ) ≤ F := one_le_mul_of_one_le_of_one_le hnr_ge1 hlog_ge1
    have hkF : (k : ℝ) ≤ Real.exp (A * F) := by simpa only [F, ← mul_assoc] using hk
    have hszF : ∀ j : Fin k, ((gB j + gM j + 1 : ℕ) : ℝ) ≤ Real.exp (C15 * F) := fun j => by
      simpa only [F, ← mul_assoc] using hsz j
    have hsum_le : ((botSize + midSize : ℕ) : ℝ) ≤ (k : ℝ) * Real.exp (C15 * F) := by
      have hnat : botSize + midSize ≤ ∑ j : Fin k, (gB j + gM j + 1) := by
        simp only [botSize, midSize, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => by omega
      have h1 : ((botSize + midSize : ℕ) : ℝ) ≤ ∑ j : Fin k, ((gB j + gM j + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      refine h1.trans ?_
      calc ∑ j : Fin k, ((gB j + gM j + 1 : ℕ) : ℝ)
          ≤ ∑ _j : Fin k, Real.exp (C15 * F) := Finset.sum_le_sum fun j _ => hszF j
        _ = (k : ℝ) * Real.exp (C15 * F) := by simp
    have h1_le : (1 : ℝ) ≤ Real.exp ((A + C15) * F) := by
      rw [Real.one_le_exp_iff]; positivity
    have h2_le_e3 : (2 : ℝ) ≤ Real.exp (3 * F) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      exact h1.trans (Real.exp_le_exp.2 (by linarith))
    calc ((botSize + midSize + 1 : ℕ) : ℝ)
        = ((botSize + midSize : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ (k : ℝ) * Real.exp (C15 * F) + Real.exp ((A + C15) * F) := add_le_add hsum_le h1_le
      _ ≤ Real.exp (A * F) * Real.exp (C15 * F) + Real.exp ((A + C15) * F) := by gcongr
      _ = 2 * Real.exp ((A + C15) * F) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (3 * F) * Real.exp ((A + C15) * F) := by gcongr
      _ = Real.exp ((A + C15 + 3) * F) := by rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp ((A + C15 + 3) * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) := by
          simp only [F, mul_assoc]
  · exact isThreeLayerMod_of_layers botLineAll midLineAll topLineAll
      (fun idx => by
        dsimp only [botLineAll]
        obtain ⟨jj, ii⟩ := eBotAll idx
        have hsp := (h3 jj).2.2 ⟨ii.val, by omega⟩
        simp only [ii.isLt, ↓reduceIte, Program.lines_gate_castSucc, Line.mapWires] at hsp
        exact hsp.1)
      (fun idx => by
        dsimp only [midLineAll]
        obtain ⟨jj, ii⟩ := eMidAll idx
        have hsp := (h3 jj).2.2 ⟨gB jj + ii.val, by omega⟩
        have hnot' : ¬ gB jj + ii.val < gB jj := by omega
        simp only [hnot', ↓reduceIte, Program.lines_gate_castSucc, Line.mapWires] at hsp
        exact hsp.1)
      (by simp [topLineAll])
  · -- Verify circuit computes `MOD_5(fs 0 x, ..., fs (k-1) x; c0)`.
    intro x
    funext i
    fin_cases i
    simp only [circuit_eval_apply, fullProg, Program.trace_gateWire,
      Program.gateFunction, Program.eval_gate_last, Line.eval, modInterpretation_apply]
    change decide ((BitString.weight (fun pos =>
        baseAll.trace modInterpretation x (topLineAll.wires pos)) +
        (c0 + ∑ j : Fin k, (topL j).op.constOnes)) % 5 ≠ 0) =
      decide ((BitString.weight (fun j => fs j x) + c0) % 5 ≠ 0)
    congr 1
    have hwt_eq : BitString.weight (fun pos =>
          baseAll.trace modInterpretation x (topLineAll.wires pos)) =
        ∑ j : Fin k, BitString.weight (fun a =>
          (base j).trace modInterpretation x ((topL j).wires a)) := by
      rw [weightedModLine_weight, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [BitString.weight_eq_sum_toNat]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [one_mul, hfull_trace]
    rw [hwt_eq]
    have hmod_eq : ((∑ j : Fin k, BitString.weight (fun a =>
            (base j).trace modInterpretation x ((topL j).wires a))) +
          (c0 + ∑ j : Fin k, (topL j).op.constOnes)) % 5 =
        (BitString.weight (fun j => fs j x) + c0) % 5 := by
      have hrearr : (∑ j : Fin k, BitString.weight (fun a =>
            (base j).trace modInterpretation x ((topL j).wires a))) +
          (c0 + ∑ j : Fin k, (topL j).op.constOnes) =
        (∑ j : Fin k, (BitString.weight (fun a =>
            (base j).trace modInterpretation x ((topL j).wires a)) +
            (topL j).op.constOnes)) + c0 := by
        rw [Finset.sum_add_distrib]; ring
      rw [hrearr, Nat.add_mod, Finset.sum_nat_mod]
      have hterm : ∑ j : Fin k, (BitString.weight (fun a =>
            (base j).trace modInterpretation x ((topL j).wires a)) + (topL j).op.constOnes) % 5 =
          BitString.weight (fun j => fs j x) := by
        rw [BitString.weight_eq_sum_toNat]
        exact Finset.sum_congr rfl fun j _ => hsum j x
      rw [hterm, ← Nat.add_mod]
    rw [hmod_eq]

end Papers.lipics_itcs_2022_38
