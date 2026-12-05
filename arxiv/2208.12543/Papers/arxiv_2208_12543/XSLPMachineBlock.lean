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

public import Papers.arxiv_2208_12543.XSLPMachineUTree
public import Papers.arxiv_2208_12543.XSLPMachineSimCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Space Bounds, Regular Target Tree Family, and `SCfg` Helpers

This module provides core reusable infrastructure shared by Lemma 9 (`lem:regularization`) and
Lemma `lem:regular-reduction` in Section 4.1 of `arXiv:2208.12543`:

1. **`ComputableNat.exists_inSpace_computable`, `ComputableNat.computableInPL`,
   `ComputableNat.comp_logSpace_inSpace`, `computableInSpace_two_pow`**: every computable
   `f : ℕ → ℕ` admits a computable halting-time/space bound `F` with
   `ComputableInSpace f encNat encNat F`.
2. **`regTree` & `computableInPL_regTree`**: the degree-`≥ 2` universal tree family
   `regTree f d (n, k) := universalTree2 (2 ^ (f k + d * (Nat.log2 n + 1))) (f k + 4)` has exact
   depth `f k + 4` and is `ComputableInPL` on `(1^n, k)`.
3. **`scfgSpace` & `computableInSpace_scfgSpace`**: exact head-excursion measure on
   `Universal.SCfg` matching `AROSM.cfgSpace` under `AROSimInv`.
4. **`computableInPL_of_stream_pl`**: high-level streaming `ComputableInPL` compiler accepting
   register step functions with space `F_step (κ a) + c_step * (|encR r| + log₂ |encIn a| + 1)`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Turing.MultiTapeTM.ComputableInSpace

/-! ### Auxiliary space-complexity combinators -/

private theorem bitsGetElem?_inSpace :
    ComputableInSpace (fun p : List Bool × ℕ => p.1[p.2]?)
      (encPair encBits encNat) (encOption encBool)
      (fun p => (encPair encBits encNat p).length) := by
  obtain ⟨t, c, htm⟩ := computableInLogSpace_bitsGetElem?
  refine ⟨t, max c 2, htm.mono (fun _ => le_rfl) fun p => ?_, fun p => ?_⟩
  · have hlog := Nat.log2_le_self (encPair encBits encNat p).length
    have hmc : c ≤ max c 2 := le_max_left _ _
    nlinarith
  · have hlen : (encOption encBool p.1[p.2]?).length ≤ 2 := by
      cases p.1[p.2]? <;> simp
    have hmc : 2 ≤ max c 2 := le_max_right _ _
    nlinarith

private theorem nat_bits_two_pow (m : ℕ) :
    Nat.bits (2 ^ m) = List.replicate m false ++ [true] := by
  induction m with
  | zero => simp [Nat.bits]
  | succ m ih =>
    have hne : 2 ^ m ≠ 0 := (Nat.two_pow_pos m).ne'
    have h2 : 2 ^ (m + 1) = Nat.bit false (2 ^ m) := by
      rw [pow_succ, Nat.bit_false]; ring
    rw [h2, Nat.bits_append_bit (2 ^ m) false (fun h => absurd h hne), ih]
    simp [List.replicate_succ]

private theorem two_pow_inSpace_nat :
    ComputableInSpace (fun m : ℕ => 2 ^ m) encNat encNat (fun m => m) := by
  let encR := encPair encNat encBits
  let encP := encPair encR encNat
  let init : ℕ → ℕ × List Bool := fun m => (m, [])
  let step : (ℕ × List Bool) × ℕ → Option (ℕ × List Bool) := fun p =>
    if p.1.1 = 0 then none else some (p.1.1 - 1, false :: p.1.2)
  have hinit : ComputableInSpace init encNat encR (fun m => (encNat m).length) :=
    budget_prod (budget_id (.refl _)) (budget_const [])
  have hstep : ComputableInSpace step encP (encOption encR) fun p => (encP p).length := by
    have hr := fst encR encNat
    have hc := fst' hr
    have hl := snd' hr
    have hnext := budget_optionSome (budget_prod (budget_natPred hc)
      (budget_bitsAppend (budget_const [false]) hl))
    exact (budget_ite (budget_natIsZero hc) (budget_const none) hnext).of_enc_eq fun p => by
      dsimp only [step]
      by_cases h : p.1.1 = 0 <;> simp [h, encR]
  let Inv (m j : ℕ) (r : ℕ × List Bool) : Prop :=
    r.1 ≤ m ∧ j = r.1 ∧ r.2 = List.replicate (m - r.1) false
  let Bound (m : ℕ) : ℕ := 8 * m + 10
  have hlen_nat : ∀ x : ℕ, (encNat x).length ≤ x := fun x => by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
  have hloop := ComputableInSpace.loopWith_of_invariant
    (f := fun m => (0, List.replicate m false)) Inv hinit hstep
    (fun m => ⟨m, le_rfl, rfl, by simp [init]⟩)
    (fun m j r r' ⟨h1, h2, h3⟩ hst => by
      dsimp only [step] at hst
      by_cases h0 : r.1 = 0
      · simp [h0] at hst
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hst
        subst hst
        refine ⟨r.1 - 1, by omega, by omega, rfl, ?_⟩
        dsimp only
        rw [h3, show m - (r.1 - 1) = (m - r.1) + 1 by omega, List.replicate_succ])
    (fun m j r ⟨h1, _, h3⟩ hst => by
      dsimp only [step] at hst
      by_cases h0 : r.1 = 0
      · ext
        · exact h0
        · simp [h0, h3]
      · simp [h0] at hst)
    (B := Bound)
    (fun m j r ⟨h1, _, h3⟩ => by
      dsimp only [encP, encR, Bound]
      simp only [length_encPair, encBits_apply]
      have hlen_c : (encNat r.1).length ≤ m := (hlen_nat r.1).trans h1
      have hlen_m : (encNat m).length ≤ m := hlen_nat m
      have hlen_l : r.2.length ≤ m := by rw [h3, List.length_replicate]; omega
      omega)
  have hrep : ComputableInSpace (fun m : ℕ => List.replicate m false) encNat encBits (fun m => m) :=
    (snd' hloop).weaken (.of_le_linear 11 11 fun m => by
      have h1 := hlen_nat m
      have h2 := Nat.log2_le_self (encNat m).length
      dsimp only [Bound]; omega)
  exact (budget_bitsAppend hrep (budget_const [true])).of_enc_eq fun m => by
    rw [encNat_apply, encBits_apply, nat_bits_two_pow]

private theorem encNat_succ_len_le_blk (n : ℕ) : (encNat (n + 1)).length ≤ Nat.log2 n + 2 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (Nat.log2 n + 1) + 1 ≤ 2 ^ (Nat.log2 n + 2) := by
    rw [show Nat.log2 n + 2 = (Nat.log2 n + 1) + 1 by omega, pow_succ]
    have := Nat.two_pow_pos (Nat.log2 n + 1); omega
  omega

public section

/-- If `m : α → ℕ` is computable in space `B` with `m a ≤ B a`, then `2 ^ (m a)` (in binary) is
computable in space `O(B a + Nat.log2 (encIn a).length + 1)`. -/
theorem computableInSpace_two_pow {α : Type} {encIn : α ↪ List Bool} {B : α → ℕ}
    {m : α → ℕ} (hm : ComputableInSpace m encIn encNat B) (hB : ∀ a, m a ≤ B a) :
    ComputableInSpace (fun a => 2 ^ m a) encIn encNat
      (fun a => B a + Nat.log2 (encIn a).length) := by
  obtain ⟨t1, c1, htm1, _⟩ := hm
  obtain ⟨t2, c2, htm2, _⟩ := two_pow_inSpace_nat
  obtain ⟨cc, hcomp⟩ := htm1.comp_space htm2
  refine ⟨_, cc * (c1 + c2 + 4) + 2, hcomp.mono (fun _ => le_rfl) fun a => ?_, fun a => ?_⟩
  · have hlen_m : (encNat (m a)).length ≤ B a := by
      have h1 : (encNat (m a)).length ≤ m a := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
      exact h1.trans (hB a)
    have hlog_in : (encNat ((encIn a).length + 1)).length ≤ Nat.log2 (encIn a).length + 2 :=
      encNat_succ_len_le_blk (encIn a).length
    have hlog_mid : (encNat ((encNat (m a)).length + 1)).length ≤ B a + 1 := by
      have h1 : (encNat ((encNat (m a)).length + 1)).length ≤ (encNat (m a)).length + 1 := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
      omega
    have hma := hB a
    set X := B a + Nat.log2 (encIn a).length + 1
    have hX : 1 ≤ X := by omega
    have h1 : c1 * (B a + 1) ≤ c1 * X := Nat.mul_le_mul_left c1 (by omega)
    have h2 : c2 * (m a + 1) ≤ c2 * X := Nat.mul_le_mul_left c2 (by omega)
    have hsum : c1 * (B a + 1) + c2 * (m a + 1) +
        (encNat ((encIn a).length + 1)).length + (encNat ((encNat (m a)).length + 1)).length + 1 ≤
        (c1 + c2 + 4) * X := by
      have : (c1 + c2 + 4) * X = c1 * X + c2 * X + 4 * X := by ring
      omega
    calc cc * (c1 * (B a + 1) + c2 * (m a + 1) +
            (encNat ((encIn a).length + 1)).length +
            (encNat ((encNat (m a)).length + 1)).length + 1)
        ≤ cc * ((c1 + c2 + 4) * X) := Nat.mul_le_mul_left cc hsum
      _ = (cc * (c1 + c2 + 4)) * X := by ring
      _ ≤ (cc * (c1 + c2 + 4) + 2) * X := Nat.mul_le_mul_right X (by omega)
  · have hlen : (encNat (2 ^ m a)).length = m a + 1 := by
      rw [encNat_apply, nat_bits_two_pow]; simp
    have hma := hB a
    set X := B a + Nat.log2 (encIn a).length + 1
    have hX : 1 ≤ X := by omega
    have hle : m a + 1 ≤ 2 * X := by omega
    exact hlen.le.trans (hle.trans (Nat.mul_le_mul_right X (by omega)))

/-! ### Part 1: Computable space bounds for arbitrary `ComputableNat` functions -/

/-- Every computable function `f : ℕ → ℕ` admits a **computable** space bound `F : ℕ → ℕ` with
`ComputableInSpace f encNat encNat F`. Proved by simulating a TM for `f` via `Universal.step`
inside `ComputableInSpace.loopWith_of_invariant` to compute its exact halting step count `u n`,
which bounds both visited cells (`≤ k * (u n + 1)`) and output length (`≤ u n`). -/
theorem ComputableNat.exists_inSpace_computable {f : ℕ → ℕ} (hf : ComputableNat f) :
    ∃ F : ℕ → ℕ, ComputableNat F ∧ ComputableInSpace f encNat encNat F := by
  obtain ⟨t, s, k, Q, hfin, tm, htm⟩ := hf
  let : Fintype Q := Fintype.ofFinite Q
  let eQ : Q ↪ ℕ := canonicalStateEmb Q
  let d : Desc := Universal.desc eQ eBit tm
  choose u hu_le hu using fun n => exists_haltsAt_of_runsInTime (htm n).2.1
  let encR := encPair eCfg encNat
  let encP := encPair encR encNat
  let init : ℕ → SCfg × ℕ := fun _ => (Universal.init d, 0)
  let step : (SCfg × ℕ) × ℕ → Option (SCfg × ℕ) := fun p =>
    if p.1.1.state.isSome then
      some ((Universal.step d ((encNat p.2).map eBit) p.1.1).1, p.1.2 + 1)
    else none
  have hinit : ComputableInSpace init encNat encR (fun _ => 0) :=
    budget_const (Universal.init d, 0)
  have hstep : ComputableInSpace step encP (encOption encR) fun p => (encP p).length := by
    have hr := fst encR encNat
    have hs := fst' hr
    have hcnt := snd' hr
    have hn := snd encR encNat
    have hbits : ComputableInSpace (fun p : (SCfg × ℕ) × ℕ => encNat p.2) encP encBits
        fun p => (encP p).length := hn.of_enc_eq fun _ => rfl
    have hpos := budget_natPred (eCfg_inputPos_budget hs)
    have hbit := budget_comp_linear bitsGetElem?_inSpace (budget_prod hbits hpos)
    obtain ⟨-, hnext, -, -, -⟩ := VirtualWord.Native.components_inSpace d
    have hs' := budget_comp_linear hnext (budget_prod hs hbit)
    have hisSome := budget_optionIsSome (eCfg_state_budget hs)
    refine (budget_ite hisSome
      (budget_optionSome (budget_prod hs' (budget_natSucc hcnt)))
      (budget_const none)).of_enc_eq fun ⟨⟨cfg, cnt⟩, n⟩ => ?_
    have hsym : VirtualWord.Native.input cfg ((encNat n)[cfg.inputPos - 1]?) =
        inputSymbol ((encNat n).map eBit) cfg.inputPos := by
      simpa [VirtualWord.Native.machine, QueryMachine.read, List.head?_drop] using
        VirtualWord.Native.input_read d (encNat n) cfg
    dsimp only [step, VirtualWord.Native.machine]
    rw [hsym, ← step_eq_stepWith]
  have hrun_state (n j : ℕ) :
      (Universal.run d ((encNat n).map eBit) j).state =
        (tm.runFrom (tm.initCfg (encNat n)) j).state.map eQ := by
    have h := congrArg Cfg.state (toCfg_iterate eQ eBit tm (encNat n) j).1
    simpa [SCfg.toCfg, Cfg.map, Universal.run] using h.symm
  let Inv (n m : ℕ) (r : SCfg × ℕ) : Prop :=
    r.2 ≤ u n ∧ m = u n - r.2 ∧ r.1 = Universal.run d ((encNat n).map eBit) r.2
  let Bound (n : ℕ) : ℕ :=
    2 * (2 * (2 * descLen d + 3 + 2 * (encNat ((encNat n).length + 1)).length + 1 +
      3 * (2 * descLen d + 5) * 2 * s n + d.tapes) + 1 + u n) + 1 + (encNat n).length
  have hloop := ComputableInSpace.loopWith_of_invariant
    (f := fun n => (Universal.run d ((encNat n).map eBit) (u n), u n)) Inv hinit hstep
    (fun n => ⟨u n, Nat.zero_le _, by simp [init], by simp [init, Universal.run]⟩)
    (fun n m r r' ⟨h1, h2, h3⟩ hst => by
      dsimp only [step] at hst
      by_cases hs : r.1.state.isSome
      · simp only [hs, ↓reduceIte, Option.some.injEq] at hst
        subst hst
        have hlt : r.2 < u n := by
          by_contra hge
          have heq : r.2 = u n := by omega
          rw [h3, heq, hrun_state, (hu n).1] at hs
          simp at hs
        refine ⟨u n - (r.2 + 1), by omega, by omega, rfl, ?_⟩
        dsimp only
        rw [h3, Universal.run_succ]
      · simp [hs] at hst)
    (fun n m r ⟨h1, _, h3⟩ hst => by
      dsimp only [step] at hst
      by_cases hs : r.1.state.isSome
      · simp [hs] at hst
      · have heq : r.2 = u n := by
          by_contra hne
          have hlt : r.2 < u n := by omega
          have hns : (tm.runFrom (tm.initCfg (encNat n)) r.2).state ≠ none := (hu n).2 r.2 hlt
          rw [h3, hrun_state] at hs
          exact hns (by cases hst' : (tm.runFrom (tm.initCfg (encNat n)) r.2).state <;> simp_all)
        ext
        · exact h3.trans (by rw [heq])
        · exact heq)
    (B := Bound)
    (fun n m r ⟨h1, _, h3⟩ => by
      dsimp only [encP, encR, Bound]
      simp only [length_encPair]
      have hsim_le : simSpace d ((encNat n).map eBit) r.2 ≤ s n := by
        rw [simSpace_desc]
        exact (htm n).2.2 ⟨MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg (encNat n)) r.2,
          rfl⟩
      have hcfg_le : (eCfg r.1).length ≤
          2 * descLen d + 3 + 2 * (encNat ((encNat n).length + 1)).length + 1 +
            3 * (2 * descLen d + 5) * 2 * s n + d.tapes := by
        rw [h3]
        have hsp := length_eCfg_le_space (d := d) (x := (encNat n).map eBit) r.2
        simp only [List.length_map] at hsp
        have hmul := Nat.mul_le_mul_left (3 * (2 * descLen d + 5) * 2) hsim_le
        omega
      have hcnt_le : (encNat r.2).length ≤ u n := by
        have h2 : (encNat r.2).length ≤ r.2 := by
          rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
        omega
      omega)
  have hu_comp : ComputableNat u := ComputableNat.of_inSpace (snd' hloop)
  let F : ℕ → ℕ := fun n => k * (u n + 1) + u n
  have hF_comp : ComputableNat F :=
    ((ComputableNat.const k).mul (hu_comp.add (ComputableNat.const 1))).add hu_comp
  refine ⟨F, hF_comp, u, 1, ⟨k, Q, hfin, tm, fun n => ?_⟩, fun n => ?_⟩
  · rw [MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath]
    let p := MultiTapeNTM.ComputationPath.ofDeterministic tm (encNat n) (u n)
    refine ⟨p.toRunPath, rfl, (hu n).1, output_haltsAt (htm n).1 (hu n), le_rfl, ?_⟩
    have hsp_le : MultiTapeNTM.RunPath.space p.toRunPath ≤ k * (u n + 1) := by
      unfold MultiTapeNTM.RunPath.space
      calc (∑ i : Fin k, MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i)
          ≤ ∑ _i : Fin k, (u n + 1) := Finset.sum_le_sum fun i _ => by
            change (Finset.univ.image fun j : Fin (u n + 1) =>
              (p.toRunPath j).workTapePos i).card ≤ u n + 1
            exact Finset.card_image_le.trans (by simp)
        _ = k * (u n + 1) := by simp
    dsimp only [F]; omega
  · have hout : (encNat (f n)).length ≤ u n := by
      rw [← output_haltsAt (htm n).1 (hu n)]
      simpa [MultiTapeNTM.initCfg] using
        tm.length_output_runFrom_le (tm.initCfg (encNat n)) (u n)
    dsimp only [F]; omega

/-- Every `ComputableNat` function is `ComputableInPL` with identity parameter. -/
theorem ComputableNat.computableInPL {f : ℕ → ℕ} (hf : ComputableNat f) :
    ComputableInPL f encNat encNat _root_.id := by
  obtain ⟨F, hF, hsp⟩ := hf.exists_inSpace_computable
  exact ComputableInPL.of_inSpace (c := 0) hF (hsp.mono_le fun n => by simp)

/-- Composing a `ComputableNat` function `f` with a `ComputableInLogSpace` parameter `κ` yields a
`ComputableInSpace` function with computable parameter-only budget plus `log₂ |enc a|`. -/
theorem ComputableNat.comp_logSpace_inSpace {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ}
    {f : ℕ → ℕ} (hf : ComputableNat f) (hκ : ComputableInLogSpace κ enc encNat) :
    ∃ F : ℕ → ℕ, ComputableNat F ∧
      ComputableInSpace (fun a => f (κ a)) enc encNat
        (fun a => F (κ a) + (Nat.log2 (enc a).length + 1)) := by
  obtain ⟨F, hF, hsp⟩ := hf.exists_inSpace_computable
  exact ⟨F, hF, (hsp.comp_logSpace hκ).mono_le fun a => by omega⟩

/-- Composing a `ComputableNat` function `f` with a `ComputableInLogSpace` parameter `κ` is
`ComputableInPL`. -/
theorem ComputableNat.comp_logSpace_pl {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ}
    {f : ℕ → ℕ} (hf : ComputableNat f) (hκ : ComputableInLogSpace κ enc encNat) :
    ComputableInPL (fun a => f (κ a)) enc encNat κ := by
  obtain ⟨F, hF, hsp⟩ := hf.comp_logSpace_inSpace hκ
  exact ComputableInPL.of_inSpace (c := 1) hF (hsp.mono_le fun a => by omega)

/-! ### Part 2: Regular target tree family `regTree` and `ComputableInPL` certificate -/

/-- Canonical target universal-tree family for Lemma 9 (`lem:regularization`):
`regTree f d (n, k) = universalTree2 (2 ^ (f k + d * (Nat.log2 n + 1))) (f k + 4)`. -/
@[expose] def regTree (f : ℕ → ℕ) (d : ℕ) (p : ℕ × ℕ) : OrderedTree :=
  universalTree2 (2 ^ (f p.2 + d * (Nat.log2 p.1 + 1))) (f p.2 + 4)

theorem regTree_depth (f : ℕ → ℕ) (d : ℕ) (n k : ℕ) :
    (regTree f d (n, k)).depth = f k + 4 :=
  universalTree2_depth (Nat.one_le_two_pow) (by omega)

theorem computableInPL_regTree {f : ℕ → ℕ} (hf : ComputableNat f) (d : ℕ) :
    ComputableInPL (regTree f d) (encPair encUnary encNat) encOrderedTree Prod.snd := by
  let encP := encPair encUnary encNat
  have hlog_n : ComputableInLogSpace (fun p : ℕ × ℕ => Nat.log2 p.1) encP encNat := by
    have hbin : ComputableInLogSpace (fun p : ℕ × ℕ => p.1) encP encNat :=
      ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.fst encUnary encNat)
    have hsz : ComputableInLogSpace (fun p : ℕ × ℕ => Nat.size p.1) encP encUnary :=
      (ComputableInLogSpace.bitsLength.comp
        (hbin.congr (encMid := encBits) fun _ => rfl)).congr_fun fun p => by
          change Nat.size p.1 = p.1.bits.length
          exact (Nat.size_eq_bits_len p.1).symm
    refine (ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unarySub hsz (ComputableInLogSpace.const 1))).congr_fun fun p => ?_
    by_cases h0 : p.1 = 0
    · simp [h0]
    · have hpos : 0 < p.1 := Nat.pos_of_ne_zero h0
      have h1 : 1 ≤ Nat.size p.1 := Nat.size_pos.2 hpos
      have h2 : Nat.size p.1 ≤ Nat.log2 p.1 + 1 := Nat.size_le.2 Nat.lt_log2_self
      have h3 : Nat.log2 p.1 < Nat.size p.1 := (Nat.log2_lt h0).2 (Nat.lt_size_self p.1)
      omega
  obtain ⟨Ff, hFf, hfk_sp⟩ :=
    hf.comp_logSpace_inSpace (ComputableInLogSpace.snd encUnary encNat)
  have hZ_log : ComputableInSpace (fun p : ℕ × ℕ => d * (Nat.log2 p.1 + 1)) encP encNat
      (fun p => (d + 1) * (Nat.log2 (encP p).length + 1)) := by
    obtain ⟨t, c, htm⟩ := hlog_n
    have hlog_le : ∀ p : ℕ × ℕ, Nat.log2 p.1 ≤ Nat.log2 (encP p).length := fun p => by
      have hlen : p.1 ≤ (encP p).length := by
        simp only [encP, length_encPair, encUnary_apply, List.length_replicate]; omega
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right hlen
    have hln_sp : ComputableInSpace (fun p : ℕ × ℕ => Nat.log2 p.1) encP encNat
        (fun p => Nat.log2 (encP p).length + 1) := by
      refine ⟨t, max c 1, htm.mono (fun _ => le_rfl) fun p =>
        (Nat.mul_le_mul_right _ (le_max_left _ _)).trans
          (Nat.mul_le_mul_left _ (by dsimp only; omega)), fun p => ?_⟩
      have h1 : (encNat (Nat.log2 p.1)).length ≤ Nat.log2 p.1 := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
      have h2 := hlog_le p
      have h3 : 1 ≤ max c 1 := le_max_right _ _
      nlinarith
    have h1 := budget_natAdd hln_sp (budget_const 1)
    exact (budget_natMul (budget_const d) h1).mono_le fun p => by
      have : 1 ≤ Nat.log2 (encP p).length + 1 := Nat.succ_pos _
      nlinarith
  let BZ (p : ℕ × ℕ) : ℕ := (Ff p.2 + f p.2) + (d + 1) * (Nat.log2 (encP p).length + 1)
  have hBZ_F : ComputableNat (fun k => Ff k + f k) := hFf.add hf
  have hZ_sp : ComputableInSpace (fun p : ℕ × ℕ => f p.2 + d * (Nat.log2 p.1 + 1)) encP encNat BZ :=
    budget_natAdd
      (hfk_sp.mono_le fun p => by
        dsimp only [BZ, encP]
        have h1 : Nat.log2 (encPair encUnary encNat p).length + 1 ≤
            (d + 1) * (Nat.log2 (encPair encUnary encNat p).length + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
        omega)
      (hZ_log.mono_le fun p => by dsimp only [BZ]; omega)
  have hZ_le_BZ : ∀ p : ℕ × ℕ, f p.2 + d * (Nat.log2 p.1 + 1) ≤ BZ p := fun p => by
    have hlen : p.1 ≤ (encP p).length := by
      simp only [encP, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hlog : Nat.log2 p.1 ≤ Nat.log2 (encP p).length := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hlen
    dsimp only [BZ]
    have hmul : d * (Nat.log2 p.1 + 1) ≤ (d + 1) * (Nat.log2 (encP p).length + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hpow_sp : ComputableInSpace (fun p : ℕ × ℕ => 2 ^ (f p.2 + d * (Nat.log2 p.1 + 1)))
      encP encNat (fun p => (Ff p.2 + f p.2) + (d + 2) * (Nat.log2 (encP p).length + 1)) :=
    (computableInSpace_two_pow hZ_sp hZ_le_BZ).mono_le fun p => by
      dsimp only [BZ]
      have : (d + 2) * (Nat.log2 (encP p).length + 1) =
          (d + 1) * (Nat.log2 (encP p).length + 1) + (Nat.log2 (encP p).length + 1) := by ring
      omega
  obtain ⟨tg, cg, htg, _⟩ := budget_const (encIn := encPair encNat encP) (encB := encBits)
    (Bs := fun _ => 0) [true]
  have hpow_unary : ComputableInPL
      (fun p : ℕ × ℕ => 2 ^ (f p.2 + d * (Nat.log2 p.1 + 1))) encP encUnary Prod.snd := by
    refine (ComputableInPL.emitRange (κ := Prod.snd) hBZ_F hpow_sp
      (htg.mono (fun _ => le_rfl) fun q =>
        Nat.mul_le_mul_left cg (by dsimp only; omega))).congr fun p => ?_
    change List.replicate (2 ^ (f p.2 + d * (Nat.log2 p.1 + 1))) true =
      ((List.range (2 ^ (f p.2 + d * (Nat.log2 p.1 + 1)))).map fun _ => [true]).flatten
    generalize 2 ^ (f p.2 + d * (Nat.log2 p.1 + 1)) = m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton, ← ih, List.replicate_succ']
  have hK_pl : ComputableInPL (fun p : ℕ × ℕ => f p.2 + 4) encP encNat Prod.snd := by
    refine ComputableInPL.of_inSpace (c := 1) hFf ?_
    exact budget_natAdd (hfk_sp.mono_le fun p => by dsimp only [encP]; omega) (budget_const 4)
  have hpair_pl : ComputableInPL
      (fun p : ℕ × ℕ => (2 ^ (f p.2 + d * (Nat.log2 p.1 + 1)), f p.2 + 4))
      encP (encPair encUnary encNat) Prod.snd :=
    hpow_unary.pair hK_pl
  exact (computableInPL_universalTree2.comp hpair_pl (hf.add (ComputableNat.const 4))
    (fun _ => le_rfl)).congr_fun fun _ => rfl

/-! ### Part 3: Exact `scfgSpace` on `Universal.SCfg` -/

/-- Exact magnitude `|t.head|` extracted from the unary signed head encoding `encIntUnary`. -/
@[expose] def tapeHeadAbs (t : Tape) : ℕ :=
  let hb := encIntUnary t.head
  if hb.headD false then hb.length else hb.length - 1

theorem tapeHeadAbs_eq (t : Tape) : tapeHeadAbs t = t.head.natAbs := by
  unfold tapeHeadAbs
  cases h : t.head with
  | ofNat m =>
    have henc : encIntUnary (Int.ofNat m) = false :: List.replicate m true := rfl
    rw [henc]; simp
  | negSucc m =>
    have henc : encIntUnary (Int.negSucc m) = true :: List.replicate m true := rfl
    rw [henc]; simp

/-- Working-tape head excursion of a stackless configuration `s : SCfg`, matching
`AROSM.cfgSpace` under `AROSimInv`. -/
@[expose] def scfgSpace (s : SCfg) : ℕ :=
  (s.workTapes.map tapeHeadAbs).foldl max 0

private theorem foldl_max_le_iff (l : List ℕ) (acc S : ℕ) :
    l.foldl max acc ≤ S ↔ acc ≤ S ∧ ∀ x ∈ l, x ≤ S := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

theorem scfgSpace_le_iff {s : SCfg} {S : ℕ} :
    scfgSpace s ≤ S ↔ ∀ t ∈ s.workTapes, t.head.natAbs ≤ S := by
  unfold scfgSpace
  rw [foldl_max_le_iff]
  simp only [Nat.zero_le, true_and, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, tapeHeadAbs_eq]

theorem scfgSpace_eq_of_toCfg {k : ℕ} {State : Type} (M : AROSM k State)
    (eS : State ↪ ℕ) {input : List Bool} {s : SCfg} {c : M.Config input}
    (hlen : s.workTapes.length = k)
    (hto : s.toCfg k (input.map eBit) (c.output.map eBit) = c.map eS eBit) :
    scfgSpace s = AROSM.cfgSpace c := by
  refine le_antisymm ?_ ?_
  · rw [scfgSpace_le_iff]
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have hi' : i < k := by rwa [hlen] at hi
    have hhd : s.workTapes[i].head = c.workTapePos ⟨i, hi'⟩ := by
      have h1 := congrArg (fun x => x.workTapePos ⟨i, hi'⟩) hto
      simp only [SCfg.toCfg, Cfg.map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some] at h1
      exact h1
    rw [hhd]
    exact AROSM.cfgSpace_le_iff.mp le_rfl ⟨i, hi'⟩
  · rw [AROSM.cfgSpace_le_iff]
    intro ⟨i, hi⟩
    have hi' : i < s.workTapes.length := by rw [hlen]; exact hi
    have hhd : s.workTapes[i].head = c.workTapePos ⟨i, hi⟩ := by
      have h1 := congrArg (fun x => x.workTapePos ⟨i, hi⟩) hto
      simp only [SCfg.toCfg, Cfg.map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi', Option.getD_some] at h1
      exact h1
    rw [← hhd]
    exact scfgSpace_le_iff.mp le_rfl _ (List.getElem_mem hi')

theorem AROSimInv.scfgSpace_eq {k : ℕ} {State : Type} [Fintype State] (M : AROSM k State)
    (eS : State ↪ ℕ) {input : List Bool} {S : ℕ} {s : SCfg} {c : M.Config input}
    (hinv : AROSimInv M eS input S s c) :
    scfgSpace s = AROSM.cfgSpace c :=
  scfgSpace_eq_of_toCfg M eS hinv.wellShaped.length_workTapes hinv.toCfg_eq

theorem computableInSpace_tapeHeadAbs :
    ComputableInSpace tapeHeadAbs eTape encNat (fun t => (eTape t).length) := by
  have ht := budget_id (enc := eTape) (.refl _)
  have hhb : ComputableInSpace (fun t : Tape => encIntUnary t.head) eTape encBits
      (fun t => (eTape t).length) := (eTape_head_budget ht).of_enc_eq fun _ => rfl
  have hneg : ComputableInSpace (fun t : Tape => (encIntUnary t.head).headD false) eTape encBool
      (fun t => (eTape t).length) :=
    budget_comp_linear (of_inO (.of_linear (ListEncoding.headD false))) hhb
  have hlen : ComputableInSpace (fun t : Tape => (encIntUnary t.head).length) eTape encNat
      (fun t => (eTape t).length) :=
    budget_comp_linear (of_inO ComputableInO.lengthNat) hhb
  exact (budget_ite hneg hlen (budget_natPred hlen)).of_enc_eq fun _ => rfl

private theorem listLength_inSpace {α : Type} (enc : α ↪ List Bool) :
    ComputableInSpace (fun l : List α => l.length) (encList enc) encNat
      (fun l => (encList enc l).length) := by
  obtain ⟨t, c, htm⟩ := ComputableInLogSpace.unaryToBinary
    (ComputableInLogSpace.listLength (encOut := enc))
  refine ⟨t, max c 1, htm.mono (fun _ => le_rfl) fun l => ?_, fun l => ?_⟩
  · have hlog := Nat.log2_le_self (encList enc l).length
    have hmc : c ≤ max c 1 := le_max_left _ _
    nlinarith
  · have h1 : (encNat l.length).length ≤ l.length := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
    have h2 := length_le_length_encList enc l
    have hmc : 1 ≤ max c 1 := le_max_right _ _
    nlinarith

theorem computableInSpace_scfgSpace :
    ComputableInSpace scfgSpace eCfg encNat (fun s => (eCfg s).length) := by
  let encR := encPair encNat encNat
  let encP := encPair encR eCfg
  let init : SCfg → ℕ × ℕ := fun _ => (0, 0)
  let step : (ℕ × ℕ) × SCfg → Option (ℕ × ℕ) := fun p =>
    if p.1.1 < p.2.workTapes.length then
      let v := tapeHeadAbs (p.2.workTapes.getD p.1.1 .blank)
      some (p.1.1 + 1, max p.1.2 v)
    else none
  have hinit : ComputableInSpace init eCfg encR (fun _ => 0) := budget_const (0, 0)
  have hstep : ComputableInSpace step encP (encOption encR) fun p => (encP p).length := by
    have hr := fst encR eCfg
    have hi := fst' hr
    have hm := snd' hr
    have hs := snd encR eCfg
    have hwts := eCfg_workTapes_budget hs
    have hlen := budget_comp_linear (listLength_inSpace eTape) hwts
    have hlt := budget_natLt hi hlen
    have ht := budget_comp_linear (listGetD_inSpace eTape .blank) (budget_prod hwts hi)
    have hv := budget_comp_linear computableInSpace_tapeHeadAbs ht
    have hmax := budget_ite (budget_natLt hm hv) hv hm
    exact (budget_ite hlt (budget_optionSome (budget_prod (budget_natSucc hi) hmax))
      (budget_const none)).of_enc_eq fun p => by
      dsimp only [step]
      by_cases h1 : p.1.1 < p.2.workTapes.length
      · simp only [h1, decide_true, ↓reduceIte]
        congr 2; ext
        · rfl
        · simp only [decide_eq_true_eq]
          split_ifs <;> omega
      · simp [h1]
  let Inv (s : SCfg) (j : ℕ) (r : ℕ × ℕ) : Prop :=
    r.1 ≤ s.workTapes.length ∧ j = s.workTapes.length - r.1 ∧
    r.2 = ((s.workTapes.take r.1).map tapeHeadAbs).foldl max 0
  let Bound (s : SCfg) : ℕ := 7 * (eCfg s).length + 10
  have hlen_wts (s : SCfg) : s.workTapes.length ≤ (eCfg s).length := by
    have h1 := length_le_length_encList eTape s.workTapes
    simp only [eCfg_apply, length_encPair]; omega
  have hscfg_le (s : SCfg) : scfgSpace s ≤ (eCfg s).length := by
    rw [scfgSpace_le_iff]
    intro t ht
    have hmem_len : (eTape t).length ≤ (encList eTape s.workTapes).length := by
      have : ∀ (l : List Tape), t ∈ l → (eTape t).length ≤ (encList eTape l).length := by
        intro l hl
        induction l with
        | nil => cases hl
        | cons x xs ih =>
          simp only [List.mem_cons] at hl
          simp only [encList_cons, List.length_append, length_frame]
          rcases hl with rfl | htl
          · omega
          · have := ih htl; omega
      exact this s.workTapes ht
    have hhd_le : t.head.natAbs ≤ (eTape t).length := by
      have h1 : t.head.natAbs ≤ (encIntUnary t.head).length := by
        cases t.head <;> simp
      simp only [eTape_apply, length_encPair]; omega
    simp only [eCfg_apply, length_encPair]; omega
  have hloop := ComputableInSpace.loopWith_of_invariant
    (f := fun s => (s.workTapes.length, scfgSpace s)) Inv hinit hstep
    (fun s => ⟨s.workTapes.length, Nat.zero_le _, by simp [init], by simp [init]⟩)
    (fun s j r r' ⟨h1, h2, h3⟩ hst => by
      dsimp only [step] at hst
      by_cases hlt : r.1 < s.workTapes.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hst
        subst hst
        refine ⟨s.workTapes.length - (r.1 + 1), by omega, by omega, rfl, ?_⟩
        dsimp only
        rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ← h3,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      · simp [hlt] at hst)
    (fun s j r ⟨h1, _, h3⟩ hst => by
      dsimp only [step] at hst
      by_cases hlt : r.1 < s.workTapes.length
      · simp [hlt] at hst
      · have heq : r.1 = s.workTapes.length := by omega
        ext
        · exact heq
        · rw [h3, heq, List.take_length]; rfl)
    (B := Bound)
    (fun s j r ⟨h1, _, h3⟩ => by
      dsimp only [encP, encR, Bound]
      simp only [length_encPair]
      have hlen_nat : ∀ x : ℕ, (encNat x).length ≤ x := fun x => by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_two_pow_self
      have hr1 : (encNat r.1).length ≤ (eCfg s).length :=
        (hlen_nat r.1).trans (h1.trans (hlen_wts s))
      have hr2_le : r.2 ≤ scfgSpace s := by
        rw [h3, foldl_max_le_iff]
        refine ⟨Nat.zero_le _, fun x hx => ?_⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        rw [tapeHeadAbs_eq]
        exact scfgSpace_le_iff.mp le_rfl t (List.mem_of_mem_take ht)
      have hr2 : (encNat r.2).length ≤ (eCfg s).length :=
        (hlen_nat r.2).trans (hr2_le.trans (hscfg_le s))
      omega)
  refine (snd' hloop).weaken (.of_le_linear 10 10 fun s => ?_)
  dsimp only [Bound]
  have hlg := Nat.log2_le_self (eCfg s).length
  omega

/-! ### Part 4: Parameterized streaming compiler wrapper (`computableInPL_of_stream_pl`) -/

private theorem computesInTimeAndSpace_of_step_run_blk {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {x out : List Bool} {n S : ℕ}
    (hhalt : (tm.step^[n] (tm.initCfg x)).state = none)
    (hout : (tm.step^[n] (tm.initCfg x)).output = out)
    (hsp : ∀ m ≤ n, ∀ i : Fin k, ((tm.step^[m] (tm.initCfg x)).workTapePos i).natAbs ≤ S) :
    tm.ComputesInTimeAndSpace x out n (k * (2 * S + 1)) := by
  rw [MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath]
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm x n
  refine ⟨p.toRunPath, rfl, ?_, ?_, le_rfl, ?_⟩
  · change (tm.runFrom (tm.initCfg x) n).Halted; exact hhalt
  · change (tm.runFrom (tm.initCfg x) n).output = out; exact hout
  · unfold MultiTapeNTM.RunPath.space
    have hcard : (Finset.Icc (-(S : ℤ)) (S : ℤ)).card = 2 * S + 1 := by
      rw [Int.card_Icc]; omega
    calc ∑ i : Fin k, MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i
        ≤ ∑ _i : Fin k, (Finset.Icc (-(S : ℤ)) (S : ℤ)).card := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine MultiTapeNTM.RunPath.spaceUsedByTape_le_card p.toRunPath fun z hz => ?_
          rcases hz with ⟨m, rfl⟩
          have hm_le : m.1 ≤ n := Nat.le_of_lt_succ m.2
          have hpos : ((tm.step^[m.1] (tm.initCfg x)).workTapePos i).natAbs ≤ S := hsp m.1 hm_le i
          have hpeq : p.toRunPath m = tm.step^[m.1] (tm.initCfg x) := by
            rw [MultiTapeTM.runPath_apply_eq_runFrom]; rfl
          rw [hpeq, Finset.mem_Icc]
          omega
      _ = k * (2 * S + 1) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, hcard]

/-- High-level `ComputableInPL` wrapper around `exists_compiled_stream_typed` accepting a register
step function whose space bound is `F_step (κ a) + c_step * (|encR r| + Nat.log2 |encIn a| + 1)`. -/
theorem computableInPL_of_stream_pl {α β Reg : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {encR : Reg ↪ List Bool}
    {κ : α → ℕ} {f : α → β} {step : Reg × α → AROSMCmd Reg}
    {r₀ : Reg} (hr₀ : encR r₀ = [])
    {t_step : Reg × α → ℕ} {F_step : ℕ → ℕ} {c_step : ℕ}
    (hF_step : ComputableNat F_step)
    (hstep : ComputableInTimeAndSpace step (encPair encR encIn) (encAROSMCmd encR) t_step
      fun p => F_step (κ p.2) + c_step * ((encR p.1).length + Nat.log2 (encIn p.2).length + 1))
    {F : ℕ → ℕ} {c : ℕ} (hF : ComputableNat F)
    (hrun : ∀ a : α, ∃ T : TypedProgTree (fun r => step (r, a)) r₀ [],
      T.DetOnly ∧ T.detOutput = encOut (f a) ∧
      T.AllRegs fun r =>
        (encR r).length ≤ F (κ a) + c * (Nat.log2 (encIn a).length + 1) ∧
        (encCmdBits encR (step (r, a))).length ≤ F (κ a) + c * (Nat.log2 (encIn a).length + 1)) :
    ComputableInPL f encIn encOut κ := by
  classical
  obtain ⟨cC, k, State, hfin, tm, hcomp⟩ := exists_compiled_stream_typed hr₀ hstep
  let F1 : ℕ → ℕ := fun p => cC * F_step p + (cC * c_step + 2) * F p + (cC * (c_step + 1) + 4)
  let c1 : ℕ := cC * c_step * (c + 1) + 2 * c + 2
  have hF1 : ComputableNat F1 :=
    (((ComputableNat.const cC).mul hF_step).add
      ((ComputableNat.const (cC * c_step + 2)).mul hF)).add
      (ComputableNat.const (cC * (c_step + 1) + 4))
  have hex : ∀ a : α, ∃ n : ℕ,
      (tm.step^[n] (tm.initCfg (encIn a))).state = none ∧
      (tm.step^[n] (tm.initCfg (encIn a))).output = encOut (f a) ∧
      ∀ m ≤ n, ∀ i : Fin k,
        ((tm.step^[m] (tm.initCfg (encIn a))).workTapePos i).natAbs ≤
          F1 (κ a) + c1 * (Nat.log2 (encIn a).length + 1) := by
    intro a
    obtain ⟨T, hdet, hout, hregs⟩ := hrun a
    set L := Nat.log2 (encIn a).length + 1
    set B := F (κ a) + c * L
    set S := F1 (κ a) + c1 * L
    have hreg_to_S : ∀ r : Reg,
        (encR r).length ≤ B ∧ (encCmdBits encR (step (r, a))).length ≤ B →
        cC * (F_step (κ a) + c_step * ((encR r).length + Nat.log2 (encIn a).length + 1) + 1) ≤ S ∧
        2 * (encR r).length + 2 ≤ S ∧
        (encCmdBits encR (step (r, a))).length + 2 ≤ S := by
      rintro r ⟨hr1, hr2⟩
      have hB_le : 2 * B + 2 ≤ S := by
        have hdiff : S = (2 * B + 2) +
            (cC * F_step (κ a) + cC * c_step * F (κ a) + (cC * (c_step + 1) + 2) +
              (cC * c_step * (c + 1) + 2) * L) := by
          dsimp only [S, B, F1, c1]; ring
        omega
      have hstep_le : cC * (F_step (κ a) + c_step * (B + L) + 1) ≤ S := by
        have hdiff : S = cC * (F_step (κ a) + c_step * (B + L) + 1) +
            (2 * F (κ a) + (cC * c_step + 4) + (2 * c + 2) * L) := by
          dsimp only [S, B, F1, c1]; ring
        omega
      have hle_in : (encR r).length + Nat.log2 (encIn a).length + 1 ≤ B + L := by
        dsimp only [L]; omega
      refine ⟨(Nat.mul_le_mul_left cC (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left c_step hle_in) _) 1)).trans hstep_le,
        by omega, by omega⟩
    have hT_S : T.AllRegs fun r =>
        cC * (F_step (κ a) + c_step * ((encR r).length + Nat.log2 (encIn a).length + 1) + 1) ≤ S ∧
        2 * (encR r).length + 2 ≤ S ∧
        (encCmdBits encR (step (r, a))).length + 2 ≤ S := by
      have hmono : ∀ {r sk} (V : TypedProgTree (fun x => step (x, a)) r sk),
          V.DetOnly →
          V.AllRegs (fun x => (encR x).length ≤ B ∧ (encCmdBits encR (step (x, a))).length ≤ B) →
          V.AllRegs (fun x =>
            cC * (F_step (κ a) + c_step * ((encR x).length + Nat.log2 (encIn a).length + 1) + 1) ≤
              S ∧
            2 * (encR x).length + 2 ≤ S ∧
            (encCmdBits encR (step (x, a))).length + 2 ≤ S) := by
        intro r sk V
        induction V with
        | halt _ => intro _ h; exact hreg_to_S _ h
        | det _ ch ih => intro hd ⟨h1, h2⟩; exact ⟨hreg_to_S _ h1, ih hd h2⟩
        | exist _ _ _ _ => intro hd; exact False.elim hd
        | univ _ _ _ _ _ => intro hd; exact False.elim hd
      exact hmono T hdet hregs
    obtain ⟨n, h1, h2, h3⟩ := hcomp a S T hdet hT_S (by dsimp only [S, F1]; omega)
    exact ⟨n, h1, h2.trans hout, h3⟩
  let F2 : ℕ → ℕ := fun p => 2 * k * F1 p + k
  let c2 : ℕ := 2 * k * c1
  have hF2 : ComputableNat F2 :=
    ((ComputableNat.const (2 * k)).mul hF1).add (ComputableNat.const k)
  refine ⟨fun a => Classical.choose (hex a), F2, c2, hF2, k, State, hfin, tm, fun a => ?_⟩
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hex a)
  have hcts := computesInTimeAndSpace_of_step_run_blk tm h1 h2 h3
  have hsp_eq : k * (2 * (F1 (κ a) + c1 * (Nat.log2 (encIn a).length + 1)) + 1) =
      F2 (κ a) + c2 * (Nat.log2 (encIn a).length + 1) := by
    dsimp only [F2, c2]; ring
  rw [hsp_eq] at hcts
  exact hcts

end

end Papers.arxiv_2208_12543
