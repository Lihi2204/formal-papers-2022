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

public import Papers.arxiv_2208_12543.Defs
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.ReadMachine.VirtualWord.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ConditionalMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelAppend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterized Logspace (`PL`), `XSLP`, `XSLP⁺`, and Streaming `PL` Combinators

This module formalizes the parameterized logarithmic space (`pl`) reduction framework and the
complexity classes `XSLP` and `XSLP⁺` of `arXiv:2208.12543` Section 4:

* `ComputableInPL`: functions computable by a deterministic multi-tape Turing machine within
  work-tape space `F (κ a) + c * (Nat.log2 |enc a| + 1)` (read-only input and append-only output
  are not charged).
* `PLReducible`, `PLHard`, `PLComplete`: parameterized logspace reductions, hardness, and
  completeness.
* `XSLP`, `XSLPPlus`: closures of `BinCSPTD` under `PLReducible` and `FPTReducible`, respectively.
* `ComputableInPL.computableInFPTTime`, `ComputableInPL.comp`, `PLReducible.trans`, and
  `XSLP_subset_XSLPPlus`.
* `emitRange_inTimeAndSpace` and `ComputableInPL.emitRange`: streaming range-concatenation
  combinator (built via `Turing.QueryMachine.computableInSpaceFrom` and `VirtualWord.Native`)
  that emits `((List.range (m a)).map (fun i => g (i, a))).flatten` directly to the append-only
  output tape without charging output length to workspace.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Computable natural-number functions (`ComputableNat`) -/

public section

/-- A total function `f : ℕ → ℕ` is **computable** if some deterministic multi-tape Turing machine
computes `f` under binary encoding `encNat`, halting on every input. -/
@[expose] def ComputableNat (f : ℕ → ℕ) : Prop :=
  ∃ t s, ComputableInTimeAndSpace f encNat encNat t s

theorem ComputableNat.of_inSpace {f : ℕ → ℕ} {S : ℕ → ℕ}
    (h : ComputableInSpace f encNat encNat S) : ComputableNat f := by
  obtain ⟨t, c, htm, _⟩ := h
  exact ⟨t, _, htm⟩

theorem ComputableNat.to_inSpace {f : ℕ → ℕ} (h : ComputableNat f) :
    ∃ S, ComputableInSpace f encNat encNat S := by
  obtain ⟨t, s, htm⟩ := h
  refine ⟨fun n => s n + (encNat (f n)).length, t, 1,
    htm.mono (fun _ => le_rfl) fun n => by dsimp only; omega, fun n => by dsimp only; omega⟩

theorem ComputableNat.of_logSpace {f : ℕ → ℕ}
    (h : ComputableInLogSpace f encNat encNat) : ComputableNat f := by
  obtain ⟨t, c, htm⟩ := h
  exact ⟨t, _, htm⟩

theorem ComputableNat.of_polyTime {f : ℕ → ℕ}
    (h : ComputableInPolyTime f encNat encNat) : ComputableNat f := by
  obtain ⟨t, s, _, _, htm⟩ := h
  exact ⟨_, _, htm⟩

theorem ComputableNat.id : ComputableNat (fun n : ℕ => n) :=
  ComputableNat.of_logSpace ComputableInLogSpace.id

theorem ComputableNat.const (c : ℕ) : ComputableNat (fun _ : ℕ => c) :=
  ComputableNat.of_logSpace (ComputableInLogSpace.const c)

theorem ComputableNat.congr {f g : ℕ → ℕ} (hf : ComputableNat f) (h : ∀ n, g n = f n) :
    ComputableNat g := by
  obtain ⟨t, s, k, Q, hfin, tm, htm⟩ := hf
  exact ⟨t, s, k, Q, hfin, tm, fun n => by rw [h n]; exact htm n⟩

theorem ComputableNat.comp {f g : ℕ → ℕ} (hg : ComputableNat g) (hf : ComputableNat f) :
    ComputableNat (g ∘ f) := by
  obtain ⟨tf, sf, hf⟩ := hf
  obtain ⟨tg, sg, hg⟩ := hg
  obtain ⟨c, h⟩ := hf.comp_space hg
  exact ⟨_, _, h⟩

theorem ComputableNat.add {f g : ℕ → ℕ} (hf : ComputableNat f) (hg : ComputableNat g) :
    ComputableNat (fun n => f n + g n) := by
  obtain ⟨Sf, hf⟩ := hf.to_inSpace
  obtain ⟨Sg, hg⟩ := hg.to_inSpace
  exact ComputableNat.of_inSpace
    (ComputableInSpace.budget_natAdd
      (hf.mono_le fun n => Nat.le_add_right (Sf n) (Sg n))
      (hg.mono_le fun n => Nat.le_add_left (Sg n) (Sf n)))

theorem ComputableNat.mul {f g : ℕ → ℕ} (hf : ComputableNat f) (hg : ComputableNat g) :
    ComputableNat (fun n => f n * g n) := by
  obtain ⟨Sf, hf⟩ := hf.to_inSpace
  obtain ⟨Sg, hg⟩ := hg.to_inSpace
  exact ComputableNat.of_inSpace
    (ComputableInSpace.budget_natMul
      (hf.mono_le fun n => Nat.le_add_right (Sf n) (Sg n))
      (hg.mono_le fun n => Nat.le_add_left (Sg n) (Sf n)))

theorem ComputableNat.size : ComputableNat Nat.size := by
  have hlen : ComputableInSpace (fun l : List Bool => l.length) encBits encNat
      fun l => (encBits l).length :=
    ComputableInSpace.of_inO ComputableInO.lengthNat
  obtain ⟨t, c, ⟨k, Q, hfin, tm, htm⟩, _⟩ := hlen
  refine (ComputableNat.congr (f := fun n => (encNat n).length)
    ⟨fun n => t (encNat n), fun n => c * ((encNat n).length + 1),
      k, Q, hfin, tm, fun n => htm (encNat n)⟩) fun n => ?_
  simp [encNat_apply, Nat.size_eq_bits_len]

theorem ComputableNat.two_pow : ComputableNat (fun n => 2 ^ n) := by
  let encR := encPair encNat encNat
  let encP := encPair encR encNat
  let init : ℕ → ℕ × ℕ := fun _ => (0, 1)
  let step : (ℕ × ℕ) × ℕ → Option (ℕ × ℕ) := fun p =>
    if p.1.1 < p.2 then some (p.1.1 + 1, p.1.2 + p.1.2) else none
  have hinit : ComputableInSpace init encNat encR fun _ => 0 :=
    ComputableInSpace.budget_const (0, 1)
  have hstep : ComputableInSpace step encP (encOption encR) fun p => (encP p).length := by
    have hr := ComputableInSpace.fst encR encNat
    have hj := ComputableInSpace.fst' hr
    have ha := ComputableInSpace.snd' hr
    have hn := ComputableInSpace.snd encR encNat
    have hlt := ComputableInSpace.budget_natLt hj hn
    have hnext := ComputableInSpace.budget_optionSome
      (ComputableInSpace.budget_prod (ComputableInSpace.budget_natSucc hj)
        (ComputableInSpace.budget_natAdd ha ha))
    exact (ComputableInSpace.budget_ite hlt hnext (ComputableInSpace.budget_const none)).of_enc_eq
      fun p => by by_cases h : p.1.1 < p.2 <;> simp [step, h, encR]
  let Inv (n m : ℕ) (r : ℕ × ℕ) : Prop := r.1 ≤ n ∧ m = n - r.1 ∧ r.2 = 2 ^ r.1
  let B (n : ℕ) : ℕ := (encP ((n, 2 ^ n), n)).length
  have hloop := ComputableInSpace.loopWith_of_invariant
    (f := fun n => (n, 2 ^ n)) Inv hinit hstep
    (fun n => ⟨n, by dsimp [Inv, init]; omega⟩)
    (fun n m r r' ⟨h1, h2, h3⟩ hst => by
      dsimp only [step] at hst
      split_ifs at hst with hlt
      injection hst with hr'
      subst hr'
      refine ⟨n - (r.1 + 1), by omega, by omega, rfl, ?_⟩
      dsimp only
      rw [h3, pow_succ, mul_two])
    (fun n m r ⟨h1, _, h3⟩ hst => by
      dsimp only [step] at hst
      split_ifs at hst with hlt
      have hreq : r.1 = n := by omega
      ext <;> simp [hreq, h3])
    (B := B)
    (fun n m r ⟨h1, _, h3⟩ => by
      dsimp only [B, encP, encR]
      simp only [length_encPair]
      have hlen1 : (encNat r.1).length ≤ (encNat n).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size h1
      have hlen2 : (encNat r.2).length ≤ (encNat (2 ^ n)).length := by
        rw [h3]; simp only [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le_size (Nat.pow_le_pow_right (by norm_num) h1)
      omega)
  exact ComputableNat.of_inSpace (ComputableInSpace.snd' hloop)

theorem ComputableNat.sum_range {f : ℕ → ℕ} (hf : ComputableNat f) :
    ComputableNat (fun n => ∑ j ∈ Finset.range n, f j) := by
  obtain ⟨Sf, hf_sp⟩ := hf.to_inSpace
  let encR := encPair encNat encNat
  let encP := encPair encR encNat
  let init : ℕ → ℕ × ℕ := fun _ => (0, 0)
  let step : (ℕ × ℕ) × ℕ → Option (ℕ × ℕ) := fun p =>
    if p.1.1 < p.2 then some (p.1.1 + 1, p.1.2 + f p.1.1) else none
  have hinit : ComputableInSpace init encNat encR fun _ => 0 :=
    ComputableInSpace.budget_const (0, 0)
  let T (p : (ℕ × ℕ) × ℕ) : ℕ := Sf p.1.1 + (encP p).length
  have hstep : ComputableInSpace step encP (encOption encR) T := by
    have hr := (ComputableInSpace.fst encR encNat).mono_le
      fun p => Nat.le_add_left (encP p).length (Sf p.1.1)
    have hj := ComputableInSpace.fst' hr
    have ha := ComputableInSpace.snd' hr
    have hn := (ComputableInSpace.snd encR encNat).mono_le
      fun p => Nat.le_add_left (encP p).length (Sf p.1.1)
    have hfj_raw : ComputableInSpace (fun p : (ℕ × ℕ) × ℕ => f p.1.1) encP encNat
        fun p => Sf p.1.1 + Nat.log2 (encP p).length :=
      hf_sp.comp_logSpace
        ((ComputableInLogSpace.fst encNat encNat).comp (ComputableInLogSpace.fst encR encNat))
    have hfj : ComputableInSpace (fun p : (ℕ × ℕ) × ℕ => f p.1.1) encP encNat T :=
      hfj_raw.mono_le fun p => Nat.add_le_add_left (Nat.log2_le_self _) _
    have hlt := ComputableInSpace.budget_natLt hj hn
    have hnext := ComputableInSpace.budget_optionSome
      (ComputableInSpace.budget_prod (ComputableInSpace.budget_natSucc hj)
        (ComputableInSpace.budget_natAdd ha hfj))
    exact (ComputableInSpace.budget_ite hlt hnext (ComputableInSpace.budget_const none)).of_enc_eq
      fun p => by by_cases h : p.1.1 < p.2 <;> simp [step, h, encR]
  let Inv (n m : ℕ) (r : ℕ × ℕ) : Prop :=
    r.1 ≤ n ∧ m = n - r.1 ∧ r.2 = ∑ i ∈ Finset.range r.1, f i
  let B (n : ℕ) : ℕ :=
    (∑ i ∈ Finset.range (n + 1), Sf i) +
      (encP ((n, ∑ i ∈ Finset.range (n + 1), f i), n)).length
  have hloop := ComputableInSpace.loopWith_of_invariant
    (f := fun n => (n, ∑ i ∈ Finset.range n, f i)) Inv hinit hstep
    (fun n => ⟨n, by dsimp [Inv, init]; exact ⟨Nat.zero_le n, by omega, by simp⟩⟩)
    (fun n m r r' ⟨h1, h2, h3⟩ hst => by
      dsimp only [step] at hst
      split_ifs at hst with hlt
      injection hst with hr'
      subst hr'
      refine ⟨n - (r.1 + 1), by omega, by omega, rfl, ?_⟩
      dsimp only
      rw [Finset.sum_range_succ, h3])
    (fun n m r ⟨h1, _, h3⟩ hst => by
      dsimp only [step] at hst
      split_ifs at hst with hlt
      have hreq : r.1 = n := by omega
      ext <;> simp [hreq, h3])
    (B := B)
    (fun n m r ⟨h1, _, h3⟩ => by
      dsimp only [T, B, encP, encR]
      simp only [length_encPair]
      have hSf : Sf r.1 ≤ ∑ i ∈ Finset.range (n + 1), Sf i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le h1))
      have hlen1 : (encNat r.1).length ≤ (encNat n).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size h1
      have hsum_le : r.2 ≤ ∑ i ∈ Finset.range (n + 1), f i := by
        rw [h3]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hlen2 : (encNat r.2).length ≤
          (encNat (∑ i ∈ Finset.range (n + 1), f i)).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hsum_le
      omega)
  exact ComputableNat.of_inSpace (ComputableInSpace.snd' hloop)

theorem ComputableNat.max {f g : ℕ → ℕ} (hf : ComputableNat f) (hg : ComputableNat g) :
    ComputableNat (fun n => Max.max (f n) (g n)) := by
  obtain ⟨Sf, hf⟩ := hf.to_inSpace
  obtain ⟨Sg, hg⟩ := hg.to_inSpace
  have hf' := hf.mono_le fun n => Nat.le_add_right (Sf n) (Sg n)
  have hg' := hg.mono_le fun n => Nat.le_add_left (Sg n) (Sf n)
  refine ComputableNat.of_inSpace
    ((ComputableInSpace.budget_ite (ComputableInSpace.budget_natLt hf' hg') hg' hf').of_enc_eq
      fun n => congrArg encNat ?_)
  by_cases h : f n < g n
  · simp [h, Nat.max_eq_right h.le]
  · simp [h, Nat.max_eq_left (Nat.le_of_not_lt h)]

/-! ### Core definitions: `ComputableInPL`, `PLReducible`, `XSLP`, `XSLPPlus` -/

/-- `f` is computable in **parameterized logarithmic space (`pl`)** with respect to parameter `κ`:
some deterministic multi-tape Turing machine computes `f`, halting within work-tape space
`F (κ a) + c * (Nat.log2 (encIn a).length + 1)` for a computable function `F : ℕ → ℕ` (read-only
input and append-only output are not charged). -/
@[expose] def ComputableInPL {α β : Type} (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (κ : α → ℕ) : Prop :=
  ∃ (t : α → ℕ) (F : ℕ → ℕ) (c : ℕ),
    ComputableNat F ∧
    ComputableInTimeAndSpace f encIn encOut t
      fun a => F (κ a) + c * (Nat.log2 (encIn a).length + 1)

/-- **`pl`-reducibility** (`arXiv:2208.12543` Section 2 & Section 4): `A` is `pl`-reducible to `B`
if there is a `ComputableInPL` map `f` and a computable parameter bound `h : ℕ → ℕ` with
`a ∈ A ↔ f a ∈ B` and `κB (f a) ≤ h (κA a)`. -/
@[expose] def PLReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (κA : α → ℕ) (κB : β → ℕ) (A : Set α) (B : Set β) : Prop :=
  ∃ (f : α → β) (h : ℕ → ℕ),
    ComputableNat h ∧ ComputableInPL f encA encB κA ∧
    (∀ a, κB (f a) ≤ h (κA a)) ∧ ∀ a, a ∈ A ↔ f a ∈ B

/-- The class **`XSLP`** (`arXiv:2208.12543` Section 4, line 409): parameterized problems
`pl`-reducible to `BinCSPTD`. -/
@[expose] def XSLP {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | PLReducible enc encBinCSPTD κ BinCSPTDInstance.param A BinCSPTD}

/-- The class **`XSLP⁺`** (`arXiv:2208.12543` Section 4, line 409): parameterized problems
`fpt`-reducible to `BinCSPTD`. -/
@[expose] def XSLPPlus {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | FPTReducible enc encBinCSPTD κ BinCSPTDInstance.param A BinCSPTD}

/-- **`XSLP`-hardness**: `BinCSPTD` is `pl`-reducible to `A`. -/
@[expose] def XSLPHard {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) (A : Set α) : Prop :=
  PLReducible encBinCSPTD enc BinCSPTDInstance.param κ BinCSPTD A

/-- **`XSLP`-completeness**: `A ∈ XSLP` and `A` is `XSLP`-hard. -/
@[expose] def XSLPComplete {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) (A : Set α) : Prop :=
  A ∈ XSLP enc κ ∧ XSLPHard enc κ A

end

/-! ### Basic closure properties of `ComputableInPL` and `PLReducible` -/

private theorem card_le_of_pl (State : Type*) [Fintype State] (k : ℕ) (F : ℕ → ℕ) (c : ℕ)
    (hF : ComputableNat F) :
    ∃ (G : ℕ → ℕ) (d : ℕ), ComputableNat G ∧ ∀ (p n : ℕ),
      (n + 2) * storageBound Bool State k (F p + c * (Nat.log2 n + 1)) ≤
        G p * (n + 1) ^ d := by
  set e := storageBoundExp Bool k
  refine ⟨fun p => 2 * storageBoundBase Bool State k * 2 ^ (e * F p) * 2 ^ (e * c),
    e * c + 1, ?_, fun p n => ?_⟩
  · have h1 : ComputableNat (fun p => e * F p) :=
      (ComputableNat.const e).mul hF
    have h2 : ComputableNat (fun p => 2 ^ (e * F p)) :=
      ComputableNat.two_pow.comp h1
    exact ((ComputableNat.const (2 * storageBoundBase Bool State k)).mul h2).mul
      (ComputableNat.const (2 ^ (e * c)))
  have hpow1 : 2 ^ (e * (F p + c * (Nat.log2 n + 1))) =
      2 ^ (e * F p) * (2 ^ (Nat.log2 n + 1)) ^ (e * c) := by
    rw [Nat.mul_add, pow_add, ← pow_mul]
    congr 2; ring
  have hpow2 : (2 ^ (Nat.log2 n + 1)) ^ (e * c) ≤ 2 ^ (e * c) * (n + 1) ^ (e * c) := by
    calc (2 ^ (Nat.log2 n + 1)) ^ (e * c)
        ≤ (2 * (n + 1)) ^ (e * c) := Nat.pow_le_pow_left (Nat.two_pow_log2_succ_le n) _
      _ = 2 ^ (e * c) * (n + 1) ^ (e * c) := mul_pow ..
  have hsb : storageBound Bool State k (F p + c * (Nat.log2 n + 1)) ≤
      storageBoundBase Bool State k * (2 ^ (e * F p) * (2 ^ (e * c) * (n + 1) ^ (e * c))) := by
    refine (storageBound_le_base_mul_pow _).trans ?_
    refine Nat.mul_le_mul_left _ ?_
    rw [hpow1]
    exact Nat.mul_le_mul_left _ hpow2
  calc (n + 2) * storageBound Bool State k (F p + c * (Nat.log2 n + 1))
      ≤ (2 * (n + 1)) * (storageBoundBase Bool State k *
          (2 ^ (e * F p) * (2 ^ (e * c) * (n + 1) ^ (e * c)))) :=
        Nat.mul_le_mul (by omega) hsb
    _ = 2 * storageBoundBase Bool State k * 2 ^ (e * F p) * 2 ^ (e * c) *
          (n + 1) ^ (e * c + 1) := by ring

private theorem length_encNat_succ_le_pl {m p n d : ℕ} {G : ℕ → ℕ}
    (h : m ≤ G p * (n + 1) ^ d) :
    (encNat (m + 1)).length ≤ Nat.size (G p + 1) + d * (Nat.log2 n + 1) := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  have hpos : 0 < (n + 1) ^ d := Nat.pow_pos (Nat.succ_pos n)
  have hn : (n + 1) ^ d ≤ 2 ^ (d * (Nat.log2 n + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_log2_self d
  calc m + 1 ≤ (G p + 1) * (n + 1) ^ d := by nlinarith
    _ < 2 ^ Nat.size (G p + 1) * 2 ^ (d * (Nat.log2 n + 1)) :=
        Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) hn (Nat.two_pow_pos _)
    _ = 2 ^ (Nat.size (G p + 1) + d * (Nat.log2 n + 1)) := (pow_add ..).symm

public section

/-- Every logarithmic-space computable function is computable in parameterized logspace. -/
theorem ComputableInLogSpace.computableInPL {α β : Type} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {κ : α → ℕ}
    (h : ComputableInLogSpace f encIn encOut) :
    ComputableInPL f encIn encOut κ := by
  obtain ⟨t, c, h⟩ := h
  exact ⟨t, fun _ => 0, c, ComputableNat.const 0, h.mono (fun _ => le_rfl) fun a => by omega⟩

theorem ComputableInPL.id {α : Type} {encIn : α ↪ List Bool} {κ : α → ℕ} :
    ComputableInPL (fun a : α => a) encIn encIn κ :=
  ComputableInLogSpace.computableInPL ComputableInLogSpace.id

theorem ComputableInPL.const {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {κ : α → ℕ} (b : β) :
    ComputableInPL (fun _ : α => b) encIn encOut κ :=
  ComputableInLogSpace.computableInPL (ComputableInLogSpace.const b)

theorem ComputableInPL.congr {α β γ : Type} {encIn : α ↪ List Bool}
    {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool} {κ : α → ℕ}
    {f : α → β} {g : α → γ}
    (hf : ComputableInPL f encIn encMid κ) (h : ∀ a, encOut (g a) = encMid (f a)) :
    ComputableInPL g encIn encOut κ := by
  obtain ⟨t, F, c, hF, k, State, hfin, tm, htm⟩ := hf
  refine ⟨t, F, c, hF, k, State, hfin, tm, fun a => ?_⟩
  rw [h a]; exact htm a

theorem ComputableInPL.congr_fun {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {κ : α → ℕ} {f g : α → β}
    (hf : ComputableInPL f encIn encOut κ) (h : ∀ a, g a = f a) :
    ComputableInPL g encIn encOut κ :=
  hf.congr fun a => congrArg encOut (h a)

theorem ComputableInPL.mono_param {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {κ κ' : α → ℕ} {f : α → β} {h : ℕ → ℕ}
    (hf : ComputableInPL f encIn encOut κ) (hh : ComputableNat h)
    (hκ : ∀ a, κ a ≤ h (κ' a)) :
    ComputableInPL f encIn encOut κ' := by
  obtain ⟨t, F, c, hF, hf⟩ := hf
  have hsum : ComputableNat (fun k => ∑ j ∈ Finset.range (h k + 1), F j) :=
    hF.sum_range.comp (hh.add (ComputableNat.const 1))
  refine ⟨t, fun k => ∑ j ∈ Finset.range (h k + 1), F j, c, hsum,
    hf.mono (fun _ => le_rfl) fun a => Nat.add_le_add_right ?_ _⟩
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hκ a)))

theorem ComputableInPL.of_inSpace {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {κ : α → ℕ} {f : α → β} {F : ℕ → ℕ} {c : ℕ}
    (hF : ComputableNat F)
    (h : ComputableInSpace f encIn encOut
      fun a => F (κ a) + c * (Nat.log2 (encIn a).length + 1)) :
    ComputableInPL f encIn encOut κ := by
  obtain ⟨t, c', htm, _⟩ := h
  refine ⟨t, fun k => c' * (F k + 1), c' * c,
    (ComputableNat.const c').mul (hF.add (ComputableNat.const 1)),
    htm.mono (fun _ => le_rfl) fun a => ?_⟩
  dsimp only
  have : c' * (F (κ a) + c * (Nat.log2 (encIn a).length + 1) + 1) =
      c' * (F (κ a) + 1) + c' * c * (Nat.log2 (encIn a).length + 1) := by ring
  omega

/-- Parameterized logspace computations halt in FPT time with computable parameter bounds. -/
theorem ComputableInPL.exists_fpt_time {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {κ : α → ℕ} {f : α → β}
    (h : ComputableInPL f encIn encOut κ) :
    ∃ (G : ℕ → ℕ) (d : ℕ) (F : ℕ → ℕ) (c : ℕ),
      ComputableNat G ∧ ComputableNat F ∧
      ComputableInTimeAndSpace f encIn encOut
        (fun a => G (κ a) * ((encIn a).length + 1) ^ d)
        (fun a => F (κ a) + c * (Nat.log2 (encIn a).length + 1)) := by
  obtain ⟨t, F, c, hF, k, State, hfin, tm, htm⟩ := h
  let : Fintype State := Fintype.ofFinite State
  obtain ⟨G, d, hG, hcard⟩ := card_le_of_pl State k F c hF
  refine ⟨G, d, F, c, hG, hF, k, State, hfin, tm, fun a => ?_⟩
  have hcard' := ComputesInTimeAndSpace.of_card (htm a)
  exact ⟨hcard'.1, hcard'.2.1.mono (hcard (κ a) (encIn a).length), hcard'.2.2⟩

/-- Output lengths of parameterized logspace functions are FPT-bounded with a computable bound. -/
theorem ComputableInPL.fpt_length {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {κ : α → ℕ} {f : α → β}
    (h : ComputableInPL f encIn encOut κ) :
    ∃ (G : ℕ → ℕ) (d : ℕ), ComputableNat G ∧ ∀ a,
      (encOut (f a)).length ≤ G (κ a) * ((encIn a).length + 1) ^ d := by
  obtain ⟨G, d, _, _, hG, _, k, State, _, tm, htm⟩ := h.exists_fpt_time
  refine ⟨G, d, hG, fun a => ?_⟩
  obtain ⟨u, hu_le, hu⟩ := exists_haltsAt_of_runsInTime (htm a).2.1
  rw [← output_haltsAt (htm a).1 hu]
  exact (tm.length_output_runFrom_le _ u).trans (by simpa [MultiTapeNTM.initCfg] using hu_le)

/-- Every parameterized logspace function is computable in FPT time. -/
theorem ComputableInPL.computableInFPTTime {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {κ : α → ℕ} {f : α → β}
    (h : ComputableInPL f encIn encOut κ) :
    ComputableInFPTTime f encIn encOut κ := by
  obtain ⟨G, d, F, c, _, _, htm⟩ := h.exists_fpt_time
  refine ⟨fun k => G k + F k + c + 1, max d 1,
    htm.mono (fun a => ?_) (fun a => ?_)⟩
  · dsimp only
    refine Nat.mul_le_mul (by omega) ?_
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 1)
  · dsimp only
    have hlog : Nat.log2 (encIn a).length + 1 ≤ (encIn a).length + 1 :=
      Nat.add_le_add_right (Nat.log2_le_self _) 1
    have hpow : (encIn a).length + 1 ≤ ((encIn a).length + 1) ^ max d 1 := by
      calc (encIn a).length + 1 = ((encIn a).length + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((encIn a).length + 1) ^ max d 1 :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d 1)
    have h1 : 1 ≤ ((encIn a).length + 1) ^ max d 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith

/-- **Parameterized logspace functions compose** along a computable parameter bound, via
recomputation (`ComputableInTimeAndSpace.comp_space`). -/
theorem ComputableInPL.comp {α β γ : Type} {encIn : α ↪ List Bool}
    {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {κA : α → ℕ} {κB : β → ℕ} {f : α → β} {g : β → γ} {h : ℕ → ℕ}
    (hg : ComputableInPL g encMid encOut κB)
    (hf : ComputableInPL f encIn encMid κA)
    (hh : ComputableNat h)
    (hκ : ∀ a, κB (f a) ≤ h (κA a)) :
    ComputableInPL (g ∘ f) encIn encOut κA := by
  obtain ⟨G, d, hG, hlen⟩ := hf.fpt_length
  obtain ⟨tf, Ff, cf, hFf, hf⟩ := hf
  obtain ⟨tg, Fg, cg, hFg, hg⟩ := hg
  obtain ⟨c, hcomp⟩ := hf.comp_space hg
  let Fg' (k : ℕ) : ℕ := ∑ j ∈ Finset.range (h k + 1), Fg j
  have hFg'_comp : ComputableNat Fg' :=
    hFg.sum_range.comp (hh.add (ComputableNat.const 1))
  have hFg' (a : α) : Fg (κB (f a)) ≤ Fg' (κA a) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hκ a)))
  have hF_comp : ComputableNat
      (fun k => c * (Ff k + Fg' k + (cg + 1) * Nat.size (G k + 1) + Nat.size 2 + 1)) := by
    have hsz : ComputableNat (fun k => Nat.size (G k + 1)) :=
      ComputableNat.size.comp (hG.add (ComputableNat.const 1))
    exact (ComputableNat.const c).mul
      ((((hFf.add hFg'_comp).add ((ComputableNat.const (cg + 1)).mul hsz)).add
        (ComputableNat.const (Nat.size 2))).add (ComputableNat.const 1))
  refine ⟨_, fun k => c * (Ff k + Fg' k + (cg + 1) * Nat.size (G k + 1) + Nat.size 2 + 1),
    c * (cf + (cg + 1) * d + 1), hF_comp,
    hcomp.mono (fun _ => le_rfl) fun a => ?_⟩
  have hm := length_encNat_succ_le_pl (hlen a)
  have hn := length_encNat_succ_le_pl (G := fun _ => 1) (p := 0) (d := 1)
    (m := (encIn a).length) (n := (encIn a).length) (by simp)
  have hlogm : Nat.log2 (encMid (f a)).length + 1 ≤
      Nat.size (G (κA a) + 1) + d * (Nat.log2 (encIn a).length + 1) :=
    (log2_succ_le_length_encNat _).trans hm
  have hcg := Nat.mul_le_mul_left cg hlogm
  have hFg := hFg' a
  have hL1 : 1 ≤ Nat.log2 (encIn a).length + 1 := Nat.le_add_left _ _
  have hrhs : c * (Ff (κA a) + Fg' (κA a) + (cg + 1) * Nat.size (G (κA a) + 1) + Nat.size 2 + 1) +
      c * (cf + (cg + 1) * d + 1) * (Nat.log2 (encIn a).length + 1) =
      c * (Ff (κA a) + Fg' (κA a) + (cg + 1) * Nat.size (G (κA a) + 1) + Nat.size 2 + 1 +
        (cf + (cg + 1) * d + 1) * (Nat.log2 (encIn a).length + 1)) := by ring
  rw [hrhs]
  refine Nat.mul_le_mul_left c ?_
  generalize Nat.log2 (encIn a).length + 1 = L at *
  generalize (encNat ((encIn a).length + 1)).length = A at *
  generalize (encNat ((encMid (f a)).length + 1)).length = B at *
  generalize Nat.size (G (κA a) + 1) = S at *
  nlinarith

/-- Concatenating outputs of two `ComputableInPL` functions on the same input stays in `PL`. -/
theorem ComputableInPL.append {α β₁ β₂ β : Type} {encIn : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {encOut : β ↪ List Bool}
    {κ : α → ℕ} {f₁ : α → β₁} {f₂ : α → β₂} {g : α → β}
    (h₁ : ComputableInPL f₁ encIn enc₁ κ) (h₂ : ComputableInPL f₂ encIn enc₂ κ)
    (hg : ∀ a, encOut (g a) = enc₁ (f₁ a) ++ enc₂ (f₂ a)) :
    ComputableInPL g encIn encOut κ := by
  obtain ⟨t₁, F₁, c₁, hF₁, h₁⟩ := h₁
  obtain ⟨t₂, F₂, c₂, hF₂, h₂⟩ := h₂
  obtain ⟨d₁, _, k₁, Q₁, hfin₁, tm₁, h₁⟩ := Internal.NormalForm.exactBounds h₁
  obtain ⟨d₂, _, k₂, Q₂, hfin₂, tm₂, h₂⟩ := Internal.NormalForm.exactBounds h₂
  let := hfin₁
  let := hfin₂
  have hF_comp : ComputableNat
      (fun k => d₁ * (F₁ k + 1) + d₂ * (F₂ k + 1) + 2 * max k₁ k₂) :=
    (((ComputableNat.const d₁).mul (hF₁.add (ComputableNat.const 1))).add
      ((ComputableNat.const d₂).mul (hF₂.add (ComputableNat.const 1)))).add
      (ComputableNat.const (2 * max k₁ k₂))
  refine ⟨fun a => d₁ * (t₁ a + 1) + d₂ * (t₂ a + 1),
    fun k => d₁ * (F₁ k + 1) + d₂ * (F₂ k + 1) + 2 * max k₁ k₂,
    d₁ * c₁ + d₂ * c₂, hF_comp,
    max k₁ k₂, Q₁ ⊕ Q₂, inferInstance, appendTM tm₁ tm₂, ?_⟩
  have h a := ((h₁ a).append (h₂ a)).computesInTimeAndSpace
  simp only [← hg] at h
  refine ComputesFunInTimeAndSpace.mono h (fun _ => le_rfl) fun a => ?_
  dsimp only
  generalize Nat.log2 (encIn a).length + 1 = L
  have : d₁ * (F₁ (κ a) + c₁ * L + 1) + d₂ * (F₂ (κ a) + c₂ * L + 1) + 2 * max k₁ k₂ =
      (d₁ * (F₁ (κ a) + 1) + d₂ * (F₂ (κ a) + 1) + 2 * max k₁ k₂) + (d₁ * c₁ + d₂ * c₂) * L := by
    ring
  omega

/-- Framing the output of a `ComputableInPL` function stays in `PL`. -/
theorem ComputableInPL.frame {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {κ : α → ℕ} {f : α → β}
    (hf : ComputableInPL f encIn encOut κ) :
    ComputableInPL (fun a => Turing.MultiTapeTM.frame (encOut (f a))) encIn encBits κ :=
  (ComputableInLogSpace.computableInPL (κ := fun _ => 0) ComputableInLogSpace.frame).comp
    (hf.congr fun _ => rfl) (ComputableNat.const 0) (fun _ => le_rfl)

/-- Pairing two `ComputableInPL` functions stays in `PL`. -/
theorem ComputableInPL.pair {α β₁ β₂ : Type} {encIn : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {κ : α → ℕ}
    {f₁ : α → β₁} {f₂ : α → β₂}
    (h₁ : ComputableInPL f₁ encIn enc₁ κ) (h₂ : ComputableInPL f₂ encIn enc₂ κ) :
    ComputableInPL (fun a => (f₁ a, f₂ a)) encIn (encPair enc₁ enc₂) κ :=
  h₁.frame.append h₂ fun _ => rfl

/-- Case distinction on a `ComputableInPL` Boolean condition stays in `PL`. -/
theorem ComputableInPL.ite {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {κ : α → ℕ} {c : α → Bool} {f g : α → β}
    (hc : ComputableInPL c encIn encBool κ)
    (hf : ComputableInPL f encIn encOut κ)
    (hg : ComputableInPL g encIn encOut κ) :
    ComputableInPL (fun a => if c a then f a else g a) encIn encOut κ := by
  obtain ⟨tc, Fc, cc, hFc, hc⟩ := hc
  obtain ⟨tf, Ff, cf, hFf, hf⟩ := hf
  obtain ⟨tg, Fg, cg, hFg, hg⟩ := hg
  obtain ⟨dc, _, kc, Qc, hfinc, tmc, hc⟩ := Internal.NormalForm.exactBounds hc
  obtain ⟨df, _, kf, Qf, hfinf, tmf, hf⟩ := Internal.NormalForm.exactBounds hf
  obtain ⟨dg, _, kg, Qg, hfing, tmg, hg⟩ := Internal.NormalForm.exactBounds hg
  let := hfinc; let := hfinf; let := hfing
  have hf' (x : {a // c a = true}) : tmf.ComputesTidilyInTimeAndSpace
      (encIn x.1) (encOut (f x.1)) (df * (tf x.1 + 1))
      (df * (Ff (κ x.1) + cf * (Nat.log2 (encIn x.1).length + 1) + 1)) := hf x.1
  have hg' (x : {a // c a = false}) : tmg.ComputesTidilyInTimeAndSpace
      (encIn x.1) (encOut (g x.1)) (dg * (tg x.1 + 1))
      (dg * (Fg (κ x.1) + cg * (Nat.log2 (encIn x.1).length + 1) + 1)) := hg x.1
  obtain ⟨k, km, Qm, hfinm, tm, h⟩ :=
    Internal.conditional (encOut := encOut) (f := f) (g := g)
      (tf := fun a => df * (tf a + 1))
      (sf := fun a => df * (Ff (κ a) + cf * (Nat.log2 (encIn a).length + 1) + 1))
      (tg := fun a => dg * (tg a + 1))
      (sg := fun a => dg * (Fg (κ a) + cg * (Nat.log2 (encIn a).length + 1) + 1))
      hc hf' hg'
  have hF_comp : ComputableNat
      (fun p => dc * (Fc p + 1) + df * (Ff p + 1) + dg * (Fg p + 1) + k) :=
    ((((ComputableNat.const dc).mul (hFc.add (ComputableNat.const 1))).add
      ((ComputableNat.const df).mul (hFf.add (ComputableNat.const 1)))).add
      ((ComputableNat.const dg).mul (hFg.add (ComputableNat.const 1)))).add
      (ComputableNat.const k)
  refine ⟨fun a => dc * (tc a + 1) +
      (if c a then df * (tf a + 1) else dg * (tg a + 1)) + k,
    fun p => dc * (Fc p + 1) + df * (Ff p + 1) + dg * (Fg p + 1) + k,
    dc * cc + df * cf + dg * cg, hF_comp,
    km, Qm, hfinm, tm, ?_⟩
  refine ComputesFunInTimeAndSpace.mono (fun a => (h a).computesInTimeAndSpace)
    (fun _ => le_rfl) fun a => ?_
  dsimp only
  generalize Nat.log2 (encIn a).length + 1 = L
  cases c a <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have h1 : dc * (Fc (κ a) + cc * L + 1) + dg * (Fg (κ a) + cg * L + 1) + k =
        dc * (Fc (κ a) + 1) + dg * (Fg (κ a) + 1) + k + (dc * cc + dg * cg) * L := by ring
    have h2 : (dc * cc + dg * cg) * L ≤ (dc * cc + df * cf + dg * cg) * L :=
      Nat.mul_le_mul_right L (by omega)
    omega
  · have h1 : dc * (Fc (κ a) + cc * L + 1) + df * (Ff (κ a) + cf * L + 1) + k =
        dc * (Fc (κ a) + 1) + df * (Ff (κ a) + 1) + k + (dc * cc + df * cf) * L := by ring
    have h2 : (dc * cc + df * cf) * L ≤ (dc * cc + df * cf + dg * cg) * L :=
      Nat.mul_le_mul_right L (by omega)
    omega

theorem ComputableInPL.listAppend {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {κ : α → ℕ} {f₁ f₂ : α → List β}
    (h₁ : ComputableInPL f₁ encIn (encList encB) κ)
    (h₂ : ComputableInPL f₂ encIn (encList encB) κ) :
    ComputableInPL (fun a => f₁ a ++ f₂ a) encIn (encList encB) κ :=
  h₁.append h₂ fun a => encList_append encB (f₁ a) (f₂ a)

theorem ComputableInPL.listSingleton {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {κ : α → ℕ} {f : α → β}
    (hf : ComputableInPL f encIn encB κ) :
    ComputableInPL (fun a => [f a]) encIn (encList encB) κ :=
  hf.frame.congr fun a => by simp [encList, Function.comp_def]

theorem ComputableInPL.listCons {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {κ : α → ℕ} {f : α → β} {g : α → List β}
    (hf : ComputableInPL f encIn encB κ) (hg : ComputableInPL g encIn (encList encB) κ) :
    ComputableInPL (fun a => f a :: g a) encIn (encList encB) κ :=
  hf.frame.append hg fun a => encList_cons (f a) (g a)

theorem PLReducible.refl {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α} :
    PLReducible enc enc κ κ A A :=
  ⟨id, id, ComputableNat.id, ComputableInPL.id, fun _ => le_rfl, fun _ => Iff.rfl⟩

theorem PLReducible.trans {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ} {κC : γ → ℕ}
    {A : Set α} {B : Set β} {C : Set γ}
    (h₁ : PLReducible encA encB κA κB A B) (h₂ : PLReducible encB encC κB κC B C) :
    PLReducible encA encC κA κC A C := by
  obtain ⟨f, hf_p, hf_pc, hf_pl, hf_k, hf_m⟩ := h₁
  obtain ⟨g, hg_p, hg_pc, hg_pl, hg_k, hg_m⟩ := h₂
  have hcomp_p : ComputableNat (fun k => ∑ j ∈ Finset.range (hf_p k + 1), hg_p j) :=
    hg_pc.sum_range.comp (hf_pc.add (ComputableNat.const 1))
  refine ⟨g ∘ f, fun k => ∑ j ∈ Finset.range (hf_p k + 1), hg_p j, hcomp_p,
    hg_pl.comp hf_pl hf_pc hf_k, fun a => (hg_k (f a)).trans ?_,
    fun a => (hf_m a).trans (hg_m (f a))⟩
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hf_k a)))

theorem PLReducible.toFPTReducible {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β}
    (h : PLReducible encA encB κA κB A B) :
    FPTReducible encA encB κA κB A B := by
  obtain ⟨f, h_p, _, hf_pl, hf_k, hf_m⟩ := h
  exact ⟨f, ⟨hf_pl.computableInFPTTime, h_p, hf_k⟩, hf_m⟩

/-- **`XSLP ⊆ XSLP⁺`** (`arXiv:2208.12543` Section 4). -/
theorem XSLP_subset_XSLPPlus {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} :
    XSLP enc κ ⊆ XSLPPlus enc κ :=
  fun _ h => h.toFPTReducible

theorem PLReducible.mem_XSLP {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β}
    (hAB : PLReducible encA encB κA κB A B) (hB : B ∈ XSLP encB κB) :
    A ∈ XSLP encA κA :=
  hAB.trans hB

theorem FPTReducible.mem_XSLPPlus {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β}
    (hAB : FPTReducible encA encB κA κB A B) (hB : B ∈ XSLPPlus encB κB) :
    A ∈ XSLPPlus encA κA :=
  hAB.trans hB

end

/-! ### Streaming `emitRange` in parameterized logspace

Emits `((List.range (m a)).map (fun i => g (i, a))).flatten` directly to the append-only output
tape using a `QueryMachine` that simulates a `MultiTapeTM` for `g` on the virtual input
`frame (encNat i) ++ encA a` for `i = 0, …, m a - 1`. Output length is NOT charged to workspace,
so arbitrary nested range loops compose with no workspace blowup. -/

namespace EmitRange

open Universal ComputableInSpace

private structure State where
  bound : ℕ
  idx : ℕ
  pre : List Bool
  cfg : SCfg
  stop : Bool

private enc_structure encState : State where
  bound : encNat, idx : encNat, pre : encBits, cfg : eCfg, stop : encBool

private def vpos (s : State) : ℕ := s.cfg.inputPos - 1

private def query (s : State) : ℕ := vpos s - s.pre.length

private def symbol (s : State) (b : Option Bool) : Option Bool :=
  if vpos s < s.pre.length then some (s.pre.getD (vpos s) false) else b

private def emit (d : Desc) (p : State × Option Bool) : List Bool :=
  if p.1.cfg.state.isNone then []
  else (VirtualWord.Native.machine d).emit (p.1.cfg, symbol p.1 p.2)

private def next (d : Desc) (p : State × Option Bool) : State :=
  if p.1.cfg.state.isNone then
    if p.1.idx + 1 < p.1.bound then
      ⟨p.1.bound, p.1.idx + 1, frame (encNat (p.1.idx + 1)), init d, false⟩
    else ⟨p.1.bound, p.1.idx, p.1.pre, p.1.cfg, true⟩
  else
    ⟨p.1.bound, p.1.idx, p.1.pre,
      (VirtualWord.Native.machine d).next (p.1.cfg, symbol p.1 p.2), false⟩

private def machine (d : Desc) : QueryMachine State where
  init := ⟨0, 0, [], init d, true⟩
  query := query
  next := next d
  emit := emit d
  halted := State.stop
  finish := fun _ => []

private theorem bitsLength_inSpace : ComputableInSpace (fun l : List Bool => l.length) encBits
    encNat fun l => (encBits l).length :=
  of_inO ComputableInO.lengthNat

private theorem query_inSpace :
    ComputableInSpace query encState encNat fun s => (encState s).length := by
  have hid := budget_id (enc := encState) (.refl _)
  exact budget_natSub (budget_natPred (eCfg_inputPos_budget (encState_cfg_budget hid)))
    (budget_comp_linear bitsLength_inSpace (encState_pre_budget hid))

private theorem halted_inSpace :
    ComputableInSpace State.stop encState encBool fun s => (encState s).length :=
  encState_stop_budget (budget_id (.refl _))

private theorem finish_inSpace :
    ComputableInSpace (fun _ : State => ([] : List Bool)) encState encBits
      fun s => (encState s).length :=
  budget_const []

private theorem symbol_inSpace :
    ComputableInSpace (fun p : State × Option Bool => symbol p.1 p.2)
      (QueryMachine.encStateRead encState) (encOption encBool)
      fun p => (QueryMachine.encStateRead encState p).length := by
  have hp := fst encState (encOption encBool)
  have hb := snd encState (encOption encBool)
  have hpre := encState_pre_budget hp
  have hvpos := budget_natPred (eCfg_inputPos_budget (encState_cfg_budget hp))
  have hlt := budget_natLt hvpos (budget_comp_linear bitsLength_inSpace hpre)
  exact (budget_ite hlt (budget_optionSome (budget_comp_linear (bitsGetD false)
    (budget_prod hpre hvpos))) hb).of_enc_eq fun p => by
      unfold symbol vpos
      by_cases h : p.1.cfg.inputPos - 1 < p.1.pre.length <;> simp [h]

private theorem emit_inSpace (d : Desc) :
    ComputableInSpace (emit d) (QueryMachine.encStateRead encState) encBits
      fun p => (QueryMachine.encStateRead encState p).length := by
  obtain ⟨-, -, he, hh, -⟩ := VirtualWord.Native.components_inSpace d
  have hp := fst encState (encOption encBool)
  have hcfg := encState_cfg_budget hp
  have hin := budget_prod hcfg symbol_inSpace
  exact (budget_ite (budget_comp_linear hh hcfg) (budget_const [])
    (budget_comp_linear he hin)).of_enc_eq fun _ => rfl

private theorem next_inSpace (d : Desc) :
    ComputableInSpace (next d) (QueryMachine.encStateRead encState) encState
      fun p => (QueryMachine.encStateRead encState p).length := by
  obtain ⟨-, hn, -, hh, -⟩ := VirtualWord.Native.components_inSpace d
  have hp := fst encState (encOption encBool)
  have hbnd := encState_bound_budget hp
  have hidx := encState_idx_budget hp
  have hpre := encState_pre_budget hp
  have hcfg := encState_cfg_budget hp
  have hidx1 := budget_natSucc hidx
  have hpre1 := budget_comp_linear (ComputableInSpace.frame encBits)
    (hidx1.of_enc_eq fun _ => rfl :
      ComputableInSpace (fun p : State × Option Bool => encNat (p.1.idx + 1))
        (QueryMachine.encStateRead encState) encBits
        fun p => (QueryMachine.encStateRead encState p).length)
  have hadv := encState_mk_budget hbnd hidx1 hpre1 (budget_const (init d)) (budget_const false)
  have hstop := encState_mk_budget hbnd hidx hpre hcfg (budget_const true)
  have hrun := encState_mk_budget hbnd hidx hpre
    (budget_comp_linear hn (budget_prod hcfg symbol_inSpace)) (budget_const false)
  exact (budget_ite (budget_comp_linear hh hcfg)
    (budget_ite (budget_natLt hidx1 hbnd) hadv hstop) hrun).of_enc_eq fun p => by
      congr 1; simp only [next, VirtualWord.Native.machine, encBits_apply, decide_eq_true_eq]

private theorem symbol_read (w : List Bool) (s : State) :
    symbol s (w[query s]?) = (s.pre ++ w)[vpos s]? := by
  unfold symbol query
  split_ifs with h
  · rw [List.getElem?_append_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  · rw [List.getElem?_append_right (Nat.le_of_not_gt h)]

private theorem run_within_round (d : Desc) (w : List Bool) (N j : ℕ) (T : ℕ)
    (hrun : ∀ t < T,
      ((VirtualWord.Native.machine d).run (frame (encNat j) ++ w) t).state.isNone = false)
    (t : ℕ) (ht : t ≤ T) :
    (machine d).runFrom w ⟨N, j, frame (encNat j), init d, false⟩ t =
      ⟨N, j, frame (encNat j), (VirtualWord.Native.machine d).run (frame (encNat j) ++ w) t,
        false⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < T := by omega
    rw [QueryMachine.runFrom_succ, ih hlt.le]
    have hf := hrun t hlt
    change (if false = true then _ else next d (_, w[query _]?)) = _
    simp only [Bool.false_eq_true, ↓reduceIte, next, hf, symbol_read]
    rw [QueryMachine.run_succ, QueryMachine.step]
    have hhalted : (VirtualWord.Native.machine d).halted
        ((VirtualWord.Native.machine d).run (frame (encNat j) ++ w) t) = false := hf
    simp only [hhalted, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem emit_within_round (d : Desc) (w : List Bool) (N j T : ℕ)
    (hrun : ∀ t < T,
      ((VirtualWord.Native.machine d).run (frame (encNat j) ++ w) t).state.isNone = false) :
    ((List.range T).map fun t =>
      let s := (machine d).runFrom w ⟨N, j, frame (encNat j), init d, false⟩ t
      if s.stop then [] else (machine d).emit (s, w[query s]?)).flatten =
      (VirtualWord.Native.machine d).output (frame (encNat j) ++ w) T := by
  have hmap : ((List.range T).map fun t =>
      let s := (machine d).runFrom w ⟨N, j, frame (encNat j), init d, false⟩ t
      if s.stop then [] else (machine d).emit (s, w[query s]?)) =
      ((List.range T).map fun t =>
        let c := (VirtualWord.Native.machine d).run (frame (encNat j) ++ w) t
        if (VirtualWord.Native.machine d).halted c then []
        else (VirtualWord.Native.machine d).emit
          (c, (VirtualWord.Native.machine d).read (frame (encNat j) ++ w) c)) := by
    refine List.map_congr_left fun t ht => ?_
    have hlt := List.mem_range.mp ht
    rw [run_within_round d w N j T hrun t hlt.le]
    have hf := hrun t hlt
    have hhalted : (VirtualWord.Native.machine d).halted
        ((VirtualWord.Native.machine d).run (frame (encNat j) ++ w) t) = false := hf
    simp only [Bool.false_eq_true, ↓reduceIte, machine, emit, hf, symbol_read, hhalted]
    rfl
  rw [hmap]
  simp [QueryMachine.output, VirtualWord.Native.machine]

private theorem round_step_all (d : Desc) (w : List Bool) (N : ℕ) (T : ℕ → ℕ)
    (hrun : ∀ j < N, ∀ t < T j,
      ((VirtualWord.Native.machine d).run (frame (encNat j) ++ w) t).state.isNone = false)
    (hhalt : ∀ j < N,
      ((VirtualWord.Native.machine d).run (frame (encNat j) ++ w) (T j)).state.isNone = true) :
    ∀ k ≤ N,
      let steps := ∑ j ∈ Finset.range k, (T j + 1)
      let start := if N = 0 then ⟨0, 0, [], init d, true⟩
        else ⟨N, 0, frame (encNat 0), init d, false⟩
      (k < N → (machine d).runFrom w start steps = ⟨N, k, frame (encNat k), init d, false⟩) ∧
      (k = N → ((machine d).runFrom w start steps).stop = true) ∧
      (∀ t < steps, ((machine d).runFrom w start t).stop = false) ∧
      (∀ t < steps, ∃ j < k, ∃ r ≤ T j,
        (machine d).runFrom w start t =
          ⟨N, j, frame (encNat j), (VirtualWord.Native.machine d).run (frame (encNat j) ++ w) r,
            false⟩) ∧
      ((List.range steps).map fun t =>
        let s := (machine d).runFrom w start t
        if s.stop then [] else (machine d).emit (s, w[query s]?)).flatten =
        ((List.range k).map fun j =>
          (VirtualWord.Native.machine d).output (frame (encNat j) ++ w) (T j)).flatten := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun hN => ?_, fun h0 => ?_, fun _ ht => by simp at ht, fun _ ht => by simp at ht,
      by simp⟩
    · have hne : N ≠ 0 := by omega
      simp [hne]
    · subst h0; simp
  | succ k ih =>
    obtain ⟨hrun_k, _, hpre_k, hst_k, hout_k⟩ := ih (by omega)
    have hkN : k < N := by omega
    let S₀ := ∑ j ∈ Finset.range k, (T j + 1)
    let start : State := if N = 0 then ⟨0, 0, [], init d, true⟩
      else ⟨N, 0, frame (encNat 0), init d, false⟩
    have hs_k : (machine d).runFrom w start S₀ = ⟨N, k, frame (encNat k), init d, false⟩ :=
      hrun_k hkN
    have hsum : ∑ j ∈ Finset.range (k + 1), (T j + 1) = S₀ + (T k + 1) :=
      Finset.sum_range_succ _ k
    have hrun_add : ∀ r ≤ T k,
        (machine d).runFrom w start (S₀ + r) =
          ⟨N, k, frame (encNat k), (VirtualWord.Native.machine d).run (frame (encNat k) ++ w) r,
            false⟩ := by
      intro r hr
      rw [QueryMachine.runFrom_add, hs_k]
      exact run_within_round d w N k (T k) (hrun k hkN) r hr
    have hstep_end : (machine d).runFrom w start (S₀ + (T k + 1)) =
        if k + 1 < N then ⟨N, k + 1, frame (encNat (k + 1)), init d, false⟩
        else ⟨N, k, frame (encNat k),
          (VirtualWord.Native.machine d).run (frame (encNat k) ++ w) (T k), true⟩ := by
      rw [show S₀ + (T k + 1) = (S₀ + T k) + 1 by omega, QueryMachine.runFrom_succ,
        hrun_add (T k) le_rfl]
      change (if false = true then _ else next d (_, w[query _]?)) = _
      simp only [Bool.false_eq_true, ↓reduceIte, next, hhalt k hkN]
    refine ⟨fun hlt => ?_, fun heq => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
    · rw [hsum, hstep_end]; simp [hlt]
    · rw [hsum, hstep_end]; simp [heq]
    · rw [hsum] at ht
      rcases lt_or_ge t S₀ with h1 | h2
      · exact hpre_k t h1
      · have h := hrun_add (t - S₀) (by omega)
        rw [show S₀ + (t - S₀) = t by omega] at h
        exact congrArg State.stop h
    · rw [hsum] at ht
      rcases lt_or_ge t S₀ with h1 | h2
      · obtain ⟨j, hj, r, hr, hst⟩ := hst_k t h1
        exact ⟨j, by omega, r, hr, hst⟩
      · refine ⟨k, by omega, t - S₀, by omega, ?_⟩
        have h := hrun_add (t - S₀) (by omega)
        rwa [show S₀ + (t - S₀) = t by omega] at h
    · rw [hsum, List.range_add, List.map_append, List.flatten_append, hout_k,
        List.range_succ (n := k), List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton]
      congr 1
      rw [List.map_map, List.range_succ, List.map_append, List.flatten_append,
        List.map_singleton, List.flatten_singleton]
      have hlast : (let s := (machine d).runFrom w start (S₀ + T k)
          if s.stop then [] else (machine d).emit (s, w[query s]?)) = [] := by
        rw [hrun_add (T k) le_rfl]
        simp only [Bool.false_eq_true, ↓reduceIte, machine, emit, hhalt k hkN]
      simp only [Function.comp_def]
      rw [hlast, List.append_nil]
      have hmid : ((List.range (T k)).map fun r =>
          let s := (machine d).runFrom w start (S₀ + r)
          if s.stop then [] else (machine d).emit (s, w[query s]?)) =
          ((List.range (T k)).map fun r =>
            let s := (machine d).runFrom w ⟨N, k, frame (encNat k), init d, false⟩ r
            if s.stop then [] else (machine d).emit (s, w[query s]?)) := by
        refine List.map_congr_left fun r _ => ?_
        rw [QueryMachine.runFrom_add, hs_k]
      rw [hmid]
      exact emit_within_round d w N k (T k) (hrun k hkN)

private theorem log2_add_le (u v : ℕ) : Nat.log2 (u + v) ≤ u + Nat.log2 v + 1 := by
  rcases Nat.eq_zero_or_pos (u + v) with h | h
  · simp [h]
  · refine Nat.le_of_lt_succ ((Nat.log2_lt h.ne').mpr ?_)
    calc u + v < 2 ^ u + 2 ^ (Nat.log2 v + 1) := Nat.add_lt_add Nat.lt_two_pow_self Nat.lt_log2_self
      _ ≤ 2 ^ (u + Nat.log2 v + 1) + 2 ^ (u + Nat.log2 v + 1) :=
        Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ (u + Nat.log2 v + 1 + 1) := by rw [pow_succ]; ring

private theorem length_encNat_le_of_le {j N : ℕ} (h : j ≤ N) :
    (encNat j).length ≤ (encNat N).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

end EmitRange

public section

/-- **Streaming `emitRange` in bounded workspace**: if `m : α → ℕ` is computable in space `S a`,
and `g : ℕ × α → List Bool` is computable in workspace `c_g * ((encNat i).length + S a + 1)`
(output not charged), then `fun a => ((List.range (m a)).map (fun i => g (i, a))).flatten` is
computable in workspace `O(S a + Nat.log2 (encA a).length + 1)`. -/
theorem emitRange_inTimeAndSpace {α : Type} {encA : α ↪ List Bool}
    {m : α → ℕ} {g : ℕ × α → List Bool} {S : α → ℕ} {tg : ℕ × α → ℕ} {cg : ℕ}
    (hm : ComputableInSpace m encA encNat S)
    (hg : ComputableInTimeAndSpace g (encPair encNat encA) encBits tg
      fun p => cg * ((encNat p.1).length + S p.2 + 1)) :
    ∃ t c, ComputableInTimeAndSpace
      (fun a => ((List.range (m a)).map fun i => g (i, a)).flatten)
      encA encBits t fun a => c * (S a + Nat.log2 (encA a).length + 1) := by
  classical
  obtain ⟨cm, hcm⟩ := hm.length_le
  obtain ⟨k, Q, hfin, tm, htm⟩ := hg
  let : Fintype Q := Fintype.ofFinite Q
  let eS : Q ↪ ℕ := (Fintype.equivFin Q).toEmbedding.trans Fin.valEmbedding
  let d := Universal.desc eS Universal.eBit tm
  choose τ _ hτ using fun a j => exists_haltsAt_of_runsInTime (htm (j, a)).2.1
  have hrun (a : α) (j t : ℕ) (ht : t < τ a j) :
      ((VirtualWord.Native.machine d).run (frame (encNat j) ++ encA a) t).state.isNone = false :=
    (VirtualWord.Native.halted_native eS tm _ t).trans
      (Bool.eq_false_iff.mpr (Option.isNone_iff_eq_none.not.mpr ((hτ a j).not_halted ht)))
  have hhalt (a : α) (j : ℕ) :
      ((VirtualWord.Native.machine d).run (frame (encNat j) ++ encA a) (τ a j)).state.isNone =
        true :=
    (VirtualWord.Native.halted_native eS tm _ (τ a j)).trans
      (Option.isNone_iff_eq_none.mpr (hτ a j).halted)
  have hfinal (a : α) (j : ℕ) :
      (VirtualWord.Native.machine d).output (frame (encNat j) ++ encA a) (τ a j) = g (j, a) := by
    rw [VirtualWord.Native.output_native]
    exact output_haltsAt (htm (j, a)).1 (hτ a j)
  obtain ⟨C, hC⟩ := VirtualWord.Native.budget_le eS tm
  let start (a : α) : EmitRange.State :=
    if m a = 0 then ⟨0, 0, [], Universal.init d, true⟩
    else ⟨m a, 0, frame (encNat 0), Universal.init d, false⟩
  let S' (a : α) : ℕ := S a + Nat.log2 (encA a).length + 1
  have hstart : ComputableInSpace start encA EmitRange.encState S' := by
    have hm' : ComputableInSpace m encA encNat S' := hm.mono_le fun a => by dsimp [S']; omega
    have hzero : ComputableInSpace (fun a => decide (m a = 0)) encA encBool S' :=
      (ComputableInSpace.budget_natEq hm' (ComputableInSpace.budget_const 0)).of_enc_eq fun a =>
        congrArg encBool (by simp)
    have hs0 := EmitRange.encState_mk_budget (encIn := encA) (budget := S')
      (ComputableInSpace.budget_const 0) (ComputableInSpace.budget_const 0)
      (ComputableInSpace.budget_const []) (ComputableInSpace.budget_const (Universal.init d))
      (ComputableInSpace.budget_const true)
    have hs1 := EmitRange.encState_mk_budget
      hm' (ComputableInSpace.budget_const 0)
      (ComputableInSpace.budget_const (frame (encNat 0)))
      (ComputableInSpace.budget_const (Universal.init d))
      (ComputableInSpace.budget_const false)
    exact (ComputableInSpace.budget_ite hzero hs0 hs1).of_enc_eq fun a => by
      dsimp only [start]; by_cases h : m a = 0 <;> simp [h]
  let time (a : α) : ℕ := ∑ j ∈ Finset.range (m a), (τ a j + 1)
  have hall (a : α) := EmitRange.round_step_all d (encA a) (m a) (τ a)
    (fun j _ t ht => hrun a j t ht) (fun j _ => hhalt a j) (m a) le_rfl
  refine (EmitRange.machine d).computableInSpaceFrom (enc := encA) (encOut := encBits)
    (encS := EmitRange.encState) EmitRange.query_inSpace (EmitRange.next_inSpace d)
    (EmitRange.emit_inSpace d) EmitRange.halted_inSpace EmitRange.finish_inSpace time S' hstart
    (fun a => (hall a).2.1 rfl)
    (fun a t ht => (hall a).2.2.1 t ht)
    (fun a => by
      simp only [QueryMachine.outputFrom, QueryMachine.output, EmitRange.machine,
        QueryMachine.run, QueryMachine.read, List.append_nil, encBits_apply]
      change _ = ((List.range (time a)).map fun t =>
        let s := (EmitRange.machine d).runFrom (encA a) (start a) t
        if s.stop then [] else (EmitRange.machine d).emit (s, (encA a)[EmitRange.query s]?)).flatten
      rw [(hall a).2.2.2.2]
      congr 1
      refine List.map_congr_left fun j _ => (hfinal a j).symm)
    (fun a => by dsimp [S']; omega)
    ⟨10 + 16 * cm + 2 * (C * (cg * (cm + 2) + 2 * cm + 4)), fun a t ht => ?_⟩
  have hm_len : (encNat (m a)).length ≤ cm * S' a := by
    have h1 := hcm a
    have h2 : S a + 1 ≤ S' a := by dsimp [S']; omega
    exact h1.trans (Nat.mul_le_mul_left cm h2)
  have hS'_pos : 1 ≤ S' a := by dsimp [S']; omega
  have hbound_state : ∀ (j r : ℕ), j ≤ m a →
      let s : EmitRange.State := ⟨m a, j, frame (encNat j),
        (VirtualWord.Native.machine d).run (frame (encNat j) ++ encA a) r, false⟩
      (EmitRange.encState s).length ≤
        (10 + 16 * cm + 2 * (C * (cg * (cm + 2) + 2 * cm + 4))) * S' a := by
    intro j r hj
    have hj_len : (encNat j).length ≤ cm * S' a :=
      (EmitRange.length_encNat_le_of_le hj).trans hm_len
    have hcfg := VirtualWord.Native.length_native_run_le_of_space eS tm
      (frame (encNat j) ++ encA a) r (cg * ((encNat j).length + S a + 1)) (htm (j, a)).2.2
    have hbud := hC (frame (encNat j) ++ encA a).length (cg * ((encNat j).length + S a + 1))
    have hlog := EmitRange.log2_add_le (2 * (encNat j).length + 1) (encA a).length
    rw [List.length_append, length_frame] at hbud hcfg
    have hcfg_le : (Universal.eCfg ((VirtualWord.Native.machine d).run
        (frame (encNat j) ++ encA a) r)).length ≤
        C * (cg * (cm + 2) + 2 * cm + 4) * S' a := by
      have harg : cg * ((encNat j).length + S a + 1) +
          Nat.log2 (2 * (encNat j).length + 1 + (encA a).length) + 1 ≤
          (cg * (cm + 2) + 2 * cm + 4) * S' a := by
        have hS_le : S a + 1 ≤ S' a := by dsimp [S']; omega
        have hl_le : Nat.log2 (encA a).length + 1 ≤ S' a := by dsimp [S']; omega
        nlinarith
      calc (Universal.eCfg _).length
          ≤ C * (cg * ((encNat j).length + S a + 1) +
              Nat.log2 (2 * (encNat j).length + 1 + (encA a).length) + 1) := hcfg.trans hbud
        _ ≤ C * ((cg * (cm + 2) + 2 * cm + 4) * S' a) := Nat.mul_le_mul_left C harg
        _ = C * (cg * (cm + 2) + 2 * cm + 4) * S' a := by ring
    simp only [EmitRange.encState_apply, EmitRange.encStateFields, length_encPair, encBits_apply,
      encBool_apply, List.length_singleton, length_frame]
    generalize (Universal.eCfg _).length = E at hcfg_le ⊢
    generalize (encNat (m a)).length = M at hm_len ⊢
    generalize (encNat j).length = J at hj_len ⊢
    generalize S' a = L at hS'_pos hm_len hj_len hcfg_le ⊢
    nlinarith
  rcases Nat.lt_or_eq_of_le ht with hlt | rfl
  · obtain ⟨j, hj, r, _, hst⟩ := (hall a).2.2.2.1 t hlt
    rw [hst]
    exact hbound_state j r hj.le
  · rcases Nat.eq_zero_or_pos (m a) with hm0 | hmpos
    · have htime0 : time a = 0 := by simp [time, hm0]
      rw [htime0]
      change (EmitRange.encState (start a)).length ≤ _
      simp only [start, hm0, ↓reduceIte, EmitRange.encState_apply, EmitRange.encStateFields,
        length_encPair, encBits_apply, encBool_apply, List.length_nil, List.length_singleton]
      have hcfg0 := VirtualWord.Native.length_native_run_le_of_space eS tm
        (frame (encNat 0) ++ encA a) 0 (cg * ((encNat 0).length + S a + 1)) (htm (0, a)).2.2
      have hbud0 := hC (frame (encNat 0) ++ encA a).length (cg * ((encNat 0).length + S a + 1))
      have hlog0 := EmitRange.log2_add_le (2 * (encNat 0).length + 1) (encA a).length
      rw [List.length_append, length_frame] at hbud0 hcfg0
      have h0len : (encNat 0).length = 0 := rfl
      have hinit_le : (Universal.eCfg (Universal.init d)).length ≤
          C * (cg * (cm + 2) + 2 * cm + 4) * S' a := by
        have hS_le : S a + 1 ≤ S' a := by dsimp [S']; omega
        have hl_le : Nat.log2 (encA a).length + 1 ≤ S' a := by dsimp [S']; omega
        rw [h0len] at hcfg0 hbud0 hlog0
        have harg : cg * (0 + S a + 1) +
            Nat.log2 (2 * 0 + 1 + (encA a).length) + 1 ≤
            (cg * (cm + 2) + 2 * cm + 4) * S' a := by nlinarith
        calc (Universal.eCfg (Universal.init d)).length
            ≤ C * (cg * (0 + S a + 1) + Nat.log2 (2 * 0 + 1 + (encA a).length) + 1) :=
              hcfg0.trans hbud0
          _ ≤ C * ((cg * (cm + 2) + 2 * cm + 4) * S' a) := Nat.mul_le_mul_left C harg
          _ = C * (cg * (cm + 2) + 2 * cm + 4) * S' a := by ring
      rw [h0len]
      nlinarith
    · have hprev : time a - 1 < time a := by
        have hpos : 0 < time a := by
          obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
          simp [time, hk', Finset.sum_range_succ]
        omega
      obtain ⟨j, hj, r, _, hst⟩ := (hall a).2.2.2.1 (time a - 1) hprev
      have htime_eq : time a = (time a - 1) + 1 := by omega
      rw [htime_eq, QueryMachine.runFrom_succ, hst]
      change (EmitRange.encState (if false = true then _ else EmitRange.next d (_, _))).length ≤ _
      simp only [Bool.false_eq_true, ↓reduceIte, EmitRange.next]
      split_ifs with h1 h2
      · have hnext_bound := hbound_state (j + 1) 0 (by omega)
        exact hnext_bound
      · have hsame := hbound_state j r hj.le
        simpa only [EmitRange.encState_apply, EmitRange.encStateFields, length_encPair,
          encBool_apply, List.length_singleton] using hsame
      · have hrun_succ := hbound_state j (r + 1) hj.le
        have hstep_eq : (VirtualWord.Native.machine d).next
            ((VirtualWord.Native.machine d).run (frame (encNat j) ++ encA a) r,
              EmitRange.symbol ⟨m a, j, frame (encNat j),
                (VirtualWord.Native.machine d).run (frame (encNat j) ++ encA a) r, false⟩
                ((encA a)[EmitRange.query ⟨m a, j, frame (encNat j),
                  (VirtualWord.Native.machine d).run (frame (encNat j) ++ encA a) r, false⟩]?)) =
            (VirtualWord.Native.machine d).run (frame (encNat j) ++ encA a) (r + 1) := by
          rw [EmitRange.symbol_read, QueryMachine.run_succ, QueryMachine.step]
          have hhalted : (VirtualWord.Native.machine d).halted
              ((VirtualWord.Native.machine d).run (frame (encNat j) ++ encA a) r) = false :=
            Bool.eq_false_iff.mpr h1
          simp only [hhalted, Bool.false_eq_true, ↓reduceIte]
          rfl
        simp only [QueryMachine.read, EmitRange.machine]
        rw [hstep_eq]
        exact hrun_succ

/-- **Streaming `emitRange` in `ComputableInPL`**: if `m : α → ℕ` is computable in space
`F (κ a) + c * (Nat.log2 |encA a| + 1)` with computable `F` and `g : ℕ × α → List Bool` is
computable in workspace `cg * ((encNat i).length + F (κ a) + c * (Nat.log2 |encA a| + 1) + 1)`
(output not charged), then `fun a => ((List.range (m a)).map (fun i => g (i, a))).flatten` is
`ComputableInPL`. -/
theorem ComputableInPL.emitRange {α : Type} {encA : α ↪ List Bool} {κ : α → ℕ}
    {m : α → ℕ} {g : ℕ × α → List Bool} {F : ℕ → ℕ} {c cg : ℕ} {tg : ℕ × α → ℕ}
    (hF : ComputableNat F)
    (hm : ComputableInSpace m encA encNat
      fun a => F (κ a) + c * (Nat.log2 (encA a).length + 1))
    (hg : ComputableInTimeAndSpace g (encPair encNat encA) encBits tg
      fun p => cg * ((encNat p.1).length +
        (F (κ p.2) + c * (Nat.log2 (encA p.2).length + 1)) + 1)) :
    ComputableInPL (fun a => ((List.range (m a)).map fun i => g (i, a)).flatten)
      encA encBits κ := by
  obtain ⟨t, c', h⟩ := emitRange_inTimeAndSpace hm hg
  refine ⟨t, fun k => c' * (F k + 1), c' * (c + 1),
    (ComputableNat.const c').mul (hF.add (ComputableNat.const 1)),
    h.mono (fun _ => le_rfl) fun a => ?_⟩
  generalize Nat.log2 (encA a).length = L
  have : c' * (F (κ a) + c * (L + 1) + L + 1) ≤ c' * (F (κ a) + 1) + c' * (c + 1) * (L + 1) := by
    nlinarith
  exact this

/-- **Streaming `map` over `List.range (m a)` in `ComputableInPL`** producing an `encList encB`. -/
theorem ComputableInPL.mapRange {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {κ : α → ℕ} {m : α → ℕ} {g : ℕ × α → β} {F : ℕ → ℕ} {c cg : ℕ} {tg : ℕ × α → ℕ}
    (hF : ComputableNat F)
    (hm : ComputableInSpace m encA encNat
      fun a => F (κ a) + c * (Nat.log2 (encA a).length + 1))
    (hg : ComputableInTimeAndSpace (fun p => Turing.MultiTapeTM.frame (encB (g p)))
      (encPair encNat encA) encBits tg
      fun p => cg * ((encNat p.1).length +
        (F (κ p.2) + c * (Nat.log2 (encA p.2).length + 1)) + 1)) :
    ComputableInPL (fun a => (List.range (m a)).map fun i => g (i, a))
      encA (encList encB) κ :=
  (ComputableInPL.emitRange hF hm hg).congr fun a => by
    change ((List.range (m a)).map fun i => g (i, a)).flatMap (Turing.MultiTapeTM.frame ∘ encB) = _
    rw [List.flatMap_def, List.map_map]
    rfl

end

/-! ### Streaming `ComputableInLogSpace` range and list combinators -/

private theorem frame_encUnary_eq_flatten (i : ℕ) :
    Turing.MultiTapeTM.frame (encUnary i) =
      ((List.range i).map fun _ => [true, true]).flatten ++ [false] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, List.append_assoc]
    simp only [encUnary_apply, List.replicate_succ, frame_cons]
    have h1 : true :: true :: Turing.MultiTapeTM.frame (List.replicate i true) =
        [true, true] ++ Turing.MultiTapeTM.frame (encUnary i) := rfl
    rw [h1, ih]
    have hcomm : ∀ n : ℕ, [true, true] ++ ((List.range n).map fun _ => [true, true]).flatten =
        ((List.range n).map fun _ => [true, true]).flatten ++ [true, true] := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton, ← List.append_assoc, ihn, List.append_assoc]
    rw [← List.append_assoc, hcomm i, List.append_assoc]

private theorem log2_mul_two_add_le (i n : ℕ) :
    Nat.log2 (2 * i + 1 + n) ≤ (encNat i).length + Nat.log2 n + 4 := by
  have hi : i < 2 ^ (encNat i).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self i
  have hn : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  rcases Nat.eq_zero_or_pos (2 * i + 1 + n) with h0 | hpos
  · omega
  · refine Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').mpr ?_)
    have hpow1 : 2 * i + 1 ≤ 2 ^ ((encNat i).length + 1) := by
      rw [pow_succ]; omega
    have hle1 : 2 ^ ((encNat i).length + 1) ≤ 2 ^ ((encNat i).length + Nat.log2 n + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle2 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ ((encNat i).length + Nat.log2 n + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsum : 2 ^ ((encNat i).length + Nat.log2 n + 3) +
        2 ^ ((encNat i).length + Nat.log2 n + 3) <
        2 ^ ((encNat i).length + Nat.log2 n + 4 + 1) := by
      have : 2 ^ ((encNat i).length + Nat.log2 n + 4 + 1) =
          4 * 2 ^ ((encNat i).length + Nat.log2 n + 3) := by
        rw [show (encNat i).length + Nat.log2 n + 4 + 1 =
          ((encNat i).length + Nat.log2 n + 3) + 2 by omega, pow_add]; ring
      have hpos' : 0 < 2 ^ ((encNat i).length + Nat.log2 n + 3) := Nat.two_pow_pos _
      omega
    omega

private theorem pairNatToUnary_inTimeAndSpace {α : Type} (encA : α ↪ List Bool) :
    ∃ t c, ComputableInTimeAndSpace (fun p : ℕ × α => p) (encPair encNat encA)
      (encPair encUnary encA) t
      fun p => c * ((encNat p.1).length + Nat.log2 (encA p.2).length + 1) := by
  have hlog_pair (p : ℕ × α) :
      Nat.log2 (encPair encNat encA p).length + 1 ≤
        3 * ((encNat p.1).length + Nat.log2 (encA p.2).length + 1) := by
    have h := EmitRange.log2_add_le (2 * (encNat p.1).length + 1) (encA p.2).length
    simp only [length_encPair]
    omega
  have hfst : ComputableInSpace (fun p : ℕ × α => p.1) (encPair encNat encA) encNat
      fun p => (encNat p.1).length + Nat.log2 (encA p.2).length := by
    obtain ⟨t, c, htm⟩ := ComputableInLogSpace.fst encNat encA
    refine ⟨t, 3 * c + 1, htm.mono (fun _ => le_rfl) fun p => ?_, fun p => ?_⟩
    · have h := hlog_pair p
      generalize (encNat p.1).length + Nat.log2 (encA p.2).length + 1 = L at h ⊢
      nlinarith
    · dsimp only; nlinarith
  obtain ⟨tg2, cg2, htm_g2, _⟩ := ComputableInSpace.budget_const
    (encIn := encPair encNat (encPair encNat encA)) (encB := encBits)
    (Bs := fun _ => 0) [true, true]
  have hg2 : ComputableInTimeAndSpace (fun _ : ℕ × (ℕ × α) => [true, true])
      (encPair encNat (encPair encNat encA)) encBits tg2
      fun q => cg2 * ((encNat q.1).length +
        ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) + 1) :=
    htm_g2.mono (fun _ => le_rfl) fun q =>
      Nat.mul_le_mul_left cg2 (by dsimp only; omega)
  obtain ⟨t₁, c₁, h₁⟩ := emitRange_inTimeAndSpace hfst hg2
  obtain ⟨t₂, c₂, htm₂⟩ :=
    ((ComputableInLogSpace.const (encIn := encPair encNat encA) (encMid := encBits) [false]).append
      (ComputableInLogSpace.snd encNat encA) (fun _ => rfl) :
      ComputableInLogSpace (fun p : ℕ × α => false :: encA p.2) (encPair encNat encA) encBits)
  obtain ⟨d₁, _, k₁, Q₁, hf₁, tm₁, htm₁⟩ := Internal.NormalForm.exactBounds h₁
  obtain ⟨d₂, _, k₂, Q₂, hf₂, tm₂, htm₂'⟩ := Internal.NormalForm.exactBounds htm₂
  let := hf₁; let := hf₂
  refine ⟨fun p => d₁ * (t₁ p + 1) + d₂ * (t₂ p + 1),
    d₁ * (4 * c₁ + 1) + d₂ * (3 * c₂ + 1) + 2 * max k₁ k₂,
    max k₁ k₂, Q₁ ⊕ Q₂, inferInstance, appendTM tm₁ tm₂, ?_⟩
  refine ComputesFunInTimeAndSpace.mono
    (fun p => by
      have happ := ((htm₁ p).append (htm₂' p)).computesInTimeAndSpace
      simp only [encBits_apply] at happ
      have heq : encPair encUnary encA p =
          ((List.range p.1).map fun _ => [true, true]).flatten ++ (false :: encA p.2) := by
        simp only [encPair_apply, frame_encUnary_eq_flatten, List.append_assoc,
          List.singleton_append]
      rwa [← heq] at happ)
    (fun _ => le_rfl) fun p => ?_
  have hlp := hlog_pair p
  have h1 : (encNat p.1).length + Nat.log2 (encA p.2).length +
      Nat.log2 (encPair encNat encA p).length + 1 ≤
      4 * ((encNat p.1).length + Nat.log2 (encA p.2).length + 1) := by omega
  have hL : 1 ≤ (encNat p.1).length + Nat.log2 (encA p.2).length + 1 := Nat.succ_pos _
  generalize (encNat p.1).length + Nat.log2 (encA p.2).length + 1 = L at hlp h1 hL ⊢
  have hA : d₁ * (c₁ * ((encNat p.1).length + Nat.log2 (encA p.2).length +
      Nat.log2 (encPair encNat encA p).length + 1) + 1) ≤ d₁ * (4 * c₁ + 1) * L := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left d₁ (by nlinarith)
  have hB : d₂ * (c₂ * (Nat.log2 (encPair encNat encA p).length + 1) + 1) ≤
      d₂ * (3 * c₂ + 1) * L := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left d₂ (by nlinarith)
  have hC : 2 * max k₁ k₂ ≤ 2 * max k₁ k₂ * L := Nat.le_mul_of_pos_right _ hL
  simpa only [Nat.add_mul] using Nat.add_le_add (Nat.add_le_add hA hB) hC

public section

/-- **Streaming `emitRange` in `ComputableInLogSpace`**. -/
theorem ComputableInLogSpace.emitRangeUnary {α : Type} {encA : α ↪ List Bool}
    {m : α → ℕ} {g : ℕ × α → List Bool} (hm : ComputableInLogSpace m encA encUnary)
    (hg : ComputableInLogSpace g (encPair encUnary encA) encBits) :
    ComputableInLogSpace (fun a => ((List.range (m a)).map fun i => g (i, a)).flatten)
      encA encBits := by
  obtain ⟨C, d, hlen⟩ := hm.polyBounded_length.exists_le
  obtain ⟨tm, cm, htm⟩ := ComputableInLogSpace.unaryToBinary hm
  have hm_sp : ComputableInSpace m encA encNat fun a => Nat.log2 (encA a).length := by
    refine ⟨tm, max cm (Nat.size (C + 1) + d + 1),
      htm.mono (fun _ => le_rfl) fun a => Nat.mul_le_mul_right _ (le_max_left _ _), fun a => ?_⟩
    have hma : m a ≤ C * ((encA a).length + 1) ^ d := by simpa [encUnary_apply] using hlen a
    have h1 := (EmitRange.length_encNat_le_of_le (Nat.le_succ _)).trans
      (length_encNat_succ_le_pl (G := fun _ => C) (p := 0) hma)
    have h2 : Nat.size (C + 1) + d * (Nat.log2 (encA a).length + 1) ≤
        (Nat.size (C + 1) + d + 1) * (Nat.log2 (encA a).length + 1) := by
      have hL : 1 ≤ Nat.log2 (encA a).length + 1 := Nat.succ_pos _
      generalize Nat.log2 (encA a).length + 1 = L at hL ⊢
      nlinarith
    exact h1.trans (h2.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
  obtain ⟨tp, cp, hp⟩ := pairNatToUnary_inTimeAndSpace encA
  obtain ⟨tg, cg, hg'⟩ := hg
  obtain ⟨cc, hcomp⟩ := hp.comp_space hg'
  have hg_nat := hcomp.mono (fun _ => le_rfl)
    (s' := fun p => (cc * (cp + cg * 6 + 15)) *
      ((encNat p.1).length + Nat.log2 (encA p.2).length + 1)) fun p => by
    have hlen_in : (encPair encNat encA p).length =
        2 * (encNat p.1).length + 1 + (encA p.2).length := by simp
    have hlen_mid : (encPair encUnary encA p).length =
        2 * p.1 + 1 + (encA p.2).length := by simp [encUnary_apply]
    have hlog_mid := log2_mul_two_add_le p.1 (encA p.2).length
    have hlog_in := EmitRange.log2_add_le (2 * (encNat p.1).length + 1) (encA p.2).length
    have hsz_le (x k : ℕ) (hx : Nat.log2 x + 2 ≤ k) : (encNat (x + 1)).length ≤ k := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      have h1 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
      have h2 := Nat.pow_le_pow_right (n := 2) (by norm_num) hx
      have h3 : 2 ^ (Nat.log2 x + 1) + 1 ≤ 2 ^ (Nat.log2 x + 2) := by
        rw [show Nat.log2 x + 2 = (Nat.log2 x + 1) + 1 by omega, pow_succ]
        have := Nat.two_pow_pos (Nat.log2 x + 1); omega
      omega
    have hA := hsz_le (encPair encNat encA p).length
      (2 * (encNat p.1).length + Nat.log2 (encA p.2).length + 4) (by rw [hlen_in]; omega)
    have hB := hsz_le (encPair encUnary encA p).length
      ((encNat p.1).length + Nat.log2 (encA p.2).length + 6) (by rw [hlen_mid]; omega)
    rw [hlen_mid] at hB ⊢
    generalize (encNat p.1).length = I at *
    generalize Nat.log2 (encA p.2).length = L at *
    have hcg : cg * (Nat.log2 (2 * p.1 + 1 + (encA p.2).length) + 1) ≤
        cg * 6 * (I + L + 1) := by nlinarith
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left cc (by nlinarith)
  obtain ⟨t, c, h⟩ := emitRange_inTimeAndSpace hm_sp hg_nat
  exact ⟨t, 2 * c, h.mono (fun _ => le_rfl) fun a => by nlinarith⟩

theorem ComputableInLogSpace.mapRangeUnary {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {m : α → ℕ} {g : ℕ × α → β} (hm : ComputableInLogSpace m encA encUnary)
    (hg : ComputableInLogSpace g (encPair encUnary encA) encB) :
    ComputableInLogSpace (fun a => (List.range (m a)).map fun i => g (i, a)) encA (encList encB) :=
  (emitRangeUnary hm
    (ComputableInLogSpace.frame.comp (hg.congr (g := fun p => encB (g p)) fun _ => rfl))).congr
    fun a => by
      change ((List.range (m a)).map fun i => g (i, a)).flatMap
        (Turing.MultiTapeTM.frame ∘ encB) = _
      rw [List.flatMap_def, List.map_map]; rfl

theorem ComputableInLogSpace.flatMapRangeUnary {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {m : α → ℕ} {g : ℕ × α → List β}
    (hm : ComputableInLogSpace m encA encUnary)
    (hg : ComputableInLogSpace g (encPair encUnary encA) (encList encB)) :
    ComputableInLogSpace (fun a => (List.range (m a)).flatMap fun i => g (i, a))
      encA (encList encB) :=
  (emitRangeUnary hm (hg.congr fun _ => rfl)).congr fun a => by
    change ((List.range (m a)).flatMap fun i => g (i, a)).flatMap
      (Turing.MultiTapeTM.frame ∘ encB) = _
    rw [List.flatMap_assoc, List.flatMap_def]; rfl

theorem ComputableInLogSpace.anyRangeUnary {α : Type} {encA : α ↪ List Bool} {m : α → ℕ}
    {p : ℕ × α → Bool} (hm : ComputableInLogSpace m encA encUnary)
    (hp : ComputableInLogSpace p (encPair encUnary encA) encBool) :
    ComputableInLogSpace (fun a => (List.range (m a)).any fun i => p (i, a)) encA encBool := by
  have hemit := emitRangeUnary hm
    (ComputableInLogSpace.ite hp (ComputableInLogSpace.const (encMid := encBits) [true])
      (ComputableInLogSpace.const (encMid := encBits) []))
  have hne : ComputableInLogSpace (fun l : List Bool => !l.isEmpty) encBits encBool :=
    (ComputableInLogSpace.of_finite (encIn := encBool) (encMid := encBool) (f := (!·))).comp
      (ComputableInLogSpace.of_isEmpty (encIn := encBits) fun _ => rfl)
  refine (hne.comp hemit).congr_fun fun a => Bool.eq_iff_iff.2 ?_
  simp only [Function.comp_apply, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.any_eq_true,
    List.mem_range, ne_eq, List.flatten_eq_nil_iff, List.mem_map, not_forall]
  exact ⟨fun ⟨i, hi, hpi⟩ => ⟨[true], ⟨i, hi, by simp [hpi]⟩, by simp⟩,
    fun ⟨_, ⟨i, hi, rfl⟩, hw⟩ => ⟨i, hi, by cases hpi : p (i, a) <;> simp_all⟩⟩

theorem ComputableInLogSpace.allRangeUnary {α : Type} {encA : α ↪ List Bool} {m : α → ℕ}
    {p : ℕ × α → Bool} (hm : ComputableInLogSpace m encA encUnary)
    (hp : ComputableInLogSpace p (encPair encUnary encA) encBool) :
    ComputableInLogSpace (fun a => (List.range (m a)).all fun i => p (i, a)) encA encBool :=
  ((ComputableInLogSpace.of_finite (encIn := encBool) (encMid := encBool) (!·)).comp
    (anyRangeUnary hm ((ComputableInLogSpace.of_finite (!·)).comp hp))).congr_fun fun a => by
      simp [List.all_eq_not_any_not]

private theorem logSpace_getElemD {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    [Inhabited β] {fl : α → List β} (hfl : ComputableInLogSpace fl encA (encList encB)) :
    ComputableInLogSpace (fun p : ℕ × α => ((fl p.2)[p.1]?).getD default)
      (encPair encUnary encA) encB :=
  (ComputableInLogSpace.optionGetD default).comp ((ComputableInLogSpace.getElem? encB).comp
    (ComputableInLogSpace.pair (hfl.comp (ComputableInLogSpace.snd encUnary encA))
      (ComputableInLogSpace.fst encUnary encA)))

theorem ComputableInLogSpace.listMap {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} [Inhabited β] {fl : α → List β} {fg : α × β → γ}
    (hfl : ComputableInLogSpace fl encA (encList encB))
    (hfg : ComputableInLogSpace fg (encPair encA encB) encC) :
    ComputableInLogSpace (fun a => (fl a).map fun b => fg (a, b)) encA (encList encC) := by
  refine (mapRangeUnary (ComputableInLogSpace.listLength.comp hfl)
    (hfg.comp (ComputableInLogSpace.pair (ComputableInLogSpace.snd encUnary encA)
      (logSpace_getElemD hfl)))).congr_fun fun a => List.ext_getElem (by simp) fun i _ hi₂ => ?_
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  congr 1; rw [List.getElem?_eq_getElem (by simpa using hi₂), Option.getD_some]

theorem ComputableInLogSpace.listFlatMap {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} [Inhabited β] {fl : α → List β}
    {fg : α × β → List γ} (hfl : ComputableInLogSpace fl encA (encList encB))
    (hfg : ComputableInLogSpace fg (encPair encA encB) (encList encC)) :
    ComputableInLogSpace (fun a => (fl a).flatMap fun b => fg (a, b)) encA (encList encC) := by
  refine (flatMapRangeUnary (ComputableInLogSpace.listLength.comp hfl)
    (hfg.comp (ComputableInLogSpace.pair (ComputableInLogSpace.snd encUnary encA)
      (logSpace_getElemD hfl)))).congr_fun fun a => ?_
  rw [List.flatMap_def, List.flatMap_def]
  congr 1; refine List.ext_getElem (by simp) fun i _ hi₂ => ?_
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  congr 1; rw [List.getElem?_eq_getElem (by simpa using hi₂), Option.getD_some]

theorem ComputableInLogSpace.listFilter {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    [Inhabited β] {fl : α → List β} {fp : α × β → Bool}
    (hfl : ComputableInLogSpace fl encA (encList encB))
    (hfp : ComputableInLogSpace fp (encPair encA encB) encBool) :
    ComputableInLogSpace (fun a => (fl a).filter fun b => fp (a, b)) encA (encList encB) := by
  refine (listFlatMap hfl (ComputableInLogSpace.ite hfp
    ((ComputableInLogSpace.listSingleton (encOut := encB)).comp
      (ComputableInLogSpace.snd encA encB))
    (ComputableInLogSpace.const (encMid := encList encB) []))).congr_fun fun a => ?_
  induction fl a with
  | nil => rfl
  | cons b bs ih => simp only [List.filter_cons, List.flatMap_cons, ih]; cases fp (a, b) <;> simp

theorem ComputableInLogSpace.listAny {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    [Inhabited β] {fl : α → List β} {fp : α × β → Bool}
    (hfl : ComputableInLogSpace fl encA (encList encB))
    (hfp : ComputableInLogSpace fp (encPair encA encB) encBool) :
    ComputableInLogSpace (fun a => (fl a).any fun b => fp (a, b)) encA encBool := by
  refine (anyRangeUnary (ComputableInLogSpace.listLength.comp hfl)
    (hfp.comp (ComputableInLogSpace.pair (ComputableInLogSpace.snd encUnary encA)
      (logSpace_getElemD hfl)))).congr_fun fun a => Bool.eq_iff_iff.2 ?_
  simp only [List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨b, hb, hpb⟩ => let ⟨i, hi, he⟩ := List.getElem_of_mem hb
      ⟨i, hi, by simpa [List.getElem?_eq_getElem hi, he] using hpb⟩,
    fun ⟨i, hi, hpi⟩ => ⟨(fl a)[i], List.getElem_mem hi, by
      simpa [List.getElem?_eq_getElem hi] using hpi⟩⟩

theorem ComputableInLogSpace.listAll {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    [Inhabited β] {fl : α → List β} {fp : α × β → Bool}
    (hfl : ComputableInLogSpace fl encA (encList encB))
    (hfp : ComputableInLogSpace fp (encPair encA encB) encBool) :
    ComputableInLogSpace (fun a => (fl a).all fun b => fp (a, b)) encA encBool :=
  ((ComputableInLogSpace.of_finite (encIn := encBool) (encMid := encBool) (!·)).comp
    (listAny hfl ((ComputableInLogSpace.of_finite (!·)).comp hfp))).congr_fun fun a => by
      simp [List.all_eq_not_any_not]

theorem ComputableInLogSpace.listMem {α β : Type} [DecidableEq β] [Inhabited β]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {fl : α → List β} {fx : α → β}
    (hfl : ComputableInLogSpace fl encA (encList encB)) (hfx : ComputableInLogSpace fx encA encB) :
    ComputableInLogSpace (fun a => decide (fx a ∈ fl a)) encA encBool := by
  refine (listAny hfl (ComputableInLogSpace.equal (ComputableInLogSpace.snd encA encB)
    (hfx.comp (ComputableInLogSpace.fst encA encB)))).congr_fun fun a => Bool.eq_iff_iff.2 ?_
  simp only [decide_eq_true_eq, List.any_eq_true, Function.comp_apply]
  exact ⟨fun h => ⟨fx a, h, rfl⟩, fun ⟨_, h, he⟩ => he ▸ h⟩

end

end Papers.arxiv_2208_12543
