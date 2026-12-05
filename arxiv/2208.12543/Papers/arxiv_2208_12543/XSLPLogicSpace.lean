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

public import Papers.arxiv_2208_12543.XSLPLogicMem
public import Papers.arxiv_2208_12543.XSLPLogicMemPL
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ConditionalMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelAppend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logic Characterization of `XSLP`: Space-Bounded Evaluators and Streaming Bridges

Provides reusable `ComputableInTimeAndSpace` and `ComputableInSpace` building blocks for the
`pl`-reduction `forestFOMCToBinCSPTD` (`arXiv:2208.12543` Section 4.2 `(2) ⇒ (1)`):

* `its_append`, `its_ite`, `its_frame`, and `its_logSpace1` / `its_logSpace2` / `its_logSpace4`:
  workspace-efficient streaming and unary-oracle composition without charging output length to
  workspace.
* `budget_testBit`, `budget_twoPow`, and logspace token accessors (`tokTag`, `tokArity`, `tokRel`,
  `tokVar0`, `tokVar1`).
* Index-only `ComputableInSpace` evaluators `inSpace_evalToksRev`, `inSpace_evalClosedSentence`,
  `inSpace_allRange`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Arithmetic and encoding length helpers -/

private theorem log2_add_le_aux (x y : ℕ) : Nat.log2 (x + y) ≤ Nat.log2 x + Nat.log2 y + 1 := by
  rcases Nat.eq_zero_or_pos (x + y) with h0 | hpos
  · rw [h0]; simp
  · refine Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').2 ?_)
    have hx : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
    have hy : y < 2 ^ (Nat.log2 y + 1) := Nat.lt_log2_self
    have h1 : 2 ^ (Nat.log2 x + 1) ≤ 2 ^ (Nat.log2 x + Nat.log2 y + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (Nat.log2 y + 1) ≤ 2 ^ (Nat.log2 x + Nat.log2 y + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (Nat.log2 x + Nat.log2 y + 1) + 2 ^ (Nat.log2 x + Nat.log2 y + 1) =
        2 ^ (Nat.log2 x + Nat.log2 y + 1 + 1) := by rw [pow_succ]; ring
    omega

private theorem log2_mul_two_add_le_aux (i n : ℕ) :
    Nat.log2 (2 * i + 1 + n) ≤ (encNat i).length + Nat.log2 n + 4 := by
  have hi : i < 2 ^ (encNat i).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self i
  have hn : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  rcases Nat.eq_zero_or_pos (2 * i + 1 + n) with h0 | hpos
  · omega
  · refine Nat.le_of_lt_succ ((Nat.log2_lt hpos.ne').2 ?_)
    have hpow1 : 2 * i + 1 ≤ 2 ^ ((encNat i).length + 1) := by rw [pow_succ]; omega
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

private theorem encNat_succ_len_le_log2 (x : ℕ) :
    (encNat (x + 1)).length ≤ Nat.log2 x + 2 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  have h1 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (Nat.log2 x + 1) + 1 ≤ 2 ^ (Nat.log2 x + 2) := by
    rw [show Nat.log2 x + 2 = (Nat.log2 x + 1) + 1 by omega, pow_succ]
    have := Nat.two_pow_pos (Nat.log2 x + 1); omega
  omega

private theorem encNat_len_mono {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

private theorem encNat_len_le_self (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

private theorem encNat_two_pow_len (k : ℕ) : (encNat (2 ^ k)).length = k + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_pow]

private theorem logSpace_getD {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {fl : α → List β} {fi : α → ℕ} (hfl : ComputableInLogSpace fl encA (encList encB))
    (hfi : ComputableInLogSpace fi encA encUnary) (d : β) :
    ComputableInLogSpace (fun a => (fl a).getD (fi a) d) encA encB :=
  ((ComputableInLogSpace.optionGetD d).comp ((ComputableInLogSpace.getElem? encB).comp
    (ComputableInLogSpace.pair hfl hfi))).congr_fun fun a => by
    simp only [Function.comp_apply, List.getD_eq_getElem?_getD]

private theorem frame_encUnary_flatten (i : ℕ) :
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

/-! ### `ComputableInTimeAndSpace` streaming and unary-oracle combinators -/

public section

/-- Concatenate outputs of two `ComputableInTimeAndSpace` machines sharing a linear budget `B`. -/
theorem its_append {α β₁ β₂ β : Type} {encIn : α ↪ List Bool}
    {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {encOut : β ↪ List Bool}
    {f₁ : α → β₁} {f₂ : α → β₂} {g : α → β} {B : α → ℕ} {t₁ t₂ : α → ℕ} {c₁ c₂ : ℕ}
    (h₁ : ComputableInTimeAndSpace f₁ encIn enc₁ t₁ fun a => c₁ * (B a + 1))
    (h₂ : ComputableInTimeAndSpace f₂ encIn enc₂ t₂ fun a => c₂ * (B a + 1))
    (hg : ∀ a, encOut (g a) = enc₁ (f₁ a) ++ enc₂ (f₂ a)) :
    ∃ t c, ComputableInTimeAndSpace g encIn encOut t fun a => c * (B a + 1) := by
  obtain ⟨d₁, _, k₁, Q₁, hf₁, tm₁, h₁'⟩ := Internal.NormalForm.exactBounds h₁
  obtain ⟨d₂, _, k₂, Q₂, hf₂, tm₂, h₂'⟩ := Internal.NormalForm.exactBounds h₂
  let := hf₁; let := hf₂
  refine ⟨fun a => d₁ * (t₁ a + 1) + d₂ * (t₂ a + 1), d₁ * (c₁ + 1) + d₂ * (c₂ + 1) + 2 * max k₁ k₂,
    max k₁ k₂, Q₁ ⊕ Q₂, inferInstance, appendTM tm₁ tm₂, ?_⟩
  have h a := ((h₁' a).append (h₂' a)).computesInTimeAndSpace
  simp only [← hg] at h
  refine ComputesFunInTimeAndSpace.mono h (fun _ => le_rfl) fun a => ?_
  have hB : 1 ≤ B a + 1 := Nat.succ_pos _
  generalize B a + 1 = L at hB ⊢
  have h1 : d₁ ≤ d₁ * L := Nat.le_mul_of_pos_right d₁ hB
  have h2 : d₂ ≤ d₂ * L := Nat.le_mul_of_pos_right d₂ hB
  have h3 : 2 * max k₁ k₂ ≤ 2 * max k₁ k₂ * L := Nat.le_mul_of_pos_right _ hB
  have hr : (d₁ * (c₁ + 1) + d₂ * (c₂ + 1) + 2 * max k₁ k₂) * L =
      d₁ * c₁ * L + d₁ * L + d₂ * c₂ * L + d₂ * L + 2 * max k₁ k₂ * L := by ring
  have hl : d₁ * (c₁ * L + 1) + d₂ * (c₂ * L + 1) + 2 * max k₁ k₂ =
      d₁ * c₁ * L + d₁ + d₂ * c₂ * L + d₂ + 2 * max k₁ k₂ := by ring
  omega

/-- Conditional branching of `ComputableInTimeAndSpace` machines sharing a linear budget `B`. -/
theorem its_ite {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {cond : α → Bool} {f g : α → β} {B : α → ℕ} {tc tf tg : α → ℕ} {cc cf cg : ℕ}
    (hc : ComputableInTimeAndSpace cond encIn encBool tc fun a => cc * (B a + 1))
    (hf : ComputableInTimeAndSpace f encIn encOut tf fun a => cf * (B a + 1))
    (hg : ComputableInTimeAndSpace g encIn encOut tg fun a => cg * (B a + 1)) :
    ∃ t c, ComputableInTimeAndSpace (fun a => if cond a then f a else g a) encIn encOut t
      fun a => c * (B a + 1) := by
  obtain ⟨dc, _, kc, Qc, hfc, tmc, hc'⟩ := Internal.NormalForm.exactBounds hc
  obtain ⟨df, _, kf, Qf, hff, tmf, hf'⟩ := Internal.NormalForm.exactBounds hf
  obtain ⟨dg, _, kg, Qg, hfg, tmg, hg'⟩ := Internal.NormalForm.exactBounds hg
  let := hfc; let := hff; let := hfg
  obtain ⟨k, km, Qm, hfm, tm, h⟩ :=
    Internal.conditional (encOut := encOut) (f := f) (g := g)
      (tf := fun a => df * (tf a + 1)) (sf := fun a => df * (cf * (B a + 1) + 1))
      (tg := fun a => dg * (tg a + 1)) (sg := fun a => dg * (cg * (B a + 1) + 1))
      hc' (fun x => hf' x.1) (fun x => hg' x.1)
  refine ⟨fun a => dc * (tc a + 1) +
      (if cond a then df * (tf a + 1) else dg * (tg a + 1)) + k,
    dc * (cc + 1) + df * (cf + 1) + dg * (cg + 1) + k, km, Qm, hfm, tm, ?_⟩
  refine ComputesFunInTimeAndSpace.mono (fun a => (h a).computesInTimeAndSpace)
    (fun _ => le_rfl) fun a => ?_
  have hB : 1 ≤ B a + 1 := Nat.succ_pos _
  generalize B a + 1 = L at hB ⊢
  have h1 : dc ≤ dc * L := Nat.le_mul_of_pos_right dc hB
  have h2 : df ≤ df * L := Nat.le_mul_of_pos_right df hB
  have h3 : dg ≤ dg * L := Nat.le_mul_of_pos_right dg hB
  have h4 : k ≤ k * L := Nat.le_mul_of_pos_right k hB
  have hr : (dc * (cc + 1) + df * (cf + 1) + dg * (cg + 1) + k) * L =
      dc * cc * L + dc * L + df * cf * L + df * L + dg * cg * L + dg * L + k * L := by ring
  cases cond a <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have hl : dc * (cc * L + 1) + dg * (cg * L + 1) + k =
        dc * cc * L + dc + dg * cg * L + dg + k := by ring
    omega
  · have hl : dc * (cc * L + 1) + df * (cf * L + 1) + k =
        dc * cc * L + dc + df * cf * L + df + k := by ring
    omega

/-- Framing the output of a `ComputableInTimeAndSpace` machine when `Nat.log2 |encOut (f a)|` is
bounded linearly in `B a`. -/
theorem its_frame {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {B : α → ℕ} {tf : α → ℕ} {cf cl ci : ℕ}
    (hf : ComputableInTimeAndSpace f encIn encOut tf fun a => cf * (B a + 1))
    (hlogIn : ∀ a, Nat.log2 (encIn a).length ≤ ci * (B a + 1))
    (hlogOut : ∀ a, Nat.log2 (encOut (f a)).length ≤ cl * (B a + 1)) :
    ∃ t c, ComputableInTimeAndSpace (fun a => Turing.MultiTapeTM.frame (encOut (f a)))
      encIn encBits t fun a => c * (B a + 1) := by
  obtain ⟨tfr, cfr, hfr⟩ := ComputableInLogSpace.frame
  have hf' : ComputableInTimeAndSpace (fun a => encOut (f a)) encIn encBits tf
      fun a => cf * (B a + 1) := hf
  obtain ⟨cc, hcomp⟩ := ComputableInTimeAndSpace.comp_space hf' hfr
  refine ⟨_, cc * (cf + cfr * (cl + 1) + ci + cl + 5), hcomp.mono (fun _ => le_rfl) fun a => ?_⟩
  have h1 := encNat_succ_len_le_log2 (encIn a).length
  have h2 := encNat_succ_len_le_log2 (encOut (f a)).length
  have h3 := hlogIn a
  have h4 := hlogOut a
  have hB : 1 ≤ B a + 1 := Nat.succ_pos _
  generalize B a + 1 = L at h3 h4 hB ⊢
  dsimp only [encBits_apply] at h2 ⊢
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left cc (by nlinarith)

/-- Stream `Turing.MultiTapeTM.frame (encUnary (f a))` in workspace `O(B a + log |encIn a| + 1)`
from a `ComputableInSpace` binary integer `f`. -/
theorem frame_encUnary_its {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ} {B : α → ℕ}
    (hf : ComputableInSpace f encIn encNat B) :
    ∃ t c, ComputableInTimeAndSpace (fun a => Turing.MultiTapeTM.frame (encUnary (f a)))
      encIn encBits t fun a => c * (B a + Nat.log2 (encIn a).length + 1) := by
  obtain ⟨tg, cg, hg, _⟩ := ComputableInSpace.budget_const
    (encIn := encPair encNat encIn) (encB := encBits) (Bs := fun _ => 0) [true, true]
  have hg' : ComputableInTimeAndSpace (fun _ : ℕ × α => [true, true]) (encPair encNat encIn)
      encBits tg fun p => cg * ((encNat p.1).length + B p.2 + 1) :=
    hg.mono (fun _ => le_rfl) fun p => Nat.mul_le_mul_left cg (Nat.succ_le_succ (Nat.zero_le _))
  obtain ⟨t₁, c₁, h₁⟩ := emitRange_inTimeAndSpace hf hg'
  obtain ⟨t₂, c₂, h₂⟩ :=
    ComputableInLogSpace.const (encIn := encIn) (encMid := encBits) [false]
  have h₂' : ComputableInTimeAndSpace (fun _ : α => [false]) encIn encBits t₂
      fun a => c₂ * ((B a + Nat.log2 (encIn a).length) + 1) :=
    h₂.mono (fun _ => le_rfl) fun a => Nat.mul_le_mul_left c₂ (by omega)
  obtain ⟨t, c, h⟩ := its_append (encOut := encBits) h₁ h₂'
    (g := fun a => Turing.MultiTapeTM.frame (encUnary (f a)))
    fun a => by simp only [encBits_apply, frame_encUnary_flatten]
  exact ⟨t, c, h⟩

/-- Call a 1-unary-argument `ComputableInLogSpace` oracle `g : ℕ × α → β` on a `ComputableInSpace`
binary argument `f : α → ℕ` without charging `|encOut (g (f a, a))|` to workspace. -/
theorem its_logSpace1 {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → ℕ} {g : ℕ × α → β} {B : α → ℕ}
    (hf : ComputableInSpace f encIn encNat B)
    (hg : ComputableInLogSpace g (encPair encUnary encIn) encOut) :
    ∃ t c, ComputableInTimeAndSpace (fun a => g (f a, a)) encIn encOut t
      fun a => c * (B a + Nat.log2 (encIn a).length + 1) := by
  obtain ⟨t₁, c₁, h₁⟩ := frame_encUnary_its hf
  obtain ⟨t₂, c₂, h₂⟩ := ComputableInLogSpace.id (encIn := encIn)
  have h₂' : ComputableInTimeAndSpace (fun a => a) encIn encIn t₂
      fun a => c₂ * ((B a + Nat.log2 (encIn a).length) + 1) :=
    h₂.mono (fun _ => le_rfl) fun a => Nat.mul_le_mul_left c₂ (by omega)
  obtain ⟨tp, cp, hp⟩ := its_append h₁ h₂' (encOut := encPair encUnary encIn)
    (g := fun a => (f a, a)) fun a => by simp [encPair_apply, encBits_apply]
  obtain ⟨tg, cg, hg'⟩ := hg
  obtain ⟨cc, hcomp⟩ := ComputableInTimeAndSpace.comp_space hp hg'
  obtain ⟨_, cf, _, hfl⟩ := hf
  refine ⟨_, cc * (cp + cg * (cf + 5) + cf + 9), hcomp.mono (fun _ => le_rfl) fun a => ?_⟩
  have hlen_mid : (encPair encUnary encIn (f a, a)).length =
      2 * f a + 1 + (encIn a).length := by simp [encUnary_apply]
  have hlog_mid := log2_mul_two_add_le_aux (f a) (encIn a).length
  have hfa : (encNat (f a)).length ≤ cf * (B a + 1) := hfl a
  have hA := encNat_succ_len_le_log2 (encIn a).length
  have hB := encNat_succ_len_le_log2 (encPair encUnary encIn (f a, a)).length
  rw [hlen_mid] at hB ⊢
  have hlog_tot : Nat.log2 (2 * f a + 1 + (encIn a).length) + 1 ≤
      (cf + 5) * (B a + Nat.log2 (encIn a).length + 1) := by
    have : (cf + 5) * (B a + Nat.log2 (encIn a).length + 1) =
        cf * (B a + 1) + cf * Nat.log2 (encIn a).length +
        5 * B a + 5 * Nat.log2 (encIn a).length + 5 := by ring
    omega
  have hcg : cg * (Nat.log2 (2 * f a + 1 + (encIn a).length) + 1) ≤
      cg * (cf + 5) * (B a + Nat.log2 (encIn a).length + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cg hlog_tot
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left cc ?_
  have hr : (cp + cg * (cf + 5) + cf + 9) * (B a + Nat.log2 (encIn a).length + 1) =
      cp * (B a + Nat.log2 (encIn a).length + 1) +
      cg * (cf + 5) * (B a + Nat.log2 (encIn a).length + 1) +
      (cf + 9) * (B a + Nat.log2 (encIn a).length + 1) := by ring
  have hrest : (encNat ((encIn a).length + 1)).length +
      (encNat (2 * f a + 1 + (encIn a).length + 1)).length + 1 ≤
      (cf + 9) * (B a + Nat.log2 (encIn a).length + 1) := by
    have : (cf + 9) * (B a + Nat.log2 (encIn a).length + 1) =
        cf * (B a + 1) + cf * Nat.log2 (encIn a).length +
        9 * B a + 9 * Nat.log2 (encIn a).length + 9 := by ring
    omega
  omega

/-- Call a 2-unary-argument `ComputableInLogSpace` oracle on two `ComputableInSpace` binary
arguments without charging output length to workspace. -/
theorem its_logSpace2 {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f₁ f₂ : α → ℕ} {g : ℕ × (ℕ × α) → β} {B : α → ℕ}
    (hf₁ : ComputableInSpace f₁ encIn encNat B)
    (hf₂ : ComputableInSpace f₂ encIn encNat B)
    (hg : ComputableInLogSpace g (encPair encUnary (encPair encUnary encIn)) encOut) :
    ∃ t c, ComputableInTimeAndSpace (fun a => g (f₁ a, (f₂ a, a))) encIn encOut t
      fun a => c * (B a + Nat.log2 (encIn a).length + 1) := by
  obtain ⟨t₁, c₁, h₁⟩ := frame_encUnary_its hf₁
  obtain ⟨t₂, c₂, h₂⟩ := frame_encUnary_its hf₂
  obtain ⟨t₃, c₃, h₃⟩ := ComputableInLogSpace.id (encIn := encIn)
  have h₃' : ComputableInTimeAndSpace (fun a => a) encIn encIn t₃
      fun a => c₃ * ((B a + Nat.log2 (encIn a).length) + 1) :=
    h₃.mono (fun _ => le_rfl) fun a => Nat.mul_le_mul_left c₃ (by omega)
  obtain ⟨t23, c23, h23⟩ := its_append h₂ h₃' (encOut := encPair encUnary encIn)
    (g := fun a => (f₂ a, a)) fun a => by simp [encPair_apply, encBits_apply]
  obtain ⟨tp, cp, hp⟩ := its_append h₁ h23 (encOut := encPair encUnary (encPair encUnary encIn))
    (g := fun a => (f₁ a, (f₂ a, a))) fun a => by simp [encPair_apply, encBits_apply]
  obtain ⟨tg, cg, hg'⟩ := hg
  obtain ⟨cc, hcomp⟩ := ComputableInTimeAndSpace.comp_space hp hg'
  obtain ⟨_, cf₁, _, hfl₁⟩ := hf₁
  obtain ⟨_, cf₂, _, hfl₂⟩ := hf₂
  refine ⟨_, cc * (cp + cg * (cf₁ + cf₂ + 9) + cf₁ + cf₂ + 13),
    hcomp.mono (fun _ => le_rfl) fun a => ?_⟩
  have hlen2 : (encPair encUnary encIn (f₂ a, a)).length =
      2 * f₂ a + 1 + (encIn a).length := by simp [encUnary_apply]
  have hlen1 : (encPair encUnary (encPair encUnary encIn) (f₁ a, (f₂ a, a))).length =
      2 * f₁ a + 1 + (encPair encUnary encIn (f₂ a, a)).length := by simp [encUnary_apply]
  have hlog2 := log2_mul_two_add_le_aux (f₂ a) (encIn a).length
  have hlog1 := log2_mul_two_add_le_aux (f₁ a) (encPair encUnary encIn (f₂ a, a)).length
  rw [hlen2] at hlog1
  have hfa₁ := hfl₁ a
  have hfa₂ := hfl₂ a
  have hA := encNat_succ_len_le_log2 (encIn a).length
  have hB := encNat_succ_len_le_log2
    (encPair encUnary (encPair encUnary encIn) (f₁ a, (f₂ a, a))).length
  rw [hlen1, hlen2] at hB ⊢
  have hlog_tot : Nat.log2 (2 * f₁ a + 1 + (2 * f₂ a + 1 + (encIn a).length)) + 1 ≤
      (cf₁ + cf₂ + 9) * (B a + Nat.log2 (encIn a).length + 1) := by
    have : (cf₁ + cf₂ + 9) * (B a + Nat.log2 (encIn a).length + 1) =
        cf₁ * (B a + 1) + cf₂ * (B a + 1) + cf₁ * Nat.log2 (encIn a).length +
        cf₂ * Nat.log2 (encIn a).length + 9 * B a + 9 * Nat.log2 (encIn a).length + 9 := by ring
    omega
  have hcg : cg * (Nat.log2 (2 * f₁ a + 1 + (2 * f₂ a + 1 + (encIn a).length)) + 1) ≤
      cg * (cf₁ + cf₂ + 9) * (B a + Nat.log2 (encIn a).length + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cg hlog_tot
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left cc ?_
  have hr : (cp + cg * (cf₁ + cf₂ + 9) + cf₁ + cf₂ + 13) * (B a + Nat.log2 (encIn a).length + 1) =
      cp * (B a + Nat.log2 (encIn a).length + 1) +
      cg * (cf₁ + cf₂ + 9) * (B a + Nat.log2 (encIn a).length + 1) +
      (cf₁ + cf₂ + 13) * (B a + Nat.log2 (encIn a).length + 1) := by ring
  have hrest : (encNat ((encIn a).length + 1)).length +
      (encNat (2 * f₁ a + 1 + (2 * f₂ a + 1 + (encIn a).length) + 1)).length + 1 ≤
      (cf₁ + cf₂ + 13) * (B a + Nat.log2 (encIn a).length + 1) := by
    have : (cf₁ + cf₂ + 13) * (B a + Nat.log2 (encIn a).length + 1) =
        cf₁ * (B a + 1) + cf₂ * (B a + 1) + cf₁ * Nat.log2 (encIn a).length +
        cf₂ * Nat.log2 (encIn a).length + 13 * B a + 13 * Nat.log2 (encIn a).length + 13 := by ring
    omega
  omega

/-- Call a 4-unary-argument `ComputableInLogSpace` oracle on four `ComputableInSpace` binary
arguments without charging output length to workspace. -/
theorem its_logSpace4 {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f₁ f₂ f₃ f₄ : α → ℕ} {g : ℕ × (ℕ × (ℕ × (ℕ × α))) → β} {B : α → ℕ}
    (hf₁ : ComputableInSpace f₁ encIn encNat B)
    (hf₂ : ComputableInSpace f₂ encIn encNat B)
    (hf₃ : ComputableInSpace f₃ encIn encNat B)
    (hf₄ : ComputableInSpace f₄ encIn encNat B)
    (hg : ComputableInLogSpace g
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encIn)))) encOut) :
    ∃ t c, ComputableInTimeAndSpace (fun a => g (f₁ a, (f₂ a, (f₃ a, (f₄ a, a))))) encIn encOut t
      fun a => c * (B a + Nat.log2 (encIn a).length + 1) := by
  obtain ⟨t₁, c₁, h₁⟩ := frame_encUnary_its hf₁
  obtain ⟨t₂, c₂, h₂⟩ := frame_encUnary_its hf₂
  obtain ⟨t₃, c₃, h₃⟩ := frame_encUnary_its hf₃
  obtain ⟨t₄, c₄, h₄⟩ := frame_encUnary_its hf₄
  obtain ⟨t₅, c₅, h₅⟩ := ComputableInLogSpace.id (encIn := encIn)
  have h₅' : ComputableInTimeAndSpace (fun a => a) encIn encIn t₅
      fun a => c₅ * ((B a + Nat.log2 (encIn a).length) + 1) :=
    h₅.mono (fun _ => le_rfl) fun a => Nat.mul_le_mul_left c₅ (by omega)
  obtain ⟨t45, c45, h45⟩ := its_append h₄ h₅' (encOut := encPair encUnary encIn)
    (g := fun a => (f₄ a, a)) fun a => by simp [encPair_apply, encBits_apply]
  obtain ⟨t345, c345, h345⟩ := its_append h₃ h45
    (encOut := encPair encUnary (encPair encUnary encIn))
    (g := fun a => (f₃ a, (f₄ a, a))) fun a => by simp [encPair_apply, encBits_apply]
  obtain ⟨t2345, c2345, h2345⟩ := its_append h₂ h345
    (encOut := encPair encUnary (encPair encUnary (encPair encUnary encIn)))
    (g := fun a => (f₂ a, (f₃ a, (f₄ a, a)))) fun a => by simp [encPair_apply, encBits_apply]
  obtain ⟨tp, cp, hp⟩ := its_append h₁ h2345
    (encOut := encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encIn))))
    (g := fun a => (f₁ a, (f₂ a, (f₃ a, (f₄ a, a))))) fun a => by
      simp [encPair_apply, encBits_apply]
  obtain ⟨tg, cg, hg'⟩ := hg
  obtain ⟨cc, hcomp⟩ := ComputableInTimeAndSpace.comp_space hp hg'
  obtain ⟨_, cf₁, _, hfl₁⟩ := hf₁
  obtain ⟨_, cf₂, _, hfl₂⟩ := hf₂
  obtain ⟨_, cf₃, _, hfl₃⟩ := hf₃
  obtain ⟨_, cf₄, _, hfl₄⟩ := hf₄
  refine ⟨_, cc * (cp + cg * (cf₁ + cf₂ + cf₃ + cf₄ + 17) + cf₁ + cf₂ + cf₃ + cf₄ + 21),
    hcomp.mono (fun _ => le_rfl) fun a => ?_⟩
  set N₄ := 2 * f₄ a + 1 + (encIn a).length
  set N₃ := 2 * f₃ a + 1 + N₄
  set N₂ := 2 * f₂ a + 1 + N₃
  set N₁ := 2 * f₁ a + 1 + N₂
  have hlen1 :
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encIn)))
        (f₁ a, (f₂ a, (f₃ a, (f₄ a, a))))).length = N₁ := by
    simp [N₁, N₂, N₃, N₄, encUnary_apply]
  have hlog4 : Nat.log2 N₄ ≤ (encNat (f₄ a)).length + Nat.log2 (encIn a).length + 4 :=
    log2_mul_two_add_le_aux (f₄ a) (encIn a).length
  have hlog3 : Nat.log2 N₃ ≤ (encNat (f₃ a)).length + Nat.log2 N₄ + 4 :=
    log2_mul_two_add_le_aux (f₃ a) N₄
  have hlog2 : Nat.log2 N₂ ≤ (encNat (f₂ a)).length + Nat.log2 N₃ + 4 :=
    log2_mul_two_add_le_aux (f₂ a) N₃
  have hlog1 : Nat.log2 N₁ ≤ (encNat (f₁ a)).length + Nat.log2 N₂ + 4 :=
    log2_mul_two_add_le_aux (f₁ a) N₂
  have hfa₁ := hfl₁ a; have hfa₂ := hfl₂ a; have hfa₃ := hfl₃ a; have hfa₄ := hfl₄ a
  have hA := encNat_succ_len_le_log2 (encIn a).length
  have hB := encNat_succ_len_le_log2
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encIn)))
      (f₁ a, (f₂ a, (f₃ a, (f₄ a, a))))).length
  rw [hlen1] at hB ⊢
  have hsum_cf : (encNat (f₁ a)).length + (encNat (f₂ a)).length + (encNat (f₃ a)).length +
      (encNat (f₄ a)).length ≤ (cf₁ + cf₂ + cf₃ + cf₄) * (B a + 1) := by
    have : (cf₁ + cf₂ + cf₃ + cf₄) * (B a + 1) =
        cf₁ * (B a + 1) + cf₂ * (B a + 1) + cf₃ * (B a + 1) + cf₄ * (B a + 1) := by ring
    omega
  have hlogN1 : Nat.log2 N₁ + 1 ≤
      (cf₁ + cf₂ + cf₃ + cf₄ + 17) * (B a + Nat.log2 (encIn a).length + 1) := by
    have : (cf₁ + cf₂ + cf₃ + cf₄ + 17) * (B a + Nat.log2 (encIn a).length + 1) =
        (cf₁ + cf₂ + cf₃ + cf₄) * (B a + 1) + (cf₁ + cf₂ + cf₃ + cf₄) * Nat.log2 (encIn a).length +
        17 * B a + 17 * Nat.log2 (encIn a).length + 17 := by ring
    omega
  have hcg : cg * (Nat.log2 N₁ + 1) ≤
      cg * (cf₁ + cf₂ + cf₃ + cf₄ + 17) * (B a + Nat.log2 (encIn a).length + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cg hlogN1
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left cc ?_
  have hr : (cp + cg * (cf₁ + cf₂ + cf₃ + cf₄ + 17) + cf₁ + cf₂ + cf₃ + cf₄ + 21) *
        (B a + Nat.log2 (encIn a).length + 1) =
      cp * (B a + Nat.log2 (encIn a).length + 1) +
      cg * (cf₁ + cf₂ + cf₃ + cf₄ + 17) * (B a + Nat.log2 (encIn a).length + 1) +
      (cf₁ + cf₂ + cf₃ + cf₄ + 21) * (B a + Nat.log2 (encIn a).length + 1) := by ring
  have hrest : (encNat ((encIn a).length + 1)).length + (encNat (N₁ + 1)).length + 1 ≤
      (cf₁ + cf₂ + cf₃ + cf₄ + 21) * (B a + Nat.log2 (encIn a).length + 1) := by
    have : (cf₁ + cf₂ + cf₃ + cf₄ + 21) * (B a + Nat.log2 (encIn a).length + 1) =
        (cf₁ + cf₂ + cf₃ + cf₄) * (B a + 1) + (cf₁ + cf₂ + cf₃ + cf₄) * Nat.log2 (encIn a).length +
        21 * B a + 21 * Nat.log2 (encIn a).length + 21 := by ring
    omega
  omega

private theorem inSpace_of_logSpace_scale {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {hfn : α → β} {B : α → ℕ} {cout clog : ℕ}
    (hspec : ∃ (t : α → ℕ) (c : ℕ), ComputableInTimeAndSpace hfn encIn encOut t
      (fun a => c * (B a + Nat.log2 (encIn a).length + 1)))
    (hlog : ∀ a, Nat.log2 (encIn a).length ≤ clog * (B a + 1))
    (hout : ∀ a, (encOut (hfn a)).length ≤ cout * (B a + 1)) :
    ComputableInSpace hfn encIn encOut B := by
  obtain ⟨t, c, h⟩ := hspec
  refine ⟨t, max (c * (clog + 1)) cout, h.mono (fun _ => le_rfl) fun a => ?_,
    fun a => (hout a).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
  have h1 := hlog a
  have h2 : c * (B a + Nat.log2 (encIn a).length + 1) ≤ c * (clog + 1) * (B a + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (by nlinarith)
  exact h2.trans (Nat.mul_le_mul_right _ (le_max_left _ _))

/-- Upgrade `its_logSpace1` to `ComputableInSpace` when output length is linearly bounded. -/
theorem inSpace_of_logSpace1 {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → ℕ} {g : ℕ × α → β} {B : α → ℕ} {cout clog : ℕ}
    (hf : ComputableInSpace f encIn encNat B)
    (hg : ComputableInLogSpace g (encPair encUnary encIn) encOut)
    (hlog : ∀ a, Nat.log2 (encIn a).length ≤ clog * (B a + 1))
    (hout : ∀ a, (encOut (g (f a, a))).length ≤ cout * (B a + 1)) :
    ComputableInSpace (fun a => g (f a, a)) encIn encOut B :=
  inSpace_of_logSpace_scale (its_logSpace1 hf hg) hlog hout

/-- Upgrade `its_logSpace2` to `ComputableInSpace` when output length is linearly bounded. -/
theorem inSpace_of_logSpace2 {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f₁ f₂ : α → ℕ} {g : ℕ × (ℕ × α) → β} {B : α → ℕ} {cout clog : ℕ}
    (hf₁ : ComputableInSpace f₁ encIn encNat B)
    (hf₂ : ComputableInSpace f₂ encIn encNat B)
    (hg : ComputableInLogSpace g (encPair encUnary (encPair encUnary encIn)) encOut)
    (hlog : ∀ a, Nat.log2 (encIn a).length ≤ clog * (B a + 1))
    (hout : ∀ a, (encOut (g (f₁ a, (f₂ a, a)))).length ≤ cout * (B a + 1)) :
    ComputableInSpace (fun a => g (f₁ a, (f₂ a, a))) encIn encOut B :=
  inSpace_of_logSpace_scale (its_logSpace2 hf₁ hf₂ hg) hlog hout

/-- Upgrade `its_logSpace4` to `ComputableInSpace` when output length is linearly bounded. -/
theorem inSpace_of_logSpace4 {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f₁ f₂ f₃ f₄ : α → ℕ} {g : ℕ × (ℕ × (ℕ × (ℕ × α))) → β} {B : α → ℕ} {cout clog : ℕ}
    (hf₁ : ComputableInSpace f₁ encIn encNat B)
    (hf₂ : ComputableInSpace f₂ encIn encNat B)
    (hf₃ : ComputableInSpace f₃ encIn encNat B)
    (hf₄ : ComputableInSpace f₄ encIn encNat B)
    (hg : ComputableInLogSpace g
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encIn)))) encOut)
    (hlog : ∀ a, Nat.log2 (encIn a).length ≤ clog * (B a + 1))
    (hout : ∀ a, (encOut (g (f₁ a, (f₂ a, (f₃ a, (f₄ a, a)))))).length ≤ cout * (B a + 1)) :
    ComputableInSpace (fun a => g (f₁ a, (f₂ a, (f₃ a, (f₄ a, a))))) encIn encOut B :=
  inSpace_of_logSpace_scale (its_logSpace4 hf₁ hf₂ hf₃ hf₄ hg) hlog hout

/-! ### `ComputableInSpace` Boolean, bit, and power-of-two helpers -/

theorem budget_boolNot {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) :
    ComputableInSpace (fun x => !a x) encIn encBool Bs :=
  (ComputableInSpace.budget_ite ha (ComputableInSpace.budget_const false)
    (ComputableInSpace.budget_const true)).of_enc_eq fun x => by cases a x <;> rfl

theorem budget_boolAnd {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  (ComputableInSpace.budget_ite ha hb (ComputableInSpace.budget_const false)).of_enc_eq fun x => by
    cases a x <;> rfl

theorem budget_boolOr {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x || b x) encIn encBool Bs :=
  (ComputableInSpace.budget_ite ha (ComputableInSpace.budget_const true) hb).of_enc_eq fun x => by
    cases a x <;> rfl

theorem budget_boolEq {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → Bool}
    (ha : ComputableInSpace a encIn encBool Bs) (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x == b x) encIn encBool Bs :=
  (ComputableInSpace.budget_ite ha hb (budget_boolNot hb)).of_enc_eq fun x => by
    cases a x <;> cases b x <;> rfl

theorem budget_natLe {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {a b : α → ℕ}
    (ha : ComputableInSpace a encIn encNat Bs) (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => decide (a x ≤ b x)) encIn encBool Bs :=
  (budget_boolNot (ComputableInSpace.budget_natLt hb ha)).of_enc_eq fun x =>
    congrArg encBool (Bool.eq_iff_iff.2 (by simp))

/-- Bit test `mask.testBit t` in `ComputableInSpace`. -/
theorem budget_testBit {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {fmask ft : α → ℕ} (hmask : ComputableInSpace fmask encIn encNat Bs)
    (ht : ComputableInSpace ft encIn encNat Bs) :
    ComputableInSpace (fun x => (fmask x).testBit (ft x)) encIn encBool Bs := by
  have hstep : ComputableInSpace (fun n : ℕ => n / 2) encNat encNat fun n => (encNat n).length :=
    ComputableInSpace.budget_natDiv (ComputableInSpace.budget_id (.refl _))
      (ComputableInSpace.budget_const 2)
  have hdiv_iter : ∀ k m : ℕ, (fun n => n / 2)^[k] m = m / 2 ^ k := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, ← pow_succ]
  have ⟨_, cm, _, hml⟩ := hmask
  have hiter : ComputableInSpace (fun x => (fun n => n / 2)^[ft x] (fmask x)) encIn encNat Bs :=
    ComputableInSpace.budget_iterate ht hmask hstep
      (B := fun x => (encNat (fmask x)).length)
      (fun x k _ => by
        rw [hdiv_iter]
        exact encNat_len_mono (Nat.div_le_self _ _))
      ⟨cm, fun x => hml x⟩
  have hmod := ComputableInSpace.budget_natEq
    (ComputableInSpace.budget_natMod hiter (ComputableInSpace.budget_const 2))
    (ComputableInSpace.budget_const 1)
  refine hmod.of_enc_eq fun x => congrArg encBool ?_
  rw [hdiv_iter, Nat.testBit_eq_decide_div_mod_eq]

/-- Power of two `2 ^ (fm x)` in `ComputableInSpace` whenever `fm x ≤ c * (Bs x + 1)`. -/
theorem budget_twoPow {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {fm : α → ℕ} {cm : ℕ}
    (hm : ComputableInSpace fm encIn encNat Bs) (hb : ∀ x, fm x ≤ cm * (Bs x + 1)) :
    ComputableInSpace (fun x => 2 ^ fm x) encIn encNat Bs := by
  have hstep : ComputableInSpace (fun n : ℕ => n + n) encNat encNat fun n => (encNat n).length :=
    ComputableInSpace.budget_natAdd (ComputableInSpace.budget_id (.refl _))
      (ComputableInSpace.budget_id (.refl _))
  have hpow : ∀ k : ℕ, (fun n => n + n)^[k] 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ]; ring
  have hiter := ComputableInSpace.budget_iterate hm (ComputableInSpace.budget_const 1) hstep
    (B := fun x => fm x + 1)
    (fun x k hk => by rw [hpow, encNat_two_pow_len]; omega)
    ⟨cm + 1, fun x => by have := hb x; nlinarith⟩
  exact hiter.of_enc_eq fun x => congrArg encNat (hpow (fm x)).symm

/-! ### Logspace token accessors and parameter-length bounds -/

/-- Compact tag `0..7` of a `QFToken`. -/
@[expose] def tokTag : QFToken → ℕ
  | Sum.inl 0 => 0
  | Sum.inl 1 => 1
  | Sum.inl 2 => 2
  | Sum.inl 3 => 3
  | Sum.inl 4 => 4
  | Sum.inl _ => 5
  | Sum.inr (Sum.inl _) => 6
  | Sum.inr (Sum.inr _) => 7

theorem tokTag_inl0 : tokTag (Sum.inl 0) = 0 := rfl
theorem tokTag_inl1 : tokTag (Sum.inl 1) = 1 := rfl
theorem tokTag_inl2 : tokTag (Sum.inl 2) = 2 := rfl
theorem tokTag_inl3 : tokTag (Sum.inl 3) = 3 := rfl
theorem tokTag_inl4 : tokTag (Sum.inl 4) = 4 := rfl
theorem tokTag_eq (p : ℕ × ℕ) : tokTag (Sum.inr (Sum.inl p)) = 6 := rfl
theorem tokTag_rel (p : ℕ × List ℕ) : tokTag (Sum.inr (Sum.inr p)) = 7 := rfl

/-- Arity of a `QFToken` (`(tokVars tok).length`). -/
@[expose] def tokArity (tok : QFToken) : ℕ := (tokVars tok).length

theorem tokArity_eq (tok : QFToken) :
    tokArity tok = ((tokVars tok).length) := rfl

/-- Relation index of a `QFToken` (`0` for non-relation tokens). -/
@[expose] def tokRel : QFToken → ℕ
  | Sum.inr (Sum.inr (r, _)) => r
  | _ => 0

theorem tokRel_inl (c : ℕ) : tokRel (Sum.inl c) = 0 := rfl
theorem tokRel_eq (p : ℕ × ℕ) : tokRel (Sum.inr (Sum.inl p)) = 0 := rfl
theorem tokRel_rel (r : ℕ) (xs : List ℕ) : tokRel (Sum.inr (Sum.inr (r, xs))) = r := rfl

/-- First variable of a `QFToken` (`0` if none). -/
@[expose] def tokVar0 (tok : QFToken) : ℕ := (tokVars tok).getD 0 0

theorem tokVar0_eq (tok : QFToken) :
    tokVar0 tok = ((tokVars tok).getD 0 0) := rfl

/-- Second variable of a `QFToken` (`0` if fewer than 2). -/
@[expose] def tokVar1 (tok : QFToken) : ℕ := (tokVars tok).getD 1 0

theorem tokVar1_eq (tok : QFToken) :
    tokVar1 tok = ((tokVars tok).getD 1 0) := rfl

theorem logSpace_tokTag : ComputableInLogSpace tokTag encQFToken encNat := by
  have hL : ComputableInLogSpace (fun n : ℕ =>
      match n with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5)
      encNat encNat := by
    have hmin := logSpace_minDepthLen ComputableInLogSpace.id
      (ComputableInLogSpace.const (encMid := encUnary) 5)
    have hbm := (ComputableInLogSpace.unaryBoundedMap (encOut := encNat) 5
      (fun n => match n with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5)).comp hmin
    refine hbm.congr_fun fun n => ?_
    dsimp only [Function.comp_apply]
    match n with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | n + 5 =>
      have h1 : min (n + 5) 5 = 5 := Nat.min_eq_right (by omega)
      rw [h1, Nat.min_self]; rfl
  exact (logSpace_sumElim hL
    (logSpace_sumElim (ComputableInLogSpace.const 6)
      (ComputableInLogSpace.const 7))).congr_fun fun tok => by
    cases tok with
    | inl n => cases n with | zero => rfl | succ n => cases n with | zero => rfl | succ n =>
      cases n with | zero => rfl | succ n => cases n with | zero => rfl | succ n =>
        cases n with | zero => rfl | succ n => rfl
    | inr s => cases s <;> rfl

theorem logSpace_tokVars : ComputableInLogSpace tokVars encQFToken (encList encNat) :=
  (logSpace_sumElim (ComputableInLogSpace.const [])
    (logSpace_sumElim
      (ComputableInLogSpace.listCons (ComputableInLogSpace.fst encNat encNat)
        (ComputableInLogSpace.listSingleton.comp (ComputableInLogSpace.snd encNat encNat)))
      (ComputableInLogSpace.snd encNat (encList encNat)))).congr_fun fun tok => by
    cases tok with | inl _ => rfl | inr s => cases s <;> rfl

theorem logSpace_tokArity : ComputableInLogSpace tokArity encQFToken encNat :=
  ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.listLength.comp logSpace_tokVars)

theorem logSpace_tokRel : ComputableInLogSpace tokRel encQFToken encNat :=
  (logSpace_sumElim (ComputableInLogSpace.const 0)
    (logSpace_sumElim (ComputableInLogSpace.const 0)
      (ComputableInLogSpace.fst encNat (encList encNat)))).congr_fun fun tok => by
    cases tok with | inl _ => rfl | inr s => cases s <;> rfl

theorem logSpace_tokVar0 : ComputableInLogSpace tokVar0 encQFToken encNat :=
  logSpace_getD logSpace_tokVars (ComputableInLogSpace.const (encMid := encUnary) 0) 0

theorem logSpace_tokVar1 : ComputableInLogSpace tokVar1 encQFToken encNat :=
  logSpace_getD logSpace_tokVars (ComputableInLogSpace.const (encMid := encUnary) 1) 0

private theorem encList_elem_len_le {α : Type} {enc : α ↪ List Bool} :
    ∀ {l : List α} {x : α}, x ∈ l → (enc x).length ≤ (encList enc l).length
  | [], _, h => False.elim (List.not_mem_nil h)
  | y :: ys, x, h => by
    rw [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.1 h with rfl | hmem
    · omega
    · have := encList_elem_len_le (enc := enc) hmem; omega

private theorem encList_len_ge_length {α : Type} {enc : α ↪ List Bool} :
    ∀ l : List α, l.length ≤ (encList enc l).length
  | [] => by simp [encList]
  | x :: xs => by
    rw [encList_cons, List.length_append, length_frame]
    have := encList_len_ge_length (enc := enc) xs; simp; omega

private theorem encList_toks_le_param (I : ForestFOMCInstance) :
    (encList encQFToken I.sentence.matrix.toTokens).length ≤ I.param := by
  change (encQFFormula I.sentence.matrix).length ≤
    (encPair encUnary encQFFormula (I.sentence.blocks, I.sentence.matrix)).length
  rw [length_encPair]
  exact Nat.le_add_left _ _

private theorem tok_len_le_param (I : ForestFOMCInstance) (t : ℕ) :
    (encQFToken (I.sentence.matrix.toTokens.getD t (Sum.inl 0))).length ≤ I.param + 3 := by
  by_cases ht : t < I.sentence.matrix.toTokens.length
  · rw [List.getD_eq_getElem _ _ ht]
    have h1 := encList_elem_len_le (enc := encQFToken) (List.getElem_mem ht)
    have h2 := encList_toks_le_param I
    omega
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ht)]
    simp [encQFToken_eq, encSum_inl, encNat_apply]

theorem toks_length_le_param (I : ForestFOMCInstance) :
    I.sentence.matrix.toTokens.length ≤ I.param :=
  (encList_len_ge_length (enc := encQFToken) I.sentence.matrix.toTokens).trans
    (encList_toks_le_param I)

theorem tok_fields_len_le (I : ForestFOMCInstance) (t : ℕ) :
    let tok := I.sentence.matrix.toTokens.getD t (Sum.inl 0)
    (encNat (tokTag tok)).length ≤ 3 ∧
    (encNat (tokArity tok)).length ≤ I.param + 5 ∧
    (encNat (tokRel tok)).length ≤ I.param + 5 ∧
    (encNat (tokVar0 tok)).length ≤ I.param + 5 ∧
    (encNat (tokVar1 tok)).length ≤ I.param + 5 := by
  have htok := tok_len_le_param I t
  generalize I.sentence.matrix.toTokens.getD t (Sum.inl 0) = tok at htok ⊢
  have htag : (encNat (tokTag tok)).length ≤ 3 := by
    have hle : tokTag tok ≤ 7 := by
      cases tok with
      | inl n => cases n with | zero => simp [tokTag] | succ n =>
        cases n with | zero => simp [tokTag] | succ n =>
        cases n with | zero => simp [tokTag] | succ n =>
        cases n with | zero => simp [tokTag] | succ n =>
        cases n with | zero => simp [tokTag] | succ n => simp [tokTag]
      | inr s => cases s <;> simp [tokTag]
    exact (encNat_len_mono hle).trans (by decide)
  cases tok with
  | inl n =>
    refine ⟨htag, ?_, ?_, ?_, ?_⟩ <;>
      simp [tokArity, tokRel, tokVar0, tokVar1, tokVars_inl, encNat_apply]
  | inr s =>
    cases s with
    | inl xy =>
      rcases xy with ⟨x, y⟩
      simp only [encQFToken_eq, encSum_inr, encSum_inl, List.length_cons, length_encPair] at htok
      refine ⟨htag, ?_, ?_, ?_, ?_⟩
      · have : (encNat (tokArity (.inr (.inl (x, y))))).length = 2 := by
          simp only [tokArity, tokVars_eq, List.length_cons, List.length_nil, encNat_apply]; decide
        omega
      · simp [tokRel, encNat_apply]
      · simp only [tokVar0, tokVars_eq, List.getD_cons_zero]; omega
      · simp only [tokVar1, tokVars_eq, List.getD_cons_succ, List.getD_cons_zero]; omega
    | inr rxs =>
      rcases rxs with ⟨r, xs⟩
      simp only [encQFToken_eq, encSum_inr, List.length_cons, length_encPair] at htok
      refine ⟨htag, ?_, ?_, ?_, ?_⟩
      · have h1 : tokArity (.inr (.inr (r, xs))) ≤ (encList encNat xs).length := by
          simpa [tokArity, tokVars_rel] using encList_len_ge_length (enc := encNat) xs
        have h2 := encNat_len_le_self (tokArity (.inr (.inr (r, xs))))
        omega
      · simp only [tokRel]; omega
      · cases xs with
        | nil => simp [tokVar0, tokVars_rel, encNat_apply]
        | cons v vs =>
          have h1 : (encNat v).length ≤ (encList encNat (v :: vs)).length :=
            encList_elem_len_le (enc := encNat) List.mem_cons_self
          simp only [tokVar0, tokVars_rel, List.getD_cons_zero]; omega
      · cases xs with
        | nil => simp [tokVar1, tokVars_rel, encNat_apply]
        | cons v₁ vs =>
          cases vs with
          | nil => simp [tokVar1, tokVars_rel, encNat_apply]
          | cons v₂ vs' =>
            have h1 : (encNat v₂).length ≤ (encList encNat (v₁ :: v₂ :: vs')).length :=
              encList_elem_len_le (enc := encNat) (List.mem_cons_of_mem _ List.mem_cons_self)
            simp only [tokVar1, tokVars_rel, List.getD_cons_succ, List.getD_cons_zero]; omega

/-! ### Token-index logspace queries on `ForestFOMCInstance` -/

private theorem logSpace_getTokAt :
    ComputableInLogSpace
      (fun p : ℕ × ForestFOMCInstance => p.2.sentence.matrix.toTokens.getD p.1 (Sum.inl 0))
      (encPair encUnary encForestFOMC) encQFToken :=
  logSpace_getD ((logSpace_sentToks.comp logSpace_instSent).comp
    (ComputableInLogSpace.snd encUnary encForestFOMC))
    (ComputableInLogSpace.fst encUnary encForestFOMC) (Sum.inl 0)

theorem logSpace_instTokTag :
    ComputableInLogSpace
      (fun p : ℕ × ForestFOMCInstance => tokTag (p.2.sentence.matrix.toTokens.getD p.1 (Sum.inl 0)))
      (encPair encUnary encForestFOMC) encNat :=
  logSpace_tokTag.comp logSpace_getTokAt

theorem logSpace_instTokArity :
    ComputableInLogSpace
      (fun p : ℕ × ForestFOMCInstance =>
        tokArity (p.2.sentence.matrix.toTokens.getD p.1 (Sum.inl 0)))
      (encPair encUnary encForestFOMC) encNat :=
  logSpace_tokArity.comp logSpace_getTokAt

theorem logSpace_instTokRel :
    ComputableInLogSpace
      (fun p : ℕ × ForestFOMCInstance => tokRel (p.2.sentence.matrix.toTokens.getD p.1 (Sum.inl 0)))
      (encPair encUnary encForestFOMC) encNat :=
  logSpace_tokRel.comp logSpace_getTokAt

theorem logSpace_instTokVar0 :
    ComputableInLogSpace
      (fun p : ℕ × ForestFOMCInstance =>
        tokVar0 (p.2.sentence.matrix.toTokens.getD p.1 (Sum.inl 0)))
      (encPair encUnary encForestFOMC) encNat :=
  logSpace_tokVar0.comp logSpace_getTokAt

theorem logSpace_instTokVar1 :
    ComputableInLogSpace
      (fun p : ℕ × ForestFOMCInstance =>
        tokVar1 (p.2.sentence.matrix.toTokens.getD p.1 (Sum.inl 0)))
      (encPair encUnary encForestFOMC) encNat :=
  logSpace_tokVar1.comp logSpace_getTokAt

/-- Logspace equality oracle with flattened unary args `(i₁, (i₂, I))`. -/
theorem logSpace_instEqUnivAt :
    ComputableInLogSpace
      (fun p : ℕ × (ℕ × ForestFOMCInstance) =>
        decide (p.2.2.struct.univ.getD p.1 0 = p.2.2.struct.univ.getD p.2.1 0))
      (encPair encUnary (encPair encUnary encForestFOMC)) encBool := by
  have hi1 := ComputableInLogSpace.fst encUnary (encPair encUnary encForestFOMC)
  have hrest := ComputableInLogSpace.snd encUnary (encPair encUnary encForestFOMC)
  have hi2 := (ComputableInLogSpace.fst encUnary encForestFOMC).comp hrest
  have hA := logSpace_instStruct.comp ((ComputableInLogSpace.snd encUnary encForestFOMC).comp hrest)
  exact logSpace_eqUnivAt.comp (ComputableInLogSpace.pair hA (ComputableInLogSpace.pair hi1 hi2))

/-- Logspace relational oracle for arities `≤ 2` with flattened unary args
`(r, (ar, (i₁, (i₂, I))))`. -/
theorem logSpace_instHoldsAt2 :
    ComputableInLogSpace
      (fun p : ℕ × (ℕ × (ℕ × (ℕ × ForestFOMCInstance))) =>
        let A := p.2.2.2.2.struct
        let r := p.1; let ar := p.2.1; let i₁ := p.2.2.1; let i₂ := p.2.2.2.1
        if ar = 0 then decide ([] ∈ A.rels.getD r [])
        else if ar = 1 then decide ([A.univ.getD i₁ 0] ∈ A.rels.getD r [])
        else decide ([A.univ.getD i₁ 0, A.univ.getD i₂ 0] ∈ A.rels.getD r []))
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encForestFOMC))))
      encBool := by
  let enc1 := encPair encUnary encForestFOMC
  let enc2 := encPair encUnary enc1
  let enc3 := encPair encUnary enc2
  have hr := ComputableInLogSpace.fst encUnary enc3
  have h1 := ComputableInLogSpace.snd encUnary enc3
  have har := (ComputableInLogSpace.fst encUnary enc2).comp h1
  have h2 := (ComputableInLogSpace.snd encUnary enc2).comp h1
  have hi1 := (ComputableInLogSpace.fst encUnary enc1).comp h2
  have h3 := (ComputableInLogSpace.snd encUnary enc1).comp h2
  have hi2 := (ComputableInLogSpace.fst encUnary encForestFOMC).comp h3
  have hA := logSpace_instStruct.comp ((ComputableInLogSpace.snd encUnary encForestFOMC).comp h3)
  exact logSpace_holdsAt2.comp
    (ComputableInLogSpace.pair hA
      (ComputableInLogSpace.pair (ComputableInLogSpace.pair hr har)
        (ComputableInLogSpace.pair hi1 hi2)))

/-! ### `ComputableInSpace` evaluation of `evalToksRev` and `evalClosedSentence` -/

/-- Step `stepMaskToken` using only the compact tag `0..7` and truth bit. -/
private def stepTagToken (tag : ℕ) (bit : Bool) (stk : List Bool) : List Bool :=
  if tag = 0 then true :: stk
  else if tag = 1 then false :: stk
  else if tag = 2 then (if stk.isEmpty then [] else (!stk.headD false) :: stk.tail)
  else if tag = 3 then
    (if stk.isEmpty || stk.tail.isEmpty then []
     else (stk.headD false && stk.tail.headD false) :: stk.tail.tail)
  else if tag = 4 then
    (if stk.isEmpty || stk.tail.isEmpty then []
     else (stk.headD false || stk.tail.headD false) :: stk.tail.tail)
  else if tag = 5 then stk
  else bit :: stk

private theorem stepTagToken_eq (tok : QFToken) (bit : Bool) (stk : List Bool) :
    stepTagToken (tokTag tok) bit stk = stepMaskToken tok bit stk := by
  cases tok with
  | inl n =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => cases stk <;> rfl
    | 3 => cases stk with | nil => rfl | cons a tl => cases tl <;> rfl
    | 4 => cases stk with | nil => rfl | cons a tl => cases tl <;> rfl
    | n + 5 => rfl
  | inr s => cases s <;> rfl

private theorem log2_pair_bound (n m : ℕ) : Nat.log2 (2 * n + 1 + m) ≤ n + Nat.log2 m + 3 := by
  have h1 := log2_add_le_aux (2 * n + 1) m
  have h3_all : ∀ k : ℕ, 2 * k + 1 < 2 ^ (k + 2) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hp : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) * 2 := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
      have h2le : 4 ≤ 2 ^ (k + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using this
      omega
  have h2 : Nat.log2 (2 * n + 1) ≤ n + 2 :=
    Nat.le_of_lt ((Nat.log2_lt (by omega : 2 * n + 1 ≠ 0)).2 (h3_all n))
  omega

/-- Upgrade a `ComputableInLogSpace` function to `ComputableInSpace` under linear log-input and
output-length bounds. -/
theorem inSpace_of_logSpace {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {Bs : α → ℕ} {clog cout : ℕ}
    (hf : ComputableInLogSpace f encIn encOut)
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ clog * (Bs x + 1))
    (hout : ∀ x, (encOut (f x)).length ≤ cout * (Bs x + 1)) :
    ComputableInSpace f encIn encOut Bs := by
  obtain ⟨t, c, htm⟩ := hf
  refine ⟨t, max (c * (clog + 1)) cout, htm.mono (fun _ => le_rfl) fun x => ?_,
    fun x => (hout x).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
  have h1 := hlog x
  have h2 : c * (Nat.log2 (encIn x).length + 1) ≤ c * (clog + 1) * (Bs x + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (by nlinarith)
  exact h2.trans (Nat.mul_le_mul_right _ (le_max_left _ _))

/-- Compose a `ComputableInLogSpace` projection/preprocessing map with a `ComputableInSpace`
computation when budgets and input/mid log-lengths are linearly bounded in `Bs`. -/
theorem inSpace_comp_logSpace {α β γ : Type}
    {encIn : α ↪ List Bool} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {g : α → β} {f : β → γ} {Bf : β → ℕ} {Bs : α → ℕ} {cB : ℕ}
    (hg : ComputableInLogSpace g encIn encMid)
    (hf : ComputableInSpace f encMid encOut Bf)
    (hlogIn : ∀ x, Nat.log2 (encIn x).length ≤ cB * (Bs x + 1))
    (hlogMid : ∀ x, Nat.log2 (encMid (g x)).length ≤ cB * (Bs x + 1))
    (hBf : ∀ x, Bf (g x) ≤ cB * (Bs x + 1)) :
    ComputableInSpace (f ∘ g) encIn encOut Bs := by
  obtain ⟨tg, cg, htg⟩ := hg
  obtain ⟨tf, cf, htf, hfl⟩ := hf
  obtain ⟨cc, hcomp⟩ := ComputableInTimeAndSpace.comp_space htg htf
  refine ⟨_, max (cc * (cg * (cB + 1) + cf * (cB + 1) + 2 * cB + 5)) (cf * (cB + 1)),
    hcomp.mono (fun _ => le_rfl) fun x => ?_, fun x => ?_⟩
  · have h1 := hlogIn x
    have h2 := hlogMid x
    have h3 := hBf x
    have hA := encNat_succ_len_le_log2 (encIn x).length
    have hB := encNat_succ_len_le_log2 (encMid (g x)).length
    have hcg : cg * (Nat.log2 (encIn x).length + 1) ≤ cg * (cB + 1) * (Bs x + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cg (by nlinarith)
    have hcf : cf * (Bf (g x) + 1) ≤ cf * (cB + 1) * (Bs x + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cf (by nlinarith)
    have htot : cc * (cg * (Nat.log2 (encIn x).length + 1) + cf * (Bf (g x) + 1) +
        (encNat ((encIn x).length + 1)).length + (encNat ((encMid (g x)).length + 1)).length + 1) ≤
        cc * (cg * (cB + 1) + cf * (cB + 1) + 2 * cB + 5) * (Bs x + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cc (by nlinarith)
    exact htot.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · have h3 := hBf x
    have hcf : cf * (Bf (g x) + 1) ≤ cf * (cB + 1) * (Bs x + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cf (by nlinarith)
    exact (hfl (g x)).trans (hcf.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))

/-- `evalToksRev` in `ComputableInSpace` for arbitrary `(I, mask)` with budget
`Bs x ≥ I.param + Nat.log2 |enc x|`. -/
theorem inSpace_evalToksRev {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {fI : α → ForestFOMCInstance} {fmask : α → ℕ} {cB : ℕ}
    (hI : ComputableInLogSpace fI encIn encForestFOMC)
    (hmask : ComputableInSpace fmask encIn encNat Bs)
    (hparam : ∀ x, (fI x).param ≤ cB * (Bs x + 1))
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ cB * (Bs x + 1)) :
    ComputableInSpace (fun x => evalToksRev (fI x).sentence.matrix.toTokens (fmask x))
      encIn encBool Bs := by
  let encR := encPair encNat (encList encBool)
  let encP := encPair encR encIn
  let Bp : (ℕ × List Bool) × α → ℕ := fun p => (encR p.1).length + Bs p.2 + 1
  have hlogP (p : (ℕ × List Bool) × α) : Nat.log2 (encP p).length ≤ (cB + 3) * (Bp p + 1) := by
    have h1 := log2_pair_bound (encR p.1).length (encIn p.2).length
    have h2 := hlog p.2
    simp only [encP, length_encPair, Bp]
    nlinarith
  have hm_sp : ComputableInSpace (fun p : (ℕ × List Bool) × α =>
      (fI p.2).sentence.matrix.toTokens.length) encP encNat Bp :=
    inSpace_of_logSpace
      ((ComputableInLogSpace.unaryToBinary
        ((ComputableInLogSpace.listLength.comp (logSpace_sentToks.comp logSpace_instSent)).comp
          hI)).comp (ComputableInLogSpace.snd encR encIn))
      hlogP (cout := cB + 1) fun p => by
        have h1 := toks_length_le_param (fI p.2)
        have h2 := hparam p.2
        have h3 := encNat_len_le_self (fI p.2).sentence.matrix.toTokens.length
        dsimp only [Function.comp_apply, Bp]; nlinarith
  have hstep_r : ComputableInSpace (fun p : (ℕ × List Bool) × α => p.1.1) encP encNat Bp :=
    inSpace_of_logSpace
      ((ComputableInLogSpace.fst encNat (encList encBool)).comp
        (ComputableInLogSpace.fst encR encIn))
      hlogP (cout := 1) fun p => by simp [encR, Bp]; omega
  have hstk_r : ComputableInSpace (fun p : (ℕ × List Bool) × α => p.1.2)
      encP (encList encBool) Bp :=
    inSpace_of_logSpace
      ((ComputableInLogSpace.snd encNat (encList encBool)).comp
        (ComputableInLogSpace.fst encR encIn))
      hlogP (cout := 1) fun p => by simp [encR, Bp]; omega
  have hmask_p : ComputableInSpace (fun p : (ℕ × List Bool) × α => fmask p.2) encP encNat Bp :=
    inSpace_comp_logSpace (ComputableInLogSpace.snd encR encIn) hmask (cB := cB + 3) hlogP
      (fun p => (hlog p.2).trans (by dsimp only [Bp]; nlinarith))
      (fun p => by dsimp only [Bp]; nlinarith)
  have hidx := ComputableInSpace.budget_natSub
    (ComputableInSpace.budget_natSub hm_sp (ComputableInSpace.budget_const 1)) hstep_r
  have htag_log : ComputableInLogSpace
      (fun q : ℕ × ((ℕ × List Bool) × α) =>
        tokTag ((fI q.2.2).sentence.matrix.toTokens.getD q.1 (Sum.inl 0)))
      (encPair encUnary encP) encNat :=
    logSpace_instTokTag.comp
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst encUnary encP)
        (hI.comp ((ComputableInLogSpace.snd encR encIn).comp
          (ComputableInLogSpace.snd encUnary encP))))
  have htag : ComputableInSpace
      (fun p : (ℕ × List Bool) × α =>
        tokTag ((fI p.2).sentence.matrix.toTokens.getD
          ((fI p.2).sentence.matrix.toTokens.length - 1 - p.1.1) (Sum.inl 0)))
      encP encNat Bp :=
    inSpace_of_logSpace1 hidx htag_log hlogP (cout := 3) fun p => by
      dsimp only [Function.comp_apply]
      have h1 := (tok_fields_len_le (fI p.2)
        ((fI p.2).sentence.matrix.toTokens.length - 1 - p.1.1)).1
      omega
  have hbit := budget_testBit hmask_p hidx
  have hst_empty := ComputableInSpace.budget_isEmpty hstk_r
  have hst_hd := ComputableInSpace.budget_headD false hstk_r
  have hst_tl := ComputableInSpace.budget_tail hstk_r
  have hst_tl_empty := ComputableInSpace.budget_isEmpty hst_tl
  have hst_tl_hd := ComputableInSpace.budget_headD false hst_tl
  have hst_tl_tl := ComputableInSpace.budget_tail hst_tl
  have hnextStk : ComputableInSpace
      (fun p : (ℕ × List Bool) × α =>
        stepTagToken
          (tokTag ((fI p.2).sentence.matrix.toTokens.getD
            ((fI p.2).sentence.matrix.toTokens.length - 1 - p.1.1) (Sum.inl 0)))
          ((fmask p.2).testBit ((fI p.2).sentence.matrix.toTokens.length - 1 - p.1.1))
          p.1.2)
      encP (encList encBool) Bp := by
    refine (ComputableInSpace.budget_ite
      (ComputableInSpace.budget_natEq htag (ComputableInSpace.budget_const 0))
      (ComputableInSpace.budget_cons (ComputableInSpace.budget_const true) hstk_r)
      (ComputableInSpace.budget_ite
        (ComputableInSpace.budget_natEq htag (ComputableInSpace.budget_const 1))
        (ComputableInSpace.budget_cons (ComputableInSpace.budget_const false) hstk_r)
        (ComputableInSpace.budget_ite
          (ComputableInSpace.budget_natEq htag (ComputableInSpace.budget_const 2))
          (ComputableInSpace.budget_ite hst_empty (ComputableInSpace.budget_const [])
            (ComputableInSpace.budget_cons (budget_boolNot hst_hd) hst_tl))
          (ComputableInSpace.budget_ite
            (ComputableInSpace.budget_natEq htag (ComputableInSpace.budget_const 3))
            (ComputableInSpace.budget_ite (budget_boolOr hst_empty hst_tl_empty)
              (ComputableInSpace.budget_const [])
              (ComputableInSpace.budget_cons (budget_boolAnd hst_hd hst_tl_hd) hst_tl_tl))
            (ComputableInSpace.budget_ite
              (ComputableInSpace.budget_natEq htag (ComputableInSpace.budget_const 4))
              (ComputableInSpace.budget_ite (budget_boolOr hst_empty hst_tl_empty)
                (ComputableInSpace.budget_const [])
                (ComputableInSpace.budget_cons (budget_boolOr hst_hd hst_tl_hd) hst_tl_tl))
              (ComputableInSpace.budget_ite
                (ComputableInSpace.budget_natEq htag (ComputableInSpace.budget_const 5))
                hstk_r
                (ComputableInSpace.budget_cons hbit hstk_r))))))).of_enc_eq fun p => ?_
    congr 1; unfold stepTagToken; simp only [decide_eq_true_eq]
  let stepFn : (ℕ × List Bool) × α → Option (ℕ × List Bool) := fun p =>
    if p.1.1 < (fI p.2).sentence.matrix.toTokens.length then
      some (p.1.1 + 1, stepTagToken
          (tokTag ((fI p.2).sentence.matrix.toTokens.getD
            ((fI p.2).sentence.matrix.toTokens.length - 1 - p.1.1) (Sum.inl 0)))
          ((fmask p.2).testBit ((fI p.2).sentence.matrix.toTokens.length - 1 - p.1.1))
          p.1.2)
    else none
  have hstep_sp : ComputableInSpace stepFn encP (encOption encR) Bp :=
    (ComputableInSpace.budget_ite (ComputableInSpace.budget_natLt hstep_r hm_sp)
      (ComputableInSpace.budget_optionSome
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_natSucc hstep_r) hnextStk))
      (ComputableInSpace.budget_const none)).of_enc_eq fun p => by
      dsimp only [stepFn]
      by_cases h : p.1.1 < (fI p.2).sentence.matrix.toTokens.length
      · simp only [h, decide_true, ↓reduceIte]; rfl
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  have hstk_step_len : ∀ tag bit stk, (stepTagToken tag bit stk).length ≤ stk.length + 1 := by
    intro tag bit stk
    have h1 : stk.tail.length = stk.length - 1 := List.length_tail
    have h2 : stk.tail.tail.length = stk.tail.length - 1 := List.length_tail
    unfold stepTagToken
    split_ifs <;> (try simp only [List.length_cons, List.length_nil]) <;> omega
  have hlistBool_len : ∀ l : List Bool, (encList encBool l).length = 3 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b bs ih =>
      rw [encList_cons, List.length_append, length_frame, encBool_apply, List.length_singleton, ih]
      simp only [List.length_cons]; omega
  have hrange_rev : ∀ m : ℕ, (List.range m).reverse = (List.range m).map fun j => m - 1 - j := by
    intro m
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_reverse, List.getElem_range, List.getElem_map, List.length_range]
  let Inv : α → ℕ → ℕ × List Bool → Prop := fun x rem st =>
    st.1 ≤ (fI x).sentence.matrix.toTokens.length ∧
    rem = (fI x).sentence.matrix.toTokens.length - st.1 ∧
    st.2.length ≤ st.1 ∧
    st.2 = ((List.range st.1).map fun j =>
      (fI x).sentence.matrix.toTokens.length - 1 - j).foldl
        (fun s i => stepMaskToken ((fI x).sentence.matrix.toTokens.getD i (Sum.inl 0))
          ((fmask x).testBit i) s) []
  let outFn : α → ℕ × List Bool := fun x =>
    let toks := (fI x).sentence.matrix.toTokens
    (toks.length, ((List.range toks.length).map fun j => toks.length - 1 - j).foldl
        (fun s i => stepMaskToken (toks.getD i (Sum.inl 0)) ((fmask x).testBit i) s) [])
  let Bstate : α → ℕ := fun x => (5 * cB + 2) * (Bs x + 1) + 6
  have hloop := ComputableInSpace.loopWith_of_invariant
    (f := outFn) Inv
    (ComputableInSpace.budget_const (Bs := fun _ => 0) (0, []))
    hstep_sp
    (fun x => ⟨(fI x).sentence.matrix.toTokens.length, Nat.zero_le _, by simp, le_rfl, rfl⟩)
    (fun x rem st st' ⟨h1, h2, h3, h4⟩ hst => by
      dsimp only [stepFn] at hst
      split_ifs at hst with hlt
      injection hst with hst'
      subst hst'
      refine ⟨(fI x).sentence.matrix.toTokens.length - (st.1 + 1), by omega, by omega, rfl,
        (hstk_step_len _ _ _).trans (by omega), ?_⟩
      dsimp only
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ← h4, stepTagToken_eq])
    (fun x rem st ⟨h1, _, _, h4⟩ hst => by
      dsimp only [stepFn] at hst
      split_ifs at hst with hlt
      have heq : st.1 = (fI x).sentence.matrix.toTokens.length := by omega
      ext
      · exact heq
      · dsimp only [outFn]; rw [h4, heq])
    (B := Bstate)
    (fun x rem st ⟨h1, _, h3, _⟩ => by
      have hlen1 : (encNat st.1).length ≤ (fI x).param :=
        (encNat_len_le_self st.1).trans (h1.trans (toks_length_le_param (fI x)))
      have hlen2 : (encList encBool st.2).length ≤ 3 * (fI x).param := by
        rw [hlistBool_len]; have hb := toks_length_le_param (fI x); omega
      have hp := hparam x
      dsimp only [Bp, encR, Bstate]
      rw [length_encPair]
      have : (5 * cB + 2) * (Bs x + 1) = 5 * (cB * (Bs x + 1)) + 2 * (Bs x + 1) := by ring
      omega)
  have hloop_bs : ComputableInSpace outFn encIn encR Bs := by
    obtain ⟨t, c, htm, hlen⟩ := hloop
    have hbd : ∀ x, 0 + Bstate x + Nat.log2 (encIn x).length + 1 ≤ (6 * cB + 9) * (Bs x + 1) := by
      intro x; have := hlog x; dsimp only [Bstate]; nlinarith
    exact ⟨t, c * (6 * cB + 9), htm.mono (fun _ => le_rfl) fun x => by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (hbd x),
      fun x => (hlen x).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (hbd x))⟩
  have hhd := ComputableInSpace.budget_headD false (ComputableInSpace.snd' hloop_bs)
  refine hhd.of_enc_eq fun x => congrArg encBool ?_
  dsimp only [outFn, evalToksRev_eq, evalToksRevRange_eq]
  rw [hrange_rev]
  congr 2
  funext s i
  simp

/-- Generic `List.range` universal quantifier in `ComputableInSpace`. -/
theorem inSpace_allRange {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {fm : α → ℕ} {fp : ℕ × α → Bool} {cB : ℕ}
    (hm : ComputableInSpace fm encIn encNat Bs)
    (hp : ComputableInSpace fp (encPair encNat encIn) encBool
      fun q => (encNat q.1).length + Bs q.2 + 1)
    (hlog : ∀ x, Nat.log2 (encIn x).length ≤ cB * (Bs x + 1)) :
    ComputableInSpace (fun x => (List.range (fm x)).all fun t => fp (t, x))
      encIn encBool Bs := by
  let encR := encPair encNat encBool
  let encP := encPair encR encIn
  let Bp : (ℕ × Bool) × α → ℕ := fun p => (encR p.1).length + Bs p.2 + 1
  have hlogP (p : (ℕ × Bool) × α) : Nat.log2 (encP p).length ≤ (cB + 3) * (Bp p + 1) := by
    have h1 := log2_pair_bound (encR p.1).length (encIn p.2).length
    have h2 := hlog p.2
    simp only [encP, length_encPair, Bp]
    nlinarith
  have hidx_r : ComputableInSpace (fun p : (ℕ × Bool) × α => p.1.1) encP encNat Bp :=
    inSpace_of_logSpace
      ((ComputableInLogSpace.fst encNat encBool).comp (ComputableInLogSpace.fst encR encIn))
      hlogP (cout := 1) fun p => by simp [encR, Bp]; omega
  have hacc_r : ComputableInSpace (fun p : (ℕ × Bool) × α => p.1.2) encP encBool Bp :=
    inSpace_of_logSpace
      ((ComputableInLogSpace.snd encNat encBool).comp (ComputableInLogSpace.fst encR encIn))
      hlogP (cout := 1) fun p => by simp [encBool_apply, Bp]
  have hm_p : ComputableInSpace (fun p : (ℕ × Bool) × α => fm p.2) encP encNat Bp :=
    inSpace_comp_logSpace (ComputableInLogSpace.snd encR encIn) hm (cB := cB + 3) hlogP
      (fun p => (hlog p.2).trans (by dsimp only [Bp]; nlinarith))
      (fun p => by dsimp only [Bp]; nlinarith)
  have harg_log : ComputableInLogSpace (fun p : (ℕ × Bool) × α => (p.1.1, p.2))
      encP (encPair encNat encIn) :=
    ComputableInLogSpace.pair
      ((ComputableInLogSpace.fst encNat encBool).comp (ComputableInLogSpace.fst encR encIn))
      (ComputableInLogSpace.snd encR encIn)
  have hp_p : ComputableInSpace (fun p : (ℕ × Bool) × α => fp (p.1.1, p.2)) encP encBool Bp :=
    inSpace_comp_logSpace harg_log hp (cB := cB + 3) hlogP
      (fun p => by
        have h1 := log2_pair_bound (encNat p.1.1).length (encIn p.2).length
        have h2 := hlog p.2
        have h3 : (encNat p.1.1).length ≤ (encR p.1).length := by simp [encR]; omega
        simp only [length_encPair, Bp]
        nlinarith)
      (fun p => by
        have h3 : (encNat p.1.1).length ≤ (encR p.1).length := by simp [encR]; omega
        dsimp only [Bp]; nlinarith)
  let stepFn : (ℕ × Bool) × α → Option (ℕ × Bool) := fun p =>
    if p.1.1 < fm p.2 then some (p.1.1 + 1, p.1.2 && fp (p.1.1, p.2)) else none
  have hstep_sp : ComputableInSpace stepFn encP (encOption encR) Bp :=
    (ComputableInSpace.budget_ite (ComputableInSpace.budget_natLt hidx_r hm_p)
      (ComputableInSpace.budget_optionSome
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_natSucc hidx_r)
          (budget_boolAnd hacc_r hp_p)))
      (ComputableInSpace.budget_const none)).of_enc_eq fun p => by
      dsimp only [stepFn]
      by_cases h : p.1.1 < fm p.2
      · simp only [h, decide_true, ↓reduceIte]; rfl
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  have ⟨_, cm, _, hml⟩ := hm
  let Bstate : α → ℕ := fun x => (2 * cm + 2) * (Bs x + 1) + 5
  let Inv : α → ℕ → ℕ × Bool → Prop := fun x rem st =>
    st.1 ≤ fm x ∧ rem = fm x - st.1 ∧
    st.2 = (List.range st.1).all fun t => fp (t, x)
  let outFn : α → ℕ × Bool := fun x => (fm x, (List.range (fm x)).all fun t => fp (t, x))
  have hloop := ComputableInSpace.loopWith_of_invariant
    (f := outFn) Inv
    (ComputableInSpace.budget_const (Bs := fun _ => 0) (0, true))
    hstep_sp
    (fun x => ⟨fm x, Nat.zero_le _, by simp, rfl⟩)
    (fun x rem st st' ⟨h1, h2, h3⟩ hst => by
      dsimp only [stepFn] at hst
      split_ifs at hst with hlt
      injection hst with hst'
      subst hst'
      refine ⟨fm x - (st.1 + 1), by omega, by omega, rfl, ?_⟩
      dsimp only
      rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, h3])
    (fun x rem st ⟨h1, _, h3⟩ hst => by
      dsimp only [stepFn] at hst
      split_ifs at hst with hlt
      have heq : st.1 = fm x := by omega
      ext
      · exact heq
      · dsimp only [outFn]; rw [h3, heq])
    (B := Bstate)
    (fun x rem st ⟨h1, _, _⟩ => by
      have hl : (encNat st.1).length ≤ (encNat (fm x)).length := encNat_len_mono h1
      have hmf := hml x
      dsimp only [Bp, encR, Bstate]
      rw [length_encPair, encBool_apply, List.length_singleton]
      have : (2 * cm + 2) * (Bs x + 1) = 2 * (cm * (Bs x + 1)) + 2 * (Bs x + 1) := by ring
      omega)
  have hloop_bs : ComputableInSpace outFn encIn encR Bs := by
    obtain ⟨t, c, htm, hlen⟩ := hloop
    have hbd : ∀ x, 0 + Bstate x + Nat.log2 (encIn x).length + 1 ≤
        (2 * cm + cB + 8) * (Bs x + 1) := by
      intro x; have := hlog x; dsimp only [Bstate]; nlinarith
    exact ⟨t, c * (2 * cm + cB + 8), htm.mono (fun _ => le_rfl) fun x => by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (hbd x),
      fun x => (hlen x).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (hbd x))⟩
  exact ComputableInSpace.snd' hloop_bs

/-- `evalClosedSentence` in `ComputableInSpace` with budget `I.param + Nat.log2 |enc I| + 1`. -/
theorem inSpace_evalClosedSentence :
    ComputableInSpace
      (fun I : ForestFOMCInstance => evalClosedSentence I.struct I.sentence.matrix.toTokens)
      encForestFOMC encBool fun I => I.param + Nat.log2 (encForestFOMC I).length + 1 := by
  let Bs : ForestFOMCInstance → ℕ := fun I => I.param + Nat.log2 (encForestFOMC I).length + 1
  let encR := encPair encNat (encPair encNat encNat)
  let encP := encPair encR encForestFOMC
  let Bp : (ℕ × (ℕ × ℕ)) × ForestFOMCInstance → ℕ := fun p => (encR p.1).length + Bs p.2 + 1
  have hlogP (p : (ℕ × (ℕ × ℕ)) × ForestFOMCInstance) :
      Nat.log2 (encP p).length ≤ 4 * (Bp p + 1) := by
    have h1 := log2_pair_bound (encR p.1).length (encForestFOMC p.2).length
    simp only [encP, length_encPair, Bp, Bs]
    omega
  have hm_sp : ComputableInSpace
      (fun p : (ℕ × (ℕ × ℕ)) × ForestFOMCInstance => p.2.sentence.matrix.toTokens.length)
      encP encNat Bp :=
    inSpace_of_logSpace
      (ComputableInLogSpace.unaryToBinary
        ((ComputableInLogSpace.listLength.comp (logSpace_sentToks.comp logSpace_instSent)).comp
          (ComputableInLogSpace.snd encR encForestFOMC)))
      hlogP (cout := 1) fun p => by
        have h1 := toks_length_le_param p.2
        have h2 := encNat_len_le_self p.2.sentence.matrix.toTokens.length
        dsimp only [Function.comp_apply, Bp, Bs]; omega
  have ht_r : ComputableInSpace (fun p : (ℕ × (ℕ × ℕ)) × ForestFOMCInstance => p.1.1)
      encP encNat Bp :=
    inSpace_of_logSpace
      ((ComputableInLogSpace.fst encNat (encPair encNat encNat)).comp
        (ComputableInLogSpace.fst encR encForestFOMC))
      hlogP (cout := 1) fun p => by simp [encR, Bp]; omega
  have hpow_r : ComputableInSpace (fun p : (ℕ × (ℕ × ℕ)) × ForestFOMCInstance => p.1.2.1)
      encP encNat Bp :=
    inSpace_of_logSpace
      ((ComputableInLogSpace.fst encNat encNat).comp
        ((ComputableInLogSpace.snd encNat (encPair encNat encNat)).comp
          (ComputableInLogSpace.fst encR encForestFOMC)))
      hlogP (cout := 1) fun p => by simp [encR, Bp]; omega
  have hacc_r : ComputableInSpace (fun p : (ℕ × (ℕ × ℕ)) × ForestFOMCInstance => p.1.2.2)
      encP encNat Bp :=
    inSpace_of_logSpace
      ((ComputableInLogSpace.snd encNat encNat).comp
        ((ComputableInLogSpace.snd encNat (encPair encNat encNat)).comp
          (ComputableInLogSpace.fst encR encForestFOMC)))
      hlogP (cout := 1) fun p => by simp [encR, Bp]; omega
  have htag_sp : ComputableInSpace
      (fun p : (ℕ × (ℕ × ℕ)) × ForestFOMCInstance =>
        tokTag (p.2.sentence.matrix.toTokens.getD p.1.1 (Sum.inl 0)))
      encP encNat Bp :=
    inSpace_of_logSpace1 ht_r
      (logSpace_instTokTag.comp
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst encUnary encP)
          ((ComputableInLogSpace.snd encR encForestFOMC).comp
            (ComputableInLogSpace.snd encUnary encP))))
      hlogP (cout := 3) fun p => by
        dsimp only [Function.comp_apply]
        have := (tok_fields_len_le p.2 p.1.1).1; omega
  have hrel_sp : ComputableInSpace
      (fun p : (ℕ × (ℕ × ℕ)) × ForestFOMCInstance =>
        tokRel (p.2.sentence.matrix.toTokens.getD p.1.1 (Sum.inl 0)))
      encP encNat Bp :=
    inSpace_of_logSpace1 ht_r
      (logSpace_instTokRel.comp
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst encUnary encP)
          ((ComputableInLogSpace.snd encR encForestFOMC).comp
            (ComputableInLogSpace.snd encUnary encP))))
      hlogP (cout := 6) fun p => by
        dsimp only [Function.comp_apply]
        have := (tok_fields_len_le p.2 p.1.1).2.2.1; dsimp only [Bp, Bs]; omega
  have hholds0_log : ComputableInLogSpace
      (fun q : ℕ × ((ℕ × (ℕ × ℕ)) × ForestFOMCInstance) =>
        decide ([] ∈ q.2.2.struct.rels.getD q.1 []))
      (encPair encUnary encP) encBool := by
    have hr := ComputableInLogSpace.fst encUnary encP
    have hA := logSpace_instStruct.comp
      ((ComputableInLogSpace.snd encR encForestFOMC).comp (ComputableInLogSpace.snd encUnary encP))
    have hRr := logSpace_getD (logSpace_structRels.comp hA) hr []
    exact (ComputableInLogSpace.listMem hRr
      (ComputableInLogSpace.const (encMid := encList encNat) [])).congr_fun fun _ =>
      Bool.eq_iff_iff.2 (by simp)
  have hholds0_sp : ComputableInSpace
      (fun p : (ℕ × (ℕ × ℕ)) × ForestFOMCInstance =>
        decide ([] ∈ p.2.struct.rels.getD
          (tokRel (p.2.sentence.matrix.toTokens.getD p.1.1 (Sum.inl 0))) []))
      encP encBool Bp :=
    inSpace_of_logSpace1 hrel_sp hholds0_log hlogP (cout := 1) fun _ => by simp [encBool_apply]
  let bitCond : (ℕ × (ℕ × ℕ)) × ForestFOMCInstance → Bool := fun p =>
    decide (tokTag (p.2.sentence.matrix.toTokens.getD p.1.1 (Sum.inl 0)) = 7) &&
      decide ([] ∈ p.2.struct.rels.getD
        (tokRel (p.2.sentence.matrix.toTokens.getD p.1.1 (Sum.inl 0))) [])
  have hcond_sp : ComputableInSpace bitCond encP encBool Bp :=
    budget_boolAnd
      (ComputableInSpace.budget_natEq htag_sp (ComputableInSpace.budget_const 7)) hholds0_sp
  let stepFn : (ℕ × (ℕ × ℕ)) × ForestFOMCInstance → Option (ℕ × (ℕ × ℕ)) := fun p =>
    if p.1.1 < p.2.sentence.matrix.toTokens.length then
      some (p.1.1 + 1, (p.1.2.1 + p.1.2.1, if bitCond p then p.1.2.2 + p.1.2.1 else p.1.2.2))
    else none
  have hstep_sp : ComputableInSpace stepFn encP (encOption encR) Bp :=
    (ComputableInSpace.budget_ite (ComputableInSpace.budget_natLt ht_r hm_sp)
      (ComputableInSpace.budget_optionSome
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_natSucc ht_r)
          (ComputableInSpace.budget_prod (ComputableInSpace.budget_natAdd hpow_r hpow_r)
            (ComputableInSpace.budget_ite hcond_sp
              (ComputableInSpace.budget_natAdd hacc_r hpow_r) hacc_r))))
      (ComputableInSpace.budget_const none)).of_enc_eq fun p => by
      dsimp only [stepFn]
      by_cases h : p.1.1 < p.2.sentence.matrix.toTokens.length
      · simp only [h, decide_true, ↓reduceIte]; rfl
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  let termOf (I : ForestFOMCInstance) (t : ℕ) : ℕ :=
    match I.sentence.matrix.toTokens.getD t (Sum.inl 0) with
    | Sum.inr (Sum.inr (r, _)) => if decide ([] ∈ I.struct.rels.getD r []) then 2 ^ t else 0
    | _ => 0
  let maskOf (I : ForestFOMCInstance) (k : ℕ) : ℕ :=
    ((List.range k).map (termOf I)).sum
  have hterm_le (I : ForestFOMCInstance) (t : ℕ) : termOf I t ≤ 2 ^ t := by
    have hpos : 0 ≤ 2 ^ t := Nat.zero_le _
    dsimp only [termOf]
    cases I.sentence.matrix.toTokens.getD t (Sum.inl 0) with
    | inl _ => exact hpos
    | inr s => cases s with
      | inl _ => exact hpos
      | inr rxs => rcases rxs with ⟨r, xs⟩; dsimp only; split_ifs <;> omega
  have hmask_lt (I : ForestFOMCInstance) (k : ℕ) : maskOf I k < 2 ^ k := by
    induction k with
    | zero => simp [maskOf]
    | succ k ih =>
      dsimp only [maskOf] at ih ⊢
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, pow_succ]
      have := hterm_le I k
      omega
  let Bstate : ForestFOMCInstance → ℕ := fun I => 9 * Bs I + 12
  let Inv : ForestFOMCInstance → ℕ → ℕ × (ℕ × ℕ) → Prop := fun I rem st =>
    st.1 ≤ I.sentence.matrix.toTokens.length ∧
    rem = I.sentence.matrix.toTokens.length - st.1 ∧
    st.2.1 = 2 ^ st.1 ∧ st.2.2 = maskOf I st.1
  let outFn : ForestFOMCInstance → ℕ × (ℕ × ℕ) := fun I =>
    let m := I.sentence.matrix.toTokens.length
    (m, (2 ^ m, maskOf I m))
  have hloop := ComputableInSpace.loopWith_of_invariant
    (f := outFn) Inv
    (ComputableInSpace.budget_const (Bs := fun _ => 0) (0, (1, 0)))
    hstep_sp
    (fun I => ⟨I.sentence.matrix.toTokens.length, Nat.zero_le _, by simp, rfl, rfl⟩)
    (fun I rem st st' ⟨h1, h2, h3, h4⟩ hst => by
      dsimp only [stepFn] at hst
      by_cases hlt : st.1 < I.sentence.matrix.toTokens.length
      · simp only [hlt, ↓reduceIte] at hst
        injection hst with hst'
        subst hst'
        refine ⟨I.sentence.matrix.toTokens.length - (st.1 + 1), by omega, by omega, rfl,
          by dsimp only; rw [h3, pow_succ]; ring, ?_⟩
        change (if bitCond (st, I) = true then st.2.2 + st.2.1 else st.2.2) =
          ((List.range (st.1 + 1)).map (termOf I)).sum
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, h3, h4]
        change (if bitCond (st, I) = true then maskOf I st.1 + 2 ^ st.1 else maskOf I st.1) =
          maskOf I st.1 + termOf I st.1
        dsimp only [bitCond, termOf]
        have hstep_tok : ∀ tok : QFToken, (if (decide (tokTag tok = 7) &&
                decide ([] ∈ I.struct.rels.getD (tokRel tok) [])) = true
              then maskOf I st.1 + 2 ^ st.1 else maskOf I st.1) =
            maskOf I st.1 +
              match tok with
              | Sum.inr (Sum.inr (r, _)) =>
                if decide ([] ∈ I.struct.rels.getD r []) = true then 2 ^ st.1 else 0
              | _ => 0 := by
          intro tok
          cases tok with
          | inl n =>
            have hne : tokTag (.inl n) ≠ 7 := by
              cases n with | zero => decide | succ n => cases n with | zero => decide | succ n =>
              cases n with | zero => decide | succ n => cases n with | zero => decide | succ n =>
              cases n with | zero => decide | succ n => simp [tokTag]
            simp [hne]
          | inr s => cases s with
            | inl _ => simp [tokTag]
            | inr rxs => rcases rxs with ⟨r, xs⟩; simp [tokTag, tokRel]; split_ifs <;> rfl
        exact hstep_tok _
      · simp only [hlt, ↓reduceIte] at hst; cases hst)
    (fun I rem st ⟨h1, _, h3, h4⟩ hst => by
      dsimp only [stepFn] at hst
      split_ifs at hst with hlt
      have heq : st.1 = I.sentence.matrix.toTokens.length := by omega
      ext
      · exact heq
      · dsimp only [outFn]; rw [h3, heq]
      · dsimp only [outFn]; rw [h4, heq])
    (B := Bstate)
    (fun I rem st ⟨h1, _, h3, h4⟩ => by
      have hm_le := toks_length_le_param I
      have hl1 : (encNat st.1).length ≤ I.param := (encNat_len_le_self st.1).trans (by omega)
      have hl2 : (encNat st.2.1).length ≤ I.param + 1 := by
        rw [h3, encNat_two_pow_len]; omega
      have hl3 : (encNat st.2.2).length ≤ I.param + 1 := by
        rw [h4]
        have := encNat_len_mono (Nat.le_of_lt (hmask_lt I st.1))
        rw [encNat_two_pow_len] at this; omega
      dsimp only [Bp, encR, Bstate, Bs]
      simp only [length_encPair]
      omega)
  have hloop_bs : ComputableInSpace outFn encForestFOMC encR Bs := by
    obtain ⟨t, c, htm, hlen⟩ := hloop
    have hbd : ∀ I, 0 + Bstate I + Nat.log2 (encForestFOMC I).length + 1 ≤ 13 * (Bs I + 1) := by
      intro I; dsimp only [Bstate, Bs]; omega
    exact ⟨t, c * 13, htm.mono (fun _ => le_rfl) fun I => by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (hbd I),
      fun I => (hlen I).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (hbd I))⟩
  have hmask_sp : ComputableInSpace (fun I => maskOf I I.sentence.matrix.toTokens.length)
      encForestFOMC encNat Bs :=
    ComputableInSpace.snd' (ComputableInSpace.snd' hloop_bs)
  exact inSpace_evalToksRev ComputableInLogSpace.id hmask_sp (cB := 1)
    (fun I => by omega) (fun I => by omega)

end

end Papers.arxiv_2208_12543


