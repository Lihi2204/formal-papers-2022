module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ezra and Ron D. Rothblum, "Small
   Circuits Imply Efficient Arthur-Merlin Protocols", lipics-itcs-2022-67, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.67. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games.Repetition
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.GraphStream
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arthur–Merlin Proof Models, Linear Codes, and Generic Compilers

This module defines the core computational models and generic protocol transformations used in the
formalization of *Small Circuits Imply Efficient Arthur-Merlin Protocols*
(`lipics-itcs-2022-67`, DOI: `10.4230/LIPIcs.ITCS.2022.67`):

- **Inner product and `DNF ∘ T` circuits** (Section 2.1, Definition 4): `ip2`, `langIP`,
  `LinearCode`, `evalLinearCode`, `DNFCompLinear`, and `ApproximatesIP2`.
- **AM[2] Holographic Interactive Proofs** (`AM2HIP`): non-adaptive 2-message public-coin
  holographic interactive proofs with oracle access to an encoding of the input.
- **AM[2] Communication Complexity** (`AM2CC`): 2-message public-coin Arthur–Merlin communication
  protocols where Merlin broadcasts a proof and Alice and Bob verify locally.
- **AM[k] Data Streaming** (`AMDS`): `k`-message public-coin Arthur–Merlin data streaming
  protocols built directly on `Cslib.Complexity.AMGame` and `Cslib.Streaming.Algorithm`.
- **Generic compilers**: Newman's randomness reduction (`AM2HIP.newman_reduce`,
  `AMDS.newman_reduce_AM2`), linear-code AM[2]-HIP to AM[2]-DS and AM[2]-CC compilers
  (`AM2HIP.toAM2DS`, `AM2HIP.toAM2CC`), and Babai–Moran round collapse for AM Data Streaming
  (`AMDS.swap`, `AMDS.collapseAM6ToAM2`).
-/

public section

namespace Papers.lipics_itcs_2022_67

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.AMGame
open Cslib.Streaming Finset

/-! ### Inner Product Language and `DNF ∘ T` Circuits (Section 2.1, Definition 4) -/

/-- The inner product function `IP₂(x, y) = ⊕_{i ∈ [n]} x_i · y_i` over `GF(2)`. -/
@[expose] def ip2 {n : ℕ} (x y : BitString n) : Bool := x ⬝ᵥ y
theorem ip2_eq {n : ℕ} (x y : BitString n) : ip2 x y = x ⬝ᵥ y := rfl

/-- **Definition 4 (`L_IP` language)**: triples `(b, (x, y))` with `x, y ∈ {0,1}ⁿ` and
`b ∈ {0,1}` satisfying `IP₂(x, y) = b`. -/
@[expose] def langIP (n : ℕ) : Set (Bool × (BitString n × BitString n)) :=
  {p | ip2 p.2.1 p.2.2 = p.1}
theorem mem_langIP {n : ℕ} {b : Bool} {p : BitString n × BitString n} :
    (b, p) ∈ langIP n ↔ ip2 p.1 p.2 = b := Iff.rfl

/-- A linear transformation `T : GF(2)^m → GF(2)^{n'}` over `ZMod 2`. -/
abbrev LinearCode (m n' : ℕ) : Type := (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n' → ZMod 2)

/-- Convert a bit string to a vector over `ZMod 2`. -/
@[expose] def toZMod2 {m : ℕ} (x : BitString m) : Fin m → ZMod 2 := fun i ↦ bitEquiv.symm (x i)
theorem toZMod2_apply {m : ℕ} (x : BitString m) (i : Fin m) :
    toZMod2 x i = bitEquiv.symm (x i) := rfl

/-- Convert a vector over `ZMod 2` to a bit string. -/
@[expose] def ofZMod2 {m : ℕ} (v : Fin m → ZMod 2) : BitString m := fun i ↦ bitEquiv (v i)
theorem ofZMod2_apply {m : ℕ} (v : Fin m → ZMod 2) (i : Fin m) :
    ofZMod2 v i = bitEquiv (v i) := rfl
theorem toZMod2_ofZMod2 {m : ℕ} (v : Fin m → ZMod 2) : toZMod2 (ofZMod2 v) = v :=
  funext fun i ↦ bitEquiv.symm_apply_apply (v i)

/-- Evaluate a linear code `T : GF(2)^m → GF(2)^{n'}` on a bit string `x : BitString m`. -/
@[expose] def evalLinearCode {m n' : ℕ} (T : LinearCode m n') (x : BitString m) : BitString n' :=
  ofZMod2 (T (toZMod2 x))
theorem evalLinearCode_apply {m n' : ℕ} (T : LinearCode m n') (x : BitString m) (j : Fin n') :
    evalLinearCode T x j = bitEquiv (T (toZMod2 x) j) := rfl
theorem evalLinearCode_id {m : ℕ} (x : BitString m) :
    evalLinearCode (LinearMap.id : LinearCode m m) x = x :=
  funext fun i ↦ bitEquiv.apply_symm_apply (x i)

theorem toZMod2_add {m : ℕ} (x y : BitString m) : toZMod2 (x + y) = toZMod2 x + toZMod2 y :=
  funext fun i ↦ map_add bitEquiv.symm (x i) (y i)

theorem ofZMod2_add {m : ℕ} (u v : Fin m → ZMod 2) : ofZMod2 (u + v) = ofZMod2 u + ofZMod2 v :=
  funext fun i ↦ map_add bitEquiv (u i) (v i)

/-- Evaluating a linear code commutes with bitwise XOR (`+` on `BitString`). -/
theorem evalLinearCode_add {m n' : ℕ} (T : LinearCode m n') (x y : BitString m) :
    evalLinearCode T (x + y) = evalLinearCode T x + evalLinearCode T y := by
  simp only [evalLinearCode, toZMod2_add, map_add, ofZMod2_add]

theorem evalLinearCode_zero {m n' : ℕ} (T : LinearCode m n') : evalLinearCode T 0 = 0 := by
  funext j
  have h0 : toZMod2 (0 : BitString m) = 0 := funext fun _ ↦ map_zero bitEquiv.symm
  simp only [evalLinearCode, ofZMod2, h0, map_zero, Pi.zero_apply, map_zero]

private theorem append_add {n : ℕ} {α : Type*} [Add α] (u₁ u₂ v₁ v₂ : Fin n → α) :
    Fin.append (u₁ + u₂) (v₁ + v₂) = Fin.append u₁ v₁ + Fin.append u₂ v₂ :=
  funext fun i ↦ Fin.addCases (fun _ ↦ by simp only [Fin.append_left, Pi.add_apply])
    (fun _ ↦ by simp only [Fin.append_right, Pi.add_apply]) i

private theorem append_smul {n : ℕ} (c : ZMod 2) (u v : Fin n → ZMod 2) :
    Fin.append (c • u) (c • v) = c • Fin.append u v :=
  funext fun i ↦ Fin.addCases (fun _ ↦ by simp only [Fin.append_left, Pi.smul_apply])
    (fun _ ↦ by simp only [Fin.append_right, Pi.smul_apply]) i

/-- Left-half linear restriction `T₁(x) = T(x, 0)` of a linear code on `2n` bits. -/
@[expose] def leftLinearCode {n n' : ℕ} (T : LinearCode (n + n) n') : LinearCode n n' where
  toFun x := T (Fin.append x 0)
  map_add' x y := by
    rw [← map_add]
    congr 1
    simpa only [add_zero] using append_add x y (0 : Fin n → ZMod 2) 0
  map_smul' c x := by
    rw [← map_smul]
    congr 1
    simpa only [smul_zero, RingHom.id_apply] using append_smul c x (0 : Fin n → ZMod 2)

/-- Right-half linear restriction `T₂(y) = T(0, y)` of a linear code on `2n` bits. -/
@[expose] def rightLinearCode {n n' : ℕ} (T : LinearCode (n + n) n') : LinearCode n n' where
  toFun y := T (Fin.append 0 y)
  map_add' x y := by
    rw [← map_add]
    congr 1
    simpa only [add_zero] using append_add (0 : Fin n → ZMod 2) 0 x y
  map_smul' c x := by
    rw [← map_smul]
    congr 1
    simpa only [smul_zero, RingHom.id_apply] using append_smul c (0 : Fin n → ZMod 2) x

/-- Any linear code on `(x, y)` splits additively as `T(x, y) = T₁(x) + T₂(y)`. -/
theorem evalLinearCode_append {n n' : ℕ} (T : LinearCode (n + n) n')
    (x y : BitString n) :
    evalLinearCode T (Fin.append x y) =
      evalLinearCode (leftLinearCode T) x + evalLinearCode (rightLinearCode T) y := by
  have hsplit : Fin.append x y = Fin.append x (0 : BitString n) + Fin.append 0 y := by
    simpa only [add_zero, zero_add] using append_add x (0 : BitString n) 0 y
  have htz_l : toZMod2 (Fin.append x (0 : BitString n)) = Fin.append (toZMod2 x) 0 := by
    funext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp only [toZMod2, Fin.append_left]
    · simp only [toZMod2, Fin.append_right, Pi.zero_apply, Bool.zero_eq_false, bitEquiv_symm_false]
  have htz_r : toZMod2 (Fin.append (0 : BitString n) y) = Fin.append 0 (toZMod2 y) := by
    funext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp only [toZMod2, Fin.append_left, Pi.zero_apply, Bool.zero_eq_false, bitEquiv_symm_false]
    · simp only [toZMod2, Fin.append_right]
  have hl : evalLinearCode T (Fin.append x 0) = evalLinearCode (leftLinearCode T) x := by
    funext j
    simp only [evalLinearCode, ofZMod2, htz_l, leftLinearCode, LinearMap.coe_mk, AddHom.coe_mk]
  have hr : evalLinearCode T (Fin.append 0 y) = evalLinearCode (rightLinearCode T) y := by
    funext j
    simp only [evalLinearCode, ofZMod2, htz_r, rightLinearCode, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hsplit, evalLinearCode_add, hl, hr]

/-- The `j`-th output bit of `evalLinearCode T x` as a sum over input coordinates. -/
theorem evalLinearCode_apply_eq_sum {m n' : ℕ} (T : LinearCode m n') (x : BitString m)
    (j : Fin n') :
    evalLinearCode T x j =
      ∑ i : Fin m, bitEquiv (T (Pi.single i 1) j) * x i := by
  have hx : toZMod2 x = ∑ i : Fin m, (toZMod2 x i) • Pi.single i (1 : ZMod 2) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hT : T (toZMod2 x) j = ∑ i : Fin m, toZMod2 x i * T (Pi.single i 1) j := by
    conv_lhs => rw [hx, map_sum]
    simp [Finset.sum_apply, smul_eq_mul]
  rw [evalLinearCode, ofZMod2, hT, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, toZMod2, bitEquiv.apply_symm_apply, mul_comm]

/-- A `DNF ∘ T` circuit: a DNF formula composed with a linear transformation `T`. -/
structure DNFCompLinear (m n' : ℕ) where
  /-- The bottom linear transformation `T : GF(2)^m → GF(2)^{n'}`. -/
  linear : LinearCode m n'
  /-- The top DNF formula over the `n'` outputs of `T`. -/
  dnf : DNF (Fin n')

/-- Number of terms (size) of a `DNF ∘ T` circuit. -/
@[expose] def DNFCompLinear.size {m n' : ℕ} (C : DNFCompLinear m n') : ℕ :=
  C.dnf.length

/-- Evaluate a `DNF ∘ T` circuit on an `m`-bit input. -/
@[expose] def DNFCompLinear.eval {m n' : ℕ} (C : DNFCompLinear m n') (x : BitString m) : Bool :=
  C.dnf.eval (evalLinearCode C.linear x)

theorem DNFCompLinear.eval_eq {m n' : ℕ} (C : DNFCompLinear m n') (x : BitString m) :
    C.eval x = C.dnf.eval (evalLinearCode C.linear x) := rfl

/-- A `DNF ∘ T` circuit computes `IP₂` on at least a `p` fraction of all `2^{2n}` inputs. -/
@[expose] def DNFCompLinear.ApproximatesIP2 {n n' : ℕ} (C : DNFCompLinear (n + n) n') (p : ℝ) :
    Prop :=
  p * (2 ^ (n + n) : ℝ) ≤
    ((univ.filter fun z : BitString (n + n) ↦ C.eval z = ip2 (fstBits z) (sndBits z)).card : ℝ)

theorem DNFCompLinear.approximatesIP2_iff {n n' : ℕ} (C : DNFCompLinear (n + n) n') (p : ℝ) :
    C.ApproximatesIP2 p ↔ p * (2 ^ (n + n) : ℝ) ≤
      ((univ.filter fun z : BitString (n + n) ↦ C.eval z = ip2 (fstBits z) (sndBits z)).card : ℝ) :=
  Iff.rfl

/-! ### AM[2] Holographic Interactive Proofs (Section 2.2) -/

/-- A non-adaptive 2-message Arthur–Merlin Holographic Interactive Proof (`AM[2]-HIP`) with
explicit statement type `Stmt` and oracle access to an `n'`-bit encoding of the witness/input. -/
structure AM2HIP (Stmt : Type*) (n' : ℕ) where
  /-- Number of public random bits sent by Arthur. -/
  randBits : ℕ
  /-- Number of proof bits sent by Merlin. -/
  proofBits : ℕ
  /-- Number of non-adaptive oracle queries made by the verifier. -/
  queryCount : ℕ
  /-- The oracle coordinates queried, determined by the statement, coins, and proof. -/
  queries : Stmt → BitString randBits → BitString proofBits → Fin queryCount → Fin n'
  /-- The deterministic verifier decision from statement, coins, proof, and query answers. -/
  decide : Stmt → BitString randBits → BitString proofBits → BitString queryCount → Bool

namespace AM2HIP

/-- Whether the verifier accepts on explicit statement `stmt`, oracle `o`, coins `r`, and proof `π`.
-/
@[expose] def accepts {Stmt : Type*} {n' : ℕ} (P : AM2HIP Stmt n') (stmt : Stmt) (o : BitString n')
    (r : BitString P.randBits) (π : BitString P.proofBits) : Bool :=
  P.decide stmt r π (fun t ↦ o (P.queries stmt r π t))

theorem accepts_eq {Stmt : Type*} {n' : ℕ} (P : AM2HIP Stmt n') (stmt : Stmt) (o : BitString n')
    (r : BitString P.randBits) (π : BitString P.proofBits) :
    P.accepts stmt o r π = P.decide stmt r π (fun t ↦ o (P.queries stmt r π t)) := rfl

/-- Acceptance probability of an optimal Merlin on statement `stmt` and oracle `o`. -/
@[expose] noncomputable def acceptProb {Stmt : Type*} {n' : ℕ} (P : AM2HIP Stmt n') (stmt : Stmt)
    (o : BitString n') : ℝ :=
  ((univ.filter fun r : BitString P.randBits ↦
      ∃ π : BitString P.proofBits, P.accepts stmt o r π = true).card : ℝ) /
    (2 ^ P.randBits : ℝ)

theorem acceptProb_eq {Stmt : Type*} {n' : ℕ} (P : AM2HIP Stmt n') (stmt : Stmt)
    (o : BitString n') :
    P.acceptProb stmt o =
      ((univ.filter fun r : BitString P.randBits ↦
          ∃ π : BitString P.proofBits, P.accepts stmt o r π = true).card : ℝ) /
        (2 ^ P.randBits : ℝ) := rfl

/-- `P` decides a language `L` with encoding `enc` and two-sided error at most `δ`. -/
@[expose] def DecidesWithError {Stmt X : Type*} {n' : ℕ} (P : AM2HIP Stmt n') (δ : ℝ)
    (enc : X → BitString n') (L : Set (Stmt × X)) : Prop :=
  ∀ stmt x,
    ((stmt, x) ∈ L → 1 - δ ≤ P.acceptProb stmt (enc x)) ∧
    ((stmt, x) ∉ L → P.acceptProb stmt (enc x) ≤ δ)

/-- Standard `1 / 3`-error decision predicate for an `AM[2]-HIP`. -/
@[expose] def Decides {Stmt X : Type*} {n' : ℕ} (P : AM2HIP Stmt n')
    (enc : X → BitString n') (L : Set (Stmt × X)) : Prop :=
  P.DecidesWithError (1 / 3) enc L

end AM2HIP

/-! ### AM[2] Communication Complexity (Section 2.3) -/

/-- A 2-message public-coin Arthur–Merlin Communication Complexity protocol (`AM[2]-CC`):
Arthur sends public coins, Merlin broadcasts a proof (including any simulated interaction), and
Alice and Bob each deterministically accept or reject using their own input and the broadcast. -/
structure AM2CC (X Y : Type*) where
  /-- Number of shared public random bits. -/
  randBits : ℕ
  /-- Communication complexity (number of bits broadcast by Merlin). -/
  commBits : ℕ
  /-- Alice's deterministic verification predicate. -/
  aliceDecide : X → BitString randBits → BitString commBits → Bool
  /-- Bob's deterministic verification predicate. -/
  bobDecide : Y → BitString randBits → BitString commBits → Bool

namespace AM2CC

/-- Joint acceptance predicate: both Alice and Bob accept. -/
@[expose] def accepts {X Y : Type*} (P : AM2CC X Y) (x : X) (y : Y)
    (r : BitString P.randBits) (π : BitString P.commBits) : Bool :=
  P.aliceDecide x r π && P.bobDecide y r π

theorem accepts_eq {X Y : Type*} (P : AM2CC X Y) (x : X) (y : Y)
    (r : BitString P.randBits) (π : BitString P.commBits) :
    P.accepts x y r π = (P.aliceDecide x r π && P.bobDecide y r π) := rfl

/-- Optimal-Merlin acceptance probability on input pair `(x, y)`. -/
@[expose] noncomputable def acceptProb {X Y : Type*} (P : AM2CC X Y) (x : X) (y : Y) : ℝ :=
  ((univ.filter fun r : BitString P.randBits ↦
      ∃ π : BitString P.commBits, P.accepts x y r π = true).card : ℝ) /
    (2 ^ P.randBits : ℝ)

theorem acceptProb_eq {X Y : Type*} (P : AM2CC X Y) (x : X) (y : Y) :
    P.acceptProb x y =
      ((univ.filter fun r : BitString P.randBits ↦
          ∃ π : BitString P.commBits, P.accepts x y r π = true).card : ℝ) /
        (2 ^ P.randBits : ℝ) := rfl

/-- `P` decides a two-party language `L ⊆ X × Y` with error at most `δ`. -/
@[expose] def DecidesWithError {X Y : Type*} (P : AM2CC X Y) (δ : ℝ) (L : Set (X × Y)) : Prop :=
  ∀ x y,
    ((x, y) ∈ L → 1 - δ ≤ P.acceptProb x y) ∧
    ((x, y) ∉ L → P.acceptProb x y ≤ δ)

/-- Standard `1 / 3`-error decision predicate for an `AM[2]-CC` protocol. -/
@[expose] def Decides {X Y : Type*} (P : AM2CC X Y) (L : Set (X × Y)) : Prop :=
  P.DecidesWithError (1 / 3) L

end AM2CC

/-! ### AM[k] Data Streaming (Section 2.4) -/

/-- Total number of Merlin proof bits in an Arthur–Merlin game shape. -/
@[expose] def merlinBits : List (AMMove × ℕ) → ℕ
  | [] => 0
  | (.arthur, _) :: g => merlinBits g
  | (.merlin, m) :: g => m + merlinBits g

theorem merlinBits_nil : merlinBits [] = 0 := rfl
theorem merlinBits_cons_arthur (a : ℕ) (g : List (AMMove × ℕ)) :
    merlinBits ((.arthur, a) :: g) = merlinBits g := rfl
theorem merlinBits_cons_merlin (m : ℕ) (g : List (AMMove × ℕ)) :
    merlinBits ((.merlin, m) :: g) = m + merlinBits g := rfl

theorem merlinBits_append (g h : List (AMMove × ℕ)) :
    merlinBits (g ++ h) = merlinBits g + merlinBits h := by
  induction g with
  | nil => simp [merlinBits]
  | cons x g ih =>
    obtain ⟨_ | _, m⟩ := x <;> simp [merlinBits, ih, Nat.add_assoc]

theorem merlinBits_repeatShape (k : ℕ) (g : List (AMMove × ℕ)) :
    merlinBits (repeatShape k g) = k * merlinBits g := by
  induction g with
  | nil => simp [repeatShape, merlinBits]
  | cons x g ih =>
    obtain ⟨_ | _, m⟩ := x
    · simp only [repeatShape, List.map_cons, merlinBits]
      exact ih
    · simp only [repeatShape, List.map_cons, merlinBits, Nat.mul_add]
      exact congrArg (k * m + ·) ih

theorem arthurBits_append (g h : List (AMMove × ℕ)) :
    arthurBits (g ++ h) = arthurBits g + arthurBits h := by
  induction g with
  | nil => simp [arthurBits]
  | cons x g ih =>
    obtain ⟨_ | _, m⟩ := x <;> simp [arthurBits, ih, Nat.add_assoc]

theorem arthurBits_repeatShape (k : ℕ) (g : List (AMMove × ℕ)) :
    arthurBits (repeatShape k g) = k * arthurBits g := by
  induction g with
  | nil => simp [repeatShape, arthurBits]
  | cons x g ih =>
    obtain ⟨_ | _, m⟩ := x
    · simp only [repeatShape, List.map_cons, arthurBits, Nat.mul_add]
      exact congrArg (k * m + ·) ih
    · simp only [repeatShape, List.map_cons, arthurBits]
      exact ih

/-- A `k`-message public-coin Arthur–Merlin Data Streaming protocol (`AM[k]-DS`) over stream items
of type `α`: Phase 1 is a public-coin Arthur–Merlin game of shape `shape`; Phase 2 runs a
deterministic one-pass streaming algorithm with `spaceBits` bits of memory (`BitString spaceBits`)
parameterized by the Phase-1 transcript. -/
structure AMDS (α : Type*) where
  /-- The interactive move shape (alternating Arthur and Merlin moves with bit lengths). -/
  shape : List (AMMove × ℕ)
  /-- Verifier memory space complexity in bits during the streaming pass. -/
  spaceBits : ℕ
  /-- Deterministic one-pass streaming verifier parameterized by the Phase-1 transcript. -/
  streamAlg : List Bool → Cslib.Streaming.Algorithm (BitString spaceBits) α Bool

namespace AMDS

/-- Randomness complexity (total Arthur bits) of an AM Data Streaming protocol. -/
@[expose] def randBits {α : Type*} (P : AMDS α) : ℕ :=
  arthurBits P.shape

theorem randBits_eq {α : Type*} (P : AMDS α) : P.randBits = arthurBits P.shape := rfl

/-- Proof length (total Merlin bits) of an AM Data Streaming protocol. -/
@[expose] def proofBits {α : Type*} (P : AMDS α) : ℕ :=
  merlinBits P.shape

theorem proofBits_eq {α : Type*} (P : AMDS α) : P.proofBits = merlinBits P.shape := rfl

/-- Whether the protocol has `k` alternating messages starting with Arthur (`AM[k]-DS`). -/
@[expose] def IsAMk {α : Type*} (P : AMDS α) (k : ℕ) : Prop :=
  P.shape.map Prod.fst = alternatingMoves .arthur k

/-- Optimal-Merlin acceptance probability on input stream `s : List α`. -/
@[expose] def acceptProb {α : Type*} (P : AMDS α) (s : List α) : ℚ :=
  value true P.shape fun τ ↦ (((P.streamAlg τ).run s).toNat : ℚ)

theorem acceptProb_eq {α : Type*} (P : AMDS α) (s : List α) :
    P.acceptProb s = value true P.shape fun τ ↦ (((P.streamAlg τ).run s).toNat : ℚ) := rfl

/-- Every transcript-indexed streaming algorithm in `P` uses at most `P.spaceBits` bits of space
in the sense of `Cslib.Streaming.Algorithm.SpaceLE`. -/
theorem spaceLE {α : Type*} (P : AMDS α) (τ : List Bool) (m : ℕ) :
    (P.streamAlg τ).SpaceLE m P.spaceBits :=
  Algorithm.spaceLE_of_card_le (by simp)

/-- `P` decides a language `L` on a family of valid streams `Valid` with error at most `δ`. -/
@[expose] def DecidesWithErrorOn {α : Type*} (P : AMDS α) (δ : ℚ) (Valid : Set (List α))
    (L : Set (List α)) : Prop :=
  ∀ s ∈ Valid,
    (s ∈ L → 1 - δ ≤ P.acceptProb s) ∧
    (s ∉ L → P.acceptProb s ≤ δ)

/-- Standard `1 / 3`-error decision predicate on a family of valid streams `Valid`. -/
@[expose] def DecidesOn {α : Type*} (P : AMDS α) (Valid : Set (List α)) (L : Set (List α)) : Prop :=
  P.DecidesWithErrorOn (1 / 3) Valid L

/-- `P` decides a language of `n`-bit inputs (presented via `graphStream`) with error `≤ δ`. -/
@[expose] def DecidesBitsWithError {n : ℕ} (P : AMDS (Fin n × Bool)) (δ : ℚ)
    (L : Set (BitString n)) : Prop :=
  ∀ x : BitString n,
    (x ∈ L → 1 - δ ≤ P.acceptProb (graphStream x)) ∧
    (x ∉ L → P.acceptProb (graphStream x) ≤ δ)

/-- Standard `1 / 3`-error decision predicate for `n`-bit inputs via `graphStream`. -/
@[expose] def DecidesBits {n : ℕ} (P : AMDS (Fin n × Bool)) (L : Set (BitString n)) : Prop :=
  P.DecidesBitsWithError (1 / 3) L

end AMDS

/-! ### Generic Newman Randomness Reduction -/

section Newman

open Cslib.Probability

/-- Generic Newman subsampling lemma: given a finite family of events `bad i` on a finite space `Ω`
each having probability at most `ε`, if `|I| * exp (-2 δ² 2^r) < 1` then there exist `2^r` sample
points `f : BitString r → Ω` such that every event `bad i` holds on fewer than `(ε + δ) * 2^r`
samples. -/
theorem exists_newman_samples {I Ω : Type*} [Fintype I] [Fintype Ω] [Nonempty Ω]
    (bad : I → Ω → Bool) {ε δ : ℝ} (hδ : 0 ≤ δ) {r : ℕ}
    (hbad : ∀ i, ((univ.filter fun ω : Ω ↦ bad i ω = true).card : ℝ) / Fintype.card Ω ≤ ε)
    (hr : (Fintype.card I : ℝ) * Real.exp (-2 * δ ^ 2 * (2 ^ r : ℝ)) < 1) :
    ∃ f : BitString r → Ω, ∀ i : I,
      ((univ.filter fun t : BitString r ↦ bad i (f t) = true).card : ℝ) / (2 ^ r : ℝ) ≤
        ε + δ := by
  classical
  let μ : PMF Ω := PMF.uniformOfFintype Ω
  let S : PMF (BitString r → Ω) := PMF.pi fun _ ↦ μ
  let badEvent (i : I) : Set (BitString r → Ω) :=
    {f | (2 ^ r : ℝ) * (ε + δ) ≤ ∑ t : BitString r, if bad i (f t) then (1 : ℝ) else 0}
  have hcardR : (Fintype.card (BitString r) : ℝ) = 2 ^ r := by simp
  have hsingle (i : I) :
      (S.toOuterMeasure (badEvent i)).toReal ≤ Real.exp (-2 * δ ^ 2 * (2 ^ r : ℝ)) := by
    have hmean : ∑ ω : Ω, (μ ω).toReal * (if bad i ω then (1 : ℝ) else 0) ≤ ε := by
      have hsum : ∑ ω : Ω, (μ ω).toReal * (if bad i ω then (1 : ℝ) else 0) =
          ((univ.filter fun ω : Ω ↦ bad i ω = true).card : ℝ) / Fintype.card Ω := by
        simp only [μ, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          div_eq_mul_inv]
        rw [← Finset.mul_sum, mul_comm]
        congr 1
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
          mul_one]
      rw [hsum]
      exact hbad i
    have hhoeff := PMF.pi_sum_ge_mean_add_card_mul (fun _ : BitString r ↦ μ)
      (fun _ ω ↦ if bad i ω then (1 : ℝ) else 0)
      (fun _ _ _ ↦ by split_ifs <;> simp) hδ
    rw [hcardR] at hhoeff
    refine (PMF.toOuterMeasure_toReal_mono S fun f hf ↦ ?_).trans
      (hhoeff.trans_eq (congrArg Real.exp (by ring)))
    simp only [badEvent, Set.mem_ofPred_eq] at hf ⊢
    have hsum : ∑ _t : BitString r, ∑ ω : Ω, (μ ω).toReal * (if bad i ω then (1 : ℝ) else 0) ≤
        (2 ^ r : ℝ) * ε := by
      simpa [Finset.sum_const, hcardR] using
        mul_le_mul_of_nonneg_left hmean (by positivity : (0 : ℝ) ≤ 2 ^ r)
    linarith
  have hunion : (S.toOuterMeasure (⋃ i ∈ (univ : Finset I), badEvent i)).toReal < 1 := by
    calc (S.toOuterMeasure (⋃ i ∈ (univ : Finset I), badEvent i)).toReal
        ≤ ∑ i ∈ (univ : Finset I), (S.toOuterMeasure (badEvent i)).toReal :=
          PMF.toOuterMeasure_toReal_biUnion_finset_le S univ badEvent
      _ ≤ ∑ _i ∈ (univ : Finset I), Real.exp (-2 * δ ^ 2 * (2 ^ r : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hsingle i
      _ = (Fintype.card I : ℝ) * Real.exp (-2 * δ ^ 2 * (2 ^ r : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < 1 := hr
  obtain ⟨f, _, hgood⟩ : ∃ f ∈ S.support, f ∉ ⋃ i ∈ (univ : Finset I), badEvent i := by
    by_contra! h
    rw [(PMF.toOuterMeasure_apply_eq_one_iff S _).mpr h, ENNReal.toReal_one] at hunion
    exact lt_irrefl _ hunion
  refine ⟨f, fun i ↦ ?_⟩
  have hi : ¬ ((2 ^ r : ℝ) * (ε + δ) ≤ ∑ t : BitString r, if bad i (f t) then (1 : ℝ) else 0) :=
    fun h ↦ hgood (Set.mem_biUnion (mem_univ i) h)
  have hlt : ∑ t : BitString r, (if bad i (f t) then (1 : ℝ) else 0) < (2 ^ r : ℝ) * (ε + δ) :=
    lt_of_not_ge hi
  have hcount : (∑ t : BitString r, if bad i (f t) then (1 : ℝ) else 0) =
      ((univ.filter fun t : BitString r ↦ bad i (f t) = true).card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  rw [hcount] at hlt
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ r)).mpr (by linarith)

/-- Auxiliary exponential bound: `2 ^ M * exp (-2 * δ² * 2 ^ r) < 1` whenever
`r ≥ clog 2 ⌈(M + 1) / (2 * δ²)⌉` (for `δ > 0`). -/
theorem two_pow_mul_exp_lt_one {M : ℕ} {δ : ℝ} (hδ : 0 < δ) {r : ℕ}
    (hr : ((M + 1 : ℕ) : ℝ) / (2 * δ ^ 2) ≤ (2 ^ r : ℝ)) :
    (2 ^ M : ℝ) * Real.exp (-2 * δ ^ 2 * (2 ^ r : ℝ)) < 1 := by
  have h2d : 0 < 2 * δ ^ 2 := by positivity
  have hmul : (M + 1 : ℝ) ≤ 2 * δ ^ 2 * (2 ^ r : ℝ) := by
    have := (div_le_iff₀ h2d).mp hr
    push_cast at this
    linarith
  have he2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  have hpow : (2 : ℝ) ^ M < Real.exp (M + 1) := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp only [pow_zero, CharP.cast_eq_zero, zero_add]
      exact (by norm_num : (1 : ℝ) < 2).trans he2
    · calc (2 : ℝ) ^ M < (Real.exp 1) ^ M := pow_lt_pow_left₀ he2 (by norm_num) hM.ne'
        _ = Real.exp M := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ Real.exp (M + 1) := Real.exp_le_exp.mpr (by linarith)
  calc (2 ^ M : ℝ) * Real.exp (-2 * δ ^ 2 * (2 ^ r : ℝ))
      ≤ (2 ^ M : ℝ) * Real.exp (-(M + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ < 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
        exact hpow

/-- **Newman's randomness reduction for `AM[2]-HIP`**: reduces randomness of any `AM[2]-HIP` on a
finite input domain `Stmt × X` to `r` bits (with `|Stmt × X| · exp(-2 δ² 2^r) < 1`), preserving
proof length and query complexity identically while increasing error from `ε` to `ε + δ`. -/
theorem AM2HIP.newman_reduce {Stmt X : Type*} [Fintype Stmt] [Fintype X] {n' : ℕ}
    (P : AM2HIP Stmt n') {enc : X → BitString n'} {L : Set (Stmt × X)}
    {ε δ : ℝ} (hδ : 0 ≤ δ) (hP : P.DecidesWithError ε enc L) {r : ℕ}
    (hr : (Fintype.card (Stmt × X) : ℝ) * Real.exp (-2 * δ ^ 2 * (2 ^ r : ℝ)) < 1) :
    ∃ Q : AM2HIP Stmt n',
      Q.randBits = r ∧ Q.proofBits = P.proofBits ∧ Q.queryCount = P.queryCount ∧
      Q.DecidesWithError (ε + δ) enc L := by
  classical
  let bad : Stmt × X → BitString P.randBits → Bool := fun p ω ↦
    if p ∈ L then
      if ¬∃ π : BitString P.proofBits, P.accepts p.1 (enc p.2) ω π = true then true else false
    else
      if ∃ π : BitString P.proofBits, P.accepts p.1 (enc p.2) ω π = true then true else false
  have hbad (p : Stmt × X) :
      ((univ.filter fun ω : BitString P.randBits ↦ bad p ω = true).card : ℝ) /
        Fintype.card (BitString P.randBits) ≤ ε := by
    have hcard : (Fintype.card (BitString P.randBits) : ℝ) = 2 ^ P.randBits := by simp
    rw [hcard]
    by_cases hp : p ∈ L
    · have h1 := (hP p.1 p.2).1 hp
      simp only [AM2HIP.acceptProb] at h1
      have hcomp : ((univ.filter fun ω : BitString P.randBits ↦ bad p ω = true).card : ℝ) +
          ((univ.filter fun ω : BitString P.randBits ↦
            ∃ π : BitString P.proofBits, P.accepts p.1 (enc p.2) ω π = true).card : ℝ) =
          (2 ^ P.randBits : ℝ) := by
        have hnat := card_filter_add_card_filter_not (s := (univ : Finset (BitString P.randBits)))
          fun ω ↦ ∃ π : BitString P.proofBits, P.accepts p.1 (enc p.2) ω π = true
        have heq : (univ.filter fun ω : BitString P.randBits ↦ bad p ω = true) =
            univ.filter fun ω ↦ ¬∃ π : BitString P.proofBits,
              P.accepts p.1 (enc p.2) ω π = true := by
          ext ω; simp [bad, hp]
        rw [heq]
        exact_mod_cast (by
          rw [add_comm]
          simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            using hnat)
      have hpos : (0 : ℝ) < 2 ^ P.randBits := by positivity
      rw [div_le_iff₀ hpos]
      rw [le_div_iff₀ hpos] at h1
      linarith
    · have h2 := (hP p.1 p.2).2 hp
      simp only [AM2HIP.acceptProb] at h2
      have heq : (univ.filter fun ω : BitString P.randBits ↦ bad p ω = true) =
          univ.filter fun ω ↦ ∃ π : BitString P.proofBits,
            P.accepts p.1 (enc p.2) ω π = true := by
        ext ω; simp [bad, hp]
      rw [heq]
      exact h2
  obtain ⟨f, hf⟩ := exists_newman_samples bad hδ hbad hr
  refine ⟨⟨r, P.proofBits, P.queryCount,
    fun stmt t π ↦ P.queries stmt (f t) π,
    fun stmt t π ans ↦ P.decide stmt (f t) π ans⟩, rfl, rfl, rfl, fun stmt x ↦ ?_⟩
  constructor
  · intro hmem
    have hfi := hf (stmt, x)
    have hpos : (0 : ℝ) < 2 ^ r := by positivity
    have hcomp : ((univ.filter fun t : BitString r ↦ bad (stmt, x) (f t) = true).card : ℝ) +
        ((univ.filter fun t : BitString r ↦
          ∃ π : BitString P.proofBits, P.accepts stmt (enc x) (f t) π = true).card : ℝ) =
        (2 ^ r : ℝ) := by
      have hnat := card_filter_add_card_filter_not (s := (univ : Finset (BitString r)))
        fun t ↦ ∃ π : BitString P.proofBits, P.accepts stmt (enc x) (f t) π = true
      have heq : (univ.filter fun t : BitString r ↦ bad (stmt, x) (f t) = true) =
          univ.filter fun t ↦ ¬∃ π : BitString P.proofBits,
            P.accepts stmt (enc x) (f t) π = true := by
        ext t; simp [bad, hmem]
      rw [heq]
      exact_mod_cast (by
        rw [add_comm]
        simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          using hnat)
    rw [AM2HIP.acceptProb, le_div_iff₀ hpos]
    rw [div_le_iff₀ hpos] at hfi
    change (1 - (ε + δ)) * (2 ^ r : ℝ) ≤
      ((univ.filter fun t : BitString r ↦
        ∃ π : BitString P.proofBits, P.accepts stmt (enc x) (f t) π = true).card : ℝ)
    linarith
  · intro hnmem
    have hfi := hf (stmt, x)
    have heq : (univ.filter fun t : BitString r ↦ bad (stmt, x) (f t) = true) =
        univ.filter fun t ↦ ∃ π : BitString P.proofBits,
          P.accepts stmt (enc x) (f t) π = true := by
      ext t; simp [bad, hnmem]
    rw [heq] at hfi
    exact hfi

end Newman

/-! ### Generic Linear-Code AM[2]-HIP Compilers (Corollary 6) -/

/-- Helper relating `sup'` of `0`/`1`-valued functions on a finite nonempty type to an indicator.
-/
private theorem sup'_toNat_eq_ite {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → Bool)
    [Decidable (∃ i, f i = true)] :
    univ.sup' univ_nonempty (fun i ↦ ((f i).toNat : ℚ)) =
      (((if ∃ i, f i = true then 1 else 0 : ℕ)) : ℚ) := by
  by_cases hex : ∃ i, f i = true
  · simp only [ite_eq_left hex, Nat.cast_one]
    obtain ⟨i₀, hi₀⟩ := hex
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by cases f i <;> norm_num) ?_
    have hle : ((f i₀).toNat : ℚ) ≤ univ.sup' univ_nonempty (fun i ↦ ((f i).toNat : ℚ)) :=
      Finset.le_sup' (f := fun i ↦ ((f i).toNat : ℚ)) (mem_univ i₀)
    simpa [hi₀] using hle
  · simp only [ite_eq_right hex, Nat.cast_zero]
    push Not at hex
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp [hex i]) ?_
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (Finset.le_sup' (f := fun i ↦ ((f i).toNat : ℚ)) (mem_univ i₀)).trans' (by positivity)

/-- The streaming algorithm that evaluates `q` linear parities of a `(Fin m × Bool)` stream in a
single pass using `q` bits of memory, and feeds the resulting `q`-bit vector to `finish`. -/
def linearParityStreamAlg {m n' q : ℕ} (T : LinearCode m n') (idxs : Fin q → Fin n')
    (finish : BitString q → Bool) :
    Cslib.Streaming.Algorithm (BitString q) (Fin m × Bool) Bool where
  init := 0
  update st item := fun t ↦ st t + bitEquiv (T (Pi.single item.1 1) (idxs t)) * item.2
  output := finish

/-- On any duplicate-free stream containing exactly the pairs `(i, x i)` in any order,
`linearParityStreamAlg` computes the exact queried bits of `evalLinearCode T x`. -/
theorem linearParityStreamAlg_run_of_nodup {m n' q : ℕ} (T : LinearCode m n')
    (idxs : Fin q → Fin n') (finish : BitString q → Bool) (x : BitString m)
    {l : List (Fin m × Bool)} (hnodup : l.Nodup) (hmem : ∀ p : Fin m × Bool, p ∈ l ↔ x p.1 = p.2) :
    (linearParityStreamAlg T idxs finish).run l =
      finish (fun t ↦ evalLinearCode T x (idxs t)) := by
  have hfold : ∀ (s : List (Fin m × Bool)) (st : BitString q) (t : Fin q),
      (linearParityStreamAlg T idxs finish).stateFrom st s t =
        st t + (s.map fun item ↦ bitEquiv (T (Pi.single item.1 1) (idxs t)) * item.2).sum := by
    intro s
    induction s with
    | nil => intro st t; simp [Algorithm.stateFrom]
    | cons a s ih =>
      intro st t
      rw [Algorithm.stateFrom_cons, ih]
      simp only [linearParityStreamAlg, List.map_cons, List.sum_cons, add_assoc]
  have htoFinset : l.toFinset = (univ : Finset (Fin m)).image fun i ↦ (i, x i) := by
    apply Finset.ext
    intro ⟨i, b⟩
    simp only [List.mem_toFinset, hmem, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
      exists_eq_left]
  change finish ((linearParityStreamAlg T idxs finish).stateFrom
    (linearParityStreamAlg T idxs finish).init l) = _
  congr 1
  funext t
  rw [hfold, evalLinearCode_apply_eq_sum]
  simp only [linearParityStreamAlg, Pi.zero_apply, zero_add]
  rw [← List.sum_toFinset _ hnodup, htoFinset,
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.1 h).1)]

/-- On `graphStream x`, `linearParityStreamAlg` computes the exact queried bits of
`evalLinearCode T x`. -/
theorem linearParityStreamAlg_run_graphStream {m n' q : ℕ} (T : LinearCode m n')
    (idxs : Fin q → Fin n') (finish : BitString q → Bool) (x : BitString m) :
    (linearParityStreamAlg T idxs finish).run (graphStream x) =
      finish (fun t ↦ evalLinearCode T x (idxs t)) :=
  linearParityStreamAlg_run_of_nodup T idxs finish x (nodup_graphStream x)
    (fun _ ↦ mem_graphStream)

/-- **Generic AM[2]-HIP to AM[2]-DS compiler for linear codes**: any `AM[2]-HIP` making `q`
non-adaptive queries to a linear code `T(x)` compiles to an `AM[2]-DS` protocol with identical
randomness, identical proof length, and `q` bits of verifier streaming space. -/
def AM2HIP.toAM2DS {m n' : ℕ} (T : LinearCode m n') (P : AM2HIP Unit n') :
    AMDS (Fin m × Bool) where
  shape := [(.arthur, P.randBits), (.merlin, P.proofBits)]
  spaceBits := P.queryCount
  streamAlg τ :=
    let r : BitString P.randBits := BitString.ofList P.randBits (τ.take P.randBits)
    let π : BitString P.proofBits := BitString.ofList P.proofBits (τ.drop P.randBits)
    linearParityStreamAlg T (P.queries () r π) (P.decide () r π)

theorem AM2HIP.toAM2DS_isAM2 {m n' : ℕ} (T : LinearCode m n') (P : AM2HIP Unit n') :
    (P.toAM2DS T).IsAMk 2 := by
  rfl

theorem AM2HIP.toAM2DS_randBits {m n' : ℕ} (T : LinearCode m n') (P : AM2HIP Unit n') :
    (P.toAM2DS T).randBits = P.randBits := by
  simp [AM2HIP.toAM2DS, AMDS.randBits, arthurBits]

theorem AM2HIP.toAM2DS_proofBits {m n' : ℕ} (T : LinearCode m n') (P : AM2HIP Unit n') :
    (P.toAM2DS T).proofBits = P.proofBits := by
  simp [AM2HIP.toAM2DS, AMDS.proofBits, merlinBits]

theorem AM2HIP.toAM2DS_spaceBits {m n' : ℕ} (T : LinearCode m n') (P : AM2HIP Unit n') :
    (P.toAM2DS T).spaceBits = P.queryCount := by
  rfl

theorem AM2HIP.toAM2DS_acceptProb {m n' : ℕ} (T : LinearCode m n') (P : AM2HIP Unit n')
    (x : BitString m) :
    ((P.toAM2DS T).acceptProb (graphStream x) : ℝ) = P.acceptProb () (evalLinearCode T x) := by
  classical
  have hval : (P.toAM2DS T).acceptProb (graphStream x) =
      ((univ.filter fun r : BitString P.randBits ↦
        ∃ π : BitString P.proofBits, P.accepts () (evalLinearCode T x) r π = true).card : ℚ) /
        2 ^ P.randBits := by
    simp only [AMDS.acceptProb, toAM2DS, value_arthur, value_merlin_true, value_nil,
      List.append_nil]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrun (π : BitString P.proofBits) :
        (linearParityStreamAlg T
          (P.queries ()
            (BitString.ofList P.randBits ((List.ofFn r ++ List.ofFn π).take P.randBits))
            (BitString.ofList P.proofBits ((List.ofFn r ++ List.ofFn π).drop P.randBits)))
          (P.decide ()
            (BitString.ofList P.randBits ((List.ofFn r ++ List.ofFn π).take P.randBits))
            (BitString.ofList P.proofBits ((List.ofFn r ++ List.ofFn π).drop P.randBits)))).run
          (graphStream x) = P.accepts () (evalLinearCode T x) r π := by
      have htake : (List.ofFn r ++ List.ofFn π).take P.randBits = List.ofFn r :=
        List.take_left' List.length_ofFn
      have hdrop : (List.ofFn r ++ List.ofFn π).drop P.randBits = List.ofFn π :=
        List.drop_left' List.length_ofFn
      rw [htake, hdrop, BitString.ofList_ofFn, BitString.ofList_ofFn,
        linearParityStreamAlg_run_graphStream]
      rfl
    simp only [hrun]
    exact sup'_toNat_eq_ite fun π ↦ P.accepts () (evalLinearCode T x) r π
  rw [hval, AM2HIP.acceptProb]
  push_cast
  rfl

theorem AM2HIP.toAM2DS_decidesWithError {m n' : ℕ} (T : LinearCode m n') (P : AM2HIP Unit n')
    {δ : ℚ} {L : Set (BitString m)}
    (hP : P.DecidesWithError (δ : ℝ) (evalLinearCode T) {p | p.2 ∈ L}) :
    (P.toAM2DS T).DecidesBitsWithError δ L := by
  intro x
  have h := hP () x
  constructor
  · intro hx
    have h1 := h.1 hx
    rw [← toAM2DS_acceptProb T P x] at h1
    exact_mod_cast h1
  · intro hx
    have h2 := h.2 hx
    rw [← toAM2DS_acceptProb T P x] at h2
    exact_mod_cast h2

/-- **Generic AM[2]-HIP to AM[2]-CC compiler for linear codes**: given an `AM[2]-HIP` making `q`
non-adaptive queries to a linear code `T(x, y) = T₁(x) + T₂(y)`, Merlin additionally sends the
`q` bits of `T₁(x)` and `q` bits of `T₂(y)` at the queried indices; Alice checks `T₁(x)` and the
HIP decision, Bob checks `T₂(y)` and the HIP decision. Communication is `proofBits + 2 * q`. -/
def AM2HIP.toAM2CC {n n' : ℕ} (T : LinearCode (n + n) n') (P : AM2HIP Unit n') :
    AM2CC (BitString n) (BitString n) where
  randBits := P.randBits
  commBits := P.proofBits + (P.queryCount + P.queryCount)
  aliceDecide x r msg :=
    let π := fstBits msg
    let ab := sndBits msg
    let a := fstBits ab
    let b := sndBits ab
    (if ∀ t : Fin P.queryCount,
        a t = evalLinearCode (leftLinearCode T) x (P.queries () r π t) then true else false)
      && P.decide () r π (a + b)
  bobDecide y r msg :=
    let π := fstBits msg
    let ab := sndBits msg
    let a := fstBits ab
    let b := sndBits ab
    (if ∀ t : Fin P.queryCount,
        b t = evalLinearCode (rightLinearCode T) y (P.queries () r π t) then true else false)
      && P.decide () r π (a + b)

theorem AM2HIP.toAM2CC_randBits {n n' : ℕ} (T : LinearCode (n + n) n') (P : AM2HIP Unit n') :
    (P.toAM2CC T).randBits = P.randBits := by
  rfl

theorem AM2HIP.toAM2CC_commBits {n n' : ℕ} (T : LinearCode (n + n) n') (P : AM2HIP Unit n') :
    (P.toAM2CC T).commBits = P.proofBits + 2 * P.queryCount := by
  change P.proofBits + (P.queryCount + P.queryCount) = P.proofBits + 2 * P.queryCount
  omega

theorem AM2HIP.toAM2CC_acceptProb {n n' : ℕ} (T : LinearCode (n + n) n') (P : AM2HIP Unit n')
    (x y : BitString n) :
    (P.toAM2CC T).acceptProb x y = P.acceptProb () (evalLinearCode T (Fin.append x y)) := by
  have hiff (r : BitString P.randBits) :
      (∃ msg : BitString (P.toAM2CC T).commBits, (P.toAM2CC T).accepts x y r msg = true) ↔
      (∃ π : BitString P.proofBits,
        P.accepts () (evalLinearCode T (Fin.append x y)) r π = true) := by
    simp only [AM2CC.accepts, toAM2CC, Bool.and_eq_true, ite_eq_left_iff, Bool.false_eq_true,
      imp_false, not_not]
    constructor
    · rintro ⟨msg, ⟨ha, hd⟩, ⟨hb, _⟩⟩
      refine ⟨fstBits msg, ?_⟩
      rw [AM2HIP.accepts]
      convert hd using 2
      funext t
      rw [evalLinearCode_append, Pi.add_apply, ← ha t, ← hb t, Pi.add_apply]
    · rintro ⟨π, hπ⟩
      let a : BitString P.queryCount :=
        fun t ↦ evalLinearCode (leftLinearCode T) x (P.queries () r π t)
      let b : BitString P.queryCount :=
        fun t ↦ evalLinearCode (rightLinearCode T) y (P.queries () r π t)
      refine ⟨Fin.append π (Fin.append a b), ?_⟩
      have hab : a + b = fun t ↦ evalLinearCode T (Fin.append x y) (P.queries () r π t) := by
        funext t
        rw [evalLinearCode_append]
        rfl
      simp only [fstBits_append, sndBits_append, hab]
      exact ⟨⟨fun _ ↦ rfl, hπ⟩, ⟨fun _ ↦ rfl, hπ⟩⟩
  unfold AM2CC.acceptProb AM2HIP.acceptProb
  refine congrArg (fun k : ℕ ↦ (k : ℝ) / (2 ^ P.randBits : ℝ)) ?_
  refine Finset.card_bij (fun r _ ↦ r)
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff r).mp (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ _ _ h ↦ h)
    (fun r hr ↦ ⟨r, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hiff r).mpr (Finset.mem_filter.mp hr).2⟩, rfl⟩)

theorem AM2HIP.toAM2CC_decidesWithError {n n' : ℕ} (T : LinearCode (n + n) n')
    (P : AM2HIP Unit n') {δ : ℝ} {L : Set (BitString n × BitString n)}
    (hP : P.DecidesWithError δ (fun p : BitString n × BitString n ↦
        evalLinearCode T (Fin.append p.1 p.2)) {p | p.2 ∈ L}) :
    (P.toAM2CC T).DecidesWithError δ L := by
  intro x y
  rw [toAM2CC_acceptProb]
  exact hP () (x, y)

/-! ### Babai–Moran Round Collapse and Newman Reduction for AM Data Streaming -/

section AMDSCollapse

private theorem countP_range_eq_card_filter (m : ℕ) (p : ℕ → Bool) :
    (List.range m).countP p = (univ.filter fun i : Fin m ↦ p i.val = true).card := by
  rw [List.countP_eq_length_filter]
  have hnodup : ((List.range m).filter p).Nodup :=
    List.Nodup.filter p List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun k hk ↦ ⟨k, (List.mem_range.mp (List.mem_filter.mp
      (List.mem_toFinset.mp hk)).1)⟩)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (List.mem_filter.mp (List.mem_toFinset.mp hk)).2⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun i hi ↦ ⟨i.val, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr i.2, (Finset.mem_filter.mp hi).2⟩), rfl⟩)

/-- Parallel streaming algorithm running `m` streaming algorithms simultaneously in a single pass
with `m * s` bits of memory, aggregating their outputs via `agg`. -/
def parallelStreamAlg {α : Type*} (m s : ℕ)
    (algs : Fin m → Cslib.Streaming.Algorithm (BitString s) α Bool)
    (agg : (Fin m → Bool) → Bool) :
    Cslib.Streaming.Algorithm (BitString (m * s)) α Bool where
  init := blocksEquiv.symm fun i ↦ (algs i).init
  update st a := blocksEquiv.symm fun i ↦ (algs i).update (block st i) a
  output st := agg fun i ↦ (algs i).output (block st i)

theorem parallelStreamAlg_run {α : Type*} (m s : ℕ)
    (algs : Fin m → Cslib.Streaming.Algorithm (BitString s) α Bool)
    (agg : (Fin m → Bool) → Bool) (stream : List α) :
    (parallelStreamAlg m s algs agg).run stream = agg fun i ↦ (algs i).run stream := by
  have hst : ∀ (l : List α) (q : Fin m → BitString s),
      (parallelStreamAlg m s algs agg).stateFrom (blocksEquiv.symm q) l =
        blocksEquiv.symm fun i ↦ (algs i).stateFrom (q i) l := by
    intro l
    induction l with
    | nil => intro q; rfl
    | cons a l ih =>
      intro q
      simp only [Algorithm.stateFrom_cons, parallelStreamAlg, block_blocksEquiv_symm]
      exact ih fun i ↦ (algs i).update (q i) a
  rw [Algorithm.run, Algorithm.state, parallelStreamAlg]
  change agg (fun i ↦ (algs i).output
    (block ((parallelStreamAlg m s algs agg).stateFrom
      (blocksEquiv.symm fun i ↦ (algs i).init) stream) i)) = _
  rw [hst, block_blocksEquiv_symm]
  rfl

/-- Majority-amplified AM Data Streaming protocol: runs `2 * k` parallel copies of `P` in one pass,
multiplying all message lengths and space complexity by `2 * k`. -/
def AMDS.amplify {α : Type*} (P : AMDS α) (k : ℕ) : AMDS α where
  shape := repeatShape (2 * k) P.shape
  spaceBits := (2 * k) * P.spaceBits
  streamAlg w :=
    parallelStreamAlg (2 * k) P.spaceBits
      (fun i ↦ P.streamAlg (copyTranscript (2 * k) i P.shape w))
      (fun res ↦ decide (k < (univ.filter fun i : Fin (2 * k) ↦ res i = true).card))

theorem AMDS.amplify_run {α : Type*} (P : AMDS α) (k : ℕ) (w : List Bool) (s : List α) :
    ((P.amplify k).streamAlg w).run s =
      majority P.shape k (fun t ↦ (P.streamAlg t).run s) w := by
  simp only [AMDS.amplify, parallelStreamAlg_run, majority, countP_range_eq_card_filter]

theorem AMDS.amplify_acceptProb_ge {α : Type*} (P : AMDS α) (k : ℕ) {s : List α}
    (hs : 2 / 3 ≤ P.acceptProb s) :
    1 - (8 / 9 : ℚ) ^ k ≤ (P.amplify k).acceptProb s := by
  unfold AMDS.acceptProb at hs
  change 1 - (8 / 9 : ℚ) ^ k ≤
    value true (repeatShape (2 * k) P.shape)
      fun w ↦ ((((P.amplify k).streamAlg w).run s).toNat : ℚ)
  have hrun : (fun w ↦ ((((P.amplify k).streamAlg w).run s).toNat : ℚ)) =
      (fun w ↦ ((majority P.shape k (fun t ↦ (P.streamAlg t).run s) w).toNat : ℚ)) :=
    funext fun w ↦ by rw [AMDS.amplify_run]
  rw [hrun]
  exact value_majority_ge P.shape k (fun t ↦ (P.streamAlg t).run s) (by linarith)

theorem AMDS.amplify_acceptProb_le {α : Type*} (P : AMDS α) (k : ℕ) {s : List α}
    (hs : P.acceptProb s ≤ 1 / 3) :
    (P.amplify k).acceptProb s ≤ (8 / 9 : ℚ) ^ k / 2 := by
  unfold AMDS.acceptProb at hs
  change value true (repeatShape (2 * k) P.shape)
      (fun w ↦ ((((P.amplify k).streamAlg w).run s).toNat : ℚ)) ≤ (8 / 9 : ℚ) ^ k / 2
  have hrun : (fun w ↦ ((((P.amplify k).streamAlg w).run s).toNat : ℚ)) =
      (fun w ↦ ((majority P.shape k (fun t ↦ (P.streamAlg t).run s) w).toNat : ℚ)) :=
    funext fun w ↦ by rw [AMDS.amplify_run]
  rw [hrun]
  exact value_majority_le P.shape k (fun t ↦ (P.streamAlg t).run s) (by linarith)

/-- Merge two consecutive Arthur moves in an AM Data Streaming protocol without changing the
streaming verifier, space, proof length, or acceptance probability. -/
def AMDS.mergeArthur {α : Type*} (P : AMDS α) (σ τ : List (AMMove × ℕ)) (p₁ p₂ : ℕ)
    (_hshape : P.shape = σ ++ (.arthur, p₁) :: (.arthur, p₂) :: τ) : AMDS α where
  shape := σ ++ (.arthur, p₁ + p₂) :: τ
  spaceBits := P.spaceBits
  streamAlg := P.streamAlg

theorem AMDS.mergeArthur_acceptProb {α : Type*} (P : AMDS α) (σ τ : List (AMMove × ℕ))
    (p₁ p₂ : ℕ) (hshape : P.shape = σ ++ (.arthur, p₁) :: (.arthur, p₂) :: τ) (s : List α) :
    (P.mergeArthur σ τ p₁ p₂ hshape).acceptProb s = P.acceptProb s := by
  simp only [AMDS.acceptProb, AMDS.mergeArthur, hshape]
  exact (value_merge_arthur true σ τ p₁ p₂ _).symm

theorem AMDS.mergeArthur_decidesOn {α : Type*} (P : AMDS α) (σ τ : List (AMMove × ℕ))
    (p₁ p₂ : ℕ) (hshape : P.shape = σ ++ (.arthur, p₁) :: (.arthur, p₂) :: τ)
    {Valid L : Set (List α)} (hP : P.DecidesOn Valid L) :
    (P.mergeArthur σ τ p₁ p₂ hshape).DecidesOn Valid L := fun s hs ↦ by
  rw [AMDS.mergeArthur_acceptProb]
  exact hP s hs

/-- Merge two consecutive Merlin moves in an AM Data Streaming protocol without changing the
streaming verifier, space, proof length, or acceptance probability. -/
def AMDS.mergeMerlin {α : Type*} (P : AMDS α) (σ τ : List (AMMove × ℕ)) (q₁ q₂ : ℕ)
    (_hshape : P.shape = σ ++ (.merlin, q₁) :: (.merlin, q₂) :: τ) : AMDS α where
  shape := σ ++ (.merlin, q₁ + q₂) :: τ
  spaceBits := P.spaceBits
  streamAlg := P.streamAlg

theorem AMDS.mergeMerlin_acceptProb {α : Type*} (P : AMDS α) (σ τ : List (AMMove × ℕ))
    (q₁ q₂ : ℕ) (hshape : P.shape = σ ++ (.merlin, q₁) :: (.merlin, q₂) :: τ) (s : List α) :
    (P.mergeMerlin σ τ q₁ q₂ hshape).acceptProb s = P.acceptProb s := by
  simp only [AMDS.acceptProb, AMDS.mergeMerlin, hshape]
  exact (value_merge_merlin σ τ q₁ q₂ _).symm

theorem AMDS.mergeMerlin_decidesOn {α : Type*} (P : AMDS α) (σ τ : List (AMMove × ℕ))
    (q₁ q₂ : ℕ) (hshape : P.shape = σ ++ (.merlin, q₁) :: (.merlin, q₂) :: τ)
    {Valid L : Set (List α)} (hP : P.DecidesOn Valid L) :
    (P.mergeMerlin σ τ q₁ q₂ hshape).DecidesOn Valid L := fun s hs ↦ by
  rw [AMDS.mergeMerlin_acceptProb]
  exact hP s hs

/-- Transparent verifier for the Babai–Moran swap step on transcripts. -/
private def swapCheck (L P_len q : ℕ) (g' : List (AMMove × ℕ)) (k : ℕ) (V : List Bool → Bool)
    (w : List Bool) : Bool :=
  majority g' k (fun u ↦ V (w.take L ++ ((w.drop (L + P_len)).take q ++ u)))
    ((w.drop L).take P_len ++ w.drop (L + P_len + q))

private theorem swapCheck_apply {L P_len q : ℕ} (g' : List (AMMove × ℕ)) (k : ℕ)
    (V : List Bool → Bool)
    {s : List Bool} (hs : s.length = L) (R : Fin P_len → Bool) (y : Fin q → Bool) (t : List Bool) :
    swapCheck L P_len q g' k V (s ++ (List.ofFn R ++ (List.ofFn y ++ t))) =
      majority g' k (fun u ↦ V (s ++ (List.ofFn y ++ u))) (List.ofFn R ++ t) := by
  have e2 : ((s ++ (List.ofFn R ++ (List.ofFn y ++ t))).drop (L + P_len)).take q = List.ofFn y := by
    rw [← List.append_assoc, List.drop_left' (by simp [hs]), List.take_left' List.length_ofFn]
  have e4 : (s ++ (List.ofFn R ++ (List.ofFn y ++ t))).drop (L + P_len + q) = t := by
    rw [← List.append_assoc, ← List.append_assoc, List.drop_left' (by simp [hs]; omega)]
  rw [swapCheck, List.take_left' hs, e2, List.drop_left' hs, List.take_left' List.length_ofFn, e4]

private theorem swapCheck_value_le (σ τ : List (AMMove × ℕ)) (q p k : ℕ) (V : List Bool → Bool) :
    value true (σ ++ (.arthur, 2 * k * p) :: (.merlin, q) :: repeatShape (2 * k) τ)
        (fun w ↦ ((swapCheck (transcriptLength σ) (2 * k * p) q ((.arthur, p) :: τ) k V w).toNat :
          ℚ)) ≤
      3 * value true (σ ++ (.merlin, q) :: (.arthur, p) :: τ) (fun w ↦ ((V w).toNat : ℚ)) +
        2 ^ q * ((8 / 9) ^ k / 2) := by
  rw [value_append, value_append, ← value_affine _ _ _ (by norm_num : (0 : ℚ) ≤ 3)]
  refine value_mono_of_length _ _ fun s hs ↦ ?_
  rw [value_arthur, value_merlin_true]
  simp only [value_merlin_true, swapCheck_apply _ _ _ hs]
  let W : (Fin q → Bool) → List Bool → Bool := fun y u ↦ V (s ++ (List.ofFn y ++ u))
  let H : (Fin (2 * k * p) → Bool) → (Fin q → Bool) → ℚ := fun R y ↦
    value true (repeatShape (2 * k) τ) fun t ↦
      ((majority ((.arthur, p) :: τ) k (W y) (List.ofFn R ++ t)).toNat : ℚ)
  have hH0 (R y) : 0 ≤ H R y := value_nonneg _ _ fun _ ↦ by positivity
  have hH1 (R y) : H R y ≤ 1 := value_le_one _ _ fun t ↦ by
    cases majority ((.arthur, p) :: τ) k (W y) (List.ofFn R ++ t) <;> norm_num
  have hP : (0 : ℚ) < 2 ^ (2 * k * p) := by positivity
  set m := univ.sup' univ_nonempty fun y : Fin q → Bool ↦
    value true ((.arthur, p) :: τ) fun u ↦ ((W y u).toNat : ℚ)
  have hm0 : 0 ≤ m := (value_nonneg _ _ fun _ ↦ by positivity).trans
    (le_sup' (fun y ↦ value true ((.arthur, p) :: τ) fun u ↦ ((W y u).toNat : ℚ))
      (mem_univ fun _ ↦ false))
  have hε : (0 : ℚ) ≤ 2 ^ q * ((8 / 9) ^ k / 2) := by positivity
  change (∑ R, univ.sup' univ_nonempty (H R)) / 2 ^ (2 * k * p) ≤ 3 * m + 2 ^ q * ((8 / 9) ^ k / 2)
  by_cases hc : 1 ≤ 3 * m
  · have hle1 : (∑ R, univ.sup' univ_nonempty (H R)) / 2 ^ (2 * k * p) ≤ 1 := by
      rw [div_le_one hP]
      calc _ ≤ ∑ _R : Fin (2 * k * p) → Bool, (1 : ℚ) :=
            sum_le_sum fun R _ ↦ sup'_le _ _ fun y _ ↦ hH1 R y
        _ = _ := by simp
    exact hle1.trans (by linarith)
  · push Not at hc
    have hF (y : Fin q → Bool) : (∑ R, H R y) / 2 ^ (2 * k * p) ≤ (8 / 9) ^ k / 2 :=
      value_majority_le ((.arthur, p) :: τ) k (W y) (by
        linarith [le_sup' (fun y ↦ value true ((.arthur, p) :: τ) fun u ↦ ((W y u).toNat : ℚ))
          (mem_univ y)])
    calc (∑ R, univ.sup' univ_nonempty (H R)) / 2 ^ (2 * k * p)
        ≤ (∑ R, ∑ y, H R y) / 2 ^ (2 * k * p) := by
          gcongr with R
          exact sup'_le _ _ fun y _ ↦ single_le_sum (fun j _ ↦ hH0 R j) (mem_univ y)
      _ = ∑ y, (∑ R, H R y) / 2 ^ (2 * k * p) := by
          rw [sum_comm]; simp only [div_eq_mul_inv, sum_mul]
      _ ≤ ∑ _y : Fin q → Bool, (8 / 9 : ℚ) ^ k / 2 := sum_le_sum fun y _ ↦ hF y
      _ = 2 ^ q * ((8 / 9) ^ k / 2) := by simp
      _ ≤ _ := by linarith

private theorem swapCheck_value_ge (σ τ : List (AMMove × ℕ)) (q p k : ℕ) (V : List Bool → Bool) :
    3 * value true (σ ++ (.merlin, q) :: (.arthur, p) :: τ) (fun w ↦ ((V w).toNat : ℚ)) +
        (-2 - (8 / 9) ^ k) ≤
      value true (σ ++ (.arthur, 2 * k * p) :: (.merlin, q) :: repeatShape (2 * k) τ)
        (fun w ↦ ((swapCheck (transcriptLength σ) (2 * k * p) q ((.arthur, p) :: τ) k V w).toNat :
          ℚ)) := by
  rw [value_append, value_append, ← value_affine _ _ _ (by norm_num : (0 : ℚ) ≤ 3)]
  refine value_mono_of_length _ _ fun s hs ↦ ?_
  rw [value_arthur, value_merlin_true]
  simp only [value_merlin_true, swapCheck_apply _ _ _ hs]
  let W : (Fin q → Bool) → List Bool → Bool := fun y u ↦ V (s ++ (List.ofFn y ++ u))
  let H : (Fin (2 * k * p) → Bool) → (Fin q → Bool) → ℚ := fun R y ↦
    value true (repeatShape (2 * k) τ) fun t ↦
      ((majority ((.arthur, p) :: τ) k (W y) (List.ofFn R ++ t)).toNat : ℚ)
  have hH0 (R y) : 0 ≤ H R y := value_nonneg _ _ fun _ ↦ by positivity
  have hP : (0 : ℚ) < 2 ^ (2 * k * p) := by positivity
  have hrhs : 0 ≤ (∑ R, univ.sup' univ_nonempty (H R)) / 2 ^ (2 * k * p) :=
    div_nonneg (sum_nonneg fun R _ ↦ (hH0 R fun _ ↦ false).trans
      (le_sup' (H R) (mem_univ _))) hP.le
  obtain ⟨y₀, _, hy₀⟩ := exists_mem_eq_sup' univ_nonempty (fun y : Fin q → Bool ↦
    value true ((.arthur, p) :: τ) fun u ↦ ((W y u).toNat : ℚ))
  change 3 * (univ.sup' univ_nonempty fun y : Fin q → Bool ↦
      value true ((.arthur, p) :: τ) fun u ↦ ((W y u).toNat : ℚ)) + (-2 - (8 / 9) ^ k) ≤
    (∑ R, univ.sup' univ_nonempty (H R)) / 2 ^ (2 * k * p)
  rw [hy₀]
  have hpow : (0 : ℚ) ≤ (8 / 9) ^ k := by positivity
  by_cases hc : 2 ≤ 3 * value true ((.arthur, p) :: τ) (fun u ↦ ((W y₀ u).toNat : ℚ))
  · have hF : 1 - (8 / 9) ^ k ≤ (∑ R, H R y₀) / 2 ^ (2 * k * p) :=
      value_majority_ge ((.arthur, p) :: τ) k (W y₀) hc
    have hv1 : value true ((.arthur, p) :: τ) (fun u ↦ ((W y₀ u).toNat : ℚ)) ≤ 1 :=
      value_le_one _ _ fun t ↦ by cases W y₀ t <;> norm_num
    linarith [div_le_div_of_nonneg_right
      (sum_le_sum (s := univ) fun R _ ↦ le_sup' (s := univ) (f := H R) (mem_univ y₀)) hP.le]
  · linarith [not_le.mp hc]

/-- **Babai–Moran swap for AM Data Streaming**: swaps a Merlin move of `q` bits past an Arthur move
of `p` bits (`σ M(q) A(p) τ → (48σ) A(2k·48p) M(48q) (2k·48τ)` with `k = 6 (48 q + 4)`),
multiplying verifier space by `2 k · 48` while preserving completeness `≥ 2/3` and soundness
`≤ 1/3`. -/
def AMDS.swap {α : Type*} (P : AMDS α) (σ τ : List (AMMove × ℕ)) (q p : ℕ)
    (_hshape : P.shape = σ ++ (.merlin, q) :: (.arthur, p) :: τ) : AMDS α :=
  let P₁ := P.amplify 24
  let k := 6 * (48 * q + 4)
  let L := transcriptLength (repeatShape 48 σ)
  let P_len := 2 * k * (48 * p)
  let q_len := 48 * q
  let g' := (.arthur, 48 * p) :: repeatShape 48 τ
  { shape := repeatShape 48 σ ++ (.arthur, P_len) :: (.merlin, q_len) ::
      repeatShape (2 * k) (repeatShape 48 τ)
    spaceBits := (2 * k) * P₁.spaceBits
    streamAlg := fun w ↦
      parallelStreamAlg (2 * k) P₁.spaceBits
        (fun i ↦ P₁.streamAlg (w.take L ++
          ((w.drop (L + P_len)).take q_len ++
            copyTranscript (2 * k) i g' ((w.drop L).take P_len ++ w.drop (L + P_len + q_len)))))
        (fun res ↦ decide (k < (univ.filter fun i : Fin (2 * k) ↦ res i = true).card)) }

private theorem AMDS.swap_run {α : Type*} (P : AMDS α) (σ τ : List (AMMove × ℕ)) (q p : ℕ)
    (hshape : P.shape = σ ++ (.merlin, q) :: (.arthur, p) :: τ) (w : List Bool) (s : List α) :
    ((P.swap σ τ q p hshape).streamAlg w).run s =
      swapCheck (transcriptLength (repeatShape 48 σ))
        (2 * (6 * (48 * q + 4)) * (48 * p)) (48 * q)
        ((.arthur, 48 * p) :: repeatShape 48 τ) (6 * (48 * q + 4))
        (fun t ↦ ((P.amplify 24).streamAlg t).run s) w := by
  simp only [AMDS.swap, parallelStreamAlg_run, swapCheck, majority, countP_range_eq_card_filter]

private theorem two_pow_mul_eight_ninths_pow_le (q : ℕ) :
    (2 : ℚ) ^ q * ((8 / 9) ^ (6 * (q + 4)) / 2) ≤ 1 / 32 := by
  have h := eight_ninths_pow_le (q + 4)
  calc (2 : ℚ) ^ q * ((8 / 9) ^ (6 * (q + 4)) / 2)
      ≤ 2 ^ q * ((1 / 2) ^ (q + 4) / 2) := by gcongr
    _ = 1 / 32 := by
      rw [pow_add, ← mul_div_assoc, ← mul_assoc, ← mul_pow]
      norm_num

/-- Soundness and completeness preservation of `AMDS.swap` (Babai–Moran). -/
theorem AMDS.swap_decidesOn {α : Type*} (P : AMDS α) (σ τ : List (AMMove × ℕ)) (q p : ℕ)
    (hshape : P.shape = σ ++ (.merlin, q) :: (.arthur, p) :: τ)
    {Valid L : Set (List α)} (hP : P.DecidesOn Valid L) :
    (P.swap σ τ q p hshape).DecidesOn Valid L := by
  intro s hs
  let k := 6 * (48 * q + 4)
  have hrep : repeatShape 48 σ ++ (.merlin, 48 * q) :: (.arthur, 48 * p) :: repeatShape 48 τ =
      repeatShape 48 P.shape := by
    simp [hshape, repeatShape]
  have hrun : (fun w ↦ ((((P.swap σ τ q p hshape).streamAlg w).run s).toNat : ℚ)) =
      (fun w ↦ ((swapCheck (transcriptLength (repeatShape 48 σ)) (2 * k * (48 * p)) (48 * q)
        ((.arthur, 48 * p) :: repeatShape 48 τ) k
        (fun t ↦ ((P.amplify 24).streamAlg t).run s) w).toNat : ℚ)) :=
    funext fun w ↦ by rw [AMDS.swap_run P σ τ q p hshape w s]
  have hle := swapCheck_value_le (repeatShape 48 σ) (repeatShape 48 τ) (48 * q) (48 * p) k
    (fun t ↦ ((P.amplify 24).streamAlg t).run s)
  have hge := swapCheck_value_ge (repeatShape 48 σ) (repeatShape 48 τ) (48 * q) (48 * p) k
    (fun t ↦ ((P.amplify 24).streamAlg t).run s)
  rw [hrep] at hle hge
  have hε : (2 : ℚ) ^ (48 * q) * ((8 / 9) ^ k / 2) ≤ 1 / 32 :=
    two_pow_mul_eight_ninths_pow_le (48 * q)
  have hε1 : (8 / 9 : ℚ) ^ k ≤ 1 / 16 := by
    calc (8 / 9 : ℚ) ^ k ≤ (1 / 2 : ℚ) ^ (48 * q + 4) := eight_ninths_pow_le _
      _ ≤ (1 / 2) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 16 := by norm_num
  have h24 : (8 / 9 : ℚ) ^ 24 ≤ 1 / 16 := by norm_num
  have hval_amp : value true (repeatShape 48 P.shape)
      (fun w ↦ ((((P.amplify 24).streamAlg w).run s).toNat : ℚ)) = (P.amplify 24).acceptProb s := by
    rfl
  rw [hval_amp] at hle hge
  have hacc : (P.swap σ τ q p hshape).acceptProb s =
      value true (repeatShape 48 σ ++ (.arthur, 2 * k * (48 * p)) :: (.merlin, 48 * q) ::
        repeatShape (2 * k) (repeatShape 48 τ))
      (fun w ↦ ((swapCheck (transcriptLength (repeatShape 48 σ)) (2 * k * (48 * p)) (48 * q)
        ((.arthur, 48 * p) :: repeatShape 48 τ) k
        (fun t ↦ ((P.amplify 24).streamAlg t).run s) w).toNat : ℚ)) := by
    rw [AMDS.acceptProb, hrun]
    rfl
  constructor
  · intro hmem
    have hPs : 2 / 3 ≤ P.acceptProb s := by linarith [(hP s hs).1 hmem]
    have hamp := P.amplify_acceptProb_ge 24 hPs
    rw [hacc]
    linarith
  · intro hnmem
    have hPs : P.acceptProb s ≤ 1 / 3 := (hP s hs).2 hnmem
    have hamp := P.amplify_acceptProb_le 24 hPs
    rw [hacc]
    linarith

private theorem AMDS.swap_congr {α : Type*} (P : AMDS α) (σ τ : List (AMMove × ℕ)) (q p : ℕ)
    (hshape : P.shape = σ ++ (.merlin, q) :: (.arthur, p) :: τ) {s₁ s₂ : List α}
    (h : ∀ τ', (P.streamAlg τ').run s₁ = (P.streamAlg τ').run s₂) :
    ∀ τ', ((P.swap σ τ q p hshape).streamAlg τ').run s₁ =
      ((P.swap σ τ q p hshape).streamAlg τ').run s₂ := by
  intro τ'
  have hamp : ∀ t, ((P.amplify 24).streamAlg t).run s₁ = ((P.amplify 24).streamAlg t).run s₂ := by
    intro t
    rw [AMDS.amplify_run, AMDS.amplify_run]
    simp only [h]
  rw [AMDS.swap_run, AMDS.swap_run]
  simp only [hamp]

/-- **Collapsing `AM[6]-DS` to `AM[2]-DS`**: two Babai–Moran swaps collapse any 6-message
Arthur–Merlin streaming protocol `[A, M(m₁), A, M(m₂), A, M(m₃)]` with space `s` to a 2-message
`AM[2]-DS` protocol with explicit cubic proof length and space complexity bounds. -/
theorem AMDS.collapseAM6ToAM2 {α : Type*} (P : AMDS α)
    {a₁ m₁ a₂ m₂ a₃ m₃ : ℕ}
    (hshape : P.shape =
      [(.arthur, a₁), (.merlin, m₁), (.arthur, a₂), (.merlin, m₂), (.arthur, a₃), (.merlin, m₃)])
    {Valid L : Set (List α)} (hP : P.DecidesOn Valid L) :
    ∃ Q : AMDS α,
      (∃ A M, Q.shape = [(.arthur, A), (.merlin, M)]) ∧
      Q.IsAMk 2 ∧
      Q.DecidesOn Valid L ∧
      (∀ τ s₁ s₂, (∀ τ', (P.streamAlg τ').run s₁ = (P.streamAlg τ').run s₂) →
        (Q.streamAlg τ).run s₁ = (Q.streamAlg τ).run s₂) ∧
      Q.proofBits ≤ 4 * 10 ^ 10 * (m₁ + 1) * (m₂ + 1) * (m₃ + 1) ∧
      Q.spaceBits ≤ 4 * 10 ^ 10 * (m₁ + 1) * (m₂ + 1) * (P.spaceBits + 1) := by
  -- Step 1: Swap `M(m₂)` past `A(a₃)` and merge to `AM[4]`
  have h1 : P.shape =
      [(.arthur, a₁), (.merlin, m₁), (.arthur, a₂)] ++
        (.merlin, m₂) :: (.arthur, a₃) :: [(.merlin, m₃)] := by
    simpa using hshape
  set k₁ := 6 * (48 * m₂ + 4)
  set P₁ := P.swap [(.arthur, a₁), (.merlin, m₁), (.arthur, a₂)] [(.merlin, m₃)] m₂ a₃ h1
  have hP₁ : P₁.DecidesOn Valid L := P.swap_decidesOn _ _ _ _ h1 hP
  have hs₁ : P₁.shape =
      [(.arthur, 48 * a₁), (.merlin, 48 * m₁)] ++
        (.arthur, 48 * a₂) :: (.arthur, 2 * k₁ * (48 * a₃)) ::
        [(.merlin, 48 * m₂), (.merlin, 2 * k₁ * (48 * m₃))] := by
    simp [P₁, AMDS.swap, repeatShape, k₁]
  set P₂ := P₁.mergeArthur [(.arthur, 48 * a₁), (.merlin, 48 * m₁)]
    [(.merlin, 48 * m₂), (.merlin, 2 * k₁ * (48 * m₃))] (48 * a₂) (2 * k₁ * (48 * a₃)) hs₁
  have hP₂ : P₂.DecidesOn Valid L := P₁.mergeArthur_decidesOn _ _ _ _ hs₁ hP₁
  have hs₂ : P₂.shape =
      [(.arthur, 48 * a₁), (.merlin, 48 * m₁), (.arthur, 48 * a₂ + 2 * k₁ * (48 * a₃))] ++
        (.merlin, 48 * m₂) :: (.merlin, 2 * k₁ * (48 * m₃)) :: [] := by
    simp [P₂, AMDS.mergeArthur]
  set P₃ := P₂.mergeMerlin
    [(.arthur, 48 * a₁), (.merlin, 48 * m₁), (.arthur, 48 * a₂ + 2 * k₁ * (48 * a₃))] []
    (48 * m₂) (2 * k₁ * (48 * m₃)) hs₂
  have hP₃ : P₃.DecidesOn Valid L := P₂.mergeMerlin_decidesOn _ _ _ _ hs₂ hP₂
  set m₁' := 48 * m₁
  set a₂' := 48 * a₂ + 2 * k₁ * (48 * a₃)
  set m₂' := 48 * m₂ + 2 * k₁ * (48 * m₃)
  have hs₃ : P₃.shape =
      [(.arthur, 48 * a₁)] ++ (.merlin, m₁') :: (.arthur, a₂') :: [(.merlin, m₂')] := by
    simp [P₃, AMDS.mergeMerlin, m₁', a₂', m₂']
  -- Step 2: Swap `M(m₁')` past `A(a₂')` and merge to `AM[2]`
  set k₂ := 6 * (48 * m₁' + 4)
  set P₄ := P₃.swap [(.arthur, 48 * a₁)] [(.merlin, m₂')] m₁' a₂' hs₃
  have hP₄ : P₄.DecidesOn Valid L := P₃.swap_decidesOn _ _ _ _ hs₃ hP₃
  have hs₄ : P₄.shape =
      [] ++ (.arthur, 48 * (48 * a₁)) :: (.arthur, 2 * k₂ * (48 * a₂')) ::
        [(.merlin, 48 * m₁'), (.merlin, 2 * k₂ * (48 * m₂'))] := by
    simp [P₄, AMDS.swap, repeatShape, k₂]
  set P₅ := P₄.mergeArthur [] [(.merlin, 48 * m₁'), (.merlin, 2 * k₂ * (48 * m₂'))]
    (48 * (48 * a₁)) (2 * k₂ * (48 * a₂')) hs₄
  have hP₅ : P₅.DecidesOn Valid L := P₄.mergeArthur_decidesOn _ _ _ _ hs₄ hP₄
  have hs₅ : P₅.shape =
      [(.arthur, 48 * (48 * a₁) + 2 * k₂ * (48 * a₂'))] ++
        (.merlin, 48 * m₁') :: (.merlin, 2 * k₂ * (48 * m₂')) :: [] := by
    simp [P₅, AMDS.mergeArthur]
  set Q := P₅.mergeMerlin [(.arthur, 48 * (48 * a₁) + 2 * k₂ * (48 * a₂'))] []
    (48 * m₁') (2 * k₂ * (48 * m₂')) hs₅
  have hQ : Q.DecidesOn Valid L := P₅.mergeMerlin_decidesOn _ _ _ _ hs₅ hP₅
  have hQshape : Q.shape =
      [(.arthur, 48 * (48 * a₁) + 2 * k₂ * (48 * a₂')),
       (.merlin, 48 * m₁' + 2 * k₂ * (48 * m₂'))] := rfl
  have hk₁_le : k₁ ≤ 288 * (m₂ + 1) := by omega
  have hk₂_le : k₂ ≤ 13824 * (m₁ + 1) := by omega
  refine ⟨Q, ⟨_, _, hQshape⟩, by rw [AMDS.IsAMk, hQshape]; rfl, hQ, ?_, ?_, ?_⟩
  · intro τ s₁ s₂ hcong
    have h1c : ∀ τ', (P₁.streamAlg τ').run s₁ = (P₁.streamAlg τ').run s₂ :=
      P.swap_congr _ _ _ _ h1 hcong
    have h3c : ∀ τ', (P₃.streamAlg τ').run s₁ = (P₃.streamAlg τ').run s₂ := h1c
    have h4c : ∀ τ', (P₄.streamAlg τ').run s₁ = (P₄.streamAlg τ').run s₂ :=
      P₃.swap_congr _ _ _ _ hs₃ h3c
    exact h4c τ
  · have hproof : Q.proofBits = 48 * m₁' + 2 * k₂ * (48 * m₂') := by
      simp [AMDS.proofBits, hQshape, merlinBits]
    rw [hproof]
    have hm₂'_le : m₂' ≤ 27696 * (m₂ + 1) * (m₃ + 1) := by
      have hmul : 2 * k₁ * (48 * m₃) ≤ 2 * (288 * (m₂ + 1)) * (48 * (m₃ + 1)) := by
        gcongr; omega
      have hadd : 48 * m₂ ≤ 48 * (m₂ + 1) * (m₃ + 1) := by nlinarith
      change 48 * m₂ + 2 * k₁ * (48 * m₃) ≤ 27696 * (m₂ + 1) * (m₃ + 1)
      linarith
    have hterm1 : 48 * m₁' ≤ 2304 * (m₁ + 1) * (m₂ + 1) * (m₃ + 1) := by
      have hpos : 1 ≤ (m₂ + 1) * (m₃ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      change 48 * (48 * m₁) ≤ 2304 * (m₁ + 1) * (m₂ + 1) * (m₃ + 1)
      nlinarith
    have hterm2 : 2 * k₂ * (48 * m₂') ≤
        2 * (13824 * (m₁ + 1)) * (48 * (27696 * (m₂ + 1) * (m₃ + 1))) := by
      gcongr
    have hcalc : 2 * (13824 * (m₁ + 1)) * (48 * (27696 * (m₂ + 1) * (m₃ + 1))) =
        36755472384 * (m₁ + 1) * (m₂ + 1) * (m₃ + 1) := by ring
    linarith
  · have hspace : Q.spaceBits = 2 * k₂ * (48 * (2 * k₁ * (48 * P.spaceBits))) := rfl
    rw [hspace]
    have hsp : 2 * k₂ * (48 * (2 * k₁ * (48 * P.spaceBits))) ≤
        2 * (13824 * (m₁ + 1)) * (48 * (2 * (288 * (m₂ + 1)) * (48 * (P.spaceBits + 1)))) := by
      gcongr; omega
    have hcalc :
        2 * (13824 * (m₁ + 1)) * (48 * (2 * (288 * (m₂ + 1)) * (48 * (P.spaceBits + 1)))) =
        36691771392 * (m₁ + 1) * (m₂ + 1) * (P.spaceBits + 1) := by ring
    linarith

/-- **Newman randomness reduction for `AM[2]-DS`**: given an `AM[2]-DS` protocol whose streaming
verifier depends on valid streams only through an invariant `inv : List α → I` into a finite type
`I`, first amplify to error `≤ 1 / 16` (48 parallel copies), then subsample `2 ^ r` coins so that
`|I| · exp (-2 · (1/6)² · 2^r) < 1`. This preserves `AM[2]` and `DecidesOn Valid L` with `r`
random bits, `48 * proofBits` proof length, and `48 * spaceBits` space. -/
theorem AMDS.newman_reduce_AM2 {α I : Type*} [Fintype I] (P : AMDS α)
    {a m : ℕ} (hshape : P.shape = [(.arthur, a), (.merlin, m)])
    {Valid L : Set (List α)} (hP : P.DecidesOn Valid L)
    (inv : List α → I)
    (hinv : ∀ s₁ ∈ Valid, ∀ s₂ ∈ Valid, inv s₁ = inv s₂ →
      (s₁ ∈ L ↔ s₂ ∈ L) ∧ ∀ τ, (P.streamAlg τ).run s₁ = (P.streamAlg τ).run s₂)
    {r : ℕ} (hr : (Fintype.card I : ℝ) * Real.exp (-2 * (1 / 6 : ℝ) ^ 2 * (2 ^ r : ℝ)) < 1) :
    ∃ Q : AMDS α,
      Q.IsAMk 2 ∧
      Q.randBits = r ∧
      Q.proofBits = 48 * m ∧
      Q.spaceBits = 48 * P.spaceBits ∧
      Q.DecidesOn Valid L := by
  classical
  set P₁ := P.amplify 24
  have hs₁ : P₁.shape = [(.arthur, 48 * a), (.merlin, 48 * m)] := by
    simp [P₁, AMDS.amplify, hshape, repeatShape]
  have h16 : (8 / 9 : ℚ) ^ 24 ≤ 1 / 16 := by norm_num
  let hasRep (i : I) : Prop := ∃ s ∈ Valid, inv s = i
  let bad : I → BitString (48 * a) → Bool := fun i ω ↦
    if h : hasRep i then
      let s := h.choose
      if s ∈ L then
        if ¬∃ π : BitString (48 * m),
          (P₁.streamAlg (List.ofFn ω ++ List.ofFn π)).run s = true then true else false
      else
        if ∃ π : BitString (48 * m),
          (P₁.streamAlg (List.ofFn ω ++ List.ofFn π)).run s = true then true else false
    else false
  have hval_eq (s : List α) :
      (P₁.acceptProb s : ℝ) =
        ((univ.filter fun ω : BitString (48 * a) ↦
          ∃ π : BitString (48 * m),
            (P₁.streamAlg (List.ofFn ω ++ List.ofFn π)).run s = true).card : ℝ) /
          (2 ^ (48 * a) : ℝ) := by
    have hq : P₁.acceptProb s =
        ((univ.filter fun ω : BitString (48 * a) ↦
          ∃ π : BitString (48 * m),
            (P₁.streamAlg (List.ofFn ω ++ List.ofFn π)).run s = true).card : ℚ) /
          (2 ^ (48 * a) : ℚ) := by
      simp only [AMDS.acceptProb, hs₁, value_arthur, value_merlin_true, value_nil, List.append_nil]
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      exact sup'_toNat_eq_ite fun π : BitString (48 * m) ↦
        (P₁.streamAlg (List.ofFn ω ++ List.ofFn π)).run s
    rw [hq]; push_cast; rfl
  have hbad (i : I) :
      ((univ.filter fun ω : BitString (48 * a) ↦ bad i ω = true).card : ℝ) /
        Fintype.card (BitString (48 * a)) ≤ 1 / 6 := by
    have hcard : (Fintype.card (BitString (48 * a)) : ℝ) = 2 ^ (48 * a) := by simp
    rw [hcard]
    by_cases hi : hasRep i
    · let s := hi.choose
      have hsV : s ∈ Valid := hi.choose_spec.1
      by_cases hsL : s ∈ L
      · have hPs : 2 / 3 ≤ P.acceptProb s := by linarith [(hP s hsV).1 hsL]
        have hacc : (1 - (1 / 16 : ℚ) : ℝ) ≤ (P₁.acceptProb s : ℝ) := by
          have := P.amplify_acceptProb_ge 24 hPs
          exact_mod_cast (by linarith : (1 - (1 / 16 : ℚ)) ≤ P₁.acceptProb s)
        rw [hval_eq] at hacc
        have hpos : (0 : ℝ) < 2 ^ (48 * a) := by positivity
        have heq : (univ.filter fun ω : BitString (48 * a) ↦ bad i ω = true) =
            univ.filter fun ω ↦ ¬∃ π : BitString (48 * m),
              (P₁.streamAlg (List.ofFn ω ++ List.ofFn π)).run s = true := by
          ext ω; simp [bad, hi, s, hsL]
        have hcomp : ((univ.filter fun ω : BitString (48 * a) ↦
            ¬∃ π : BitString (48 * m),
              (P₁.streamAlg (List.ofFn ω ++ List.ofFn π)).run s = true).card : ℝ) +
          ((univ.filter fun ω : BitString (48 * a) ↦
            ∃ π : BitString (48 * m),
              (P₁.streamAlg (List.ofFn ω ++ List.ofFn π)).run s = true).card : ℝ) =
          (2 ^ (48 * a) : ℝ) := by
          have hnat := card_filter_add_card_filter_not (s := (univ : Finset (BitString (48 * a))))
            fun ω ↦ ∃ π : BitString (48 * m),
              (P₁.streamAlg (List.ofFn ω ++ List.ofFn π)).run s = true
          exact_mod_cast (by
            rw [add_comm]
            simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
              using hnat)
        rw [heq, div_le_iff₀ hpos]
        rw [le_div_iff₀ hpos] at hacc
        push_cast at hacc
        linarith
      · have hPs : P.acceptProb s ≤ 1 / 3 := (hP s hsV).2 hsL
        have hacc : (P₁.acceptProb s : ℝ) ≤ ((1 / 32 : ℚ) : ℝ) := by
          have := P.amplify_acceptProb_le 24 hPs
          exact_mod_cast (by linarith : P₁.acceptProb s ≤ 1 / 32)
        rw [hval_eq] at hacc
        have heq : (univ.filter fun ω : BitString (48 * a) ↦ bad i ω = true) =
            univ.filter fun ω ↦ ∃ π : BitString (48 * m),
              (P₁.streamAlg (List.ofFn ω ++ List.ofFn π)).run s = true := by
          ext ω; simp [bad, hi, s, hsL]
        rw [heq]
        push_cast at hacc
        linarith
    · simp [bad, hi]
  obtain ⟨f, hf⟩ := exists_newman_samples bad (by norm_num : (0 : ℝ) ≤ 1 / 6) hbad hr
  let Q : AMDS α :=
    { shape := [(.arthur, r), (.merlin, 48 * m)]
      spaceBits := P₁.spaceBits
      streamAlg := fun τ ↦
        let t : BitString r := BitString.ofList r (τ.take r)
        P₁.streamAlg (List.ofFn (f t) ++ τ.drop r) }
  refine ⟨Q, rfl, by simp [Q, AMDS.randBits, arthurBits], by simp [Q, AMDS.proofBits, merlinBits],
    rfl, fun s hsV ↦ ?_⟩
  have hi : hasRep (inv s) := ⟨s, hsV, rfl⟩
  let s₀ := hi.choose
  have hs₀V : s₀ ∈ Valid := hi.choose_spec.1
  have hs₀inv : inv s₀ = inv s := hi.choose_spec.2
  obtain ⟨hLiff, hrunEq⟩ := hinv s₀ hs₀V s hsV hs₀inv
  have hrunP₁ (τ : List Bool) : (P₁.streamAlg τ).run s = (P₁.streamAlg τ).run s₀ := by
    rw [AMDS.amplify_run, AMDS.amplify_run]
    simp only [hrunEq]
  have hQval : (Q.acceptProb s : ℝ) =
      ((univ.filter fun t : BitString r ↦
        ∃ π : BitString (48 * m),
          (P₁.streamAlg (List.ofFn (f t) ++ List.ofFn π)).run s₀ = true).card : ℝ) /
        (2 ^ r : ℝ) := by
    have hq : Q.acceptProb s =
        ((univ.filter fun t : BitString r ↦
          ∃ π : BitString (48 * m),
            (P₁.streamAlg (List.ofFn (f t) ++ List.ofFn π)).run s₀ = true).card : ℚ) /
          (2 ^ r : ℚ) := by
      simp only [AMDS.acceptProb, Q, value_arthur, value_merlin_true, value_nil, List.append_nil]
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hstep (π : BitString (48 * m)) :
          (P₁.streamAlg (List.ofFn (f (BitString.ofList r ((List.ofFn t ++ List.ofFn π).take r))) ++
            (List.ofFn t ++ List.ofFn π).drop r)).run s =
            (P₁.streamAlg (List.ofFn (f t) ++ List.ofFn π)).run s₀ := by
        rw [List.take_left' List.length_ofFn, BitString.ofList_ofFn,
          List.drop_left' List.length_ofFn, hrunP₁]
      simp only [hstep]
      exact sup'_toNat_eq_ite fun π : BitString (48 * m) ↦
        (P₁.streamAlg (List.ofFn (f t) ++ List.ofFn π)).run s₀
    rw [hq]; push_cast; rfl
  have hfi := hf (inv s)
  have hpos : (0 : ℝ) < 2 ^ r := by positivity
  constructor
  · intro hsL
    have hs₀L : s₀ ∈ L := hLiff.mpr hsL
    have heq : (univ.filter fun t : BitString r ↦ bad (inv s) (f t) = true) =
        univ.filter fun t ↦ ¬∃ π : BitString (48 * m),
          (P₁.streamAlg (List.ofFn (f t) ++ List.ofFn π)).run s₀ = true := by
      ext t; simp [bad, hi, s₀, hs₀L]
    have hcomp : ((univ.filter fun t : BitString r ↦
        ¬∃ π : BitString (48 * m),
          (P₁.streamAlg (List.ofFn (f t) ++ List.ofFn π)).run s₀ = true).card : ℝ) +
      ((univ.filter fun t : BitString r ↦
        ∃ π : BitString (48 * m),
          (P₁.streamAlg (List.ofFn (f t) ++ List.ofFn π)).run s₀ = true).card : ℝ) =
      (2 ^ r : ℝ) := by
      have hnat := card_filter_add_card_filter_not (s := (univ : Finset (BitString r)))
        fun t ↦ ∃ π : BitString (48 * m),
          (P₁.streamAlg (List.ofFn (f t) ++ List.ofFn π)).run s₀ = true
      exact_mod_cast (by
        rw [add_comm]
        simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          using hnat)
    rw [heq, div_le_iff₀ hpos] at hfi
    have hreal : (1 - (1 / 3 : ℚ) : ℝ) ≤ (Q.acceptProb s : ℝ) := by
      rw [hQval, le_div_iff₀ hpos]
      push_cast
      linarith
    exact_mod_cast hreal
  · intro hsL
    have hs₀L : s₀ ∉ L := fun h ↦ hsL (hLiff.mp h)
    have heq : (univ.filter fun t : BitString r ↦ bad (inv s) (f t) = true) =
        univ.filter fun t ↦ ∃ π : BitString (48 * m),
          (P₁.streamAlg (List.ofFn (f t) ++ List.ofFn π)).run s₀ = true := by
      ext t; simp [bad, hi, s₀, hs₀L]
    rw [heq] at hfi
    have hreal : (Q.acceptProb s : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by
      rw [hQval]
      push_cast
      linarith
    exact_mod_cast hreal

end AMDSCollapse

end Papers.lipics_itcs_2022_67
