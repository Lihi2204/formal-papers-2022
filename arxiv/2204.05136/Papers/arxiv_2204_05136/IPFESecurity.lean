module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajwal Panzade, Daniel Takabi, "SoK:
   Privacy Preserving Machine Learning using Functional Encryption: Opportunities and
   Challenges", arXiv:2204.05136, https://arxiv.org/abs/2204.05136, DOI:
   https://doi.org/10.1109/JIOT.2023.3338220. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import Papers.arxiv_2204_05136.IPFE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.OracleSimulation
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Section 5.4, Theorem 1: Selective IND-IPFE-CPA Security under DDH

This module formalizes Theorem 1 of Section 5.4 (`main.tex`,
line 626; citing Abdalla–Bourse–De Caro–Pointcheval, PKC 2015): under the Decisional
Diffie–Hellman (`Cslib.Crypto.PrimeOrderGroupFamily.DDH`) assumption, the Section 2.1 IPFE scheme
is selectively indistinguishable under chosen-plaintext attacks (`SelectiveINDIPFECPA`).

In the selective IND-IPFE-CPA game (`sINDIPFEGame`), an adversary (`SelectiveIPFEAdversary`)
commits to a pair of challenge vectors `(x₀, x₁)` of length `len n` given `(1^n, d)` before seeing
`mpk`; it then receives `mpk`, makes adaptive key-derivation queries `y` before and after
receiving the challenge ciphertext for `x_bit`, and wins if it distinguishes `bit = false` from
`bit = true` while keeping every queried vector admissible (`⟨x₀, y⟩ = ⟨x₁, y⟩` mod `F.order d`).

The reduction (`ipfeToDDHDistinguisher`) embeds a DDH challenge `(U = a • g, V = b • g, W)` as
`mpk_i = (x₁_i - x₀_i) • U + u_i • g` (implicitly `s_i = a (x₁_i - x₀_i) + u_i`) and
`Ct₀ = V`, `Ct_i = (x₁_i - x₀_i) • W + u_i • V + x_{bit,i} • g`. For every admissible query `y`,
`⟨x₁ - x₀, y⟩ = 0` gives `⟨s, y⟩ = ⟨u, y⟩`, so the reduction answers all admissible key queries
without knowing `a`. In the real DDH world (`W = (a * b) • g`) this simulates `sINDIPFEGame`
within statistical distance `len n / 2^n` (from `sampleExp`), while in the random DDH world
(`W = c • g` with `c = a * b + δ`) the bijection `δ ↦ δ + 1` makes the `bit = false` and
`bit = true` games distributionally identical.

## Main definitions

* `Papers.«arxiv-2204.05136».decodeNatList`, `Papers.«arxiv-2204.05136».listToVec`: decoding
  key-query words into `ZMod q` vectors.
* `Papers.«arxiv-2204.05136».SelectiveIPFEAdversary`,
  `Papers.«arxiv-2204.05136».SelectiveIPFEAdversary.IsPPT`: uniform strict PPT selective
  IND-IPFE-CPA adversaries.
* `Papers.«arxiv-2204.05136».sINDIPFEGame`, `Papers.«arxiv-2204.05136».SelectiveINDIPFECPA`:
  the selective IND-IPFE-CPA experiment and asymptotic security predicate.
* `Papers.«arxiv-2204.05136».ipfeToDDHDistinguisher`: executable PPT reduction from selective
  IND-IPFE-CPA to DDH.

## Main results

* `Papers.«arxiv-2204.05136».isPPT_ipfeToDDHDistinguisher`: the reduction preserves uniform strict
  PPT whenever `len` is computable in unary polynomial time.
* `Papers.«arxiv-2204.05136».advantage_sINDIPFEGame_le`: concrete quantitative security bound
  `Adv_IPFE(A, n) ≤ Adv_DDH(D_false, n) + Adv_DDH(D_true, n) + 4 * len n / 2 ^ n`.
* `Papers.«arxiv-2204.05136».theorem_1_ipfe_selective_ind_cpa`: **Theorem 1** (`main.tex:626`),
  `F.DDH setup → SelectiveINDIPFECPA F setup len`.

## References

* P. Panzade and D. Takabi, *SoK: Privacy Preserving Machine Learning using Functional Encryption:
  Opportunities and Challenges*, arXiv:2204.05136, Section 5.4, Theorem 1 (`main.tex:626`).
* M. Abdalla, F. Bourse, A. De Caro, and D. Pointcheval, *Simple Functional Encryption Schemes
  for Inner Products*, PKC 2015, Section 3.1, Theorem 1.
-/

public section

namespace Papers.arxiv_2204_05136

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Query decoding and modular inner-product arithmetic -/

/-- Decode a framed bit-string word into a list of natural numbers via `frames` and `ofBits`. -/
@[expose] def decodeNatList (w : List Bool) : List ℕ :=
  (frames w).map ofBits

/-- Round-trip property: `decodeNatList` inverts `encList encNat`. -/
theorem decodeNatList_encList (xs : List ℕ) : decodeNatList (encList encNat xs) = xs := by
  simp [decodeNatList, frames_encList, List.map_map, Function.comp_def]

/-- Convert a list of natural numbers to a vector in `(ZMod q)^ℓ` (zero-padded beyond length). -/
@[expose] def listToVec (q ℓ : ℕ) (xs : List ℕ) : Fin ℓ → ZMod q :=
  fun i => (xs.getD i.1 0 : ZMod q)

/-- Modular inner product computed on `List ℕ` inputs:
`(∑_{i < ℓ} xs[i] * ys[i]) % q`. -/
@[expose] def natDotMod (ℓ q : ℕ) (xs ys : List ℕ) : ℕ :=
  ((List.range ℓ).map fun i => xs.getD i 0 * ys.getD i 0).sum % q

private theorem sum_map_range_eq_innerProduct {q : ℕ} (ℓ : ℕ) (xs ys : List ℕ) :
    ((List.range ℓ).map fun i => (xs.getD i 0 : ZMod q) * (ys.getD i 0 : ZMod q)).sum =
      innerProduct (listToVec q ℓ xs) (listToVec q ℓ ys) := by
  induction ℓ with
  | zero => simp [innerProduct_fin_zero]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, innerProduct_fin_succ]
    rfl

/-- `natDotMod ℓ q xs ys` equals `(innerProduct (listToVec q ℓ xs) (listToVec q ℓ ys)).val`
whenever `0 < q`. -/
theorem natDotMod_eq_innerProduct_val {q : ℕ} [NeZero q] (ℓ : ℕ) (xs ys : List ℕ) :
    natDotMod ℓ q xs ys = (innerProduct (listToVec q ℓ xs) (listToVec q ℓ ys)).val := by
  have hcast : ((natDotMod ℓ q xs ys : ℕ) : ZMod q) =
      innerProduct (listToVec q ℓ xs) (listToVec q ℓ ys) := by
    unfold natDotMod
    rw [ZMod.natCast_mod, Nat.cast_list_sum, List.map_map]
    simp only [Function.comp_def, Nat.cast_mul]
    exact sum_map_range_eq_innerProduct ℓ xs ys
  have hlt : natDotMod ℓ q xs ys < q := Nat.mod_lt _ (NeZero.pos q)
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Admissibility check on natural-number lists `(x₀, x₁, y)` modulo `q`:
`⟨x₀, y⟩ ≡ ⟨x₁, y⟩ (mod q)`. -/
@[expose] def ipfeAdmissibleNat (ℓ q : ℕ) (x₀ x₁ y : List ℕ) : Bool :=
  decide (natDotMod ℓ q x₀ y = natDotMod ℓ q x₁ y)

theorem ipfeAdmissibleNat_eq_decide {q : ℕ} [NeZero q] (ℓ : ℕ) (x₀ x₁ y : List ℕ) :
    ipfeAdmissibleNat ℓ q x₀ x₁ y =
      decide (innerProduct (listToVec q ℓ x₀) (listToVec q ℓ y) =
        innerProduct (listToVec q ℓ x₁) (listToVec q ℓ y)) := by
  simp only [ipfeAdmissibleNat, natDotMod_eq_innerProduct_val, decide_eq_decide]
  exact ⟨fun h => ZMod.val_injective q h, fun h => congrArg ZMod.val h⟩

/-! ### Selective IND-IPFE-CPA adversary and security game -/

/-- A selective IND-IPFE-CPA adversary over `F : PrimeOrderGroupFamily` (`main.tex:626`;
Abdalla–Bourse–De Caro–Pointcheval, PKC 2015, Section 2.1):
1. `commit` commits to two challenge vectors `(x₀, x₁)` given `(1^n, d)` before seeing `mpk`.
2. `preQuery` receives `mpk` and makes adaptive queries to the key-derivation oracle.
3. `guess` receives the challenge ciphertext `(Ct₀, Ct)` and makes further adaptive key queries
   before outputting a Boolean guess. -/
structure SelectiveIPFEAdversary (F : PrimeOrderGroupFamily) where
  /-- Stage 1 (selective commitment): output `(x₀, x₁)` and saved state `st₀`. -/
  commit : ℕ → F.Desc → ProbComp ((List ℕ × List ℕ) × List Bool)
  /-- Stage 2 (pre-challenge key queries): given `(n, d, st₀, mpkWords)`, output `st₁`. -/
  preQuery : ℕ → F.Desc → List Bool → List (List Bool) → WordOracleComp Unit (List Bool)
  /-- Stage 3 (post-challenge key queries and guess): given `(n, d, st₁, ct₀, ctWords)`, guess. -/
  guess : ℕ → F.Desc → List Bool → List Bool × List (List Bool) → WordOracleComp Unit Bool

/-- Uniform strict (oracle) PPT admissibility of all three stages of a
`SelectiveIPFEAdversary`. -/
structure SelectiveIPFEAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : SelectiveIPFEAdversary F) : Prop where
  /-- Stage 1 is uniform strict PPT on `(1^n, d)`. -/
  commit : IsPPTOn (encPair encUnary F.encDesc)
    (encPair (encPair (encList encNat) (encList encNat)) encBits)
    (fun p => A.commit p.1 p.2)
  /-- Stage 2 is uniform strict oracle PPT on `(1^n, d, st₀, mpkWords)`. -/
  preQuery : IsOraclePPTOn (Operation := Unit)
    (encPair encUnary (encPair F.encDesc (encPair encBits (encList encBits))))
    encBits
    (fun p => A.preQuery p.1 p.2.1 p.2.2.1 p.2.2.2)
  /-- Stage 3 is uniform strict oracle PPT on `(1^n, d, st₁, (ct₀, ctWords))`. -/
  guess : IsOraclePPTOn (Operation := Unit)
    (encPair encUnary (encPair F.encDesc (encPair encBits (encPair encBits (encList encBits)))))
    encBool
    (fun p => A.guess p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- Stateful IPFE key-derivation oracle answering query word `req.2` with
`encNat (⟨y, s⟩.val)` and tracking admissibility `adm && (⟨x₀, y⟩ = ⟨x₁, y⟩)` in its `Bool`
state. -/
@[expose] def ipfeKeyOracle {F : PrimeOrderGroupFamily} (d : F.Desc) (ℓ : ℕ)
    (s : Fin ℓ → ZMod (F.order d)) (x₀ x₁ : List ℕ)
    (req : Unit × List Bool) : StateT Bool ProbComp (List Bool) :=
  fun adm =>
    let y := decodeNatList req.2
    let sk := (innerProduct (listToVec (F.order d) ℓ y) s).val
    let ok := ipfeAdmissibleNat ℓ (F.order d) x₀ x₁ y
    pure (encNat sk, adm && ok)

/-- Experiment `bit` of the selective IND-IPFE-CPA security game for the Section 2.1 IPFE scheme
over `F : PrimeOrderGroupFamily` with setup distribution `setup` and vector-length schedule `len`
(`main.tex:626`). -/
@[expose] noncomputable def sINDIPFEGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (len : ℕ → ℕ) (A : SelectiveIPFEAdversary F) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let out₀ ← ProbComp.eval (A.commit n d)
  let x₀ := out₀.1.1
  let x₁ := out₀.1.2
  let st₀ := out₀.2
  if x₀.length = len n ∧ x₁.length = len n then
    let s ← PMF.uniformOfFintype (Fin (len n) → ZMod (F.order d))
    let mpkWords := List.ofFn fun i : Fin (len n) => F.encode d (s i • F.generator d)
    let out₁ ← ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ipfeKeyOracle d (len n) s x₀ x₁))
      (A.preQuery n d st₀ mpkWords)).run true)
    let r ← PMF.uniformOfFintype (ZMod (F.order d))
    let x := if bit then x₁ else x₀
    let ct₀Word := F.encode d (r • F.generator d)
    let ctWords := List.ofFn fun i : Fin (len n) =>
      F.encode d (r • (s i • F.generator d) + (x.getD i.1 0 : ZMod (F.order d)) • F.generator d)
    let out₂ ← ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ipfeKeyOracle d (len n) s x₀ x₁))
      (A.guess n d out₁.1 (ct₀Word, ctWords))).run out₁.2)
    return out₂.1 && out₂.2
  else
    return false

/-- **Selective IND-IPFE-CPA security** (`main.tex:626`): every uniform strict PPT selective
adversary has negligible distinguishing advantage between `bit = false` and `bit = true` in
`sINDIPFEGame`. -/
@[expose] def SelectiveINDIPFECPA (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (len : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun A n => sINDIPFEGame F setup len A false n)
    (fun A n => sINDIPFEGame F setup len A true n)
    SelectiveIPFEAdversary.IsPPT

/-! ### Oracle simulation lemma for admissibility-gated handlers -/

/-- A handler that only `&&`-monotonizes its `Bool` state preserves `false` forever: running any
`WordOracleComp Unit` from `adm = false` followed by a continuation that yields `PMF.pure false`
on `adm = false` always returns `PMF.pure false`. -/
private theorem run_adm_false_bind_eq_pure_false {α : Type}
    (ans : Unit × List Bool → List Bool) (ok : Unit × List Bool → Bool)
    (prog : WordOracleComp Unit α) (k : α × Bool → PMF Bool)
    (hk : ∀ a, k (a, false) = PMF.pure false) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (fun req (adm : Bool) => (pure (ans req, adm && ok req) : ProbComp (List Bool × Bool))))
      prog).run false)).bind k = PMF.pure false := by
  induction prog with
  | pure a =>
    simp [hk]
  | liftBind op cont ih =>
    cases op with
    | inl m =>
      change (ProbComp.eval ((StateT.lift (ProbComp.unifFin m) >>= fun x =>
        OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req (adm : Bool) => (pure (ans req, adm && ok req) : ProbComp (List Bool × Bool))))
          (cont x)).run false)).bind k = PMF.pure false
      simp only [StateT.run_bind, StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
      simp only [ih, PMF.bind_const]
    | inr req =>
      change (ProbComp.eval (((fun (adm : Bool) =>
          (pure (ans req, adm && ok req) : ProbComp (List Bool × Bool))) >>= fun r =>
        OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req (adm : Bool) => (pure (ans req, adm && ok req) : ProbComp (List Bool × Bool))))
          (cont r)).run false)).bind k = PMF.pure false
      simp only [StateT.run]
      exact ih (ans req)

/-- **Admissibility-gated oracle congruence**: if two deterministic stateful handlers share the same
admissibility predicate `ok` and produce identical answers whenever `ok req = true`, then running
any `WordOracleComp Unit` and binding into a continuation `k` with `k (_, false) = PMF.pure false`
gives the exact same output distribution. -/
private theorem run_adm_congr_of_agree_on_ok {α : Type}
    (ans₁ ans₂ : Unit × List Bool → List Bool) (ok : Unit × List Bool → Bool)
    (hagree : ∀ req, ok req = true → ans₁ req = ans₂ req)
    (prog : WordOracleComp Unit α) (adm : Bool) (k : α × Bool → PMF Bool)
    (hk : ∀ a, k (a, false) = PMF.pure false) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (fun req (s : Bool) => (pure (ans₁ req, s && ok req) : ProbComp (List Bool × Bool))))
      prog).run adm)).bind k =
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (fun req (s : Bool) => (pure (ans₂ req, s && ok req) : ProbComp (List Bool × Bool))))
      prog).run adm)).bind k := by
  induction prog generalizing adm with
  | pure a => rfl
  | liftBind op cont ih =>
    cases op with
    | inl m =>
      change (ProbComp.eval ((StateT.lift (ProbComp.unifFin m) >>= fun x =>
        OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req (s : Bool) => (pure (ans₁ req, s && ok req) : ProbComp (List Bool × Bool))))
          (cont x)).run adm)).bind k =
        (ProbComp.eval ((StateT.lift (ProbComp.unifFin m) >>= fun x =>
        OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req (s : Bool) => (pure (ans₂ req, s && ok req) : ProbComp (List Bool × Bool))))
          (cont x)).run adm)).bind k
      simp only [StateT.run_bind, StateT.run_lift, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.bind_bind, PMF.pure_bind]
      congr 1
      funext x
      exact ih x adm
    | inr req =>
      change (ProbComp.eval (((fun (s : Bool) =>
          (pure (ans₁ req, s && ok req) : ProbComp (List Bool × Bool))) >>= fun r =>
        OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req (s : Bool) => (pure (ans₁ req, s && ok req) : ProbComp (List Bool × Bool))))
          (cont r)).run adm)).bind k =
        (ProbComp.eval (((fun (s : Bool) =>
          (pure (ans₂ req, s && ok req) : ProbComp (List Bool × Bool))) >>= fun r =>
        OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req (s : Bool) => (pure (ans₂ req, s && ok req) : ProbComp (List Bool × Bool))))
          (cont r)).run adm)).bind k
      change (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (fun req (s : Bool) => (pure (ans₁ req, s && ok req) : ProbComp (List Bool × Bool))))
          (cont (ans₁ req))).run (adm && ok req))).bind k =
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (fun req (s : Bool) => (pure (ans₂ req, s && ok req) : ProbComp (List Bool × Bool))))
          (cont (ans₂ req))).run (adm && ok req))).bind k
      cases hadm : adm
      · rw [Bool.false_and, run_adm_false_bind_eq_pure_false ans₁ ok _ k hk,
          run_adm_false_bind_eq_pure_false ans₂ ok _ k hk]
      · cases hok : ok req
        · rw [Bool.true_and, run_adm_false_bind_eq_pure_false ans₁ ok _ k hk,
            run_adm_false_bind_eq_pure_false ans₂ ok _ k hk]
        · simp only [Bool.true_and, hagree req hok]
          exact ih (ans₂ req) true

/-! ### Executable DDH reduction (`ipfeToDDHDistinguisher`) -/

/-- Natural-number modular difference `(x₁[i] % q + q - x₀[i] % q) % q` representing
`x₁[i] - x₀[i]` in `ZMod q`. -/
@[expose] def modDiffNat (q a b : ℕ) : ℕ :=
  (a % q + q - b % q) % q

theorem modDiffNat_cast {q : ℕ} [NeZero q] (a b : ℕ) :
    ((modDiffNat q a b : ℕ) : ZMod q) = (a : ZMod q) - (b : ZMod q) := by
  unfold modDiffNat
  rw [ZMod.natCast_mod]
  have hle : b % q ≤ a % q + q := by
    have hlt : b % q < q := Nat.mod_lt b (NeZero.pos q)
    omega
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self,
    add_zero]

/-- Word-level master public key vector built by the DDH reduction:
`mpk[i] = Δ[i] • U + u[i] • g`. -/
@[expose] def ipfeRedMPK (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (uWord : List Bool) (x₀ x₁ uList : List ℕ) : List (List Bool) :=
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  (List.range ℓ).map fun i =>
    let Δ := modDiffNat q (x₁.getD i 0) (x₀.getD i 0)
    F.add (d, F.smul (d, Δ, uWord), F.smul (d, uList.getD i 0, gWord))

/-- Word-level challenge ciphertext coordinates built by the DDH reduction:
`Ct[i] = Δ[i] • W + u[i] • V + x_bit[i] • g`. -/
@[expose] def ipfeRedCT (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (vWord wWord : List Bool) (x₀ x₁ uList : List ℕ) (bit : Bool) : List (List Bool) :=
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let x := if bit then x₁ else x₀
  (List.range ℓ).map fun i =>
    let Δ := modDiffNat q (x₁.getD i 0) (x₀.getD i 0)
    F.add (d, F.add (d, F.smul (d, Δ, wWord), F.smul (d, uList.getD i 0, vWord)),
      F.smul (d, x.getD i 0, gWord))

/-- Word-level simulated key-derivation oracle used by the DDH reduction: answers query `y` with
`encNat (natDotMod ℓ q y uList)` and tracks admissibility `adm && ipfeAdmissibleNat ℓ q x₀ x₁ y`.
-/
@[expose] def ipfeSimOracle (q ℓ : ℕ) (uList x₀ x₁ : List ℕ)
    (req : Unit × List Bool) : StateT Bool ProbComp (List Bool) :=
  fun adm =>
    let y := decodeNatList req.2
    pure (encNat (natDotMod ℓ q y uList), adm && ipfeAdmissibleNat ℓ q x₀ x₁ y)

/-- Executable DDH distinguisher built from a selective IND-IPFE-CPA adversary `A` and fixed
challenge bit `bit` (`main.tex:626`; Abdalla et al. 2015, Section 3.1). -/
@[expose] noncomputable def ipfeToDDHDistinguisher (F : PrimeOrderGroupFamily) (len : ℕ → ℕ)
    (A : SelectiveIPFEAdversary F) (bit : Bool) : F.DDHDistinguisher :=
  fun n d u v w => do
    let out₀ ← A.commit n d
    let x₀ := out₀.1.1
    let x₁ := out₀.1.2
    let st₀ := out₀.2
    if x₀.length = len n ∧ x₁.length = len n then
      let uList ← OracleComp.replicate (len n) (F.sampleExp n d)
      let mpkWords := ipfeRedMPK F d (len n) (F.encode d u) x₀ x₁ uList
      let out₁ ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (ipfeSimOracle (F.order d) (len n) uList x₀ x₁))
        (A.preQuery n d st₀ mpkWords)).run true
      let ctWords := ipfeRedCT F d (len n) (F.encode d v) (F.encode d w) x₀ x₁ uList bit
      let out₂ ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (ipfeSimOracle (F.order d) (len n) uList x₀ x₁))
        (A.guess n d out₁.1 (F.encode d v, ctWords))).run out₁.2
      return out₂.1 && out₂.2
    else
      return false

/-! ### Polynomial-time certificates for `ipfeToDDHDistinguisher` -/

private theorem computableInPolyTime_decodeNatList :
    ComputableInPolyTime decodeNatList encBits (encList encNat) := by
  unfold decodeNatList
  exact ComputableInPolyTime.mapWith
    (ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd encBits encBits))
    ComputableInPolyTime.id' computableInPolyTime_frames

private theorem computableInPolyTime_natDotMod {α : Type} {enc : α ↪ List Bool}
    {ℓ q : α → ℕ} {xs ys : α → List ℕ}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hys : ComputableInPolyTime ys enc (encList encNat)) :
    ComputableInPolyTime (fun a => natDotMod (ℓ a) (q a) (xs a) (ys a)) enc encNat := by
  unfold natDotMod
  have hrange : ComputableInPolyTime (fun a => List.range (ℓ a)) enc (encList encUnary) :=
    ComputableInPolyTime.range.comp hℓ
  have hterm : ComputableInPolyTime
      (fun p : α × ℕ => (xs p.1).getD p.2 0 * (ys p.1).getD p.2 0)
      (encPair enc encUnary) encNat :=
    ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.listGetDWithInput (hxs.comp (by fun_prop)) (by fun_prop) 0).prod
        (ComputableInPolyTime.listGetDWithInput (hys.comp (by fun_prop)) (by fun_prop) 0))
  have hlist : ComputableInPolyTime
      (fun a => (List.range (ℓ a)).map fun i => (xs a).getD i 0 * (ys a).getD i 0)
      enc (encList encNat) :=
    ComputableInPolyTime.mapWithInput hrange hterm
  exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_sum.comp hlist) hq

private theorem computableInPolyTime_ipfeAdmissibleNat {α : Type} {enc : α ↪ List Bool}
    {ℓ q : α → ℕ} {x₀ x₁ y : α → List ℕ}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hx₀ : ComputableInPolyTime x₀ enc (encList encNat))
    (hx₁ : ComputableInPolyTime x₁ enc (encList encNat))
    (hy : ComputableInPolyTime y enc (encList encNat)) :
    ComputableInPolyTime (fun a => ipfeAdmissibleNat (ℓ a) (q a) (x₀ a) (x₁ a) (y a))
      enc encBool := by
  unfold ipfeAdmissibleNat
  have h1 := computableInPolyTime_natDotMod hℓ hq hx₀ hy
  have h2 := computableInPolyTime_natDotMod hℓ hq hx₁ hy
  exact (h1.beq h2).of_enc_eq fun a => by simp [beq_eq_decide]

private theorem computableInPolyTime_modDiffNat {α : Type} {enc : α ↪ List Bool}
    {q a b : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => modDiffNat (q x) (a x) (b x)) enc encNat := by
  unfold modDiffNat
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mod' ha hq) hq)
      (ComputableInPolyTime.binary_mod' hb hq)) hq

private theorem computableInPolyTime_ipfeRedMPK {F : PrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {ℓ : α → ℕ}
    {uWord : α → List Bool} {x₀ x₁ uList : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hu : ComputableInPolyTime uWord enc encBits)
    (hx₀ : ComputableInPolyTime x₀ enc (encList encNat))
    (hx₁ : ComputableInPolyTime x₁ enc (encList encNat))
    (huList : ComputableInPolyTime uList enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => ipfeRedMPK F (d a) (ℓ a) (uWord a) (x₀ a) (x₁ a) (uList a))
      enc (encList encBits) := by
  unfold ipfeRedMPK
  have hrange : ComputableInPolyTime (fun a => List.range (ℓ a)) enc (encList encUnary) :=
    ComputableInPolyTime.range.comp hℓ
  have hd' : ComputableInPolyTime (fun p : α × ℕ => d p.1) (encPair enc encUnary) F.encDesc :=
    hd.comp (by fun_prop)
  have hq' : ComputableInPolyTime (fun p : α × ℕ => F.order (d p.1))
      (encPair enc encUnary) encNat := F.computableInPolyTime_order.comp hd'
  have hΔ : ComputableInPolyTime
      (fun p : α × ℕ => modDiffNat (F.order (d p.1)) ((x₁ p.1).getD p.2 0) ((x₀ p.1).getD p.2 0))
      (encPair enc encUnary) encNat :=
    computableInPolyTime_modDiffNat hq'
      (ComputableInPolyTime.listGetDWithInput (hx₁.comp (by fun_prop)) (by fun_prop) 0)
      (ComputableInPolyTime.listGetDWithInput (hx₀.comp (by fun_prop)) (by fun_prop) 0)
  have hu' : ComputableInPolyTime (fun p : α × ℕ => (uList p.1).getD p.2 0)
      (encPair enc encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (huList.comp (by fun_prop)) (by fun_prop) 0
  have hterm : ComputableInPolyTime
      (fun p : α × ℕ =>
        F.add (d p.1, F.smul (d p.1,
            modDiffNat (F.order (d p.1)) ((x₁ p.1).getD p.2 0) ((x₀ p.1).getD p.2 0), uWord p.1),
          F.smul (d p.1, (uList p.1).getD p.2 0, F.encode (d p.1) (F.generator (d p.1)))))
      (encPair enc encUnary) encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_add_comp hd'
      (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd' hΔ (hu.comp (by fun_prop)))
      (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd' hu'
        (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd'))
  exact ComputableInPolyTime.mapWithInput hrange hterm

private theorem computableInPolyTime_ipfeRedCT {F : PrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {ℓ : α → ℕ}
    {vWord wWord : α → List Bool} {x₀ x₁ uList : α → List ℕ} (bit : Bool)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hv : ComputableInPolyTime vWord enc encBits)
    (hw : ComputableInPolyTime wWord enc encBits)
    (hx₀ : ComputableInPolyTime x₀ enc (encList encNat))
    (hx₁ : ComputableInPolyTime x₁ enc (encList encNat))
    (huList : ComputableInPolyTime uList enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => ipfeRedCT F (d a) (ℓ a) (vWord a) (wWord a) (x₀ a) (x₁ a) (uList a) bit)
      enc (encList encBits) := by
  unfold ipfeRedCT
  have hrange : ComputableInPolyTime (fun a => List.range (ℓ a)) enc (encList encUnary) :=
    ComputableInPolyTime.range.comp hℓ
  have hd' : ComputableInPolyTime (fun p : α × ℕ => d p.1) (encPair enc encUnary) F.encDesc :=
    hd.comp (by fun_prop)
  have hq' : ComputableInPolyTime (fun p : α × ℕ => F.order (d p.1))
      (encPair enc encUnary) encNat := F.computableInPolyTime_order.comp hd'
  have hΔ : ComputableInPolyTime
      (fun p : α × ℕ => modDiffNat (F.order (d p.1)) ((x₁ p.1).getD p.2 0) ((x₀ p.1).getD p.2 0))
      (encPair enc encUnary) encNat :=
    computableInPolyTime_modDiffNat hq'
      (ComputableInPolyTime.listGetDWithInput (hx₁.comp (by fun_prop)) (by fun_prop) 0)
      (ComputableInPolyTime.listGetDWithInput (hx₀.comp (by fun_prop)) (by fun_prop) 0)
  have hu' : ComputableInPolyTime (fun p : α × ℕ => (uList p.1).getD p.2 0)
      (encPair enc encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (huList.comp (by fun_prop)) (by fun_prop) 0
  have hx : ComputableInPolyTime (fun a => if bit then x₁ a else x₀ a) enc (encList encNat) := by
    cases bit <;> simpa using ‹_›
  have hx' : ComputableInPolyTime (fun p : α × ℕ => (if bit then x₁ p.1 else x₀ p.1).getD p.2 0)
      (encPair enc encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (hx.comp (by fun_prop)) (by fun_prop) 0
  have hterm : ComputableInPolyTime
      (fun p : α × ℕ =>
        F.add (d p.1,
          F.add (d p.1,
            F.smul (d p.1,
              modDiffNat (F.order (d p.1)) ((x₁ p.1).getD p.2 0) ((x₀ p.1).getD p.2 0), wWord p.1),
            F.smul (d p.1, (uList p.1).getD p.2 0, vWord p.1)),
          F.smul (d p.1, (if bit then x₁ p.1 else x₀ p.1).getD p.2 0,
            F.encode (d p.1) (F.generator (d p.1)))))
      (encPair enc encUnary) encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_add_comp hd'
      (PrimeOrderGroupFamily.computableInPolyTime_add_comp hd'
        (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd' hΔ (hw.comp (by fun_prop)))
        (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd' hu' (hv.comp (by fun_prop))))
      (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd' hx'
        (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd'))
  exact ComputableInPolyTime.mapWithInput hrange hterm

private def encUnitWord : Unit ↪ List Bool :=
  ⟨fun _ => [], fun _ _ _ => rfl⟩

private def ipfeEncOut₀ : ((List ℕ × List ℕ) × List Bool) ↪ List Bool :=
  encPair (encPair (encList encNat) (encList encNat)) encBits

private def ipfeEnc1 (F : PrimeOrderGroupFamily) :
    (F.DDHInput × ((List ℕ × List ℕ) × List Bool)) ↪ List Bool :=
  encPair F.encDDHInput ipfeEncOut₀

private def ipfeEnc2 (F : PrimeOrderGroupFamily) :
    ((F.DDHInput × ((List ℕ × List ℕ) × List Bool)) × List ℕ) ↪ List Bool :=
  encPair (ipfeEnc1 F) (encList encNat)

private def ipfeEnc3 (F : PrimeOrderGroupFamily) :
    (((F.DDHInput × ((List ℕ × List ℕ) × List Bool)) × List ℕ) × (List Bool × Bool)) ↪
      List Bool :=
  encPair (ipfeEnc2 F) (encPair encBits encBool)

private theorem ipfeEnc1_ddh (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.DDHInput × ((List ℕ × List ℕ) × List Bool) => p.1)
      (ipfeEnc1 F) F.encDDHInput :=
  ComputableInPolyTime.fst F.encDDHInput ipfeEncOut₀

private theorem ipfeEnc1_x0 (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.DDHInput × ((List ℕ × List ℕ) × List Bool) => p.2.1.1)
      (ipfeEnc1 F) (encList encNat) :=
  (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp
    ((ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat)) encBits).comp
      (ComputableInPolyTime.snd F.encDDHInput ipfeEncOut₀))

private theorem ipfeEnc1_x1 (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.DDHInput × ((List ℕ × List ℕ) × List Bool) => p.2.1.2)
      (ipfeEnc1 F) (encList encNat) :=
  (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp
    ((ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat)) encBits).comp
      (ComputableInPolyTime.snd F.encDDHInput ipfeEncOut₀))

private theorem ipfeEnc1_st0 (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.DDHInput × ((List ℕ × List ℕ) × List Bool) => p.2.2)
      (ipfeEnc1 F) encBits :=
  (ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat)) encBits).comp
    (ComputableInPolyTime.snd F.encDDHInput ipfeEncOut₀)

private theorem isPPT_ipfeSimOracle_handler {F : PrimeOrderGroupFamily} {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    IsPPTOn (encPair (ipfeEnc2 F) (encPair (encPair encUnitWord encBits) encBool))
      (encPair encBits encBool)
      (fun ⟨caller, req, adm⟩ =>
        ipfeSimOracle (F.order caller.1.1.groupParameters) (len caller.1.1.secParam)
          caller.2 caller.1.2.1.1 caller.1.2.1.2 req adm) := by
  let encReq := encPair encUnitWord encBits
  let encRS := encPair encReq encBool
  have hcaller := ComputableInPolyTime.fst (ipfeEnc2 F) encRS
  have hC₁ := (ComputableInPolyTime.fst (ipfeEnc1 F) (encList encNat)).comp hcaller
  have hDDH := (ipfeEnc1_ddh F).comp hC₁
  have hx₀ := (ipfeEnc1_x0 F).comp hC₁
  have hx₁ := (ipfeEnc1_x1 F).comp hC₁
  have hlen' := hlen.comp (F.encDDHInput_secParam_polyTime hDDH)
  have hq := F.computableInPolyTime_order.comp (F.encDDHInput_groupParameters_polyTime hDDH)
  have huL := (ComputableInPolyTime.snd (ipfeEnc1 F) (encList encNat)).comp hcaller
  have hrs := ComputableInPolyTime.snd (ipfeEnc2 F) encRS
  have hword := (ComputableInPolyTime.snd encUnitWord encBits).comp
    ((ComputableInPolyTime.fst encReq encBool).comp hrs)
  have hadm := (ComputableInPolyTime.snd encReq encBool).comp hrs
  have hy := computableInPolyTime_decodeNatList.comp hword
  have hsk := ComputableInPolyTime.natBits.comp (computableInPolyTime_natDotMod hlen' hq hy huL)
  have hok := computableInPolyTime_ipfeAdmissibleNat hlen' hq hx₀ hx₁ hy
  exact (hsk.prod (ComputableInPolyTime.bool_and.comp (hadm.prod hok))).isPPTOn

private theorem ipfeSimOracle_preserves {F : PrimeOrderGroupFamily} (len : ℕ → ℕ)
    (a : (F.DDHInput × ((List ℕ × List ℕ) × List Bool)) × List ℕ)
    (req : Unit × List Bool) (adm : Bool) (_ : True)
    (result : List Bool × Bool)
    (hres : result ∈ (ProbComp.eval (ipfeSimOracle (F.order a.1.1.groupParameters)
      (len a.1.1.secParam) a.2 a.1.2.1.1 a.1.2.1.2 req adm)).support) :
    True ∧ result.1.length ≤ (encNat (F.order a.1.1.groupParameters + 1)).length ∧
      (encBool result.2).length ≤ (encBool adm).length +
        (encNat (F.order a.1.1.groupParameters + 1)).length := by
  simp only [ipfeSimOracle, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
  subst hres
  refine ⟨trivial, ?_, ?_⟩
  · have hlt : natDotMod (len a.1.1.secParam) (F.order a.1.1.groupParameters)
        (decodeNatList req.2) a.2 < F.order a.1.1.groupParameters :=
      Nat.mod_lt _ (F.prime_order a.1.1.groupParameters).pos
    exact (length_encNat_le_log2 hlt.le).trans
      (log2_succ_le_length_encNat (F.order a.1.1.groupParameters))
  · simp [encBool_apply]

private theorem computableInPolyTime_ipfeRes2 (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun pair : ((F.DDHInput × ((List ℕ × List ℕ) × List Bool)) × List ℕ) × List Bool =>
        (encNat (F.order pair.1.1.1.groupParameters + 1)).length)
      (encPair (ipfeEnc2 F) encBits) encUnary := by
  have hC₁ := (ComputableInPolyTime.fst (ipfeEnc1 F) (encList encNat)).comp
    (ComputableInPolyTime.fst (ipfeEnc2 F) encBits)
  have hq := F.computableInPolyTime_order.comp
    (F.encDDHInput_groupParameters_polyTime ((ipfeEnc1_ddh F).comp hC₁))
  exact ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.natBits.comp
    (ComputableInPolyTime.binary_add' hq (ComputableInPolyTime.const 1)))

private theorem isPPT_ipfeStage1 {F : PrimeOrderGroupFamily} {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary)
    {A : SelectiveIPFEAdversary F} (hA : A.IsPPT) :
    IsPPTOn (ipfeEnc2 F) (encPair encBits encBool)
      (fun p => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (ipfeSimOracle (F.order p.1.1.groupParameters) (len p.1.1.secParam)
            p.2 p.1.2.1.1 p.1.2.1.2))
        (A.preQuery p.1.1.secParam p.1.1.groupParameters p.1.2.2
          (ipfeRedMPK F p.1.1.groupParameters (len p.1.1.secParam)
            (F.encode p.1.1.groupParameters p.1.1.leftPublic) p.1.2.1.1 p.1.2.1.2 p.2))).run
        true) := by
  have hC₁ := ComputableInPolyTime.fst (ipfeEnc1 F) (encList encNat)
  have hDDH := (ipfeEnc1_ddh F).comp hC₁
  have hn := F.encDDHInput_secParam_polyTime hDDH
  have hd := F.encDDHInput_groupParameters_polyTime hDDH
  have hmpk := computableInPolyTime_ipfeRedMPK hd (hlen.comp hn)
    (F.encDDHInput_leftPublic_polyTime hDDH) ((ipfeEnc1_x0 F).comp hC₁)
    ((ipfeEnc1_x1 F).comp hC₁) (ComputableInPolyTime.snd (ipfeEnc1 F) (encList encNat))
  exact hA.preQuery.run_interpret_preprocess (operationEncoding := encUnitWord)
    (stateEncoding := encBool)
    (resources := fun a _ => (encNat (F.order a.1.1.groupParameters + 1)).length)
    (hn.prod (hd.prod (((ipfeEnc1_st0 F).comp hC₁).prod hmpk)))
    (isPPT_ipfeSimOracle_handler hlen) (ComputableInPolyTime.const true)
    (fun _ _ => True) (fun _ => trivial) (computableInPolyTime_ipfeRes2 F)
    (ipfeSimOracle_preserves len)

private theorem isPPT_ipfeStage2 {F : PrimeOrderGroupFamily} {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary)
    {A : SelectiveIPFEAdversary F} (hA : A.IsPPT) (bit : Bool) :
    IsPPTOn (ipfeEnc3 F) (encPair encBool encBool)
      (fun p => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (ipfeSimOracle (F.order p.1.1.1.groupParameters) (len p.1.1.1.secParam)
            p.1.2 p.1.1.2.1.1 p.1.1.2.1.2))
        (A.guess p.1.1.1.secParam p.1.1.1.groupParameters p.2.1
          (F.encode p.1.1.1.groupParameters p.1.1.1.rightPublic,
            ipfeRedCT F p.1.1.1.groupParameters (len p.1.1.1.secParam)
              (F.encode p.1.1.1.groupParameters p.1.1.1.rightPublic)
              (F.encode p.1.1.1.groupParameters p.1.1.1.candidateShared)
              p.1.1.2.1.1 p.1.1.2.1.2 p.1.2 bit))).run
        p.2.2) := by
  have hC₂ := ComputableInPolyTime.fst (ipfeEnc2 F) (encPair encBits encBool)
  have hOut₂ := ComputableInPolyTime.snd (ipfeEnc2 F) (encPair encBits encBool)
  have hst₁ := (ComputableInPolyTime.fst encBits encBool).comp hOut₂
  have hadm := (ComputableInPolyTime.snd encBits encBool).comp hOut₂
  have hC₁ := (ComputableInPolyTime.fst (ipfeEnc1 F) (encList encNat)).comp hC₂
  have hDDH := (ipfeEnc1_ddh F).comp hC₁
  have hn := F.encDDHInput_secParam_polyTime hDDH
  have hd := F.encDDHInput_groupParameters_polyTime hDDH
  have hvW := F.encDDHInput_rightPublic_polyTime hDDH
  have hct := computableInPolyTime_ipfeRedCT bit hd (hlen.comp hn) hvW
    (F.encDDHInput_candidateShared_polyTime hDDH) ((ipfeEnc1_x0 F).comp hC₁)
    ((ipfeEnc1_x1 F).comp hC₁)
    ((ComputableInPolyTime.snd (ipfeEnc1 F) (encList encNat)).comp hC₂)
  let encRS := encPair (encPair encUnitWord encBits) encBool
  have hhandler₃ := (isPPT_ipfeSimOracle_handler (F := F) hlen).preprocess
    ((hC₂.comp (ComputableInPolyTime.fst (ipfeEnc3 F) encRS)).prod
      (ComputableInPolyTime.snd (ipfeEnc3 F) encRS))
  have hres₃ : ComputableInPolyTime
      (fun pair : (((F.DDHInput × ((List ℕ × List ℕ) × List Bool)) × List ℕ) ×
          (List Bool × Bool)) × List Bool =>
        (encNat (F.order pair.1.1.1.1.groupParameters + 1)).length)
      (encPair (ipfeEnc3 F) encBits) encUnary :=
    ((computableInPolyTime_ipfeRes2 F).comp
      ((hC₂.comp (ComputableInPolyTime.fst (ipfeEnc3 F) encBits)).prod
        (ComputableInPolyTime.snd (ipfeEnc3 F) encBits))).of_enc_eq fun _ => rfl
  exact hA.guess.run_interpret_preprocess (operationEncoding := encUnitWord)
    (stateEncoding := encBool)
    (resources := fun a _ => (encNat (F.order a.1.1.1.groupParameters + 1)).length)
    (hn.prod (hd.prod (hst₁.prod (hvW.prod hct))))
    hhandler₃ hadm (fun _ _ => True) (fun _ => trivial) hres₃
    (fun a req adm _ result hres => ipfeSimOracle_preserves len a.1 req adm trivial result hres)

/-- `ipfeToDDHDistinguisher` is uniform strict PPT whenever `len` is computable in unary polynomial
time and `A` is PPT. -/
theorem isPPT_ipfeToDDHDistinguisher {F : PrimeOrderGroupFamily} {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary)
    {A : SelectiveIPFEAdversary F} (hA : A.IsPPT) (bit : Bool) :
    (ipfeToDDHDistinguisher F len A bit).IsPPT := by
  unfold PrimeOrderGroupFamily.DDHDistinguisher.IsPPT ipfeToDDHDistinguisher
  have hcommit : IsPPTOn F.encDDHInput ipfeEncOut₀
      (fun x => A.commit x.secParam x.groupParameters) :=
    hA.commit.preprocess ((F.encDDHInput_secParam_polyTime .id').prod
      (F.encDDHInput_groupParameters_polyTime .id'))
  refine hcommit.bind_with ?_
  have hn₁ := F.encDDHInput_secParam_polyTime (ipfeEnc1_ddh F)
  have hd₁ := F.encDDHInput_groupParameters_polyTime (ipfeEnc1_ddh F)
  have hlen₁ := hlen.comp hn₁
  have hcond : ComputableInPolyTime
      (fun p : F.DDHInput × ((List ℕ × List ℕ) × List Bool) =>
        decide (p.2.1.1.length = len p.1.secParam ∧ p.2.1.2.length = len p.1.secParam))
      (ipfeEnc1 F) encBool := by
    have heq0 := ((ComputableInPolyTime.length_list encNat).comp (ipfeEnc1_x0 F)).beq hlen₁
    have heq1 := ((ComputableInPolyTime.length_list encNat).comp (ipfeEnc1_x1 F)).beq hlen₁
    exact (ComputableInPolyTime.bool_and.comp (heq0.prod heq1)).of_enc_eq fun p => by
      simp [beq_eq_decide]
  refine IsPPTOn.ite hcond ?_ (ComputableInPolyTime.const false).isPPTOn
  have hrep : IsPPTOn (ipfeEnc1 F) (encList encNat)
      (fun p => OracleComp.replicate (len p.1.secParam)
        (F.sampleExp p.1.secParam p.1.groupParameters)) :=
    (F.isPPTOn_sampleExp hn₁ hd₁).replicate hlen₁
  refine hrep.bind_with ?_
  refine (isPPT_ipfeStage1 hlen hA).bind_with ?_
  exact ((isPPT_ipfeStage2 hlen hA bit).map ComputableInPolyTime.bool_and).congr fun p => by
    simp [ProbComp.eval_map]

/-! ### Distributional analysis of the DDH reduction -/

private theorem ipfeRedMPK_eq (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (a : ZMod (F.order d)) (x₀ x₁ : List ℕ) (u : Fin ℓ → ZMod (F.order d)) :
    ipfeRedMPK F d ℓ (F.encode d (a • F.generator d)) x₀ x₁ (List.ofFn fun i => (u i).val) =
      List.ofFn fun i : Fin ℓ =>
        F.encode d ((a * ((x₁.getD i.1 0 : ZMod (F.order d)) - (x₀.getD i.1 0 : ZMod (F.order d)))
          + u i) • F.generator d) := by
  apply List.ext_getElem
  · simp [ipfeRedMPK]
  · intro i hi₁ hi₂
    have hi : i < ℓ := by simpa [ipfeRedMPK] using hi₁
    simp only [ipfeRedMPK, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some,
      F.smul_encode, F.add_encode, modDiffNat_cast, ZMod.natCast_zmod_val, smul_smul, ← add_smul]
    congr 2
    ring

private theorem ipfeRedCT_eq (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (b c : ZMod (F.order d)) (x₀ x₁ : List ℕ) (u : Fin ℓ → ZMod (F.order d)) (bit : Bool) :
    ipfeRedCT F d ℓ (F.encode d (b • F.generator d)) (F.encode d (c • F.generator d))
        x₀ x₁ (List.ofFn fun i => (u i).val) bit =
      List.ofFn fun i : Fin ℓ =>
        F.encode d ((c * ((x₁.getD i.1 0 : ZMod (F.order d)) - (x₀.getD i.1 0 : ZMod (F.order d)))
          + b * u i + ((if bit then x₁ else x₀).getD i.1 0 : ZMod (F.order d))) •
          F.generator d) := by
  apply List.ext_getElem
  · simp [ipfeRedCT]
  · intro i hi₁ hi₂
    have hi : i < ℓ := by simpa [ipfeRedCT] using hi₁
    simp only [ipfeRedCT, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some,
      F.smul_encode, F.add_encode, modDiffNat_cast, ZMod.natCast_zmod_val, smul_smul, ← add_smul]
    congr 2
    ring

private theorem listToVec_ofFn_val {q ℓ : ℕ} [NeZero q] (u : Fin ℓ → ZMod q) :
    listToVec q ℓ (List.ofFn fun i => (u i).val) = u := by
  funext i
  simp [listToVec, List.getD_eq_getElem?_getD, i.isLt]

private theorem ipfeSimOracle_eq_keyOracle (F : PrimeOrderGroupFamily) (d : F.Desc) (ℓ : ℕ)
    (u : Fin ℓ → ZMod (F.order d)) (x₀ x₁ : List ℕ) :
    ipfeSimOracle (F.order d) ℓ (List.ofFn fun i => (u i).val) x₀ x₁ =
      ipfeKeyOracle d ℓ u x₀ x₁ := by
  funext req adm
  simp [ipfeSimOracle, ipfeKeyOracle, natDotMod_eq_innerProduct_val, listToVec_ofFn_val]

/-- Ideal inner body of the reduction (with exact `u : Fin (len n) → ZMod (F.order d)` instead of
`sampleExp`) for fixed `(d, x₀, x₁, st₀, a, b, c)`. -/
private noncomputable def ipfeIdealBody (F : PrimeOrderGroupFamily) (len : ℕ → ℕ)
    (A : SelectiveIPFEAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (x₀ x₁ : List ℕ) (st₀ : List Bool) (a b c : ZMod (F.order d))
    (u : Fin (len n) → ZMod (F.order d)) : Game := do
  let uList := List.ofFn fun i => (u i).val
  let mpkWords := ipfeRedMPK F d (len n) (F.encode d (a • F.generator d)) x₀ x₁ uList
  let out₁ ← ProbComp.eval ((OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (ipfeKeyOracle d (len n) u x₀ x₁))
    (A.preQuery n d st₀ mpkWords)).run true)
  let ctWords := ipfeRedCT F d (len n) (F.encode d (b • F.generator d))
    (F.encode d (c • F.generator d)) x₀ x₁ uList bit
  let out₂ ← ProbComp.eval ((OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (ipfeKeyOracle d (len n) u x₀ x₁))
    (A.guess n d out₁.1 (F.encode d (b • F.generator d), ctWords))).run out₁.2)
  return out₂.1 && out₂.2

/-- Swapping `u` for `s = a • Δ + u` in `ipfeKeyOracle` leaves `ipfeIdealBody` unchanged because
`⟨s, y⟩ = ⟨u, y⟩` on every admissible query `y`. -/
private theorem ipfeIdealBody_oracle_swap (F : PrimeOrderGroupFamily) (len : ℕ → ℕ)
    (A : SelectiveIPFEAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (x₀ x₁ : List ℕ) (st₀ : List Bool) (a b c : ZMod (F.order d))
    (u : Fin (len n) → ZMod (F.order d)) :
    let Δ : Fin (len n) → ZMod (F.order d) :=
      fun i => (x₁.getD i.1 0 : ZMod (F.order d)) - (x₀.getD i.1 0 : ZMod (F.order d))
    let s : Fin (len n) → ZMod (F.order d) := fun i => a * Δ i + u i
    let mpkWords := List.ofFn fun i : Fin (len n) => F.encode d (s i • F.generator d)
    let ctWords := List.ofFn fun i : Fin (len n) =>
      F.encode d ((c * Δ i + b * u i +
        ((if bit then x₁ else x₀).getD i.1 0 : ZMod (F.order d))) • F.generator d)
    ipfeIdealBody F len A bit n d x₀ x₁ st₀ a b c u = (do
      let out₁ ← ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (ipfeKeyOracle d (len n) s x₀ x₁))
        (A.preQuery n d st₀ mpkWords)).run true)
      let out₂ ← ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (ipfeKeyOracle d (len n) s x₀ x₁))
        (A.guess n d out₁.1 (F.encode d (b • F.generator d), ctWords))).run out₁.2)
      return out₂.1 && out₂.2) := by
  dsimp only
  unfold ipfeIdealBody
  dsimp only
  rw [ipfeRedMPK_eq, ipfeRedCT_eq]
  set Δ : Fin (len n) → ZMod (F.order d) :=
    fun i => (x₁.getD i.1 0 : ZMod (F.order d)) - (x₀.getD i.1 0 : ZMod (F.order d))
  set s : Fin (len n) → ZMod (F.order d) := fun i => a * Δ i + u i
  have hagree : ∀ req : Unit × List Bool,
      ipfeAdmissibleNat (len n) (F.order d) x₀ x₁ (decodeNatList req.2) = true →
      encNat (innerProduct (listToVec (F.order d) (len n) (decodeNatList req.2)) u).val =
      encNat (innerProduct (listToVec (F.order d) (len n) (decodeNatList req.2)) s).val := by
    intro req hok
    rw [ipfeAdmissibleNat_eq_decide, decide_eq_true_eq] at hok
    congr 2
    have hΔ : innerProduct (listToVec (F.order d) (len n) (decodeNatList req.2)) Δ = 0 := by
      have hsub : Δ = listToVec (F.order d) (len n) x₁ - listToVec (F.order d) (len n) x₀ := by
        funext i; rfl
      rw [hsub, innerProduct_comm, innerProduct_sub_left, innerProduct_comm, hok,
        innerProduct_comm, sub_self]
    have hs : s = a • Δ + u := by funext i; rfl
    rw [hs, innerProduct_comm (listToVec (F.order d) (len n) (decodeNatList req.2)) (a • Δ + u),
      innerProduct_add_left, innerProduct_smul_left, innerProduct_comm Δ, hΔ, mul_zero, zero_add,
      innerProduct_comm]
  have hguess (st₁ : List Bool) (adm₁ : Bool) :
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (ipfeKeyOracle d (len n) u x₀ x₁))
        (A.guess n d st₁ (F.encode d (b • F.generator d),
          List.ofFn fun i : Fin (len n) =>
            F.encode d ((c * Δ i + b * u i +
              ((if bit then x₁ else x₀).getD i.1 0 : ZMod (F.order d))) •
              F.generator d)))).run adm₁)).bind (fun out₂ => PMF.pure (out₂.1 && out₂.2)) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (ipfeKeyOracle d (len n) s x₀ x₁))
        (A.guess n d st₁ (F.encode d (b • F.generator d),
          List.ofFn fun i : Fin (len n) =>
            F.encode d ((c * Δ i + b * u i +
              ((if bit then x₁ else x₀).getD i.1 0 : ZMod (F.order d))) •
              F.generator d)))).run adm₁)).bind (fun out₂ => PMF.pure (out₂.1 && out₂.2)) :=
    run_adm_congr_of_agree_on_ok
      (fun req => encNat (innerProduct (listToVec (F.order d) (len n) (decodeNatList req.2)) u).val)
      (fun req => encNat (innerProduct (listToVec (F.order d) (len n) (decodeNatList req.2)) s).val)
      (fun req => ipfeAdmissibleNat (len n) (F.order d) x₀ x₁ (decodeNatList req.2))
      hagree _ adm₁ _ (fun bGuess => by simp)
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  trans (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ipfeKeyOracle d (len n) u x₀ x₁))
      (A.preQuery n d st₀ (List.ofFn fun i : Fin (len n) => F.encode d (s i • F.generator d)))).run
      true)).bind (fun out₁ =>
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (ipfeKeyOracle d (len n) s x₀ x₁))
          (A.guess n d out₁.1 (F.encode d (b • F.generator d),
            List.ofFn fun i : Fin (len n) =>
              F.encode d ((c * Δ i + b * u i +
                ((if bit then x₁ else x₀).getD i.1 0 : ZMod (F.order d))) •
                F.generator d)))).run out₁.2)).bind (fun out₂ => PMF.pure (out₂.1 && out₂.2)))
  · congr 1
    funext out₁
    exact hguess out₁.1 out₁.2
  · exact run_adm_congr_of_agree_on_ok
      (fun req => encNat (innerProduct (listToVec (F.order d) (len n) (decodeNatList req.2)) u).val)
      (fun req => encNat (innerProduct (listToVec (F.order d) (len n) (decodeNatList req.2)) s).val)
      (fun req => ipfeAdmissibleNat (len n) (F.order d) x₀ x₁ (decodeNatList req.2))
      hagree _ true _ (fun st₁ => run_adm_false_bind_eq_pure_false _ _ _ _ (fun bGuess => by simp))

/-- Sampling loss for `OracleComp.replicate m (F.sampleExp n d)` vs exact uniform on
`Fin m → ZMod (F.order d)`. -/
private theorem advantage_replicate_sampleExp_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (m : ℕ) (k : List ℕ → Game)
    (hk : ∀ xs ys : List ℕ, xs.length = m → ys.length = m →
      (∀ i (_ : i < m), (xs.getD i 0 : ZMod (F.order d)) = (ys.getD i 0 : ZMod (F.order d))) →
      k xs = k ys) :
    Game.advantage
      ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).bind k)
      ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind
        fun u => k (List.ofFn fun i => (u i).val)) ≤
      (m : ℝ≥0) / 2 ^ n := by
  have hlaw : (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).bind k =
      (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind
        fun a => k (List.ofFn fun i => ((a i : ZMod (F.order d))).val) := by
    have hrep : ∀ r : ℕ, ProbComp.eval (OracleComp.replicate r (F.sampleExp n d)) =
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) r).map List.ofFn := by
      intro r
      induction r with
      | zero => simp [OracleComp.replicate_zero, PMF.iid, List.ofFn_zero]
      | succ r ih =>
        simp only [OracleComp.replicate_succ, PMF.iid, ProbComp.eval_bind, ProbComp.eval_map, ih,
          PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def, List.ofFn_succ,
          Fin.cons_zero, Fin.cons_succ]
    rw [hrep m, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    apply hk _ _ (by simp) (by simp)
    intro i hi
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hlaw, ← PMF.iid_uniformOfFintype]
  exact F.advantage_bind_iid_sampleExp_le n d m fun u => k (List.ofFn fun i => (u i).val)

/-- Ideal real-DDH game (with exact uniform `u`) equals `sINDIPFEGame`. -/
private theorem idealRealGame_eq_sINDIPFEGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (len : ℕ → ℕ) (A : SelectiveIPFEAdversary F) (bit : Bool) (n : ℕ) :
    ((setup n).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (ProbComp.eval (A.commit n d)).bind fun out₀ =>
            if out₀.1.1.length = len n ∧ out₀.1.2.length = len n then
              (PMF.uniformOfFintype (Fin (len n) → ZMod (F.order d))).bind fun u =>
                ipfeIdealBody F len A bit n d out₀.1.1 out₀.1.2 out₀.2 a b (a * b) u
            else PMF.pure false) =
    sINDIPFEGame F setup len A bit n := by
  unfold sINDIPFEGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  congr 1; funext d
  conv_lhs =>
    arg 2; ext a
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d))) (ProbComp.eval (A.commit n d))]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d))) (ProbComp.eval (A.commit n d))]
  congr 1; funext out₀
  by_cases hlen : out₀.1.1.length = len n ∧ out₀.1.2.length = len n
  · simp only [hlen, and_self, ↓reduceIte]
    set Δ : Fin (len n) → ZMod (F.order d) :=
      fun i => (out₀.1.2.getD i.1 0 : ZMod (F.order d)) - (out₀.1.1.getD i.1 0 : ZMod (F.order d))
    have hinner (a b : ZMod (F.order d)) :
        ((PMF.uniformOfFintype (Fin (len n) → ZMod (F.order d))).bind fun u =>
          ipfeIdealBody F len A bit n d out₀.1.1 out₀.1.2 out₀.2 a b (a * b) u) =
        (PMF.uniformOfFintype (Fin (len n) → ZMod (F.order d))).bind fun s =>
          let mpkWords := List.ofFn fun i : Fin (len n) => F.encode d (s i • F.generator d)
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (ipfeKeyOracle d (len n) s out₀.1.1 out₀.1.2))
            (A.preQuery n d out₀.2 mpkWords)).run true)).bind fun out₁ =>
          let ctWords := List.ofFn fun i : Fin (len n) =>
            F.encode d (b • (s i • F.generator d) +
              ((if bit then out₀.1.2 else out₀.1.1).getD i.1 0 : ZMod (F.order d)) •
                F.generator d)
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (ipfeKeyOracle d (len n) s out₀.1.1 out₀.1.2))
            (A.guess n d out₁.1 (F.encode d (b • F.generator d), ctWords))).run out₁.2)).bind
            fun out₂ => PMF.pure (out₂.1 && out₂.2) := by
      conv_rhs => rw [← PMF.uniformOfFintype_bind_equiv (Equiv.addLeft (a • Δ))]
      congr 1; funext u
      rw [ipfeIdealBody_oracle_swap]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Equiv.coe_addLeft]
      have hs : (fun i : Fin (len n) =>
          a * ((out₀.1.2.getD i.1 0 : ZMod (F.order d)) -
            (out₀.1.1.getD i.1 0 : ZMod (F.order d))) + u i) = a • Δ + u := by
        funext i; rfl
      have hct : (fun i : Fin (len n) =>
          F.encode d ((a * b * ((out₀.1.2.getD i.1 0 : ZMod (F.order d)) -
            (out₀.1.1.getD i.1 0 : ZMod (F.order d))) + b * u i +
            ((if bit then out₀.1.2 else out₀.1.1).getD i.1 0 : ZMod (F.order d))) •
            F.generator d)) =
          (fun i : Fin (len n) =>
            F.encode d (b • ((a • Δ + u) i • F.generator d) +
              ((if bit then out₀.1.2 else out₀.1.1).getD i.1 0 : ZMod (F.order d)) •
              F.generator d)) := by
        funext i
        rw [smul_smul, ← add_smul]
        congr 2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Δ]
        ring
      simp only [hs, hct]
      rfl
    simp_rw [hinner, PMF.bind_const]
    rw [PMF.bind_comm]
    congr 1; funext s
    rw [PMF.bind_comm]
  · simp only [hlen, ↓reduceIte, PMF.bind_const]

/-- Ideal random-DDH game (with exact uniform `u`) is identically distributed for `bit = false`
and `bit = true` via the exponent shift `δ ↦ δ + 1` on `c = a * b + δ`. -/
private theorem idealRandomGame_false_eq_true (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (len : ℕ → ℕ) (A : SelectiveIPFEAdversary F) (n : ℕ) :
    ((setup n).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
            (ProbComp.eval (A.commit n d)).bind fun out₀ =>
              if out₀.1.1.length = len n ∧ out₀.1.2.length = len n then
                (PMF.uniformOfFintype (Fin (len n) → ZMod (F.order d))).bind fun u =>
                  ipfeIdealBody F len A false n d out₀.1.1 out₀.1.2 out₀.2 a b c u
              else PMF.pure false) =
    ((setup n).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
            (ProbComp.eval (A.commit n d)).bind fun out₀ =>
              if out₀.1.1.length = len n ∧ out₀.1.2.length = len n then
                (PMF.uniformOfFintype (Fin (len n) → ZMod (F.order d))).bind fun u =>
                  ipfeIdealBody F len A true n d out₀.1.1 out₀.1.2 out₀.2 a b c u
              else PMF.pure false) := by
  congr 1; funext d
  congr 1; funext a
  congr 1; funext b
  rw [← PMF.uniformOfFintype_bind_equiv (Equiv.addRight (1 : ZMod (F.order d)))]
  congr 1; funext c
  congr 1; funext out₀
  split_ifs with hlen
  · congr 1; funext u
    rw [ipfeIdealBody_oracle_swap, ipfeIdealBody_oracle_swap]
    have hct : (fun i : Fin (len n) =>
        F.encode d (((c + 1) * ((out₀.1.2.getD i.1 0 : ZMod (F.order d)) -
          (out₀.1.1.getD i.1 0 : ZMod (F.order d))) + b * u i +
          (out₀.1.1.getD i.1 0 : ZMod (F.order d))) • F.generator d)) =
        (fun i : Fin (len n) =>
          F.encode d ((c * ((out₀.1.2.getD i.1 0 : ZMod (F.order d)) -
            (out₀.1.1.getD i.1 0 : ZMod (F.order d))) + b * u i +
            (out₀.1.2.getD i.1 0 : ZMod (F.order d))) • F.generator d)) := by
      funext i
      congr 2
      ring
    simpa only [Equiv.coe_addRight, Bool.false_eq_true, ↓reduceIte] using
      congrArg (fun ct => (do
        let out₁ ← ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (ipfeKeyOracle d (len n)
              (fun i => a * ((out₀.1.2.getD i.1 0 : ZMod (F.order d)) -
                (out₀.1.1.getD i.1 0 : ZMod (F.order d))) + u i) out₀.1.1 out₀.1.2))
          (A.preQuery n d out₀.2 (List.ofFn fun i : Fin (len n) =>
            F.encode d ((a * ((out₀.1.2.getD i.1 0 : ZMod (F.order d)) -
              (out₀.1.1.getD i.1 0 : ZMod (F.order d))) + u i) • F.generator d)))).run true)
        let out₂ ← ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (ipfeKeyOracle d (len n)
              (fun i => a * ((out₀.1.2.getD i.1 0 : ZMod (F.order d)) -
                (out₀.1.1.getD i.1 0 : ZMod (F.order d))) + u i) out₀.1.1 out₀.1.2))
          (A.guess n d out₁.1 (F.encode d (b • F.generator d), List.ofFn ct))).run out₁.2)
        return out₂.1 && out₂.2 : Game)) hct
  · rfl

/-- Pointwise sampling bound for the reduction body at fixed `(d, a, b, c)`. -/
private theorem advantage_body_sampleExp_le (F : PrimeOrderGroupFamily) (len : ℕ → ℕ)
    (A : SelectiveIPFEAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (a b c : ZMod (F.order d)) :
    Game.advantage
      (ProbComp.eval (ipfeToDDHDistinguisher F len A bit n d
        (a • F.generator d) (b • F.generator d) (c • F.generator d)))
      ((ProbComp.eval (A.commit n d)).bind fun out₀ =>
        if out₀.1.1.length = len n ∧ out₀.1.2.length = len n then
          (PMF.uniformOfFintype (Fin (len n) → ZMod (F.order d))).bind fun u =>
            ipfeIdealBody F len A bit n d out₀.1.1 out₀.1.2 out₀.2 a b c u
        else PMF.pure false) ≤
      (len n : ℝ≥0) / 2 ^ n := by
  unfold ipfeToDDHDistinguisher
  simp only [ProbComp.eval_bind]
  refine Game.advantage_bind_le_nnreal (ProbComp.eval (A.commit n d)) _ _ fun out₀ => ?_
  split_ifs with hlen
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    let k (uList : List ℕ) : Game := do
      let mpkWords := ipfeRedMPK F d (len n) (F.encode d (a • F.generator d)) out₀.1.1 out₀.1.2
        uList
      let out₁ ← ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (ipfeSimOracle (F.order d) (len n) uList out₀.1.1 out₀.1.2))
        (A.preQuery n d out₀.2 mpkWords)).run true)
      let ctWords := ipfeRedCT F d (len n) (F.encode d (b • F.generator d))
        (F.encode d (c • F.generator d)) out₀.1.1 out₀.1.2 uList bit
      let out₂ ← ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (ipfeSimOracle (F.order d) (len n) uList out₀.1.1 out₀.1.2))
        (A.guess n d out₁.1 (F.encode d (b • F.generator d), ctWords))).run out₁.2)
      return out₂.1 && out₂.2
    have hk_eq : ∀ u : Fin (len n) → ZMod (F.order d),
        k (List.ofFn fun i => (u i).val) =
          ipfeIdealBody F len A bit n d out₀.1.1 out₀.1.2 out₀.2 a b c u := fun u => by
      simp only [k, ipfeIdealBody, ipfeSimOracle_eq_keyOracle]
    have hk_congr : ∀ xs ys : List ℕ, xs.length = len n → ys.length = len n →
        (∀ i (_ : i < len n),
          (xs.getD i 0 : ZMod (F.order d)) = (ys.getD i 0 : ZMod (F.order d))) →
        k xs = k ys := by
      intro xs ys _ _ hxy
      have hmpk : ipfeRedMPK F d (len n) (F.encode d (a • F.generator d)) out₀.1.1 out₀.1.2 xs =
          ipfeRedMPK F d (len n) (F.encode d (a • F.generator d)) out₀.1.1 out₀.1.2 ys := by
        unfold ipfeRedMPK
        refine List.map_congr_left fun i hi => ?_
        have hlt : i < len n := List.mem_range.mp hi
        simp only [F.smul_encode, hxy i hlt]
      have hct : ipfeRedCT F d (len n) (F.encode d (b • F.generator d))
            (F.encode d (c • F.generator d)) out₀.1.1 out₀.1.2 xs bit =
          ipfeRedCT F d (len n) (F.encode d (b • F.generator d))
            (F.encode d (c • F.generator d)) out₀.1.1 out₀.1.2 ys bit := by
        unfold ipfeRedCT
        refine List.map_congr_left fun i hi => ?_
        have hlt : i < len n := List.mem_range.mp hi
        simp only [F.smul_encode, hxy i hlt]
      have horacle : ipfeSimOracle (F.order d) (len n) xs out₀.1.1 out₀.1.2 =
          ipfeSimOracle (F.order d) (len n) ys out₀.1.1 out₀.1.2 := by
        funext req adm
        simp only [ipfeSimOracle]
        have hdot : natDotMod (len n) (F.order d) (decodeNatList req.2) xs =
            natDotMod (len n) (F.order d) (decodeNatList req.2) ys := by
          rw [natDotMod_eq_innerProduct_val, natDotMod_eq_innerProduct_val]
          congr 2
          funext i
          exact hxy i.1 i.isLt
        rw [hdot]
      simp only [k, hmpk, hct, horacle]
    simp_rw [← hk_eq]
    exact advantage_replicate_sampleExp_le F n d (len n) k hk_congr
  · simp [ProbComp.eval_pure]

/-- **Quantitative security bound for Theorem 1** (`main.tex:626`): the selective IND-IPFE-CPA
advantage of any adversary `A` is bounded by the sum of the DDH advantages of
`ipfeToDDHDistinguisher F len A false` and `ipfeToDDHDistinguisher F len A true` plus
`4 * len n / 2 ^ n`. -/
theorem advantage_sINDIPFEGame_le (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (len : ℕ → ℕ) (A : SelectiveIPFEAdversary F) (n : ℕ) :
    Game.advantage (sINDIPFEGame F setup len A false n)
        (sINDIPFEGame F setup len A true n) ≤
      Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A false) n)
        (F.ddhRandomGame setup (ipfeToDDHDistinguisher F len A false) n) +
      Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A true) n)
        (F.ddhRandomGame setup (ipfeToDDHDistinguisher F len A true) n) +
      (4 * (len n : ℝ≥0)) / 2 ^ n := by
  let idealReal (bit : Bool) : Game :=
    (setup n).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (ProbComp.eval (A.commit n d)).bind fun out₀ =>
            if out₀.1.1.length = len n ∧ out₀.1.2.length = len n then
              (PMF.uniformOfFintype (Fin (len n) → ZMod (F.order d))).bind fun u =>
                ipfeIdealBody F len A bit n d out₀.1.1 out₀.1.2 out₀.2 a b (a * b) u
            else PMF.pure false
  let idealRand (bit : Bool) : Game :=
    (setup n).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
            (ProbComp.eval (A.commit n d)).bind fun out₀ =>
              if out₀.1.1.length = len n ∧ out₀.1.2.length = len n then
                (PMF.uniformOfFintype (Fin (len n) → ZMod (F.order d))).bind fun u =>
                  ipfeIdealBody F len A bit n d out₀.1.1 out₀.1.2 out₀.2 a b c u
              else PMF.pure false
  have hreal (bit : Bool) :
      Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A bit) n)
        (idealReal bit) ≤ (len n : ℝ≥0) / 2 ^ n := by
    simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup, eval_ddhRealExperiment]
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun a => ?_
    refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun b => ?_
    exact advantage_body_sampleExp_le F len A bit n d a b (a * b)
  have hrand (bit : Bool) :
      Game.advantage (F.ddhRandomGame setup (ipfeToDDHDistinguisher F len A bit) n)
        (idealRand bit) ≤ (len n : ℝ≥0) / 2 ^ n := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup, eval_ddhRandomExperiment]
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun a => ?_
    refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun b => ?_
    refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun c => ?_
    exact advantage_body_sampleExp_le F len A bit n d a b c
  have h0 : sINDIPFEGame F setup len A false n = idealReal false :=
    (idealRealGame_eq_sINDIPFEGame F setup len A false n).symm
  have h1 : sINDIPFEGame F setup len A true n = idealReal true :=
    (idealRealGame_eq_sINDIPFEGame F setup len A true n).symm
  have hmid : idealRand false = idealRand true := idealRandomGame_false_eq_true F setup len A n
  rw [h0, h1]
  have hleft : Game.advantage (idealReal false) (idealRand false) ≤
      Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A false) n)
        (F.ddhRandomGame setup (ipfeToDDHDistinguisher F len A false) n) +
      2 * ((len n : ℝ≥0) / 2 ^ n) := by
    have t1 := Game.advantage_triangle (idealReal false)
      (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A false) n) (idealRand false)
    have t2 := Game.advantage_triangle
      (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A false) n)
      (F.ddhRandomGame setup (ipfeToDDHDistinguisher F len A false) n) (idealRand false)
    have hr := hreal false
    rw [Game.advantage_comm] at hr
    have hra := hrand false
    calc Game.advantage (idealReal false) (idealRand false)
        ≤ Game.advantage (idealReal false)
            (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A false) n) +
          Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A false) n)
            (idealRand false) := t1
      _ ≤ (len n : ℝ≥0) / 2 ^ n +
          (Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A false) n)
            (F.ddhRandomGame setup (ipfeToDDHDistinguisher F len A false) n) +
            (len n : ℝ≥0) / 2 ^ n) := add_le_add hr (t2.trans (add_le_add le_rfl hra))
      _ = _ := by ring
  have hright : Game.advantage (idealRand true) (idealReal true) ≤
      Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A true) n)
        (F.ddhRandomGame setup (ipfeToDDHDistinguisher F len A true) n) +
      2 * ((len n : ℝ≥0) / 2 ^ n) := by
    rw [Game.advantage_comm]
    have t1 := Game.advantage_triangle (idealReal true)
      (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A true) n) (idealRand true)
    have t2 := Game.advantage_triangle
      (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A true) n)
      (F.ddhRandomGame setup (ipfeToDDHDistinguisher F len A true) n) (idealRand true)
    have hr := hreal true
    rw [Game.advantage_comm] at hr
    have hra := hrand true
    calc Game.advantage (idealReal true) (idealRand true)
        ≤ Game.advantage (idealReal true)
            (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A true) n) +
          Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A true) n)
            (idealRand true) := t1
      _ ≤ (len n : ℝ≥0) / 2 ^ n +
          (Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A true) n)
            (F.ddhRandomGame setup (ipfeToDDHDistinguisher F len A true) n) +
            (len n : ℝ≥0) / 2 ^ n) := add_le_add hr (t2.trans (add_le_add le_rfl hra))
      _ = _ := by ring
  calc Game.advantage (idealReal false) (idealReal true)
      ≤ Game.advantage (idealReal false) (idealRand false) +
        Game.advantage (idealRand false) (idealReal true) :=
        Game.advantage_triangle _ _ _
    _ = Game.advantage (idealReal false) (idealRand false) +
        Game.advantage (idealRand true) (idealReal true) := by rw [hmid]
    _ ≤ (Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A false) n)
          (F.ddhRandomGame setup (ipfeToDDHDistinguisher F len A false) n) +
        2 * ((len n : ℝ≥0) / 2 ^ n)) +
        (Game.advantage (F.ddhRealGame setup (ipfeToDDHDistinguisher F len A true) n)
          (F.ddhRandomGame setup (ipfeToDDHDistinguisher F len A true) n) +
        2 * ((len n : ℝ≥0) / 2 ^ n)) := add_le_add hleft hright
    _ = _ := by ring

/-- **Theorem 1** (`main.tex:626`; Abdalla–Bourse–De Caro–Pointcheval, PKC 2015):
under the Decisional Diffie–Hellman assumption `F.DDH setup`, the Section 2.1 IPFE scheme is
selectively secure against chosen-plaintext attacks (`SelectiveINDIPFECPA F setup len`) for any
polynomially bounded unary vector-length schedule `len`. -/
theorem theorem_1_ipfe_selective_ind_cpa {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {len : ℕ → ℕ} (hDDH : F.DDH setup)
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    SelectiveINDIPFECPA F setup len := by
  intro A hA
  have hfalse := hDDH _ (isPPT_ipfeToDDHDistinguisher hlen hA false)
  have htrue := hDDH _ (isPPT_ipfeToDDHDistinguisher hlen hA true)
  negligible using advantage_sINDIPFEGame_le F setup len A

/-- **Non-vacuity witness for Theorem 1**: the nontrivial vector-length schedule `len n = n + 2` is
computable in unary polynomial time, and for every `F : PrimeOrderGroupFamily` there exists a
non-degenerate PPT `SelectiveIPFEAdversary F` committing to distinct challenge vectors
`([0, 0], [1, 0])` and issuing an admissible key-derivation query `y = [0, 1]`. -/
theorem selectiveIPFE_nonvacuous (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun n : ℕ => n + 2) encUnary encUnary ∧
    ∃ A : SelectiveIPFEAdversary F, A.IsPPT ∧
      A.commit 0 = fun _ => pure (([0, 0], [1, 0]), []) := by
  refine ⟨ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 2),
    ?_⟩
  let adv : SelectiveIPFEAdversary F :=
    { commit := fun _ _ => pure (([0, 0], [1, 0]), [])
      preQuery := fun _ _ _ _ =>
        List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encList encNat [0, 1])
      guess := fun _ _ _ ct => pure (ct.1.isEmpty) }
  refine ⟨adv, ⟨?_, ?_, ?_⟩, rfl⟩
  · exact (ComputableInPolyTime.const (([0, 0], [1, 0]), [])).isPPTOn
  · exact IsOraclePPTOn.query_take ()
      (ComputableInPolyTime.const (encList encNat [0, 1]))
      (ComputableInPolyTime.const 1)
  · have hct₀ : ComputableInPolyTime
        (fun p : ℕ × F.Desc × List Bool × (List Bool × List (List Bool)) => p.2.2.2.1)
        (encPair encUnary (encPair F.encDesc (encPair encBits (encPair encBits (encList encBits)))))
        encBits :=
      (ComputableInPolyTime.fst encBits (encList encBits)).comp
        ((ComputableInPolyTime.snd encBits (encPair encBits (encList encBits))).comp
          ((ComputableInPolyTime.snd F.encDesc
              (encPair encBits (encPair encBits (encList encBits)))).comp
            (ComputableInPolyTime.snd encUnary
              (encPair F.encDesc (encPair encBits (encPair encBits (encList encBits)))))))
    exact (ComputableInPolyTime.bitsIsEmpty.comp hct₀).isPPTOn.isOraclePPTOn

end Papers.arxiv_2204_05136
