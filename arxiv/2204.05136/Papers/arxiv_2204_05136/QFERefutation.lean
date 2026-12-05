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

public import Papers.arxiv_2204_05136.QFE
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Section 5.4, Theorem 2: Unconditional Refutation of IND-QFE-CPA for the Section 2.2 QFE Scheme

Theorem 2 (`main.tex`, line 627) claims:

> *Under the matrix decisional diffie hellman (MDDH) assumption, QFE scheme given in section 2.2
> is adaptively secure against chosen-plaintext attacks (IND-QFE-CPA).*

This module proves unconditionally (under standard Lean axioms, for **every** `PairingGroupFamily`,
**every** setup distribution `setup`, **every** dimension `n ≥ 2`, **every** `B_x, B_f ≥ 1`, and
**every** `B_y : ℕ`) that the Section 2.2 QFE scheme (`main.tex:384-403`) is **not** selectively
(and hence **not** adaptively) IND-QFE-CPA secure, regardless of whether MDDH holds.

## Attack overview

Given `n ≥ 2`, `B_x ≥ 1`, `B_f ≥ 1`, and any `B_y : ℕ`, the uniform strict PPT adversary
`qfeKeyPairingAttack`:
1. Chooses challenge plaintexts `m₀ = (0, 0)` and `m₁ = (e₀, 0)` in `[-B_x, B_x]^n × [-B_y, B_y]^n`.
2. Makes two admissible key queries in `ℱ_{n, B_x, B_y, B_f}`:
   - `f₁(x, y) = x₁ y₀` (`sk₁ = (s₁ t₀) • g₂`), with `f₁(m₀) = 0 = f₁(m₁)`.
   - `f₂(x, y) = x₀ y₀` (`sk₂ = (s₀ t₀) • g₂`), with `f₂(m₀) = 0 = f₂(m₁)`.
3. Pairs the left ciphertext components `A_i = (g₁^{a_{i,0}}, g₁^{a_{i,1}})` against `(sk₁, sk₂)`:
   for each coordinate `r ∈ {0, 1}`, writing `M = (W⁻¹)ᵀ`,
   - `e(A_{0,r}, sk₁) = ((M_{r,0} x₀ + M_{r,1} γ s₀) s₁ t₀) • g_T`
   - `e(A_{1,r}, sk₂) = ((M_{r,0} x₁ + M_{r,1} γ s₁) s₀ t₀) • g_T`
   so the masking term `M_{r,1} γ s₀ s₁ t₀` cancels identically, yielding
   `e(A_{0,r}, sk₁) - e(A_{1,r}, sk₂) = (M_{r,0} (x₀ s₁ - x₁ s₀) t₀) • g_T`.
4. Outputs `decide (e(A_{0,0}, sk₁) ≠ e(A_{1,0}, sk₂) ∨ e(A_{0,1}, sk₁) ≠ e(A_{1,1}, sk₂))`.

Since `W ∈ GL₂(ZMod q)` implies `(M_{0,0}, M_{1,0}) ≠ (0, 0)`:
- Under `m₀ = (0, 0)`, both equalities always hold, so the output is `false` with probability `1`.
- Under `m₁ = (e₀, 0)`, at least one inequality holds iff `s₁ ≠ 0 ∧ t₀ ≠ 0`, which occurs with
  probability `(1 - 1 / q)² ≥ 1 / 4` (independent of `γ` and `W`).

Hence the distinguishing advantage is at least `1 / 4` for every security parameter `k`, refuting
both `SelectiveINDQFECPA` and `AdaptiveINDQFECPA`.

## Main definitions

* `Papers.«arxiv-2204.05136».MDDHDistinguisher`, `Papers.«arxiv-2204.05136».MDDH`,
  `Papers.«arxiv-2204.05136».BilinearMDDH`: Matrix Decisional Diffie–Hellman assumption over
  `PrimeOrderGroupFamily` and `PairingGroupFamily`.
* `Papers.«arxiv-2204.05136».AdaptiveQFEAdversary`,
  `Papers.«arxiv-2204.05136».qfeAdaptiveGame`,
  `Papers.«arxiv-2204.05136».AdaptiveINDQFECPA`: adaptive IND-QFE-CPA game (`main.tex:627`).
* `Papers.«arxiv-2204.05136».SelectiveQFEAdversary`, `Papers.«arxiv-2204.05136».qfeSelectiveGame`,
  `Papers.«arxiv-2204.05136».SelectiveINDQFECPA`: selective IND-QFE-CPA security game.
* `Papers.«arxiv-2204.05136».qfeKeyPairingAttack`: explicit 2-query PPT distinguishing attack.
* `Papers.«arxiv-2204.05136».concretePairingGroupFamily11`: concrete prime-order `11` pairing
  group family witnessing joint non-vacuity of QFE correctness and the refutation.

## Main results

* `Papers.«arxiv-2204.05136».isPPT_qfeKeyPairingAttack`: uniform strict PPT proof for the attack.
* `Papers.«arxiv-2204.05136».qfeSelectiveGame_keyPairingAttack_false`: zero false-positive rate.
* `Papers.«arxiv-2204.05136».qfeSelectiveGame_keyPairingAttack_true_prob`: exact detection
  probability `E_d[(1 - 1 / q(d))²] ≥ 1 / 4`.
* `Papers.«arxiv-2204.05136».qfe_not_selective_ind_qfe_cpa`: unconditional refutation of selective
  IND-QFE-CPA for the Section 2.2 QFE scheme.
* `Papers.«arxiv-2204.05136».qfe_not_adaptive_ind_qfe_cpa`: unconditional refutation of adaptive
  IND-QFE-CPA (`main.tex:627`, Theorem 2).
* `Papers.«arxiv-2204.05136».theorem_2_implies_not_mddh`: direct implication showing the literal
  implication of Theorem 2 would contradict `BilinearMDDH`.
* `Papers.«arxiv-2204.05136».concretePairingGroupFamily11_qfe_correct_and_broken`: non-vacuity
  witness on `ZMod 11` (`n = 2`, `B_x = B_y = B_f = 1`) with exact advantage `100 / 121`.

## References

* P. Panzade and D. Takabi, *SoK: Privacy Preserving Machine Learning using Functional Encryption:
  Opportunities and Challenges*, arXiv:2204.05136, Sections 2.2 & 5.4 (`main.tex:374-439, 627`).
* A. Escala, G. Herold, E. Kiltz, C. Ràfols, and J. Villar, *An Algebraic Framework for
  Diffie–Hellman Assumptions*, CRYPTO 2013 (MDDH assumption).
-/

public section

namespace Papers.arxiv_2204_05136

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Canonical Matrix Decisional Diffie–Hellman (MDDH) assumption -/

/-- A distinguisher for the `k`-MDDH problem over `F : PrimeOrderGroupFamily`: given security
parameter `secParam`, group parameters `d`, encoded `(k + 1) × k` matrix `[[A]]`, and encoded
challenge vector `[[t]]`, outputs a Boolean guess. -/
@[expose] def MDDHDistinguisher (F : PrimeOrderGroupFamily) : Type :=
  ℕ → F.Desc → List (List (List Bool)) → List (List Bool) → ProbComp Bool

/-- Uniform strict PPT admissibility for an `MDDHDistinguisher`. -/
@[expose] def MDDHDistinguisher.IsPPT {F : PrimeOrderGroupFamily} (D : MDDHDistinguisher F) :
    Prop :=
  IsPPTOn
    (encPair encUnary (encPair F.encDesc
      (encPair (encList (encList encBits)) (encList encBits))))
    encBool
    (fun p => D p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- Real `k`-MDDH experiment: sample `d ← setup n`, `A ← matDist d`, uniform `w ∈ (ZMod q)^k`,
and give `([[A]], [[A w]])` to `dist`. -/
@[expose] noncomputable def mddhRealGame (F : PrimeOrderGroupFamily) (k : ℕ)
    (matDist : ∀ d : F.Desc, PMF (Matrix (Fin (k + 1)) (Fin k) (ZMod (F.order d))))
    (setup : ℕ → PMF F.Desc) (dist : MDDHDistinguisher F) (n : ℕ) : Game := do
  let d ← setup n
  let A ← matDist d
  let w ← PMF.uniformOfFintype (Fin k → ZMod (F.order d))
  let aWords := List.ofFn fun i : Fin (k + 1) =>
    List.ofFn fun j : Fin k => F.encode d (A i j • F.generator d)
  let tWords := List.ofFn fun i : Fin (k + 1) =>
    F.encode d ((A.mulVec w i) • F.generator d)
  ProbComp.eval (dist n d aWords tWords)

/-- Random `k`-MDDH experiment: sample `d ← setup n`, `A ← matDist d`, uniform
`u ∈ (ZMod q)^{k + 1}`, and give `([[A]], [[u]])` to `dist`. -/
@[expose] noncomputable def mddhRandomGame (F : PrimeOrderGroupFamily) (k : ℕ)
    (matDist : ∀ d : F.Desc, PMF (Matrix (Fin (k + 1)) (Fin k) (ZMod (F.order d))))
    (setup : ℕ → PMF F.Desc) (dist : MDDHDistinguisher F) (n : ℕ) : Game := do
  let d ← setup n
  let A ← matDist d
  let u ← PMF.uniformOfFintype (Fin (k + 1) → ZMod (F.order d))
  let aWords := List.ofFn fun i : Fin (k + 1) =>
    List.ofFn fun j : Fin k => F.encode d (A i j • F.generator d)
  let tWords := List.ofFn fun i : Fin (k + 1) =>
    F.encode d (u i • F.generator d)
  ProbComp.eval (dist n d aWords tWords)

/-- **Matrix Decisional Diffie–Hellman (`MDDH`) assumption** in a prime-order group family `F`
for matrix distribution `matDist` (Escala–Herold–Kiltz–Ràfols–Villar, CRYPTO 2013). -/
@[expose] def MDDH (F : PrimeOrderGroupFamily) (k : ℕ)
    (matDist : ∀ d : F.Desc, PMF (Matrix (Fin (k + 1)) (Fin k) (ZMod (F.order d))))
    (setup : ℕ → PMF F.Desc) : Prop :=
  Game.Indistinguishable
    (fun dist n => mddhRealGame F k matDist setup dist n)
    (fun dist n => mddhRandomGame F k matDist setup dist n)
    MDDHDistinguisher.IsPPT

/-- **Bilinear Matrix Decisional Diffie–Hellman assumption** over a `PairingGroupFamily` `P`:
`MDDH` holds in both source groups `G₁ = P.G₀` and `G₂ = P.G₁` (`main.tex:627`). -/
@[expose] def BilinearMDDH (P : PairingGroupFamily) (k₁ k₂ : ℕ)
    (D₁ : ∀ d : P.G₀.Desc, PMF (Matrix (Fin (k₁ + 1)) (Fin k₁) (ZMod (P.G₀.order d))))
    (D₂ : ∀ d : P.G₀.Desc, PMF (Matrix (Fin (k₂ + 1)) (Fin k₂) (ZMod (P.G₀.order d))))
    (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  MDDH P.G₀ k₁ D₁ setup ∧ MDDH P.G₁.toFamily k₂ D₂ setup

/-! ### Word encodings and IND-QFE-CPA security games (`main.tex:379-403, 627`) -/

/-- Total polynomial-time decoder for integer matrices encoded with
`encList (encList encIntBin)`. -/
@[expose] def decodeIntMatrix (w : List Bool) : List (List ℤ) :=
  (Decoder.list (Decoder.list Decoder.intBin)).decode w

/-- Round-trip identity for `decodeIntMatrix`. -/
theorem decodeIntMatrix_enc (M : List (List ℤ)) :
    decodeIntMatrix (encList (encList encIntBin) M) = M :=
  (Decoder.list (Decoder.list Decoder.intBin)).decode_enc M

/-- Convert a list of lists of integers into an `n × n` coefficient matrix (zero-padded). -/
@[expose] def listToMatrix (n : ℕ) (M : List (List ℤ)) : Fin n → Fin n → ℤ :=
  fun i j => (M.getD i.1 []).getD j.1 0

/-- Convert a list of integers into a vector in `ℤ^n` (zero-padded). -/
@[expose] def listToIntVec (n : ℕ) (xs : List ℤ) : Fin n → ℤ :=
  fun i => xs.getD i.1 0

/-- Validity check for an integer matrix `M` representing a function in `ℱ_{n, B_x, B_y, B_f}`:
exact dimensions `n × n` and all entries in `[-B_f, B_f]`. -/
@[expose] def qfeFuncValid (n B_f : ℕ) (M : List (List ℤ)) : Bool :=
  decide (M.length = n ∧ ∀ row ∈ M, row.length = n ∧ ∀ c ∈ row, |c| ≤ (B_f : ℤ))

/-- Validity check for a plaintext pair `(x, y)` in `[-B_x, B_x]^n × [-B_y, B_y]^n`. -/
@[expose] def qfeMsgValid (n B_x B_y : ℕ) (xy : List ℤ × List ℤ) : Bool :=
  decide (xy.1.length = n ∧ xy.2.length = n ∧
    (∀ a ∈ xy.1, |a| ≤ (B_x : ℤ)) ∧ (∀ b ∈ xy.2, |b| ≤ (B_y : ℤ)))

/-- Encoded word representation of Section 2.2 QFE master public key `mpk = (g₁^s, g₂^t)`. -/
@[expose] def qfeEncodeMPK (P : PairingGroupFamily) (d : P.G₀.Desc) {n : ℕ}
    (s t : Fin n → ZMod (P.G₀.order d)) : List (List Bool) × List (List Bool) :=
  (List.ofFn fun i : Fin n => P.G₀.encode d (s i • P.G₀.generator d),
   List.ofFn fun j : Fin n => P.G₁.encode d (t j • P.G₁.generator d))

/-- Encoded word representation of a Section 2.2 QFE ciphertext
`Ct = (g₁^γ, {(g₁^{a_{i,0}}, g₁^{a_{i,1}})}_{i < n}, {(g₂^{b_{i,0}}, g₂^{b_{i,1}})}_{i < n})`. -/
@[expose] def qfeEncodeCT (P : PairingGroupFamily) (d : P.G₀.Desc) {n : ℕ}
    (ct : QFECiphertext (P.G₀.Carrier d) (P.G₁.Carrier d) n) :
    List Bool × List (List Bool × List Bool) × List (List Bool × List Bool) :=
  (P.G₀.encode d ct.c0,
   List.ofFn fun i : Fin n => (P.G₀.encode d (ct.left i 0), P.G₀.encode d (ct.left i 1)),
   List.ofFn fun i : Fin n => (P.G₁.encode d (ct.right i 0), P.G₁.encode d (ct.right i 1)))

/-- Stateful key-derivation oracle for Section 2.2 QFE (`main.tex:398-399`): on a valid matrix query
`M ∈ [-B_f, B_f]^{n × n}`, returns `P.G₁.encode d (f(s, t) • g₂)` and logs `f`; on an invalid
query, returns `[]` and marks the validity bit `false`. -/
@[expose] def qfeKeyOracle (P : PairingGroupFamily) (d : P.G₀.Desc) (n B_f : ℕ)
    (s t : Fin n → ZMod (P.G₀.order d)) (req : Unit × List Bool) :
    StateT (List (Fin n → Fin n → ℤ) × Bool) ProbComp (List Bool) :=
  fun st =>
    let M := decodeIntMatrix req.2
    if qfeFuncValid n B_f M then
      let f := listToMatrix n M
      let sk := qfeEvalZMod (fun i j => (f i j : ZMod (P.G₀.order d))) s t • P.G₁.generator d
      pure (P.G₁.encode d sk, (f :: st.1, st.2))
    else
      pure ([], (st.1, false))

/-- Plaintext-pair encoding `encPair (encList encIntBin) (encList encIntBin)`. -/
@[expose] def encQFEMsg : (List ℤ × List ℤ) ↪ List Bool :=
  encPair (encList encIntBin) (encList encIntBin)

/-- Master-public-key encoding `encPair (encList encBits) (encList encBits)`. -/
@[expose] def encQFEMPK : (List (List Bool) × List (List Bool)) ↪ List Bool :=
  encPair (encList encBits) (encList encBits)

/-- Ciphertext encoding matching `qfeEncodeCT`. -/
@[expose] def encQFECT :
    (List Bool × List (List Bool × List Bool) × List (List Bool × List Bool)) ↪ List Bool :=
  encPair encBits (encPair (encList (encPair encBits encBits)) (encList (encPair encBits encBits)))

/-- An **adaptive IND-QFE-CPA adversary** against the Section 2.2 QFE scheme (`main.tex:627`):
1. `challenge` receives `(1^k, d, mpk)`, makes adaptive key queries, and outputs two challenge
   plaintexts `(m₀, m₁)` together with saved state `st₁`.
2. `guess` receives `(1^k, d, st₁, ct)`, makes further adaptive key queries, and outputs a Boolean
   guess. -/
structure AdaptiveQFEAdversary (P : PairingGroupFamily) where
  /-- Pre-challenge stage with oracle access: output `((m₀, m₁), st₁)`. -/
  challenge : ℕ → P.G₀.Desc → (List (List Bool) × List (List Bool)) →
    WordOracleComp Unit (((List ℤ × List ℤ) × (List ℤ × List ℤ)) × List Bool)
  /-- Post-challenge stage with oracle access: output guess `b'`. -/
  guess : ℕ → P.G₀.Desc → List Bool →
    (List Bool × List (List Bool × List Bool) × List (List Bool × List Bool)) →
    WordOracleComp Unit Bool

/-- Uniform strict oracle PPT admissibility for an `AdaptiveQFEAdversary`. -/
structure AdaptiveQFEAdversary.IsPPT {P : PairingGroupFamily}
    (A : AdaptiveQFEAdversary P) : Prop where
  /-- Pre-challenge stage is uniform strict oracle PPT. -/
  challenge : IsOraclePPTOn (Operation := Unit)
    (encPair encUnary (encPair P.G₀.encDesc encQFEMPK))
    (encPair (encPair encQFEMsg encQFEMsg) encBits)
    (fun p => A.challenge p.1 p.2.1 p.2.2)
  /-- Post-challenge stage is uniform strict oracle PPT. -/
  guess : IsOraclePPTOn (Operation := Unit)
    (encPair encUnary (encPair P.G₀.encDesc (encPair encBits encQFECT)))
    encBool
    (fun p => A.guess p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- Experiment `bit` of the **adaptive IND-QFE-CPA security game** for the Section 2.2 QFE scheme
(`main.tex:384-403, 627`): all queried functions `f` must lie in `ℱ_{n, B_x, B_y, B_f}` and satisfy
`f(m₀) = f(m₁)` (otherwise the experiment outputs `false`). -/
@[expose] noncomputable def qfeAdaptiveGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (n B_x B_y B_f : ℕ)
    (A : AdaptiveQFEAdversary P) (bit : Bool) (k : ℕ) : Game := do
  let d ← setup k
  let s ← PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))
  let t ← PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))
  let mpkWords := qfeEncodeMPK P d s t
  let out₁ ← ProbComp.eval ((OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (qfeKeyOracle P d n B_f s t))
    (A.challenge k d mpkWords)).run ([], true))
  let m₀ := out₁.1.1.1
  let m₁ := out₁.1.1.2
  let st₁ := out₁.1.2
  if qfeMsgValid n B_x B_y m₀ && qfeMsgValid n B_x B_y m₁ then
    let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
    let W ← PMF.uniformOfFintype (Matrix.GeneralLinearGroup (Fin 2) (ZMod (P.G₀.order d)))
    let m := if bit then m₁ else m₀
    let xVec : Fin n → ZMod (P.G₀.order d) := fun i => (listToIntVec n m.1 i : ZMod (P.G₀.order d))
    let yVec : Fin n → ZMod (P.G₀.order d) := fun i => (listToIntVec n m.2 i : ZMod (P.G₀.order d))
    let mpk : QFEMPK (P.G₀.Carrier d) (P.G₁.Carrier d) n :=
      ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
    let ct := qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d) mpk xVec yVec γ W
    let ctWords := qfeEncodeCT P d ct
    let out₂ ← ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (qfeKeyOracle P d n B_f s t))
      (A.guess k d st₁ ctWords)).run out₁.2)
    let adm := out₂.2.2 && out₂.2.1.all (fun f =>
      decide (qfeEvalInt f (listToIntVec n m₀.1) (listToIntVec n m₀.2) =
        qfeEvalInt f (listToIntVec n m₁.1) (listToIntVec n m₁.2)))
    return out₂.1 && adm
  else
    return false

/-- **Adaptive IND-QFE-CPA security** of the Section 2.2 QFE scheme (`main.tex:627`). -/
@[expose] def AdaptiveINDQFECPA (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (n B_x B_y B_f : ℕ) : Prop :=
  Game.Indistinguishable
    (fun A k => qfeAdaptiveGame P setup n B_x B_y B_f A false k)
    (fun A k => qfeAdaptiveGame P setup n B_x B_y B_f A true k)
    AdaptiveQFEAdversary.IsPPT

/-- A **selective IND-QFE-CPA adversary** against Section 2.2 QFE: commits to `(m₀, m₁)` given
`(1^k, d)` *before* seeing `mpk` or making key queries. -/
structure SelectiveQFEAdversary (P : PairingGroupFamily) where
  /-- Stage 1 (selective commitment before seeing `mpk`): output `((m₀, m₁), st₀)`. -/
  commit : ℕ → P.G₀.Desc → ProbComp (((List ℤ × List ℤ) × (List ℤ × List ℤ)) × List Bool)
  /-- Stage 2 (pre-challenge key queries): given `(k, d, st₀, mpk)`, output `st₁`. -/
  preQuery : ℕ → P.G₀.Desc → List Bool → (List (List Bool) × List (List Bool)) →
    WordOracleComp Unit (List Bool)
  /-- Stage 3 (post-challenge key queries and guess): given `(k, d, st₁, ct)`, guess `b'`. -/
  guess : ℕ → P.G₀.Desc → List Bool →
    (List Bool × List (List Bool × List Bool) × List (List Bool × List Bool)) →
    WordOracleComp Unit Bool

/-- Uniform strict PPT admissibility for a `SelectiveQFEAdversary`. -/
structure SelectiveQFEAdversary.IsPPT {P : PairingGroupFamily}
    (A : SelectiveQFEAdversary P) : Prop where
  /-- Stage 1 is uniform strict PPT. -/
  commit : IsPPTOn (encPair encUnary P.G₀.encDesc)
    (encPair (encPair encQFEMsg encQFEMsg) encBits)
    (fun p => A.commit p.1 p.2)
  /-- Stage 2 is uniform strict oracle PPT. -/
  preQuery : IsOraclePPTOn (Operation := Unit)
    (encPair encUnary (encPair P.G₀.encDesc (encPair encBits encQFEMPK)))
    encBits
    (fun p => A.preQuery p.1 p.2.1 p.2.2.1 p.2.2.2)
  /-- Stage 3 is uniform strict oracle PPT. -/
  guess : IsOraclePPTOn (Operation := Unit)
    (encPair encUnary (encPair P.G₀.encDesc (encPair encBits encQFECT)))
    encBool
    (fun p => A.guess p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- Lift a `SelectiveQFEAdversary` to an `AdaptiveQFEAdversary` by sampling the selective commitment
and then executing `preQuery`. -/
@[expose] def SelectiveQFEAdversary.toAdaptive {P : PairingGroupFamily}
    (A : SelectiveQFEAdversary P) : AdaptiveQFEAdversary P where
  challenge k d mpk := do
    let out₀ ← ProbOracleComp.sample (A.commit k d)
    (fun st₁ => (out₀.1, st₁)) <$> A.preQuery k d out₀.2 mpk
  guess := A.guess

/-- Selective IND-QFE-CPA experiment defined via `SelectiveQFEAdversary.toAdaptive`. -/
@[expose] noncomputable def qfeSelectiveGame (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (n B_x B_y B_f : ℕ)
    (A : SelectiveQFEAdversary P) (bit : Bool) (k : ℕ) : Game :=
  qfeAdaptiveGame P setup n B_x B_y B_f A.toAdaptive bit k

/-- **Selective IND-QFE-CPA security** of the Section 2.2 QFE scheme. -/
@[expose] def SelectiveINDQFECPA (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (n B_x B_y B_f : ℕ) : Prop :=
  Game.Indistinguishable
    (fun A k => qfeSelectiveGame P setup n B_x B_y B_f A false k)
    (fun A k => qfeSelectiveGame P setup n B_x B_y B_f A true k)
    SelectiveQFEAdversary.IsPPT

/-- Lifting a PPT selective QFE adversary yields a PPT adaptive QFE adversary. -/
theorem SelectiveQFEAdversary.isPPT_toAdaptive {P : PairingGroupFamily}
    {A : SelectiveQFEAdversary P} (hA : A.IsPPT) : A.toAdaptive.IsPPT where
  challenge := by
    let encIn := encPair encUnary (encPair P.G₀.encDesc encQFEMPK)
    let encOut₀ := encPair (encPair encQFEMsg encQFEMsg) encBits
    have h1 : IsOraclePPTOn (Operation := Unit) encIn encOut₀
        (fun p => ProbOracleComp.sample (A.commit p.1 p.2.1)) :=
      (hA.commit.preprocess
        ((ComputableInPolyTime.fst encUnary (encPair P.G₀.encDesc encQFEMPK)).prod
          ((ComputableInPolyTime.fst P.G₀.encDesc encQFEMPK).comp
            (ComputableInPolyTime.snd encUnary (encPair P.G₀.encDesc encQFEMPK))))).isOraclePPTOn
    refine h1.bind_with ?_
    let encP := encPair encIn encOut₀
    have hp1 := ComputableInPolyTime.fst encIn encOut₀
    have hp2 := ComputableInPolyTime.snd encIn encOut₀
    have hk := (ComputableInPolyTime.fst encUnary (encPair P.G₀.encDesc encQFEMPK)).comp hp1
    have hdm := (ComputableInPolyTime.snd encUnary (encPair P.G₀.encDesc encQFEMPK)).comp hp1
    have hd := (ComputableInPolyTime.fst P.G₀.encDesc encQFEMPK).comp hdm
    have hmpk := (ComputableInPolyTime.snd P.G₀.encDesc encQFEMPK).comp hdm
    have hm := (ComputableInPolyTime.fst (encPair encQFEMsg encQFEMsg) encBits).comp hp2
    have hst₀ := (ComputableInPolyTime.snd (encPair encQFEMsg encQFEMsg) encBits).comp hp2
    have hpre : IsOraclePPTOn (Operation := Unit) encP encBits
        (fun p => A.preQuery p.1.1 p.1.2.1 p.2.2 p.1.2.2) :=
      hA.preQuery.preprocess (hk.prod (hd.prod (hst₀.prod hmpk)))
    have hret : IsOraclePPTOn (Operation := Unit) encP encOut₀
        (fun p => (fun st₁ => (p.2.1, st₁)) <$> A.preQuery p.1.1 p.1.2.1 p.2.2 p.1.2.2) :=
      hpre.pair' hm
    exact hret
  guess := hA.guess

/-- Adaptive IND-QFE-CPA implies selective IND-QFE-CPA. -/
theorem AdaptiveINDQFECPA.selective {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {n B_x B_y B_f : ℕ} (h : AdaptiveINDQFECPA P setup n B_x B_y B_f) :
    SelectiveINDQFECPA P setup n B_x B_y B_f :=
  fun A hA => h A.toAdaptive (SelectiveQFEAdversary.isPPT_toAdaptive hA)

/-! ### Explicit 2-query PPT key-pairing attack (`qfeKeyPairingAttack`) -/

/-- Elementary `n × n` matrix with `1` at entry `(i₀, j₀)` and `0` elsewhere. -/
@[expose] def qfeUnitMatrix (n i₀ j₀ : ℕ) : List (List ℤ) :=
  List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => if i.1 = i₀ ∧ j.1 = j₀ then 1 else 0

/-- First challenge plaintext `m₀ = (0, 0) ∈ ℤ^n × ℤ^n`. -/
@[expose] def qfeAttackMsg0 (n : ℕ) : List ℤ × List ℤ :=
  (List.replicate n 0, List.replicate n 0)

/-- Second challenge plaintext `m₁ = (e₀, 0) ∈ ℤ^n × ℤ^n`. -/
@[expose] def qfeAttackMsg1 (n : ℕ) : List ℤ × List ℤ :=
  (1 :: List.replicate (n - 1) 0, List.replicate n 0)

/-- Pairing comparison predicate computed by the key-pairing attack on encoded ciphertext pairs
`A₀ = (A_{0,0}, A_{0,1})`, `A₁ = (A_{1,0}, A_{1,1})` and functional secret keys `(sk₁, sk₂)`:
returns `true` iff `e(A_{0,0}, sk₁) ≠ e(A_{1,0}, sk₂)` or `e(A_{0,1}, sk₁) ≠ e(A_{1,1}, sk₂)`. -/
@[expose] def qfeKeyPairingDecision (P : PairingGroupFamily) (d : P.G₀.Desc)
    (ctLeft : List (List Bool × List Bool)) (sk₁ sk₂ : List Bool) : Bool :=
  let a0 := ctLeft.getD 0 ([], [])
  let a1 := ctLeft.getD 1 ([], [])
  let p₁ := P.pairEncoded (d, a0.1, sk₁)
  let q₁ := P.pairEncoded (d, a1.1, sk₂)
  let p₂ := P.pairEncoded (d, a0.2, sk₁)
  let q₂ := P.pairEncoded (d, a1.2, sk₂)
  (p₁ != q₁) || (p₂ != q₂)

/-- **Two-query selective key-pairing attack against Section 2.2 QFE** (`main.tex:384-403, 627`),
parameterized by an encoding-length bound `(c, k)` with
`(P.G₁.encode d x).length ≤ c * ((P.G₀.encDesc d).length + 1) ^ k`. -/
@[expose] def qfeKeyPairingAttack (P : PairingGroupFamily) (n c k : ℕ) :
    SelectiveQFEAdversary P where
  commit _ _ := pure ((qfeAttackMsg0 n, qfeAttackMsg1 n), [])
  preQuery _ _ _ _ := pure []
  guess _ d _ ct := do
    let limit := c * ((P.G₀.encDesc d).length + 1) ^ k
    let sk₁ ← List.take limit <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), encList (encList encIntBin) (qfeUnitMatrix n 1 0))
    let sk₂ ← List.take limit <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), encList (encList encIntBin) (qfeUnitMatrix n 0 0))
    return qfeKeyPairingDecision P d ct.2.1 sk₁ sk₂

private theorem computableInPolyTime_qfeReplyLimit (P : PairingGroupFamily) (c k : ℕ) :
    ComputableInPolyTime (fun d : P.G₀.Desc => c * ((P.G₀.encDesc d).length + 1) ^ k)
      P.G₀.encDesc encUnary := by
  have hlen : ComputableInPolyTime (fun d : P.G₀.Desc => (P.G₀.encDesc d).length)
      P.G₀.encDesc encUnary :=
    ComputableInPolyTime.length_bits_comp
      (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := P.G₀.encDesc)))
  have hplus := ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 1)
  have hpow := (ComputableInPolyTime.unary_pow k).comp hplus
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c) hpow

/-- `qfeKeyPairingAttack` is uniform strict (oracle) PPT for every `PairingGroupFamily` `P` and
every `(n, c, k)`. -/
theorem isPPT_qfeKeyPairingAttack (P : PairingGroupFamily) (n c k : ℕ) :
    (qfeKeyPairingAttack P n c k).IsPPT where
  commit := (ComputableInPolyTime.const ((qfeAttackMsg0 n, qfeAttackMsg1 n), [])).isPPTOn
  preQuery := (ComputableInPolyTime.const []).isPPTOn.isOraclePPTOn
  guess := by
    let encIn := encPair encUnary (encPair P.G₀.encDesc (encPair encBits encQFECT))
    have hd : ComputableInPolyTime
        (fun p : ℕ × P.G₀.Desc × List Bool ×
            (List Bool × List (List Bool × List Bool) × List (List Bool × List Bool)) => p.2.1)
        encIn P.G₀.encDesc :=
      (ComputableInPolyTime.fst P.G₀.encDesc (encPair encBits encQFECT)).comp
        (ComputableInPolyTime.snd encUnary (encPair P.G₀.encDesc (encPair encBits encQFECT)))
    have hlim : ComputableInPolyTime
        (fun p : ℕ × P.G₀.Desc × List Bool ×
            (List Bool × List (List Bool × List Bool) × List (List Bool × List Bool)) =>
          c * ((P.G₀.encDesc p.2.1).length + 1) ^ k)
        encIn encUnary :=
      (computableInPolyTime_qfeReplyLimit P c k).comp hd
    have hq₁ : IsOraclePPTOn (Operation := Unit) encIn encBits
        (fun p => List.take (c * ((P.G₀.encDesc p.2.1).length + 1) ^ k) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encList (encList encIntBin) (qfeUnitMatrix n 1 0))) :=
      IsOraclePPTOn.query_take ()
        (ComputableInPolyTime.const (encList (encList encIntBin) (qfeUnitMatrix n 1 0))) hlim
    refine hq₁.bind_with ?_
    let enc₁ := encPair encIn encBits
    have hlim₁ := hlim.comp (ComputableInPolyTime.fst encIn encBits)
    have hq₂ : IsOraclePPTOn (Operation := Unit) enc₁ encBits
        (fun p => List.take (c * ((P.G₀.encDesc p.1.2.1).length + 1) ^ k) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encList (encList encIntBin) (qfeUnitMatrix n 0 0))) :=
      IsOraclePPTOn.query_take ()
        (ComputableInPolyTime.const (encList (encList encIntBin) (qfeUnitMatrix n 0 0))) hlim₁
    refine hq₂.map_with ?_
    let enc₂ := encPair enc₁ encBits
    have h1 := ComputableInPolyTime.fst enc₁ encBits
    have h0 := (ComputableInPolyTime.fst encIn encBits).comp h1
    have hd₂ := hd.comp h0
    have hsk₁ := (ComputableInPolyTime.snd encIn encBits).comp h1
    have hsk₂ := ComputableInPolyTime.snd enc₁ encBits
    have hct := (ComputableInPolyTime.snd encBits encQFECT).comp
      ((ComputableInPolyTime.snd P.G₀.encDesc (encPair encBits encQFECT)).comp
        ((ComputableInPolyTime.snd encUnary
          (encPair P.G₀.encDesc (encPair encBits encQFECT))).comp h0))
    have hctLeft := (ComputableInPolyTime.fst (encList (encPair encBits encBits))
        (encList (encPair encBits encBits))).comp
      ((ComputableInPolyTime.snd encBits
        (encPair (encList (encPair encBits encBits)) (encList (encPair encBits encBits)))).comp hct)
    have ha0 := ComputableInPolyTime.listGetDWithInput hctLeft (ComputableInPolyTime.const 0)
      ([], [])
    have ha1 := ComputableInPolyTime.listGetDWithInput hctLeft (ComputableInPolyTime.const 1)
      ([], [])
    have ha00 := (ComputableInPolyTime.fst encBits encBits).comp ha0
    have ha01 := (ComputableInPolyTime.snd encBits encBits).comp ha0
    have ha10 := (ComputableInPolyTime.fst encBits encBits).comp ha1
    have ha11 := (ComputableInPolyTime.snd encBits encBits).comp ha1
    have hp₁ := P.computableInPolyTime_pairEncoded.comp (hd₂.prod (ha00.prod hsk₁))
    have hq₁' := P.computableInPolyTime_pairEncoded.comp (hd₂.prod (ha10.prod hsk₂))
    have hp₂ := P.computableInPolyTime_pairEncoded.comp (hd₂.prod (ha01.prod hsk₁))
    have hq₂' := P.computableInPolyTime_pairEncoded.comp (hd₂.prod (ha11.prod hsk₂))
    have hne₁ := ComputableInPolyTime.bool_not.comp (hp₁.beq hq₁')
    have hne₂ := ComputableInPolyTime.bool_not.comp (hp₂.beq hq₂')
    exact (ComputableInPolyTime.bool_or.comp (hne₁.prod hne₂)).of_enc_eq fun _ => by
      simp [qfeKeyPairingDecision, bne]

/-! ### Algebraic cancellation and exact probability analysis -/

/-- Validity of `qfeUnitMatrix n i₀ j₀` for every `1 ≤ B_f`. -/
private theorem qfeFuncValid_unitMatrix {n B_f : ℕ} (hBf : 1 ≤ B_f) (i₀ j₀ : ℕ) :
    qfeFuncValid n B_f (qfeUnitMatrix n i₀ j₀) = true := by
  simp only [qfeFuncValid, decide_eq_true_eq, qfeUnitMatrix, List.length_ofFn, true_and]
  intro row hrow
  rw [List.mem_ofFn] at hrow
  obtain ⟨i, rfl⟩ := hrow
  refine ⟨by simp, fun c hc => ?_⟩
  rw [List.mem_ofFn] at hc
  obtain ⟨j, rfl⟩ := hc
  split_ifs
  · norm_num; omega
  · norm_num

/-- Validity of `qfeAttackMsg0 n` for every `B_x, B_y`. -/
private theorem qfeMsgValid_attackMsg0 (n B_x B_y : ℕ) :
    qfeMsgValid n B_x B_y (qfeAttackMsg0 n) = true := by
  unfold qfeMsgValid qfeAttackMsg0
  rw [decide_eq_true_eq]
  simp

/-- Validity of `qfeAttackMsg1 n` whenever `1 ≤ n` and `1 ≤ B_x`. -/
private theorem qfeMsgValid_attackMsg1 {n B_x B_y : ℕ} (hn : 1 ≤ n) (hBx : 1 ≤ B_x) :
    qfeMsgValid n B_x B_y (qfeAttackMsg1 n) = true := by
  unfold qfeMsgValid qfeAttackMsg1
  rw [decide_eq_true_eq]
  refine ⟨by simp; omega, by simp, ?_, fun b hb => by simp [List.mem_replicate.mp hb]⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha'
  · simp; omega
  · simp [List.mem_replicate.mp ha']

/-- `qfeUnitMatrix n i₀ j₀` evaluates to `s i₀ * t j₀` in `ZMod q`. -/
private theorem qfeEvalZMod_unitMatrix {q n : ℕ} {i₀ j₀ : ℕ} (hi₀ : i₀ < n) (hj₀ : j₀ < n)
    (s t : Fin n → ZMod q) :
    qfeEvalZMod (fun i j => (listToMatrix n (qfeUnitMatrix n i₀ j₀) i j : ZMod q)) s t =
      s ⟨i₀, hi₀⟩ * t ⟨j₀, hj₀⟩ := by
  have hentry : (fun i j : Fin n => (listToMatrix n (qfeUnitMatrix n i₀ j₀) i j : ZMod q)) =
      fun i j : Fin n => if i = ⟨i₀, hi₀⟩ ∧ j = ⟨j₀, hj₀⟩ then (1 : ZMod q) else 0 := by
    funext i j
    simp only [listToMatrix, qfeUnitMatrix, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      i.isLt, j.isLt, ↓reduceDIte, Option.getD_some, Fin.ext_iff]
    split_ifs <;> simp
  rw [hentry, qfeEvalZMod_single, one_mul]

/-- For any invertible `2 × 2` matrix `W ∈ GL₂(ZMod q)` over a nontrivial ring `ZMod q`, the first
row of `W⁻¹` cannot be identically zero. -/
private theorem qfeInvMatrix_firstRow_ne_zero {q : ℕ} (hq : Nat.Prime q)
    (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod q)) :
    (↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)) 0 0 ≠ 0 ∨
      (↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)) 0 1 ≠ 0 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  by_contra h
  push Not at h
  have hmul : ((↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)) *
      (↑W : Matrix (Fin 2) (Fin 2) (ZMod q))) 0 0 = 1 := by
    rw [W.inv_mul]
    simp
  have hzero : ((↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod q)) *
      (↑W : Matrix (Fin 2) (Fin 2) (ZMod q))) 0 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2]
    simp
  rw [hzero] at hmul
  exact zero_ne_one hmul

/-- Key cancellation equation for the pairing comparison in `qfeKeyPairingDecision`:
for coordinate `r ∈ {0, 1}`, writing `M = (W⁻¹)ᵀ`,
`e(A_{0,r}, (s₁ t₀) • g₂) = e(A_{1,r}, (s₀ t₀) • g₂)` iff `M_{r,0} * (x₀ s₁ - x₁ s₀) * t₀ = 0`. -/
private theorem qfePairing_eq_iff (P : PairingGroupFamily) (d : P.G₀.Desc) {n : ℕ} (hn : 2 ≤ n)
    (s t x y : Fin n → ZMod (P.G₀.order d)) (γ : ZMod (P.G₀.order d))
    (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod (P.G₀.order d))) (r : Fin 2) :
    let mpk : QFEMPK (P.G₀.Carrier d) (P.G₁.Carrier d) n :=
      ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
    let ct := qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d) mpk x y γ W
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let sk₁ := P.G₁.encode d ((s i₁ * t i₀) • P.G₁.generator d)
    let sk₂ := P.G₁.encode d ((s i₀ * t i₀) • P.G₁.generator d)
    P.pairEncoded (d, P.G₀.encode d (ct.left i₀ r), sk₁) =
      P.pairEncoded (d, P.G₀.encode d (ct.left i₁ r), sk₂) ↔
      (↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod (P.G₀.order d))) 0 r *
        (x i₀ * s i₁ - x i₁ * s i₀) * t i₀ = 0 := by
  dsimp only
  rw [qfeEncryptDet_eq]
  simp only [P.pairEncoded_encode, P.pair_smul_generator_smul_generator,
    (P.GT.encode_injective d).eq_iff, (P.GT.toFamily.smul_generator_injective d).eq_iff,
    qfeA_apply]
  rw [← sub_eq_zero]
  have halg :
      ((↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod (P.G₀.order d))) 0 r * x ⟨0, by omega⟩ +
        (↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod (P.G₀.order d))) 1 r * (γ * s ⟨0, by omega⟩)) *
          (s ⟨1, by omega⟩ * t ⟨0, by omega⟩) -
      ((↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod (P.G₀.order d))) 0 r * x ⟨1, by omega⟩ +
        (↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod (P.G₀.order d))) 1 r * (γ * s ⟨1, by omega⟩)) *
          (s ⟨0, by omega⟩ * t ⟨0, by omega⟩) =
      (↑W⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod (P.G₀.order d))) 0 r *
        (x ⟨0, by omega⟩ * s ⟨1, by omega⟩ - x ⟨1, by omega⟩ * s ⟨0, by omega⟩) *
        t ⟨0, by omega⟩ := by
    ring
  rw [halg]

/-- Exact evaluation of `qfeKeyPairingDecision` on `m₀ = (0, 0)`: always `false`. -/
private theorem qfeKeyPairingDecision_world0 (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n : ℕ} (hn : 2 ≤ n) (s t : Fin n → ZMod (P.G₀.order d)) (γ : ZMod (P.G₀.order d))
    (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod (P.G₀.order d))) :
    let mpk : QFEMPK (P.G₀.Carrier d) (P.G₁.Carrier d) n :=
      ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
    let xVec : Fin n → ZMod (P.G₀.order d) :=
      fun i => (listToIntVec n (qfeAttackMsg0 n).1 i : ZMod (P.G₀.order d))
    let yVec : Fin n → ZMod (P.G₀.order d) :=
      fun i => (listToIntVec n (qfeAttackMsg0 n).2 i : ZMod (P.G₀.order d))
    let ct := qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d) mpk xVec yVec γ W
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let sk₁ := P.G₁.encode d ((s i₁ * t i₀) • P.G₁.generator d)
    let sk₂ := P.G₁.encode d ((s i₀ * t i₀) • P.G₁.generator d)
    qfeKeyPairingDecision P d (qfeEncodeCT P d ct).2.1 sk₁ sk₂ = false := by
  dsimp only
  have hx : ∀ i : Fin n,
      (listToIntVec n (qfeAttackMsg0 n).1 i : ZMod (P.G₀.order d)) = 0 := fun i => by
    simp [listToIntVec, qfeAttackMsg0, List.getD_eq_getElem?_getD, i.isLt]
  have h0 : (qfeEncodeCT P d (qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
      ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
      (fun i => (listToIntVec n (qfeAttackMsg0 n).1 i : ZMod (P.G₀.order d)))
      (fun i => (listToIntVec n (qfeAttackMsg0 n).2 i : ZMod (P.G₀.order d))) γ W)).2.1.getD 0
      ([], []) =
      (P.G₀.encode d ((qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
        (fun i => (listToIntVec n (qfeAttackMsg0 n).1 i : ZMod (P.G₀.order d)))
        (fun i => (listToIntVec n (qfeAttackMsg0 n).2 i : ZMod (P.G₀.order d))) γ W).left
          ⟨0, by omega⟩ 0),
       P.G₀.encode d ((qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
        (fun i => (listToIntVec n (qfeAttackMsg0 n).1 i : ZMod (P.G₀.order d)))
        (fun i => (listToIntVec n (qfeAttackMsg0 n).2 i : ZMod (P.G₀.order d))) γ W).left
          ⟨0, by omega⟩ 1)) := by
    simp [qfeEncodeCT, List.getD_eq_getElem?_getD, show 0 < n by omega]
  have h1 : (qfeEncodeCT P d (qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
      ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
      (fun i => (listToIntVec n (qfeAttackMsg0 n).1 i : ZMod (P.G₀.order d)))
      (fun i => (listToIntVec n (qfeAttackMsg0 n).2 i : ZMod (P.G₀.order d))) γ W)).2.1.getD 1
      ([], []) =
      (P.G₀.encode d ((qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
        (fun i => (listToIntVec n (qfeAttackMsg0 n).1 i : ZMod (P.G₀.order d)))
        (fun i => (listToIntVec n (qfeAttackMsg0 n).2 i : ZMod (P.G₀.order d))) γ W).left
          ⟨1, by omega⟩ 0),
       P.G₀.encode d ((qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
        (fun i => (listToIntVec n (qfeAttackMsg0 n).1 i : ZMod (P.G₀.order d)))
        (fun i => (listToIntVec n (qfeAttackMsg0 n).2 i : ZMod (P.G₀.order d))) γ W).left
          ⟨1, by omega⟩ 1)) := by
    simp [qfeEncodeCT, List.getD_eq_getElem?_getD, show 1 < n by omega]
  unfold qfeKeyPairingDecision
  rw [h0, h1]
  have heq0 := (qfePairing_eq_iff P d hn s t
    (fun i => (listToIntVec n (qfeAttackMsg0 n).1 i : ZMod (P.G₀.order d)))
    (fun i => (listToIntVec n (qfeAttackMsg0 n).2 i : ZMod (P.G₀.order d))) γ W 0).mpr
    (by simp [hx])
  have heq1 := (qfePairing_eq_iff P d hn s t
    (fun i => (listToIntVec n (qfeAttackMsg0 n).1 i : ZMod (P.G₀.order d)))
    (fun i => (listToIntVec n (qfeAttackMsg0 n).2 i : ZMod (P.G₀.order d))) γ W 1).mpr
    (by simp [hx])
  simp [heq0, heq1]

/-- Exact evaluation of `qfeKeyPairingDecision` on `m₁ = (e₀, 0)`: equals
`decide (s ⟨1, _⟩ ≠ 0 ∧ t ⟨0, _⟩ ≠ 0)`, completely independent of `γ` and `W`. -/
private theorem qfeKeyPairingDecision_world1 (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n : ℕ} (hn : 2 ≤ n) (s t : Fin n → ZMod (P.G₀.order d)) (γ : ZMod (P.G₀.order d))
    (W : Matrix.GeneralLinearGroup (Fin 2) (ZMod (P.G₀.order d))) :
    let mpk : QFEMPK (P.G₀.Carrier d) (P.G₁.Carrier d) n :=
      ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
    let xVec : Fin n → ZMod (P.G₀.order d) :=
      fun i => (listToIntVec n (qfeAttackMsg1 n).1 i : ZMod (P.G₀.order d))
    let yVec : Fin n → ZMod (P.G₀.order d) :=
      fun i => (listToIntVec n (qfeAttackMsg1 n).2 i : ZMod (P.G₀.order d))
    let ct := qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d) mpk xVec yVec γ W
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let sk₁ := P.G₁.encode d ((s i₁ * t i₀) • P.G₁.generator d)
    let sk₂ := P.G₁.encode d ((s i₀ * t i₀) • P.G₁.generator d)
    qfeKeyPairingDecision P d (qfeEncodeCT P d ct).2.1 sk₁ sk₂ =
      decide (s i₁ ≠ 0 ∧ t i₀ ≠ 0) := by
  dsimp only
  have : Fact (Nat.Prime (P.G₀.order d)) := ⟨P.G₀.prime_order d⟩
  have hx0 : (listToIntVec n (qfeAttackMsg1 n).1 ⟨0, by omega⟩ : ZMod (P.G₀.order d)) = 1 := by
    simp [listToIntVec, qfeAttackMsg1]
  have hx1 : (listToIntVec n (qfeAttackMsg1 n).1 ⟨1, by omega⟩ : ZMod (P.G₀.order d)) = 0 := by
    simp [listToIntVec, qfeAttackMsg1, List.getD_eq_getElem?_getD, show 0 < n - 1 by omega]
  have h0 : (qfeEncodeCT P d (qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
      ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
      (fun i => (listToIntVec n (qfeAttackMsg1 n).1 i : ZMod (P.G₀.order d)))
      (fun i => (listToIntVec n (qfeAttackMsg1 n).2 i : ZMod (P.G₀.order d))) γ W)).2.1.getD 0
      ([], []) =
      (P.G₀.encode d ((qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
        (fun i => (listToIntVec n (qfeAttackMsg1 n).1 i : ZMod (P.G₀.order d)))
        (fun i => (listToIntVec n (qfeAttackMsg1 n).2 i : ZMod (P.G₀.order d))) γ W).left
          ⟨0, by omega⟩ 0),
       P.G₀.encode d ((qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
        (fun i => (listToIntVec n (qfeAttackMsg1 n).1 i : ZMod (P.G₀.order d)))
        (fun i => (listToIntVec n (qfeAttackMsg1 n).2 i : ZMod (P.G₀.order d))) γ W).left
          ⟨0, by omega⟩ 1)) := by
    simp [qfeEncodeCT, List.getD_eq_getElem?_getD, show 0 < n by omega]
  have h1 : (qfeEncodeCT P d (qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
      ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
      (fun i => (listToIntVec n (qfeAttackMsg1 n).1 i : ZMod (P.G₀.order d)))
      (fun i => (listToIntVec n (qfeAttackMsg1 n).2 i : ZMod (P.G₀.order d))) γ W)).2.1.getD 1
      ([], []) =
      (P.G₀.encode d ((qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
        (fun i => (listToIntVec n (qfeAttackMsg1 n).1 i : ZMod (P.G₀.order d)))
        (fun i => (listToIntVec n (qfeAttackMsg1 n).2 i : ZMod (P.G₀.order d))) γ W).left
          ⟨1, by omega⟩ 0),
       P.G₀.encode d ((qfeEncryptDet (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        ⟨fun i => s i • P.G₀.generator d, fun j => t j • P.G₁.generator d⟩
        (fun i => (listToIntVec n (qfeAttackMsg1 n).1 i : ZMod (P.G₀.order d)))
        (fun i => (listToIntVec n (qfeAttackMsg1 n).2 i : ZMod (P.G₀.order d))) γ W).left
          ⟨1, by omega⟩ 1)) := by
    simp [qfeEncodeCT, List.getD_eq_getElem?_getD, show 1 < n by omega]
  unfold qfeKeyPairingDecision
  rw [h0, h1]
  have hiff0 := qfePairing_eq_iff P d hn s t
    (fun i => (listToIntVec n (qfeAttackMsg1 n).1 i : ZMod (P.G₀.order d)))
    (fun i => (listToIntVec n (qfeAttackMsg1 n).2 i : ZMod (P.G₀.order d))) γ W 0
  have hiff1 := qfePairing_eq_iff P d hn s t
    (fun i => (listToIntVec n (qfeAttackMsg1 n).1 i : ZMod (P.G₀.order d)))
    (fun i => (listToIntVec n (qfeAttackMsg1 n).2 i : ZMod (P.G₀.order d))) γ W 1
  dsimp only at hiff0 hiff1
  rw [hx0, hx1, one_mul, zero_mul, sub_zero] at hiff0 hiff1
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, hiff0, hiff1]
  have hrow := qfeInvMatrix_firstRow_ne_zero (P.G₀.prime_order d) W
  constructor
  · rintro (h | h)
    · exact ⟨fun hs => h (by simp [hs]), fun ht => h (by simp [ht])⟩
    · exact ⟨fun hs => h (by simp [hs]), fun ht => h (by simp [ht])⟩
  · rintro ⟨hs, ht⟩
    rcases hrow with hm0 | hm1
    · exact Or.inl (mul_ne_zero (mul_ne_zero hm0 hs) ht)
    · exact Or.inr (mul_ne_zero (mul_ne_zero hm1 hs) ht)

/-- Interpreting the two-query `guess` stage of `qfeKeyPairingAttack` against `qfeKeyOracle`. -/
private theorem eval_keyPairingAttack_guess (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n B_f c k : ℕ} (hn : 2 ≤ n) (hBf : 1 ≤ B_f)
    (hbound : ∀ x : P.G₁.Carrier d,
      (P.G₁.encode d x).length ≤ c * ((P.G₀.encDesc d).length + 1) ^ k)
    (s t : Fin n → ZMod (P.G₀.order d)) (sec : ℕ) (st₁ : List Bool)
    (ct : List Bool × List (List Bool × List Bool) × List (List Bool × List Bool)) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (qfeKeyOracle P d n B_f s t))
      ((qfeKeyPairingAttack P n c k).guess sec d st₁ ct)).run ([], true)) =
    PMF.pure
      (qfeKeyPairingDecision P d ct.2.1
        (P.G₁.encode d ((s ⟨1, by omega⟩ * t ⟨0, by omega⟩) • P.G₁.generator d))
        (P.G₁.encode d ((s ⟨0, by omega⟩ * t ⟨0, by omega⟩) • P.G₁.generator d)),
      ([listToMatrix n (qfeUnitMatrix n 0 0), listToMatrix n (qfeUnitMatrix n 1 0)], true)) := by
  have hval1 := qfeFuncValid_unitMatrix hBf (n := n) 1 0
  have hval2 := qfeFuncValid_unitMatrix hBf (n := n) 0 0
  have heval1 : qfeEvalZMod
      (fun i j => (listToMatrix n (qfeUnitMatrix n 1 0) i j : ZMod (P.G₀.order d))) s t =
      s ⟨1, by omega⟩ * t ⟨0, by omega⟩ :=
    qfeEvalZMod_unitMatrix (show 1 < n by omega) (show 0 < n by omega) s t
  have heval2 : qfeEvalZMod
      (fun i j => (listToMatrix n (qfeUnitMatrix n 0 0) i j : ZMod (P.G₀.order d))) s t =
      s ⟨0, by omega⟩ * t ⟨0, by omega⟩ :=
    qfeEvalZMod_unitMatrix (show 0 < n by omega) (show 0 < n by omega) s t
  have htake1 : List.take (c * ((P.G₀.encDesc d).length + 1) ^ k)
      (P.G₁.encode d ((s ⟨1, by omega⟩ * t ⟨0, by omega⟩) • P.G₁.generator d)) =
      P.G₁.encode d ((s ⟨1, by omega⟩ * t ⟨0, by omega⟩) • P.G₁.generator d) :=
    List.take_of_length_le (hbound _)
  have htake2 : List.take (c * ((P.G₀.encDesc d).length + 1) ^ k)
      (P.G₁.encode d ((s ⟨0, by omega⟩ * t ⟨0, by omega⟩) • P.G₁.generator d)) =
      P.G₁.encode d ((s ⟨0, by omega⟩ * t ⟨0, by omega⟩) • P.G₁.generator d) :=
    List.take_of_length_le (hbound _)
  have hq1 : (qfeKeyOracle P d n B_f s t
      ((), encList (encList encIntBin) (qfeUnitMatrix n 1 0))).run ([], true) =
      pure (P.G₁.encode d ((s ⟨1, by omega⟩ * t ⟨0, by omega⟩) • P.G₁.generator d),
        ([listToMatrix n (qfeUnitMatrix n 1 0)], true)) := by
    simp [qfeKeyOracle, StateT.run, decodeIntMatrix_enc, hval1, heval1]
  have hq2 : (qfeKeyOracle P d n B_f s t
      ((), encList (encList encIntBin) (qfeUnitMatrix n 0 0))).run
        ([listToMatrix n (qfeUnitMatrix n 1 0)], true) =
      pure (P.G₁.encode d ((s ⟨0, by omega⟩ * t ⟨0, by omega⟩) • P.G₁.generator d),
        ([listToMatrix n (qfeUnitMatrix n 0 0), listToMatrix n (qfeUnitMatrix n 1 0)], true)) := by
    simp [qfeKeyOracle, StateT.run, decodeIntMatrix_enc, hval2, heval2]
  dsimp only [qfeKeyPairingAttack, ProbOracleComp.query]
  rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_map, OracleComp.interpret_query]
  simp only [OracleComp.sumHandler, hq1, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.bind_map, PMF.pure_bind, Function.comp_apply, Prod.map_apply, id_eq, htake1]
  rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_map, OracleComp.interpret_query]
  simp only [OracleComp.sumHandler, hq2, OracleComp.interpret_pure, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map, PMF.pure_bind,
    Function.comp_apply, Prod.map_apply, id_eq, htake2]

/-- **World 0 (`bit = false`)**: `qfeKeyPairingAttack` outputs `false` with probability `1`. -/
theorem qfeSelectiveGame_keyPairingAttack_false (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {n B_x B_y B_f c k : ℕ}
    (hn : 2 ≤ n) (hBx : 1 ≤ B_x) (hBf : 1 ≤ B_f)
    (hbound : ∀ d : P.G₀.Desc, ∀ x : P.G₁.Carrier d,
      (P.G₁.encode d x).length ≤ c * ((P.G₀.encDesc d).length + 1) ^ k)
    (sec : ℕ) :
    qfeSelectiveGame P setup n B_x B_y B_f (qfeKeyPairingAttack P n c k) false sec =
      PMF.pure false := by
  unfold qfeSelectiveGame qfeAdaptiveGame SelectiveQFEAdversary.toAdaptive
  have hm0 := qfeMsgValid_attackMsg0 n B_x B_y
  have hm1 := qfeMsgValid_attackMsg1 (show 1 ≤ n by omega) hBx (B_y := B_y)
  have hpre (d : P.G₀.Desc) (s t : Fin n → ZMod (P.G₀.order d)) :
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (qfeKeyOracle P d n B_f s t))
        (do
          let out₀ ← ProbOracleComp.sample ((qfeKeyPairingAttack P n c k).commit sec d)
          (fun st₁ => (out₀.1, st₁)) <$>
            (qfeKeyPairingAttack P n c k).preQuery sec d out₀.2 (qfeEncodeMPK P d s t))).run
        ([], true)) =
      PMF.pure (((qfeAttackMsg0 n, qfeAttackMsg1 n), []), ([], true)) := by
    simp [qfeKeyPairingAttack, ProbOracleComp.sample, OracleComp.interpret_pure]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hpre, PMF.pure_bind,
    hm0, hm1, Bool.and_self, ↓reduceIte, Bool.false_eq_true]
  simp_rw [eval_keyPairingAttack_guess P _ hn hBf (hbound _), PMF.pure_bind,
    qfeKeyPairingDecision_world0 P _ hn]
  simp [PMF.bind_const]

/-- Marginal of a uniform vector in `Fin n → α` at a single coordinate `i` is uniform on `α`. -/
private theorem uniformOfFintype_pi_bind_coord {n : ℕ} {α β : Type*} [Fintype α] [Nonempty α]
    (i : Fin n) (f : α → PMF β) :
    ((PMF.uniformOfFintype (Fin n → α)).bind fun v => f (v i)) =
      (PMF.uniformOfFintype α).bind f := by
  classical
  let e : α × ({j : Fin n // j ≠ i} → α) ≃ (Fin n → α) :=
    (Equiv.piSplitAt i (fun _ : Fin n => α)).symm
  rw [← PMF.uniformOfFintype_bind_bind_equiv e (fun v => f (v i))]
  congr 1
  funext a
  have he : ∀ g : {j : Fin n // j ≠ i} → α, e (a, g) i = a := fun g => by
    simp [e]
  simp_rw [he, PMF.bind_const]

/-- Probability that a uniform element of `ZMod q` is nonzero equals `((q - 1 : ℕ) : ℝ≥0∞) / q`. -/
private theorem uniformOfFintype_zmod_ne_zero_prob {q : ℕ} [NeZero q] (hq : Nat.Prime q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a => PMF.pure (decide (a ≠ 0))) true =
      ((q - 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) := by
  have hzero : ((PMF.uniformOfFintype (ZMod q)).bind fun a => PMF.pure (decide (a = 0))) true =
      (q : ℝ≥0∞)⁻¹ := by
    simpa only [ZMod.card, eq_comm] using
      Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod q)
  have hcompl : ((PMF.uniformOfFintype (ZMod q)).bind fun a => PMF.pure (decide (a ≠ 0))) true +
      ((PMF.uniformOfFintype (ZMod q)).bind fun a => PMF.pure (decide (a = 0))) true = 1 := by
    rw [PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    have hpt : ∀ a : ZMod q,
        PMF.uniformOfFintype (ZMod q) a * PMF.pure (decide (a ≠ 0)) true +
        PMF.uniformOfFintype (ZMod q) a * PMF.pure (decide (a = 0)) true =
        PMF.uniformOfFintype (ZMod q) a := fun a => by
      by_cases ha : a = 0 <;> simp [ha]
    simp_rw [hpt, PMF.tsum_coe]
  rw [hzero] at hcompl
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hqtop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have h1 : (q : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq0
  have hsub := ENNReal.eq_sub_of_add_eq h1 hcompl
  rw [hsub]
  have hadd : ((q - 1 : ℕ) : ℝ≥0∞) + 1 = (q : ℝ≥0∞) := by
    exact_mod_cast Nat.sub_add_cancel hq.one_le
  have hsum : ((q - 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) + (q : ℝ≥0∞)⁻¹ = 1 := by
    rw [← one_div, ← ENNReal.add_div, hadd, ENNReal.div_self hq0 hqtop]
  exact (ENNReal.eq_sub_of_add_eq h1 hsum).symm

/-- **World 1 (`bit = true`)**: exact detection probability of `qfeKeyPairingAttack` is
`∑' d, setup sec d * (((q(d) - 1) / q(d)) ^ 2)`. -/
theorem qfeSelectiveGame_keyPairingAttack_true_prob (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {n B_x B_y B_f c k : ℕ}
    (hn : 2 ≤ n) (hBx : 1 ≤ B_x) (hBf : 1 ≤ B_f)
    (hbound : ∀ d : P.G₀.Desc, ∀ x : P.G₁.Carrier d,
      (P.G₁.encode d x).length ≤ c * ((P.G₀.encDesc d).length + 1) ^ k)
    (sec : ℕ) :
    qfeSelectiveGame P setup n B_x B_y B_f (qfeKeyPairingAttack P n c k) true sec true =
      ∑' d : P.G₀.Desc,
        setup sec d * ((((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞)) ^ 2) := by
  unfold qfeSelectiveGame qfeAdaptiveGame SelectiveQFEAdversary.toAdaptive
  have hm0 := qfeMsgValid_attackMsg0 n B_x B_y
  have hm1 := qfeMsgValid_attackMsg1 (show 1 ≤ n by omega) hBx (B_y := B_y)
  have hpre (d : P.G₀.Desc) (s t : Fin n → ZMod (P.G₀.order d)) :
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (qfeKeyOracle P d n B_f s t))
        (do
          let out₀ ← ProbOracleComp.sample ((qfeKeyPairingAttack P n c k).commit sec d)
          (fun st₁ => (out₀.1, st₁)) <$>
            (qfeKeyPairingAttack P n c k).preQuery sec d out₀.2 (qfeEncodeMPK P d s t))).run
        ([], true)) =
      PMF.pure (((qfeAttackMsg0 n, qfeAttackMsg1 n), []), ([], true)) := by
    simp [qfeKeyPairingAttack, ProbOracleComp.sample, OracleComp.interpret_pure]
  have hy0 : listToIntVec n (qfeAttackMsg0 n).2 = fun _ => 0 := by
    funext i; simp [listToIntVec, qfeAttackMsg0, List.getD_eq_getElem?_getD, i.isLt]
  have hy1 : listToIntVec n (qfeAttackMsg1 n).2 = fun _ => 0 := by
    funext i; simp [listToIntVec, qfeAttackMsg1, List.getD_eq_getElem?_getD, i.isLt]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, hpre, PMF.pure_bind,
    hm0, hm1, Bool.and_self, ↓reduceIte]
  simp_rw [eval_keyPairingAttack_guess P _ hn hBf (hbound _), PMF.pure_bind,
    qfeKeyPairingDecision_world1 P _ hn, hy0, hy1, qfeEvalInt_zero_right]
  simp only [List.all_cons, List.all_nil, decide_true, Bool.and_self, Bool.and_true, PMF.bind_const]
  rw [PMF.bind_apply]
  refine tsum_congr fun d => ?_
  congr 1
  rw [uniformOfFintype_pi_bind_coord ⟨1, by omega⟩
    (f := fun a => (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun t =>
      PMF.pure (decide (a ≠ 0 ∧ t ⟨0, by omega⟩ ≠ 0)))]
  have ht_coord (a : ZMod (P.G₀.order d)) :
      ((PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun t =>
        PMF.pure (decide (a ≠ 0 ∧ t ⟨0, by omega⟩ ≠ 0))) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
        PMF.pure (decide (a ≠ 0 ∧ b ≠ 0)) :=
    uniformOfFintype_pi_bind_coord ⟨0, by omega⟩
      (f := fun b => PMF.pure (decide (a ≠ 0 ∧ b ≠ 0)))
  simp_rw [ht_coord]
  rw [PMF.bind_apply]
  have hinner (a : ZMod (P.G₀.order d)) :
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
        PMF.pure (decide (a ≠ 0 ∧ b ≠ 0))) true =
      PMF.pure (decide (a ≠ 0)) true *
        (((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞)) := by
    by_cases ha : a = 0
    · simp [ha, PMF.bind_const]
    · simp only [ha, ne_eq, not_false_eq_true, true_and, decide_true, PMF.pure_apply_self, one_mul]
      exact uniformOfFintype_zmod_ne_zero_prob (P.G₀.prime_order d)
  simp_rw [hinner, ← mul_assoc, ENNReal.tsum_mul_right, ← PMF.bind_apply]
  rw [uniformOfFintype_zmod_ne_zero_prob (P.G₀.prime_order d), sq]

/-- Pointwise lower bound `1 / 4 ≤ ((q - 1) / q) ^ 2` for every prime `q`. -/
private theorem one_fourth_le_prime_sq {q : ℕ} (hq : Nat.Prime q) :
    (1 / 4 : ℝ≥0∞) ≤ (((q - 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞)) ^ 2 := by
  have hreal : (1 / 4 : ℝ) ≤ (((q - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 2 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
    have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
    rw [Nat.cast_sub hq.one_le, Nat.cast_one]
    have hhalf : (1 / 2 : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hq_pos]
      linarith
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (((q : ℝ) - 1) / (q : ℝ)) ^ 2 := by nlinarith
    linarith
  have hnn : (1 / 4 : ℝ≥0) ≤ (((q - 1 : ℕ) : ℝ≥0) / (q : ℝ≥0)) ^ 2 := by
    exact_mod_cast hreal
  have henn : ((1 / 4 : ℝ≥0) : ℝ≥0∞) ≤ (((((q - 1 : ℕ) : ℝ≥0) / (q : ℝ≥0)) ^ 2 : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr hnn
  have hq0 : (q : ℝ≥0) ≠ 0 := by exact_mod_cast hq.ne_zero
  simp only [ENNReal.coe_pow, ENNReal.coe_div hq0,
    ENNReal.coe_div (show (4 : ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat,
    ENNReal.coe_natCast] at henn
  exact henn

/-- **Quantitative lower bound**: `qfeKeyPairingAttack` achieves advantage at least `1 / 4` at
every security parameter `sec` whenever `n ≥ 2` and `B_x, B_f ≥ 1` (for arbitrary `B_y : ℕ`). -/
theorem one_fourth_le_advantage_keyPairingAttack (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {n B_x B_y B_f c k : ℕ}
    (hn : 2 ≤ n) (hBx : 1 ≤ B_x) (hBf : 1 ≤ B_f)
    (hbound : ∀ d : P.G₀.Desc, ∀ x : P.G₁.Carrier d,
      (P.G₁.encode d x).length ≤ c * ((P.G₀.encDesc d).length + 1) ^ k)
    (sec : ℕ) :
    (1 / 4 : ℝ≥0) ≤ Game.advantage
      (qfeSelectiveGame P setup n B_x B_y B_f (qfeKeyPairingAttack P n c k) false sec)
      (qfeSelectiveGame P setup n B_x B_y B_f (qfeKeyPairingAttack P n c k) true sec) := by
  rw [qfeSelectiveGame_keyPairingAttack_false P setup hn hBx hBf hbound sec,
    Game.advantage_pure_false_left]
  dsimp only [Game.succProbability]
  rw [qfeSelectiveGame_keyPairingAttack_true_prob P setup (B_y := B_y) hn hBx hBf hbound sec]
  have hge : (1 / 4 : ℝ≥0∞) ≤
      ∑' d : P.G₀.Desc,
        setup sec d * ((((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞)) ^ 2) := by
    calc (1 / 4 : ℝ≥0∞) = (∑' d : P.G₀.Desc, setup sec d) * (1 / 4 : ℝ≥0∞) := by
          rw [PMF.tsum_coe, one_mul]
      _ = ∑' d : P.G₀.Desc, setup sec d * (1 / 4 : ℝ≥0∞) := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' d : P.G₀.Desc,
            setup sec d * ((((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞)) ^ 2) :=
          tsum_le_tsum fun d => by
            gcongr; exact one_fourth_le_prime_sq (P.G₀.prime_order d)
  have hne_top :
      (∑' d : P.G₀.Desc,
        setup sec d * ((((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞)) ^ 2)) ≠ ⊤ := by
    rw [← qfeSelectiveGame_keyPairingAttack_true_prob P setup (B_y := B_y) hn hBx hBf hbound sec]
    exact PMF.apply_ne_top _ _
  have hto := ENNReal.toNNReal_mono hne_top hge
  have hq4 : (1 / 4 : ℝ≥0∞).toNNReal = (1 / 4 : ℝ≥0) := by
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat]
  rwa [hq4] at hto

/-! ### Unconditional refutation of Theorem 2 (`main.tex:627`) -/

/-- **Unconditional refutation of selective IND-QFE-CPA for Section 2.2 QFE**:
for every `PairingGroupFamily` `P`, every setup distribution `setup`, every `n ≥ 2`, every
`B_x, B_f ≥ 1`, and arbitrary `B_y : ℕ`, the Section 2.2 QFE scheme fails `SelectiveINDQFECPA`. -/
theorem qfe_not_selective_ind_qfe_cpa (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {n B_x B_y B_f : ℕ} (hn : 2 ≤ n) (hBx : 1 ≤ B_x) (hBf : 1 ≤ B_f) :
    ¬ SelectiveINDQFECPA P setup n B_x B_y B_f := by
  intro hsec
  obtain ⟨c, k, hbound⟩ := P.G₁.toFamily.exists_length_encode_le
  have hneg := hsec (qfeKeyPairingAttack P n c k) (isPPT_qfeKeyPairingAttack P n c k)
  exact not_negligible_const (c := (1 / 4 : ℝ≥0)) (by norm_num)
    (negligible_of_le hneg fun sec =>
      one_fourth_le_advantage_keyPairingAttack P setup hn hBx hBf hbound sec)

/-- **Refutation of Theorem 2 (`main.tex:627`)**:
for every `PairingGroupFamily` `P`, every setup distribution `setup`, every `n ≥ 2`, every
`B_x, B_f ≥ 1`, and arbitrary `B_y : ℕ`, the Section 2.2 QFE scheme (`main.tex:384-403`) is
unconditionally **not** adaptively IND-QFE-CPA secure (even without any hardness assumption, and
even when `BilinearMDDH` holds). -/
theorem qfe_not_adaptive_ind_qfe_cpa (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {n B_x B_y B_f : ℕ} (hn : 2 ≤ n) (hBx : 1 ≤ B_x) (hBf : 1 ≤ B_f) :
    ¬ AdaptiveINDQFECPA P setup n B_x B_y B_f :=
  fun h => qfe_not_selective_ind_qfe_cpa P setup hn hBx hBf h.selective

/-- **Direct consequence for the literal statement of Theorem 2 (`main.tex:627`)**:
if `BilinearMDDH` implied `AdaptiveINDQFECPA` for the Section 2.2 QFE scheme at any `n ≥ 2` and
`B_x, B_f ≥ 1`, then `BilinearMDDH` itself would fail for `(P, setup)`. -/
theorem theorem_2_implies_not_mddh (P : PairingGroupFamily) (k₁ k₂ : ℕ)
    (D₁ : ∀ d : P.G₀.Desc, PMF (Matrix (Fin (k₁ + 1)) (Fin k₁) (ZMod (P.G₀.order d))))
    (D₂ : ∀ d : P.G₀.Desc, PMF (Matrix (Fin (k₂ + 1)) (Fin k₂) (ZMod (P.G₀.order d))))
    (setup : ℕ → PMF P.G₀.Desc) {n B_x B_y B_f : ℕ}
    (hn : 2 ≤ n) (hBx : 1 ≤ B_x) (hBf : 1 ≤ B_f)
    (hThm2 : BilinearMDDH P k₁ k₂ D₁ D₂ setup → AdaptiveINDQFECPA P setup n B_x B_y B_f) :
    ¬ BilinearMDDH P k₁ k₂ D₁ D₂ setup :=
  fun hMDDH => qfe_not_adaptive_ind_qfe_cpa P setup hn hBx hBf (hThm2 hMDDH)

/-! ### Concrete prime-order pairing-group witness (non-vacuity) -/

/-- Encoded addition modulo `11` is polynomial-time computable. -/
theorem computableInPolyTime_add11 :
    ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool =>
        encNat ((Decoder.nat.decode p.2.1 + Decoder.nat.decode p.2.2) % 11))
      (encDescBitsPair ⟨fun _ : Unit => [], fun _ _ _ => rfl⟩) encBits := by
  let encUnit : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩
  have hp := ComputableInPolyTime.snd encUnit (encPair encBits encBits)
  have hx := Decoder.nat.computableInPolyTime.comp
    ((ComputableInPolyTime.fst encBits encBits).comp hp)
  have hy := Decoder.nat.computableInPolyTime.comp
    ((ComputableInPolyTime.snd encBits encBits).comp hp)
  exact ComputableInPolyTime.natBits.comp
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hx hy)
      (ComputableInPolyTime.const 11))

/-- Encoded scalar multiplication modulo `11` is polynomial-time computable. -/
theorem computableInPolyTime_smul11 :
    ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool =>
        encNat ((p.2.1 * Decoder.nat.decode p.2.2) % 11))
      (encPair ⟨fun _ : Unit => [], fun _ _ _ => rfl⟩ (encPair encNat encBits)) encBits := by
  let encUnit : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩
  have hp := ComputableInPolyTime.snd encUnit (encPair encNat encBits)
  have ha := (ComputableInPolyTime.fst encNat encBits).comp hp
  have hx := Decoder.nat.computableInPolyTime.comp
    ((ComputableInPolyTime.snd encNat encBits).comp hp)
  exact ComputableInPolyTime.natBits.comp
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' ha hx)
      (ComputableInPolyTime.const 11))

/-- Encoded multiplication pairing modulo `11` is polynomial-time computable. -/
theorem computableInPolyTime_pair11 :
    ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool =>
        encNat ((Decoder.nat.decode p.2.1 * Decoder.nat.decode p.2.2) % 11))
      (encDescBitsPair ⟨fun _ : Unit => [], fun _ _ _ => rfl⟩) encBits := by
  let encUnit : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩
  have hp := ComputableInPolyTime.snd encUnit (encPair encBits encBits)
  have hx := Decoder.nat.computableInPolyTime.comp
    ((ComputableInPolyTime.fst encBits encBits).comp hp)
  have hy := Decoder.nat.computableInPolyTime.comp
    ((ComputableInPolyTime.snd encBits encBits).comp hp)
  exact ComputableInPolyTime.natBits.comp
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hx hy)
      (ComputableInPolyTime.const 11))

/-- Concrete prime-order `11` group family `(ZMod 11, +)` with binary natural-number encodings. -/
@[expose] def concretePrimeOrderGroupFamily11 : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := ⟨fun _ => [], fun _ _ _ => rfl⟩
  order _ := 11
  prime_order _ := by decide
  Carrier _ := ZMod 11
  addCommGroup _ := inferInstance
  module _ := inferInstance
  generator _ := (1 : ZMod 11)
  card_carrier _ := by simp
  generator_ne_zero _ := by decide
  encode _ x := encNat x.val
  encode_injective _ := fun _ _ h => ZMod.val_injective 11 (encNat.injective h)
  add p := encNat ((Decoder.nat.decode p.2.1 + Decoder.nat.decode p.2.2) % 11)
  add_encode _ x y := by
    rw [Decoder.nat.decode_enc, Decoder.nat.decode_enc]
    simp [ZMod.val_add]
  smul p := encNat ((p.2.1 * Decoder.nat.decode p.2.2) % 11)
  smul_encode _ a x := by
    rw [Decoder.nat.decode_enc]
    simp [smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := ComputableInPolyTime.const 11
  computableInPolyTime_generator := ComputableInPolyTime.const (encNat 1)
  computableInPolyTime_add := computableInPolyTime_add11
  computableInPolyTime_smul := computableInPolyTime_smul11

/-- Concrete prime-order `11` pairing-group family (`G₁ = G₂ = GT = ZMod 11`, pairing
`e(x, y) = x * y`) witnessing non-vacuity of `PairingGroupFamily`, `qfeFEOfFamily_correct`, and
`qfe_not_adaptive_ind_qfe_cpa`. -/
@[expose] def concretePairingGroupFamily11 : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator
    concretePrimeOrderGroupFamily11
    concretePrimeOrderGroupFamily11.self
    concretePrimeOrderGroupFamily11.self
    (fun _ (x y : ZMod 11) => x * y)
    (fun _ α β => by
      change (α * 1) * (β * 1) = (α * β) * 1
      ring)
    (fun p => encNat ((Decoder.nat.decode p.2.1 * Decoder.nat.decode p.2.2) % 11))
    (fun _ x y => by
      dsimp only [concretePrimeOrderGroupFamily11, PrimeOrderGroupFamily.self] at x y ⊢
      rw [Decoder.nat.decode_enc, Decoder.nat.decode_enc, ZMod.val_mul])
    computableInPolyTime_pair11

/-- **Joint standing-hypothesis non-vacuity witness** on `concretePairingGroupFamily11` (`q = 11`,
`n = 2`, `B_x = B_y = B_f = 1`, where `2 * n^2 * B_f * B_x * B_y = 8 < 11`):
1. The Section 2.2 QFE scheme satisfies full `FE.Correct` on `qfeFunctionality 2 1 1 1`.
2. At every security parameter `sec`, `qfeKeyPairingAttack concretePairingGroupFamily11 2 4 0`
   achieves exact distinguishing advantage `100 / 121` (`= (10 / 11)^2`).
3. `AdaptiveINDQFECPA concretePairingGroupFamily11 (fun _ => PMF.pure ()) 2 1 1 1` is false. -/
theorem concretePairingGroupFamily11_qfe_correct_and_broken :
    (qfeFEOfFamily concretePairingGroupFamily11 () 2 1 1 1).Correct (qfeFunctionality 2 1 1 1) ∧
    (∀ sec : ℕ, Game.advantage
      (qfeSelectiveGame concretePairingGroupFamily11 (fun _ => PMF.pure ()) 2 1 1 1
        (qfeKeyPairingAttack concretePairingGroupFamily11 2 4 0) false sec)
      (qfeSelectiveGame concretePairingGroupFamily11 (fun _ => PMF.pure ()) 2 1 1 1
        (qfeKeyPairingAttack concretePairingGroupFamily11 2 4 0) true sec) = 100 / 121) ∧
    ¬ AdaptiveINDQFECPA concretePairingGroupFamily11 (fun _ => PMF.pure ()) 2 1 1 1 := by
  have hord : concretePairingGroupFamily11.G₀.order () = 11 := rfl
  refine ⟨qfeFEOfFamily_correct concretePairingGroupFamily11 () 2 1 1 1 (by rw [hord]; norm_num),
    ?_, ?_⟩
  · intro sec
    have hbound : ∀ d : concretePairingGroupFamily11.G₀.Desc,
        ∀ x : concretePairingGroupFamily11.G₁.Carrier d,
        (concretePairingGroupFamily11.G₁.encode d x).length ≤
          4 * ((concretePairingGroupFamily11.G₀.encDesc d).length + 1) ^ 0 := by
      intro d x
      dsimp only [concretePairingGroupFamily11, concretePrimeOrderGroupFamily11,
        PairingGroupFamily.ofSmulGenerator, PrimeOrderGroupFamily.self] at d x ⊢
      have hlt : x.val < 11 := ZMod.val_lt x
      have hlen : (encNat x.val).length ≤ 4 := by
        have h : x.val < 2 ^ 4 := by omega
        simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr h
      simpa using hlen
    rw [qfeSelectiveGame_keyPairingAttack_false concretePairingGroupFamily11
      (fun _ => PMF.pure ()) (by omega) (by omega) (by omega) hbound sec,
      Game.advantage_pure_false_left]
    dsimp only [Game.succProbability]
    rw [qfeSelectiveGame_keyPairingAttack_true_prob concretePairingGroupFamily11
      (fun _ => PMF.pure ()) (by omega) (by omega) (by omega) hbound sec]
    have htsum : (∑' d : Unit,
        PMF.pure () d * ((((concretePairingGroupFamily11.G₀.order d - 1 : ℕ) : ℝ≥0∞) /
          (concretePairingGroupFamily11.G₀.order d : ℝ≥0∞)) ^ 2)) =
        (((10 : ℕ) : ℝ≥0∞) / (11 : ℝ≥0∞)) ^ 2 := by
      rw [tsum_fintype, Fintype.sum_unique]
      simp [hord]
    change (∑' d : Unit,
        PMF.pure () d * ((((concretePairingGroupFamily11.G₀.order d - 1 : ℕ) : ℝ≥0∞) /
          (concretePairingGroupFamily11.G₀.order d : ℝ≥0∞)) ^ 2)).toNNReal = 100 / 121
    rw [htsum, ENNReal.toNNReal_pow, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast,
      ENNReal.toNNReal_ofNat]
    norm_num
  · exact qfe_not_adaptive_ind_qfe_cpa concretePairingGroupFamily11 (fun _ => PMF.pure ())
      (by omega) (by omega) (by omega)

end Papers.arxiv_2204_05136
