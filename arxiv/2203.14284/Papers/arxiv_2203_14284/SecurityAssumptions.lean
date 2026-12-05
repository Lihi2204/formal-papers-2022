module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allon Adir, Ehud Aharoni, Nir Drucker, Eyal
   Kushnir, Ramy Masalha, Michael Mirkin, Omri Soceanu, "Privacy-preserving record linkage using
   local sensitive hash and private set intersection", arXiv:2203.14284,
   https://arxiv.org/abs/2203.14284, DOI: https://doi.org/10.1007/978-3-031-16815-4_22. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.Finset.Image
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Diffie–Hellman Security Assumptions (Appendix A) and DH-PSI (Section 2.3)

Formalizes Appendix A (`app:secdef`, `main.tex:708-734`: DDH, CDH, and One-More-DH) and
Section 2.3 (`sec:psi`, Fig. `fig:dhpsi`, `main.tex:425-456`: one-side and mutual DH-PSI) of
Adir et al., *Privacy-preserving record linkage using local sensitive hash and private set
intersection* (`arXiv:2203.14284`).

DDH, CDH, and Discrete Logarithm directly reference `CslibFrontier`'s canonical definitions over
`Cslib.Crypto.PrimeOrderGroupFamily` (`Cslib.Crypto.PrimeOrderGroupFamily.{DDH,CDH,DiscreteLog}`).
One-More-DH (OMDH, `main.tex:727-734`) is formalized in the same word-oracle PPT framework
(`Cslib.Crypto.DecodablePrimeOrderGroupFamily`, `IsOraclePPTOn`, `IsPPTOn`) and shown to imply
`WordCDH`, `CDH`, and `DiscreteLog`.

## Main definitions

* `Papers.arxiv_2203_14284.DDH`, `Papers.arxiv_2203_14284.CDH`,
  `Papers.arxiv_2203_14284.DiscreteLog`: Appendix A Diffie–Hellman assumptions referencing
  `Cslib.Crypto.PrimeOrderGroupFamily`.
* `Papers.arxiv_2203_14284.cdhWordOracle`, `Papers.arxiv_2203_14284.OMDHAdversary`,
  `Papers.arxiv_2203_14284.omdhWordGame`, `Papers.arxiv_2203_14284.OMDH`: Appendix A
  One-More-DH (`main.tex:727-734`).
* `Papers.arxiv_2203_14284.dhPsiRound1`, `Papers.arxiv_2203_14284.dhPsiRound2`,
  `Papers.arxiv_2203_14284.dhPsiOutput`, `Papers.arxiv_2203_14284.mutualDhPsiReceiverOutput`:
  one-side and mutual Diffie–Hellman PSI (`fig:dhpsi`, `main.tex:430-453`).

## Main results

* `Papers.arxiv_2203_14284.ddh_implies_cdh`, `Papers.arxiv_2203_14284.cdh_implies_discreteLog`:
  upstream DH implication chain.
* `Papers.arxiv_2203_14284.OMDH.wordCDH`, `Papers.arxiv_2203_14284.OMDH.cdh`,
  `Papers.arxiv_2203_14284.OMDH.discreteLog`: OMDH implies WordCDH, CDH, and DiscreteLog.
* `Papers.arxiv_2203_14284.dhPsi_correct`, `Papers.arxiv_2203_14284.dhPsi_card_eq`,
  `Papers.arxiv_2203_14284.mutualDhPsi_correct`: correctness of one-side and mutual DH-PSI.
* `Papers.arxiv_2203_14284.dhPsi_nonvacuous`: concrete finite-group DH-PSI witness.
-/

public section

namespace Papers.arxiv_2203_14284

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Appendix A: DDH, CDH, DiscreteLog, and One-More-DH (OMDH) -/

section AppendixA

/-- **Definition DDH** (Appendix A, `main.tex:710-717`): the Decisional Diffie–Hellman assumption
over a prime-order group family `F`, directly referencing `Cslib.Crypto.PrimeOrderGroupFamily.DDH`.
-/
public abbrev DDH (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) : Prop :=
  F.DDH setup

/-- **Definition CDH** (Appendix A, `main.tex:719-725`): the Computational Diffie–Hellman
assumption over a prime-order group family `F`, directly referencing
`Cslib.Crypto.PrimeOrderGroupFamily.CDH`. -/
public abbrev CDH (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) : Prop :=
  F.CDH setup

/-- The Discrete Logarithm assumption over a prime-order group family `F`, directly referencing
`Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`. -/
public abbrev DiscreteLog (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) : Prop :=
  F.DiscreteLog setup

/-- DDH implies CDH when the supported group orders have a negligible inverse lower bound. -/
theorem ddh_implies_cdh {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : DDH F setup) {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n ↦ (1 / m n : ℝ≥0)) :
    CDH F setup :=
  hDDH.cdh hm0 hm hinv

/-- CDH implies Discrete Logarithm. -/
theorem cdh_implies_discreteLog {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hCDH : CDH F setup) :
    DiscreteLog F setup :=
  hCDH.discreteLog

/-- The word-level static-Diffie–Hellman oracle $h \mapsto h^a$ (`CDH_{g, g^a}`,
`main.tex:728`): on a canonical group-element encoding `F.encode d h`, returns
`F.encode d (a • h)`; malformed inputs return the empty word. -/
def cdhWordOracle (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (a : ZMod (F.order d))
    (w : List Bool) : List Bool :=
  if F.isElem (d, w) then
    match F.decode d w with
    | some h => F.encode d (a • h)
    | none => []
  else []

theorem cdhWordOracle_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a : ZMod (F.order d)) (h : F.Carrier d) :
    cdhWordOracle F d a (F.encode d h) = F.encode d (a • h) := by
  simp [cdhWordOracle, F.decode_encode]

/-- Encoding for Stage 1 inputs `(n, d, g^a)` of an OMDH adversary. -/
public abbrev encOMDHStage1Input (F : PrimeOrderGroupFamily) :
    (ℕ × F.Desc × List Bool) ↪ List Bool :=
  encPair encUnary (encPair F.encDesc encBits)

/-- Encoding for Stage 2 inputs `(n, d, g^a, state, r)` of an OMDH adversary. -/
public abbrev encOMDHStage2Input (F : PrimeOrderGroupFamily) :
    (ℕ × F.Desc × List Bool × List Bool × List Bool) ↪ List Bool :=
  encPair encUnary (encPair F.encDesc (encPair encBits (encPair encBits encBits)))

/-- A two-stage One-More-DH adversary (`main.tex:727-734`): Stage 1 receives `(1^n, d, g^a)` with
oracle access to `CDH_{g, g^a}` and outputs a state word `st`; after all oracle queries terminate,
the challenge oracle samples a random challenge `r ∈ G`, and Stage 2 outputs a guess for `r^a`
without further `CDH_{g, g^a}` queries. -/
@[ext] structure OMDHAdversary (F : PrimeOrderGroupFamily) where
  /-- Pre-challenge oracle-aided stage interacting with `CDH_{g, g^a}`. -/
  stage1 : ℕ × F.Desc × List Bool → WordOracleComp Unit (List Bool)
  /-- Post-challenge stage receiving the state and fresh challenge `r ← C()`. -/
  stage2 : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp (List Bool)

/-- An `OMDHAdversary` is PPT when Stage 1 is uniform strict oracle-PPT and Stage 2 is uniform
strict PPT. -/
def OMDHAdversary.IsPPT {F : PrimeOrderGroupFamily} (A : OMDHAdversary F) : Prop :=
  IsOraclePPTOn (encOMDHStage1Input F) encBits A.stage1 ∧
  IsPPTOn (encOMDHStage2Input F) encBits A.stage2

/-- The word-level One-More-DH experiment (`main.tex:727-734`): draw `d ← setup n` and uniform
`a : ZMod (F.order d)`, run `A.stage1` against `cdhWordOracle F d a`, then sample an independent
challenge `r : ZMod (F.order d)` giving challenge element `r • g`, and accept iff `A.stage2`
outputs `F.encode d ((a * r) • g)`. -/
noncomputable def omdhWordGame (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (A : OMDHAdversary F.toPrimeOrderGroupFamily) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d ↦ do
    let a ← $ᵗ ZMod (F.order d)
    let st ← (A.stage1 (n, d, F.encode d (a • F.generator d))).run
      fun req ↦ pure (cdhWordOracle F d a req.2)
    let r ← $ᵗ ZMod (F.order d)
    let guess ← A.stage2
      (n, d, F.encode d (a • F.generator d), st, F.encode d (r • F.generator d))
    return decide (guess = F.encode d ((a * r) • F.generator d))

/-- **Definition One-More-DH (OMDH)** (Appendix A, `main.tex:727-734`): the OMDH problem is hard
over `F` with setup `setup` if every PPT two-stage OMDH adversary wins `omdhWordGame` with
negligible probability. -/
def OMDH (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) : Prop :=
  ∀ A : OMDHAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
    Negligible fun n ↦ Game.succProbability (omdhWordGame F setup A n)

/-- **OMDH implies WordCDH**: any closed word-level CDH adversary lifts to an OMDH adversary making
zero `CDH_{g, g^a}` oracle queries in Stage 1 and solving the challenge in Stage 2. -/
theorem OMDH.wordCDH {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (h : OMDH F setup) : F.toPrimeOrderGroupFamily.WordCDH setup := by
  intro adversary hA
  let A : OMDHAdversary F.toPrimeOrderGroupFamily :=
    { stage1 := fun _ ↦ pure []
      stage2 := fun x ↦ adversary x.1 (x.2.1, x.2.2.1, x.2.2.2.2) }
  have h1 : IsOraclePPTOn (encOMDHStage1Input F.toPrimeOrderGroupFamily) encBits A.stage1 :=
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.isOraclePPTOn
  have hproj : ComputableInPolyTime
      (fun x : ℕ × F.Desc × List Bool × List Bool × List Bool ↦
        (x.1, x.2.1, x.2.2.1, x.2.2.2.2))
      (encOMDHStage2Input F.toPrimeOrderGroupFamily)
      F.toPrimeOrderGroupFamily.encWordCDHInput := by
    have hn : ComputableInPolyTime
        (fun x : ℕ × F.Desc × List Bool × List Bool × List Bool ↦ x.1)
        (encOMDHStage2Input F.toPrimeOrderGroupFamily) encUnary :=
      ComputableInPolyTime.fst _ _
    have hrest := ComputableInPolyTime.snd encUnary
      (encPair F.encDesc (encPair encBits (encPair encBits encBits)))
    have hd : ComputableInPolyTime
        (fun x : ℕ × F.Desc × List Bool × List Bool × List Bool ↦ x.2.1)
        (encOMDHStage2Input F.toPrimeOrderGroupFamily) F.encDesc :=
      (ComputableInPolyTime.fst _ _).comp hrest
    have hrest2 := (ComputableInPolyTime.snd F.encDesc
      (encPair encBits (encPair encBits encBits))).comp hrest
    have hu : ComputableInPolyTime
        (fun x : ℕ × F.Desc × List Bool × List Bool × List Bool ↦ x.2.2.1)
        (encOMDHStage2Input F.toPrimeOrderGroupFamily) encBits :=
      (ComputableInPolyTime.fst _ _).comp hrest2
    have hrest3 := (ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp hrest2
    have hr : ComputableInPolyTime
        (fun x : ℕ × F.Desc × List Bool × List Bool × List Bool ↦ x.2.2.2.2)
        (encOMDHStage2Input F.toPrimeOrderGroupFamily) encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp hrest3
    exact hn.prod (hd.prod (hu.prod hr))
  have h2 : IsPPTOn (encOMDHStage2Input F.toPrimeOrderGroupFamily) encBits A.stage2 :=
    hA.preprocess hproj
  refine (h A ⟨h1, h2⟩).congr fun n ↦ congrArg Game.succProbability ?_
  simp only [omdhWordGame, PrimeOrderGroupFamily.cdhWordGame, A,
    ProbOracleComp.run_pure, pure_bind]

/-- **OMDH implies CDH**. -/
theorem OMDH.cdh {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (h : OMDH F setup) : CDH F.toPrimeOrderGroupFamily setup :=
  h.wordCDH.cdh

/-- **OMDH implies Discrete Logarithm**. -/
theorem OMDH.discreteLog {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (h : OMDH F setup) : DiscreteLog F.toPrimeOrderGroupFamily setup :=
  h.cdh.discreteLog

end AppendixA

/-! ### Section 2.3: One-side and mutual DH-PSI (`fig:dhpsi`) -/

section DHPSI

variable {α G : Type*} [DecidableEq G] [AddCommGroup G] {q : ℕ} [Module (ZMod q) G]

/-- Round 1 of one-side DH-PSI (`fig:dhpsi`, `main.tex:435`): sender $P_s$ hashes and masks
its set $D_s$ as $D_s' = \{sk_s \cdot H(s) \mid s \in D_s\}$ (written additively). -/
def dhPsiRound1 (H : α → G) (sk_s : ZMod q) (D_s : Finset α) : Finset G :=
  D_s.image fun s ↦ sk_s • H s

/-- Round 2 of one-side DH-PSI (`fig:dhpsi`, `main.tex:439-440`): receiver $P_r$ returns
$(D_r', D_s'')$ where $D_r' = \{sk_r \cdot H(r) \mid r \in D_r\}$ and
$D_s'' = \{sk_r \cdot s' \mid s' \in D_s'\}$. -/
def dhPsiRound2 (H : α → G) (sk_r : ZMod q) (D_r : Finset α) (D_s' : Finset G) :
    Finset G × Finset G :=
  (D_r.image fun r ↦ sk_r • H r, D_s'.image fun s' ↦ sk_r • s')

/-- Final output of one-side DH-PSI (`fig:dhpsi`, `main.tex:444-445`): sender $P_s$ computes
$D_r'' = \{sk_s \cdot r' \mid r' \in D_r'\}$ and outputs $D_s'' \cap D_r''$. -/
def dhPsiOutput (sk_s : ZMod q) (D_r' D_s'' : Finset G) : Finset G :=
  D_s'' ∩ (D_r'.image fun r' ↦ sk_s • r')

/-- Receiver output in the mutual DH-PSI variant (`main.tex:453`): after receiving $D_r''$,
$P_r$ computes $D_s'' \cap D_r''$. -/
def mutualDhPsiReceiverOutput (D_s'' D_r'' : Finset G) : Finset G :=
  D_s'' ∩ D_r''

/-- **Correctness of one-side DH-PSI** (`fig:dhpsi`, `main.tex:430-449`): in any prime-order
group (`[Fact q.Prime]`), for nonzero secret keys `sk_s, sk_r : ZMod q` and a hash function `H`
injective on `D_s ∪ D_r`, the output $D_s'' \cap D_r''$ equals the encrypted intersection
$\{(sk_s \cdot sk_r) \cdot H(x) \mid x \in D_s \cap D_r\}$. -/
theorem dhPsi_correct [DecidableEq α] [Fact q.Prime]
    {H : α → G} {sk_s sk_r : ZMod q} {D_s D_r : Finset α}
    (hsk_s : sk_s ≠ 0) (hsk_r : sk_r ≠ 0)
    (hH : Set.InjOn H (D_s ∪ D_r : Finset α)) :
    let r2 := dhPsiRound2 H sk_r D_r (dhPsiRound1 H sk_s D_s)
    dhPsiOutput sk_s r2.1 r2.2 = (D_s ∩ D_r).image fun x ↦ (sk_s * sk_r) • H x := by
  intro r2
  have hprod : sk_s * sk_r ≠ 0 := mul_ne_zero hsk_s hsk_r
  ext y
  simp only [r2, dhPsiOutput, dhPsiRound2, dhPsiRound1, Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨⟨s', ⟨s, hs, rfl⟩, rfl⟩, ⟨r', ⟨r, hr, rfl⟩, heq⟩⟩
    have hsmul : (sk_s * sk_r) • H s = (sk_s * sk_r) • H r := by
      calc (sk_s * sk_r) • H s = (sk_r * sk_s) • H s := by rw [mul_comm]
        _ = sk_r • (sk_s • H s) := mul_smul sk_r sk_s (H s)
        _ = sk_s • (sk_r • H r) := heq.symm
        _ = (sk_s * sk_r) • H r := (mul_smul sk_s sk_r (H r)).symm
    have hHeq : H s = H r := smul_right_injective G hprod hsmul
    have hsr : s = r := hH (Finset.mem_coe.2 (Finset.mem_union_left _ hs))
      (Finset.mem_coe.2 (Finset.mem_union_right _ hr)) hHeq
    subst hsr
    refine ⟨s, ⟨hs, hr⟩, ?_⟩
    rw [mul_comm, mul_smul]
  · rintro ⟨x, ⟨hx_s, hx_r⟩, rfl⟩
    refine ⟨⟨sk_s • H x, ⟨x, hx_s, rfl⟩, ?_⟩, ⟨sk_r • H x, ⟨x, hx_r, rfl⟩, ?_⟩⟩
    · rw [← mul_smul, mul_comm]
    · rw [← mul_smul]

/-- **Cardinality preservation of DH-PSI**: under the hypotheses of `dhPsi_correct`, the output
set $D_s'' \cap D_r''$ has exact cardinality $|D_s \cap D_r|$. -/
theorem dhPsi_card_eq [DecidableEq α] [Fact q.Prime]
    {H : α → G} {sk_s sk_r : ZMod q} {D_s D_r : Finset α}
    (hsk_s : sk_s ≠ 0) (hsk_r : sk_r ≠ 0)
    (hH : Set.InjOn H (D_s ∪ D_r : Finset α)) :
    let r2 := dhPsiRound2 H sk_r D_r (dhPsiRound1 H sk_s D_s)
    (dhPsiOutput sk_s r2.1 r2.2).card = (D_s ∩ D_r).card := by
  intro r2
  rw [dhPsi_correct hsk_s hsk_r hH]
  refine Finset.card_image_of_injOn fun x hx y hy heq ↦ ?_
  have hprod : sk_s * sk_r ≠ 0 := mul_ne_zero hsk_s hsk_r
  have hHeq : H x = H y := smul_right_injective G hprod heq
  exact hH (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_inter.1 hx).1))
    (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_inter.1 hy).1)) hHeq

/-- **Correctness of mutual DH-PSI** (`main.tex:453`): both parties recover the exact same
encrypted intersection $\{(sk_s \cdot sk_r) \cdot H(x) \mid x \in D_s \cap D_r\}$. -/
theorem mutualDhPsi_correct [DecidableEq α] [Fact q.Prime]
    {H : α → G} {sk_s sk_r : ZMod q} {D_s D_r : Finset α}
    (hsk_s : sk_s ≠ 0) (hsk_r : sk_r ≠ 0)
    (hH : Set.InjOn H (D_s ∪ D_r : Finset α)) :
    let r2 := dhPsiRound2 H sk_r D_r (dhPsiRound1 H sk_s D_s)
    let D_r'' := r2.1.image fun r' ↦ sk_s • r'
    mutualDhPsiReceiverOutput r2.2 D_r'' = (D_s ∩ D_r).image fun x ↦ (sk_s * sk_r) • H x :=
  dhPsi_correct hsk_s hsk_r hH

/-- Non-vacuity witness for `dhPsi_correct` over the prime-order group `ZMod 7`. -/
theorem dhPsi_nonvacuous :
    let D_s : Finset (ZMod 7) := {1, 2, 4}
    let D_r : Finset (ZMod 7) := {2, 3, 4}
    let r2 := dhPsiRound2 (q := 7) id 5 D_r (dhPsiRound1 (q := 7) id 3 D_s)
    dhPsiOutput (q := 7) 3 r2.1 r2.2 = (D_s ∩ D_r).image (fun x : ZMod 7 ↦ (3 * 5 : ZMod 7) • x) ∧
      (dhPsiOutput (q := 7) 3 r2.1 r2.2).card = 2 := by
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have h5 : (5 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨dhPsi_correct (q := 7) (H := id) h3 h5 (fun _ _ _ _ h ↦ h), ?_⟩
  rw [dhPsi_card_eq (q := 7) (H := id) h3 h5 (fun _ _ _ _ h ↦ h)]
  decide

end DHPSI

end Papers.arxiv_2203_14284
