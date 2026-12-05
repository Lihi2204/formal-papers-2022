module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Sober, Max Kobelt, Giulia Scaffino,
   Dominik Kaaser, Stefan Schulte, "Distributed Key Generation with Smart Contracts using
   zk-SNARKs", arXiv:2212.10324, https://arxiv.org/abs/2212.10324, DOI:
   https://doi.org/10.1145/3555776.3577677. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import Papers.arxiv_2212_10324.EncryptionAndAlgorithms
public import Papers.arxiv_2212_10324.FeldmanVSS
public import Papers.arxiv_2212_10324.ThresholdsAndProtocol

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2212.10324`)

This module constructs concrete, non-degenerate, unconditional intended-domain witnesses over
the prime field `ZMod 7` with generator `G = 3 ≠ 0` and `n = 4` participants (the smallest
evaluated committee size in `main.tex:457`, Figures 1–3), threshold `t = dkgThreshold 4 = 3`
(degree-2 polynomials), minimum qualified quorum `dkgMinQualified 4 = 3`, and collateral `100`.

These witnesses establish joint satisfiability of the hypotheses of every headline theorem in
`FeldmanVSS`, `EncryptionAndAlgorithms`, and `ThresholdsAndProtocol`, across:
1. an all-honest 4-party `zkDKG` run (`witness_honest_zkDKG_run`),
2. a false dispute against an honest dealer resolved via `stepJustify` with false-disputer
   exclusion and slashing (`witness_false_dispute_honest_dealer_justifies`),
3. a dishonest dealer submitting a corrupted share that cannot be justified and is excluded and
   slashed while the remaining 3 honest dealers complete `zkDKG`
   (`witness_dishonest_dealer_excluded_and_slashed`), and
4. the worst-case `minQualified = n` abort boundary (`witness_worst_case_abort`).

## Main results

- `Papers.arxiv_2212_10324.witness_honest_zkDKG_run`
- `Papers.arxiv_2212_10324.witness_false_dispute_honest_dealer_justifies`
- `Papers.arxiv_2212_10324.witness_dishonest_dealer_excluded_and_slashed`
- `Papers.arxiv_2212_10324.witness_worst_case_abort`
-/

public section

namespace Papers.arxiv_2212_10324

open Cslib.Crypto.Protocols.SecretSharing.Shamir

private inductive ConcreteDigest where
  | commits (c : List (ZMod 7))
  | justify (d : ConcreteDigest) (pk pkd : ZMod 7) (pt enc : ZMod 7)
  | shares (s : List (ZMod 7))
  deriving DecidableEq

private def concretePrim :
    CircuitPrimitives (ZMod 7) (ZMod 7) (List (ZMod 7)) ConcreteDigest where
  compress := id
  hashCommits := ConcreteDigest.commits
  hashJustifyPublic := fun (d, pk, pkd, pt, enc) => ConcreteDigest.justify d pk pkd pt enc
  hashSharedKey := fun (k, c0) => k + 2 * c0 + 1

private theorem concretePrim_compress_inj : Function.Injective concretePrim.compress :=
  Function.injective_id

private theorem concretePrim_hashCommits_inj : Function.Injective concretePrim.hashCommits := by
  intro a b h
  cases h
  rfl

private theorem concretePrim_hashJustifyPublic_inj :
    Function.Injective concretePrim.hashJustifyPublic := by
  intro a b h
  rcases a with ⟨d₁, pk₁, pkd₁, pt₁, enc₁⟩
  rcases b with ⟨d₂, pk₂, pkd₂, pt₂, enc₂⟩
  cases h
  rfl

private def concreteGen : ZMod 7 := 3

private theorem concreteGen_ne_zero : concreteGen ≠ 0 := by
  decide

private theorem concretePoint_injective :
    Function.Injective (fun i : Fin 4 => (i.val + 1 : ZMod 7)) := by
  decide

private theorem concretePoint_nonzero :
    ∀ i : Fin 4, (i.val + 1 : ZMod 7) ≠ 0 := by
  decide

private def concreteParams (_h7 : Fact (Nat.Prime 7)) : Params (ZMod 7) (Fin 4) where
  threshold := 2
  threshold_lt_card := by decide
  point := fun i => (i.val + 1 : ZMod 7)
  point_injective := concretePoint_injective
  point_nonzero := concretePoint_nonzero

private def concreteSk : Fin 4 → ZMod 7 := ![1, 2, 3, 4]

private def concreteSec : Fin 4 → ZMod 7 := ![1, 2, 1, 2]

private def concreteTail (h7 : Fact (Nat.Prime 7)) : Fin 4 → Randomness (concreteParams h7) :=
  ![![1, 2], ![2, 1], ![3, 1], ![1, 3]]

private def concreteJustifySystem (h7 : Fact (Nat.Prime 7)) :
    ProofSystem (JustifyStatement ConcreteDigest) (JustifyWitness (ZMod 7) (ZMod 7))
      (JustifyWitness (ZMod 7) (ZMod 7)) where
  prove _ w := w
  verify stmt w :=
    decide
      (w.commits ≠ [] ∧
        w.sk • concreteGen = w.pk ∧
        stmt.publicHash =
          concretePrim.justifyPublicHash w.commits w.pk w.pkDisputer w.evalPoint w.encShare ∧
        (concretePrim.decryptShare w.sk w.pkDisputer (w.commits.headD 0) w.encShare) •
            concreteGen =
          evalPubPolyHorner w.evalPoint w.commits)

private theorem concreteJustifySystem_complete (h7 : Fact (Nat.Prime 7)) :
    (concreteJustifySystem h7).Complete (justifyRelation concretePrim concreteGen) := by
  rw [ProofSystem.complete_iff]
  intro stmt w hw
  rw [justifyRelation_iff] at hw
  unfold concreteJustifySystem
  simp only [decide_eq_true_eq]
  exact hw

private theorem concreteJustifySystem_sound (h7 : Fact (Nat.Prime 7)) :
    (concreteJustifySystem h7).Sound (justifyRelation concretePrim concreteGen) := by
  rw [ProofSystem.sound_iff]
  intro stmt w hw
  unfold concreteJustifySystem at hw
  simp only [decide_eq_true_eq] at hw
  exact ⟨w, (justifyRelation_iff concretePrim concreteGen stmt w).mpr hw⟩

private def concreteDeriveSystem :
    ProofSystem (DeriveStatement (ZMod 7) ConcreteDigest) (DeriveWitness (ZMod 7))
      (DeriveWitness (ZMod 7)) where
  prove _ w := w
  verify stmt w :=
    decide
      (stmt.publicHash = concretePrim.hashCommits (concretePrim.compress w.coef) ∧
        stmt.pk = derivePublicKey w.coef)

private theorem concreteDeriveSystem_complete :
    concreteDeriveSystem.Complete (deriveRelation concretePrim) := by
  rw [ProofSystem.complete_iff]
  intro stmt w hw
  rw [deriveRelation_iff] at hw
  unfold concreteDeriveSystem
  simp only [decide_eq_true_eq]
  exact hw

private theorem concreteDeriveSystem_sound :
    concreteDeriveSystem.Sound (deriveRelation concretePrim) := by
  rw [ProofSystem.sound_iff]
  intro stmt w hw
  unfold concreteDeriveSystem at hw
  simp only [decide_eq_true_eq] at hw
  exact ⟨w, (deriveRelation_iff concretePrim stmt w).mpr hw⟩

private def concreteConfig (h7 : Fact (Nat.Prime 7)) (minQual : ℕ) :
    ContractConfig (ZMod 7) (ZMod 7) (List (ZMod 7)) ConcreteDigest
      (JustifyWitness (ZMod 7) (ZMod 7)) (DeriveWitness (ZMod 7)) 4 where
  threshold := dkgThreshold 4
  minQualified := minQual
  collateral := 100
  disputeGracePeriod := 10
  pk := fun i => concreteSk i • concreteGen
  evalPoint := (concreteParams h7).point
  prim := concretePrim
  hashShares := ConcreteDigest.shares
  justifySystem := concreteJustifySystem h7
  deriveSystem := concreteDeriveSystem

private noncomputable def concreteCommits (h7 : Fact (Nat.Prime 7)) (i : Fin 4) :
    Fin ((concreteParams h7).threshold + 1) → ZMod 7 :=
  feldmanCommitments concreteGen (concreteSec i) (concreteTail h7 i)

private noncomputable def concreteShares (h7 : Fact (Nat.Prime 7)) (i j : Fin 4) : ZMod 7 :=
  share (concreteParams h7) (concreteTail h7 i) (concreteSec i) j

private noncomputable def concreteEncShares (h7 : Fact (Nat.Prime 7)) (i : Fin 4) :
    List (ZMod 7) :=
  (List.finRange 4).filter (· ≠ i) |>.map fun j =>
    concretePrim.encryptShare (concreteSk i) (concreteSk j • concreteGen)
      ((List.ofFn (concreteCommits h7 i)).headD 0) (concreteShares h7 i j)

private noncomputable def concreteSubmission (h7 : Fact (Nat.Prime 7)) (i : Fin 4) :
    ShareSubmission (ZMod 7) ConcreteDigest where
  c0 := (List.ofFn (concreteCommits h7 i)).headD 0
  commitHash := concretePrim.hashCommits
    (concretePrim.compress (List.ofFn (concreteCommits h7 i)))
  sharesHash := ConcreteDigest.shares (concreteEncShares h7 i)

private theorem concreteSubmission_c0 (h7 : Fact (Nat.Prime 7)) (i : Fin 4) :
    (concreteSubmission h7 i).c0 = concreteCommits h7 i 0 := by
  simp [concreteSubmission, List.ofFn_succ]

private theorem dkgThreshold_four : dkgThreshold 4 = 3 := by
  rw [dkgThreshold_eq]

private theorem dkgMinQualified_four : dkgMinQualified 4 = 3 := by
  rw [dkgMinQualified_eq]

private theorem concreteSum_mul_gen_ne_zero :
    (concreteSec 0 + concreteSec 1 + concreteSec 2 + concreteSec 3) * concreteGen ≠ 0 := by
  decide

/-- **Joint Non-Vacuity Witness 1 (All-Honest 4-Party `zkDKG` Execution)**:
instantiates `zkDKG_end_to_end_correctness` on a non-degenerate 4-party degree-2 protocol over
`ZMod 7` (`G = 3 ≠ 0`, `t = 3`, `q_min = 3`, `collateral = 100`), producing a nonzero derived
public key matching all 4 honest dealers' secrets and preserving all collaterals. -/
theorem witness_honest_zkDKG_run :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (E : Type) (_ : AddCommGroup E) (_ : Module F E)
      (G : E) (_ : G ≠ 0)
      (Comp Digest JProof DProof : Type)
      (cfg : ContractConfig F E Comp Digest JProof DProof 4)
      (params : Params F (Fin 4))
      (st st' : ContractState E Digest 4) (pk : E) (proof : DProof)
      (C : Fin 4 → Fin (params.threshold + 1) → E)
      (shares : Fin 4 → Fin 4 → F),
      params.threshold + 1 = cfg.threshold ∧
      cfg.threshold = dkgThreshold 4 ∧
      cfg.minQualified = dkgMinQualified 4 ∧
      cfg.threshold ≤ cfg.minQualified ∧
      cfg.deriveSystem.Sound (deriveRelation cfg.prim) ∧
      Function.Injective cfg.prim.compress ∧
      Function.Injective cfg.prim.hashCommits ∧
      stepDerive cfg st pk proof = some st' ∧
      qualifiedSet st = Finset.univ ∧
      (∀ i ∈ qualifiedSet st,
        ∃ sub : ShareSubmission E Digest, st.submissions i = some sub ∧ sub.c0 = C i 0) ∧
      (∀ i ∈ qualifiedSet st, ∀ j : (Finset.univ : Finset (Fin 4)),
        feldmanVerify G (C i) (params.point j) (shares i j)) ∧
      st'.phase = .completed ∧
      st'.derivedPK = some pk ∧
      pk ≠ 0 := by
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  let cfg := concreteConfig h7 (dkgMinQualified 4)
  let st : ContractState (ZMod 7) ConcreteDigest 4 :=
    { phase := .keyDerivation
      now := 20
      submissions := fun i => some (concreteSubmission h7 i)
      activeDispute := fun _ => none
      excluded := fun _ => false
      collateralHeld := fun _ => 100
      derivedPK := none }
  let pk : ZMod 7 := derivePublicKey (effectiveFirstCommits st)
  let proof : DeriveWitness (ZMod 7) := ⟨effectiveFirstCommits st⟩
  let st' : ContractState (ZMod 7) ConcreteDigest 4 :=
    { st with
      phase := .completed
      derivedPK := some pk
      collateralHeld := fun i => if st.excluded i then 0 else st.collateralHeld i }
  have hQ : qualifiedSet st = Finset.univ := by
    ext i
    rw [mem_qualifiedSet_iff]
    simp [st]
  have hquorum : cfg.minQualified ≤ (qualifiedSet st).card := by
    rw [hQ]
    change dkgMinQualified 4 ≤ (Finset.univ : Finset (Fin 4)).card
    rw [dkgMinQualified_four]
    decide
  have hverDer : cfg.deriveSystem.verify
      ⟨cfg.prim.hashCommits (cfg.prim.compress (effectiveFirstCommits st)), pk⟩ proof = true :=
    (ProofSystem.complete_iff _ _).mp concreteDeriveSystem_complete _ proof
      (derive_complete cfg.prim (effectiveFirstCommits st))
  have hstep : stepDerive cfg st pk proof = some st' :=
    stepDerive_eq_some cfg st pk proof rfl hquorum hverDer
  have hc0 : ∀ i ∈ qualifiedSet st,
      ∃ sub : ShareSubmission (ZMod 7) ConcreteDigest,
        st.submissions i = some sub ∧ sub.c0 = concreteCommits h7 i 0 := by
    intro i _
    exact ⟨concreteSubmission h7 i, rfl, concreteSubmission_c0 h7 i⟩
  have hverShares : ∀ i ∈ qualifiedSet st, ∀ j : (Finset.univ : Finset (Fin 4)),
      feldmanVerify concreteGen (concreteCommits h7 i) ((concreteParams h7).point j)
        (concreteShares h7 i j) := by
    intro i _ j
    exact feldman_verify_complete (concreteParams h7) concreteGen (concreteSec i)
      (concreteTail h7 i) j
  have htEq : (concreteParams h7).threshold + 1 = cfg.threshold := by
    change 2 + 1 = dkgThreshold 4
    rw [dkgThreshold_four]
  have hle : cfg.threshold ≤ cfg.minQualified := dkgThreshold_le_dkgMinQualified 4
  have hcor := zkDKG_end_to_end_correctness cfg (concreteParams h7) concreteGen htEq hle
    concreteDeriveSystem_sound concretePrim_compress_inj concretePrim_hashCommits_inj
    st st' pk proof hstep (concreteCommits h7) hc0 (concreteShares h7)
    (authorized_univ (concreteParams h7)) hverShares
  have hpkNe : pk ≠ 0 := by
    rw [hcor.2.2.1, hQ]
    have hsum : dkgPublicKey (Finset.univ : Finset (Fin 4)) (concreteCommits h7) =
        dkgAggSecret (Finset.univ : Finset (Fin 4)) concreteSec • concreteGen :=
      dkgPublicKey_eq_aggSecret_smul concreteGen Finset.univ concreteSec (concreteTail h7)
    rw [hsum, dkgAggSecret_eq_sum, smul_eq_mul, Fin.sum_univ_four]
    simpa [add_assoc] using concreteSum_mul_gen_ne_zero
  exact ⟨ZMod 7, inferInstance, inferInstance, ZMod 7, inferInstance, inferInstance,
    concreteGen, concreteGen_ne_zero, List (ZMod 7), ConcreteDigest,
    JustifyWitness (ZMod 7) (ZMod 7), DeriveWitness (ZMod 7), cfg, concreteParams h7,
    st, st', pk, proof, concreteCommits h7, concreteShares h7,
    htEq, rfl, rfl, hle, concreteDeriveSystem_sound, concretePrim_compress_inj,
    concretePrim_hashCommits_inj, hstep, hQ, hc0, hverShares, rfl, rfl, hpkNe⟩

/-- **Joint Non-Vacuity Witness 2 (False Dispute Resolved by Honest Dealer)**:
instantiates `honest_dealer_justify_succeeds` on our 4-party `ZMod 7` setup: participant `1`
wrongly disputes honest dealer `0`, dealer `0` justifies via `stepJustify` (clearing the
dispute and excluding participant `1`), and `stepEnterKeyDerivation` enters `.keyDerivation`
with 3 qualified participants (`{0, 2, 3}`). -/
theorem witness_false_dispute_honest_dealer_justifies :
    ∃ (F : Type) (_ : Field F)
      (E : Type) (_ : AddCommGroup E) (_ : Module F E)
      (G : E) (_ : G ≠ 0)
      (Comp Digest JProof DProof : Type)
      (cfg : ContractConfig F E Comp Digest JProof DProof 4)
      (st stJust stKD : ContractState E Digest 4)
      (encShare : F) (proof : JProof),
      st.phase = .dispute ∧
      st.activeDispute 0 = some ⟨1, 10⟩ ∧
      stepJustify cfg st 0 encShare proof = some stJust ∧
      stJust.activeDispute 0 = none ∧
      stJust.excluded 0 = false ∧
      stJust.excluded 1 = true ∧
      stepEnterKeyDerivation cfg stJust = some stKD ∧
      stKD.phase = .keyDerivation ∧
      (qualifiedSet stKD).card = 3 := by
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  let cfg := concreteConfig h7 (dkgMinQualified 4)
  let st : ContractState (ZMod 7) ConcreteDigest 4 :=
    { phase := .dispute
      now := 5
      submissions := fun i => some (concreteSubmission h7 i)
      activeDispute := Function.update (fun _ => none) 0 (some ⟨1, 10⟩)
      excluded := fun _ => false
      collateralHeld := fun _ => 100
      derivedPK := none }
  have hdisp : st.activeDispute 0 = some ⟨1, 10⟩ := by simp [st]
  have hsub : st.submissions 0 = some (concreteSubmission h7 0) := rfl
  have htime : st.now ≤ 10 := by change 5 ≤ 10; omega
  have hjust := honest_dealer_justify_succeeds cfg (concreteParams h7) concreteGen
    (concreteJustifySystem_complete h7) (fun _ => rfl) st 0 1 (concreteSk 0) rfl
    (concreteSec 0) (concreteTail h7 0) rfl 10 hdisp htime (concreteSubmission h7 0) hsub rfl
  obtain ⟨stJust, hstepJust, hcleared, hexcl1, hkeep0⟩ := hjust
  let commits0 := List.ofFn (feldmanCommitments concreteGen (concreteSec 0) (concreteTail h7 0))
  let encShare := cfg.prim.encryptShare (concreteSk 0) (cfg.pk 1) (commits0.headD 0)
    (share (concreteParams h7) (concreteTail h7 0) (concreteSec 0) 1)
  let stmt : JustifyStatement ConcreteDigest :=
    ⟨onChainJustifyHash cfg (concreteSubmission h7 0) 0 1 encShare⟩
  let wit : JustifyWitness (ZMod 7) (ZMod 7) :=
    ⟨commits0, concreteSk 0, cfg.pk 0, cfg.pk 1, cfg.evalPoint 1, encShare⟩
  let proof := cfg.justifySystem.prove stmt wit
  have hexcl0 : stJust.excluded 0 = false := hkeep0 (by decide)
  have hstJustEq : stJust =
      { st with
        activeDispute := Function.update st.activeDispute 0 none
        excluded := Function.update st.excluded 1 true } :=
    stepJustify_eq_some_iff cfg st stJust 0 encShare proof ⟨1, 10⟩ (concreteSubmission h7 0)
      hdisp hsub hstepJust
  let excl' : Fin 4 → Bool := fun i =>
    stJust.excluded i || (stJust.activeDispute i).isSome || (stJust.submissions i).isNone
  have hexcl' : excl' = Function.update (fun _ => false) 1 true := by
    funext i
    dsimp only [excl']
    rw [hstJustEq]
    fin_cases i <;> simp [st]
  let stKD : ContractState (ZMod 7) ConcreteDigest 4 :=
    { stJust with
      phase := .keyDerivation
      activeDispute := fun _ => none
      excluded := excl' }
  have hQcard : (qualifiedSet stKD).card = 3 := by
    have hQeq : qualifiedSet stKD = {0, 2, 3} := by
      ext i
      rw [mem_qualifiedSet_iff]
      have hsubI : (stKD.submissions i).isSome = true := by
        change (stJust.submissions i).isSome = true
        rw [hstJustEq]
        rfl
      have hexclI : stKD.excluded i = Function.update (fun _ => false) 1 true i := by
        change excl' i = _
        rw [hexcl']
      rw [hsubI, hexclI]
      fin_cases i <;> simp
    rw [hQeq]
    decide
  have hp : stJust.phase = .dispute := by rw [hstJustEq]
  have hq : cfg.minQualified ≤ (qualifiedSet
      { stJust with activeDispute := fun _ => none, excluded := excl' }).card := by
    have hqEq : qualifiedSet { stJust with activeDispute := fun _ => none, excluded := excl' } =
        qualifiedSet stKD := by
      ext i
      rw [mem_qualifiedSet_iff, mem_qualifiedSet_iff]
    rw [hqEq, hQcard]
    change dkgMinQualified 4 ≤ 3
    rw [dkgMinQualified_four]
  have hstepKD : stepEnterKeyDerivation cfg stJust = some stKD :=
    stepEnterKeyDerivation_eq_keyDerivation cfg stJust hp hq
  exact ⟨ZMod 7, inferInstance, ZMod 7, inferInstance, inferInstance,
    concreteGen, concreteGen_ne_zero, List (ZMod 7), ConcreteDigest,
    JustifyWitness (ZMod 7) (ZMod 7), DeriveWitness (ZMod 7), cfg,
    st, stJust, stKD, encShare, proof, rfl, hdisp, hstepJust, hcleared, hexcl0, hexcl1,
    hstepKD, rfl, hQcard⟩

/-- **Joint Non-Vacuity Witness 3 (Dishonest Dealer Cannot Justify & Is Excluded/Slashed)**:
instantiates `dishonest_dealer_justify_fails` and `stepEnterKeyDerivation_excludes_unresolved`
on our 4-party `ZMod 7` setup: dealer `3` sends a corrupted encrypted share (`+ 1`) to
participant `0`, no justification proof succeeds, and entering Key Derivation excludes dealer
`3` and zeroes its effective first commitment while preserving the 3-party quorum. -/
theorem witness_dishonest_dealer_excluded_and_slashed :
    ∃ (F : Type) (_ : Field F)
      (E : Type) (_ : AddCommGroup E) (_ : Module F E)
      (G : E) (_ : G ≠ 0)
      (Comp Digest JProof DProof : Type)
      (cfg : ContractConfig F E Comp Digest JProof DProof 4)
      (st stKD stDone : ContractState E Digest 4)
      (badEncShare : F) (pk : E) (dProof : DProof),
      st.phase = .dispute ∧
      st.activeDispute 3 = some ⟨0, 10⟩ ∧
      (∀ proof : JProof, stepJustify cfg st 3 badEncShare proof = none) ∧
      stepEnterKeyDerivation cfg st = some stKD ∧
      stKD.phase = .keyDerivation ∧
      stKD.excluded 3 = true ∧
      effectiveFirstCommit stKD 3 = 0 ∧
      stepDerive cfg stKD pk dProof = some stDone ∧
      stDone.phase = .completed ∧
      stDone.collateralHeld 3 = 0 ∧
      stDone.collateralHeld 0 = 100 := by
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  let cfg := concreteConfig h7 (dkgMinQualified 4)
  let commits3 := List.ofFn (concreteCommits h7 3)
  let badEncShare : ZMod 7 :=
    cfg.prim.encryptShare (concreteSk 3) (cfg.pk 0) (commits3.headD 0)
      (concreteShares h7 3 0 + 1)
  let st : ContractState (ZMod 7) ConcreteDigest 4 :=
    { phase := .dispute
      now := 5
      submissions := fun i => some (concreteSubmission h7 i)
      activeDispute := Function.update (fun _ => none) 3 (some ⟨0, 10⟩)
      excluded := fun _ => false
      collateralHeld := fun _ => 100
      derivedPK := none }
  have hdisp : st.activeDispute 3 = some ⟨0, 10⟩ := by simp [st]
  have hinvalid :
      (cfg.prim.decryptShare (concreteSk 0) (concreteSk 3 • concreteGen)
          (commits3.headD 0) badEncShare) • concreteGen ≠
        evalPubPolyHorner (cfg.evalPoint 0) commits3 := by
    have hdec :
        cfg.prim.decryptShare (concreteSk 0) (concreteSk 3 • concreteGen)
          (commits3.headD 0) badEncShare = concreteShares h7 3 0 + 1 := by
      exact decryptShare_encryptShare cfg.prim concreteGen (concreteSk 3) (concreteSk 0)
        (commits3.headD 0) (concreteShares h7 3 0 + 1)
    rw [hdec]
    have hgood : concreteShares h7 3 0 • concreteGen =
        evalPubPolyHorner (cfg.evalPoint 0) commits3 := by
      have hv := (feldmanVerify_iff concreteGen (concreteCommits h7 3)
        ((concreteParams h7).point 0) (concreteShares h7 3 0)).mp
        (feldman_verify_complete (concreteParams h7) concreteGen (concreteSec 3)
          (concreteTail h7 3) 0)
      rw [hv]
      exact (evalPubPolyHorner_ofFn_eq_evalPublicPoly (concreteCommits h7 3)
        ((concreteParams h7).point 0)).symm
    rw [← hgood, add_smul, one_smul]
    intro heq
    exact concreteGen_ne_zero (add_left_cancel (heq.trans (add_zero _).symm))
  have hnoJust : ∀ proof : JustifyWitness (ZMod 7) (ZMod 7),
      stepJustify cfg st 3 badEncShare proof = none := fun proof =>
    dishonest_dealer_justify_fails cfg concreteGen_ne_zero (concreteJustifySystem_sound h7)
      concretePrim_compress_inj concretePrim_hashCommits_inj concretePrim_hashJustifyPublic_inj
      st 3 0 (concreteSk 3) (concreteSk 0) rfl rfl 10 hdisp (concreteSubmission h7 3) rfl
      commits3 rfl badEncShare hinvalid proof
  let excl' : Fin 4 → Bool := fun i =>
    st.excluded i || (st.activeDispute i).isSome || (st.submissions i).isNone
  have hexcl' : excl' = Function.update (fun _ => false) 3 true := by
    funext i
    fin_cases i <;> simp [excl', st]
  let stKD : ContractState (ZMod 7) ConcreteDigest 4 :=
    { st with
      phase := .keyDerivation
      activeDispute := fun _ => none
      excluded := excl' }
  have hQeq : qualifiedSet stKD = {0, 1, 2} := by
    ext i
    rw [mem_qualifiedSet_iff]
    have hexclI : stKD.excluded i = Function.update (fun _ => false) 3 true i := by
      change excl' i = _
      rw [hexcl']
    rw [hexclI]
    fin_cases i <;> simp [stKD, st]
  have hQcard : (qualifiedSet stKD).card = 3 := by
    rw [hQeq]
    decide
  have hq : cfg.minQualified ≤ (qualifiedSet
      { st with activeDispute := fun _ => none, excluded := excl' }).card := by
    have hqEq : qualifiedSet { st with activeDispute := fun _ => none, excluded := excl' } =
        qualifiedSet stKD := by
      ext i
      rw [mem_qualifiedSet_iff, mem_qualifiedSet_iff]
    rw [hqEq, hQcard]
    change dkgMinQualified 4 ≤ 3
    rw [dkgMinQualified_four]
  have hstepKD : stepEnterKeyDerivation cfg st = some stKD :=
    stepEnterKeyDerivation_eq_keyDerivation cfg st rfl hq
  have hexcl3 := stepEnterKeyDerivation_excludes_unresolved cfg st stKD 3 ⟨0, 10⟩ hdisp hstepKD
  let pk : ZMod 7 := derivePublicKey (effectiveFirstCommits stKD)
  let dProof : DeriveWitness (ZMod 7) := ⟨effectiveFirstCommits stKD⟩
  let stDone : ContractState (ZMod 7) ConcreteDigest 4 :=
    { stKD with
      phase := .completed
      derivedPK := some pk
      collateralHeld := fun i => if stKD.excluded i then 0 else stKD.collateralHeld i }
  have hqKD : cfg.minQualified ≤ (qualifiedSet stKD).card := by
    rw [hQcard]
    change dkgMinQualified 4 ≤ 3
    rw [dkgMinQualified_four]
  have hverDer : cfg.deriveSystem.verify
      ⟨cfg.prim.hashCommits (cfg.prim.compress (effectiveFirstCommits stKD)), pk⟩ dProof = true :=
    (ProofSystem.complete_iff _ _).mp concreteDeriveSystem_complete _ dProof
      (derive_complete cfg.prim (effectiveFirstCommits stKD))
  have hstepDone : stepDerive cfg stKD pk dProof = some stDone :=
    stepDerive_eq_some cfg stKD pk dProof rfl hqKD hverDer
  have hcol := stepDerive_collateral cfg stKD stDone pk dProof hstepDone
  have hcol3 : stDone.collateralHeld 3 = 0 := hcol.2 3 hexcl3.1
  have hcol0 : stDone.collateralHeld 0 = 100 := by
    have h0false : stKD.excluded 0 = false := by
      change excl' 0 = false
      rw [hexcl']
      rfl
    exact hcol.1 0 h0false
  exact ⟨ZMod 7, inferInstance, ZMod 7, inferInstance, inferInstance,
    concreteGen, concreteGen_ne_zero, List (ZMod 7), ConcreteDigest,
    JustifyWitness (ZMod 7) (ZMod 7), DeriveWitness (ZMod 7), cfg,
    st, stKD, stDone, badEncShare, pk, dProof, rfl, hdisp, hnoJust, hstepKD, rfl,
    hexcl3.1, hexcl3.2, hstepDone, rfl, hcol3, hcol0⟩

/-- **Joint Non-Vacuity Witness 4 (Worst-Case Abort When `minQualified = n`)**:
instantiates `stepEnterKeyDerivation_aborts_of_worst_case` on our 4-party `ZMod 7` setup with
`minQualified = 4` and a single unresolved dispute, producing `st'.phase = .aborted`. -/
theorem witness_worst_case_abort :
    ∃ (F : Type) (_ : Field F)
      (E : Type) (_ : AddCommGroup E) (_ : Module F E)
      (Comp Digest JProof DProof : Type)
      (cfg : ContractConfig F E Comp Digest JProof DProof 4)
      (st st' : ContractState E Digest 4),
      cfg.minQualified = 4 ∧
      st.phase = .dispute ∧
      st.activeDispute 3 = some ⟨0, 10⟩ ∧
      stepEnterKeyDerivation cfg st = some st' ∧
      st'.phase = .aborted := by
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  let cfg := concreteConfig h7 4
  let st : ContractState (ZMod 7) ConcreteDigest 4 :=
    { phase := .dispute
      now := 15
      submissions := fun i => some (concreteSubmission h7 i)
      activeDispute := Function.update (fun _ => none) 3 (some ⟨0, 10⟩)
      excluded := fun _ => false
      collateralHeld := fun _ => 100
      derivedPK := none }
  have hdisp : st.activeDispute 3 = some ⟨0, 10⟩ := by simp [st]
  let excl' : Fin 4 → Bool := fun i =>
    st.excluded i || (st.activeDispute i).isSome || (st.submissions i).isNone
  have hexcl' : excl' = Function.update (fun _ => false) 3 true := by
    funext i
    fin_cases i <;> simp [excl', st]
  let st' : ContractState (ZMod 7) ConcreteDigest 4 :=
    { st with
      phase := .aborted
      activeDispute := fun _ => none
      excluded := excl'
      collateralHeld := fun i => if excl' i then 0 else st.collateralHeld i }
  have hnotq : ¬ cfg.minQualified ≤ (qualifiedSet
      { st with activeDispute := fun _ => none, excluded := excl' }).card := by
    have hQeq : qualifiedSet { st with activeDispute := fun _ => none, excluded := excl' } =
        {0, 1, 2} := by
      ext i
      rw [mem_qualifiedSet_iff]
      have hexclI : excl' i = Function.update (fun _ => false) 3 true i := by rw [hexcl']
      change excl' i = false ∧ (st.submissions i).isSome = true ↔ _
      rw [hexclI]
      fin_cases i <;> simp [st]
    rw [hQeq]
    change ¬ (4 ≤ ({0, 1, 2} : Finset (Fin 4)).card)
    decide
  have hstep : stepEnterKeyDerivation cfg st = some st' :=
    stepEnterKeyDerivation_eq_aborted cfg st rfl hnotq
  have habort : st'.phase = .aborted :=
    stepEnterKeyDerivation_aborts_of_worst_case cfg rfl st st' 3
      (Or.inr (Or.inl (by simp [hdisp]))) hstep
  exact ⟨ZMod 7, inferInstance, ZMod 7, inferInstance, inferInstance,
    List (ZMod 7), ConcreteDigest, JustifyWitness (ZMod 7) (ZMod 7), DeriveWitness (ZMod 7),
    cfg, st, st', rfl, rfl, hdisp, hstep, habort⟩

end Papers.arxiv_2212_10324
