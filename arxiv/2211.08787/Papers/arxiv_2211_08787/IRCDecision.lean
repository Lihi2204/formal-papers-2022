module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Max Philip Stachon, "On
   Minimization and Learning of Deterministic $ω$-Automata in the Presence of Don't Care Words",
   arXiv:2211.08787, https://arxiv.org/abs/2211.08787, DOI: https://doi.org/10.46298/fi.10322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08787.Defs
public import Papers.arxiv_2211_08787.Congruence
public import Papers.arxiv_2211_08787.Encodings
public import Papers.arxiv_2211_08787.PriorityOracle
public import Papers.arxiv_2211_08787.PriorityOptimization
public import Papers.arxiv_2211_08787.DCongruenceQuotient
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Deciding Informative $D$-Congruence in Polynomial Time (Section 4)

Formalizes Theorem `thm:decide-IRCD` (`main.tex:377-396`) and its $D = \emptyset$ Corollary
(`main.tex:400-402`) of Löding & Stachon (`arXiv:2211.08787`).

## Main definitions

* `FinDBA.toBuchiOn`, `FinDCA.toDCAOn`: alphabet-recast semantic realizations for `FinDBA`/`FinDCA`.
* `constructInIP`, `decideInIP`, `constructInIB`, `decideInIB`, `constructInIC`, `decideInIC`:
  polynomial-time constructors and deciders for $\mathbb{IP}(D)$, $\mathbb{IB}(D)$, and
  $\mathbb{IC}(D)$.
* `emptyFinDPA`, `constructInIP₀`, `decideInIP₀`, `constructInIB₀`, `decideInIB₀`,
  `constructInIC₀`, `decideInIC₀`: specializations to $D = \emptyset$ ($\mathbb{IP}$,
  $\mathbb{IB}$, $\mathbb{IC}$).

## Main results

* `constructInIP_spec`, `decideInIP_eq_true_iff`, `constructInIB_spec`, `decideInIB_eq_true_iff`,
  `constructInIC_spec`, `decideInIC_eq_true_iff` and their `ComputableInPolyTime` certificates
  (`thm:decide-IRCD`).
* `constructInIP₀_spec`, `constructInIB₀_spec`, `constructInIC₀_spec`,
  `computableInPolyTime_constructInIP₀`, `computableInPolyTime_constructInIB₀`,
  `computableInPolyTime_constructInIC₀` (Corollary `main.tex:400-402`).
-/

public section

namespace Papers.arxiv_2211_08787

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Cslib.Complexity Set Turing.MultiTapeTM

/-! ### Alphabet-Recast Helpers & Quotient Criteria -/

section QuotientCriteria

/-- Semantic alphabet-recast helper for `FinDBA`. -/
@[expose]
def FinDBA.toBuchiOn (B : FinDBA) (hB : B.WellFormed) {k : ℕ} (hk : k = B.toTS.numSymbols) :
    DA.Buchi (Fin B.toTS.numStates) (Fin k) where
  toDA := B.toTS.toDAOn (FinDBA.wellFormed_iff.1 hB).1 hk
  accept := { q | B.accept.getD q.1 false = true }

/-- Semantic alphabet-recast helper for `FinDCA`. -/
@[expose]
def FinDCA.toDCAOn (B : FinDCA) (hB : B.WellFormed) {k : ℕ} (hk : k = B.toTS.numSymbols) :
    DCA (Fin B.toTS.numStates) (Fin k) where
  toDA := B.toTS.toDAOn (FinDCA.wellFormed_iff.1 hB).1 hk
  accept := { q | B.accept.getD q.1 false = true }

private theorem dEquiv_of_inIP_on_quotient {Q' : Type*} {Alph : Type*} [Finite Q']
    {D L : ωLanguage Alph} (hD : HasTrivialRightCongruence D)
    {T' : DA Q' Alph} (hinf : HasInformativeDCongruence D hD T' L) :
    InIP D hD L ↔ ∃ c' : Q' → ℕ, DEquiv D (language (DPA.mk T' c')) L := by
  classical
  obtain ⟨eQ⟩ := hasInformativeDCongruence_iso_iff.1 hinf
  constructor
  · intro hIP
    obtain ⟨n, B, hBL, hBinf⟩ := inIP_iff.1 hIP
    obtain ⟨eB⟩ := hasInformativeDCongruence_iso_iff.1 hBinf
    let eBL := dCongruenceDAIsoOfDEquiv hD hBL
    let iso : DAIso T' B.toDA := eQ.trans (eBL.symm.trans eB.symm)
    refine ⟨fun q => B.prio (iso.toEquiv q), ?_⟩
    have hlang : language (DPA.mk T' fun q => B.prio (iso.toEquiv q)) = language B := by
      apply SetLike.ext; intro α
      rw [DPA.mem_language_iff, DPA.mem_language_iff]
      have hinf_eq : (B.run α).infOcc = iso.toEquiv '' (T'.run α).infOcc :=
        iso.toHom.infOcc_run_eq α
      change (∃ m, Even m ∧
        (∃ q ∈ (T'.run α).infOcc, B.prio (iso.toEquiv q) = m) ∧
        (∀ q ∈ (T'.run α).infOcc, B.prio (iso.toEquiv q) ≤ m)) ↔ _
      rw [hinf_eq]
      constructor
      · rintro ⟨m, hme, ⟨q, hq, hqm⟩, hle⟩
        refine ⟨m, hme, ⟨iso.toEquiv q, ⟨q, hq, rfl⟩, hqm⟩, ?_⟩
        rintro _ ⟨r, hr, rfl⟩; exact hle r hr
      · rintro ⟨m, hme, ⟨_, ⟨q, hq, rfl⟩, hqm⟩, hle⟩
        exact ⟨m, hme, ⟨q, hq, hqm⟩, fun r hr => hle (iso.toEquiv r) ⟨r, hr, rfl⟩⟩
    rwa [hlang]
  · rintro ⟨c', hdeq⟩
    let _ := Fintype.ofFinite Q'
    let eqv : Q' ≃ Fin (Fintype.card Q') := Fintype.equivFin Q'
    let B : DPA (Fin (Fintype.card Q')) Alph := dpaEquivMap (DPA.mk T' c') eqv
    refine inIP_iff.2 ⟨Fintype.card Q', B, ?_, ?_⟩
    · rwa [language_dpaEquivMap]
    · have hBL : DEquiv D (language B) L := by rwa [language_dpaEquivMap]
      have e1 : DAIso B.toDA T' := (daEquivMapIso T' eqv).symm
      exact hasInformativeDCongruence_iso_iff.2
        ⟨e1.trans (eQ.trans (dCongruenceDAIsoOfDEquiv hD hBL).symm)⟩

private theorem dEquiv_of_inIB_on_quotient {Q' : Type*} {Alph : Type*} [Finite Q']
    {D L : ωLanguage Alph} (hD : HasTrivialRightCongruence D)
    {T' : DA Q' Alph} (hinf : HasInformativeDCongruence D hD T' L) :
    InIB D hD L ↔ ∃ F : Set Q', DEquiv D (language (DA.Buchi.mk T' F)) L := by
  classical
  obtain ⟨eQ⟩ := hasInformativeDCongruence_iso_iff.1 hinf
  constructor
  · intro hIB
    obtain ⟨n, B, hBL, hBinf⟩ := inIB_iff.1 hIB
    obtain ⟨eB⟩ := hasInformativeDCongruence_iso_iff.1 hBinf
    let eBL := dCongruenceDAIsoOfDEquiv hD hBL
    let iso : DAIso T' B.toDA := eQ.trans (eBL.symm.trans eB.symm)
    refine ⟨iso.toEquiv ⁻¹' B.accept, ?_⟩
    have hlang : language (DA.Buchi.mk T' (iso.toEquiv ⁻¹' B.accept)) = language B := by
      apply SetLike.ext; intro α
      rw [buchi_mem_language_iff_infOcc, buchi_mem_language_iff_infOcc]
      have hinf_eq : (B.run α).infOcc = iso.toEquiv '' (T'.run α).infOcc :=
        iso.toHom.infOcc_run_eq α
      change ((T'.run α).infOcc ∩ iso.toEquiv ⁻¹' B.accept).Nonempty ↔ _
      rw [hinf_eq]
      constructor
      · rintro ⟨q, hq, hqF⟩; exact ⟨iso.toEquiv q, ⟨q, hq, rfl⟩, hqF⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, hqF⟩; exact ⟨q, hq, hqF⟩
    rwa [hlang]
  · rintro ⟨F, hdeq⟩
    let _ := Fintype.ofFinite Q'
    let eqv : Q' ≃ Fin (Fintype.card Q') := Fintype.equivFin Q'
    let B : DA.Buchi (Fin (Fintype.card Q')) Alph := buchiEquivMap (DA.Buchi.mk T' F) eqv
    refine inIB_iff.2 ⟨Fintype.card Q', B, ?_, ?_⟩
    · rwa [language_buchiEquivMap]
    · have hBL : DEquiv D (language B) L := by rwa [language_buchiEquivMap]
      have e1 : DAIso B.toDA T' := (daEquivMapIso T' eqv).symm
      exact hasInformativeDCongruence_iso_iff.2
        ⟨e1.trans (eQ.trans (dCongruenceDAIsoOfDEquiv hD hBL).symm)⟩

private theorem dEquiv_of_inIC_on_quotient {Q' : Type*} {Alph : Type*} [Finite Q']
    {D L : ωLanguage Alph} (hD : HasTrivialRightCongruence D)
    {T' : DA Q' Alph} (hinf : HasInformativeDCongruence D hD T' L) :
    InIC D hD L ↔ ∃ F : Set Q', DEquiv D (language (DCA.mk T' F)) L := by
  classical
  obtain ⟨eQ⟩ := hasInformativeDCongruence_iso_iff.1 hinf
  constructor
  · intro hIC
    obtain ⟨n, B, hBL, hBinf⟩ := inIC_iff.1 hIC
    obtain ⟨eB⟩ := hasInformativeDCongruence_iso_iff.1 hBinf
    let eBL := dCongruenceDAIsoOfDEquiv hD hBL
    let iso : DAIso T' B.toDA := eQ.trans (eBL.symm.trans eB.symm)
    refine ⟨iso.toEquiv ⁻¹' B.accept, ?_⟩
    have hlang : language (DCA.mk T' (iso.toEquiv ⁻¹' B.accept)) = language B := by
      apply SetLike.ext; intro α
      rw [DCA.mem_language_iff, DCA.mem_language_iff]
      have hinf_eq : (B.run α).infOcc = iso.toEquiv '' (T'.run α).infOcc :=
        iso.toHom.infOcc_run_eq α
      change (T'.run α).infOcc ⊆ iso.toEquiv ⁻¹' B.accept ↔ _
      rw [hinf_eq]
      constructor
      · intro hsub; rintro _ ⟨q, hq, rfl⟩; exact hsub hq
      · intro hsub q hq; exact hsub ⟨q, hq, rfl⟩
    rwa [hlang]
  · rintro ⟨F, hdeq⟩
    let _ := Fintype.ofFinite Q'
    let eqv : Q' ≃ Fin (Fintype.card Q') := Fintype.equivFin Q'
    let B : DCA (Fin (Fintype.card Q')) Alph := dcaEquivMap (DCA.mk T' F) eqv
    refine inIC_iff.2 ⟨Fintype.card Q', B, ?_, ?_⟩
    · rwa [language_dcaEquivMap]
    · have hBL : DEquiv D (language B) L := by rwa [language_dcaEquivMap]
      have e1 : DAIso B.toDA T' := (daEquivMapIso T' eqv).symm
      exact hasInformativeDCongruence_iso_iff.2
        ⟨e1.trans (eQ.trans (dCongruenceDAIsoOfDEquiv hD hBL).symm)⟩

private theorem hasTrivialRightCongruence_toDPAOn {D : FinDPA} (hD : D.WellFormed)
    {k m : ℕ} (hk : k = D.toTS.numSymbols) (hm : m = D.toTS.numSymbols)
    (hDtriv : HasTrivialRightCongruence (language (D.toDPAOn hD hm))) :
    HasTrivialRightCongruence (language (D.toDPAOn hD hk)) := by
  have hkm : k = m := hk.trans hm.symm
  subst hkm
  exact hDtriv

private theorem deq_dpaOn_cast {A B D : FinDPA} (hA : A.WellFormed) (hB : B.WellFormed)
    (hD : D.WellFormed) {k m : ℕ} (hkm : k = m)
    {hkA : k = A.toTS.numSymbols} {hkB : k = B.toTS.numSymbols} {hkD : k = D.toTS.numSymbols}
    {hmA : m = A.toTS.numSymbols} {hmB : m = B.toTS.numSymbols} {hmD : m = D.toTS.numSymbols}
    (h : DEquiv (language (D.toDPAOn hD hkD))
      (language (B.toDPAOn hB hkB)) (language (A.toDPAOn hA hkA))) :
    DEquiv (language (D.toDPAOn hD hmD))
      (language (B.toDPAOn hB hmB)) (language (A.toDPAOn hA hmA)) := by
  subst hkm; exact h

private theorem deq_buchiOn_cast {A D : FinDPA} {B : FinDBA} (hA : A.WellFormed)
    (hB : B.WellFormed) (hD : D.WellFormed) {k m : ℕ} (hkm : k = m)
    {hkA : k = A.toTS.numSymbols} {hkB : k = B.toTS.numSymbols} {hkD : k = D.toTS.numSymbols}
    {hmA : m = A.toTS.numSymbols} {hmB : m = B.toTS.numSymbols} {hmD : m = D.toTS.numSymbols}
    (h : DEquiv (language (D.toDPAOn hD hkD))
      (language (B.toBuchiOn hB hkB)) (language (A.toDPAOn hA hkA))) :
    DEquiv (language (D.toDPAOn hD hmD))
      (language (B.toBuchiOn hB hmB)) (language (A.toDPAOn hA hmA)) := by
  subst hkm; exact h

private theorem deq_dcaOn_cast {A D : FinDPA} {B : FinDCA} (hA : A.WellFormed)
    (hB : B.WellFormed) (hD : D.WellFormed) {k m : ℕ} (hkm : k = m)
    {hkA : k = A.toTS.numSymbols} {hkB : k = B.toTS.numSymbols} {hkD : k = D.toTS.numSymbols}
    {hmA : m = A.toTS.numSymbols} {hmB : m = B.toTS.numSymbols} {hmD : m = D.toTS.numSymbols}
    (h : DEquiv (language (D.toDPAOn hD hkD))
      (language (B.toDCAOn hB hkB)) (language (A.toDPAOn hA hkA))) :
    DEquiv (language (D.toDPAOn hD hmD))
      (language (B.toDCAOn hB hmB)) (language (A.toDPAOn hA hmA)) := by
  subst hkm; exact h

private theorem deq_dpaMk_cast {A D : FinDPA} {Q : FinTS} (hA : A.WellFormed)
    (hQ : Q.WellFormed) (hD : D.WellFormed) {k m : ℕ} (hkm : k = m)
    {hkA : k = A.toTS.numSymbols} {hkQ : k = Q.numSymbols} {hkD : k = D.toTS.numSymbols}
    {hmA : m = A.toTS.numSymbols} {hmQ : m = Q.numSymbols} {hmD : m = D.toTS.numSymbols}
    {c : Fin Q.numStates → ℕ}
    (h : DEquiv (language (D.toDPAOn hD hkD))
      (language (DPA.mk (Q.toDAOn hQ hkQ) c)) (language (A.toDPAOn hA hkA))) :
    DEquiv (language (D.toDPAOn hD hmD))
      (language (DPA.mk (Q.toDAOn hQ hmQ) c)) (language (A.toDPAOn hA hmA)) := by
  subst hkm; exact h

private theorem deq_buchiMk_cast {A D : FinDPA} {Q : FinTS} (hA : A.WellFormed)
    (hQ : Q.WellFormed) (hD : D.WellFormed) {k m : ℕ} (hkm : k = m)
    {hkA : k = A.toTS.numSymbols} {hkQ : k = Q.numSymbols} {hkD : k = D.toTS.numSymbols}
    {hmA : m = A.toTS.numSymbols} {hmQ : m = Q.numSymbols} {hmD : m = D.toTS.numSymbols}
    {F : Set (Fin Q.numStates)}
    (h : DEquiv (language (D.toDPAOn hD hkD))
      (language (DA.Buchi.mk (Q.toDAOn hQ hkQ) F)) (language (A.toDPAOn hA hkA))) :
    DEquiv (language (D.toDPAOn hD hmD))
      (language (DA.Buchi.mk (Q.toDAOn hQ hmQ) F)) (language (A.toDPAOn hA hmA)) := by
  subst hkm; exact h

private theorem deq_dcaMk_cast {A D : FinDPA} {Q : FinTS} (hA : A.WellFormed)
    (hQ : Q.WellFormed) (hD : D.WellFormed) {k m : ℕ} (hkm : k = m)
    {hkA : k = A.toTS.numSymbols} {hkQ : k = Q.numSymbols} {hkD : k = D.toTS.numSymbols}
    {hmA : m = A.toTS.numSymbols} {hmQ : m = Q.numSymbols} {hmD : m = D.toTS.numSymbols}
    {F : Set (Fin Q.numStates)}
    (h : DEquiv (language (D.toDPAOn hD hkD))
      (language (DCA.mk (Q.toDAOn hQ hkQ) F)) (language (A.toDPAOn hA hkA))) :
    DEquiv (language (D.toDPAOn hD hmD))
      (language (DCA.mk (Q.toDAOn hQ hmQ) F)) (language (A.toDPAOn hA hmA)) := by
  subst hkm; exact h

private theorem inf_daOn_cast {A D : FinDPA} {Q : FinTS} (hA : A.WellFormed)
    (hQ : Q.WellFormed) (hD : D.WellFormed) {k m : ℕ} (hkm : k = m)
    {hkA : k = A.toTS.numSymbols} {hkQ : k = Q.numSymbols} {hkD : k = D.toTS.numSymbols}
    {hmA : m = A.toTS.numSymbols} {hmQ : m = Q.numSymbols} {hmD : m = D.toTS.numSymbols}
    {hDtrivK : HasTrivialRightCongruence (language (D.toDPAOn hD hkD))}
    {hDtrivM : HasTrivialRightCongruence (language (D.toDPAOn hD hmD))}
    (h : HasInformativeDCongruence (language (D.toDPAOn hD hkD)) hDtrivK
      (Q.toDAOn hQ hkQ) (language (A.toDPAOn hA hkA))) :
    HasInformativeDCongruence (language (D.toDPAOn hD hmD)) hDtrivM
      (Q.toDAOn hQ hmQ) (language (A.toDPAOn hA hmA)) := by
  subst hkm; exact h

end QuotientCriteria

/-! ### Theorem `thm:decide-IRCD` (`main.tex:377-396`) -/

section DecideIRCD

/-- Polynomial-time constructor for $\mathbb{IP}(D)$ (`thm:decide-IRCD`): given DPAs `(A, D)`,
returns `some B` where `B` is a DPA with informative $D$-congruence and $L(B) \equiv_D L(A)$ if
$L(A) \in \mathbb{IP}(D)$, and `none` otherwise. -/
@[expose]
def constructInIP (A D : FinDPA) : Option FinDPA :=
  let A' := reachFinDPA A
  let QTS := quotientTS A' D
  let QHom := quotientHom A' D
  (genDontCarePriorityOpt A' D QTS QHom).elim none fun c => some ⟨QTS, c⟩

/-- Polynomial-time decider for $L(A) \in \mathbb{IP}(D)$ (`thm:decide-IRCD`). -/
@[expose]
def decideInIP (A D : FinDPA) : Bool :=
  (constructInIP A D).isSome

/-- Polynomial-time constructor for $\mathbb{IB}(D)$ (`thm:decide-IRCD`): uses the exact
Subset-Parity-Oracle criterion $U_0(U_1(Q')) = \emptyset$ (`exists_consistent_buchi_iff`). -/
@[expose]
def constructInIB (A D : FinDPA) : Option FinDBA :=
  let A' := reachFinDPA A
  let QTS := quotientTS A' D
  let QHom := quotientHom A' D
  let u1 := subsetParityOracleAlg A' D QTS QHom true (List.range QTS.numStates)
  let u01 := subsetParityOracleAlg A' D QTS QHom false u1
  if u01.isEmpty then
    some ⟨QTS, (List.range QTS.numStates).map fun q => !(u1.contains q)⟩
  else none

/-- Polynomial-time decider for $L(A) \in \mathbb{IB}(D)$ (`thm:decide-IRCD`). -/
@[expose]
def decideInIB (A D : FinDPA) : Bool :=
  (constructInIB A D).isSome

/-- Polynomial-time constructor for $\mathbb{IC}(D)$ (`thm:decide-IRCD`): uses the exact
Subset-Parity-Oracle criterion $U_1(U_0(Q')) = \emptyset$ (`exists_consistent_coBuchi_iff`). -/
@[expose]
def constructInIC (A D : FinDPA) : Option FinDCA :=
  let A' := reachFinDPA A
  let QTS := quotientTS A' D
  let QHom := quotientHom A' D
  let u0 := subsetParityOracleAlg A' D QTS QHom false (List.range QTS.numStates)
  let u10 := subsetParityOracleAlg A' D QTS QHom true u0
  if u10.isEmpty then
    some ⟨QTS, (List.range QTS.numStates).map fun q => u0.contains q⟩
  else none

/-- Polynomial-time decider for $L(A) \in \mathbb{IC}(D)$ (`thm:decide-IRCD`). -/
@[expose]
def decideInIC (A D : FinDPA) : Bool :=
  (constructInIC A D).isSome

private theorem reach_quotient_setup {A D : FinDPA} (hA : A.WellFormed) (hD : D.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    (hDtriv : HasTrivialRightCongruence (language (D.toDPAOn hD hsymD))) :
    ∃ (hR : (reachFinDPA A).WellFormed)
      (hsymR : (reachFinDPA A).toTS.numSymbols = A.toTS.numSymbols)
      (hsymRD : (reachFinDPA A).toTS.numSymbols = D.toTS.numSymbols)
      (hDtrivR : HasTrivialRightCongruence (language (D.toDPAOn hD hsymRD)))
      (hQ : (quotientTS (reachFinDPA A) D).WellFormed)
      (hsymQ : (reachFinDPA A).toTS.numSymbols = (quotientTS (reachFinDPA A) D).numSymbols),
      language ((reachFinDPA A).toDPA hR) = language (A.toDPAOn hA hsymR) ∧
      FinHomWellFormed (reachFinDPA A).toTS (quotientTS (reachFinDPA A) D)
        (quotientHom (reachFinDPA A) D) ∧
      HasInformativeDCongruence (language (D.toDPAOn hD hsymRD)) hDtrivR
        ((quotientTS (reachFinDPA A) D).toDAOn hQ hsymQ)
        (language ((reachFinDPA A).toDPA hR)) := by
  obtain ⟨hR, hsymR, hRprops⟩ := reachFinDPA_props hA
  obtain ⟨hallR, hlangR⟩ := hRprops hR hsymR
  have hsymRD : (reachFinDPA A).toTS.numSymbols = D.toTS.numSymbols := hsymR.trans hsymD
  have hDtrivR : HasTrivialRightCongruence (language (D.toDPAOn hD hsymRD)) :=
    hasTrivialRightCongruence_toDPAOn hD hsymRD hsymD hDtriv
  obtain ⟨hQ, hsymQ, hhQ, hQinf⟩ := quotientTS_props hR hD hsymRD hDtrivR hallR
  exact ⟨hR, hsymR, hsymRD, hDtrivR, hQ, hsymQ, hlangR, hhQ, hQinf hQ hsymQ⟩

private theorem inf_quotient_on_A {A D : FinDPA} (hA : A.WellFormed) (hD : D.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    (hDtriv : HasTrivialRightCongruence (language (D.toDPAOn hD hsymD)))
    {hR : (reachFinDPA A).WellFormed} {hsymR : (reachFinDPA A).toTS.numSymbols = A.toTS.numSymbols}
    {hsymRD : (reachFinDPA A).toTS.numSymbols = D.toTS.numSymbols}
    {hDtrivR : HasTrivialRightCongruence (language (D.toDPAOn hD hsymRD))}
    {hQ : (quotientTS (reachFinDPA A) D).WellFormed}
    {hsymQ : (reachFinDPA A).toTS.numSymbols = (quotientTS (reachFinDPA A) D).numSymbols}
    (hsymB : A.toTS.numSymbols = (quotientTS (reachFinDPA A) D).numSymbols)
    (hlangR : language ((reachFinDPA A).toDPA hR) = language (A.toDPAOn hA hsymR))
    (hQinf : HasInformativeDCongruence (language (D.toDPAOn hD hsymRD)) hDtrivR
      ((quotientTS (reachFinDPA A) D).toDAOn hQ hsymQ) (language ((reachFinDPA A).toDPA hR))) :
    HasInformativeDCongruence (language (D.toDPAOn hD hsymD)) hDtriv
      ((quotientTS (reachFinDPA A) D).toDAOn hQ hsymB) (language (A.toDPA hA)) := by
  rw [← FinDPA.toDPAOn_rfl A hA]
  exact inf_daOn_cast hA hQ hD hsymR (hmQ := hsymB) (hlangR ▸ hQinf)

private theorem inf_transfer_of_dEquiv {Symbol State : Type*} {D L₁ L₂ : ωLanguage Symbol}
    {hD : HasTrivialRightCongruence D} {T : DA State Symbol}
    (hinf : HasInformativeDCongruence D hD T L₂) (hdeq : DEquiv D L₁ L₂) :
    HasInformativeDCongruence D hD T L₁ := by
  obtain ⟨eQ⟩ := hasInformativeDCongruence_iso_iff.1 hinf
  exact hasInformativeDCongruence_iso_iff.2 ⟨eQ.trans (dCongruenceDAIsoOfDEquiv hD hdeq).symm⟩

/-- **Theorem `thm:decide-IRCD` ($\mathbb{IP}(D)$ correctness, `main.tex:377-396`)**:
`constructInIP A D` returns `some B` iff $L(\mathcal{A}) \in \mathbb{IP}(L(\mathcal{D}))$, and
when `some B` is returned, `B` is well-formed over the same alphabet with informative
$D$-congruence and $L(\mathcal{B}) \equiv_D L(\mathcal{A})$. -/
theorem constructInIP_spec {A D : FinDPA} (hA : A.WellFormed) (hD : D.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    (hDtriv : HasTrivialRightCongruence (language (D.toDPAOn hD hsymD))) :
    (∀ B, constructInIP A D = some B →
      B.WellFormed ∧ A.toTS.numSymbols = B.toTS.numSymbols ∧
      ∀ (hB : B.WellFormed) (hsymB : A.toTS.numSymbols = B.toTS.numSymbols),
        DEquiv (language (D.toDPAOn hD hsymD))
          (language (B.toDPAOn hB hsymB)) (language (A.toDPA hA)) ∧
        HasInformativeDCongruence (language (D.toDPAOn hD hsymD)) hDtriv
          (B.toDPAOn hB hsymB).toDA (language (B.toDPAOn hB hsymB))) ∧
    (constructInIP A D = none →
      ¬ InIP (language (D.toDPAOn hD hsymD)) hDtriv (language (A.toDPA hA))) := by
  obtain ⟨hR, hsymR, hsymRD, _, hQ, hsymQ, hlangR, hhQ, hQinf⟩ :=
    reach_quotient_setup hA hD hsymD hDtriv
  have hspec := genDontCarePriorityOpt_spec hR hD hQ hsymRD hsymQ hhQ
  have hsymQA : A.toTS.numSymbols = (quotientTS (reachFinDPA A) D).numSymbols :=
    hsymR.symm.trans hsymQ
  constructor
  · intro B hBsome
    dsimp only [constructInIP] at hBsome
    cases hopt : genDontCarePriorityOpt (reachFinDPA A) D (quotientTS (reachFinDPA A) D)
        (quotientHom (reachFinDPA A) D) with
    | none => simp [hopt] at hBsome
    | some cList =>
      simp only [hopt, Option.elim_some, Option.some.injEq] at hBsome
      subst hBsome
      obtain ⟨hlen, hdeqR, _⟩ := hspec.1 cList hopt
      have hBwf : (FinDPA.mk (quotientTS (reachFinDPA A) D) cList).WellFormed :=
        FinDPA.wellFormed_iff.2 ⟨hQ, hlen⟩
      refine ⟨hBwf, hsymQA, fun hB hsymB => ?_⟩
      have hdeqA : DEquiv (language (D.toDPAOn hD hsymD))
          (language ((FinDPA.mk (quotientTS (reachFinDPA A) D) cList).toDPAOn hB hsymB))
          (language (A.toDPA hA)) := by
        rw [← FinDPA.toDPAOn_rfl A hA]
        exact deq_dpaOn_cast hA hB hD hsymR (hlangR ▸ hdeqR)
      exact ⟨hdeqA, inf_transfer_of_dEquiv
        (inf_quotient_on_A hA hD hsymD hDtriv hsymB hlangR hQinf) hdeqA⟩
  · intro hnone hIP
    dsimp only [constructInIP] at hnone
    cases hopt : genDontCarePriorityOpt (reachFinDPA A) D (quotientTS (reachFinDPA A) D)
        (quotientHom (reachFinDPA A) D) with
    | some cList => simp [hopt] at hnone
    | none =>
      have hinfA := inf_quotient_on_A hA hD hsymD hDtriv hsymQA hlangR hQinf
      obtain ⟨c'', hc''⟩ := (dEquiv_of_inIP_on_quotient hDtriv hinfA).1 hIP
      apply hspec.2 hopt
      refine ⟨c'', ?_⟩
      rw [hlangR]
      exact deq_dpaMk_cast hA hQ hD hsymR.symm (hkA := rfl)
        (by simpa only [FinDPA.toDPAOn_rfl] using hc'')

/-- **Theorem `thm:decide-IRCD` ($\mathbb{IP}(D)$ decision, `main.tex:377-396`)**. -/
theorem decideInIP_eq_true_iff {A D : FinDPA} (hA : A.WellFormed) (hD : D.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    (hDtriv : HasTrivialRightCongruence (language (D.toDPAOn hD hsymD))) :
    decideInIP A D = true ↔
      InIP (language (D.toDPAOn hD hsymD)) hDtriv (language (A.toDPA hA)) := by
  have hspec := constructInIP_spec hA hD hsymD hDtriv
  rw [decideInIP]
  cases hc : constructInIP A D with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact hspec.2 hc
  | some B =>
    simp only [Option.isSome_some, true_iff]
    obtain ⟨hB, hsymB, hprop⟩ := hspec.1 B hc
    obtain ⟨hdeq, hinf⟩ := hprop hB hsymB
    exact inIP_iff.2 ⟨B.toTS.numStates, B.toDPAOn hB hsymB, hdeq, hinf⟩

/-- **Theorem `thm:decide-IRCD` ($\mathbb{IB}(D)$ correctness, `main.tex:377-396`)**. -/
theorem constructInIB_spec {A D : FinDPA} (hA : A.WellFormed) (hD : D.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    (hDtriv : HasTrivialRightCongruence (language (D.toDPAOn hD hsymD))) :
    (∀ B, constructInIB A D = some B →
      B.WellFormed ∧ A.toTS.numSymbols = B.toTS.numSymbols ∧
      ∀ (hB : B.WellFormed) (hsymB : A.toTS.numSymbols = B.toTS.numSymbols),
        DEquiv (language (D.toDPAOn hD hsymD))
          (language (B.toBuchiOn hB hsymB)) (language (A.toDPA hA)) ∧
        HasInformativeDCongruence (language (D.toDPAOn hD hsymD)) hDtriv
          (B.toBuchiOn hB hsymB).toDA (language (B.toBuchiOn hB hsymB))) ∧
    (constructInIB A D = none →
      ¬ InIB (language (D.toDPAOn hD hsymD)) hDtriv (language (A.toDPA hA))) := by
  classical
  obtain ⟨hR, hsymR, hsymRD, _, hQ, hsymQ, hlangR, hhQ, hQinf⟩ :=
    reach_quotient_setup hA hD hsymD hDtriv
  have hsymQA : A.toTS.numSymbols = (quotientTS (reachFinDPA A) D).numSymbols :=
    hsymR.symm.trans hsymQ
  let A' := reachFinDPA A
  let QTS := quotientTS A' D
  let QHom := quotientHom A' D
  let A'_dpa := A'.toDPA hR
  let D'_dpa := D.toDPAOn hD hsymRD
  let Q_da := QTS.toDAOn hQ hsymQ
  let hHom := finHomToDAHom (FinDPA.wellFormed_iff.1 hR).1 hQ QHom hhQ hsymQ
  let F₀ := reqAccepting A'_dpa D'_dpa hHom
  let F₁ := reqRejecting A'_dpa D'_dpa hHom
  let U₀ := subsetUnion F₀
  let U₁ := subsetUnion F₁
  have hO : IsSubsetParityOracle F₀ F₁ U₀ U₁ :=
    isSubsetParityOracle_iff.2 ⟨fun _ => rfl, fun _ => rfl⟩
  let u1 := subsetParityOracleAlg A' D QTS QHom true (List.range QTS.numStates)
  let u01 := subsetParityOracleAlg A' D QTS QHom false u1
  have hu1_mem : ∀ q : Fin QTS.numStates, q.1 ∈ u1 ↔ q ∈ U₁ Set.univ := fun q => by
    have h1 := mem_subsetParityOracleAlg_iff hR hD hQ hsymRD hsymQ hhQ true
      (List.range QTS.numStates) q
    have hset : ({ r : Fin QTS.numStates | r.1 ∈ List.range QTS.numStates } : Set _) =
        Set.univ := by
      ext r; simp
    change q.1 ∈ u1 ↔
      q ∈ U₁ ({ r : Fin QTS.numStates | r.1 ∈ List.range QTS.numStates }) at h1
    rwa [hset] at h1
  have hu01_empty_iff : u01.isEmpty = true ↔ U₀ (U₁ Set.univ) = ∅ := by
    rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, Set.eq_empty_iff_forall_notMem]
    have hset : ({ r : Fin QTS.numStates | r.1 ∈ u1 } : Set _) = U₁ Set.univ := by
      ext r; exact hu1_mem r
    constructor
    · intro h q hq
      have h1 := (mem_subsetParityOracleAlg_iff hR hD hQ hsymRD hsymQ hhQ false u1 q).2
      rw [hset] at h1
      exact h q.1 (h1 (by simpa only [Bool.false_eq_true, ↓reduceIte] using hq))
    · intro h x hx
      have hxlt : x < QTS.numStates := lt_numStates_of_mem_subsetParityOracleAlg hx
      have h1 := (mem_subsetParityOracleAlg_iff hR hD hQ hsymRD hsymQ hhQ false u1 ⟨x, hxlt⟩).1 hx
      rw [hset] at h1
      exact h ⟨x, hxlt⟩ (by simpa only [Bool.false_eq_true, ↓reduceIte] using h1)
  constructor
  · intro B hBsome
    change (if u01.isEmpty then
      some (FinDBA.mk QTS ((List.range QTS.numStates).map fun q => !(u1.contains q)))
      else none) = some B at hBsome
    by_cases hem : u01.isEmpty = true
    · simp only [hem, ↓reduceIte, Option.some.injEq] at hBsome
      subst hBsome
      have hU01 : U₀ (U₁ Set.univ) = ∅ := hu01_empty_iff.1 hem
      have hBwf :
          (FinDBA.mk QTS ((List.range QTS.numStates).map fun q => !(u1.contains q))).WellFormed :=
        FinDBA.wellFormed_iff.2 ⟨hQ, by simp⟩
      refine ⟨hBwf, hsymQA, fun hB hsymB => ?_⟩
      have hcon : IsConsistentParity F₀ F₁ (dbaToDPA (DA.Buchi.mk Q_da (U₁ Set.univ)ᶜ)).prio := by
        have hF₀ne : ∀ R' ∈ F₀, R'.Nonempty := fun _ h => reqAccepting_nonempty h
        have hF₁ne : ∀ R' ∈ F₁, R'.Nonempty := fun _ h => reqRejecting_nonempty h
        rw [isConsistentParity_iff]
        refine ⟨fun R' hR' => ?_, fun R' hR' => ?_⟩
        · have hnsub : ¬ (R' ⊆ U₁ Set.univ) := by
            intro hsub
            obtain ⟨q, hqR⟩ := hF₀ne R' hR'
            have hq : q ∈ U₀ (U₁ Set.univ) := mem_subsetUnion_iff.2 ⟨R', hR', hsub, hqR⟩
            rw [hU01] at hq; exact hq
          obtain ⟨q₀, hq₀R, hq₀not⟩ := Set.not_subset.1 hnsub
          refine ⟨2, even_two, ⟨q₀, hq₀R, ?_⟩, fun q _ => ?_⟩
          · rw [dbaToDPA_prio]; simp [hq₀not]
          · rw [dbaToDPA_prio]; split_ifs <;> omega
        · obtain ⟨q₀, hq₀R⟩ := hF₁ne R' hR'
          have hsub : R' ⊆ U₁ Set.univ := subset_subsetUnion hR' (Set.subset_univ _)
          refine ⟨1, odd_one, ⟨q₀, hq₀R, ?_⟩, fun q hq => ?_⟩
          · rw [dbaToDPA_prio]; simp [hsub hq₀R]
          · rw [dbaToDPA_prio]; simp [hsub hq]
      have hdeq_dpa := (dEquiv_iff_isConsistentParity A'_dpa D'_dpa Q_da hHom _).2 hcon
      have hdeqR : DEquiv (language D'_dpa) (language (DA.Buchi.mk Q_da (U₁ Set.univ)ᶜ))
          (language A'_dpa) := by
        have hlang := language_dbaToDPA (DA.Buchi.mk Q_da (U₁ Set.univ)ᶜ)
        rwa [← hlang]
      have hacc_eq : { q : Fin QTS.numStates |
          (((List.range QTS.numStates).map fun r => !(u1.contains r)).getD q.1 false) = true } =
          (U₁ Set.univ)ᶜ := by
        ext q
        rw [Set.mem_ofPred_eq, Set.mem_compl_iff, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range q.2]
        simp [hu1_mem q]
      have hdeqA : DEquiv (language (D.toDPAOn hD hsymD))
          (language ((FinDBA.mk QTS
            ((List.range QTS.numStates).map fun q => !(u1.contains q))).toBuchiOn hB hsymB))
          (language (A.toDPA hA)) := by
        have hB_eq : (FinDBA.mk QTS
            ((List.range QTS.numStates).map fun q => !(u1.contains q))).toBuchiOn hB hsymQ =
            DA.Buchi.mk Q_da (U₁ Set.univ)ᶜ := by
          dsimp only [FinDBA.toBuchiOn, Q_da]
          congr 1
        have hdeqR' : DEquiv (language (D.toDPAOn hD hsymRD))
            (language ((FinDBA.mk QTS
              ((List.range QTS.numStates).map fun q => !(u1.contains q))).toBuchiOn hB hsymQ))
            (language (A.toDPAOn hA hsymR)) := by
          rw [hB_eq, ← hlangR]; exact hdeqR
        rw [← FinDPA.toDPAOn_rfl A hA]
        exact deq_buchiOn_cast hA hB hD hsymR hdeqR'
      exact ⟨hdeqA, inf_transfer_of_dEquiv
        (inf_quotient_on_A hA hD hsymD hDtriv hsymB hlangR hQinf) hdeqA⟩
    · simp only [Bool.eq_false_iff.2 hem, Bool.false_eq_true, ↓reduceIte] at hBsome
      cases hBsome
  · intro hnone hIB
    change (if u01.isEmpty then
      some (FinDBA.mk QTS ((List.range QTS.numStates).map fun q => !(u1.contains q)))
      else none) = none at hnone
    have hnot : u01.isEmpty ≠ true := fun hem => by
      simp only [hem, ↓reduceIte] at hnone; cases hnone
    have hinfA := inf_quotient_on_A hA hD hsymD hDtriv hsymQA hlangR hQinf
    obtain ⟨F, hF⟩ := (dEquiv_of_inIB_on_quotient hDtriv hinfA).1 hIB
    have hF_dpa : DEquiv (language D'_dpa)
        (language (dbaToDPA (DA.Buchi.mk Q_da F))) (language A'_dpa) := by
      rw [language_dbaToDPA]
      change DEquiv (language (D.toDPAOn hD hsymRD))
        (language (DA.Buchi.mk (QTS.toDAOn hQ hsymQ) F)) (language ((reachFinDPA A).toDPA hR))
      rw [hlangR]
      exact deq_buchiMk_cast hA hQ hD hsymR.symm (hkA := rfl)
        (by simpa only [FinDPA.toDPAOn_rfl] using hF)
    have hcon := (dEquiv_iff_isConsistentParity A'_dpa D'_dpa Q_da hHom _).1 hF_dpa
    have hU01 : U₀ (U₁ Set.univ) = ∅ :=
      (exists_consistent_buchi_iff hO (fun _ h => reqAccepting_nonempty h)
        (fun _ h => reqRejecting_nonempty h)).1 ⟨F, by
          have heq : (fun q : Fin QTS.numStates => if q ∈ F then 2 else 1) =
              (dbaToDPA (DA.Buchi.mk Q_da F)).prio := by
            funext q; rfl
          rw [heq]; exact hcon⟩
    exact hnot (hu01_empty_iff.2 hU01)

/-- **Theorem `thm:decide-IRCD` ($\mathbb{IB}(D)$ decision, `main.tex:377-396`)**. -/
theorem decideInIB_eq_true_iff {A D : FinDPA} (hA : A.WellFormed) (hD : D.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    (hDtriv : HasTrivialRightCongruence (language (D.toDPAOn hD hsymD))) :
    decideInIB A D = true ↔
      InIB (language (D.toDPAOn hD hsymD)) hDtriv (language (A.toDPA hA)) := by
  have hspec := constructInIB_spec hA hD hsymD hDtriv
  rw [decideInIB]
  cases hc : constructInIB A D with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact hspec.2 hc
  | some B =>
    simp only [Option.isSome_some, true_iff]
    obtain ⟨hB, hsymB, hprop⟩ := hspec.1 B hc
    obtain ⟨hdeq, hinf⟩ := hprop hB hsymB
    exact inIB_iff.2 ⟨B.toTS.numStates, B.toBuchiOn hB hsymB, hdeq, hinf⟩

/-- **Theorem `thm:decide-IRCD` ($\mathbb{IC}(D)$ correctness, `main.tex:377-396`)**. -/
theorem constructInIC_spec {A D : FinDPA} (hA : A.WellFormed) (hD : D.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    (hDtriv : HasTrivialRightCongruence (language (D.toDPAOn hD hsymD))) :
    (∀ B, constructInIC A D = some B →
      B.WellFormed ∧ A.toTS.numSymbols = B.toTS.numSymbols ∧
      ∀ (hB : B.WellFormed) (hsymB : A.toTS.numSymbols = B.toTS.numSymbols),
        DEquiv (language (D.toDPAOn hD hsymD))
          (language (B.toDCAOn hB hsymB)) (language (A.toDPA hA)) ∧
        HasInformativeDCongruence (language (D.toDPAOn hD hsymD)) hDtriv
          (B.toDCAOn hB hsymB).toDA (language (B.toDCAOn hB hsymB))) ∧
    (constructInIC A D = none →
      ¬ InIC (language (D.toDPAOn hD hsymD)) hDtriv (language (A.toDPA hA))) := by
  classical
  obtain ⟨hR, hsymR, hsymRD, _, hQ, hsymQ, hlangR, hhQ, hQinf⟩ :=
    reach_quotient_setup hA hD hsymD hDtriv
  have hsymQA : A.toTS.numSymbols = (quotientTS (reachFinDPA A) D).numSymbols :=
    hsymR.symm.trans hsymQ
  let A' := reachFinDPA A
  let QTS := quotientTS A' D
  let QHom := quotientHom A' D
  let A'_dpa := A'.toDPA hR
  let D'_dpa := D.toDPAOn hD hsymRD
  let Q_da := QTS.toDAOn hQ hsymQ
  let hHom := finHomToDAHom (FinDPA.wellFormed_iff.1 hR).1 hQ QHom hhQ hsymQ
  let F₀ := reqAccepting A'_dpa D'_dpa hHom
  let F₁ := reqRejecting A'_dpa D'_dpa hHom
  let U₀ := subsetUnion F₀
  let U₁ := subsetUnion F₁
  have hO : IsSubsetParityOracle F₀ F₁ U₀ U₁ :=
    isSubsetParityOracle_iff.2 ⟨fun _ => rfl, fun _ => rfl⟩
  let u0 := subsetParityOracleAlg A' D QTS QHom false (List.range QTS.numStates)
  let u10 := subsetParityOracleAlg A' D QTS QHom true u0
  have hu0_mem : ∀ q : Fin QTS.numStates, q.1 ∈ u0 ↔ q ∈ U₀ Set.univ := fun q => by
    have h1 := mem_subsetParityOracleAlg_iff hR hD hQ hsymRD hsymQ hhQ false
      (List.range QTS.numStates) q
    have hset : ({ r : Fin QTS.numStates | r.1 ∈ List.range QTS.numStates } : Set _) =
        Set.univ := by
      ext r; simp
    change q.1 ∈ u0 ↔
      q ∈ U₀ ({ r : Fin QTS.numStates | r.1 ∈ List.range QTS.numStates }) at h1
    rwa [hset] at h1
  have hu10_empty_iff : u10.isEmpty = true ↔ U₁ (U₀ Set.univ) = ∅ := by
    rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, Set.eq_empty_iff_forall_notMem]
    have hset : ({ r : Fin QTS.numStates | r.1 ∈ u0 } : Set _) = U₀ Set.univ := by
      ext r; exact hu0_mem r
    constructor
    · intro h q hq
      have h1 := (mem_subsetParityOracleAlg_iff hR hD hQ hsymRD hsymQ hhQ true u0 q).2
      rw [hset] at h1
      exact h q.1 (h1 (by simpa only [↓reduceIte] using hq))
    · intro h x hx
      have hxlt : x < QTS.numStates := lt_numStates_of_mem_subsetParityOracleAlg hx
      have h1 := (mem_subsetParityOracleAlg_iff hR hD hQ hsymRD hsymQ hhQ true u0 ⟨x, hxlt⟩).1 hx
      rw [hset] at h1
      exact h ⟨x, hxlt⟩ (by simpa only [↓reduceIte] using h1)
  constructor
  · intro B hBsome
    change (if u10.isEmpty then
      some (FinDCA.mk QTS ((List.range QTS.numStates).map fun q => u0.contains q))
      else none) = some B at hBsome
    by_cases hem : u10.isEmpty = true
    · simp only [hem, ↓reduceIte, Option.some.injEq] at hBsome
      subst hBsome
      have hU10 : U₁ (U₀ Set.univ) = ∅ := hu10_empty_iff.1 hem
      have hBwf :
          (FinDCA.mk QTS ((List.range QTS.numStates).map fun q => u0.contains q)).WellFormed :=
        FinDCA.wellFormed_iff.2 ⟨hQ, by simp⟩
      refine ⟨hBwf, hsymQA, fun hB hsymB => ?_⟩
      have hcon : IsConsistentParity F₀ F₁ (dcaToDPA (DCA.mk Q_da (U₀ Set.univ))).prio := by
        have hF₀ne : ∀ R' ∈ F₀, R'.Nonempty := fun _ h => reqAccepting_nonempty h
        have hF₁ne : ∀ R' ∈ F₁, R'.Nonempty := fun _ h => reqRejecting_nonempty h
        rw [isConsistentParity_iff]
        refine ⟨fun R' hR' => ?_, fun R' hR' => ?_⟩
        · obtain ⟨q₀, hq₀R⟩ := hF₀ne R' hR'
          have hsub : R' ⊆ U₀ Set.univ := subset_subsetUnion hR' (Set.subset_univ _)
          refine ⟨0, Even.zero, ⟨q₀, hq₀R, ?_⟩, fun q hq => ?_⟩
          · rw [dcaToDPA_prio]; simp [hsub hq₀R]
          · rw [dcaToDPA_prio]; simp [hsub hq]
        · have hnsub : ¬ (R' ⊆ U₀ Set.univ) := by
            intro hsub
            obtain ⟨q, hqR⟩ := hF₁ne R' hR'
            have hq : q ∈ U₁ (U₀ Set.univ) := mem_subsetUnion_iff.2 ⟨R', hR', hsub, hqR⟩
            rw [hU10] at hq; exact hq
          obtain ⟨q₀, hq₀R, hq₀not⟩ := Set.not_subset.1 hnsub
          refine ⟨1, odd_one, ⟨q₀, hq₀R, ?_⟩, fun q _ => ?_⟩
          · rw [dcaToDPA_prio]; simp [hq₀not]
          · rw [dcaToDPA_prio]; split_ifs <;> omega
      have hdeq_dpa := (dEquiv_iff_isConsistentParity A'_dpa D'_dpa Q_da hHom _).2 hcon
      have hdeqR : DEquiv (language D'_dpa) (language (DCA.mk Q_da (U₀ Set.univ)))
          (language A'_dpa) := by
        have hlang := language_dcaToDPA (DCA.mk Q_da (U₀ Set.univ))
        rwa [← hlang]
      have hacc_eq : { q : Fin QTS.numStates |
          (((List.range QTS.numStates).map fun r => u0.contains r).getD q.1 false) = true } =
          U₀ Set.univ := by
        ext q
        rw [Set.mem_ofPred_eq, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range q.2]
        simp [hu0_mem q]
      have hdeqA : DEquiv (language (D.toDPAOn hD hsymD))
          (language ((FinDCA.mk QTS
            ((List.range QTS.numStates).map fun q => u0.contains q)).toDCAOn hB hsymB))
          (language (A.toDPA hA)) := by
        have hB_eq : (FinDCA.mk QTS
            ((List.range QTS.numStates).map fun q => u0.contains q)).toDCAOn hB hsymQ =
            DCA.mk Q_da (U₀ Set.univ) := by
          dsimp only [FinDCA.toDCAOn, Q_da]
          congr 1
        have hdeqR' : DEquiv (language (D.toDPAOn hD hsymRD))
            (language ((FinDCA.mk QTS
              ((List.range QTS.numStates).map fun q => u0.contains q)).toDCAOn hB hsymQ))
            (language (A.toDPAOn hA hsymR)) := by
          rw [hB_eq, ← hlangR]; exact hdeqR
        rw [← FinDPA.toDPAOn_rfl A hA]
        exact deq_dcaOn_cast hA hB hD hsymR hdeqR'
      exact ⟨hdeqA, inf_transfer_of_dEquiv
        (inf_quotient_on_A hA hD hsymD hDtriv hsymB hlangR hQinf) hdeqA⟩
    · simp only [Bool.eq_false_iff.2 hem, Bool.false_eq_true, ↓reduceIte] at hBsome
      cases hBsome
  · intro hnone hIC
    change (if u10.isEmpty then
      some (FinDCA.mk QTS ((List.range QTS.numStates).map fun q => u0.contains q))
      else none) = none at hnone
    have hnot : u10.isEmpty ≠ true := fun hem => by
      simp only [hem, ↓reduceIte] at hnone; cases hnone
    have hinfA := inf_quotient_on_A hA hD hsymD hDtriv hsymQA hlangR hQinf
    obtain ⟨F, hF⟩ := (dEquiv_of_inIC_on_quotient hDtriv hinfA).1 hIC
    have hF_dpa : DEquiv (language D'_dpa)
        (language (dcaToDPA (DCA.mk Q_da F))) (language A'_dpa) := by
      rw [language_dcaToDPA]
      change DEquiv (language (D.toDPAOn hD hsymRD))
        (language (DCA.mk (QTS.toDAOn hQ hsymQ) F)) (language ((reachFinDPA A).toDPA hR))
      rw [hlangR]
      exact deq_dcaMk_cast hA hQ hD hsymR.symm (hkA := rfl)
        (by simpa only [FinDPA.toDPAOn_rfl] using hF)
    have hcon := (dEquiv_iff_isConsistentParity A'_dpa D'_dpa Q_da hHom _).1 hF_dpa
    have hU10 : U₁ (U₀ Set.univ) = ∅ :=
      (exists_consistent_coBuchi_iff hO (fun _ h => reqAccepting_nonempty h)
        (fun _ h => reqRejecting_nonempty h)).1 ⟨F, by
          have heq : (fun q : Fin QTS.numStates => if q ∈ F then 0 else 1) =
              (dcaToDPA (DCA.mk Q_da F)).prio := by
            funext q; rfl
          rw [heq]; exact hcon⟩
    exact hnot (hu10_empty_iff.2 hU10)

/-- **Theorem `thm:decide-IRCD` ($\mathbb{IC}(D)$ decision, `main.tex:377-396`)**. -/
theorem decideInIC_eq_true_iff {A D : FinDPA} (hA : A.WellFormed) (hD : D.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    (hDtriv : HasTrivialRightCongruence (language (D.toDPAOn hD hsymD))) :
    decideInIC A D = true ↔
      InIC (language (D.toDPAOn hD hsymD)) hDtriv (language (A.toDPA hA)) := by
  have hspec := constructInIC_spec hA hD hsymD hDtriv
  rw [decideInIC]
  cases hc : constructInIC A D with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact hspec.2 hc
  | some B =>
    simp only [Option.isSome_some, true_iff]
    obtain ⟨hB, hsymB, hprop⟩ := hspec.1 B hc
    obtain ⟨hdeq, hinf⟩ := hprop hB hsymB
    exact inIC_iff.2 ⟨B.toTS.numStates, B.toDCAOn hB hsymB, hdeq, hinf⟩

/-! ### Uniform Polynomial-Time Certificates for Theorem `thm:decide-IRCD` -/

section DecideIRCDPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_constructInIP_comp
    {A D : γ → FinDPA}
    (hA : ComputableInPolyTime A encIn encFinDPA)
    (hD : ComputableInPolyTime D encIn encFinDPA) :
    ComputableInPolyTime (fun x => constructInIP (A x) (D x)) encIn (encOption encFinDPA) := by
  have hA' := computableInPolyTime_reachFinDPA hA
  have hQTS := computableInPolyTime_quotientTS hA' hD
  have hQHom := computableInPolyTime_quotientHom hA' hD
  have hopt : ComputableInPolyTime
      (fun x => genDontCarePriorityOpt (reachFinDPA (A x)) (D x)
        (quotientTS (reachFinDPA (A x)) (D x)) (quotientHom (reachFinDPA (A x)) (D x)))
      encIn (encOption (encList encNat)) := by
    have hn := computableInPolyTime_finTS_numStates_unary hQTS
    have horacle : ComputableInPolyTime
        (fun q : (γ × Bool) × List ℕ =>
          subsetParityOracleAlg (reachFinDPA (A q.1.1)) (D q.1.1)
            (quotientTS (reachFinDPA (A q.1.1)) (D q.1.1))
            (quotientHom (reachFinDPA (A q.1.1)) (D q.1.1)) q.1.2 q.2)
        (encPair (encPair encIn encBool) (encList encNat)) (encList encNat) := by
      have hq1 := ComputableInPolyTime.fst (encPair encIn encBool) (encList encNat)
      have hq2 := ComputableInPolyTime.snd (encPair encIn encBool) (encList encNat)
      exact computableInPolyTime_subsetParityOracleAlg
        (hA'.comp hq1.fst') (hD.comp hq1.fst') (hQTS.comp hq1.fst')
        (hQHom.comp hq1.fst') hq1.snd' hq2
    exact computableInPolyTime_solveParityList hn horacle
  refine ComputableInPolyTime.optionElimWithInput hopt (ComputableInPolyTime.const none) ?_
  have hmk := computableInPolyTime_finDPA_mk
    (hQTS.comp (ComputableInPolyTime.fst encIn (encList encNat)))
    (ComputableInPolyTime.snd encIn (encList encNat))
  exact (ComputableInPolyTime.optionSome encFinDPA).comp hmk

private theorem computableInPolyTime_constructInIB_comp
    {A D : γ → FinDPA}
    (hA : ComputableInPolyTime A encIn encFinDPA)
    (hD : ComputableInPolyTime D encIn encFinDPA) :
    ComputableInPolyTime (fun x => constructInIB (A x) (D x)) encIn (encOption encFinDBA) := by
  have hA' := computableInPolyTime_reachFinDPA hA
  have hQTS := computableInPolyTime_quotientTS hA' hD
  have hQHom := computableInPolyTime_quotientHom hA' hD
  have hrange := computableInPolyTime_range_binary (computableInPolyTime_finTS_numStates_unary hQTS)
  have hu1 := computableInPolyTime_subsetParityOracleAlg hA' hD hQTS hQHom
    (ComputableInPolyTime.const true) hrange
  have hu01 := computableInPolyTime_subsetParityOracleAlg hA' hD hQTS hQHom
    (ComputableInPolyTime.const false) hu1
  have hempty := (ComputableInPolyTime.listIsEmpty' encNat).comp hu01
  have hacc : ComputableInPolyTime
      (fun x =>
        (List.range (quotientTS (reachFinDPA (A x)) (D x)).numStates).map fun q =>
          !((subsetParityOracleAlg (reachFinDPA (A x)) (D x)
            (quotientTS (reachFinDPA (A x)) (D x)) (quotientHom (reachFinDPA (A x)) (D x))
            true (List.range (quotientTS (reachFinDPA (A x)) (D x)).numStates)).contains q))
      encIn encBits := by
    refine ComputableInPolyTime.mapToBitsWithInput hrange ?_
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains (hu1.comp (ComputableInPolyTime.fst encIn encNat))
        (ComputableInPolyTime.snd encIn encNat))
  have hmk := (ComputableInPolyTime.optionSome encFinDBA).comp
    (computableInPolyTime_finDBA_mk hQTS hacc)
  exact hempty.ite hmk (ComputableInPolyTime.const none)

private theorem computableInPolyTime_constructInIC_comp
    {A D : γ → FinDPA}
    (hA : ComputableInPolyTime A encIn encFinDPA)
    (hD : ComputableInPolyTime D encIn encFinDPA) :
    ComputableInPolyTime (fun x => constructInIC (A x) (D x)) encIn (encOption encFinDCA) := by
  have hA' := computableInPolyTime_reachFinDPA hA
  have hQTS := computableInPolyTime_quotientTS hA' hD
  have hQHom := computableInPolyTime_quotientHom hA' hD
  have hrange := computableInPolyTime_range_binary (computableInPolyTime_finTS_numStates_unary hQTS)
  have hu0 := computableInPolyTime_subsetParityOracleAlg hA' hD hQTS hQHom
    (ComputableInPolyTime.const false) hrange
  have hu10 := computableInPolyTime_subsetParityOracleAlg hA' hD hQTS hQHom
    (ComputableInPolyTime.const true) hu0
  have hempty := (ComputableInPolyTime.listIsEmpty' encNat).comp hu10
  have hacc : ComputableInPolyTime
      (fun x =>
        (List.range (quotientTS (reachFinDPA (A x)) (D x)).numStates).map fun q =>
          (subsetParityOracleAlg (reachFinDPA (A x)) (D x)
            (quotientTS (reachFinDPA (A x)) (D x)) (quotientHom (reachFinDPA (A x)) (D x))
            false (List.range (quotientTS (reachFinDPA (A x)) (D x)).numStates)).contains q)
      encIn encBits := by
    refine ComputableInPolyTime.mapToBitsWithInput hrange ?_
    exact ComputableInPolyTime.contains (hu0.comp (ComputableInPolyTime.fst encIn encNat))
      (ComputableInPolyTime.snd encIn encNat)
  have hmk := (ComputableInPolyTime.optionSome encFinDCA).comp
    (computableInPolyTime_finDCA_mk hQTS hacc)
  exact hempty.ite hmk (ComputableInPolyTime.const none)

end DecideIRCDPolyTime

/-- **Theorem `thm:decide-IRCD` ($\mathbb{IP}(D)$ polynomial-time constructor certificate)**. -/
theorem computableInPolyTime_constructInIP :
    ComputableInPolyTime (fun p : FinDPA × FinDPA => constructInIP p.1 p.2)
      (encPair encFinDPA encFinDPA) (encOption encFinDPA) :=
  computableInPolyTime_constructInIP_comp
    (ComputableInPolyTime.fst encFinDPA encFinDPA) (ComputableInPolyTime.snd encFinDPA encFinDPA)

/-- **Theorem `thm:decide-IRCD` ($\mathbb{IP}(D)$ polynomial-time decider certificate)**. -/
theorem computableInPolyTime_decideInIP :
    ComputableInPolyTime (fun p : FinDPA × FinDPA => decideInIP p.1 p.2)
      (encPair encFinDPA encFinDPA) encBool :=
  ComputableInPolyTime.optionIsSome computableInPolyTime_constructInIP

/-- **Theorem `thm:decide-IRCD` ($\mathbb{IB}(D)$ polynomial-time constructor certificate)**. -/
theorem computableInPolyTime_constructInIB :
    ComputableInPolyTime (fun p : FinDPA × FinDPA => constructInIB p.1 p.2)
      (encPair encFinDPA encFinDPA) (encOption encFinDBA) :=
  computableInPolyTime_constructInIB_comp
    (ComputableInPolyTime.fst encFinDPA encFinDPA) (ComputableInPolyTime.snd encFinDPA encFinDPA)

/-- **Theorem `thm:decide-IRCD` ($\mathbb{IB}(D)$ polynomial-time decider certificate)**. -/
theorem computableInPolyTime_decideInIB :
    ComputableInPolyTime (fun p : FinDPA × FinDPA => decideInIB p.1 p.2)
      (encPair encFinDPA encFinDPA) encBool :=
  ComputableInPolyTime.optionIsSome computableInPolyTime_constructInIB

/-- **Theorem `thm:decide-IRCD` ($\mathbb{IC}(D)$ polynomial-time constructor certificate)**. -/
theorem computableInPolyTime_constructInIC :
    ComputableInPolyTime (fun p : FinDPA × FinDPA => constructInIC p.1 p.2)
      (encPair encFinDPA encFinDPA) (encOption encFinDCA) :=
  computableInPolyTime_constructInIC_comp
    (ComputableInPolyTime.fst encFinDPA encFinDPA) (ComputableInPolyTime.snd encFinDPA encFinDPA)

/-- **Theorem `thm:decide-IRCD` ($\mathbb{IC}(D)$ polynomial-time decider certificate)**. -/
theorem computableInPolyTime_decideInIC :
    ComputableInPolyTime (fun p : FinDPA × FinDPA => decideInIC p.1 p.2)
      (encPair encFinDPA encFinDPA) encBool :=
  ComputableInPolyTime.optionIsSome computableInPolyTime_constructInIC

end DecideIRCD

/-! ### Corollary (`main.tex:400-402`): The $D = \emptyset$ Case -/

section EmptyDontCareCorollary

/-- 1-state DPA recognizing $D = \emptyset$ over an alphabet of size `k` (all transitions self-loop
on state `0` with odd priority `1`). -/
@[expose]
def emptyFinDPA (k : ℕ) : FinDPA :=
  { toTS := { table := [(List.range k).map fun _ => 0], start := 0 }
    prio := [1] }

private theorem emptyFinDPA_props (k : ℕ) :
    (emptyFinDPA k).WellFormed ∧ (emptyFinDPA k).toTS.numSymbols = k ∧
    ∀ (hD : (emptyFinDPA k).WellFormed) (hsym : k = (emptyFinDPA k).toTS.numSymbols),
      language ((emptyFinDPA k).toDPAOn hD hsym) = ⊥ := by
  have hW : (emptyFinDPA k).WellFormed := by
    rw [FinDPA.wellFormed_iff, FinTS.wellFormed_iff]
    refine ⟨⟨by simp [emptyFinDPA], by simp [emptyFinDPA],
      fun row hrow => ?_⟩, by simp [emptyFinDPA]⟩
    simp only [emptyFinDPA, List.mem_singleton] at hrow
    subst hrow
    refine ⟨by simp [emptyFinDPA], fun r hr => ?_⟩
    simp only [List.mem_map, List.mem_range] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp [emptyFinDPA]
  refine ⟨hW, by simp [emptyFinDPA], fun hD hsym => ?_⟩
  apply SetLike.ext
  intro α
  simp only [ωLanguage.notMem_bot, iff_false]
  rw [DPA.notMem_language_iff]
  refine ⟨1, odd_one, ?_, fun q _ => ?_⟩
  · obtain ⟨q, hq⟩ := infOcc_nonempty_of_finite (((emptyFinDPA k).toDPAOn hD hsym).run α)
    have hq0 : q.1 = 0 := by
      have := q.2; simp [emptyFinDPA] at this; omega
    exact ⟨q, hq, by change ([1] : List ℕ).getD q.1 0 = 1; rw [hq0]; rfl⟩
  · have hq0 : q.1 = 0 := by
      have := q.2; simp [emptyFinDPA] at this; omega
    change ([1] : List ℕ).getD q.1 0 ≤ 1; rw [hq0]; exact le_rfl

private theorem computableInPolyTime_emptyFinDPA :
    ComputableInPolyTime (fun A : FinDPA => emptyFinDPA A.toTS.numSymbols) encFinDPA encFinDPA := by
  have hsym := computableInPolyTime_finTS_numSymbols_unary
    (computableInPolyTime_finDPA_toTS ComputableInPolyTime.id')
  have hrow : ComputableInPolyTime (fun A : FinDPA => (List.range A.toTS.numSymbols).map fun _ => 0)
      encFinDPA (encList encNat) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.const (0 : ℕ))).comp
      (ComputableInPolyTime.unary_range' hsym)
  have htable : ComputableInPolyTime
      (fun A : FinDPA => [(List.range A.toTS.numSymbols).map fun _ => 0])
      encFinDPA (encList (encList encNat)) :=
    ComputableInPolyTime.cons' hrow (ComputableInPolyTime.const [])
  exact computableInPolyTime_finDPA_mk
    (computableInPolyTime_finTS_mk htable (ComputableInPolyTime.const (0 : ℕ)))
    (ComputableInPolyTime.const ([1] : List ℕ))

/-- **Corollary (`main.tex:400-402`)**: polynomial-time constructor for $\mathbb{IP}$. -/
@[expose]
def constructInIP₀ (A : FinDPA) : Option FinDPA :=
  constructInIP A (emptyFinDPA A.toTS.numSymbols)

/-- **Corollary (`main.tex:400-402`)**: polynomial-time decider for $\mathbb{IP}$. -/
@[expose]
def decideInIP₀ (A : FinDPA) : Bool :=
  decideInIP A (emptyFinDPA A.toTS.numSymbols)

/-- **Corollary (`main.tex:400-402`)**: polynomial-time constructor for $\mathbb{IB}$. -/
@[expose]
def constructInIB₀ (A : FinDPA) : Option FinDBA :=
  constructInIB A (emptyFinDPA A.toTS.numSymbols)

/-- **Corollary (`main.tex:400-402`)**: polynomial-time decider for $\mathbb{IB}$. -/
@[expose]
def decideInIB₀ (A : FinDPA) : Bool :=
  decideInIB A (emptyFinDPA A.toTS.numSymbols)

/-- **Corollary (`main.tex:400-402`)**: polynomial-time constructor for $\mathbb{IC}$. -/
@[expose]
def constructInIC₀ (A : FinDPA) : Option FinDCA :=
  constructInIC A (emptyFinDPA A.toTS.numSymbols)

/-- **Corollary (`main.tex:400-402`)**: polynomial-time decider for $\mathbb{IC}$. -/
@[expose]
def decideInIC₀ (A : FinDPA) : Bool :=
  decideInIC A (emptyFinDPA A.toTS.numSymbols)

private theorem constructInI₀_spec_of_d {β : Type} {A : FinDPA}
    {wf : β → Prop} {numSym : β → ℕ} {State : β → Type}
    {toDA : (B : β) → wf B → A.toTS.numSymbols = numSym B → DA (State B) (Fin A.toTS.numSymbols)}
    {toLang : (B : β) → wf B → A.toTS.numSymbols = numSym B → ωLanguage (Fin A.toTS.numSymbols)}
    {InD : ∀ (D : ωLanguage (Fin A.toTS.numSymbols)),
      HasTrivialRightCongruence D → ωLanguage (Fin A.toTS.numSymbols) → Prop}
    {constr : FinDPA → FinDPA → Option β} {L : ωLanguage (Fin A.toTS.numSymbols)}
    (hspec : ∀ (hD : (emptyFinDPA A.toTS.numSymbols).WellFormed)
      (hsymD : A.toTS.numSymbols = (emptyFinDPA A.toTS.numSymbols).toTS.numSymbols)
      (hDtriv : HasTrivialRightCongruence
        (language ((emptyFinDPA A.toTS.numSymbols).toDPAOn hD hsymD))),
      (∀ B, constr A (emptyFinDPA A.toTS.numSymbols) = some B →
        wf B ∧ A.toTS.numSymbols = numSym B ∧
        ∀ (hB : wf B) (hsymB : A.toTS.numSymbols = numSym B),
          DEquiv (language ((emptyFinDPA A.toTS.numSymbols).toDPAOn hD hsymD))
            (toLang B hB hsymB) L ∧
          HasInformativeDCongruence (language ((emptyFinDPA A.toTS.numSymbols).toDPAOn hD hsymD))
            hDtriv (toDA B hB hsymB) (toLang B hB hsymB)) ∧
      (constr A (emptyFinDPA A.toTS.numSymbols) = none →
        ¬ InD (language ((emptyFinDPA A.toTS.numSymbols).toDPAOn hD hsymD)) hDtriv L)) :
    (∀ B, constr A (emptyFinDPA A.toTS.numSymbols) = some B →
      wf B ∧ A.toTS.numSymbols = numSym B ∧
      ∀ (hB : wf B) (hsymB : A.toTS.numSymbols = numSym B),
        toLang B hB hsymB = L ∧ HasIRC (toDA B hB hsymB) (toLang B hB hsymB)) ∧
    (constr A (emptyFinDPA A.toTS.numSymbols) = none →
      ¬ InD ⊥ hasTrivialRightCongruence_bot L) := by
  obtain ⟨hD, hsymD, hlangD⟩ := emptyFinDPA_props A.toTS.numSymbols
  have hbot : language ((emptyFinDPA A.toTS.numSymbols).toDPAOn hD hsymD.symm) = ⊥ :=
    hlangD hD hsymD.symm
  have hDtriv : HasTrivialRightCongruence
      (language ((emptyFinDPA A.toTS.numSymbols).toDPAOn hD hsymD.symm)) :=
    hbot ▸ hasTrivialRightCongruence_bot
  obtain ⟨hsome, hnone⟩ := hspec hD hsymD.symm hDtriv
  refine ⟨fun B hBsome => ?_, fun hmn hIn => hnone hmn (by simpa only [hbot] using hIn)⟩
  obtain ⟨hBwf, hsymB, hprop⟩ := hsome B hBsome
  refine ⟨hBwf, hsymB, fun hB hsymB' => ?_⟩
  obtain ⟨hdeq, hinf⟩ := hprop hB hsymB'
  rw [hbot, dEquiv_bot_iff] at hdeq
  exact ⟨hdeq, hasIRC_iff.2 (by simpa only [hbot] using hinf)⟩

/-- **Corollary (`main.tex:400-402`, $\mathbb{IP}$ correctness & construction)**. -/
theorem constructInIP₀_spec {A : FinDPA} (hA : A.WellFormed) :
    (∀ B, constructInIP₀ A = some B →
      B.WellFormed ∧ A.toTS.numSymbols = B.toTS.numSymbols ∧
      ∀ (hB : B.WellFormed) (hsymB : A.toTS.numSymbols = B.toTS.numSymbols),
        language (B.toDPAOn hB hsymB) = language (A.toDPA hA) ∧
        HasIRC (B.toDPAOn hB hsymB).toDA (language (B.toDPAOn hB hsymB))) ∧
    (constructInIP₀ A = none → ¬ InIP₀ (language (A.toDPA hA))) := by
  have h := constructInI₀_spec_of_d (A := A) (wf := FinDPA.WellFormed)
    (numSym := fun B => B.toTS.numSymbols) (State := fun B => Fin B.toTS.numStates)
    (toDA := fun B hB hsym => (B.toDPAOn hB hsym).toDA)
    (toLang := fun B hB hsym => language (B.toDPAOn hB hsym))
    (InD := InIP) (constr := constructInIP) (L := language (A.toDPA hA))
    (fun hD hsymD hDtriv => constructInIP_spec hA hD hsymD hDtriv)
  exact ⟨h.1, fun hn hIP => h.2 hn (inIP₀_iff.1 hIP)⟩

/-- **Corollary (`main.tex:400-402`, $\mathbb{IB}$ correctness & construction)**. -/
theorem constructInIB₀_spec {A : FinDPA} (hA : A.WellFormed) :
    (∀ B, constructInIB₀ A = some B →
      B.WellFormed ∧ A.toTS.numSymbols = B.toTS.numSymbols ∧
      ∀ (hB : B.WellFormed) (hsymB : A.toTS.numSymbols = B.toTS.numSymbols),
        language (B.toBuchiOn hB hsymB) = language (A.toDPA hA) ∧
        HasIRC (B.toBuchiOn hB hsymB).toDA (language (B.toBuchiOn hB hsymB))) ∧
    (constructInIB₀ A = none → ¬ InIB₀ (language (A.toDPA hA))) := by
  have h := constructInI₀_spec_of_d (A := A) (wf := FinDBA.WellFormed)
    (numSym := fun B => B.toTS.numSymbols) (State := fun B => Fin B.toTS.numStates)
    (toDA := fun B hB hsym => (B.toBuchiOn hB hsym).toDA)
    (toLang := fun B hB hsym => language (B.toBuchiOn hB hsym))
    (InD := InIB) (constr := constructInIB) (L := language (A.toDPA hA))
    (fun hD hsymD hDtriv => constructInIB_spec hA hD hsymD hDtriv)
  exact ⟨h.1, fun hn hIB => h.2 hn (inIB₀_iff.1 hIB)⟩

/-- **Corollary (`main.tex:400-402`, $\mathbb{IC}$ correctness & construction)**. -/
theorem constructInIC₀_spec {A : FinDPA} (hA : A.WellFormed) :
    (∀ B, constructInIC₀ A = some B →
      B.WellFormed ∧ A.toTS.numSymbols = B.toTS.numSymbols ∧
      ∀ (hB : B.WellFormed) (hsymB : A.toTS.numSymbols = B.toTS.numSymbols),
        language (B.toDCAOn hB hsymB) = language (A.toDPA hA) ∧
        HasIRC (B.toDCAOn hB hsymB).toDA (language (B.toDCAOn hB hsymB))) ∧
    (constructInIC₀ A = none → ¬ InIC₀ (language (A.toDPA hA))) := by
  have h := constructInI₀_spec_of_d (A := A) (wf := FinDCA.WellFormed)
    (numSym := fun B => B.toTS.numSymbols) (State := fun B => Fin B.toTS.numStates)
    (toDA := fun B hB hsym => (B.toDCAOn hB hsym).toDA)
    (toLang := fun B hB hsym => language (B.toDCAOn hB hsym))
    (InD := InIC) (constr := constructInIC) (L := language (A.toDPA hA))
    (fun hD hsymD hDtriv => constructInIC_spec hA hD hsymD hDtriv)
  exact ⟨h.1, fun hn hIC => h.2 hn (inIC₀_iff.1 hIC)⟩

/-- **Corollary (`main.tex:400-402`, $\mathbb{IP}$ decider correctness)**. -/
theorem decideInIP₀_eq_true_iff {A : FinDPA} (hA : A.WellFormed) :
    decideInIP₀ A = true ↔ InIP₀ (language (A.toDPA hA)) := by
  have hspec := constructInIP₀_spec hA
  rw [decideInIP₀, decideInIP]
  cases hc : constructInIP₀ A with
  | none =>
    change (constructInIP A (emptyFinDPA A.toTS.numSymbols)).isSome = true ↔ _
    change constructInIP A (emptyFinDPA A.toTS.numSymbols) = none at hc
    rw [hc]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact hspec.2 hc
  | some B =>
    change (constructInIP A (emptyFinDPA A.toTS.numSymbols)).isSome = true ↔ _
    change constructInIP A (emptyFinDPA A.toTS.numSymbols) = some B at hc
    rw [hc]; simp only [Option.isSome_some, true_iff]
    obtain ⟨hB, hsymB, hprop⟩ := hspec.1 B hc
    obtain ⟨hlang, hirc⟩ := hprop hB hsymB
    exact inIP₀_iff.2 (inIP_iff.2 ⟨B.toTS.numStates, B.toDPAOn hB hsymB,
      (dEquiv_bot_iff _ _).2 hlang, hasIRC_iff.1 hirc⟩)

/-- **Corollary (`main.tex:400-402`, $\mathbb{IB}$ decider correctness)**. -/
theorem decideInIB₀_eq_true_iff {A : FinDPA} (hA : A.WellFormed) :
    decideInIB₀ A = true ↔ InIB₀ (language (A.toDPA hA)) := by
  have hspec := constructInIB₀_spec hA
  rw [decideInIB₀, decideInIB]
  cases hc : constructInIB₀ A with
  | none =>
    change (constructInIB A (emptyFinDPA A.toTS.numSymbols)).isSome = true ↔ _
    change constructInIB A (emptyFinDPA A.toTS.numSymbols) = none at hc
    rw [hc]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact hspec.2 hc
  | some B =>
    change (constructInIB A (emptyFinDPA A.toTS.numSymbols)).isSome = true ↔ _
    change constructInIB A (emptyFinDPA A.toTS.numSymbols) = some B at hc
    rw [hc]; simp only [Option.isSome_some, true_iff]
    obtain ⟨hB, hsymB, hprop⟩ := hspec.1 B hc
    obtain ⟨hlang, hirc⟩ := hprop hB hsymB
    exact inIB₀_iff.2 (inIB_iff.2 ⟨B.toTS.numStates, B.toBuchiOn hB hsymB,
      (dEquiv_bot_iff _ _).2 hlang, hasIRC_iff.1 hirc⟩)

/-- **Corollary (`main.tex:400-402`, $\mathbb{IC}$ decider correctness)**. -/
theorem decideInIC₀_eq_true_iff {A : FinDPA} (hA : A.WellFormed) :
    decideInIC₀ A = true ↔ InIC₀ (language (A.toDPA hA)) := by
  have hspec := constructInIC₀_spec hA
  rw [decideInIC₀, decideInIC]
  cases hc : constructInIC₀ A with
  | none =>
    change (constructInIC A (emptyFinDPA A.toTS.numSymbols)).isSome = true ↔ _
    change constructInIC A (emptyFinDPA A.toTS.numSymbols) = none at hc
    rw [hc]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact hspec.2 hc
  | some B =>
    change (constructInIC A (emptyFinDPA A.toTS.numSymbols)).isSome = true ↔ _
    change constructInIC A (emptyFinDPA A.toTS.numSymbols) = some B at hc
    rw [hc]; simp only [Option.isSome_some, true_iff]
    obtain ⟨hB, hsymB, hprop⟩ := hspec.1 B hc
    obtain ⟨hlang, hirc⟩ := hprop hB hsymB
    exact inIC₀_iff.2 (inIC_iff.2 ⟨B.toTS.numStates, B.toDCAOn hB hsymB,
      (dEquiv_bot_iff _ _).2 hlang, hasIRC_iff.1 hirc⟩)

/-- **Corollary (`main.tex:400-402`, $\mathbb{IP}$ polynomial-time certificate)**. -/
theorem computableInPolyTime_constructInIP₀ :
    ComputableInPolyTime constructInIP₀ encFinDPA (encOption encFinDPA) :=
  computableInPolyTime_constructInIP_comp ComputableInPolyTime.id' computableInPolyTime_emptyFinDPA

/-- **Corollary (`main.tex:400-402`, $\mathbb{IB}$ polynomial-time certificate)**. -/
theorem computableInPolyTime_constructInIB₀ :
    ComputableInPolyTime constructInIB₀ encFinDPA (encOption encFinDBA) :=
  computableInPolyTime_constructInIB_comp ComputableInPolyTime.id' computableInPolyTime_emptyFinDPA

/-- **Corollary (`main.tex:400-402`, $\mathbb{IC}$ polynomial-time certificate)**. -/
theorem computableInPolyTime_constructInIC₀ :
    ComputableInPolyTime constructInIC₀ encFinDPA (encOption encFinDCA) :=
  computableInPolyTime_constructInIC_comp ComputableInPolyTime.id' computableInPolyTime_emptyFinDPA

/-- **Corollary (`main.tex:400-402`, $\mathbb{IP}$ decider polynomial-time certificate)**. -/
theorem computableInPolyTime_decideInIP₀ :
    ComputableInPolyTime decideInIP₀ encFinDPA encBool :=
  ComputableInPolyTime.optionIsSome computableInPolyTime_constructInIP₀

/-- **Corollary (`main.tex:400-402`, $\mathbb{IB}$ decider polynomial-time certificate)**. -/
theorem computableInPolyTime_decideInIB₀ :
    ComputableInPolyTime decideInIB₀ encFinDPA encBool :=
  ComputableInPolyTime.optionIsSome computableInPolyTime_constructInIB₀

/-- **Corollary (`main.tex:400-402`, $\mathbb{IC}$ decider polynomial-time certificate)**. -/
theorem computableInPolyTime_decideInIC₀ :
    ComputableInPolyTime decideInIC₀ encFinDPA encBool :=
  ComputableInPolyTime.optionIsSome computableInPolyTime_constructInIC₀

end EmptyDontCareCorollary

end Papers.arxiv_2211_08787
