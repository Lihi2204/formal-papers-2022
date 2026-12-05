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

public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2211_08787.Encodings
public import Papers.arxiv_2211_08787.NPHardnessGraph
public import Papers.arxiv_2211_08787.PriorityOptimization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# NP-Hardness of Don't-Care Minimization for IRC Automata (`main.tex:505-650`)

Formalizes Definition `def:d-min_w_irc` (`main.tex:507-509`) and **Theorem `thm:NPhard`**
(`main.tex:512-514, 647-650`) of Löding & Stachon (`arXiv:2211.08787`):

* `DMinIRCDPA`, `DMinIRCDCA`, `DMinIRCDBA`: concrete decision problems for $D$-minimization of
  deterministic parity, co-Büchi, and Büchi automata with informative right-congruence under
  standard binary encodings (`encDMinDPA`, `encDMinDCA`, `encDMinDBA`).
* Explicit polynomial-time reductions from `Cslib.Complexity.ThreeColoring`
  (`reduceThreeColoringToDMinDPA`, `reduceThreeColoringToDMinDCA`,
  `reduceThreeColoringToDMinDBA`) with native multi-tape Turing-machine `ComputableInPolyTime`
  certificates.
* `dMinIRCDPA_npHard`, `dMinIRCDCA_npHard`, `dMinIRCDBA_npHard` (`thm:NPhard`): NP-hardness of
  the $D$-minimization problem for IRC across DPA, DCA, and DBA.
-/

public section

namespace Papers.arxiv_2211_08787

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Cslib.Complexity Filter Set
open Turing.MultiTapeTM
open scoped Cslib.ωSequence

/-! ### Definition `def:d-min_w_irc` (`main.tex:507-509`) -/

section ProblemDefinitions

/-- Binary bitstring encoding for instances `((A, D), k)` of `DMinIRCDPA`. -/
def encDMinDPA : ((FinDPA × FinDPA) × ℕ) ↪ List Bool :=
  encPair (encPair encFinDPA encFinDPA) encNat

/-- Binary bitstring encoding for instances `((A, D), k)` of `DMinIRCDCA`. -/
def encDMinDCA : ((FinDCA × FinDPA) × ℕ) ↪ List Bool :=
  encPair (encPair encFinDCA encFinDPA) encNat

/-- Binary bitstring encoding for instances `((A, D), k)` of `DMinIRCDBA`. -/
def encDMinDBA : ((FinDBA × FinDPA) × ℕ) ↪ List Bool :=
  encPair (encPair encFinDBA encFinDPA) encNat

/-- **Definition `def:d-min_w_irc` (`main.tex:507-509`, DPA)**:
Given a well-formed DPA `A` with informative right-congruence, a well-formed DPA `D` over the
same alphabet whose language has trivial right-congruence, and `k : ℕ`, does there exist a
$D$-minimal DPA `B` for `L(A)` with at most `k` states? -/
def DMinIRCDPA : Set ((FinDPA × FinDPA) × ℕ) :=
  { inst |
    ∃ (hA : inst.1.1.WellFormed) (hD : inst.1.2.WellFormed)
      (hsym : inst.1.1.toTS.numSymbols = inst.1.2.toTS.numSymbols),
      HasIRC (inst.1.1.toDPA hA).toDA (language (inst.1.1.toDPA hA)) ∧
      HasTrivialRightCongruence (language (inst.1.2.toDPAOn hD hsym)) ∧
      ∃ (m : ℕ) (B : DPA (Fin m) (Fin inst.1.1.toTS.numSymbols)),
        m ≤ inst.2 ∧
        DEquiv (language (inst.1.2.toDPAOn hD hsym)) (language (inst.1.1.toDPA hA)) (language B) ∧
        IsDMinimalDPA (language (inst.1.2.toDPAOn hD hsym)) B }

/-- **Definition `def:d-min_w_irc` (`main.tex:507-509`, DCA)**:
Given a well-formed DCA `A` with informative right-congruence, a well-formed DPA `D` over the
same alphabet whose language has trivial right-congruence, and `k : ℕ`, does there exist a
$D$-minimal DCA `B` for `L(A)` with at most `k` states? -/
def DMinIRCDCA : Set ((FinDCA × FinDPA) × ℕ) :=
  { inst |
    ∃ (hA : inst.1.1.WellFormed) (hD : inst.1.2.WellFormed)
      (hsym : inst.1.1.toTS.numSymbols = inst.1.2.toTS.numSymbols),
      HasIRC (inst.1.1.toDCA hA).toDA (language (inst.1.1.toDCA hA)) ∧
      HasTrivialRightCongruence (language (inst.1.2.toDPAOn hD hsym)) ∧
      ∃ (m : ℕ) (B : DCA (Fin m) (Fin inst.1.1.toTS.numSymbols)),
        m ≤ inst.2 ∧
        DEquiv (language (inst.1.2.toDPAOn hD hsym)) (language (inst.1.1.toDCA hA)) (language B) ∧
        IsDMinimalDCA (language (inst.1.2.toDPAOn hD hsym)) B }

/-- **Definition `def:d-min_w_irc` (`main.tex:507-509`, DBA)**:
Given a well-formed DBA `A` with informative right-congruence, a well-formed DPA `D` over the
same alphabet whose language has trivial right-congruence, and `k : ℕ`, does there exist a
$D$-minimal DBA `B` for `L(A)` with at most `k` states? -/
def DMinIRCDBA : Set ((FinDBA × FinDPA) × ℕ) :=
  { inst |
    ∃ (hA : inst.1.1.WellFormed) (hD : inst.1.2.WellFormed)
      (hsym : inst.1.1.toTS.numSymbols = inst.1.2.toTS.numSymbols),
      HasIRC (inst.1.1.toBuchi hA).toDA (language (inst.1.1.toBuchi hA)) ∧
      HasTrivialRightCongruence (language (inst.1.2.toDPAOn hD hsym)) ∧
      ∃ (m : ℕ) (B : DA.Buchi (Fin m) (Fin inst.1.1.toTS.numSymbols)),
        m ≤ inst.2 ∧
        DEquiv (language (inst.1.2.toDPAOn hD hsym)) (language (inst.1.1.toBuchi hA)) (language B) ∧
        IsDMinimalDBA (language (inst.1.2.toDPAOn hD hsym)) B }

end ProblemDefinitions

/-! ### Alphabet and State Transport Helpers -/

section Transport

private def mapωLang {Alph' Alph : Type*} (e : Alph' ≃ Alph) (L : ωLanguage Alph) :
    ωLanguage Alph' :=
  { γ : ωSequence Alph' | γ.map e ∈ L }

private theorem mem_mapωLang_iff {Alph' Alph : Type*} (e : Alph' ≃ Alph) (L : ωLanguage Alph)
    (γ : ωSequence Alph') : γ ∈ mapωLang e L ↔ γ.map e ∈ L :=
  Iff.rfl

private theorem map_append_ωSequence {Alph' Alph : Type*} (f : Alph' → Alph)
    (w : List Alph') (γ : ωSequence Alph') :
    (w ++ω γ).map f = w.map f ++ω γ.map f := by
  apply ωSequence.ext
  intro i
  simp only [ωSequence.get_map]
  by_cases hi : i < w.length
  · rw [ωSequence.get_append_left i w γ hi,
      ωSequence.get_append_left i (w.map f) (γ.map f) (by simp [hi]), List.getElem_map]
  · have hge : w.length ≤ i := Nat.le_of_not_lt hi
    have hsub : i = w.length + (i - w.length) := (Nat.add_sub_cancel' hge).symm
    have hsub' : i = (w.map f).length + (i - w.length) := by simp [← hsub]
    conv_lhs => rw [hsub, ωSequence.get_append_right]
    conv_rhs => rw [hsub', ωSequence.get_append_right]
    rfl

private theorem map_comp_symm {Alph' Alph : Type*} (e : Alph' ≃ Alph) (γ : ωSequence Alph) :
    (γ.map e.symm).map e = γ := by
  apply ωSequence.ext; intro i; simp

private theorem hasTrivialRightCongruence_mapωLang {Alph' Alph : Type*} (e : Alph' ≃ Alph)
    {D : ωLanguage Alph} (hD : HasTrivialRightCongruence D) :
    HasTrivialRightCongruence (mapωLang e D) := by
  rw [hasTrivialRightCongruence_iff_prefix_invariant] at hD ⊢
  intro u γ
  rw [mem_mapωLang_iff, mem_mapωLang_iff, map_append_ωSequence]
  exact hD (u.map e) (γ.map e)

private theorem dEquiv_mapωLang_iff {Alph' Alph : Type*} (e : Alph' ≃ Alph)
    (D L₁ L₂ : ωLanguage Alph) :
    DEquiv (mapωLang e D) (mapωLang e L₁) (mapωLang e L₂) ↔ DEquiv D L₁ L₂ := by
  rw [dEquiv_iff, dEquiv_iff]
  constructor
  · intro h γ hγD
    have h1 := h (γ.map e.symm) (by rw [mem_mapωLang_iff, map_comp_symm]; exact hγD)
    simpa only [mem_mapωLang_iff, map_comp_symm] using h1
  · intro h γ hγD
    exact h (γ.map e) hγD

private theorem da_mtr_transport {Q' Q Alph' Alph : Type*}
    (T' : DA Q' Alph') (T : DA Q Alph) (eQ : Q' ≃ Q) (eA : Alph' ≃ Alph)
    (htr : ∀ q a, eQ (T'.tr q a) = T.tr (eQ q) (eA a)) (q : Q') (w : List Alph') :
    eQ (T'.mtr q w) = T.mtr (eQ q) (w.map eA) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change eQ (T'.mtr (T'.tr q a) w) = T.mtr (T.tr (eQ q) (eA a)) (w.map eA)
    rw [ih (T'.tr q a), htr q a]

private theorem da_run_transport {Q' Q Alph' Alph : Type*}
    (T' : DA Q' Alph') (T : DA Q Alph) (eQ : Q' ≃ Q) (eA : Alph' ≃ Alph)
    (hstart : eQ T'.start = T.start)
    (htr : ∀ q a, eQ (T'.tr q a) = T.tr (eQ q) (eA a)) (γ : ωSequence Alph') :
    (T'.run γ).map eQ = T.run (γ.map eA) := by
  apply ωSequence.ext
  intro n
  induction n with
  | zero => exact hstart
  | succ n ih =>
    simp only [ωSequence.get_map, DA.run_succ] at ih ⊢
    rw [htr, ih]

private theorem dpa_language_transport {Q' Q Alph' Alph : Type*} [Finite Q']
    (A' : DPA Q' Alph') (A : DPA Q Alph) (eQ : Q' ≃ Q) (eA : Alph' ≃ Alph)
    (hstart : eQ A'.start = A.start)
    (htr : ∀ q a, eQ (A'.tr q a) = A.tr (eQ q) (eA a))
    (hprio : ∀ q, A'.prio q = A.prio (eQ q)) :
    language A' = mapωLang eA (language A) := by
  apply SetLike.ext
  intro γ
  rw [mem_mapωLang_iff, DPA.mem_language_iff, DPA.mem_language_iff]
  have hinf : (A.run (γ.map eA)).infOcc = eQ '' (A'.run γ).infOcc := by
    rw [← da_run_transport A'.toDA A.toDA eQ eA hstart htr γ]
    exact infOcc_map_of_finite eQ (A'.run γ)
  rw [hinf]
  constructor
  · rintro ⟨m, hme, ⟨q, hq, hqm⟩, hle⟩
    refine ⟨m, hme, ⟨eQ q, ⟨q, hq, rfl⟩, (hprio q).symm.trans hqm⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩; rw [← hprio r]; exact hle r hr
  · rintro ⟨m, hme, ⟨_, ⟨q, hq, rfl⟩, hqm⟩, hle⟩
    exact ⟨m, hme, ⟨q, hq, (hprio q).trans hqm⟩,
      fun r hr => (hprio r).symm ▸ hle (eQ r) ⟨r, hr, rfl⟩⟩

private theorem dca_language_transport {Q' Q Alph' Alph : Type*} [Finite Q']
    (A' : DCA Q' Alph') (A : DCA Q Alph) (eQ : Q' ≃ Q) (eA : Alph' ≃ Alph)
    (hstart : eQ A'.start = A.start)
    (htr : ∀ q a, eQ (A'.tr q a) = A.tr (eQ q) (eA a))
    (hacc : ∀ q, q ∈ A'.accept ↔ eQ q ∈ A.accept) :
    language A' = mapωLang eA (language A) := by
  apply SetLike.ext
  intro γ
  rw [mem_mapωLang_iff, DCA.mem_language_iff, DCA.mem_language_iff]
  have hinf : (A.run (γ.map eA)).infOcc = eQ '' (A'.run γ).infOcc := by
    rw [← da_run_transport A'.toDA A.toDA eQ eA hstart htr γ]
    exact infOcc_map_of_finite eQ (A'.run γ)
  rw [hinf]
  constructor
  · rintro h _ ⟨q, hq, rfl⟩; exact (hacc q).1 (h hq)
  · intro h q hq; exact (hacc q).2 (h ⟨q, hq, rfl⟩)

private theorem buchi_language_transport {Q' Q Alph' Alph : Type*} [Finite Q']
    (A' : DA.Buchi Q' Alph') (A : DA.Buchi Q Alph) (eQ : Q' ≃ Q) (eA : Alph' ≃ Alph)
    (hstart : eQ A'.start = A.start)
    (htr : ∀ q a, eQ (A'.tr q a) = A.tr (eQ q) (eA a))
    (hacc : ∀ q, q ∈ A'.accept ↔ eQ q ∈ A.accept) :
    language A' = mapωLang eA (language A) := by
  have _ : Finite Q := Finite.of_equiv Q' eQ
  apply SetLike.ext
  intro γ
  rw [mem_mapωLang_iff, buchi_mem_language_iff_infOcc, buchi_mem_language_iff_infOcc]
  have hinf : (A.run (γ.map eA)).infOcc = eQ '' (A'.run γ).infOcc := by
    rw [← da_run_transport A'.toDA A.toDA eQ eA hstart htr γ]
    exact infOcc_map_of_finite eQ (A'.run γ)
  rw [hinf]
  constructor
  · rintro ⟨q, hq, hqa⟩; exact ⟨eQ q, ⟨q, hq, rfl⟩, (hacc q).1 hqa⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, hqa⟩; exact ⟨q, hq, (hacc q).2 hqa⟩

private theorem hasIRC_transport {Q' Q Alph' Alph : Type*}
    (T' : DA Q' Alph') (T : DA Q Alph) (eQ : Q' ≃ Q) (eA : Alph' ≃ Alph)
    (hstart : eQ T'.start = T.start)
    (htr : ∀ q a, eQ (T'.tr q a) = T.tr (eQ q) (eA a))
    {L : ωLanguage Alph} (hIRC : HasIRC T L) :
    HasIRC T' (mapωLang eA L) := by
  rw [hasIRC_iff, hasInformativeDCongruence_iff] at hIRC ⊢
  refine ⟨?_, fun u v => ?_⟩
  · rw [allReachable_iff]
    intro q'
    obtain ⟨w, hw⟩ := reachableFrom_iff.1 ((allReachable_iff.1 hIRC.1) (eQ q'))
    rw [reachableFrom_iff]
    refine ⟨w.map eA.symm, eQ.injective ?_⟩
    rw [da_mtr_transport T' T eQ eA htr, hstart, List.map_map]
    have heq : eA ∘ eA.symm = id := funext eA.apply_symm_apply
    rw [heq, List.map_id, hw]
  · have h1 : T'.mtr T'.start u = T'.mtr T'.start v ↔
        T.mtr T.start (u.map eA) = T.mtr T.start (v.map eA) := by
      rw [← eQ.injective.eq_iff, da_mtr_transport T' T eQ eA htr,
        da_mtr_transport T' T eQ eA htr, hstart]
    rw [h1, hIRC.2 (u.map eA) (v.map eA)]
    constructor
    · intro hr γ _
      rw [mem_mapωLang_iff, mem_mapωLang_iff, map_append_ωSequence, map_append_ωSequence]
      exact hr (γ.map eA) (Set.notMem_empty _)
    · intro hr γ _
      have := hr (γ.map eA.symm) (Set.notMem_empty _)
      rw [mem_mapωLang_iff, mem_mapωLang_iff, map_append_ωSequence, map_append_ωSequence,
        map_comp_symm] at this
      exact this

private def reindexDPAAlph {Q Alph' Alph : Type*} (B : DPA Q Alph') (eA : Alph' ≃ Alph) :
    DPA Q Alph where
  start := B.start
  tr q a := B.tr q (eA.symm a)
  prio := B.prio

private def reindexDCAAlph {Q Alph' Alph : Type*} (B : DCA Q Alph') (eA : Alph' ≃ Alph) :
    DCA Q Alph where
  start := B.start
  tr q a := B.tr q (eA.symm a)
  accept := B.accept

private def reindexDBAAlph {Q Alph' Alph : Type*} (B : DA.Buchi Q Alph') (eA : Alph' ≃ Alph) :
    DA.Buchi Q Alph where
  start := B.start
  tr q a := B.tr q (eA.symm a)
  accept := B.accept

private theorem language_reindexDPAAlph {Q Alph' Alph : Type*} [Finite Q]
    (B : DPA Q Alph') (eA : Alph' ≃ Alph) :
    language B = mapωLang eA (language (reindexDPAAlph B eA)) :=
  dpa_language_transport B (reindexDPAAlph B eA) (Equiv.refl Q) eA rfl
    (fun q a => by simp [reindexDPAAlph]) (fun _ => rfl)

private theorem language_reindexDCAAlph {Q Alph' Alph : Type*} [Finite Q]
    (B : DCA Q Alph') (eA : Alph' ≃ Alph) :
    language B = mapωLang eA (language (reindexDCAAlph B eA)) :=
  dca_language_transport B (reindexDCAAlph B eA) (Equiv.refl Q) eA rfl
    (fun q a => by simp [reindexDCAAlph]) (fun _ => Iff.rfl)

private theorem language_reindexDBAAlph {Q Alph' Alph : Type*} [Finite Q]
    (B : DA.Buchi Q Alph') (eA : Alph' ≃ Alph) :
    language B = mapωLang eA (language (reindexDBAAlph B eA)) :=
  buchi_language_transport B (reindexDBAAlph B eA) (Equiv.refl Q) eA rfl
    (fun q a => by simp [reindexDBAAlph]) (fun _ => Iff.rfl)

end Transport

/-! ### Concrete Polynomial-Time Reduction from `ThreeColoring` -/

section ConcreteReduction

/-- Executable check whether a `Cslib.Complexity.Graph` has at least one edge between distinct
declared vertices. -/
@[expose]
def hasEdgeBool (G : Graph) : Bool :=
  let V := G.distinctVertices
  V.any fun u => V.any fun v => G.adjBool u v

/-- Concrete transition system of $\mathcal{A}_G$ for `n` vertices (`n + 1` states, `2 * n`
alphabet symbols). -/
@[expose]
def concreteGraphTS (n : ℕ) : FinTS where
  table := (List.range (n + 1)).map fun q =>
    (List.range (n + n)).map fun a =>
      if decide (q = 0) then
        if decide (a < n) then a + 1 else 0
      else if decide (a + 1 = q) || decide (a + 1 = n + q) then q else 0
  start := 0

/-- Concrete DPA $\mathcal{A}_G$ for a `Cslib.Complexity.Graph`. -/
@[expose]
def concreteGraphDPA (G : Graph) : FinDPA :=
  let n := G.distinctVertices.length
  { toTS := concreteGraphTS n
    prio := (List.range (n + 1)).map fun q => if decide (q = 0) then 1 else 0 }

/-- Concrete DCA $\mathcal{A}_G$ for a `Cslib.Complexity.Graph`. -/
@[expose]
def concreteGraphDCA (G : Graph) : FinDCA :=
  let n := G.distinctVertices.length
  { toTS := concreteGraphTS n
    accept := (List.range (n + 1)).map fun q => !(decide (q = 0)) }

/-- Concrete dual DBA $\overline{\mathcal{A}_G}$ for a `Cslib.Complexity.Graph`. -/
@[expose]
def concreteGraphDBA (G : Graph) : FinDBA :=
  let n := G.distinctVertices.length
  { toTS := concreteGraphTS n
    accept := (List.range (n + 1)).map fun q => decide (q = 0) }

/-- Concrete don't-care DPA $\mathcal{D}_G$ (`3 * n + 1` states, `2 * n` symbols). -/
@[expose]
def concreteGraphDontCareDPA (G : Graph) : FinDPA :=
  let V := G.distinctVertices
  let n := V.length
  let row0 := (List.range (n + n)).map fun a =>
    if decide (a < n) then a + a + a + 2 else 0
  let pairs := listCartesian (List.range n) [0, 1, 2]
  let rows := pairs.map fun ui =>
    (List.range (n + n)).map fun a =>
      if decide (a < n) then
        if decide (ui.1 = a) then a + a + a + 1
        else if G.adjBool (V.getD ui.1 0) (V.getD a 0) then a + a + a + 3
        else a + a + a + 2
      else 0
  { toTS := { table := row0 :: rows, start := 0 }
    prio := 4 :: pairs.map fun ui => ui.2 + 1 }

/-- Fixed 3-colorable graph with one edge ($K_2$), used as the constant yes-instance when the input
graph has no edges. -/
@[expose]
def k2Graph : Graph :=
  { vertices := [0, 1], edges := [(0, 1)] }

/-- Polynomial-time reduction from `ThreeColoring` to `DMinIRCDPA`. -/
@[expose]
def reduceThreeColoringToDMinDPA (G : Graph) : (FinDPA × FinDPA) × ℕ :=
  if hasEdgeBool G then ((concreteGraphDPA G, concreteGraphDontCareDPA G), 4)
  else ((concreteGraphDPA k2Graph, concreteGraphDontCareDPA k2Graph), 4)

/-- Polynomial-time reduction from `ThreeColoring` to `DMinIRCDCA`. -/
@[expose]
def reduceThreeColoringToDMinDCA (G : Graph) : (FinDCA × FinDPA) × ℕ :=
  if hasEdgeBool G then ((concreteGraphDCA G, concreteGraphDontCareDPA G), 4)
  else ((concreteGraphDCA k2Graph, concreteGraphDontCareDPA k2Graph), 4)

/-- Polynomial-time reduction from `ThreeColoring` to `DMinIRCDBA`. -/
@[expose]
def reduceThreeColoringToDMinDBA (G : Graph) : (FinDBA × FinDPA) × ℕ :=
  if hasEdgeBool G then ((concreteGraphDBA G, concreteGraphDontCareDPA G), 4)
  else ((concreteGraphDBA k2Graph, concreteGraphDontCareDPA k2Graph), 4)

private def graphOnFin (G : Graph) : SimpleGraph (Fin G.distinctVertices.length) :=
  G.induced.comap G.vertexEquiv

private instance instDecidableRelGraphOnFin (G : Graph) : DecidableRel (graphOnFin G).Adj :=
  fun u v =>
    decidable_of_iff (G.adjBool (G.distinctVertices.getD u.1 0) (G.distinctVertices.getD v.1 0) =
      true) (by
        simp only [graphOnFin, SimpleGraph.comap_adj, Graph.induced_adj, Graph.adjBool_eq_true_iff,
          Graph.vertexEquiv_apply])

private theorem graphOnFin_adj_iff (G : Graph) (u v : Fin G.distinctVertices.length) :
    (graphOnFin G).Adj u v ↔
      G.adjBool (G.distinctVertices.getD u.1 0) (G.distinctVertices.getD v.1 0) = true := by
  simp only [graphOnFin, SimpleGraph.comap_adj, Graph.induced_adj, Graph.adjBool_eq_true_iff,
    Graph.vertexEquiv_apply]

private theorem graph_mem_KColoring_iff_graphOnFin (G : Graph) (k : ℕ) :
    G ∈ KColoring k ↔ (graphOnFin G).Colorable k := by
  change G.induced.Colorable k ↔ (G.induced.comap G.vertexEquiv).Colorable k
  constructor
  · rintro ⟨col⟩
    exact ⟨SimpleGraph.Coloring.mk (fun i => col (G.vertexEquiv i)) fun {u v} huv =>
      col.valid huv⟩
  · rintro ⟨col⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => col (G.vertexEquiv.symm v)) fun {u v} huv => ?_⟩
    apply col.valid
    simpa only [SimpleGraph.comap_adj, Equiv.apply_symm_apply] using huv

private theorem hasEdgeBool_eq_true_iff (G : Graph) :
    hasEdgeBool G = true ↔ ∃ u v : Fin G.distinctVertices.length, (graphOnFin G).Adj u v := by
  simp only [hasEdgeBool, List.any_eq_true]
  constructor
  · rintro ⟨u, hu, v, hv, hadj⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    refine ⟨⟨i, hi⟩, ⟨j, hj⟩, ?_⟩
    rw [graphOnFin_adj_iff, List.getD_eq_getElem _ 0 hi, List.getD_eq_getElem _ 0 hj]
    exact hadj
  · rintro ⟨i, j, hadj⟩
    rw [graphOnFin_adj_iff, List.getD_eq_getElem _ 0 i.2, List.getD_eq_getElem _ 0 j.2] at hadj
    exact ⟨G.distinctVertices[i.1]'i.2, List.getElem_mem i.2,
      G.distinctVertices[j.1]'j.2, List.getElem_mem j.2, hadj⟩

private theorem listCartesian_three_len (l : List ℕ) :
    (listCartesian l [0, 1, 2]).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change ([0, 1, 2].map (fun y => (x, y)) ++ listCartesian xs [0, 1, 2]).length =
      3 * (xs.length + 1)
    rw [List.length_append, List.length_map, ih]
    simp; omega

private theorem listCartesian_three_getElem (l : List ℕ) (u i : ℕ) (hu : u < l.length)
    (hi : i < 3) :
    (listCartesian l [0, 1, 2])[3 * u + i]'(by rw [listCartesian_three_len]; omega) =
      (l[u]'hu, i) := by
  induction l generalizing u with
  | nil => simp at hu
  | cons x xs ih =>
    cases u with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, listCartesian_cons]
      rw [List.getElem_append_left (by simp; omega)]
      interval_cases i <;> rfl
    | succ u =>
      simp only [listCartesian_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega)]
      have hidx : 3 * (u + 1) + i - ([0, 1, 2].map fun y => (x, y)).length = 3 * u + i := by
        simp; omega
      simp only [hidx]
      exact ih u (by simpa using hu)

private def alphEquivFin (n : ℕ) : Fin (n + n) ≃ Fin n ⊕ Fin n where
  toFun a := if h : a.1 < n then Sum.inl ⟨a.1, h⟩ else Sum.inr ⟨a.1 - n, by omega⟩
  invFun
    | Sum.inl u => ⟨u.1, by omega⟩
    | Sum.inr u => ⟨n + u.1, by omega⟩
  left_inv a := by
    dsimp only
    split_ifs with h
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp only; omega)
  right_inv x := by
    cases x with
    | inl u => simp [u.2]
    | inr u =>
      have hnot : ¬ n + u.1 < n := by omega
      simp [hnot]

private def stateEquivA (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun q := if h : q.1 = 0 then none else some ⟨q.1 - 1, by omega⟩
  invFun
    | none => ⟨0, Nat.zero_lt_succ n⟩
    | some u => ⟨u.1 + 1, by omega⟩
  left_inv q := by
    dsimp only
    split_ifs with h
    · exact Fin.ext h.symm
    · exact Fin.ext (by dsimp only; omega)
  right_inv x := by
    cases x with
    | none => simp
    | some u => simp

private def stateEquivD (n : ℕ) : Fin (3 * n + 1) ≃ Option (Fin n × Fin 3) where
  toFun q := if h : q.1 = 0 then none
    else some (⟨(q.1 - 1) / 3, by omega⟩, ⟨(q.1 - 1) % 3, by omega⟩)
  invFun
    | none => ⟨0, Nat.zero_lt_succ _⟩
    | some (u, i) => ⟨3 * u.1 + i.1 + 1, by omega⟩
  left_inv q := by
    dsimp only
    split_ifs with h
    · exact Fin.ext h.symm
    · exact Fin.ext (by
        have hdm := Nat.div_add_mod (q.1 - 1) 3
        change 3 * ((q.1 - 1) / 3) + (q.1 - 1) % 3 + 1 = q.1
        omega)
  right_inv x := by
    cases x with
    | none => simp
    | some p =>
      rcases p with ⟨u, i⟩
      have hdiv : (3 * u.1 + i.1) / 3 = u.1 := by omega
      have hmod : (3 * u.1 + i.1) % 3 = i.1 := by omega
      simp [hdiv, hmod]

private theorem concreteGraphTS_props (n : ℕ) :
    (concreteGraphTS n).WellFormed ∧
    (concreteGraphTS n).numStates = n + 1 ∧
    (concreteGraphTS n).numSymbols = n + n := by
  have hst : (concreteGraphTS n).numStates = n + 1 := by
    simp [concreteGraphTS]
  have hsym : (concreteGraphTS n).numSymbols = n + n := by
    simp only [concreteGraphTS, FinTS.numSymbols_mk]
    rw [List.range_succ_eq_map]
    simp
  refine ⟨?_, hst, hsym⟩
  rw [FinTS.wellFormed_iff, hst, hsym]
  refine ⟨by omega, by simp [concreteGraphTS], fun row hrow => ?_⟩
  simp only [concreteGraphTS, List.mem_map, List.mem_range] at hrow
  obtain ⟨q, hq, rfl⟩ := hrow
  refine ⟨by simp, fun r hr => ?_⟩
  simp only [List.mem_map, List.mem_range] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

private theorem concreteGraphTS_step_comm (n : ℕ) (hT : (concreteGraphTS n).WellFormed)
    (q : Fin (concreteGraphTS n).numStates) (a : Fin (concreteGraphTS n).numSymbols) :
    let eQ : Fin (concreteGraphTS n).numStates ≃ Option (Fin n) :=
      (finCongr (concreteGraphTS_props n).2.1).trans (stateEquivA n)
    let eA : Fin (concreteGraphTS n).numSymbols ≃ Fin n ⊕ Fin n :=
      (finCongr (concreteGraphTS_props n).2.2).trans (alphEquivFin n)
    eQ (((concreteGraphTS n).toDA hT).tr q a) = (graphDA (Fin n)).tr (eQ q) (eA a) := by
  intro eQ eA
  have hq : q.1 < n + 1 := (concreteGraphTS_props n).2.1 ▸ q.2
  have ha : a.1 < n + n := (concreteGraphTS_props n).2.2 ▸ a.2
  have hstep : (concreteGraphTS n).step q.1 a.1 =
      if q.1 = 0 then (if a.1 < n then a.1 + 1 else 0)
      else if a.1 + 1 = q.1 ∨ a.1 + 1 = n + q.1 then q.1 else 0 := by
    simp only [concreteGraphTS, FinTS.step_mk]
    rw [List.getD_eq_getElem?_getD (l := (List.range (n + 1)).map _),
      List.getElem?_map, List.getElem?_range hq, Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha,
      Option.map_some, Option.getD_some]
    simp only [decide_eq_true_eq, Bool.or_eq_true]
  change stateEquivA n ⟨(concreteGraphTS n).step q.1 a.1, _⟩ =
    (graphDA (Fin n)).tr (stateEquivA n ⟨q.1, hq⟩) (alphEquivFin n ⟨a.1, ha⟩)
  simp only [hstep, stateEquivA, alphEquivFin, Equiv.coe_fn_mk]
  by_cases hq0 : q.1 = 0
  · by_cases han : a.1 < n
    · simp [hq0, han]
    · simp [hq0, han]
  · by_cases han : a.1 < n
    · by_cases heq : q.1 - 1 = a.1
      · have h1 : a.1 + 1 = q.1 := by omega
        simp [hq0, han, heq, h1]
      · have h1 : ¬ (a.1 + 1 = q.1 ∨ a.1 + 1 = n + q.1) := by omega
        simp [hq0, han, heq, h1]
    · by_cases heq : q.1 - 1 = a.1 - n
      · have h1 : a.1 + 1 = n + q.1 := by omega
        simp [hq0, han, heq, h1]
      · have h1 : ¬ (a.1 + 1 = q.1 ∨ a.1 + 1 = n + q.1) := by omega
        simp [hq0, han, heq, h1]

private theorem concreteGraphDontCareDPA_props (G : Graph) :
    let n := G.distinctVertices.length
    (concreteGraphDontCareDPA G).WellFormed ∧
    (concreteGraphDontCareDPA G).toTS.numStates = 3 * n + 1 ∧
    (concreteGraphDontCareDPA G).toTS.numSymbols = n + n := by
  intro n
  have hst : (concreteGraphDontCareDPA G).toTS.numStates = 3 * n + 1 := by
    simp [concreteGraphDontCareDPA, listCartesian_three_len, n]
  have hsym : (concreteGraphDontCareDPA G).toTS.numSymbols = n + n := by
    simp [concreteGraphDontCareDPA, n]
  refine ⟨?_, hst, hsym⟩
  rw [FinDPA.wellFormed_iff, FinTS.wellFormed_iff, hst, hsym]
  refine ⟨⟨by omega, by simp [concreteGraphDontCareDPA], fun row hrow => ?_⟩, ?_⟩
  · simp only [concreteGraphDontCareDPA, List.mem_cons, List.mem_map] at hrow
    rcases hrow with rfl | ⟨ui, hui, rfl⟩
    · refine ⟨by simp [n], fun r hr => ?_⟩
      simp only [List.mem_map, List.mem_range] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    · refine ⟨by simp [n], fun r hr => ?_⟩
      simp only [List.mem_map, List.mem_range] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
  · simp [concreteGraphDontCareDPA, listCartesian_three_len, n]

private theorem concreteGraphDontCareDPA_transport (G : Graph)
    (hD : (concreteGraphDontCareDPA G).WellFormed)
    (hsym : (concreteGraphTS G.distinctVertices.length).numSymbols =
      (concreteGraphDontCareDPA G).toTS.numSymbols) :
    let n := G.distinctVertices.length
    let eA : Fin (concreteGraphTS n).numSymbols ≃ Fin n ⊕ Fin n :=
      (finCongr (concreteGraphTS_props n).2.2).trans (alphEquivFin n)
    language ((concreteGraphDontCareDPA G).toDPAOn hD hsym) =
      mapωLang eA (language (graphDontCareDPA (graphOnFin G))) := by
  intro n eA
  let eQ : Fin (concreteGraphDontCareDPA G).toTS.numStates ≃ Option (Fin n × Fin 3) :=
    (finCongr (concreteGraphDontCareDPA_props G).2.1).trans (stateEquivD n)
  refine dpa_language_transport ((concreteGraphDontCareDPA G).toDPAOn hD hsym)
    (graphDontCareDPA (graphOnFin G)) eQ eA rfl (fun q a => ?_) (fun q => ?_)
  · have hq : q.1 < 3 * n + 1 := (concreteGraphDontCareDPA_props G).2.1 ▸ q.2
    have ha : a.1 < n + n := (concreteGraphTS_props n).2.2 ▸ a.2
    change stateEquivD n ⟨(concreteGraphDontCareDPA G).toTS.step q.1 a.1, _⟩ =
      (graphDontCareDPA (graphOnFin G)).tr (stateEquivD n ⟨q.1, hq⟩) (alphEquivFin n ⟨a.1, ha⟩)
    by_cases hq0 : q.1 = 0
    · have hstep : (concreteGraphDontCareDPA G).toTS.step q.1 a.1 =
          if a.1 < n then a.1 + a.1 + a.1 + 2 else 0 := by
        rw [hq0]
        simp only [concreteGraphDontCareDPA, FinTS.step_mk]
        rw [List.getD_cons_zero, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (show a.1 < G.distinctVertices.length + G.distinctVertices.length
            from ha), Option.map_some, Option.getD_some]
        simp only [decide_eq_true_eq]
        rfl
      by_cases han : a.1 < n
      · have hstep' : (concreteGraphDontCareDPA G).toTS.step q.1 a.1 = a.1 + a.1 + a.1 + 2 := by
          simp only [hstep, han, ↓reduceIte]
        refine (congrArg (stateEquivD n)
          (Fin.ext (b := ⟨a.1 + a.1 + a.1 + 2, by omega⟩) hstep')).trans ?_
        simp only [stateEquivD, alphEquivFin, Equiv.coe_fn_mk, hq0, han,
          ↓reduceDIte, graphDontCareDPA_tr_none_inl, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
          and_false, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq]
        exact ⟨by omega, Fin.ext (by simp; omega)⟩
      · have hstep' : (concreteGraphDontCareDPA G).toTS.step q.1 a.1 = 0 := by
          simp only [hstep, han, ↓reduceIte]
        refine (congrArg (stateEquivD n)
          (Fin.ext (b := ⟨0, by omega⟩) hstep')).trans ?_
        simp [stateEquivD, alphEquivFin, hq0, han]
    · let q' := q.1 - 1
      have hq_eq : q.1 = q' + 1 := by omega
      have hq'lt : q' < 3 * n := by omega
      let u := q' / 3
      let i := q' % 3
      have hu : u < n := by omega
      have hi : i < 3 := by omega
      have hq'eq : q' = 3 * u + i := by omega
      have hp_get : (listCartesian (List.range n) [0, 1, 2])[q']'(by
          rw [listCartesian_three_len, List.length_range]; exact hq'lt) = (u, i) := by
        have h1 := listCartesian_three_getElem (List.range n) u i (by simp [hu]) hi
        simp only [List.getElem_range] at h1
        convert h1 using 2
      have hstep : (concreteGraphDontCareDPA G).toTS.step q.1 a.1 =
          if a.1 < n then
            if u = a.1 then a.1 + a.1 + a.1 + 1
            else if G.adjBool (G.distinctVertices.getD u 0)
              (G.distinctVertices.getD a.1 0) then a.1 + a.1 + a.1 + 3
            else a.1 + a.1 + a.1 + 2
          else 0 := by
        rw [hq_eq]
        simp only [concreteGraphDontCareDPA, FinTS.step_mk]
        rw [List.getD_cons_succ, List.getD_eq_getElem?_getD (l := List.map _ _),
          List.getElem?_map, List.getElem?_eq_getElem (by
            rw [listCartesian_three_len, List.length_range]; exact hq'lt),
          hp_get, Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range (show a.1 < G.distinctVertices.length +
            G.distinctVertices.length from ha), Option.map_some, Option.getD_some]
        simp only [decide_eq_true_eq]
        rfl
      by_cases han : a.1 < n
      · by_cases hua : u = a.1
        · have hstep' : (concreteGraphDontCareDPA G).toTS.step q.1 a.1 = a.1 + a.1 + a.1 + 1 := by
            simp only [hstep, han, hua, ↓reduceIte]
          refine (congrArg (stateEquivD n)
            (Fin.ext (b := ⟨a.1 + a.1 + a.1 + 1, by omega⟩) hstep')).trans ?_
          have hfin : (⟨(q.1 - 1) / 3, by omega⟩ : Fin n) = ⟨a.1, han⟩ := Fin.ext (by omega)
          simp only [stateEquivD, alphEquivFin, Equiv.coe_fn_mk, hq0, han, hfin,
            ↓reduceDIte, graphDontCareDPA_tr_some_inl, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq]
          exact ⟨by omega, Fin.ext (by simp; omega)⟩
        · have hfin_ne : (⟨(q.1 - 1) / 3, by omega⟩ : Fin n) ≠ ⟨a.1, han⟩ :=
            fun h => hua (by have := congrArg Fin.val h; omega)
          by_cases hadj : (graphOnFin G).Adj ⟨u, hu⟩ ⟨a.1, han⟩
          · have hadjB : G.adjBool (G.distinctVertices.getD u 0)
                (G.distinctVertices.getD a.1 0) = true := (graphOnFin_adj_iff G _ _).1 hadj
            have hstep' : (concreteGraphDontCareDPA G).toTS.step q.1 a.1 =
                a.1 + a.1 + a.1 + 3 := by
              simp only [hstep, han, hua, hadjB, ↓reduceIte]
            refine (congrArg (stateEquivD n)
              (Fin.ext (b := ⟨a.1 + a.1 + a.1 + 3, by omega⟩) hstep')).trans ?_
            have hadj' : (graphOnFin G).Adj ⟨(q.1 - 1) / 3, by omega⟩ ⟨a.1, han⟩ := hadj
            simp only [stateEquivD, alphEquivFin, Equiv.coe_fn_mk, hq0, han,
              hadj', hfin_ne, ↓reduceDIte, graphDontCareDPA_tr_some_inl, ↓reduceIte,
              Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, Option.some.injEq,
              Prod.mk.injEq, Fin.mk.injEq]
            exact ⟨by omega, Fin.ext (by simp; omega)⟩
          · have hadjB : G.adjBool (G.distinctVertices.getD u 0)
                (G.distinctVertices.getD a.1 0) = false := by
              rw [Bool.eq_false_iff, ne_eq, ← graphOnFin_adj_iff G ⟨u, hu⟩ ⟨a.1, han⟩]
              exact hadj
            have hstep' : (concreteGraphDontCareDPA G).toTS.step q.1 a.1 =
                a.1 + a.1 + a.1 + 2 := by
              simp only [hstep, han, hua, hadjB, Bool.false_eq_true, ↓reduceIte]
            refine (congrArg (stateEquivD n)
              (Fin.ext (b := ⟨a.1 + a.1 + a.1 + 2, by omega⟩) hstep')).trans ?_
            have hadj' : ¬ (graphOnFin G).Adj ⟨(q.1 - 1) / 3, by omega⟩ ⟨a.1, han⟩ := hadj
            simp only [stateEquivD, alphEquivFin, Equiv.coe_fn_mk, hq0, han,
              hadj', hfin_ne, ↓reduceDIte, graphDontCareDPA_tr_some_inl, ↓reduceIte,
              Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, Option.some.injEq,
              Prod.mk.injEq, Fin.mk.injEq]
            exact ⟨by omega, Fin.ext (by simp; omega)⟩
      · have hstep' : (concreteGraphDontCareDPA G).toTS.step q.1 a.1 = 0 := by
          simp only [hstep, han, ↓reduceIte]
        refine (congrArg (stateEquivD n)
          (Fin.ext (b := ⟨0, by omega⟩) hstep')).trans ?_
        simp [stateEquivD, alphEquivFin, hq0, han]
  · have hq : q.1 < 3 * n + 1 := (concreteGraphDontCareDPA_props G).2.1 ▸ q.2
    change (concreteGraphDontCareDPA G).prio.getD q.1 0 =
      (graphDontCareDPA (graphOnFin G)).prio (stateEquivD n ⟨q.1, hq⟩)
    by_cases hq0 : q.1 = 0
    · have hfin0 : (⟨q.1, hq⟩ : Fin (3 * n + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hq0
      rw [hfin0, hq0]; rfl
    · let q' := q.1 - 1
      have hq_eq : q.1 = q' + 1 := by omega
      have hq'lt : q' < 3 * n := by omega
      let u := q' / 3
      let i := q' % 3
      have hu : u < n := by omega
      have hi : i < 3 := by omega
      have hq'eq : q' = 3 * u + i := by omega
      have hp_get : (listCartesian (List.range n) [0, 1, 2])[q']'(by
          rw [listCartesian_three_len, List.length_range]; exact hq'lt) = (u, i) := by
        have h1 := listCartesian_three_getElem (List.range n) u i (by simp [hu]) hi
        simp only [List.getElem_range] at h1
        convert h1 using 2
      dsimp only [concreteGraphDontCareDPA, stateEquivD, Equiv.coe_fn_mk]
      simp only [hq0, ↓reduceDIte, graphDontCareDPA_prio_some]
      rw [hq_eq, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [listCartesian_three_len, List.length_range]; exact hq'lt),
        hp_get]
      simp [i, q']

private theorem concreteGraph_hasIRC_and_dtriv (G : Graph)
    {L_tgt : ωLanguage (Fin G.distinctVertices.length ⊕ Fin G.distinctVertices.length)}
    {hT : (concreteGraphTS G.distinctVertices.length).WellFormed}
    {hD : (concreteGraphDontCareDPA G).WellFormed}
    {hsym : (concreteGraphTS G.distinctVertices.length).numSymbols =
      (concreteGraphDontCareDPA G).toTS.numSymbols}
    {L_conc : ωLanguage (Fin (concreteGraphTS G.distinctVertices.length).numSymbols)}
    (hlangA : L_conc =
      mapωLang ((finCongr (concreteGraphTS_props G.distinctVertices.length).2.2).trans
        (alphEquivFin G.distinctVertices.length)) L_tgt)
    (hIRC_tgt : HasIRC (graphDA (Fin G.distinctVertices.length)) L_tgt) :
    HasIRC ((concreteGraphTS G.distinctVertices.length).toDA hT) L_conc ∧
    HasTrivialRightCongruence (language ((concreteGraphDontCareDPA G).toDPAOn hD hsym)) := by
  let n := G.distinctVertices.length
  let hTS := concreteGraphTS_props n
  let eQ : Fin (concreteGraphTS n).numStates ≃ Option (Fin n) :=
    (finCongr hTS.2.1).trans (stateEquivA n)
  let eA : Fin (concreteGraphTS n).numSymbols ≃ Fin n ⊕ Fin n :=
    (finCongr hTS.2.2).trans (alphEquivFin n)
  refine ⟨?_, ?_⟩
  · rw [hlangA]
    exact hasIRC_transport _ _ eQ eA rfl (fun q a => concreteGraphTS_step_comm n hT q a) hIRC_tgt
  · rw [concreteGraphDontCareDPA_transport G hD hsym]
    exact hasTrivialRightCongruence_mapωLang eA (hasTrivialRightCongruence_graphDontCareDPA _)

private theorem range_map_getD_eq {α : Type*} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem dEquiv_transport_exists_iff {A B : Type} (eA : A ≃ B)
    {Fam : Type → ℕ → Type} (lang : ∀ {X n}, Fam X n → ωLanguage X)
    (reindex : ∀ {X Y n}, Fam X n → (X ≃ Y) → Fam Y n)
    (hlang : ∀ {X Y n} (M : Fam X n) (e : X ≃ Y),
      lang M = mapωLang e (lang (reindex M e)))
    (hcancel : ∀ {n} (M : Fam B n), reindex (reindex M eA.symm) eA = M)
    {D₁ L₁ : ωLanguage A} {D₂ L₂ : ωLanguage B}
    (hD : D₁ = mapωLang eA D₂) (hL : L₁ = mapωLang eA L₂) (k : ℕ) :
    (∃ (m : ℕ) (M : Fam A m), m ≤ k ∧ DEquiv D₁ L₁ (lang M)) ↔
      ∃ (m : ℕ) (M : Fam B m), m ≤ k ∧ DEquiv D₂ L₂ (lang M) := by
  constructor
  · rintro ⟨m, M, hm, hdeq⟩
    refine ⟨m, reindex M eA, hm, ?_⟩
    rw [← dEquiv_mapωLang_iff eA, ← hD, ← hL, ← hlang M eA]
    exact hdeq
  · rintro ⟨m, M, hm, hdeq⟩
    refine ⟨m, reindex M eA.symm, hm, ?_⟩
    have hM : lang (reindex M eA.symm) = mapωLang eA (lang M) := by
      have h1 := hlang (reindex M eA.symm) eA
      rwa [hcancel M] at h1
    rw [hD, hL, hM, dEquiv_mapωLang_iff]
    exact hdeq

private theorem concreteGraphDPA_correct (G : Graph) (hE : hasEdgeBool G = true) :
    ((concreteGraphDPA G, concreteGraphDontCareDPA G), 4) ∈ DMinIRCDPA ↔ G ∈ ThreeColoring := by
  let n := G.distinctVertices.length
  have hE' : ∃ u v : Fin n, (graphOnFin G).Adj u v := (hasEdgeBool_eq_true_iff G).1 hE
  have hTS := concreteGraphTS_props n
  have hA : (concreteGraphDPA G).WellFormed :=
    FinDPA.wellFormed_iff.2 ⟨hTS.1, by simp [concreteGraphDPA, hTS.2.1, n]⟩
  have hD_props := concreteGraphDontCareDPA_props G
  have hD : (concreteGraphDontCareDPA G).WellFormed := hD_props.1
  have hsym : (concreteGraphDPA G).toTS.numSymbols =
      (concreteGraphDontCareDPA G).toTS.numSymbols := hTS.2.2.trans hD_props.2.2.symm
  let eQ : Fin (concreteGraphDPA G).toTS.numStates ≃ Option (Fin n) :=
    (finCongr hTS.2.1).trans (stateEquivA n)
  let eA : Fin (concreteGraphDPA G).toTS.numSymbols ≃ Fin n ⊕ Fin n :=
    (finCongr hTS.2.2).trans (alphEquivFin n)
  have hlangA : language ((concreteGraphDPA G).toDPA hA) =
      mapωLang eA (language (graphDPA (Fin n))) := by
    refine dpa_language_transport ((concreteGraphDPA G).toDPA hA) (graphDPA (Fin n)) eQ eA rfl
      (fun q a => concreteGraphTS_step_comm n hTS.1 q a) (fun q => ?_)
    have hq : q.1 < n + 1 := hTS.2.1 ▸ q.2
    change ((List.range (n + 1)).map fun r => if decide (r = 0) then 1 else 0).getD q.1 0 =
      (graphDPA (Fin n)).prio (stateEquivA n ⟨q.1, hq⟩)
    rw [range_map_getD_eq _ _ hq]
    by_cases hq0 : q.1 = 0 <;> simp [hq0, stateEquivA]
  have hlangD := concreteGraphDontCareDPA_transport G hD hsym
  obtain ⟨hIRC, hDtriv⟩ := concreteGraph_hasIRC_and_dtriv G (hT := hTS.1) (hD := hD)
    (hsym := hsym) hlangA graphDPA_hasIRC
  have htr := dEquiv_transport_exists_iff eA (Fam := fun X m => DPA (Fin m) X)
    (fun M => language M) (fun M e => reindexDPAAlph M e)
    (fun M e => language_reindexDPAAlph M e) (fun M => by cases M; simp [reindexDPAAlph])
    hlangD hlangA 4
  rw [ThreeColoring, graph_mem_KColoring_iff_graphOnFin,
    colorable_iff_exists_dMinimalDPA_card_le hE' 3, exists_dMinimalDPA_card_le_iff]
  constructor
  · rintro ⟨_, _, _, _, _, hex⟩
    exact htr.1 ((exists_dMinimalDPA_card_le_iff _ _ _).1 hex)
  · intro hex
    exact ⟨hA, hD, hsym, hIRC, hDtriv, (exists_dMinimalDPA_card_le_iff _ _ _).2 (htr.2 hex)⟩

private theorem concreteGraphDCA_correct (G : Graph) (hE : hasEdgeBool G = true) :
    ((concreteGraphDCA G, concreteGraphDontCareDPA G), 4) ∈ DMinIRCDCA ↔ G ∈ ThreeColoring := by
  let n := G.distinctVertices.length
  have hE' : ∃ u v : Fin n, (graphOnFin G).Adj u v := (hasEdgeBool_eq_true_iff G).1 hE
  have hTS := concreteGraphTS_props n
  have hA : (concreteGraphDCA G).WellFormed :=
    FinDCA.wellFormed_iff.2 ⟨hTS.1, by simp [concreteGraphDCA, hTS.2.1, n]⟩
  have hD_props := concreteGraphDontCareDPA_props G
  have hD : (concreteGraphDontCareDPA G).WellFormed := hD_props.1
  have hsym : (concreteGraphDCA G).toTS.numSymbols =
      (concreteGraphDontCareDPA G).toTS.numSymbols := hTS.2.2.trans hD_props.2.2.symm
  let eQ : Fin (concreteGraphDCA G).toTS.numStates ≃ Option (Fin n) :=
    (finCongr hTS.2.1).trans (stateEquivA n)
  let eA : Fin (concreteGraphDCA G).toTS.numSymbols ≃ Fin n ⊕ Fin n :=
    (finCongr hTS.2.2).trans (alphEquivFin n)
  have hlangA : language ((concreteGraphDCA G).toDCA hA) =
      mapωLang eA (language (graphDCA (Fin n))) := by
    refine dca_language_transport ((concreteGraphDCA G).toDCA hA) (graphDCA (Fin n)) eQ eA rfl
      (fun q a => concreteGraphTS_step_comm n hTS.1 q a) (fun q => ?_)
    have hq : q.1 < n + 1 := hTS.2.1 ▸ q.2
    change (((List.range (n + 1)).map fun r => !(decide (r = 0))).getD q.1 false = true) ↔
      stateEquivA n ⟨q.1, hq⟩ ≠ none
    rw [range_map_getD_eq _ _ hq]
    by_cases hq0 : q.1 = 0 <;> simp [hq0, stateEquivA]
  have hlangD := concreteGraphDontCareDPA_transport G hD hsym
  obtain ⟨hIRC, hDtriv⟩ := concreteGraph_hasIRC_and_dtriv G (hT := hTS.1) (hD := hD)
    (hsym := hsym) hlangA graphDCA_hasIRC
  have htr := dEquiv_transport_exists_iff eA (Fam := fun X m => DCA (Fin m) X)
    (fun M => language M) (fun M e => reindexDCAAlph M e)
    (fun M e => language_reindexDCAAlph M e) (fun M => by cases M; simp [reindexDCAAlph])
    hlangD hlangA 4
  rw [ThreeColoring, graph_mem_KColoring_iff_graphOnFin,
    colorable_iff_exists_dMinimalDCA_card_le hE' 3, exists_dMinimalDCA_card_le_iff]
  constructor
  · rintro ⟨_, _, _, _, _, hex⟩
    exact htr.1 ((exists_dMinimalDCA_card_le_iff _ _ _).1 hex)
  · intro hex
    exact ⟨hA, hD, hsym, hIRC, hDtriv, (exists_dMinimalDCA_card_le_iff _ _ _).2 (htr.2 hex)⟩

private theorem concreteGraphDBA_correct (G : Graph) (hE : hasEdgeBool G = true) :
    ((concreteGraphDBA G, concreteGraphDontCareDPA G), 4) ∈ DMinIRCDBA ↔ G ∈ ThreeColoring := by
  let n := G.distinctVertices.length
  have hE' : ∃ u v : Fin n, (graphOnFin G).Adj u v := (hasEdgeBool_eq_true_iff G).1 hE
  have hTS := concreteGraphTS_props n
  have hA : (concreteGraphDBA G).WellFormed :=
    FinDBA.wellFormed_iff.2 ⟨hTS.1, by simp [concreteGraphDBA, hTS.2.1, n]⟩
  have hD_props := concreteGraphDontCareDPA_props G
  have hD : (concreteGraphDontCareDPA G).WellFormed := hD_props.1
  have hsym : (concreteGraphDBA G).toTS.numSymbols =
      (concreteGraphDontCareDPA G).toTS.numSymbols := hTS.2.2.trans hD_props.2.2.symm
  let eQ : Fin (concreteGraphDBA G).toTS.numStates ≃ Option (Fin n) :=
    (finCongr hTS.2.1).trans (stateEquivA n)
  let eA : Fin (concreteGraphDBA G).toTS.numSymbols ≃ Fin n ⊕ Fin n :=
    (finCongr hTS.2.2).trans (alphEquivFin n)
  have hlangA : language ((concreteGraphDBA G).toBuchi hA) =
      mapωLang eA (language (graphDBA (Fin n))) := by
    refine buchi_language_transport ((concreteGraphDBA G).toBuchi hA) (graphDBA (Fin n)) eQ eA rfl
      (fun q a => concreteGraphTS_step_comm n hTS.1 q a) (fun q => ?_)
    have hq : q.1 < n + 1 := hTS.2.1 ▸ q.2
    change (((List.range (n + 1)).map fun r => decide (r = 0)).getD q.1 false = true) ↔
      stateEquivA n ⟨q.1, hq⟩ ∈ (graphDBA (Fin n)).accept
    rw [range_map_getD_eq _ _ hq]
    by_cases hq0 : q.1 = 0 <;> simp [hq0, stateEquivA]
  have hlangD := concreteGraphDontCareDPA_transport G hD hsym
  obtain ⟨hIRC, hDtriv⟩ := concreteGraph_hasIRC_and_dtriv G (hT := hTS.1) (hD := hD)
    (hsym := hsym) hlangA graphDBA_hasIRC
  have htr := dEquiv_transport_exists_iff eA (Fam := fun X m => DA.Buchi (Fin m) X)
    (fun M => language M) (fun M e => reindexDBAAlph M e)
    (fun M e => language_reindexDBAAlph M e) (fun M => by cases M; simp [reindexDBAAlph])
    hlangD hlangA 4
  rw [ThreeColoring, graph_mem_KColoring_iff_graphOnFin,
    colorable_iff_exists_dMinimalDBA_card_le hE' 3, exists_dMinimalDBA_card_le_iff]
  constructor
  · rintro ⟨_, _, _, _, _, hex⟩
    exact htr.1 ((exists_dMinimalDBA_card_le_iff _ _ _).1 hex)
  · intro hex
    exact ⟨hA, hD, hsym, hIRC, hDtriv, (exists_dMinimalDBA_card_le_iff _ _ _).2 (htr.2 hex)⟩

private theorem k2Graph_hasEdge : hasEdgeBool k2Graph = true := by
  decide

private theorem k2Graph_mem_ThreeColoring : k2Graph ∈ ThreeColoring := by
  rw [ThreeColoring, mem_KColoring_iff]
  refine ⟨fun v => if v = 0 then 0 else 1, fun v _ => by dsimp only; split_ifs <;> omega,
    fun u _ v _ huv => ?_⟩
  rw [Graph.toSimpleGraph_adj] at huv
  simp only [k2Graph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
  rcases huv.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem edgeless_mem_ThreeColoring {G : Graph} (hno : hasEdgeBool G = false) :
    G ∈ ThreeColoring := by
  rw [ThreeColoring, graph_mem_KColoring_iff_graphOnFin]
  refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 3)) fun {u v} huv => ?_⟩
  have htrue : hasEdgeBool G = true := (hasEdgeBool_eq_true_iff G).2 ⟨u, v, huv⟩
  rw [hno] at htrue
  cases htrue

/-- Correctness of the DPA reduction (`thm:NPhard`). -/
theorem reduceThreeColoringToDMinDPA_mem_iff (G : Graph) :
    reduceThreeColoringToDMinDPA G ∈ DMinIRCDPA ↔ G ∈ ThreeColoring := by
  unfold reduceThreeColoringToDMinDPA
  cases hE : hasEdgeBool G with
  | true => simp only [↓reduceIte]; exact concreteGraphDPA_correct G hE
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact iff_of_true ((concreteGraphDPA_correct k2Graph k2Graph_hasEdge).2
      k2Graph_mem_ThreeColoring) (edgeless_mem_ThreeColoring hE)

/-- Correctness of the DCA reduction (`thm:NPhard`). -/
theorem reduceThreeColoringToDMinDCA_mem_iff (G : Graph) :
    reduceThreeColoringToDMinDCA G ∈ DMinIRCDCA ↔ G ∈ ThreeColoring := by
  unfold reduceThreeColoringToDMinDCA
  cases hE : hasEdgeBool G with
  | true => simp only [↓reduceIte]; exact concreteGraphDCA_correct G hE
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact iff_of_true ((concreteGraphDCA_correct k2Graph k2Graph_hasEdge).2
      k2Graph_mem_ThreeColoring) (edgeless_mem_ThreeColoring hE)

/-- Correctness of the DBA reduction (`thm:NPhard`). -/
theorem reduceThreeColoringToDMinDBA_mem_iff (G : Graph) :
    reduceThreeColoringToDMinDBA G ∈ DMinIRCDBA ↔ G ∈ ThreeColoring := by
  unfold reduceThreeColoringToDMinDBA
  cases hE : hasEdgeBool G with
  | true => simp only [↓reduceIte]; exact concreteGraphDBA_correct G hE
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact iff_of_true ((concreteGraphDBA_correct k2Graph k2Graph_hasEdge).2
      k2Graph_mem_ThreeColoring) (edgeless_mem_ThreeColoring hE)

/-! ### Polynomial-Time Certificates and Theorem `thm:NPhard` -/

private theorem computableInPolyTime_hasEdgeBool :
    ComputableInPolyTime hasEdgeBool encGraph encBool := by
  refine ComputableInPolyTime.anyWithInput Graph.computableInPolyTime_distinctVertices ?_
  have hp1 := ComputableInPolyTime.fst encGraph encNat
  have hp2 := ComputableInPolyTime.snd encGraph encNat
  refine ComputableInPolyTime.anyWithInput
    (Graph.computableInPolyTime_distinctVertices.comp hp1) ?_
  have hq1 := ComputableInPolyTime.fst (encPair encGraph encNat) encNat
  have hq2 := ComputableInPolyTime.snd (encPair encGraph encNat) encNat
  exact Graph.computableInPolyTime_adjBool_comp (hp1.comp hq1) (hp2.comp hq1) hq2

private theorem computableInPolyTime_concreteGraphTS :
    ComputableInPolyTime (fun G : Graph => concreteGraphTS G.distinctVertices.length)
      encGraph encFinTS := by
  have hn_u : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  have hn_b : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn_u
  have hn1_u : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length + 1)
      encGraph encUnary :=
    ComputableInPolyTime.unary_add.comp (hn_u.prod (ComputableInPolyTime.const 1))
  have h2n_u : ComputableInPolyTime (fun G : Graph =>
      G.distinctVertices.length + G.distinctVertices.length) encGraph encUnary :=
    ComputableInPolyTime.unary_add.comp (hn_u.prod hn_u)
  have htable : ComputableInPolyTime
      (fun G : Graph => (concreteGraphTS G.distinctVertices.length).table)
      encGraph (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput (computableInPolyTime_range_binary hn1_u) ?_
    have hp1 := ComputableInPolyTime.fst encGraph encNat
    have hp2 := ComputableInPolyTime.snd encGraph encNat
    refine ComputableInPolyTime.mapWithInput
      (computableInPolyTime_range_binary (h2n_u.comp hp1)) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encGraph encNat) encNat
    have hq2 := ComputableInPolyTime.snd (encPair encGraph encNat) encNat
    have hG := hp1.comp hq1
    have hq := hp2.comp hq1
    have hn := hn_b.comp hG
    have ha1 := ComputableInPolyTime.binary_add.comp (hq2.prod (ComputableInPolyTime.const 1))
    have hnq := ComputableInPolyTime.binary_add.comp (hn.prod hq)
    have hq0 := ComputableInPolyTime.decide_eq' hq (ComputableInPolyTime.const 0)
    have han := ComputableInPolyTime.binary_lt' hq2 hn
    have hc1 := ComputableInPolyTime.decide_eq' ha1 hq
    have hc2 := ComputableInPolyTime.decide_eq' ha1 hnq
    have hor := ComputableInPolyTime.bool_or.comp (hc1.prod hc2)
    exact hq0.ite (han.ite ha1 (ComputableInPolyTime.const 0))
      (hor.ite hq (ComputableInPolyTime.const 0))
  exact computableInPolyTime_finTS_mk htable (ComputableInPolyTime.const 0)

private theorem computableInPolyTime_graph_numStates_unary :
    ComputableInPolyTime (fun G : Graph => G.distinctVertices.length + 1) encGraph encUnary := by
  have hn_u : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp Graph.computableInPolyTime_distinctVertices
  exact ComputableInPolyTime.unary_add.comp (hn_u.prod (ComputableInPolyTime.const 1))

private theorem computableInPolyTime_concreteGraphDPA :
    ComputableInPolyTime concreteGraphDPA encGraph encFinDPA := by
  have hprio : ComputableInPolyTime (fun G : Graph => (concreteGraphDPA G).prio)
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput
      (computableInPolyTime_range_binary computableInPolyTime_graph_numStates_unary) ?_
    have hq := ComputableInPolyTime.snd encGraph encNat
    exact (ComputableInPolyTime.decide_eq' hq (ComputableInPolyTime.const 0)).ite
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
  exact computableInPolyTime_finDPA_mk computableInPolyTime_concreteGraphTS hprio

private theorem computableInPolyTime_concreteGraphDCA :
    ComputableInPolyTime concreteGraphDCA encGraph encFinDCA := by
  have hacc : ComputableInPolyTime (fun G : Graph => (concreteGraphDCA G).accept)
      encGraph encBits := by
    refine ComputableInPolyTime.mapToBitsWithInput
      (computableInPolyTime_range_binary computableInPolyTime_graph_numStates_unary) ?_
    have hq := ComputableInPolyTime.snd encGraph encNat
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_eq' hq (ComputableInPolyTime.const 0))
  exact computableInPolyTime_finDCA_mk computableInPolyTime_concreteGraphTS hacc

private theorem computableInPolyTime_concreteGraphDBA :
    ComputableInPolyTime concreteGraphDBA encGraph encFinDBA := by
  have hacc : ComputableInPolyTime (fun G : Graph => (concreteGraphDBA G).accept)
      encGraph encBits := by
    refine ComputableInPolyTime.mapToBitsWithInput
      (computableInPolyTime_range_binary computableInPolyTime_graph_numStates_unary) ?_
    have hq := ComputableInPolyTime.snd encGraph encNat
    exact ComputableInPolyTime.decide_eq' hq (ComputableInPolyTime.const 0)
  exact computableInPolyTime_finDBA_mk computableInPolyTime_concreteGraphTS hacc

private theorem computableInPolyTime_concreteGraphDontCareDPA :
    ComputableInPolyTime concreteGraphDontCareDPA encGraph encFinDPA := by
  have hV := Graph.computableInPolyTime_distinctVertices
  have hn_u : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hn_b : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length)
      encGraph encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn_u
  have h2n_u : ComputableInPolyTime (fun G : Graph =>
      G.distinctVertices.length + G.distinctVertices.length) encGraph encUnary :=
    ComputableInPolyTime.unary_add.comp (hn_u.prod hn_u)
  have hrow0 : ComputableInPolyTime
      (fun G : Graph => (List.range (G.distinctVertices.length + G.distinctVertices.length)).map
        fun a => if decide (a < G.distinctVertices.length) then a + a + a + 2 else 0)
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (computableInPolyTime_range_binary h2n_u) ?_
    have hp1 := ComputableInPolyTime.fst encGraph encNat
    have ha := ComputableInPolyTime.snd encGraph encNat
    have h2a := ComputableInPolyTime.binary_add.comp (ha.prod ha)
    have h3a := ComputableInPolyTime.binary_add.comp (h2a.prod ha)
    have h3a2 := ComputableInPolyTime.binary_add.comp (h3a.prod (ComputableInPolyTime.const 2))
    exact (ComputableInPolyTime.binary_lt' ha (hn_b.comp hp1)).ite h3a2
      (ComputableInPolyTime.const 0)
  have hpairs : ComputableInPolyTime
      (fun G : Graph => listCartesian (List.range G.distinctVertices.length) [0, 1, 2])
      encGraph (encList (encPair encNat encNat)) :=
    computableInPolyTime_cartesian (computableInPolyTime_range_binary hn_u)
      (ComputableInPolyTime.const [0, 1, 2])
  have hrows : ComputableInPolyTime
      (fun G : Graph =>
        (listCartesian (List.range G.distinctVertices.length) [0, 1, 2]).map fun ui =>
          (List.range (G.distinctVertices.length + G.distinctVertices.length)).map fun a =>
            if decide (a < G.distinctVertices.length) then
              if decide (ui.1 = a) then a + a + a + 1
              else if G.adjBool (G.distinctVertices.getD ui.1 0)
                (G.distinctVertices.getD a 0) then a + a + a + 3
              else a + a + a + 2
            else 0)
      encGraph (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput hpairs ?_
    have hp1 := ComputableInPolyTime.fst encGraph (encPair encNat encNat)
    have hp2 := ComputableInPolyTime.snd encGraph (encPair encNat encNat)
    refine ComputableInPolyTime.mapWithInput
      (computableInPolyTime_range_binary (h2n_u.comp hp1)) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encGraph (encPair encNat encNat)) encNat
    have ha := ComputableInPolyTime.snd (encPair encGraph (encPair encNat encNat)) encNat
    have hG := hp1.comp hq1
    have hu := hp2.fst'.comp hq1
    have hVg := hV.comp hG
    have hVu : ComputableInPolyTime
        (fun z : (Graph × (ℕ × ℕ)) × ℕ => z.1.1.distinctVertices.getD z.1.2.1 0)
        (encPair (encPair encGraph (encPair encNat encNat)) encNat) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ) hVg hu
    have hVa : ComputableInPolyTime
        (fun z : (Graph × (ℕ × ℕ)) × ℕ => z.1.1.distinctVertices.getD z.2 0)
        (encPair (encPair encGraph (encPair encNat encNat)) encNat) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ) hVg ha
    have hadj := Graph.computableInPolyTime_adjBool_comp hG hVu hVa
    have h2a := ComputableInPolyTime.binary_add.comp (ha.prod ha)
    have h3a := ComputableInPolyTime.binary_add.comp (h2a.prod ha)
    have h3a1 := ComputableInPolyTime.binary_add.comp (h3a.prod (ComputableInPolyTime.const 1))
    have h3a2 := ComputableInPolyTime.binary_add.comp (h3a.prod (ComputableInPolyTime.const 2))
    have h3a3 := ComputableInPolyTime.binary_add.comp (h3a.prod (ComputableInPolyTime.const 3))
    exact (ComputableInPolyTime.binary_lt' ha (hn_b.comp hG)).ite
      ((ComputableInPolyTime.decide_eq' hu ha).ite h3a1 (hadj.ite h3a3 h3a2))
      (ComputableInPolyTime.const 0)
  have htable := ComputableInPolyTime.cons' hrow0 hrows
  have hts := computableInPolyTime_finTS_mk htable (ComputableInPolyTime.const 0)
  have hprio_tail : ComputableInPolyTime
      (fun G : Graph =>
        (listCartesian (List.range G.distinctVertices.length) [0, 1, 2]).map fun ui => ui.2 + 1)
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hpairs ?_
    have hi := (ComputableInPolyTime.snd encGraph (encPair encNat encNat)).snd'
    exact ComputableInPolyTime.binary_add.comp (hi.prod (ComputableInPolyTime.const 1))
  have hprio := ComputableInPolyTime.cons' (ComputableInPolyTime.const 4) hprio_tail
  exact computableInPolyTime_finDPA_mk hts hprio

/-- Polynomial-time certificate for `reduceThreeColoringToDMinDPA`. -/
theorem computableInPolyTime_reduceThreeColoringToDMinDPA :
    ComputableInPolyTime reduceThreeColoringToDMinDPA encGraph encDMinDPA := by
  exact computableInPolyTime_hasEdgeBool.ite
    ((computableInPolyTime_concreteGraphDPA.prod
      computableInPolyTime_concreteGraphDontCareDPA).prod (ComputableInPolyTime.const 4))
    (ComputableInPolyTime.const
      ((concreteGraphDPA k2Graph, concreteGraphDontCareDPA k2Graph), 4))

/-- Polynomial-time certificate for `reduceThreeColoringToDMinDCA`. -/
theorem computableInPolyTime_reduceThreeColoringToDMinDCA :
    ComputableInPolyTime reduceThreeColoringToDMinDCA encGraph encDMinDCA := by
  exact computableInPolyTime_hasEdgeBool.ite
    ((computableInPolyTime_concreteGraphDCA.prod
      computableInPolyTime_concreteGraphDontCareDPA).prod (ComputableInPolyTime.const 4))
    (ComputableInPolyTime.const
      ((concreteGraphDCA k2Graph, concreteGraphDontCareDPA k2Graph), 4))

/-- Polynomial-time certificate for `reduceThreeColoringToDMinDBA`. -/
theorem computableInPolyTime_reduceThreeColoringToDMinDBA :
    ComputableInPolyTime reduceThreeColoringToDMinDBA encGraph encDMinDBA := by
  exact computableInPolyTime_hasEdgeBool.ite
    ((computableInPolyTime_concreteGraphDBA.prod
      computableInPolyTime_concreteGraphDontCareDPA).prod (ComputableInPolyTime.const 4))
    (ComputableInPolyTime.const
      ((concreteGraphDBA k2Graph, concreteGraphDontCareDPA k2Graph), 4))

/-- Polynomial-time many-one reduction `ThreeColoring ≤_p DMinIRCDPA`. -/
theorem polyTimeReducible_ThreeColoring_DMinIRCDPA :
    PolyTimeReducible encGraph encDMinDPA ThreeColoring DMinIRCDPA :=
  ⟨reduceThreeColoringToDMinDPA, computableInPolyTime_reduceThreeColoringToDMinDPA,
    fun G => (reduceThreeColoringToDMinDPA_mem_iff G).symm⟩

/-- Polynomial-time many-one reduction `ThreeColoring ≤_p DMinIRCDCA`. -/
theorem polyTimeReducible_ThreeColoring_DMinIRCDCA :
    PolyTimeReducible encGraph encDMinDCA ThreeColoring DMinIRCDCA :=
  ⟨reduceThreeColoringToDMinDCA, computableInPolyTime_reduceThreeColoringToDMinDCA,
    fun G => (reduceThreeColoringToDMinDCA_mem_iff G).symm⟩

/-- Polynomial-time many-one reduction `ThreeColoring ≤_p DMinIRCDBA`. -/
theorem polyTimeReducible_ThreeColoring_DMinIRCDBA :
    PolyTimeReducible encGraph encDMinDBA ThreeColoring DMinIRCDBA :=
  ⟨reduceThreeColoringToDMinDBA, computableInPolyTime_reduceThreeColoringToDMinDBA,
    fun G => (reduceThreeColoringToDMinDBA_mem_iff G).symm⟩

/-- **Theorem `thm:NPhard` (`main.tex:512-514, 647-650`, DPA)**:
The $D$-minimization problem for IRC DPAs is NP-hard. -/
theorem dMinIRCDPA_npHard : NPHard encDMinDPA DMinIRCDPA :=
  ThreeColoring_npHard.trans polyTimeReducible_ThreeColoring_DMinIRCDPA

/-- **Theorem `thm:NPhard` (`main.tex:512-514, 649`, DCA)**:
The $D$-minimization problem for IRC DCAs is NP-hard. -/
theorem dMinIRCDCA_npHard : NPHard encDMinDCA DMinIRCDCA :=
  ThreeColoring_npHard.trans polyTimeReducible_ThreeColoring_DMinIRCDCA

/-- **Theorem `thm:NPhard` (`main.tex:512-514, 649`, DBA)**:
The $D$-minimization problem for IRC DBAs is NP-hard. -/
theorem dMinIRCDBA_npHard : NPHard encDMinDBA DMinIRCDBA :=
  ThreeColoring_npHard.trans polyTimeReducible_ThreeColoring_DMinIRCDBA

end ConcreteReduction

end Papers.arxiv_2211_08787
