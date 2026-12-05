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
public import Papers.arxiv_2208_12543.PLTools
public import Papers.arxiv_2208_12543.VertexCoverW3
public import Papers.arxiv_2208_12543.ModulatorHard
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Bits

/-!
# Hardness Reductions for List Coloring (Appendix C.1)

Formalizes the hardness reductions of Section C.1 of Bodlaender, Groenland, and Pilipczuk
(`arXiv:2208.12543`), together with shared log-space Boolean combinators `logSpace_boolAnd` and
`logSpace_boolOr`:

* `pairNat`, `gadgetVertex`, and `binCSPToListColoring`: injective, logspace-computable reduction
  from `BinCSP` to `ListColoring` that disjointifies vertex domains `(u, c) ↦ pairNat u c` so
  every forbidden-pair gadget vertex receives two distinct colors (even when `c = c'`).
* `cor_listcol_mod_hard` (Corollary `corollary:lcmod`): for `d ≥ 2`, `ListColoring` parameterized
  by `graphModToTreedepth d` is `W[2d - 1]`-hard.
* `cor_listcol_depth2_fvs_hard`: `ListColoring` parameterized by `graphModToDepthForest 2` or
  `graphFeedbackVertexNum` is `W[3]`-hard.
* `listcol_vc_w1_hard`: `ListColoring` parameterized by `vertexCoverNum` is `W[1]`-hard (via
  `Cslib.Complexity.Clique_wHard` and `binCSPToListColoring`).
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

public section

/-! ### Bit-level pairing `pairNat` and `gadgetVertex` -/

/-- Converts a little-endian bit list to `ℕ`. -/
@[expose] def ofBitsList : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (ofBitsList bs)

/-- Injectively encodes a pair `(a, b) : ℕ × ℕ` into `ℕ` with binary representation
`encPair encNat encNat (a, b) ++ [true]` (no trailing `false`). -/
@[expose] def pairNat (a b : ℕ) : ℕ :=
  ofBitsList (encPair encNat encNat (a, b) ++ [true])

private theorem bits_ofBitsList_append_true : ∀ w : List Bool,
    (ofBitsList (w ++ [true])).bits = w ++ [true]
  | [] => by simp [ofBitsList, Nat.bit]
  | b :: ws => by
    have ih := bits_ofBitsList_append_true ws
    have hne : ofBitsList (ws ++ [true]) ≠ 0 := by
      intro h0; rw [h0] at ih; simp at ih
    change (Nat.bit b (ofBitsList (ws ++ [true]))).bits = b :: (ws ++ [true])
    rw [Nat.bits_append_bit _ _ fun h => absurd h hne, ih]

theorem encNat_pairNat (a b : ℕ) :
    encNat (pairNat a b) = encPair encNat encNat (a, b) ++ [true] :=
  bits_ofBitsList_append_true _

theorem pairNat_inj {a₁ b₁ a₂ b₂ : ℕ} (h : pairNat a₁ b₁ = pairNat a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have he : encNat (pairNat a₁ b₁) = encNat (pairNat a₂ b₂) := congrArg encNat h
  rw [encNat_pairNat, encNat_pairNat] at he
  have hp := (encPair encNat encNat).injective (List.append_inj_left' he rfl)
  exact Prod.mk.inj hp

/-- Odd gadget vertex ID uniquely determined by a forbidden pair `(p, q)`. -/
@[expose] def gadgetVertex (p q : ℕ × ℕ) : ℕ :=
  2 * pairNat (pairNat p.1 p.2) (pairNat q.1 q.2) + 1

theorem gadgetVertex_odd (p q : ℕ × ℕ) : gadgetVertex p q % 2 = 1 := by
  unfold gadgetVertex; omega

theorem gadgetVertex_ne_two_mul (p q : ℕ × ℕ) (u : ℕ) : gadgetVertex p q ≠ 2 * u := by
  have := gadgetVertex_odd p q; omega

theorem gadgetVertex_inj {p₁ q₁ p₂ q₂ : ℕ × ℕ}
    (h : gadgetVertex p₁ q₁ = gadgetVertex p₂ q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  unfold gadgetVertex at h
  have h1 : pairNat (pairNat p₁.1 p₁.2) (pairNat q₁.1 q₁.2) =
      pairNat (pairNat p₂.1 p₂.2) (pairNat q₂.1 q₂.2) := by omega
  obtain ⟨hp, hq⟩ := pairNat_inj h1
  obtain ⟨hp1, hp2⟩ := pairNat_inj hp
  obtain ⟨hq1, hq2⟩ := pairNat_inj hq
  exact ⟨Prod.ext hp1 hp2, Prod.ext hq1 hq2⟩

/-! ### Logspace combinators for `pairNat`, `2 * n`, `2 * n + 1`, `BinCSP`, and `Graph` -/

theorem computableInLogSpace_pairNat :
    ComputableInLogSpace (fun p : ℕ × ℕ => pairNat p.1 p.2) (encPair encNat encNat) encNat :=
  ComputableInLogSpace.id.append
    (ComputableInLogSpace.const (encMid := encBits) [true])
    fun p => encNat_pairNat p.1 p.2

theorem computableInLogSpace_twoMul :
    ComputableInLogSpace (fun n : ℕ => 2 * n) encNat encNat := by
  have his0 : ComputableInLogSpace (fun n : ℕ => (encNat n).isEmpty) encNat encBool :=
    ComputableInLogSpace.of_isEmpty fun _ => rfl
  have hbits : ComputableInLogSpace (fun n : ℕ => encNat n) encNat encBits :=
    ComputableInLogSpace.of_eq fun _ => rfl
  have hcons : ComputableInLogSpace (fun n : ℕ => false :: encNat n) encNat encBits :=
    (ComputableInLogSpace.const (encMid := encBits) [false]).append hbits fun _ => rfl
  refine (ComputableInLogSpace.ite his0
    (ComputableInLogSpace.const (encMid := encBits) []) hcons).congr fun n => ?_
  cases n with
  | zero => simp [encNat_apply]
  | succ m =>
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hemp : (encNat (m + 1)).isEmpty = false := by
      simp [encNat_apply, List.isEmpty_eq_false_iff, Nat.bits_eq_nil_iff]
    change (2 * (m + 1)).bits =
      if (encNat (m + 1)).isEmpty = true then [] else false :: encNat (m + 1)
    rw [hemp]
    simp only [Bool.false_eq_true, ↓reduceIte, encNat_apply]
    have h2 : 2 * (m + 1) = Nat.bit false (m + 1) := by simp [Nat.bit, Nat.mul_comm]
    rw [h2, Nat.bits_append_bit _ _ fun h => absurd h hne]

theorem computableInLogSpace_twoMulSucc :
    ComputableInLogSpace (fun n : ℕ => 2 * n + 1) encNat encNat := by
  have hbits : ComputableInLogSpace (fun n : ℕ => encNat n) encNat encBits :=
    ComputableInLogSpace.of_eq fun _ => rfl
  refine ((ComputableInLogSpace.const (encMid := encBits) [true]).append hbits
    (encOut := encBits) (g := fun n : ℕ => true :: encNat n) fun _ => rfl).congr fun n => ?_
  simp only [encBits_apply, encNat_apply]
  have h2 : 2 * n + 1 = Nat.bit true n := by simp [Nat.bit, Nat.mul_comm]
  rw [h2, Nat.bits_append_bit _ _ fun _ => rfl]

theorem encNat_gadgetVertex (p q : ℕ × ℕ) :
    encNat (gadgetVertex p q) =
      [true] ++ (encPair encNat encNat (pairNat p.1 p.2, pairNat q.1 q.2) ++ [true]) := by
  have h2 : gadgetVertex p q =
      Nat.bit true (pairNat (pairNat p.1 p.2) (pairNat q.1 q.2)) := by
    simp [gadgetVertex, Nat.bit]
  rw [encNat_apply, h2, Nat.bits_append_bit _ _ fun _ => rfl]
  rw [show (pairNat (pairNat p.1 p.2) (pairNat q.1 q.2)).bits =
      encNat (pairNat (pairNat p.1 p.2) (pairNat q.1 q.2)) from (encNat_apply _).symm]
  rw [encNat_pairNat, List.singleton_append]

theorem computableInLogSpace_gadgetVertex :
    ComputableInLogSpace (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => gadgetVertex pq.1 pq.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encNat := by
  let enc0 := encPair (encPair encNat encNat) (encPair encNat encNat)
  have h1 : ComputableInLogSpace (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => pairNat pq.1.1 pq.1.2)
      enc0 encNat :=
    (ComputableInLogSpace.fst (encPair encNat encNat) (encPair encNat encNat)).append
      (ComputableInLogSpace.const (encMid := encBits) [true])
      fun pq => encNat_pairNat pq.1.1 pq.1.2
  have h2 : ComputableInLogSpace (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => pairNat pq.2.1 pq.2.2)
      enc0 encNat :=
    (ComputableInLogSpace.snd (encPair encNat encNat) (encPair encNat encNat)).append
      (ComputableInLogSpace.const (encMid := encBits) [true])
      fun pq => encNat_pairNat pq.2.1 pq.2.2
  have h12 : ComputableInLogSpace
      (fun pq : (ℕ × ℕ) × (ℕ × ℕ) => (pairNat pq.1.1 pq.1.2, pairNat pq.2.1 pq.2.2))
      enc0 (encPair encNat encNat) := ComputableInLogSpace.pair h1 h2
  have htail : ComputableInLogSpace
      (fun pq : (ℕ × ℕ) × (ℕ × ℕ) =>
        encPair encNat encNat (pairNat pq.1.1 pq.1.2, pairNat pq.2.1 pq.2.2) ++ [true])
      enc0 encBits :=
    h12.append (ComputableInLogSpace.const (encMid := encBits) [true]) fun _ => rfl
  exact (ComputableInLogSpace.const (encMid := encBits) [true]).append htail
    fun pq => encNat_gadgetVertex pq.1 pq.2

theorem logSpace_graphVertices :
    ComputableInLogSpace (fun G : Cslib.Complexity.Graph => G.vertices)
      encGraph (encList encNat) :=
  (ComputableInLogSpace.fst (encList encNat) (encList (encPair encNat encNat))).comp
    (ComputableInLogSpace.of_eq (f := fun G : Cslib.Complexity.Graph => (G.vertices, G.edges))
      fun _ => rfl)

theorem logSpace_graphEdges :
    ComputableInLogSpace (fun G : Cslib.Complexity.Graph => G.edges)
      encGraph (encList (encPair encNat encNat)) :=
  (ComputableInLogSpace.snd (encList encNat) (encList (encPair encNat encNat))).comp
    (ComputableInLogSpace.of_eq (f := fun G : Cslib.Complexity.Graph => (G.vertices, G.edges))
      fun _ => rfl)

theorem logSpace_graphMk {α : Type} {encA : α ↪ List Bool}
    {fv : α → List ℕ} {fe : α → List (ℕ × ℕ)}
    (hv : ComputableInLogSpace fv encA (encList encNat))
    (he : ComputableInLogSpace fe encA (encList (encPair encNat encNat))) :
    ComputableInLogSpace (fun a => (⟨fv a, fe a⟩ : Cslib.Complexity.Graph)) encA encGraph :=
  (ComputableInLogSpace.pair hv he).congr fun _ => rfl

theorem logSpace_binCSPGraph :
    ComputableInLogSpace BinCSPInstance.graph encBinCSP encGraph :=
  (ComputableInLogSpace.fst _ _).comp
    (ComputableInLogSpace.of_eq
      (f := fun I : BinCSPInstance => (I.graph, (I.domains, I.constraints))) fun _ => rfl)

theorem logSpace_binCSPDomains :
    ComputableInLogSpace BinCSPInstance.domains encBinCSP (encList (encPair encNat encNat)) :=
  (ComputableInLogSpace.fst _ _).comp ((ComputableInLogSpace.snd _ _).comp
    (ComputableInLogSpace.of_eq
      (f := fun I : BinCSPInstance => (I.graph, (I.domains, I.constraints))) fun _ => rfl))

theorem logSpace_binCSPConstraints :
    ComputableInLogSpace BinCSPInstance.constraints encBinCSP
      (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) :=
  (ComputableInLogSpace.snd _ _).comp ((ComputableInLogSpace.snd _ _).comp
    (ComputableInLogSpace.of_eq
      (f := fun I : BinCSPInstance => (I.graph, (I.domains, I.constraints))) fun _ => rfl))

theorem logSpace_binCSPMk {α : Type} {encA : α ↪ List Bool}
    {fg : α → Cslib.Complexity.Graph} {fd : α → List (ℕ × ℕ)}
    {fc : α → List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hg : ComputableInLogSpace fg encA encGraph)
    (hd : ComputableInLogSpace fd encA (encList (encPair encNat encNat)))
    (hc : ComputableInLogSpace fc encA
      (encList (encPair (encPair encNat encNat) (encPair encNat encNat)))) :
    ComputableInLogSpace (fun a => (⟨fg a, fd a, fc a⟩ : BinCSPInstance)) encA encBinCSP :=
  (ComputableInLogSpace.pair hg (ComputableInLogSpace.pair hd hc)).congr fun _ => rfl

theorem logSpace_lcGraph :
    ComputableInLogSpace ListColoringInstance.graph encListColoring encGraph :=
  (ComputableInLogSpace.fst _ _).comp
    (ComputableInLogSpace.of_eq (f := fun I : ListColoringInstance => (I.graph, I.lists))
      fun _ => rfl)

theorem logSpace_lcLists :
    ComputableInLogSpace ListColoringInstance.lists encListColoring
      (encList (encPair encNat encNat)) :=
  (ComputableInLogSpace.snd _ _).comp
    (ComputableInLogSpace.of_eq (f := fun I : ListColoringInstance => (I.graph, I.lists))
      fun _ => rfl)

theorem logSpace_lcMk {α : Type} {encA : α ↪ List Bool}
    {fg : α → Cslib.Complexity.Graph} {fl : α → List (ℕ × ℕ)}
    (hg : ComputableInLogSpace fg encA encGraph)
    (hl : ComputableInLogSpace fl encA (encList (encPair encNat encNat))) :
    ComputableInLogSpace (fun a => (⟨fg a, fl a⟩ : ListColoringInstance)) encA encListColoring :=
  (ComputableInLogSpace.pair hg hl).congr fun _ => rfl

theorem logSpace_boolNot {α : Type} {encA : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInLogSpace f encA encBool) :
    ComputableInLogSpace (fun a => !f a) encA encBool :=
  (ComputableInLogSpace.of_finite (encIn := encBool) (encMid := encBool) (!·)).comp hf

theorem logSpace_boolAnd {α : Type} {encA : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInLogSpace f encA encBool) (hg : ComputableInLogSpace g encA encBool) :
    ComputableInLogSpace (fun a => f a && g a) encA encBool :=
  ComputableInLogSpace.ite hf hg (ComputableInLogSpace.const (encMid := encBool) false)
    |>.congr_fun fun a => by cases f a <;> simp

theorem logSpace_boolOr {α : Type} {encA : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInLogSpace f encA encBool) (hg : ComputableInLogSpace g encA encBool) :
    ComputableInLogSpace (fun a => f a || g a) encA encBool :=
  ComputableInLogSpace.ite hf (ComputableInLogSpace.const (encMid := encBool) true) hg
    |>.congr_fun fun a => by cases f a <;> simp

theorem computableInLogSpace_isAdjB :
    ComputableInLogSpace (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => isAdjB p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  let enc0 := encPair (encPair encGraph encNat) encNat
  have hG : ComputableInLogSpace (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1)
      enc0 encGraph := (ComputableInLogSpace.fst _ _).comp (ComputableInLogSpace.fst _ _)
  have hu : ComputableInLogSpace (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.2) enc0 encNat :=
    (ComputableInLogSpace.snd _ _).comp (ComputableInLogSpace.fst _ _)
  have hv : ComputableInLogSpace (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.2) enc0 encNat :=
    ComputableInLogSpace.snd _ _
  have hne := logSpace_boolNot (ComputableInLogSpace.equal hu hv)
  have hmem1 := ComputableInLogSpace.listMem (logSpace_graphEdges.comp hG)
    (ComputableInLogSpace.pair hu hv)
  have hmem2 := ComputableInLogSpace.listMem (logSpace_graphEdges.comp hG)
    (ComputableInLogSpace.pair hv hu)
  refine (logSpace_boolAnd hne (logSpace_boolOr hmem1 hmem2)).congr_fun fun p => ?_
  apply Bool.eq_iff_iff.2
  simp only [isAdjB_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne,
    List.any_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.eq_false_iff, ne_eq, Function.comp_apply]
  constructor
  · rintro ⟨hne', ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    · exact ⟨hne', Or.inl (by cases e; simp_all)⟩
    · exact ⟨hne', Or.inr (by cases e; simp_all)⟩
  · rintro ⟨hne', h1 | h2⟩
    · exact ⟨hne', ⟨(p.1.2, p.2), h1, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨hne', ⟨(p.2, p.1.2), h2, Or.inr ⟨rfl, rfl⟩⟩⟩

theorem computableInLogSpace_allowsB :
    ComputableInLogSpace
      (fun p : BinCSPInstance × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        allowsB p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair encBinCSP (encPair (encPair encNat encNat) (encPair encNat encNat))) encBool := by
  let enc0 := encPair encBinCSP (encPair (encPair encNat encNat) (encPair encNat encNat))
  have hI : ComputableInLogSpace (fun p : BinCSPInstance × ((ℕ × ℕ) × (ℕ × ℕ)) => p.1)
      enc0 encBinCSP := ComputableInLogSpace.fst _ _
  have h2 : ComputableInLogSpace (fun p : BinCSPInstance × ((ℕ × ℕ) × (ℕ × ℕ)) => p.2)
      enc0 (encPair (encPair encNat encNat) (encPair encNat encNat)) := ComputableInLogSpace.snd _ _
  have hu := (ComputableInLogSpace.fst _ _).comp ((ComputableInLogSpace.fst _ _).comp h2)
  have hv := (ComputableInLogSpace.snd _ _).comp ((ComputableInLogSpace.fst _ _).comp h2)
  have ha := (ComputableInLogSpace.fst _ _).comp ((ComputableInLogSpace.snd _ _).comp h2)
  have hb := (ComputableInLogSpace.snd _ _).comp ((ComputableInLogSpace.snd _ _).comp h2)
  have hmem1 := ComputableInLogSpace.listMem (logSpace_binCSPConstraints.comp hI) h2
  have hmem2 := ComputableInLogSpace.listMem (logSpace_binCSPConstraints.comp hI)
    (ComputableInLogSpace.pair (ComputableInLogSpace.pair hv hu) (ComputableInLogSpace.pair hb ha))
  refine (logSpace_boolOr hmem1 hmem2).congr_fun fun ⟨I, ⟨u, v⟩, ⟨a, b⟩⟩ => ?_
  apply Bool.eq_iff_iff.2
  simp only [allowsB_eq, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    beq_iff_eq, Function.comp_apply]
  constructor
  · rintro ⟨⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩, hc, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    · exact Or.inl hc
    · exact Or.inr hc
  · rintro (h | h)
    · exact ⟨((u, v), (a, b)), h, Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    · exact ⟨((v, u), (b, a)), h, Or.inr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

/-! ### Reduction `binCSPToListColoring` -/

/-- All forbidden domain pairs `((u, a), (v, b))` across adjacent declared vertices `u, v`. -/
@[expose] def forbiddenPairs (I : BinCSPInstance) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  I.domains.flatMap fun p =>
    (I.domains.filter fun q =>
      decide (p.1 ∈ I.graph.vertices) && decide (q.1 ∈ I.graph.vertices) &&
        isAdjB I.graph p.1 q.1 && !allowsB I p.1 q.1 p.2 q.2).map fun q => (p, q)

theorem mem_forbiddenPairs_iff {I : BinCSPInstance} {p q : ℕ × ℕ} :
    (p, q) ∈ forbiddenPairs I ↔
      p ∈ I.domains ∧ q ∈ I.domains ∧
      p.1 ∈ I.graph.vertices ∧ q.1 ∈ I.graph.vertices ∧
      I.graph.toSimpleGraph.Adj p.1 q.1 ∧ ¬ I.allows p.1 q.1 p.2 q.2 := by
  simp only [forbiddenPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, isAdjB_eq_true_iff,
    Bool.eq_false_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨p', hp', q', ⟨hq', ⟨⟨⟨hpv, hqv⟩, hadj⟩, hnot⟩⟩, rfl, rfl⟩
    exact ⟨hp', hq', hpv, hqv, hadj, fun h => hnot ((allowsB_eq_true_iff ..).2 h)⟩
  · rintro ⟨hp, hq, hpv, hqv, hadj, hnot⟩
    exact ⟨p, hp, q, ⟨hq, ⟨⟨⟨hpv, hqv⟩, hadj⟩, fun h => hnot ((allowsB_eq_true_iff ..).1 h)⟩⟩,
      rfl, rfl⟩

/-- Reduction from `BinCSP` to `ListColoring` (`arXiv:2208.12543` Appendix C.1, Corollary
`corollary:lcmod`), with vertex-disjointified color IDs `pairNat u c` so every forbidden-pair
gadget vertex receives two distinct colors even when `c = c'`. -/
@[expose] def binCSPToListColoring (I : BinCSPInstance) : ListColoringInstance :=
  let fp := forbiddenPairs I
  { graph :=
      { vertices := I.graph.vertices.map (2 * ·) ++ fp.map fun pq => gadgetVertex pq.1 pq.2
        edges := fp.flatMap fun pq =>
          [(2 * pq.1.1, gadgetVertex pq.1 pq.2), (2 * pq.2.1, gadgetVertex pq.1 pq.2)] }
    lists :=
      I.domains.map (fun p => (2 * p.1, pairNat p.1 p.2)) ++
        fp.flatMap fun pq =>
          [(gadgetVertex pq.1 pq.2, pairNat pq.1.1 pq.1.2),
           (gadgetVertex pq.1 pq.2, pairNat pq.2.1 pq.2.2)] }

theorem binCSPToListColoring_eq (I : BinCSPInstance) :
    binCSPToListColoring I = (
  let fp := forbiddenPairs I
  { graph :=
      { vertices := I.graph.vertices.map (2 * ·) ++ fp.map fun pq => gadgetVertex pq.1 pq.2
        edges := fp.flatMap fun pq =>
          [(2 * pq.1.1, gadgetVertex pq.1 pq.2), (2 * pq.2.1, gadgetVertex pq.1 pq.2)] }
    lists :=
      I.domains.map (fun p => (2 * p.1, pairNat p.1 p.2)) ++
        fp.flatMap fun pq =>
          [(gadgetVertex pq.1 pq.2, pairNat pq.1.1 pq.1.2),
           (gadgetVertex pq.1 pq.2, pairNat pq.2.1 pq.2.2)] }
    ) := rfl

theorem adj_binCSPToListColoring_iff (I : BinCSPInstance) (x y : ℕ) :
    (binCSPToListColoring I).graph.toSimpleGraph.Adj x y ↔
      (∃ pq ∈ forbiddenPairs I,
        (x = 2 * pq.1.1 ∨ x = 2 * pq.2.1) ∧ y = gadgetVertex pq.1 pq.2) ∨
      (∃ pq ∈ forbiddenPairs I,
        x = gadgetVertex pq.1 pq.2 ∧ (y = 2 * pq.1.1 ∨ y = 2 * pq.2.1)) := by
  rw [Graph.toSimpleGraph_adj]
  simp only [binCSPToListColoring, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨pq, hpq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨pq, hpq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
    · exact Or.inl ⟨pq, hpq, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨pq, hpq, Or.inr rfl, rfl⟩
    · exact Or.inr ⟨pq, hpq, rfl, Or.inl rfl⟩
    · exact Or.inr ⟨pq, hpq, rfl, Or.inr rfl⟩
  · rintro (⟨pq, hpq, rfl | rfl, rfl⟩ | ⟨pq, hpq, rfl, rfl | rfl⟩)
    · exact ⟨(gadgetVertex_ne_two_mul pq.1 pq.2 pq.1.1).symm,
        Or.inl ⟨pq, hpq, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨(gadgetVertex_ne_two_mul pq.1 pq.2 pq.2.1).symm,
        Or.inl ⟨pq, hpq, Or.inr ⟨rfl, rfl⟩⟩⟩
    · exact ⟨gadgetVertex_ne_two_mul pq.1 pq.2 pq.1.1, Or.inr ⟨pq, hpq, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨gadgetVertex_ne_two_mul pq.1 pq.2 pq.2.1, Or.inr ⟨pq, hpq, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- **Semantic equivalence**: `binCSPToListColoring I ∈ ListColoring ↔ I ∈ BinCSP`. -/
theorem binCSPToListColoring_mem_iff (I : BinCSPInstance) :
    binCSPToListColoring I ∈ ListColoring ↔ I ∈ BinCSP := by
  classical
  constructor
  · rintro ⟨f, hlist, hcol⟩
    have hex : ∀ u ∈ I.graph.vertices, ∃ a, (u, a) ∈ I.domains ∧ f (2 * u) = pairNat u a := by
      intro u hu
      have hmem : (2 * u, f (2 * u)) ∈ (binCSPToListColoring I).lists :=
        hlist (2 * u) (List.mem_append_left _ (List.mem_map.2 ⟨u, hu, rfl⟩))
      simp only [binCSPToListColoring, List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨p, hp, h2, hcolu⟩ | ⟨pq, _, ⟨hbad, _⟩ | ⟨hbad, _⟩⟩
      · have hp1 : p.1 = u := by omega
        subst hp1
        exact ⟨p.2, hp, hcolu.symm⟩
      · exact absurd hbad.symm (gadgetVertex_ne_two_mul pq.1 pq.2 u)
      · exact absurd hbad.symm (gadgetVertex_ne_two_mul pq.1 pq.2 u)
    let η : ℕ → ℕ := fun u => if h : u ∈ I.graph.vertices then (hex u h).choose else 0
    have hη_dom : ∀ u ∈ I.graph.vertices, (u, η u) ∈ I.domains := fun u hu => by
      simp only [η, hu, ↓reduceDIte]; exact (hex u hu).choose_spec.1
    have hη_col : ∀ u ∈ I.graph.vertices, f (2 * u) = pairNat u (η u) := fun u hu => by
      simp only [η, hu, ↓reduceDIte]; exact (hex u hu).choose_spec.2
    refine ⟨η, hη_dom, fun u hu v hv huv => ?_⟩
    by_contra hnot
    have hfp : ((u, η u), (v, η v)) ∈ forbiddenPairs I :=
      mem_forbiddenPairs_iff.2 ⟨hη_dom u hu, hη_dom v hv, hu, hv, huv, hnot⟩
    set g := gadgetVertex (u, η u) (v, η v)
    have hgV : g ∈ (binCSPToListColoring I).graph.vertices :=
      List.mem_append_right _ (List.mem_map.2 ⟨((u, η u), (v, η v)), hfp, rfl⟩)
    have hgl : (g, f g) ∈ (binCSPToListColoring I).lists := hlist g hgV
    simp only [binCSPToListColoring, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hgl
    have hadj1 : (binCSPToListColoring I).graph.toSimpleGraph.Adj (2 * u) g :=
      (adj_binCSPToListColoring_iff I (2 * u) g).2
        (Or.inl ⟨((u, η u), (v, η v)), hfp, Or.inl rfl, rfl⟩)
    have hadj2 : (binCSPToListColoring I).graph.toSimpleGraph.Adj (2 * v) g :=
      (adj_binCSPToListColoring_iff I (2 * v) g).2
        (Or.inl ⟨((u, η u), (v, η v)), hfp, Or.inr rfl, rfl⟩)
    have hne1 : f (2 * u) ≠ f g :=
      hcol (2 * u) (List.mem_append_left _ (List.mem_map.2 ⟨u, hu, rfl⟩)) g hgV hadj1
    have hne2 : f (2 * v) ≠ f g :=
      hcol (2 * v) (List.mem_append_left _ (List.mem_map.2 ⟨v, hv, rfl⟩)) g hgV hadj2
    rcases hgl with ⟨p, _, hbad, _⟩ | ⟨pq, _, ⟨hg_eq, hf_eq⟩ | ⟨hg_eq, hf_eq⟩⟩
    · exact absurd hbad (gadgetVertex_ne_two_mul (u, η u) (v, η v) p.1).symm
    · obtain ⟨h1, _⟩ := gadgetVertex_inj hg_eq
      rw [← h1] at hf_eq
      exact hne1 ((hη_col u hu).trans hf_eq.symm)
    · obtain ⟨_, h2⟩ := gadgetVertex_inj hg_eq
      rw [← h2] at hf_eq
      exact hne2 ((hη_col v hv).trans hf_eq.symm)
  · rintro ⟨η, hdom, hcon⟩
    let f : ℕ → ℕ := fun x =>
      if h : ∃ pq ∈ forbiddenPairs I, x = gadgetVertex pq.1 pq.2 then
        let pq := h.choose
        if η pq.1.1 ≠ pq.1.2 then pairNat pq.1.1 pq.1.2 else pairNat pq.2.1 pq.2.2
      else pairNat (x / 2) (η (x / 2))
    have hf_even (u : ℕ) : f (2 * u) = pairNat u (η u) := by
      have hno : ¬ ∃ pq ∈ forbiddenPairs I, 2 * u = gadgetVertex pq.1 pq.2 := by
        rintro ⟨pq, _, heq⟩; exact gadgetVertex_ne_two_mul pq.1 pq.2 u heq.symm
      simp only [f, hno, ↓reduceDIte, Nat.mul_div_right _ (by omega : 0 < 2)]
    have hf_gad (pq : (ℕ × ℕ) × (ℕ × ℕ)) (hpq : pq ∈ forbiddenPairs I) :
        f (gadgetVertex pq.1 pq.2) =
          if η pq.1.1 ≠ pq.1.2 then pairNat pq.1.1 pq.1.2 else pairNat pq.2.1 pq.2.2 := by
      have hex : ∃ pq' ∈ forbiddenPairs I, gadgetVertex pq.1 pq.2 = gadgetVertex pq'.1 pq'.2 :=
        ⟨pq, hpq, rfl⟩
      simp only [f, hex, ↓reduceDIte]
      have hspec := hex.choose_spec.2
      obtain ⟨h1, h2⟩ := gadgetVertex_inj hspec
      have heq : hex.choose = pq := Prod.ext h1.symm h2.symm
      rw [heq]
    refine ⟨f, ?_, ?_⟩
    · intro x hx
      simp only [binCSPToListColoring, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨pq, hpq, rfl⟩
      · rw [hf_even u]
        exact List.mem_append_left _ (List.mem_map.2 ⟨(u, η u), hdom u hu, rfl⟩)
      · rw [hf_gad pq hpq]
        refine List.mem_append_right _ (List.mem_flatMap.2 ⟨pq, hpq, ?_⟩)
        split_ifs <;> simp
    · intro x _ y _ hxy
      rw [adj_binCSPToListColoring_iff] at hxy
      have hpair : ∀ pq ∈ forbiddenPairs I,
          f (2 * pq.1.1) ≠ f (gadgetVertex pq.1 pq.2) ∧
          f (2 * pq.2.1) ≠ f (gadgetVertex pq.1 pq.2) := by
        intro pq hpq
        obtain ⟨_, _, hpv, hqv, hadj, hnot⟩ := mem_forbiddenPairs_iff.1 hpq
        have hne_uv : pq.1.1 ≠ pq.2.1 := hadj.ne
        have hall : I.allows pq.1.1 pq.2.1 (η pq.1.1) (η pq.2.1) :=
          hcon pq.1.1 hpv pq.2.1 hqv hadj
        rw [hf_even, hf_even, hf_gad pq hpq]
        split_ifs with h1
        · refine ⟨fun h => h1 (pairNat_inj h).2, fun h => hne_uv (pairNat_inj h).1.symm⟩
        · push Not at h1
          have h2 : η pq.2.1 ≠ pq.2.2 := by
            intro h2; rw [h1, h2] at hall; exact hnot hall
          exact ⟨fun h => hne_uv (pairNat_inj h).1, fun h => h2 (pairNat_inj h).2⟩
      rcases hxy with ⟨pq, hpq, rfl | rfl, rfl⟩ | ⟨pq, hpq, rfl, rfl | rfl⟩
      · exact (hpair pq hpq).1
      · exact (hpair pq hpq).2
      · exact (hpair pq hpq).1.symm
      · exact (hpair pq hpq).2.symm

/-! ### Modulator and vertex cover bounds for `binCSPToListColoring` -/

/-- Every edge of `binCSPToListColoring I` connects an even original vertex to an odd gadget vertex,
so its vertex cover number is at most `I.graph.vertices.length`. -/
theorem binCSPToListColoring_vc_le_vertices (I : BinCSPInstance) :
    (binCSPToListColoring I).graph.vertexCoverNum ≤ I.graph.vertices.length := by
  let S : Finset ℕ := (I.graph.vertices.map (2 * ·)).toFinset
  have hmem : (⟨(binCSPToListColoring I).graph, S.card⟩ : VertexCoverInstance) ∈ VertexCover := by
    rw [mem_VertexCover_iff]
    refine ⟨S, fun v hv => ?_, fun u _ v _ huv => ?_, rfl⟩
    · rw [List.mem_toFinset] at hv
      exact List.mem_append_left _ hv
    · rw [adj_binCSPToListColoring_iff] at huv
      rcases huv with ⟨pq, hpq, rfl | rfl, rfl⟩ | ⟨pq, hpq, rfl, rfl | rfl⟩
      · obtain ⟨_, _, hpv, _, _, _⟩ := mem_forbiddenPairs_iff.1 hpq
        exact Or.inl (List.mem_toFinset.2 (List.mem_map.2 ⟨pq.1.1, hpv, rfl⟩))
      · obtain ⟨_, _, _, hqv, _, _⟩ := mem_forbiddenPairs_iff.1 hpq
        exact Or.inl (List.mem_toFinset.2 (List.mem_map.2 ⟨pq.2.1, hqv, rfl⟩))
      · obtain ⟨_, _, hpv, _, _, _⟩ := mem_forbiddenPairs_iff.1 hpq
        exact Or.inr (List.mem_toFinset.2 (List.mem_map.2 ⟨pq.1.1, hpv, rfl⟩))
      · obtain ⟨_, _, _, hqv, _, _⟩ := mem_forbiddenPairs_iff.1 hpq
        exact Or.inr (List.mem_toFinset.2 (List.mem_map.2 ⟨pq.2.1, hqv, rfl⟩))
  refine (Graph.vertexCoverNum_le_of_mem_VertexCover hmem).trans ?_
  calc S.card ≤ (I.graph.vertices.map (2 * ·)).length := List.toFinset_card_le _
    _ = I.graph.vertices.length := List.length_map _

/-- **Parameter bound (`corollary:lcmod`)**: `binCSPToListColoring` increases the treedepth outside
any modulator by at most `1`, so `mod_{td ≤ d+1}(G') ≤ mod_{td ≤ d}(G)`. -/
theorem binCSPToListColoring_modTreedepth_le (d : ℕ) (I : BinCSPInstance) :
    graphModToTreedepth (d + 1) (binCSPToListColoring I).graph ≤
      graphModToTreedepth d I.graph := by
  classical
  set G := I.graph
  set G' := (binCSPToListColoring I).graph
  rw [graphModToTreedepth_eq, graphModToTreedepth_eq]
  have hle : modToTreedepthNum d G.induced ≤ modToTreedepthNum d G.induced := le_rfl
  obtain ⟨W, hWcard, hWtd⟩ := (modToTreedepthNum_le_iff d).1 hle
  obtain ⟨RF, hRFd, hRFelim⟩ := hWtd
  let W' : Set {v : ℕ // v ∈ G'.vertices} :=
    {v | ∃ w : {u : ℕ // u ∈ G.vertices}, w ∈ W ∧ v.1 = 2 * w.1}
  have hW'card : W'.ncard ≤ W.ncard := by
    let φ : {u : ℕ // u ∈ G.vertices} → {v : ℕ // v ∈ G'.vertices} :=
      fun u => ⟨2 * u.1, List.mem_append_left _ (List.mem_map.2 ⟨u.1, u.2, rfl⟩)⟩
    have hsub : W' ⊆ φ '' W := by
      rintro ⟨v, hv⟩ ⟨w, hw, rfl⟩
      exact ⟨w, hw, Subtype.ext rfl⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite W))
  refine (modToTreedepthNum_le_iff (d + 1)).2 ⟨W', hW'card.trans hWcard, ?_⟩
  let V' := {x : {v : ℕ // v ∈ G'.vertices} // x ∉ W'}
  have heven_mem (u : ℕ) (hu : u ∈ G.vertices) (hnotW : (⟨u, hu⟩ : {v // v ∈ G.vertices}) ∉ W) :
      (⟨2 * u, List.mem_append_left _ (List.mem_map.2 ⟨u, hu, rfl⟩)⟩ :
        {v // v ∈ G'.vertices}) ∉ W' := by
    rintro ⟨w, hw, heq⟩
    have : w = ⟨u, hu⟩ := Subtype.ext (by dsimp only at heq ⊢; omega)
    exact hnotW (this ▸ hw)
  let emb : {u : {v : ℕ // v ∈ G.vertices} // u ∉ W} → V' :=
    fun u => ⟨⟨2 * u.1.1, List.mem_append_left _ (List.mem_map.2 ⟨u.1.1, u.1.2, rfl⟩)⟩,
      heven_mem u.1.1 u.1.2 u.2⟩
  -- Define parent function on `V'`: original vertices keep `RF.parent`, gadgets attach to the lower
  -- endpoint outside `W` (or themselves if both endpoints are in `W`).
  let parV' (x : V') : V' :=
    if h1 : ∃ u : {v : ℕ // v ∈ G.vertices}, x.1.1 = 2 * u.1 then
      let u := h1.choose
      have hu : u ∉ W := fun huW => x.2 ⟨u, huW, h1.choose_spec⟩
      emb (RF.parent ⟨u, hu⟩)
    else if h2 : ∃ pq ∈ forbiddenPairs I, x.1.1 = gadgetVertex pq.1 pq.2 then
      let pq := h2.choose
      have hpq := h2.choose_spec.1
      have hpv := (mem_forbiddenPairs_iff.1 hpq).2.2.1
      have hqv := (mem_forbiddenPairs_iff.1 hpq).2.2.2.1
      let u : {v : ℕ // v ∈ G.vertices} := ⟨pq.1.1, hpv⟩
      let v : {v : ℕ // v ∈ G.vertices} := ⟨pq.2.1, hqv⟩
      if hu : u ∉ W then
        if hv : v ∉ W then
          if RF.IsAncestor ⟨u, hu⟩ ⟨v, hv⟩ then emb ⟨v, hv⟩ else emb ⟨u, hu⟩
        else emb ⟨u, hu⟩
      else if hv : v ∉ W then emb ⟨v, hv⟩
      else x
    else x
  have hpar_emb (u : {v : {w // w ∈ G.vertices} // v ∉ W}) :
      parV' (emb u) = emb (RF.parent u) := by
    have h1 : ∃ w : {v : ℕ // v ∈ G.vertices}, (emb u).1.1 = 2 * w.1 := ⟨u.1, rfl⟩
    simp only [parV', h1, ↓reduceDIte]
    have hch : h1.choose = u.1 :=
      Subtype.ext (by have := h1.choose_spec; dsimp [emb] at this; omega)
    congr 1; apply congrArg RF.parent; exact Subtype.ext hch
  have hiter_emb (m : ℕ) (u : {v : {w // w ∈ G.vertices} // v ∉ W}) :
      (parV'^[m] (emb u)) = emb (RF.parent^[m] u) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hpar_emb]
  let RF' : RootedForest V' := {
    parent := parV'
    depthBound := d + 1
    reachesRoot := fun x => by
      by_cases h1 : ∃ u : {v : ℕ // v ∈ G.vertices}, x.1.1 = 2 * u.1
      · let u := h1.choose
        have hu : u ∉ W := fun huW => x.2 ⟨u, huW, h1.choose_spec⟩
        have hx_eq : x = emb ⟨u, hu⟩ := Subtype.ext (Subtype.ext h1.choose_spec)
        obtain ⟨m, hm, hfix⟩ := RF.reachesRoot ⟨u, hu⟩
        refine ⟨m, by omega, ?_⟩
        rw [hx_eq, hiter_emb, hpar_emb, hfix]
      · by_cases h2 : ∃ pq ∈ forbiddenPairs I, x.1.1 = gadgetVertex pq.1 pq.2
        · have hpar_case : parV' x = x ∨ ∃ u, parV' x = emb u := by
            simp only [parV', h1, ↓reduceDIte, h2]
            split_ifs <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩
          rcases hpar_case with hfix | ⟨u, hpu⟩
          · exact ⟨0, Nat.succ_pos d, hfix⟩
          · obtain ⟨m, hm, hfix⟩ := RF.reachesRoot u
            refine ⟨m + 1, by omega, ?_⟩
            rw [Function.iterate_succ_apply, hpu, hiter_emb, hpar_emb, hfix]
        · exact ⟨0, Nat.succ_pos d,
            by simp only [Function.iterate_zero_apply, parV', h1, h2, ↓reduceDIte]⟩
  }
  refine ⟨RF', le_rfl, fun {x y} hxy => ?_⟩
  have hadj : G'.toSimpleGraph.Adj x.1.1 y.1.1 := hxy
  rw [adj_binCSPToListColoring_iff] at hadj
  have haux : ∀ (a b : V') (pq : (ℕ × ℕ) × (ℕ × ℕ)), pq ∈ forbiddenPairs I →
      (a.1.1 = 2 * pq.1.1 ∨ a.1.1 = 2 * pq.2.1) → b.1.1 = gadgetVertex pq.1 pq.2 →
      RF'.IsAncestor a b := by
    intro a b pq hpq ha hb
    have hno1 : ¬ ∃ u : {v : ℕ // v ∈ G.vertices}, b.1.1 = 2 * u.1 := by
      rintro ⟨u, hu⟩; rw [hb] at hu; exact gadgetVertex_ne_two_mul pq.1 pq.2 u.1 hu
    have hyes2 : ∃ pq' ∈ forbiddenPairs I, b.1.1 = gadgetVertex pq'.1 pq'.2 := ⟨pq, hpq, hb⟩
    have hch : hyes2.choose = pq := by
      obtain ⟨h1, h2⟩ := gadgetVertex_inj (hb.symm.trans hyes2.choose_spec.2)
      exact Prod.ext h1.symm h2.symm
    obtain ⟨_, _, hpv, hqv, hadj_pq, _⟩ := mem_forbiddenPairs_iff.1 hpq
    let u : {v : ℕ // v ∈ G.vertices} := ⟨pq.1.1, hpv⟩
    let v : {v : ℕ // v ∈ G.vertices} := ⟨pq.2.1, hqv⟩
    have hpar_b : parV' b =
        if hu : u ∉ W then
          if hv : v ∉ W then
            if RF.IsAncestor ⟨u, hu⟩ ⟨v, hv⟩ then emb ⟨v, hv⟩ else emb ⟨u, hu⟩
          else emb ⟨u, hu⟩
        else if hv : v ∉ W then emb ⟨v, hv⟩
        else b := by
      simp only [parV', hno1, ↓reduceDIte, hyes2]
      generalize_proofs _ _ _ _ _ _ _
      simp only [hch]
      rfl
    rcases ha with ha1 | ha2
    · have hu : u ∉ W := fun huW => a.2 ⟨u, huW, ha1⟩
      have ha_eq : a = emb ⟨u, hu⟩ := Subtype.ext (Subtype.ext ha1)
      rw [ha_eq]
      by_cases hv : v ∉ W
      · have hcomp := hRFelim (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hadj_pq
        by_cases huv : RF.IsAncestor ⟨u, hu⟩ ⟨v, hv⟩
        · have hpb : parV' b = emb ⟨v, hv⟩ := by simp [hpar_b, hu, hv, huv]
          obtain ⟨m, hm⟩ := huv
          exact ⟨m + 1, by
            change parV'^[m + 1] b = _
            rw [Function.iterate_succ_apply, hpb, hiter_emb, hm]⟩
        · have hpb : parV' b = emb ⟨u, hu⟩ := by simp [hpar_b, hu, hv, huv]
          exact ⟨1, hpb⟩
      · have hpb : parV' b = emb ⟨u, hu⟩ := by simp [hpar_b, hu, hv]
        exact ⟨1, hpb⟩
    · have hv : v ∉ W := fun hvW => a.2 ⟨v, hvW, ha2⟩
      have ha_eq : a = emb ⟨v, hv⟩ := Subtype.ext (Subtype.ext ha2)
      rw [ha_eq]
      by_cases hu : u ∉ W
      · have hcomp := hRFelim (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hadj_pq
        by_cases huv : RF.IsAncestor ⟨u, hu⟩ ⟨v, hv⟩
        · have hpb : parV' b = emb ⟨v, hv⟩ := by simp [hpar_b, hu, hv, huv]
          exact ⟨1, hpb⟩
        · have hvu : RF.IsAncestor ⟨v, hv⟩ ⟨u, hu⟩ := hcomp.resolve_left huv
          have hpb : parV' b = emb ⟨u, hu⟩ := by simp [hpar_b, hu, hv, huv]
          obtain ⟨m, hm⟩ := hvu
          exact ⟨m + 1, by
            change parV'^[m + 1] b = _
            rw [Function.iterate_succ_apply, hpb, hiter_emb, hm]⟩
      · have hpb : parV' b = emb ⟨v, hv⟩ := by simp [hpar_b, hu, hv]
        exact ⟨1, hpb⟩
  rcases hadj with ⟨pq, hpq, hx, hy⟩ | ⟨pq, hpq, hx, hy⟩
  · exact Or.inl (haux x y pq hpq hx hy)
  · exact Or.inr (haux y x pq hpq hy hx)

/-- **Depth-2 forest bound**: removing `2 * W` for a vertex cover `W` of `G` leaves a depth-2
forest (every remaining gadget vertex has degree at most `1` outside `2 * W`). -/
theorem binCSPToListColoring_modDepth2_le (I : BinCSPInstance) :
    graphModToDepthForest 2 (binCSPToListColoring I).graph ≤ I.graph.vertexCoverNum := by
  classical
  set G := I.graph
  set G' := (binCSPToListColoring I).graph
  rw [graphModToDepthForest_eq, ← graphModToTreedepth_one_eq_vertexCoverNum, graphModToTreedepth_eq]
  have hle : modToTreedepthNum 1 G.induced ≤ modToTreedepthNum 1 G.induced := le_rfl
  obtain ⟨W, hWcard, hWtd⟩ := (modToTreedepthNum_le_iff 1).1 hle
  obtain ⟨RF, hRFd, hRFelim⟩ := hWtd
  have hW_vc : ∀ u v : {w : ℕ // w ∈ G.vertices}, G.toSimpleGraph.Adj u.1 v.1 → u ∈ W ∨ v ∈ W := by
    intro u v huv
    by_contra hnot
    push Not at hnot
    have hanc := hRFelim (u := ⟨u, hnot.1⟩) (v := ⟨v, hnot.2⟩) huv
    have hroot : ∀ x, RF.parent x = x := fun x => by
      obtain ⟨m, hm, hfix⟩ := RF.reachesRoot x
      have hm0 : m = 0 := by omega
      simpa [hm0] using hfix
    have hiter : ∀ m x, RF.parent^[m] x = x := fun m x => by
      induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, hroot]
    have hneq : u.1 ≠ v.1 := huv.ne
    rcases hanc with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hiter] at hm; exact hneq (congrArg (fun z => z.1.1) hm).symm
    · rw [hiter] at hm; exact hneq (congrArg (fun z => z.1.1) hm)
  let W' : Set {v : ℕ // v ∈ G'.vertices} :=
    {v | ∃ w : {u : ℕ // u ∈ G.vertices}, w ∈ W ∧ v.1 = 2 * w.1}
  have hW'card : W'.ncard ≤ W.ncard := by
    let φ : {u : ℕ // u ∈ G.vertices} → {v : ℕ // v ∈ G'.vertices} :=
      fun u => ⟨2 * u.1, List.mem_append_left _ (List.mem_map.2 ⟨u.1, u.2, rfl⟩)⟩
    have hsub : W' ⊆ φ '' W := by
      rintro ⟨v, hv⟩ ⟨w, hw, rfl⟩; exact ⟨w, hw, Subtype.ext rfl⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite W))
  refine (modToDepthForestNum_le_iff 2).2 ⟨W', hW'card.trans hWcard, ?_⟩
  let V' := {x : {v : ℕ // v ∈ G'.vertices} // x ∉ W'}
  have heven_mem (u : ℕ) (hu : u ∈ G.vertices) (hnotW : (⟨u, hu⟩ : {v // v ∈ G.vertices}) ∉ W) :
      (⟨2 * u, List.mem_append_left _ (List.mem_map.2 ⟨u, hu, rfl⟩)⟩ :
        {v // v ∈ G'.vertices}) ∉ W' := by
    rintro ⟨w, hw, heq⟩
    have : w = ⟨u, hu⟩ := Subtype.ext (by dsimp only at heq ⊢; omega)
    exact hnotW (this ▸ hw)
  let parV' (x : V') : V' :=
    if h2 : ∃ pq ∈ forbiddenPairs I, x.1.1 = gadgetVertex pq.1 pq.2 then
      let pq := h2.choose
      have hpq := h2.choose_spec.1
      have hpv := (mem_forbiddenPairs_iff.1 hpq).2.2.1
      have hqv := (mem_forbiddenPairs_iff.1 hpq).2.2.2.1
      let u : {v : ℕ // v ∈ G.vertices} := ⟨pq.1.1, hpv⟩
      let v : {v : ℕ // v ∈ G.vertices} := ⟨pq.2.1, hqv⟩
      if hu : u ∉ W then
        ⟨⟨2 * u.1, List.mem_append_left _ (List.mem_map.2 ⟨u.1, u.2, rfl⟩)⟩,
          heven_mem u.1 u.2 hu⟩
      else if hv : v ∉ W then
        ⟨⟨2 * v.1, List.mem_append_left _ (List.mem_map.2 ⟨v.1, v.2, rfl⟩)⟩,
          heven_mem v.1 v.2 hv⟩
      else x
    else x
  have hpar_even (x : V') (heven : x.1.1 % 2 = 0) : parV' x = x := by
    have hno : ¬ ∃ pq ∈ forbiddenPairs I, x.1.1 = gadgetVertex pq.1 pq.2 := by
      rintro ⟨pq, _, heq⟩; have := gadgetVertex_odd pq.1 pq.2; omega
    simp only [parV', hno, ↓reduceDIte]
  let RF' : RootedForest V' := {
    parent := parV'
    depthBound := 2
    reachesRoot := fun x => by
      by_cases h2 : ∃ pq ∈ forbiddenPairs I, x.1.1 = gadgetVertex pq.1 pq.2
      · have hcases : parV' x = x ∨ (parV' x).1.1 % 2 = 0 := by
          simp only [parV', h2, ↓reduceDIte]
          by_cases hu : (⟨h2.choose.1.1, (mem_forbiddenPairs_iff.1 h2.choose_spec.1).2.2.1⟩ :
              {v : ℕ // v ∈ G.vertices}) ∉ W
          · rw [dite_eq_left hu]; exact Or.inr (Nat.mul_mod_right 2 _)
          · rw [dite_eq_right hu]
            by_cases hv : (⟨h2.choose.2.1, (mem_forbiddenPairs_iff.1 h2.choose_spec.1).2.2.2.1⟩ :
                {v : ℕ // v ∈ G.vertices}) ∉ W
            · rw [dite_eq_left hv]; exact Or.inr (Nat.mul_mod_right 2 _)
            · rw [dite_eq_right hv]; exact Or.inl rfl
        rcases hcases with hfix | hev
        · exact ⟨0, by omega, hfix⟩
        · exact ⟨1, by omega, hpar_even (parV' x) hev⟩
      · exact ⟨0, by omega,
          by simp only [Function.iterate_zero_apply, parV', h2, ↓reduceDIte]⟩
  }
  refine ⟨RF', le_rfl, ?_⟩
  have haux : ∀ (a b : V') (pq : (ℕ × ℕ) × (ℕ × ℕ)), pq ∈ forbiddenPairs I →
      (a.1.1 = 2 * pq.1.1 ∨ a.1.1 = 2 * pq.2.1) → b.1.1 = gadgetVertex pq.1 pq.2 →
      RF'.parent b = a := by
    intro a b pq hpq ha hb
    have hyes2 : ∃ pq' ∈ forbiddenPairs I, b.1.1 = gadgetVertex pq'.1 pq'.2 := ⟨pq, hpq, hb⟩
    have hch : hyes2.choose = pq := by
      obtain ⟨h1, h2⟩ := gadgetVertex_inj (hb.symm.trans hyes2.choose_spec.2)
      exact Prod.ext h1.symm h2.symm
    obtain ⟨_, _, hpv, hqv, hadj_pq, _⟩ := mem_forbiddenPairs_iff.1 hpq
    let u : {v : ℕ // v ∈ G.vertices} := ⟨pq.1.1, hpv⟩
    let v : {v : ℕ // v ∈ G.vertices} := ⟨pq.2.1, hqv⟩
    have hpar_b : parV' b =
        if hu : u ∉ W then
          ⟨⟨2 * u.1, List.mem_append_left _ (List.mem_map.2 ⟨u.1, u.2, rfl⟩)⟩,
            heven_mem u.1 u.2 hu⟩
        else if hv : v ∉ W then
          ⟨⟨2 * v.1, List.mem_append_left _ (List.mem_map.2 ⟨v.1, v.2, rfl⟩)⟩,
            heven_mem v.1 v.2 hv⟩
        else b := by
      simp only [parV', hyes2, ↓reduceDIte]
      generalize_proofs _ _ _ _ _
      simp only [hch]; rfl
    rcases ha with ha1 | ha2
    · have hu : u ∉ W := fun huW => a.2 ⟨u, huW, ha1⟩
      change parV' b = a
      rw [hpar_b, dite_eq_left hu]
      exact Subtype.ext (Subtype.ext ha1.symm)
    · have hv : v ∉ W := fun hvW => a.2 ⟨v, hvW, ha2⟩
      have huW : u ∈ W := (hW_vc u v hadj_pq).resolve_right hv
      change parV' b = a
      rw [hpar_b, dite_eq_right (not_not.2 huW), dite_eq_left hv]
      exact Subtype.ext (Subtype.ext ha2.symm)
  have hpar_adj : ∀ a b : V', a ≠ b → parV' b = a → G'.toSimpleGraph.Adj a.1.1 b.1.1 := by
    intro a b hab hpb
    by_cases h2 : ∃ pq ∈ forbiddenPairs I, b.1.1 = gadgetVertex pq.1 pq.2
    · let pq := h2.choose
      have hpq := h2.choose_spec.1
      have hb : b.1.1 = gadgetVertex pq.1 pq.2 := h2.choose_spec.2
      have ha : a.1.1 = 2 * pq.1.1 ∨ a.1.1 = 2 * pq.2.1 := by
        have hpb' := hpb
        simp only [parV', h2, ↓reduceDIte] at hpb'
        by_cases hu : (⟨pq.1.1, (mem_forbiddenPairs_iff.1 hpq).2.2.1⟩ :
            {v : ℕ // v ∈ G.vertices}) ∉ W
        · rw [dite_eq_left hu] at hpb'; exact Or.inl (congrArg (fun z : V' => z.1.1) hpb'.symm)
        · rw [dite_eq_right hu] at hpb'
          by_cases hv : (⟨pq.2.1, (mem_forbiddenPairs_iff.1 hpq).2.2.2.1⟩ :
              {v : ℕ // v ∈ G.vertices}) ∉ W
          · rw [dite_eq_left hv] at hpb'; exact Or.inr (congrArg (fun z : V' => z.1.1) hpb'.symm)
          · rw [dite_eq_right hv] at hpb'; exact absurd hpb'.symm hab
      exact (adj_binCSPToListColoring_iff I a.1.1 b.1.1).2 (Or.inl ⟨pq, hpq, ha, hb⟩)
    · simp only [parV', h2, ↓reduceDIte] at hpb
      exact absurd hpb.symm hab
  ext x y
  constructor
  · intro hxy
    have hadj : G'.toSimpleGraph.Adj x.1.1 y.1.1 := hxy
    rw [adj_binCSPToListColoring_iff] at hadj
    refine ⟨hxy.ne, ?_⟩
    rcases hadj with ⟨pq, hpq, hx, hy⟩ | ⟨pq, hpq, hx, hy⟩
    · exact Or.inr (haux x y pq hpq hx hy)
    · exact Or.inl (haux y x pq hpq hy hx)
  · rintro ⟨hxy, hpx | hpy⟩
    · exact (hpar_adj y x hxy.symm hpx).symm
    · exact hpar_adj x y hxy hpy

theorem binCSPToListColoring_fvs_le (I : BinCSPInstance) :
    graphFeedbackVertexNum (binCSPToListColoring I).graph ≤ I.graph.vertexCoverNum :=
  (feedbackVertexNum_toNat_le_modToDepthForestNum 2 _).trans (binCSPToListColoring_modDepth2_le I)

/-! ### Logspace (hence polynomial-time) computability of `binCSPToListColoring` -/

theorem computableInLogSpace_forbiddenPairs :
    ComputableInLogSpace forbiddenPairs encBinCSP
      (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
  refine (ComputableInLogSpace.listFlatMap logSpace_binCSPDomains
    (fg := fun a : BinCSPInstance × (ℕ × ℕ) =>
      (a.1.domains.filter fun q =>
        decide (a.2.1 ∈ a.1.graph.vertices) && decide (q.1 ∈ a.1.graph.vertices) &&
          isAdjB a.1.graph a.2.1 q.1 && !allowsB a.1 a.2.1 q.1 a.2.2 q.2).map fun q =>
        (a.2, q)) ?_).congr_fun fun _ => rfl
  let enc1 := encPair encBinCSP (encPair encNat encNat)
  have hI1 : ComputableInLogSpace (fun a : BinCSPInstance × (ℕ × ℕ) => a.1) enc1 encBinCSP :=
    ComputableInLogSpace.fst _ _
  have hp1 : ComputableInLogSpace (fun a : BinCSPInstance × (ℕ × ℕ) => a.2)
      enc1 (encPair encNat encNat) := ComputableInLogSpace.snd _ _
  have hfilt : ComputableInLogSpace
      (fun a : BinCSPInstance × (ℕ × ℕ) =>
        a.1.domains.filter fun q =>
          decide (a.2.1 ∈ a.1.graph.vertices) && decide (q.1 ∈ a.1.graph.vertices) &&
            isAdjB a.1.graph a.2.1 q.1 && !allowsB a.1 a.2.1 q.1 a.2.2 q.2)
      enc1 (encList (encPair encNat encNat)) := by
    refine (ComputableInLogSpace.listFilter (logSpace_binCSPDomains.comp hI1)
      (fp := fun b : (BinCSPInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (b.1.2.1 ∈ b.1.1.graph.vertices) && decide (b.2.1 ∈ b.1.1.graph.vertices) &&
          isAdjB b.1.1.graph b.1.2.1 b.2.1 && !allowsB b.1.1 b.1.2.1 b.2.1 b.1.2.2 b.2.2)
      ?_).congr_fun fun _ => rfl
    let enc2 := encPair enc1 (encPair encNat encNat)
    have ha2 : ComputableInLogSpace (fun b : (BinCSPInstance × (ℕ × ℕ)) × (ℕ × ℕ) => b.1)
        enc2 enc1 := ComputableInLogSpace.fst _ _
    have hI2 := hI1.comp ha2
    have hG2 := logSpace_binCSPGraph.comp hI2
    have hp2 := hp1.comp ha2
    have hq2 : ComputableInLogSpace (fun b : (BinCSPInstance × (ℕ × ℕ)) × (ℕ × ℕ) => b.2)
        enc2 (encPair encNat encNat) := ComputableInLogSpace.snd _ _
    have hp21 := (ComputableInLogSpace.fst encNat encNat).comp hp2
    have hp22 := (ComputableInLogSpace.snd encNat encNat).comp hp2
    have hq21 := (ComputableInLogSpace.fst encNat encNat).comp hq2
    have hq22 := (ComputableInLogSpace.snd encNat encNat).comp hq2
    have hmem1 := ComputableInLogSpace.listMem (logSpace_graphVertices.comp hG2) hp21
    have hmem2 := ComputableInLogSpace.listMem (logSpace_graphVertices.comp hG2) hq21
    have hadj := computableInLogSpace_isAdjB.comp
      (ComputableInLogSpace.pair (ComputableInLogSpace.pair hG2 hp21) hq21)
    have hall := computableInLogSpace_allowsB.comp
      (ComputableInLogSpace.pair hI2
        (ComputableInLogSpace.pair (ComputableInLogSpace.pair hp21 hq21)
          (ComputableInLogSpace.pair hp22 hq22)))
    exact (logSpace_boolAnd (logSpace_boolAnd (logSpace_boolAnd hmem1 hmem2) hadj)
      (logSpace_boolNot hall)).congr_fun fun _ => rfl
  refine (ComputableInLogSpace.listMap hfilt
    (fg := fun b : (BinCSPInstance × (ℕ × ℕ)) × (ℕ × ℕ) => (b.1.2, b.2)) ?_).congr_fun
    fun _ => rfl
  exact (ComputableInLogSpace.pair
    (hp1.comp (ComputableInLogSpace.fst enc1 (encPair encNat encNat)))
    (ComputableInLogSpace.snd enc1 (encPair encNat encNat))).congr_fun fun _ => rfl

theorem computableInLogSpace_binCSPToListColoring :
    ComputableInLogSpace binCSPToListColoring encBinCSP encListColoring := by
  let encPairPair := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hfp := computableInLogSpace_forbiddenPairs
  have hvOrig := ComputableInLogSpace.listMap
    (logSpace_graphVertices.comp logSpace_binCSPGraph)
    (computableInLogSpace_twoMul.comp (ComputableInLogSpace.snd encBinCSP encNat))
  have hvGad := ComputableInLogSpace.listMap hfp
    (computableInLogSpace_gadgetVertex.comp (ComputableInLogSpace.snd encBinCSP encPairPair))
  have hverts := ComputableInLogSpace.listAppend hvOrig hvGad
  have hedges := ComputableInLogSpace.listFlatMap hfp (by
    let enc1 := encPair encBinCSP encPairPair
    have hpq : ComputableInLogSpace (fun a : BinCSPInstance × ((ℕ × ℕ) × (ℕ × ℕ)) => a.2)
        enc1 encPairPair := ComputableInLogSpace.snd _ _
    have hp1 := (ComputableInLogSpace.fst encNat encNat).comp
      ((ComputableInLogSpace.fst _ _).comp hpq)
    have hq1 := (ComputableInLogSpace.fst encNat encNat).comp
      ((ComputableInLogSpace.snd _ _).comp hpq)
    have hg := computableInLogSpace_gadgetVertex.comp hpq
    have he1 := ComputableInLogSpace.pair (computableInLogSpace_twoMul.comp hp1) hg
    have he2 := ComputableInLogSpace.pair (computableInLogSpace_twoMul.comp hq1) hg
    exact ComputableInLogSpace.listCons he1
      ((ComputableInLogSpace.listSingleton (encOut := encPair encNat encNat)).comp he2))
  have hlOrig := ComputableInLogSpace.listMap logSpace_binCSPDomains (by
    let enc1 := encPair encBinCSP (encPair encNat encNat)
    have hp : ComputableInLogSpace (fun a : BinCSPInstance × (ℕ × ℕ) => a.2)
        enc1 (encPair encNat encNat) := ComputableInLogSpace.snd _ _
    have hp1 := (ComputableInLogSpace.fst encNat encNat).comp hp
    exact ComputableInLogSpace.pair
      (computableInLogSpace_twoMul.comp hp1) (computableInLogSpace_pairNat.comp hp))
  have hlGad := ComputableInLogSpace.listFlatMap hfp (by
    let enc1 := encPair encBinCSP encPairPair
    have hpq : ComputableInLogSpace (fun a : BinCSPInstance × ((ℕ × ℕ) × (ℕ × ℕ)) => a.2)
        enc1 encPairPair := ComputableInLogSpace.snd _ _
    have hp := (ComputableInLogSpace.fst _ _).comp hpq
    have hq := (ComputableInLogSpace.snd _ _).comp hpq
    have hg := computableInLogSpace_gadgetVertex.comp hpq
    have hl1 := ComputableInLogSpace.pair hg (computableInLogSpace_pairNat.comp hp)
    have hl2 := ComputableInLogSpace.pair hg (computableInLogSpace_pairNat.comp hq)
    exact ComputableInLogSpace.listCons hl1
      ((ComputableInLogSpace.listSingleton (encOut := encPair encNat encNat)).comp hl2))
  exact logSpace_lcMk (logSpace_graphMk hverts hedges)
    (ComputableInLogSpace.listAppend hlOrig hlGad)

/-! ### Corollaries C.1: `W[2d - 1]`-hardness, depth-2 / FVS `W[3]`-hardness, VC `W[1]`-hardness -/

/-- **Corollary `corollary:lcmod`** (`arXiv:2208.12543` Appendix C.1):
for every `d ≥ 2`, `ListColoring` parameterized by `graphModToTreedepth d` is `W[2d - 1]`-hard. -/
theorem cor_listcol_mod_hard (d : ℕ) (hd : 2 ≤ d) :
    WHard (2 * d - 1) encListColoring (fun I => graphModToTreedepth d I.graph) ListColoring := by
  have hpoly := computableInLogSpace_binCSPToListColoring.computableInPolyTime
  have hred : FPTReducible encBinCSP encListColoring
      (fun I => graphModToTreedepth (d - 1) I.graph)
      (fun I => graphModToTreedepth d I.graph) BinCSP ListColoring := by
    refine FPTReducible.of_computableInPolyTime hpoly (h := id) (fun I => ?_)
      (fun I => (binCSPToListColoring_mem_iff I).symm)
    have h1 := binCSPToListColoring_modTreedepth_le (d - 1) I
    have heq : d - 1 + 1 = d := by omega
    rwa [heq] at h1
  rcases Nat.eq_or_lt_of_le hd with rfl | hgt
  · have h3 : WHard 3 encBinCSP (fun I => graphModToTreedepth 1 I.graph) BinCSP := by
      refine lemma_w3hard.trans (FPTReducible.of_computableInPolyTime ComputableInPolyTime.id'
        (h := id) (fun I => by rw [graphModToTreedepth_one_eq_vertexCoverNum]; exact le_rfl)
        (fun _ => Iff.rfl))
    exact h3.trans hred
  · have hprev := cor_w2d_plus_1_hard_treedepth (d - 1) (by omega)
    have heq : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
    rw [heq] at hprev
    exact hprev.trans hred

/-- **Corollary (Appendix C.1, line 1415)**: `ListColoring` is `W[3]`-hard parameterized by the
modulator size to a depth-2 forest, and hence also parameterized by feedback vertex number. -/
theorem cor_listcol_depth2_fvs_hard :
    WHard 3 encListColoring (fun I => graphModToDepthForest 2 I.graph) ListColoring ∧
    WHard 3 encListColoring (fun I => graphFeedbackVertexNum I.graph) ListColoring := by
  have hpoly := computableInLogSpace_binCSPToListColoring.computableInPolyTime
  have h1 : WHard 3 encListColoring (fun I => graphModToDepthForest 2 I.graph) ListColoring :=
    lemma_w3hard.trans (FPTReducible.of_computableInPolyTime hpoly (h := id)
      binCSPToListColoring_modDepth2_le (fun I => (binCSPToListColoring_mem_iff I).symm))
  have h2 : WHard 3 encListColoring (fun I => graphFeedbackVertexNum I.graph) ListColoring :=
    h1.trans (FPTReducible.of_computableInPolyTime ComputableInPolyTime.id' (h := id)
      (fun I => feedbackVertexNum_toNat_le_modToDepthForestNum 2 I.graph.induced)
      (fun _ => Iff.rfl))
  exact ⟨h1, h2⟩

/-- Reduction from `Clique` to `BinCSP` on `K_m` (used to deduce `W[1]`-hardness of `ListColoring`
parameterized by `vertexCoverNum`). -/
@[expose] def lcCliqueToBinCSP (C : CliqueInstance) : BinCSPInstance :=
  if decide (C.graph.vertices.length < C.m) then unsatBinCSP
  else
    let k := min C.graph.vertices.length C.m
    { graph :=
        { vertices := List.range k
          edges := (List.range k).flatMap fun i =>
            ((List.range k).filter (· != i)).map fun j => (i, j) }
      domains := (List.range k).flatMap fun i =>
        C.graph.vertices.map fun u => (i, u)
      constraints := (List.range k).flatMap fun i =>
        ((List.range k).filter (· != i)).flatMap fun j =>
          C.graph.vertices.flatMap fun u =>
            (C.graph.vertices.filter fun v => isAdjB C.graph u v).map fun v =>
              ((i, j), (u, v)) }

theorem lcCliqueToBinCSP_mem_iff (C : CliqueInstance) :
    lcCliqueToBinCSP C ∈ BinCSP ↔ C ∈ Clique := by
  rw [mem_Clique_iff]
  unfold lcCliqueToBinCSP
  split_ifs with hlt
  · simp only [decide_eq_true_eq] at hlt
    constructor
    · intro h; exact absurd h unsatBinCSP_not_mem
    · rintro ⟨S, hSsub, _, hScard⟩
      have hle : S.card ≤ C.graph.vertices.length := by
        calc S.card ≤ C.graph.vertices.toFinset.card :=
              Finset.card_le_card fun v hv => List.mem_toFinset.2 (hSsub v hv)
          _ ≤ C.graph.vertices.length := List.toFinset_card_le _
      omega
  · simp only [decide_eq_true_eq, not_lt] at hlt
    have hk : min C.graph.vertices.length C.m = C.m := Nat.min_eq_right hlt
    simp only [hk]
    constructor
    · rintro ⟨η, hdom, hcon⟩
      have hdom' : ∀ i < C.m, η i ∈ C.graph.vertices := fun i hi => by
        have h := hdom i (List.mem_range.2 hi)
        simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at h
        rcases h with ⟨i', _, u, hu, rfl, heq⟩
        exact heq ▸ hu
      have hadj : ∀ i < C.m, ∀ j < C.m, i ≠ j → C.graph.toSimpleGraph.Adj (η i) (η j) := by
        intro i hi j hj hij
        have hedge : (Cslib.Complexity.Graph.mk (List.range C.m)
            ((List.range C.m).flatMap fun a =>
              ((List.range C.m).filter (· != a)).map fun b => (a, b))).toSimpleGraph.Adj i j := by
          rw [Graph.toSimpleGraph_adj]
          refine ⟨hij, Or.inl (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
            List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, bne_iff_ne.2 hij.symm⟩,
              rfl⟩⟩)⟩
        have hall := hcon i (List.mem_range.2 hi) j (List.mem_range.2 hj) hedge
        simp only [BinCSPInstance.allows_eq, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range, bne_iff_ne, isAdjB_eq_true_iff, Prod.mk.injEq] at hall
        rcases hall with ⟨_, _, _, _, u, _, v, ⟨_, huv⟩, _, hu, hv⟩ |
            ⟨_, _, _, _, u, _, v, ⟨_, huv⟩, _, hu, hv⟩
        · rw [← hu, ← hv]; exact huv
        · rw [← hu, ← hv]; exact huv.symm
      have hinj : Set.InjOn η (Finset.range C.m : Set ℕ) := fun i hi j hj heq => by
        by_contra hne
        exact (hadj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hne).ne heq
      let S : Finset ℕ := (Finset.range C.m).image η
      refine ⟨S, ?_, ?_, ?_⟩
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        exact hdom' i (Finset.mem_range.1 hi)
      · intro x hx y hy hxy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
        exact hadj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) fun h => hxy (congrArg η h)
      · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    · rintro ⟨S, hSsub, hSclq, hScard⟩
      have hequiv := S.equivFinOfCardEq hScard
      let η : ℕ → ℕ := fun i => if h : i < C.m then (hequiv.symm ⟨i, h⟩).1 else 0
      refine ⟨η, ?_, ?_⟩
      · intro i hi
        have him := List.mem_range.1 hi
        have hmem : η i ∈ S := by simp only [η, him, ↓reduceDIte]; exact (hequiv.symm ⟨i, him⟩).2
        exact List.mem_flatMap.2 ⟨i, hi, List.mem_map.2 ⟨η i, hSsub _ hmem, rfl⟩⟩
      · intro i hi j hj hij
        have him := List.mem_range.1 hi
        have hjm := List.mem_range.1 hj
        have hne : i ≠ j := hij.ne
        have hmi : η i ∈ S := by simp only [η, him, ↓reduceDIte]; exact (hequiv.symm ⟨i, him⟩).2
        have hmj : η j ∈ S := by simp only [η, hjm, ↓reduceDIte]; exact (hequiv.symm ⟨j, hjm⟩).2
        have hηne : η i ≠ η j := by
          simp only [η, him, hjm, ↓reduceDIte]
          intro heq
          have : (⟨i, him⟩ : Fin C.m) = ⟨j, hjm⟩ := hequiv.symm.injective (Subtype.ext heq)
          exact hne (Fin.mk.inj this)
        have huv : C.graph.toSimpleGraph.Adj (η i) (η j) := hSclq hmi hmj hηne
        left
        refine List.mem_flatMap.2 ⟨i, hi, List.mem_flatMap.2
          ⟨j, List.mem_filter.2 ⟨hj, bne_iff_ne.2 hne.symm⟩,
            List.mem_flatMap.2 ⟨η i, hSsub _ hmi, List.mem_map.2
              ⟨η j, List.mem_filter.2 ⟨hSsub _ hmj, (isAdjB_eq_true_iff ..).2 huv⟩, rfl⟩⟩⟩⟩

private theorem computableInPolyTime_lcCliqueToBinCSP :
    ComputableInPolyTime lcCliqueToBinCSP encCliqueInstance encBinCSP := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hG : ComputableInPolyTime CliqueInstance.graph encCliqueInstance encGraph :=
    encCliqueInstance_graph_polyTime .id'
  have hm : ComputableInPolyTime CliqueInstance.m encCliqueInstance encNat :=
    encCliqueInstance_m_polyTime .id'
  have hV : ComputableInPolyTime (fun C : CliqueInstance => C.graph.vertices)
      encCliqueInstance (encList encNat) :=
    (ComputableInDegree.fst' (ComputableInDegree.of_eq
      (f := fun G : Cslib.Complexity.Graph => (G.vertices, G.edges))
      fun _ => rfl)).computableInPolyTime.comp hG
  have hVlen := (ComputableInPolyTime.length_list encNat).comp hV
  have hk := ComputableInPolyTime.binary_min_unary' hVlen hm
  have hlt := poly_bool_not (poly_binary_beq hm (hb.comp hk))
  have hrk := ComputableInPolyTime.range.comp hk
  have hverts : ComputableInPolyTime
      (fun C : CliqueInstance => List.range (min C.graph.vertices.length C.m))
      encCliqueInstance (encList encNat) :=
    (ComputableInPolyTime.mapWithInput (f := fun _ x => x) hrk
      (hb.comp (ComputableInPolyTime.snd encCliqueInstance encUnary))).of_enc_eq
      fun _ => congrArg (encList encNat) (by simp)
  have hedges : ComputableInPolyTime
      (fun C : CliqueInstance =>
        (List.range (min C.graph.vertices.length C.m)).flatMap fun i =>
          ((List.range (min C.graph.vertices.length C.m)).filter (· != i)).map fun j => (i, j))
      encCliqueInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    let enc1 := encPair encCliqueInstance encUnary
    have hC1 : ComputableInPolyTime (fun p : CliqueInstance × ℕ => p.1) enc1 encCliqueInstance :=
      ComputableInPolyTime.fst _ _
    have hi1 : ComputableInPolyTime (fun p : CliqueInstance × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hfilt : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ =>
          (List.range (min p.1.graph.vertices.length p.1.m)).filter (· != p.2))
        enc1 (encList encUnary) :=
      ComputableInPolyTime.filterWithInput (hrk.comp hC1)
        (poly_bool_not (poly_binary_beq
          (hb.comp (ComputableInPolyTime.snd enc1 encUnary))
          (hb.comp (hi1.comp (ComputableInPolyTime.fst enc1 encUnary)))))
    exact ComputableInPolyTime.mapWithInput hfilt
      ((hb.comp (hi1.comp (ComputableInPolyTime.fst enc1 encUnary))).prod
        (hb.comp (ComputableInPolyTime.snd enc1 encUnary)))
  have hdoms : ComputableInPolyTime
      (fun C : CliqueInstance =>
        (List.range (min C.graph.vertices.length C.m)).flatMap fun i =>
          C.graph.vertices.map fun u => (i, u))
      encCliqueInstance (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    let enc1 := encPair encCliqueInstance encUnary
    refine ComputableInPolyTime.mapWithInput
      (hV.comp (ComputableInPolyTime.fst encCliqueInstance encUnary)) ?_
    exact (hb.comp ((ComputableInPolyTime.snd encCliqueInstance encUnary).comp
      (ComputableInPolyTime.fst enc1 encNat))).prod (ComputableInPolyTime.snd enc1 encNat)
  have hcons : ComputableInPolyTime
      (fun C : CliqueInstance =>
        (List.range (min C.graph.vertices.length C.m)).flatMap fun i =>
          ((List.range (min C.graph.vertices.length C.m)).filter (· != i)).flatMap fun j =>
            C.graph.vertices.flatMap fun u =>
              (C.graph.vertices.filter fun v => isAdjB C.graph u v).map fun v =>
                ((i, j), (u, v)))
      encCliqueInstance (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    let enc1 := encPair encCliqueInstance encUnary
    have hC1 : ComputableInPolyTime (fun p : CliqueInstance × ℕ => p.1) enc1 encCliqueInstance :=
      ComputableInPolyTime.fst _ _
    have hi1 : ComputableInPolyTime (fun p : CliqueInstance × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    have hfj : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ =>
          (List.range (min p.1.graph.vertices.length p.1.m)).filter (· != p.2))
        enc1 (encList encUnary) :=
      ComputableInPolyTime.filterWithInput (hrk.comp hC1)
        ((poly_bool_not (poly_binary_beq
          (hb.comp (ComputableInPolyTime.snd enc1 encUnary))
          (hb.comp (hi1.comp (ComputableInPolyTime.fst enc1 encUnary))))).of_enc_eq
          (g := fun q : (CliqueInstance × ℕ) × ℕ => q.2 != q.1.2) fun _ => rfl)
    refine ComputableInPolyTime.flatMapWithInput hfj ?_
    let enc2 := encPair enc1 encUnary
    have hC2 := hC1.comp (ComputableInPolyTime.fst enc1 encUnary)
    have hi2 := hi1.comp (ComputableInPolyTime.fst enc1 encUnary)
    have hj2 : ComputableInPolyTime (fun p : (CliqueInstance × ℕ) × ℕ => p.2) enc2 encUnary :=
      ComputableInPolyTime.snd _ _
    refine ComputableInPolyTime.flatMapWithInput (hV.comp hC2) ?_
    let enc3 := encPair enc2 encNat
    have hC3 := hC2.comp (ComputableInPolyTime.fst enc2 encNat)
    have hi3 := hi2.comp (ComputableInPolyTime.fst enc2 encNat)
    have hj3 := hj2.comp (ComputableInPolyTime.fst enc2 encNat)
    have hu3 : ComputableInPolyTime (fun p : ((CliqueInstance × ℕ) × ℕ) × ℕ => p.2) enc3 encNat :=
      ComputableInPolyTime.snd _ _
    have hfv : ComputableInPolyTime
        (fun p : ((CliqueInstance × ℕ) × ℕ) × ℕ =>
          p.1.1.1.graph.vertices.filter fun v => isAdjB p.1.1.1.graph p.2 v)
        enc3 (encList encNat) :=
      ComputableInPolyTime.filterWithInput (hV.comp hC3)
        ((computableInPolyTime_isAdjB.comp
          (((hG.comp (hC3.comp (ComputableInPolyTime.fst enc3 encNat))).prod
            (hu3.comp (ComputableInPolyTime.fst enc3 encNat))).prod
            (ComputableInPolyTime.snd enc3 encNat))).of_enc_eq
          (g := fun p : (((CliqueInstance × ℕ) × ℕ) × ℕ) × ℕ =>
            isAdjB p.1.1.1.1.graph p.1.2 p.2) fun _ => rfl)
    refine ComputableInPolyTime.mapWithInput hfv ?_
    let enc4 := encPair enc3 encNat
    have hp4 : ComputableInPolyTime (fun p : (((CliqueInstance × ℕ) × ℕ) × ℕ) × ℕ => p.1)
        enc4 enc3 := ComputableInPolyTime.fst _ _
    exact ((hb.comp (hi3.comp hp4)).prod (hb.comp (hj3.comp hp4))).prod
      ((hu3.comp hp4).prod (ComputableInPolyTime.snd enc3 encNat))
  have hgraph : ComputableInPolyTime
      (fun C : CliqueInstance =>
        Cslib.Complexity.Graph.mk (List.range (min C.graph.vertices.length C.m))
          ((List.range (min C.graph.vertices.length C.m)).flatMap fun i =>
            ((List.range (min C.graph.vertices.length C.m)).filter (· != i)).map fun j => (i, j)))
      encCliqueInstance encGraph := (hverts.prod hedges).of_enc_eq fun _ => rfl
  have hmain := computableInPolyTime_binCSPMk hgraph hdoms hcons
  refine (ComputableInPolyTime.ite' hlt
    (ComputableInPolyTime.const (encOut := encBinCSP) unsatBinCSP) hmain).of_enc_eq fun C =>
    congrArg encBinCSP <| by
      dsimp only [lcCliqueToBinCSP, Function.comp_apply]
      have hcond : (!(C.m == min C.graph.vertices.length C.m)) =
          decide (C.graph.vertices.length < C.m) :=
        Bool.eq_iff_iff.2 (by simp only [Bool.not_eq_true', beq_eq_false_iff_ne,
          decide_eq_true_eq]; omega)
      simp only [hcond]

/-- `ListColoring` parameterized by vertex cover number is `W[1]`-hard (via `Clique_wHard` and
`binCSPToListColoring`). -/
theorem listcol_vc_w1_hard :
    WHard 1 encListColoring (fun I => I.graph.vertexCoverNum) ListColoring := by
  have hpoly : ComputableInPolyTime (fun C => binCSPToListColoring (lcCliqueToBinCSP C))
      encCliqueInstance encListColoring :=
    computableInLogSpace_binCSPToListColoring.computableInPolyTime.comp
      computableInPolyTime_lcCliqueToBinCSP
  refine Clique_wHard.trans (FPTReducible.of_computableInPolyTime hpoly
    (h := fun k => k + 1) ?_ fun C =>
      (lcCliqueToBinCSP_mem_iff C).symm.trans (binCSPToListColoring_mem_iff _).symm)
  intro C
  refine (binCSPToListColoring_vc_le_vertices (lcCliqueToBinCSP C)).trans ?_
  unfold lcCliqueToBinCSP
  split_ifs
  · change ([0] : List ℕ).length ≤ C.m + 1; simp
  · simp only [List.length_range]; omega

end

end Papers.arxiv_2208_12543
