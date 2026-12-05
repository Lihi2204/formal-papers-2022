module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.QuadtreeGrid
public import Papers.arxiv_2209_05520.QuadtreeWitness
public import Papers.arxiv_2209_05520.PolyListUtils
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Primitives and Leaf Cost Routing for the Arora–Asano DP

Supplies the core multi-tape encodings, minimum-cost deduplication, dissection/portal/contraction
polynomial-time certificates, and exact integer-scaled leaf-cell routing for `QuadtreeDPGluePoly`,
`QuadtreeDPAlg`, and `QuadtreeDP`:

- Standard encodings (`encOptionNat`, `encColorState`, `encWalks`, `DPEntry`, `encDPEntry`,
  `encDBox`, `encGlueEnd`, `encGlueSeg`, `encContractState`) and length bounds.
- `dedupKeepMin`: stateless 2-pass key deduplication retaining a minimum-cost entry per key,
  with `mem_dedupKeepMin_imp`, `nodup_map_fst_dedupKeepMin`, `exists_dedupKeepMin_le`, and
  `computableInPolyTime_dedupKeepMin`.
- `ComputableInPolyTime` for `DBox` operations, `portalPt`, `liftPortal1`, `liftPortal2`,
  `sideCrossCount`, `validPairs`, `allValidPairs`, `sortPairSegs`, `contractOne`, `contractAll`
  (bounded by constant `rSide`), and `rotateClosedToTour`.
- `leafDetourNatCost`, `leafBestDetourIdx`, `leafPairsNatCost`, `leafDetourWalks`: exact
  integer-scaled leaf-cell routing with real-cost soundness (`leafPairsNatCost_sound`) and
  completeness (`leafPairsNatCost_complete`) matching `leafPairsRealCost`.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Standard Multi-Tape Encodings and Encoding-Length Bounds -/

/-- Binary encoding of optional terminal indices (`none` = depot, `some j` = terminal `j`). -/
abbrev encOptionNat : Option ℕ ↪ List Bool := encOption encNat

/-- Encoding of a single-color DP state `(((mode, hasDepot), pairs), dem)`. -/
abbrev encColorState : ColorState ↪ List Bool :=
  encPair (encPair (encPair encNat encBool) (encList (encPair encNat encNat))) encNat

/-- Encoding of a single color's partial walks list. -/
abbrev encWalks : List (List (Option ℕ)) ↪ List Bool :=
  encList (encList encOptionNat)

/-- A `K`-color DP table entry `(kState, (natCost, kWalks))`. -/
abbrev DPEntry := List ColorState × (ℕ × List (List (List (Option ℕ))))

/-- Encoding of a `K`-color DP table entry. -/
abbrev encDPEntry : DPEntry ↪ List Bool :=
  encPair (encList encColorState) (encPair encNat (encList encWalks))

/-- Encoding of a dissection box `((x0, y0), (w, h))`. -/
abbrev encDBox : DBox ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encNat encNat)

/-- Encoding of a gluing endpoint `(tag, idx)`. -/
abbrev encGlueEnd : GlueEnd ↪ List Bool := encPair encNat encNat

/-- Encoding of a gluing segment `((e1, e2), walk)`. -/
abbrev encGlueSeg : GlueSeg ↪ List Bool :=
  encPair (encPair encGlueEnd encGlueEnd) (encList encOptionNat)

/-- Encoding of a contraction state (`Sum.inl segs` or `Sum.inr closedWalk`). -/
abbrev encContractState : ContractState ↪ List Bool :=
  encSum (encList encGlueSeg) (encList encOptionNat)

theorem length_encOption_le {α : Type*} (e : α ↪ List Bool) (o : Option α) (B : ℕ)
    (hB : ∀ a, o = some a → (e a).length ≤ B) :
    (encOption e o).length ≤ B + 1 := by
  cases o with
  | none => simp [encOption_none]
  | some a =>
    have ha := hB a rfl
    rw [encOption_some, List.length_cons]
    omega

theorem length_encList_le_mul {α : Type*} (e : α ↪ List Bool) (l : List α) (B : ℕ)
    (hB : ∀ a ∈ l, (e a).length ≤ B) :
    (encList e l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := hB a List.mem_cons_self
    have has := ih fun x hx => hB x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hmul : (as.length + 1) * (2 * B + 1) = as.length * (2 * B + 1) + (2 * B + 1) := by ring
    omega

theorem length_encNat_le_add_one (n : ℕ) : (encNat n).length ≤ n + 1 := by
  have h1 := length_encNat_le_log2 (le_refl n)
  have h2 : Nat.log2 n ≤ n := Nat.log2_le_self n
  omega

theorem length_encList_perm_eq {α : Type*} (e : α ↪ List Bool) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) : (encList e l₁).length = (encList e l₂).length := by
  rw [length_encList, length_encList]
  exact (hp.map fun a => 2 * (e a).length + 1).sum_eq

theorem nodup_length_le_of_subset {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  have hcard := Finset.card_le_card (show l₁.toFinset ⊆ l₂.toFinset from
    fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))
  rw [List.toFinset_card_of_nodup hnd] at hcard
  exact hcard.trans (List.toFinset_card_le l₂)

/-! ### Stateless 2-Pass Minimum-Cost Key Deduplication (`dedupKeepMin`) -/

/-- Deduplicates key-cost-payload entries by key `e.1`, retaining a minimum-cost entry
(smallest `e.2.1`) for every distinct key present in `l`. -/
@[expose] def dedupKeepMin {α β : Type} [DecidableEq α] (l : List (α × (ℕ × β))) :
    List (α × (ℕ × β)) :=
  let keys := dedupByEq (l.map Prod.fst)
  keys.flatMap fun k =>
    match l.filter fun e => decide (e.1 = k) with
    | [] => []
    | hd :: tl => [argminBy (fun e => e.2.1) (fun a b => decide (a < b)) hd tl]

theorem mem_dedupKeepMin_imp {α β : Type} [DecidableEq α] {l : List (α × (ℕ × β))}
    {e : α × (ℕ × β)} (he : e ∈ dedupKeepMin l) : e ∈ l := by
  unfold dedupKeepMin at he
  rw [List.mem_flatMap] at he
  obtain ⟨k, _, hmem⟩ := he
  cases hf : l.filter (fun x => decide (x.1 = k)) with
  | nil => rw [hf] at hmem; simp at hmem
  | cons hd tl =>
    rw [hf, List.mem_singleton] at hmem
    subst hmem
    rcases argminBy_mem (fun x : α × (ℕ × β) => x.2.1) (fun a b => decide (a < b)) hd tl
      with h | h
    · rw [h]
      exact (List.mem_filter.mp (hf ▸ List.mem_cons_self)).1
    · exact (List.mem_filter.mp (hf ▸ List.mem_cons_of_mem hd h)).1

theorem nodup_map_fst_dedupKeepMin {α β : Type} [DecidableEq α] (l : List (α × (ℕ × β))) :
    ((dedupKeepMin l).map Prod.fst).Nodup := by
  have hkeys_eq : (dedupKeepMin l).map Prod.fst = dedupByEq (l.map Prod.fst) := by
    unfold dedupKeepMin
    have hmap_each : ∀ k ∈ dedupByEq (l.map Prod.fst),
        ((match l.filter fun (e : α × (ℕ × β)) => decide (e.1 = k) with
          | [] => []
          | hd :: tl =>
            [argminBy (fun (e : α × (ℕ × β)) => e.2.1) (fun a b => decide (a < b)) hd tl]).map
            Prod.fst) = [k] := by
      intro k hk
      have hk_mem : k ∈ l.map Prod.fst := mem_dedupByEq.mp hk
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hk_mem
      have hne : l.filter (fun e => decide (e.1 = e0.1)) ≠ [] := by
        intro hnil
        have : e0 ∈ l.filter (fun e => decide (e.1 = e0.1)) :=
          List.mem_filter.mpr ⟨he0, decide_eq_true rfl⟩
        rw [hnil] at this; simp at this
      cases hf : l.filter (fun e => decide (e.1 = e0.1)) with
      | nil => exact absurd hf hne
      | cons hd tl =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        rcases argminBy_mem (fun x : α × (ℕ × β) => x.2.1) (fun a b => decide (a < b)) hd tl
          with h | h
        · rw [h]
          have hm : hd ∈ l.filter fun e => decide (e.1 = e0.1) := hf ▸ List.mem_cons_self
          exact of_decide_eq_true (List.mem_filter.mp hm).2
        · have hm :
              argminBy (fun x : α × (ℕ × β) => x.2.1) (fun a b => decide (a < b)) hd tl ∈
              l.filter fun e => decide (e.1 = e0.1) := hf ▸ List.mem_cons_of_mem hd h
          exact of_decide_eq_true (List.mem_filter.mp hm).2
    rw [List.map_flatMap]
    have hcongr : (dedupByEq (l.map Prod.fst)).flatMap (fun k =>
        (match l.filter fun (e : α × (ℕ × β)) => decide (e.1 = k) with
          | [] => []
          | hd :: tl =>
            [argminBy (fun (e : α × (ℕ × β)) => e.2.1) (fun a b => decide (a < b)) hd tl]).map
          Prod.fst) =
        (dedupByEq (l.map Prod.fst)).flatMap (fun k => [k]) :=
      List.flatMap_congr hmap_each
    rw [hcongr]; simp
  rw [hkeys_eq]
  exact nodup_dedupByEq _

theorem exists_dedupKeepMin_le {α β : Type} [DecidableEq α] {l : List (α × (ℕ × β))}
    {e : α × (ℕ × β)} (he : e ∈ l) :
    ∃ e' ∈ dedupKeepMin l, e'.1 = e.1 ∧ e'.2.1 ≤ e.2.1 := by
  have hk_mem : e.1 ∈ dedupByEq (l.map Prod.fst) :=
    mem_dedupByEq.mpr (List.mem_map_of_mem he)
  have he_flt : e ∈ l.filter fun x => decide (x.1 = e.1) :=
    List.mem_filter.mpr ⟨he, decide_eq_true rfl⟩
  cases hf : l.filter (fun x => decide (x.1 = e.1)) with
  | nil => rw [hf] at he_flt; simp at he_flt
  | cons hd tl =>
    let best := argminBy (fun x : α × (ℕ × β) => x.2.1) (fun a b => decide (a < b)) hd tl
    have hbest_mem : best ∈ dedupKeepMin l := by
      unfold dedupKeepMin
      rw [List.mem_flatMap]
      refine ⟨e.1, hk_mem, ?_⟩
      rw [hf]; exact List.mem_singleton_self best
    have hbest_k : best.1 = e.1 := by
      have hmem : best ∈ l.filter fun x => decide (x.1 = e.1) := by
        rw [hf]
        rcases argminBy_mem (fun x : α × (ℕ × β) => x.2.1) (fun a b => decide (a < b)) hd tl
          with h | h
        · exact h ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem hd h
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    have hle := argminBy_le_init_and_mem (fun x : α × (ℕ × β) => x.2.1) hd tl
    have hbest_le : best.2.1 ≤ e.2.1 := by
      rw [hf] at he_flt
      rcases List.mem_cons.mp he_flt with rfl | htl
      · exact hle.1
      · exact hle.2 e htl
    exact ⟨best, hbest_mem, hbest_k, hbest_le⟩

theorem computableInPolyTime_dedupKeepMin {α β : Type} [DecidableEq α]
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInPolyTime (dedupKeepMin (α := α) (β := β))
      (encList (encPair encA (encPair encNat encB)))
      (encList (encPair encA (encPair encNat encB))) := by
  let encE := encPair encA (encPair encNat encB)
  let encP := encPair (encList encE) encA
  have hkeys : ComputableInPolyTime (fun l : List (α × (ℕ × β)) => dedupByEq (l.map Prod.fst))
      (encList encE) (encList encA) :=
    (computableInPolyTime_dedupByEq encA).comp
      (ComputableInPolyTime.map (ComputableInPolyTime.fst encA (encPair encNat encB)))
  have hbucket : ComputableInPolyTime
      (fun p : List (α × (ℕ × β)) × α => p.1.filter fun e => decide (e.1 = p.2))
      encP (encList encE) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.fst (encList encE) encA) ?_
    exact ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.fst encA (encPair encNat encB)).comp
        (ComputableInPolyTime.snd encP encE))
      ((ComputableInPolyTime.snd (encList encE) encA).comp (ComputableInPolyTime.fst encP encE))
  have hstep : ComputableInPolyTime
      (fun p : List (α × (ℕ × β)) × α =>
        match p.1.filter fun e => decide (e.1 = p.2) with
        | [] => []
        | hd :: tl => [argminBy (fun e => e.2.1) (fun a b => decide (a < b)) hd tl])
      encP (encList encE) := by
    have hhead : ComputableInPolyTime
        (fun p : List (α × (ℕ × β)) × α => (p.1.filter fun e => decide (e.1 = p.2)).head?)
        encP (encOption encE) :=
      ComputableInPolyTime.listHead?WithInput hbucket
    have htail : ComputableInPolyTime
        (fun p : List (α × (ℕ × β)) × α => (p.1.filter fun e => decide (e.1 = p.2)).tail)
        encP (encList encE) :=
      (ComputableInPolyTime.listTail encE).comp hbucket
    let pickMin : (List (α × (ℕ × β)) × α) → (α × (ℕ × β)) → List (α × (ℕ × β)) :=
      fun p hd =>
        [argminBy (fun e => e.2.1) (fun a b => decide (a < b)) hd
          (p.1.filter fun e => decide (e.1 = p.2)).tail]
    have hbody : ComputableInPolyTime
        (fun q : (List (α × (ℕ × β)) × α) × (α × (ℕ × β)) => pickMin q.1 q.2)
        (encPair encP encE) (encList encE) := by
      have htail_q : ComputableInPolyTime
          (fun q : (List (α × (ℕ × β)) × α) × (α × (ℕ × β)) =>
            (q.1.1.filter fun e => decide (e.1 = q.1.2)).tail)
          (encPair encP encE) (encList encE) :=
        computableInPolyTime_congr (htail.comp (ComputableInPolyTime.fst encP encE)) fun _ => rfl
      have hscore_q : ComputableInPolyTime
          (fun r : ((List (α × (ℕ × β)) × α) × (α × (ℕ × β))) × (α × (ℕ × β)) =>
            r.2.2.1)
          (encPair (encPair encP encE) encE) encNat :=
        computableInPolyTime_congr
          ((ComputableInPolyTime.fst encNat encB).comp
            ((ComputableInPolyTime.snd encA (encPair encNat encB)).comp
              (ComputableInPolyTime.snd (encPair encP encE) encE)))
          fun _ => rfl
      have harg := computableInPolyTime_argminBy
        (score := fun _ e => e.2.1) (lt := fun a b => decide (a < b))
        htail_q (ComputableInPolyTime.snd encP encE) hscore_q ComputableInPolyTime.binary_lt
      exact ComputableInPolyTime.cons' harg
        (ComputableInPolyTime.const (encIn := encPair encP encE) (encOut := encList encE) [])
    have helim := ComputableInPolyTime.optionElimWithInput (body := pickMin)
      hhead (ComputableInPolyTime.const (encIn := encP) (encOut := encList encE) []) hbody
    refine computableInPolyTime_congr helim fun p => ?_
    cases hf : p.1.filter fun e => decide (e.1 = p.2) with
    | nil => rfl
    | cons hd tl => simp only [pickMin, hf, List.tail_cons]; rfl
  exact computableInPolyTime_congr
    (ComputableInPolyTime.flatMapWith hstep ComputableInPolyTime.id' hkeys)
    fun _ => rfl

/-! ### `ComputableInPolyTime` for Dissection, Portals, and Contraction -/

theorem computableInPolyTime_DBox_isVert :
    ComputableInPolyTime DBox.isVert encDBox encBool := by
  have h : ComputableInPolyTime (fun b : DBox => decide (b.2.2 ≤ b.2.1)) encDBox encBool := by
    fun_prop
  exact computableInPolyTime_congr h fun b => (DBox.isVert_eq b).symm

theorem computableInPolyTime_DBox_child1 :
    ComputableInPolyTime DBox.child1 encDBox encDBox := by
  have h : ComputableInPolyTime
      (fun b : DBox =>
        if decide (b.2.2 ≤ b.2.1) then ((b.1.1, b.1.2), (b.2.1 / 2, b.2.2))
        else ((b.1.1, b.1.2), (b.2.1, b.2.2 / 2)))
      encDBox encDBox := by fun_prop
  exact computableInPolyTime_congr h fun b => by rw [DBox.child1_eq, DBox.isVert_eq]

theorem computableInPolyTime_DBox_child2 :
    ComputableInPolyTime DBox.child2 encDBox encDBox := by
  have h : ComputableInPolyTime
      (fun b : DBox =>
        if decide (b.2.2 ≤ b.2.1) then ((b.1.1 + b.2.1 / 2, b.1.2), (b.2.1 / 2, b.2.2))
        else ((b.1.1, b.1.2 + b.2.2 / 2), (b.2.1, b.2.2 / 2)))
      encDBox encDBox := by fun_prop
  exact computableInPolyTime_congr h fun b => by rw [DBox.child2_eq, DBox.isVert_eq]

theorem computableInPolyTime_splitLevel :
    ComputableInPolyTime splitLevel (encList encDBox) (encList encDBox) := by
  have hpair : ComputableInPolyTime (fun b : DBox => [b.child1, b.child2])
      encDBox (encList encDBox) :=
    ComputableInPolyTime.cons' computableInPolyTime_DBox_child1
      (ComputableInPolyTime.cons' computableInPolyTime_DBox_child2
        (ComputableInPolyTime.const []))
  exact computableInPolyTime_congr
    ((ComputableInPolyTime.flatten encDBox).comp (ComputableInPolyTime.map hpair))
    fun l => by rw [splitLevel_eq]; rw [List.flatMap_def]; rfl

theorem computableInPolyTime_portalPt :
    ComputableInPolyTime (fun p : (ℕ × DBox) × ℕ => portalPt p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encDBox) encNat) (encPair encNat encNat) := by
  let encIn := encPair (encPair encNat encDBox) encNat
  have hm : ComputableInPolyTime (fun p : (ℕ × DBox) × ℕ => p.1.1) encIn encNat := by fun_prop
  have hx0 : ComputableInPolyTime (fun p : (ℕ × DBox) × ℕ => p.1.2.1.1) encIn encNat := by
    fun_prop
  have hy0 : ComputableInPolyTime (fun p : (ℕ × DBox) × ℕ => p.1.2.1.2) encIn encNat := by
    fun_prop
  have hw : ComputableInPolyTime (fun p : (ℕ × DBox) × ℕ => p.1.2.2.1) encIn encNat := by
    fun_prop
  have hh : ComputableInPolyTime (fun p : (ℕ × DBox) × ℕ => p.1.2.2.2) encIn encNat := by
    fun_prop
  have hq : ComputableInPolyTime (fun p : (ℕ × DBox) × ℕ => p.2) encIn encNat := by fun_prop
  have h2m : ComputableInPolyTime (fun p : (ℕ × DBox) × ℕ => 2 * p.1.1) encIn encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hm
  have hps : ComputableInPolyTime (fun p : (ℕ × DBox) × ℕ => 2 * p.1.1 + 1) encIn encNat :=
    ComputableInPolyTime.binary_add' h2m (ComputableInPolyTime.const 1)
  have hs := ComputableInPolyTime.binary_div' hq hps
  have hk := ComputableInPolyTime.binary_mod' hq hps
  have hb0 := (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' h2m hx0) (ComputableInPolyTime.binary_mul' hk hw)).prod
    (ComputableInPolyTime.binary_mul' h2m hy0)
  have hb1 := (ComputableInPolyTime.binary_mul' h2m
      (ComputableInPolyTime.binary_add' hx0 hw)).prod
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' h2m hy0) (ComputableInPolyTime.binary_mul' hk hh))
  have hb2 := (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' h2m hx0) (ComputableInPolyTime.binary_mul' hk hw)).prod
    (ComputableInPolyTime.binary_mul' h2m (ComputableInPolyTime.binary_add' hy0 hh))
  have hb3 := (ComputableInPolyTime.binary_mul' h2m hx0).prod
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' h2m hy0) (ComputableInPolyTime.binary_mul' hk hh))
  have hres :=
    (ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 0)).ite hb0
      ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 1)).ite hb1
        ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 2)).ite hb2 hb3))
  exact computableInPolyTime_congr hres fun p => by
    rw [portalPt_eq, sidePortals_eq]; dsimp only; simp

theorem computableInPolyTime_liftPortal1 :
    ComputableInPolyTime (fun p : (ℕ × Bool) × ℕ => liftPortal1 p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encBool) encNat) (encOption (encSum encNat encNat)) := by
  let encIn := encPair (encPair encNat encBool) encNat
  let encOut := encOption (encSum encNat encNat)
  have hm : ComputableInPolyTime (fun p : (ℕ × Bool) × ℕ => p.1.1) encIn encNat := by fun_prop
  have hiv : ComputableInPolyTime (fun p : (ℕ × Bool) × ℕ => p.1.2) encIn encBool := by
    fun_prop
  have hq : ComputableInPolyTime (fun p : (ℕ × Bool) × ℕ => p.2) encIn encNat := by fun_prop
  have hps := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hm)
    (ComputableInPolyTime.const 1)
  have hs := ComputableInPolyTime.binary_div' hq hps
  have hk := ComputableInPolyTime.binary_mod' hq hps
  have hkeven := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_mod' hk (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.const 0)
  have hkhalf := ComputableInPolyTime.binary_div' hk (ComputableInPolyTime.const 2)
  have mkInl : ∀ {f : (ℕ × Bool) × ℕ → ℕ},
      ComputableInPolyTime f encIn encNat →
      ComputableInPolyTime (fun p => some (Sum.inl (f p))) encIn encOut := fun hf =>
    (ComputableInPolyTime.optionSome (encSum encNat encNat)).comp
      ((ComputableInPolyTime.sumInl encNat encNat).comp hf)
  have mkInr : ∀ {f : (ℕ × Bool) × ℕ → ℕ},
      ComputableInPolyTime f encIn encNat →
      ComputableInPolyTime (fun p => some (Sum.inr (f p))) encIn encOut := fun hf =>
    (ComputableInPolyTime.optionSome (encSum encNat encNat)).comp
      ((ComputableInPolyTime.sumInr encNat encNat).comp hf)
  have hnone : ComputableInPolyTime (fun _ : (ℕ × Bool) × ℕ => (none : Option (ℕ ⊕ ℕ)))
      encIn encOut := ComputableInPolyTime.const none
  have hps2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hps
  have hps3 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hps
  have hv :=
    (ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 1)).ite (mkInl hk)
      ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 3)).ite
        (mkInr (ComputableInPolyTime.binary_add' hps3 hk))
        ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 0)).ite
          (hkeven.ite (mkInr hkhalf) hnone)
          ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 2)).ite
            (hkeven.ite (mkInr (ComputableInPolyTime.binary_add' hps2 hkhalf)) hnone)
            hnone)))
  have hh :=
    (ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 2)).ite (mkInl hk)
      ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 0)).ite (mkInr hk)
        ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 1)).ite
          (hkeven.ite (mkInr (ComputableInPolyTime.binary_add' hps hkhalf)) hnone)
          ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 3)).ite
            (hkeven.ite (mkInr (ComputableInPolyTime.binary_add' hps3 hkhalf)) hnone)
            hnone)))
  exact computableInPolyTime_congr (hiv.ite hv hh) fun p => by
    rw [liftPortal1_eq, sidePortals_eq]; dsimp only; simp

theorem computableInPolyTime_liftPortal2 :
    ComputableInPolyTime (fun p : (ℕ × Bool) × ℕ => liftPortal2 p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encBool) encNat) (encOption (encSum encNat encNat)) := by
  let encIn := encPair (encPair encNat encBool) encNat
  let encOut := encOption (encSum encNat encNat)
  have hm : ComputableInPolyTime (fun p : (ℕ × Bool) × ℕ => p.1.1) encIn encNat := by fun_prop
  have hiv : ComputableInPolyTime (fun p : (ℕ × Bool) × ℕ => p.1.2) encIn encBool := by
    fun_prop
  have hq : ComputableInPolyTime (fun p : (ℕ × Bool) × ℕ => p.2) encIn encNat := by fun_prop
  have hps := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hm)
    (ComputableInPolyTime.const 1)
  have hs := ComputableInPolyTime.binary_div' hq hps
  have hk := ComputableInPolyTime.binary_mod' hq hps
  have hkeven := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_mod' hk (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.const 0)
  have hkhalf := ComputableInPolyTime.binary_add' hm
    (ComputableInPolyTime.binary_div' hk (ComputableInPolyTime.const 2))
  have mkInl : ∀ {f : (ℕ × Bool) × ℕ → ℕ},
      ComputableInPolyTime f encIn encNat →
      ComputableInPolyTime (fun p => some (Sum.inl (f p))) encIn encOut := fun hf =>
    (ComputableInPolyTime.optionSome (encSum encNat encNat)).comp
      ((ComputableInPolyTime.sumInl encNat encNat).comp hf)
  have mkInr : ∀ {f : (ℕ × Bool) × ℕ → ℕ},
      ComputableInPolyTime f encIn encNat →
      ComputableInPolyTime (fun p => some (Sum.inr (f p))) encIn encOut := fun hf =>
    (ComputableInPolyTime.optionSome (encSum encNat encNat)).comp
      ((ComputableInPolyTime.sumInr encNat encNat).comp hf)
  have hnone : ComputableInPolyTime (fun _ : (ℕ × Bool) × ℕ => (none : Option (ℕ ⊕ ℕ)))
      encIn encOut := ComputableInPolyTime.const none
  have hps2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hps
  have hps3 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hps
  have hv :=
    (ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 3)).ite (mkInl hk)
      ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 1)).ite
        (mkInr (ComputableInPolyTime.binary_add' hps hk))
        ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 0)).ite
          (hkeven.ite (mkInr hkhalf) hnone)
          ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 2)).ite
            (hkeven.ite (mkInr (ComputableInPolyTime.binary_add' hps2 hkhalf)) hnone)
            hnone)))
  have hh :=
    (ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 0)).ite (mkInl hk)
      ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 2)).ite
        (mkInr (ComputableInPolyTime.binary_add' hps2 hk))
        ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 1)).ite
          (hkeven.ite (mkInr (ComputableInPolyTime.binary_add' hps hkhalf)) hnone)
          ((ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 3)).ite
            (hkeven.ite (mkInr (ComputableInPolyTime.binary_add' hps3 hkhalf)) hnone)
            hnone)))
  exact computableInPolyTime_congr (hiv.ite hv hh) fun p => by
    rw [liftPortal2_eq, sidePortals_eq]; dsimp only; simp

theorem computableInPolyTime_sideCrossCount :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => sideCrossCount p.1.1 p.1.2 p.2)
      (encPair (encPair encNat (encList (encPair encNat encNat))) encNat) encUnary := by
  let encIn := encPair (encPair encNat (encList (encPair encNat encNat))) encNat
  have hends : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.2.flatMap fun q => [q.1, q.2])
      encIn (encList encNat) := by
    have h2 : ComputableInPolyTime (fun q : ℕ × ℕ => [q.1, q.2])
        (encPair encNat encNat) (encList encNat) :=
      ComputableInPolyTime.cons' (ComputableInPolyTime.fst encNat encNat)
        (ComputableInPolyTime.cons' (ComputableInPolyTime.snd encNat encNat)
          (ComputableInPolyTime.const []))
    have hps : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.2)
        encIn (encList (encPair encNat encNat)) := by fun_prop
    exact computableInPolyTime_congr
      ((ComputableInPolyTime.flatten encNat).comp ((ComputableInPolyTime.map h2).comp hps))
      fun p => by rw [List.flatMap_def]; rfl
  have hpred : ComputableInPolyTime
      (fun r : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
        decide (r.2 / (2 * r.1.1.1 + 1) = r.1.2))
      (encPair encIn encNat) encBool := by
    let encR := encPair encIn encNat
    have hm : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => r.1.1.1)
        encR encNat := by fun_prop
    have hs : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => r.1.2)
        encR encNat := by fun_prop
    have hq : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => r.2)
        encR encNat := by fun_prop
    have hps := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hm)
      (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_div' hq hps) hs
  have hflt := ComputableInPolyTime.filterWithInput
    (test := fun p q => decide (q / (2 * p.1.1 + 1) = p.2)) hends hpred
  exact computableInPolyTime_congr
    ((ComputableInPolyTime.length encNat).comp hflt)
    fun p => by rw [sideCrossCount_eq, sidePortals_eq]; rfl

theorem computableInPolyTime_validPairs (rSide : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => validPairs p.1 rSide p.2)
      (encPair encNat (encList (encPair encNat encNat))) encBool := by
  let encIn := encPair encNat (encList (encPair encNat encNat))
  have hlen :
      ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2.length) encIn encUnary :=
    (ComputableInPolyTime.length (encPair encNat encNat)).comp
      (ComputableInPolyTime.snd encNat (encList (encPair encNat encNat)))
  have h1 : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) =>
        decide (1 ≤ p.2.length) && decide (p.2.length ≤ 2 * rSide))
      encIn encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hlen)
      (ComputableInPolyTime.unary_le' hlen (ComputableInPolyTime.const (2 * rSide)))
  have h2 : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) =>
        p.2.all fun q => decide (q.1 < 4 * (2 * p.1 + 1)) && decide (q.2 < 4 * (2 * p.1 + 1)))
      encIn encBool := by
    let encQ := encPair encIn (encPair encNat encNat)
    have hm : ComputableInPolyTime (fun r : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => r.1.1)
        encQ encNat := by fun_prop
    have hq1 : ComputableInPolyTime (fun r : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => r.2.1)
        encQ encNat := by fun_prop
    have hq2 : ComputableInPolyTime (fun r : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => r.2.2)
        encQ encNat := by fun_prop
    have htot := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hm)
        (ComputableInPolyTime.const 1))
    have htest := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt' hq1 htot)
      (ComputableInPolyTime.binary_lt' hq2 htot)
    exact ComputableInPolyTime.allWithInput
      (test := fun p q => decide (q.1 < 4 * (2 * p.1 + 1)) && decide (q.2 < 4 * (2 * p.1 + 1)))
      (ComputableInPolyTime.snd encNat (encList (encPair encNat encNat))) htest
  have h3 : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) =>
        ([0, 1, 2, 3] : List ℕ).all fun s => decide (sideCrossCount p.1 p.2 s ≤ rSide))
      encIn encBool := by
    refine ComputableInPolyTime.allConst [0, 1, 2, 3] fun s _ => ?_
    have hsc : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => sideCrossCount p.1 p.2 s)
        encIn encUnary :=
      computableInPolyTime_sideCrossCount.comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const s))
    exact ComputableInPolyTime.unary_le' hsc (ComputableInPolyTime.const rSide)
  refine computableInPolyTime_congr
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) fun p => ?_
  rw [validPairs_eq, totalPortals_eq, sidePortals_eq]
  refine congrArg₂ Bool.and (congrArg₂ Bool.and ?_ ?_) rfl
  · by_cases ha : 1 ≤ p.2.length <;> by_cases hb : p.2.length ≤ 2 * rSide <;> simp [ha, hb]
  · refine congrArg (fun f => p.2.all f) (funext fun q => ?_)
    by_cases ha : q.1 < 4 * (2 * p.1 + 1) <;> by_cases hb : q.2 < 4 * (2 * p.1 + 1) <;>
      simp [ha, hb]

theorem computableInPolyTime_tails {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (List.tails (α := α)) (encList encA) (encList (encList encA)) := by
  have heq : ∀ l : List α, l.tails = (List.range (l.length + 1)).map (fun i => l.drop i) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.tails, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.drop_zero, List.map_map, ih]
      rfl
  have h : ComputableInPolyTime
      (fun l : List α => (List.range (l.length + 1)).map (fun i => l.drop i))
      (encList encA) (encList (encList encA)) := by fun_prop
  exact computableInPolyTime_congr h fun l => (heq l).symm

theorem computableInPolyTime_nonDecLists (k : ℕ) :
    ComputableInPolyTime (nonDecLists k)
      (encList (encPair encNat encNat)) (encList (encList (encPair encNat encNat))) := by
  let encP := encPair encNat encNat
  induction k with
  | zero =>
    exact computableInPolyTime_congr (ComputableInPolyTime.const [[]]) fun _ => rfl
  | succ k ih =>
    have hbranch : ComputableInPolyTime
        (fun s : List (ℕ × ℕ) => match s with
          | [] => []
          | x :: xs => (nonDecLists k (x :: xs)).map (x :: ·))
        (encList encP) (encList (encList encP)) := by
      have hhd : ComputableInPolyTime (fun s : List (ℕ × ℕ) => s.head?)
          (encList encP) (encOption encP) := by fun_prop
      have hbody : ComputableInPolyTime
          (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => (nonDecLists k p.1).map (p.2 :: ·))
          (encPair (encList encP) encP) (encList (encList encP)) :=
        ComputableInPolyTime.mapWithInput
          (ih.comp (ComputableInPolyTime.fst (encList encP) encP))
          (by fun_prop)
      refine computableInPolyTime_congr
        (ComputableInPolyTime.optionElimWithInput
          (body := fun s x => (nonDecLists k s).map (x :: ·))
          hhd (ComputableInPolyTime.const []) hbody) ?_
      intro s; cases s <;> rfl
    have hfl : ComputableInPolyTime
        (fun pool : List (ℕ × ℕ) => pool.tails.flatMap fun s => match s with
          | [] => []
          | x :: xs => (nonDecLists k (x :: xs)).map (x :: ·))
        (encList encP) (encList (encList encP)) :=
      computableInPolyTime_congr
        ((ComputableInPolyTime.flatten (encList encP)).comp
          ((ComputableInPolyTime.map hbranch).comp (computableInPolyTime_tails encP)))
        fun pool => by rw [List.flatMap_def]; rfl
    exact computableInPolyTime_congr
      (ComputableInPolyTime.cons' (ComputableInPolyTime.const []) hfl) fun _ => rfl

theorem computableInPolyTime_allCanonPairs :
    ComputableInPolyTime allCanonPairs encUnary (encList (encPair encNat encNat)) := by
  have htot : ComputableInPolyTime totalPortals encUnary encUnary := by
    have h : ComputableInPolyTime (fun m : ℕ => (2 * m + 1) + (2 * m + 1) +
        ((2 * m + 1) + (2 * m + 1))) encUnary encUnary := by
      have h1 : ComputableInPolyTime (fun m : ℕ => m + m + 1) encUnary encUnary := by fun_prop
      have h2 := ComputableInPolyTime.unary_add' h1 h1
      exact computableInPolyTime_congr (ComputableInPolyTime.unary_add' h2 h2) fun m => by omega
    exact computableInPolyTime_congr h fun m => by rw [totalPortals_eq, sidePortals_eq]; omega
  have hinner : ComputableInPolyTime
      (fun q : ℕ × ℕ => (List.range (totalPortals q.1 - q.2)).map fun d => (q.2, q.2 + d))
      (encPair encUnary encUnary) (encList (encPair encNat encNat)) := by
    have hsub : ComputableInPolyTime (fun q : ℕ × ℕ => totalPortals q.1 - q.2)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_sub'
        (htot.comp (ComputableInPolyTime.fst encUnary encUnary))
        (ComputableInPolyTime.snd encUnary encUnary)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hsub) ?_
    have hp : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => r.1.2)
        (encPair (encPair encUnary encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hd : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => r.2)
        (encPair (encPair encUnary encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact hp.prod (ComputableInPolyTime.binary_add' hp hd)
  exact computableInPolyTime_congr
    (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp htot) hinner)
    fun _ => rfl

theorem computableInPolyTime_allValidPairs (rSide : ℕ) :
    ComputableInPolyTime (fun m0 => allValidPairs m0 rSide)
      encUnary (encList (encList (encPair encNat encNat))) := by
  have hnd := (computableInPolyTime_nonDecLists (2 * rSide)).comp computableInPolyTime_allCanonPairs
  refine computableInPolyTime_congr (ComputableInPolyTime.filterWithInput hnd ?_) fun _ => rfl
  exact (computableInPolyTime_validPairs rSide).comp
    ((ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.fst encUnary (encList (encPair encNat encNat)))).prod
      (ComputableInPolyTime.snd encUnary (encList (encPair encNat encNat))))

private theorem perm_filter_not_append_filter_local {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter (fun x => !p x) ++ l.filter p).Perm l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hpa : p a <;>
      simp only [List.filter_cons, hpa, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
    · exact ih.cons a
    · exact List.perm_middle.trans (ih.cons a)

theorem computableInPolyTime_sortPairSegs :
    ComputableInPolyTime sortPairSegs
      (encList (encPair (encPair encNat encNat) (encList encOptionNat)))
      (encList (encPair (encPair encNat encNat) (encList encOptionNat))) := by
  let encE := encPair (encPair encNat encNat) (encList encOptionNat)
  have hcanon : ComputableInPolyTime canonPairSeg encE encE := by
    have hp1 : ComputableInPolyTime (fun e : (ℕ × ℕ) × List (Option ℕ) => e.1.1)
        encE encNat := by fun_prop
    have hp2 : ComputableInPolyTime (fun e : (ℕ × ℕ) × List (Option ℕ) => e.1.2)
        encE encNat := by fun_prop
    have hw : ComputableInPolyTime (fun e : (ℕ × ℕ) × List (Option ℕ) => e.2)
        encE (encList encOptionNat) := by fun_prop
    have hrev := (ComputableInPolyTime.listReverse encOptionNat).comp hw
    have hle := ComputableInPolyTime.binary_le' hp1 hp2
    exact computableInPolyTime_congr
      (hle.ite ComputableInPolyTime.id' ((hp2.prod hp1).prod hrev))
      fun e => by rw [canonPairSeg_eq]; simp
  have hins : ComputableInPolyTime
      (fun p : List ((ℕ × ℕ) × List (Option ℕ)) × ((ℕ × ℕ) × List (Option ℕ)) =>
        insertPairSeg p.1 p.2)
      (encPair (encList encE) encE) (encList encE) := by
    let encP := encPair (encList encE) encE
    let encQ := encPair encP encE
    have hlt : ComputableInPolyTime
        (fun q : (List ((ℕ × ℕ) × List (Option ℕ)) ×
            ((ℕ × ℕ) × List (Option ℕ))) × ((ℕ × ℕ) × List (Option ℕ)) =>
          decide (q.1.2.1.1 < q.2.1.1) ||
            (decide (q.1.2.1.1 = q.2.1.1) && decide (q.1.2.1.2 < q.2.1.2)))
        encQ encBool := by
      have ha1 : ComputableInPolyTime (fun q : (List ((ℕ × ℕ) × List (Option ℕ)) ×
          ((ℕ × ℕ) × List (Option ℕ))) × ((ℕ × ℕ) × List (Option ℕ)) => q.1.2.1.1)
          encQ encNat := by fun_prop
      have ha2 : ComputableInPolyTime (fun q : (List ((ℕ × ℕ) × List (Option ℕ)) ×
          ((ℕ × ℕ) × List (Option ℕ))) × ((ℕ × ℕ) × List (Option ℕ)) => q.1.2.1.2)
          encQ encNat := by fun_prop
      have hb1 : ComputableInPolyTime (fun q : (List ((ℕ × ℕ) × List (Option ℕ)) ×
          ((ℕ × ℕ) × List (Option ℕ))) × ((ℕ × ℕ) × List (Option ℕ)) => q.2.1.1)
          encQ encNat := by fun_prop
      have hb2 : ComputableInPolyTime (fun q : (List ((ℕ × ℕ) × List (Option ℕ)) ×
          ((ℕ × ℕ) × List (Option ℕ))) × ((ℕ × ℕ) × List (Option ℕ)) => q.2.1.2)
          encQ encNat := by fun_prop
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.binary_lt' ha1 hb1)
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.decide_eq' ha1 hb1)
          (ComputableInPolyTime.binary_lt' ha2 hb2))
    have hnot_lt := ComputableInPolyTime.bool_not.comp hlt
    have hl1 := ComputableInPolyTime.filterWithInput
      (test := fun p x => !(decide (p.2.1.1 < x.1.1) ||
        (decide (p.2.1.1 = x.1.1) && decide (p.2.1.2 < x.1.2))))
      (ComputableInPolyTime.fst (encList encE) encE)
      (computableInPolyTime_congr hnot_lt fun _ => rfl)
    have hl2 := ComputableInPolyTime.filterWithInput
      (test := fun p x => decide (p.2.1.1 < x.1.1) ||
        (decide (p.2.1.1 = x.1.1) && decide (p.2.1.2 < x.1.2)))
      (ComputableInPolyTime.fst (encList encE) encE) hlt
    have h := ComputableInPolyTime.listAppend' hl1
      (ComputableInPolyTime.cons' (ComputableInPolyTime.snd (encList encE) encE) hl2)
    refine computableInPolyTime_congr h fun p => ?_
    rw [insertPairSeg_eq]; dsimp only
    have heq : ∀ x : (ℕ × ℕ) × List (Option ℕ),
        (decide (p.2.1.1 < x.1.1) || (decide (p.2.1.1 = x.1.1) && decide (p.2.1.2 < x.1.2))) =
        decide (p.2.1.1 < x.1.1 ∨ (p.2.1.1 = x.1.1 ∧ p.2.1.2 < x.1.2)) := by
      intro x
      by_cases h1 : p.2.1.1 < x.1.1 <;> by_cases h2 : p.2.1.1 = x.1.1 <;>
        by_cases h3 : p.2.1.2 < x.1.2 <;> simp [h1, h2, h3]
    refine congrArg₂ List.append
      (List.filter_congr fun x _ => congrArg (!·) (heq x))
      (congrArg (p.2 :: ·) (List.filter_congr fun x _ => heq x))
  have hfold : ComputableInPolyTime
      (fun l : List ((ℕ × ℕ) × List (Option ℕ)) => l.foldl insertPairSeg [])
      (encList encE) (encList encE) := by
    refine ComputableInPolyTime.foldl' (encIn := encList encE) (encA := encE) (encB := encList encE)
      ComputableInPolyTime.id'
      (ComputableInPolyTime.const [])
      hins (B := fun l => (encList encE l).length) PolyBounded.self ?_
    intro l i _
    have hperm : ((l.take i).foldl insertPairSeg []).Perm (l.take i) := by
      have hgen : ∀ (t acc : List ((ℕ × ℕ) × List (Option ℕ))),
          (t.foldl insertPairSeg acc).Perm (t ++ acc) := by
        intro t; induction t with
        | nil => intro acc; simp
        | cons a as ih =>
          intro acc; simp only [List.foldl_cons, List.cons_append]
          have h1 : (insertPairSeg acc a).Perm (a :: acc) := by
            rw [insertPairSeg_eq]
            exact List.perm_middle.trans
              ((perm_filter_not_append_filter_local acc _).cons a)
          exact (ih _).trans ((h1.append_left as).trans List.perm_middle)
      simpa using hgen (l.take i) []
    rw [length_encList_perm_eq encE hperm]
    exact length_encList_take_le encE l i
  exact computableInPolyTime_congr (hfold.comp (ComputableInPolyTime.map hcanon)) fun _ => rfl

theorem computableInPolyTime_contractOne :
    ComputableInPolyTime (fun p : ℕ × ContractState => contractOne p.1 p.2)
      (encPair encNat encContractState) (encOption encContractState) := by
  let encOut := encOption encContractState
  have hR : ComputableInPolyTime
      (fun _ : ℕ × List (Option ℕ) => (none : Option ContractState))
      (encPair encNat (encList encOptionNat)) encOut :=
    ComputableInPolyTime.const none
  have hL : ComputableInPolyTime
      (fun p : ℕ × List GlueSeg => contractOne p.1 (Sum.inl p.2))
      (encPair encNat (encList encGlueSeg)) encOut := by
    let encP := encPair encNat (encList encGlueSeg)
    let encPQ := encPair encP encGlueSeg
    have htouch : ComputableInPolyTime
        (fun q : (ℕ × List GlueSeg) × GlueSeg =>
          decide (q.2.1.1 = (0, q.1.1)) || decide (q.2.1.2 = (0, q.1.1)))
        encPQ encBool := by
      have h0k : ComputableInPolyTime (fun q : (ℕ × List GlueSeg) × GlueSeg => (0, q.1.1))
          encPQ encGlueEnd :=
        (ComputableInPolyTime.const 0).prod (by fun_prop)
      have he1 : ComputableInPolyTime (fun q : (ℕ × List GlueSeg) × GlueSeg => q.2.1.1)
          encPQ encGlueEnd := by fun_prop
      have he2 : ComputableInPolyTime (fun q : (ℕ × List GlueSeg) × GlueSeg => q.2.1.2)
          encPQ encGlueEnd := by fun_prop
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.decide_eq' he1 h0k)
        (ComputableInPolyTime.decide_eq' he2 h0k)
    have htouch' : ComputableInPolyTime
        (fun q : (ℕ × List GlueSeg) × GlueSeg =>
          decide (q.2.1.1 = (0, q.1.1) ∨ q.2.1.2 = (0, q.1.1)))
        encPQ encBool :=
      computableInPolyTime_congr htouch fun q => by
        by_cases h1 : q.2.1.1 = (0, q.1.1) <;> by_cases h2 : q.2.1.2 = (0, q.1.1) <;> simp [h1, h2]
    have hinc : ComputableInPolyTime
        (fun p : ℕ × List GlueSeg =>
          p.2.filter fun e => decide (e.1.1 = (0, p.1) ∨ e.1.2 = (0, p.1)))
        encP (encList encGlueSeg) :=
      ComputableInPolyTime.filterWithInput
        (test := fun p e => decide (e.1.1 = (0, p.1) ∨ e.1.2 = (0, p.1)))
        (ComputableInPolyTime.snd encNat (encList encGlueSeg)) htouch'
    have hrest : ComputableInPolyTime
        (fun p : ℕ × List GlueSeg =>
          p.2.filter fun e => !decide (e.1.1 = (0, p.1) ∨ e.1.2 = (0, p.1)))
        encP (encList encGlueSeg) :=
      ComputableInPolyTime.filterWithInput
        (test := fun p e => !decide (e.1.1 = (0, p.1) ∨ e.1.2 = (0, p.1)))
        (ComputableInPolyTime.snd encNat (encList encGlueSeg))
        (computableInPolyTime_congr (ComputableInPolyTime.bool_not.comp htouch') fun _ => rfl)
    have d0 : GlueSeg := (((0, 0), (0, 0)), [])
    have hs0 : ComputableInPolyTime
        (fun p : ℕ × List GlueSeg =>
          (p.2.filter fun e => decide (e.1.1 = (0, p.1) ∨ e.1.2 = (0, p.1))).getD 0 d0)
        encP encGlueSeg :=
      ComputableInPolyTime.listGetDWithInput hinc (ComputableInPolyTime.const 0) d0
    have hs1 : ComputableInPolyTime
        (fun p : ℕ × List GlueSeg =>
          (p.2.filter fun e => decide (e.1.1 = (0, p.1) ∨ e.1.2 = (0, p.1))).getD 1 d0)
        encP encGlueSeg :=
      ComputableInPolyTime.listGetDWithInput hinc (ComputableInPolyTime.const 1) d0
    let encB := encPair (encPair encP (encPair (encList encGlueSeg) (encList encGlueSeg)))
      (encPair encGlueSeg encGlueSeg)
    have hbr : ComputableInPolyTime
        (fun q : ((ℕ × List GlueSeg) × (List GlueSeg × List GlueSeg)) ×
            (GlueSeg × GlueSeg) =>
          let k := q.1.1.1; let inc := q.1.2.1; let rest := q.1.2.2
          let s0 := q.2.1; let s1 := q.2.2
          if decide (inc.length = 1) then
            if decide (s0.1.1 = (0, k)) && decide (s0.1.2 = (0, k)) && rest.isEmpty then
              some (Sum.inr s0.2)
            else none
          else if decide (inc.length = 2) then
            if (decide (s0.1.1 = (0, k)) && decide (s0.1.2 = (0, k))) ||
               (decide (s1.1.1 = (0, k)) && decide (s1.1.2 = (0, k))) then none
            else
              let a := if decide (s0.1.2 = (0, k)) then s0.1.1 else s0.1.2
              let wa := if decide (s0.1.2 = (0, k)) then s0.2 else s0.2.reverse
              let b := if decide (s1.1.1 = (0, k)) then s1.1.2 else s1.1.1
              let wb := if decide (s1.1.1 = (0, k)) then s1.2 else s1.2.reverse
              some (Sum.inl (((a, b), wa ++ wb) :: rest))
          else none)
        encB encOut := by
      let Q := ((ℕ × List GlueSeg) × (List GlueSeg × List GlueSeg)) × (GlueSeg × GlueSeg)
      have hk : ComputableInPolyTime (fun q : Q => q.1.1.1) encB encNat := by fun_prop
      have h0k : ComputableInPolyTime (fun q : Q => (0, q.1.1.1)) encB encGlueEnd :=
        (ComputableInPolyTime.const 0).prod hk
      have hincL : ComputableInPolyTime (fun q : Q => q.1.2.1.length) encB encUnary := by fun_prop
      have hrestQ : ComputableInPolyTime (fun q : Q => q.1.2.2) encB (encList encGlueSeg) := by
        fun_prop
      have hrestEmpty : ComputableInPolyTime (fun q : Q => q.1.2.2.isEmpty) encB encBool := by
        fun_prop
      have hs0a : ComputableInPolyTime (fun q : Q => q.2.1.1.1) encB encGlueEnd := by fun_prop
      have hs0b : ComputableInPolyTime (fun q : Q => q.2.1.1.2) encB encGlueEnd := by fun_prop
      have hs0w : ComputableInPolyTime (fun q : Q => q.2.1.2) encB (encList encOptionNat) := by
        fun_prop
      have hs1a : ComputableInPolyTime (fun q : Q => q.2.2.1.1) encB encGlueEnd := by fun_prop
      have hs1b : ComputableInPolyTime (fun q : Q => q.2.2.1.2) encB encGlueEnd := by fun_prop
      have hs1w : ComputableInPolyTime (fun q : Q => q.2.2.2) encB (encList encOptionNat) := by
        fun_prop
      have he0a := ComputableInPolyTime.decide_eq' hs0a h0k
      have he0b := ComputableInPolyTime.decide_eq' hs0b h0k
      have he1a := ComputableInPolyTime.decide_eq' hs1a h0k
      have he1b := ComputableInPolyTime.decide_eq' hs1b h0k
      have hnone : ComputableInPolyTime (fun _ : Q => (none : Option ContractState))
          encB encOut := ComputableInPolyTime.const none
      have hbr1_cond := ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' he0a he0b) hrestEmpty
      have hbr1_val : ComputableInPolyTime (fun q : Q => some (Sum.inr q.2.1.2)) encB encOut :=
        (ComputableInPolyTime.optionSome encContractState).comp
          ((ComputableInPolyTime.sumInr (encList encGlueSeg) (encList encOptionNat)).comp hs0w)
      have hbr1 := hbr1_cond.ite hbr1_val hnone
      have hbad2 := ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_and' he0a he0b)
        (ComputableInPolyTime.bool_and' he1a he1b)
      have ha_end := he0b.ite hs0a hs0b
      have hwa := he0b.ite hs0w ((ComputableInPolyTime.listReverse encOptionNat).comp hs0w)
      have hb_end := he1a.ite hs1b hs1a
      have hwb := he1a.ite hs1w ((ComputableInPolyTime.listReverse encOptionNat).comp hs1w)
      have hseg := (ha_end.prod hb_end).prod (ComputableInPolyTime.listAppend' hwa hwb)
      have hbr2_val := (ComputableInPolyTime.optionSome encContractState).comp
        ((ComputableInPolyTime.sumInl (encList encGlueSeg) (encList encOptionNat)).comp
          (ComputableInPolyTime.cons' hseg hrestQ))
      have hbr2 := hbad2.ite hnone hbr2_val
      have hres :=
        (ComputableInPolyTime.decide_eq' hincL (ComputableInPolyTime.const 1)).ite hbr1
          ((ComputableInPolyTime.decide_eq' hincL (ComputableInPolyTime.const 2)).ite hbr2 hnone)
      exact computableInPolyTime_congr hres fun _ => rfl
    have hres := hbr.comp
      ((ComputableInPolyTime.id'.prod (hinc.prod hrest)).prod (hs0.prod hs1))
    refine computableInPolyTime_congr hres fun p => ?_
    rw [contractOne_inl]; dsimp only [Function.comp_apply]
    set inc := p.2.filter fun e => decide (e.1.1 = (0, p.1) ∨ e.1.2 = (0, p.1))
    set rest := p.2.filter fun e => !decide (e.1.1 = (0, p.1) ∨ e.1.2 = (0, p.1))
    cases hinc_eq : inc with
    | nil => rfl
    | cons s0 rest0 =>
      cases rest0 with
      | nil =>
        rcases s0 with ⟨⟨u, v⟩, w⟩
        simp only [List.length_cons, List.length_nil, decide_true, ↓reduceIte,
          List.getD_cons_zero]
        by_cases h1 : u = (0, p.1) <;> by_cases h2 : v = (0, p.1) <;>
          cases he : rest.isEmpty <;>
          simp [h1, h2]
      | cons s1 rest1 =>
        cases rest1 with
        | nil =>
          rcases s0 with ⟨⟨u1, v1⟩, w1⟩
          rcases s1 with ⟨⟨u2, v2⟩, w2⟩
          simp only [List.length_cons, List.length_nil, show (2 : ℕ) ≠ 1 by decide,
            decide_false, Bool.false_eq_true, ↓reduceIte, decide_true, List.getD_cons_zero,
            List.getD_cons_succ]
          by_cases h1 : u1 = (0, p.1) <;> by_cases h2 : v1 = (0, p.1) <;>
            by_cases h3 : u2 = (0, p.1) <;> by_cases h4 : v2 = (0, p.1) <;>
            simp [h1, h2, h3, h4]
        | cons s2 rest2 =>
          have hne1 : (s0 :: s1 :: s2 :: rest2).length ≠ 1 := by simp
          have hne2 : (s0 :: s1 :: s2 :: rest2).length ≠ 2 := by simp
          simp only [hne1, hne2, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact computableInPolyTime_congr
    (ComputableInPolyTime.sumElimSnd
      (left := fun k segs => contractOne k (Sum.inl segs))
      (right := fun _ _ => none) hL hR)
    fun p => by cases p.2 <;> rfl

theorem computableInPolyTime_contractAll_const (a : ℕ) :
    ComputableInPolyTime (contractAll a) (encList encGlueSeg) (encOption encContractState) := by
  induction a with
  | zero =>
    have h0 := (ComputableInPolyTime.optionSome encContractState).comp
      (ComputableInPolyTime.sumInl (encList encGlueSeg) (encList encOptionNat))
    exact computableInPolyTime_congr h0 fun _ => rfl
  | succ a ih =>
    have hbody : ComputableInPolyTime
        (fun p : List GlueSeg × ContractState => contractOne a p.2)
        (encPair (encList encGlueSeg) encContractState) (encOption encContractState) :=
      computableInPolyTime_congr
        (computableInPolyTime_contractOne.comp
          ((ComputableInPolyTime.const a).prod
            (ComputableInPolyTime.snd (encList encGlueSeg) encContractState)))
        fun _ => rfl
    have helim := ComputableInPolyTime.optionElimWithInput
      (body := fun (_ : List GlueSeg) st => contractOne a st)
      ih (ComputableInPolyTime.const none) hbody
    have hstep : ComputableInPolyTime
        (fun e : List GlueSeg => (contractAll a e).bind (contractOne a))
        (encList encGlueSeg) (encOption encContractState) :=
      computableInPolyTime_congr helim fun e => by
        cases contractAll a e <;> rfl
    refine computableInPolyTime_congr hstep fun edges => ?_
    rw [contractAll_eq, contractAll_eq]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem computableInPolyTime_contractAll_le (rSide : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List GlueSeg => if p.1 ≤ rSide then contractAll p.1 p.2 else none)
      (encPair encUnary (encList encGlueSeg)) (encOption encContractState) := by
  induction rSide with
  | zero =>
    have h0 := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.fst encUnary (encList encGlueSeg))
      (ComputableInPolyTime.const 0)
    refine computableInPolyTime_congr
      (h0.ite
        ((computableInPolyTime_contractAll_const 0).comp
          (ComputableInPolyTime.snd encUnary (encList encGlueSeg)))
        (ComputableInPolyTime.const none)) ?_
    intro ⟨a, edges⟩; cases a <;> simp
  | succ r ih =>
    have heq := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.fst encUnary (encList encGlueSeg))
      (ComputableInPolyTime.const (r + 1))
    refine computableInPolyTime_congr
      (heq.ite
        ((computableInPolyTime_contractAll_const (r + 1)).comp
          (ComputableInPolyTime.snd encUnary (encList encGlueSeg)))
        ih) ?_
    intro ⟨a, edges⟩
    by_cases h1 : a = r + 1
    · subst h1; simp
    · have hiff : (a ≤ r + 1) ↔ (a ≤ r) := by omega
      simp [h1, hiff]

theorem computableInPolyTime_rotateClosedToTour :
    ComputableInPolyTime rotateClosedToTour (encList encOptionNat) (encList encNat) := by
  have hidx : ComputableInPolyTime (fun w : List (Option ℕ) => w.findIdx Option.isNone)
      (encList encOptionNat) encUnary := by
    have heq : ∀ w : List (Option ℕ),
        w.findIdx Option.isNone = @List.idxOf (Option ℕ) instBEqOfDecidableEq none w := by
      intro w; induction w with
      | nil => rfl
      | cons x xs ih =>
        cases x with
        | none => rfl
        | some j =>
          have h1 : @List.idxOf (Option ℕ) instBEqOfDecidableEq none (some j :: xs) =
              @List.idxOf (Option ℕ) instBEqOfDecidableEq none xs + 1 := by
            unfold List.idxOf
            rw [List.findIdx_cons]
            rfl
          rw [List.findIdx_cons, h1]; simp [ih]
    refine computableInPolyTime_congr
      ((ComputableInPolyTime.idxOf encOptionNat).comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const none)))
      fun w => by dsimp only [Function.comp_apply]; exact (heq w).symm
  have hrot : ComputableInPolyTime
      (fun w : List (Option ℕ) =>
        w.drop (w.findIdx Option.isNone + 1) ++ w.take (w.findIdx Option.isNone))
      (encList encOptionNat) (encList encOptionNat) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listDropWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.listTakeWithInput ComputableInPolyTime.id' hidx)
  have hfm : ComputableInPolyTime (fun l : List (Option ℕ) => l.filterMap id)
      (encList encOptionNat) (encList encNat) := by
    have heq : ∀ l : List (Option ℕ),
        l.filterMap id = l.flatMap fun o => match o with | none => [] | some j => [j] := by
      intro l; induction l with
      | nil => rfl
      | cons o os ih =>
        cases o with
        | none =>
          rw [List.filterMap_cons_none (f := id) rfl, List.flatMap_cons, List.nil_append, ih]
        | some j =>
          rw [List.filterMap_cons_some (f := id) rfl, List.flatMap_cons, List.singleton_append, ih]
    have hstep : ComputableInPolyTime
        (fun p : List (Option ℕ) × Option ℕ =>
          match p.2 with | none => [] | some j => [j])
        (encPair (encList encOptionNat) encOptionNat) (encList encNat) := by
      have helim := ComputableInPolyTime.optionElimWithInput
        (body := fun (_ : List (Option ℕ) × Option ℕ) (j : ℕ) => [j])
        (ComputableInPolyTime.snd (encList encOptionNat) encOptionNat)
        (ComputableInPolyTime.const (encIn := encPair (encList encOptionNat) encOptionNat)
          (encOut := encList encNat) [])
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.snd (encPair (encList encOptionNat) encOptionNat) encNat)
          (ComputableInPolyTime.const []))
      exact computableInPolyTime_congr helim fun p => by cases p.2 <;> rfl
    exact computableInPolyTime_congr
      (ComputableInPolyTime.flatMapWithInput
        (f := fun (_ : List (Option ℕ)) o => match o with | none => [] | some j => [j])
        ComputableInPolyTime.id' hstep)
      fun l => (heq l).symm
  exact computableInPolyTime_congr (hfm.comp hrot) fun _ => rfl

end Papers.arxiv_2209_05520
