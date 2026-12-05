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

public import Papers.arxiv_2208_12543.SHierarchyFinder
public import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Building Blocks for `lem:fat-compute`

This module proves polynomial-time computability of all elementary subroutines of the DFS
bounded-search-tree `k`-fat elimination tree finder: `List.dedup`, `cappedPow2`, `growConnected`,
`bfsStep`, `bfsLayers`, `bfsParent`, `bfsPath`, `connectToRoot`, `mergeFat`, and
`FatElimData.toElimForestData`, together with encoding-length helpers `length_encNat_eq_size`,
`fst_length_le_encPair`, and `snd_length_le_encPair`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: Basic `ComputableInPolyTime` and encoding-length helpers -/

public theorem poly_binary_min {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => min (f x) (g x)) enc encNat :=
  (ComputableInPolyTime.ite' (poly_binary_le hf hg) hf hg).of_enc_eq fun x =>
    congrArg encNat (by
      by_cases h : f x ≤ g x
      · simp [h]
      · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)])

private lemma list_dedup_eq_last_occ {α : Type*} [DecidableEq α] (a₀ : α) (l : List α) :
    ((List.range l.length).filter fun i =>
      !((List.range l.length).any fun j =>
        decide (i < j) && (l.getD i a₀ == l.getD j a₀))).map
      (fun i => l.getD i a₀) = l.dedup := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have htail :
        (((List.range xs.length).filter fun i =>
          !((0 :: (List.range xs.length).map Nat.succ).any fun j =>
            decide (i + 1 < j) && ((x :: xs).getD (i + 1) a₀ == (x :: xs).getD j a₀))).map
          fun i => (x :: xs).getD (i + 1) a₀) = xs.dedup := by
      have hpred : (fun i =>
          !((0 :: (List.range xs.length).map Nat.succ).any fun j =>
            decide (i + 1 < j) && ((x :: xs).getD (i + 1) a₀ == (x :: xs).getD j a₀))) =
          (fun i =>
          !((List.range xs.length).any fun j =>
            decide (i < j) && (xs.getD i a₀ == xs.getD j a₀))) := by
        funext i
        simp only [List.any_cons, List.any_map, Nat.not_lt_zero, decide_false, Bool.false_and,
          Bool.false_or]
        congr 1
      rw [hpred]
      simpa only [List.getD_cons_succ] using ih
    have h0 :
        (!((0 :: (List.range xs.length).map Nat.succ).any fun j =>
          decide (0 < j) && ((x :: xs).getD 0 a₀ == (x :: xs).getD j a₀))) =
        decide (x ∉ xs) := by
      apply Bool.eq_iff_iff.2
      simp only [List.any_cons, List.any_map, Nat.lt_irrefl, decide_false, Bool.false_and,
        Bool.false_or, Bool.not_eq_true', List.any_eq_false, Function.comp_apply,
        Nat.zero_lt_succ, decide_true, Bool.true_and, List.getD_cons_zero, List.getD_cons_succ,
        beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        exact h j (List.mem_range.mpr hj) (by rw [list_getD_eq _ _ hj])
      · intro hx j hj heq
        have hj' : j < xs.length := List.mem_range.mp hj
        rw [list_getD_eq _ _ hj'] at heq
        exact hx (heq ▸ List.getElem_mem hj')
    rw [h0]
    by_cases hmem : x ∈ xs
    · simp only [hmem, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        Function.comp_def]
      have : (List.map (fun i => (x :: xs).getD i a₀)
          (List.map Nat.succ (List.filter (fun i =>
            !List.any (0 :: List.map Nat.succ (List.range xs.length))
              (fun j => decide (i.succ < j) &&
                ((x :: xs).getD i.succ a₀ == (x :: xs).getD j a₀)))
            (List.range xs.length)))) = xs.dedup := by
        rw [List.map_map]; exact htail
      rw [this, List.dedup_cons_of_mem hmem]
    · simp only [hmem, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
        List.getD_cons_zero, Function.comp_def]
      have : (List.map (fun i => (x :: xs).getD i a₀)
          (List.map Nat.succ (List.filter (fun i =>
            !List.any (0 :: List.map Nat.succ (List.range xs.length))
              (fun j => decide (i.succ < j) &&
                ((x :: xs).getD i.succ a₀ == (x :: xs).getD j a₀)))
            (List.range xs.length)))) = xs.dedup := by
        rw [List.map_map]; exact htail
      rw [this, List.dedup_cons_of_notMem hmem]

/-- Polynomial-time `List.dedup` on `List ℕ`. -/
public theorem computableInPolyTime_dedup_nat :
    ComputableInPolyTime (fun l : List ℕ => l.dedup) (encList encNat) (encList encNat) := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hlen := ComputableInPolyTime.length_list encNat
  have hrange := ComputableInPolyTime.range.comp hlen
  have hfilt : ComputableInPolyTime
      (fun x : List ℕ => (List.range x.length).filter fun i =>
        !((List.range x.length).any fun j =>
          decide (i < j) && (x.getD i 0 == x.getD j 0)))
      (encList encNat) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrange ?_
    let enc1 := encPair (encList encNat) encUnary
    have hx1 : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1) enc1 (encList encNat) :=
      ComputableInPolyTime.fst _ _
    have hi1 : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2) enc1 encUnary :=
      ComputableInPolyTime.snd _ _
    refine poly_bool_not (ComputableInPolyTime.anyWithInput (hrange.comp hx1) ?_)
    let enc2 := encPair enc1 encUnary
    have hp2 : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1) enc2 enc1 :=
      ComputableInPolyTime.fst _ _
    have hx2 := hx1.comp hp2
    have hi2 := hi1.comp hp2
    have hj2 : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.2) enc2 encUnary :=
      ComputableInPolyTime.snd _ _
    have hlt := ComputableInPolyTime.binary_lt' (hb.comp hi2) (hb.comp hj2)
    have hgi := ComputableInPolyTime.listGetDWithInput (fallback := 0) hx2 hi2
    have hgj := ComputableInPolyTime.listGetDWithInput (fallback := 0) hx2 hj2
    exact poly_bool_and hlt (poly_binary_beq hgi hgj)
  have hget : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD p.2 0)
      (encPair (encList encNat) encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (fallback := 0)
      (ComputableInPolyTime.fst (encList encNat) encUnary)
      (ComputableInPolyTime.snd (encList encNat) encUnary)
  have hmap := ComputableInPolyTime.mapWithInput (f := fun (x : List ℕ) (i : ℕ) => x.getD i 0)
    hfilt hget
  exact hmap.of_enc_eq fun x => congrArg (encList encNat) (list_dedup_eq_last_occ 0 x).symm

/-! ### Part 2: Encoding-length bounds for iteration invariants -/

public section

lemma length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

lemma length_encNat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  rw [length_encNat_eq_size, length_encNat_eq_size]
  exact Nat.size_le_size h

private lemma length_encUnary_eq (n : ℕ) : (encUnary n).length = n := by
  simp [encUnary_apply]

lemma fst_length_le_encPair {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (p : α × β) : (ea p.1).length ≤ (encPair ea eb p).length := by
  simp; omega

lemma snd_length_le_encPair {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (p : α × β) : (eb p.2).length ≤ (encPair ea eb p).length := by
  simp

lemma encList_sublist_length_le {α : Type} (enc : α ↪ List Bool) {l₁ l₂ : List α}
    (h : List.Sublist l₁ l₂) : (encList enc l₁).length ≤ (encList enc l₂).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [encList_cons, List.length_append]
    omega
  | cons_cons a _ ih =>
    simp only [encList_cons, List.length_append]
    omega

lemma length_encList_le_mul {α : Type} (enc : α ↪ List Bool) (l : List α) (M : ℕ)
    (hM : ∀ x ∈ l, (enc x).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 4) + 2 := by
  induction l with
  | nil => simp [encList_nil]
  | cons a xs ih =>
    simp only [encList_cons, List.length_append, List.length_cons, length_frame]
    have ha := hM a List.mem_cons_self
    have hxs := ih fun x hx => hM x (List.mem_cons_of_mem a hx)
    nlinarith

lemma mem_encList_length_le {α : Type} (enc : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  induction l with
  | nil => cases hx
  | cons a xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have := ih hx'; omega

lemma length_encList_ge_length {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a xs ih =>
    simp only [encList_cons, List.length_append, List.length_cons, length_frame]
    omega

end

/-! ### Part 3: Polynomial-time subroutines for `dfsSolveFat` and `toElimForestData` -/

/-- Polynomial-time `cappedPow2 e cap` (with `e` binary and `cap` unary). -/
public theorem computableInPolyTime_cappedPow2 :
    ComputableInPolyTime (fun p : ℕ × ℕ => cappedPow2 p.1 p.2)
      (encPair encNat encUnary) encNat := by
  have hpar : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encNat encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNat encUnary)
  have hcount : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
      (encPair encNat encUnary) encUnary :=
    (ComputableInPolyTime.binary_min_unary'
      (ComputableInPolyTime.snd encNat encUnary)
      (ComputableInPolyTime.fst encNat encUnary)).of_enc_eq fun p =>
      congrArg encUnary (Nat.min_comm p.1 p.2)
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => min 1 p.2)
      (encPair encNat encUnary) encNat :=
    poly_binary_min (ComputableInPolyTime.const (encOut := encNat) 1) hpar
  have hstep : ComputableInPolyTime (fun q : ℕ × ℕ => min (2 * q.2) q.1)
      (encPair encNat encNat) encNat :=
    poly_binary_min
      (ComputableInPolyTime.binary_mul.comp
        ((ComputableInPolyTime.const (encOut := encNat) 2).prod
          (ComputableInPolyTime.snd encNat encNat)))
      (ComputableInPolyTime.fst encNat encNat)
  have hiter_le : ∀ cap t, (fun x => min (2 * x) cap)^[t] (min 1 cap) ≤ cap := by
    intro cap t
    induction t with
    | zero => exact Nat.min_le_right 1 cap
    | succ t _ =>
      rw [Function.iterate_succ_apply']
      exact Nat.min_le_right _ cap
  have hloop := ComputableInPolyTime.iterateWith (encPar := encNat) (encState := encNat)
    (par := fun p : ℕ × ℕ => p.2) (count := fun p : ℕ × ℕ => min p.1 p.2)
    (init := fun p : ℕ × ℕ => min 1 p.2) (step := fun cap x => min (2 * x) cap)
    hpar hcount hinit hstep (bound := fun p => (encNat p.2).length) hpar.polyBounded_length
    (fun p i _ => length_encNat_le_of_le (hiter_le p.2 i))
  exact hloop.of_enc_eq fun p => rfl

private lemma growConnected_eq_iterate (G : Cslib.Complexity.Graph) (U : List ℕ) (r : ℕ) :
    growConnected G U r =
      (fun R : List ℕ =>
        match U.find? fun v => !(R.any (· == v)) && R.any fun u => isAdjB G u v with
        | some v => v :: R
        | none => R)^[r] (U.take 1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- Polynomial-time `growConnected G U r` (with `r` unary). -/
public theorem computableInPolyTime_growConnected :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => growConnected p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encNat) := by
  let encIn := encPair (encPair encGraph (encList encNat)) encUnary
  let encP := encPair encGraph (encList encNat)
  let encSt := encList encNat
  let step : (Cslib.Complexity.Graph × List ℕ) → List ℕ → List ℕ := fun gu R =>
    match gu.2.find? fun v => !(R.any (· == v)) && R.any fun u => isAdjB gu.1 u v with
    | some v => v :: R
    | none => R
  have hpar : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1)
      encIn encP := ComputableInPolyTime.fst _ _
  have hcount : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.2)
      encIn encUnary := ComputableInPolyTime.snd _ _
  have hU_in : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2)
      encIn (encList encNat) := (ComputableInPolyTime.snd encGraph (encList encNat)).comp hpar
  have hinit : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2.take 1)
      encIn encSt := by
    have h1 := ComputableInPolyTime.ite'
      ((ComputableInPolyTime.listIsEmpty' encNat).comp hU_in)
      (ComputableInPolyTime.const (encOut := encSt) [])
      ((ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.listHeadDWithInput hU_in
          (ComputableInPolyTime.const (encOut := encNat) 0)).prod
          (ComputableInPolyTime.const (encOut := encSt) [])))
    exact h1.of_enc_eq fun p => congrArg encSt (by
      rcases p with ⟨⟨G, U⟩, r⟩
      cases U <;> rfl)
  have hstep : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ =>
      step q.1 q.2) (encPair encP encSt) encSt := by
    let encQ := encPair encP encSt
    have hgu : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ => q.1)
        encQ encP := ComputableInPolyTime.fst _ _
    have hR : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ => q.2)
        encQ encSt := ComputableInPolyTime.snd _ _
    have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp hgu
    have hU := (ComputableInPolyTime.snd encGraph (encList encNat)).comp hgu
    have hfind : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ =>
        q.1.2.find? fun v => !(q.2.any (· == v)) && q.2.any fun u => isAdjB q.1.1 u v)
        encQ (encOption encNat) := by
      refine ComputableInPolyTime.findWithInput hU ?_
      let encQV := encPair encQ encNat
      have hq : ComputableInPolyTime (fun z : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
          z.1) encQV encQ := ComputableInPolyTime.fst _ _
      have hv : ComputableInPolyTime (fun z : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
          z.2) encQV encNat := ComputableInPolyTime.snd _ _
      have hnotMem : ComputableInPolyTime
          (fun z : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
            !(z.1.2.any (· == z.2))) encQV encBool := by
        refine poly_bool_not (ComputableInPolyTime.anyWithInput (hR.comp hq) ?_)
        exact poly_binary_beq (ComputableInPolyTime.snd encQV encNat)
          (hv.comp (ComputableInPolyTime.fst encQV encNat))
      have hadjAny : ComputableInPolyTime
          (fun z : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
            z.1.2.any fun u => isAdjB z.1.1.1 u z.2) encQV encBool := by
        refine ComputableInPolyTime.anyWithInput (hR.comp hq) ?_
        have hz := ComputableInPolyTime.fst encQV encNat
        have hu := ComputableInPolyTime.snd encQV encNat
        exact computableInPolyTime_isAdjB.comp
          ((((hG.comp hq).comp hz).prod hu).prod (hv.comp hz))
      exact poly_bool_and hnotMem hadjAny
    have hcons : ComputableInPolyTime
        (fun z : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => z.2 :: z.1.2)
        (encPair encQ encNat) encSt :=
      (ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.snd encQ encNat).prod
          (hR.comp (ComputableInPolyTime.fst encQ encNat)))
    refine (ComputableInPolyTime.optionElimWithInput
      (body := fun (q : (Cslib.Complexity.Graph × List ℕ) × List ℕ) (v : ℕ) => v :: q.2)
      hfind hR hcons).of_enc_eq fun q => ?_
    dsimp only [step]
    cases q.1.2.find? (fun v => !(q.2.any (· == v)) && q.2.any fun u => isAdjB q.1.1 u v) <;> rfl
  have hinv : ∀ (G : Cslib.Complexity.Graph) (U : List ℕ) (i : ℕ),
      ((step (G, U))^[i] (U.take 1)).length ≤ i + 1 ∧
      ∀ x ∈ (step (G, U))^[i] (U.take 1), x ∈ U := by
    intro G U i
    induction i with
    | zero =>
      refine ⟨by cases U <;> simp, fun x hx => List.mem_of_mem_take hx⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      set R := (step (G, U))^[i] (U.take 1)
      dsimp only [step]
      cases h : U.find? fun v => !(R.any (· == v)) && R.any fun u => isAdjB G u v with
      | none => exact ⟨by dsimp only; omega, ih.2⟩
      | some v =>
        refine ⟨by dsimp only; simp; omega, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxR
        · exact List.mem_of_find?_eq_some h
        · exact ih.2 x hxR
  let bound : (Cslib.Complexity.Graph × List ℕ) × ℕ → ℕ :=
    fun p => (p.2 + 1) * (2 * (encList encNat p.1.2).length + 4) + 2
  have hbound : PolyBounded (fun p => (encIn p).length) bound := by
    refine PolyBounded.of_forall_le 6 2 fun p => ?_
    have hr : p.2 ≤ (encIn p).length := by
      have h1 := snd_length_le_encPair (encPair encGraph (encList encNat)) encUnary p
      rwa [length_encUnary_eq] at h1
    have hUlen : (encList encNat p.1.2).length ≤ (encIn p).length :=
      (snd_length_le_encPair encGraph (encList encNat) p.1).trans
        (fst_length_le_encPair (encPair encGraph (encList encNat)) encUnary p)
    dsimp only [bound]
    nlinarith
  have hloop := ComputableInPolyTime.iterateWith (encPar := encP) (encState := encSt)
    hpar hcount hinit hstep hbound (fun p i hi => by
      obtain ⟨hlen, hsub⟩ := hinv p.1.1 p.1.2 i
      have h1 := length_encList_le_mul encNat ((step p.1)^[i] (p.1.2.take 1))
        (encList encNat p.1.2).length (fun x hx => mem_encList_length_le encNat (hsub x hx))
      dsimp only [bound]
      nlinarith)
  exact hloop.of_enc_eq fun p => congrArg encSt (growConnected_eq_iterate p.1.1 p.1.2 p.2)

/-- Polynomial-time `bfsStep`. -/
public theorem computableInPolyTime_bfsStep :
    ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × (List (ℕ × ℕ) × List ℕ) =>
        bfsStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat)
        (encPair (encList (encPair encNat encNat)) (encList encNat)))
      (encPair (encList (encPair encNat encNat)) (encList encNat)) := by
  let encP := encPair (encPair encGraph (encList encNat)) encNat
  let encSeen := encList (encPair encNat encNat)
  let encFront := encList encNat
  let encSt := encPair encSeen encFront
  let encQ := encPair encP encSt
  have hP := ComputableInPolyTime.fst encP encSt
  have hSt := ComputableInPolyTime.snd encP encSt
  have hGS := (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat).comp hP
  have hG := (ComputableInPolyTime.fst encGraph (encList encNat)).comp hGS
  have hS := (ComputableInPolyTime.snd encGraph (encList encNat)).comp hGS
  have hr := (ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat).comp hP
  have hseen := (ComputableInPolyTime.fst encSeen encFront).comp hSt
  have hfront := (ComputableInPolyTime.snd encSeen encFront).comp hSt
  have hnextV : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × (List (ℕ × ℕ) × List ℕ) =>
        q.1.1.2.filter fun v =>
          !(q.2.1.any fun p => p.1 == v) && q.2.2.any fun u => isAdjB q.1.1.1 u v)
      encQ encFront := by
    refine ComputableInPolyTime.filterWithInput hS ?_
    let encQV := encPair encQ encNat
    have hq := ComputableInPolyTime.fst encQ encNat
    have hv := ComputableInPolyTime.snd encQ encNat
    have hnotSeen : ComputableInPolyTime
        (fun z : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × (List (ℕ × ℕ) × List ℕ)) × ℕ =>
          !(z.1.2.1.any fun p => p.1 == z.2)) encQV encBool := by
      refine poly_bool_not (ComputableInPolyTime.anyWithInput (hseen.comp hq) ?_)
      exact poly_binary_beq
        ((ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.snd encQV (encPair encNat encNat)))
        (hv.comp (ComputableInPolyTime.fst encQV (encPair encNat encNat)))
    have hadjF : ComputableInPolyTime
        (fun z : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × (List (ℕ × ℕ) × List ℕ)) × ℕ =>
          z.1.2.2.any fun u => isAdjB z.1.1.1.1 u z.2) encQV encBool := by
      refine ComputableInPolyTime.anyWithInput (hfront.comp hq) ?_
      have hz := ComputableInPolyTime.fst encQV encNat
      have hu := ComputableInPolyTime.snd encQV encNat
      exact computableInPolyTime_isAdjB.comp
        ((((hG.comp hq).comp hz).prod hu).prod (hv.comp hz))
    exact poly_bool_and hnotSeen hadjF
  have hnextP : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × (List (ℕ × ℕ) × List ℕ) =>
        (q.1.1.2.filter fun v =>
          !(q.2.1.any fun p => p.1 == v) && q.2.2.any fun u => isAdjB q.1.1.1 u v).map fun v =>
            (v, (q.2.2.find? fun u => isAdjB q.1.1.1 u v).getD q.1.2))
      encQ encSeen := by
    refine ComputableInPolyTime.mapWithInput hnextV ?_
    let encQV := encPair encQ encNat
    have hq := ComputableInPolyTime.fst encQ encNat
    have hv := ComputableInPolyTime.snd encQ encNat
    have hfind : ComputableInPolyTime
        (fun z : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × (List (ℕ × ℕ) × List ℕ)) × ℕ =>
          z.1.2.2.find? fun u => isAdjB z.1.1.1.1 u z.2) encQV (encOption encNat) := by
      refine ComputableInPolyTime.findWithInput (hfront.comp hq) ?_
      have hz := ComputableInPolyTime.fst encQV encNat
      have hu := ComputableInPolyTime.snd encQV encNat
      exact computableInPolyTime_isAdjB.comp
        ((((hG.comp hq).comp hz).prod hu).prod (hv.comp hz))
    exact hv.prod (ComputableInPolyTime.optionGetDWithInput hfind (hr.comp hq))
  exact ((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (hseen.prod hnextP)).prod hnextV

private lemma bfsLayers_step_inv (G : Cslib.Complexity.Graph) (S : List ℕ) (i : ℕ) :
    let r := S.headD 0
    ((bfsStep G S r)^[i] ([(r, r)], [r])).1.length ≤ 1 + i * S.length ∧
    ((bfsStep G S r)^[i] ([(r, r)], [r])).2.length ≤ S.length + 1 ∧
    (∀ q ∈ ((bfsStep G S r)^[i] ([(r, r)], [r])).1, (q.1 ∈ S ∨ q.1 = r) ∧ (q.2 ∈ S ∨ q.2 = r)) ∧
    (∀ v ∈ ((bfsStep G S r)^[i] ([(r, r)], [r])).2, v ∈ S ∨ v = r) := by
  dsimp only
  set r := S.headD 0
  induction i with
  | zero =>
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro q hq; rw [List.mem_singleton.mp hq]; exact ⟨Or.inr rfl, Or.inr rfl⟩
    · intro v hv; exact Or.inr (List.mem_singleton.mp hv)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set st := (bfsStep G S r)^[i] ([(r, r)], [r])
    obtain ⟨h1, h2, h3, h4⟩ := ih
    dsimp only [bfsStep_eq]
    set nv := S.filter fun v =>
      !(st.1.any fun p => p.1 == v) && st.2.any fun u => isAdjB G u v
    have hnv_le : nv.length ≤ S.length := List.length_filter_le _ _
    have hnv_sub : ∀ v ∈ nv, v ∈ S := fun v hv => (List.mem_filter.mp hv).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_map]
      calc st.1.length + nv.length ≤ (1 + i * S.length) + S.length := Nat.add_le_add h1 hnv_le
        _ = 1 + (i + 1) * S.length := by ring
    · omega
    · intro q hq
      rcases List.mem_append.mp hq with hq1 | hq2
      · exact h3 q hq1
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq2
        refine ⟨Or.inl (hnv_sub v hv), ?_⟩
        cases hf : st.2.find? fun u => isAdjB G u v with
        | none => exact Or.inr rfl
        | some u => exact h4 u (List.mem_of_find?_eq_some hf)
    · intro v hv; exact Or.inl (hnv_sub v hv)

/-- Polynomial-time `bfsLayers G S L` (with `L` unary). -/
public theorem computableInPolyTime_bfsLayers :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => bfsLayers p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encUnary)
      (encPair (encList (encPair encNat encNat)) (encList encNat)) := by
  let encIn := encPair (encPair encGraph (encList encNat)) encUnary
  let encGS := encPair encGraph (encList encNat)
  let encP := encPair encGS encNat
  let encSeen := encList (encPair encNat encNat)
  let encFront := encList encNat
  let encSt := encPair encSeen encFront
  have hGS := ComputableInPolyTime.fst encGS encUnary
  have hL := ComputableInPolyTime.snd encGS encUnary
  have hS := (ComputableInPolyTime.snd encGraph (encList encNat)).comp hGS
  have hr := ComputableInPolyTime.listHeadDWithInput hS
    (ComputableInPolyTime.const (encOut := encNat) 0)
  have hpar : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => (p.1, p.1.2.headD 0)) encIn encP :=
    hGS.prod hr
  have hinit : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
        ([(p.1.2.headD 0, p.1.2.headD 0)], [p.1.2.headD 0])) encIn encSt :=
    ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
      ((hr.prod hr).prod (ComputableInPolyTime.const (encOut := encSeen) []))).prod
      ((ComputableInPolyTime.cons encNat).comp
        (hr.prod (ComputableInPolyTime.const (encOut := encFront) [])))
  let bound : (Cslib.Complexity.Graph × List ℕ) × ℕ → ℕ :=
    fun p =>
      let M := (encList encNat p.1.2).length + 2
      2 * ((1 + p.2 * p.1.2.length) * (2 * (2 * M + 1 + M) + 4) + 2) + 1 +
        ((p.1.2.length + 1) * (2 * M + 4) + 2)
  have hbound : PolyBounded (fun p => (encIn p).length) bound := by
    refine PolyBounded.of_forall_le 100 3 fun p => ?_
    set N := (encIn p).length
    have hLlen : p.2 ≤ N := by
      have h1 := snd_length_le_encPair encGS encUnary p
      rwa [length_encUnary_eq] at h1
    have hSenc : (encList encNat p.1.2).length ≤ N :=
      (snd_length_le_encPair encGraph (encList encNat) p.1).trans
        (fst_length_le_encPair encGS encUnary p)
    have hSlen : p.1.2.length ≤ N := (length_encList_ge_length encNat p.1.2).trans hSenc
    have hmul : p.2 * p.1.2.length ≤ N * N := Nat.mul_le_mul hLlen hSlen
    have h1 : 1 + p.2 * p.1.2.length ≤ (N + 1) * (N + 1) := by nlinarith
    have h2 : 2 * (2 * ((encList encNat p.1.2).length + 2) + 1 +
        ((encList encNat p.1.2).length + 2)) + 4 ≤ 20 * (N + 1) := by omega
    have h3 : (1 + p.2 * p.1.2.length) * (2 * (2 * ((encList encNat p.1.2).length + 2) + 1 +
        ((encList encNat p.1.2).length + 2)) + 4) ≤ ((N + 1) * (N + 1)) * (20 * (N + 1)) :=
      Nat.mul_le_mul h1 h2
    have h4 : (p.1.2.length + 1) * (2 * ((encList encNat p.1.2).length + 2) + 4) ≤
        (N + 1) * (10 * (N + 1)) := Nat.mul_le_mul (by omega) (by omega)
    have h5 : (N + 1) * (N + 1) ≤ (N + 1) ^ 3 := by
      calc (N + 1) * (N + 1) = (N + 1) ^ 2 * 1 := by ring
        _ ≤ (N + 1) ^ 2 * (N + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (N + 1) ^ 3 := by ring
    dsimp only [bound]
    calc 2 * ((1 + p.2 * p.1.2.length) * (2 * (2 * ((encList encNat p.1.2).length + 2) + 1 +
            ((encList encNat p.1.2).length + 2)) + 4) + 2) + 1 +
            ((p.1.2.length + 1) * (2 * ((encList encNat p.1.2).length + 2) + 4) + 2)
        ≤ 2 * (((N + 1) * (N + 1)) * (20 * (N + 1)) + 2) + 1 + ((N + 1) * (10 * (N + 1)) + 2) := by
          omega
      _ = 40 * (N + 1) ^ 3 + 10 * ((N + 1) * (N + 1)) + 7 := by ring
      _ ≤ 40 * (N + 1) ^ 3 + 10 * (N + 1) ^ 3 + 7 * (N + 1) ^ 3 := by
          have : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos N)
          nlinarith
      _ ≤ 100 * (N + 1) ^ 3 := by omega
  have hloop := ComputableInPolyTime.iterateWith (encPar := encP) (encState := encSt)
    (step := fun par st => bfsStep par.1.1 par.1.2 par.2 st)
    hpar hL hinit computableInPolyTime_bfsStep hbound (fun p i hi => by
      obtain ⟨h1, h2, h3, h4⟩ := bfsLayers_step_inv p.1.1 p.1.2 i
      set r := p.1.2.headD 0
      set st := (bfsStep p.1.1 p.1.2 r)^[i] ([(r, r)], [r])
      have hr_len : (encNat r).length ≤ (encList encNat p.1.2).length + 2 := by
        cases hS : p.1.2 with
        | nil => simp [r, hS]
        | cons x xs =>
          have : r = x := by simp [r, hS]
          rw [this]
          have := mem_encList_length_le encNat (l := x :: xs) List.mem_cons_self
          omega
      have hv_len : ∀ v, (v ∈ p.1.2 ∨ v = r) →
          (encNat v).length ≤ (encList encNat p.1.2).length + 2 := by
        intro v hv
        rcases hv with hvS | rfl
        · exact (mem_encList_length_le encNat hvS).trans (by omega)
        · exact hr_len
      have hs1 : (encSeen st.1).length ≤
          (1 + p.2 * p.1.2.length) * (2 * (2 * ((encList encNat p.1.2).length + 2) + 1 +
            ((encList encNat p.1.2).length + 2)) + 4) + 2 := by
        have hlen_le : st.1.length ≤ 1 + p.2 * p.1.2.length :=
          h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) 1)
        have hq := length_encList_le_mul (encPair encNat encNat) st.1
          (2 * ((encList encNat p.1.2).length + 2) + 1 + ((encList encNat p.1.2).length + 2))
          (fun q hq => by
            simp only [length_encPair]
            have hq1 := hv_len q.1 (h3 q hq).1
            have hq2 := hv_len q.2 (h3 q hq).2
            omega)
        change (encList (encPair encNat encNat) st.1).length ≤ _
        nlinarith
      have hs2 : (encFront st.2).length ≤
          (p.1.2.length + 1) * (2 * ((encList encNat p.1.2).length + 2) + 4) + 2 := by
        have hq := length_encList_le_mul encNat st.2 ((encList encNat p.1.2).length + 2)
          (fun v hv => hv_len v (h4 v hv))
        change (encList encNat st.2).length ≤ _
        nlinarith
      change (encPair encSeen encFront st).length ≤ bound p
      rw [length_encPair]
      dsimp only [bound]
      omega)
  exact hloop.of_enc_eq fun p => rfl

/-- Polynomial-time `bfsParent`. -/
public theorem computableInPolyTime_bfsParent :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => bfsParent p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  let encSeen := encList (encPair encNat encNat)
  let encIn := encPair encSeen encNat
  have hseen := ComputableInPolyTime.fst encSeen encNat
  have hv := ComputableInPolyTime.snd encSeen encNat
  have hfind : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.1.find? fun q => q.1 == p.2)
      encIn (encOption (encPair encNat encNat)) := by
    refine ComputableInPolyTime.findWithInput hseen ?_
    exact poly_binary_beq
      ((ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd encIn (encPair encNat encNat)))
      (hv.comp (ComputableInPolyTime.fst encIn (encPair encNat encNat)))
  have hbody : ComputableInPolyTime
      (fun z : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => z.2.2)
      (encPair encIn (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.snd encIn (encPair encNat encNat))
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : List (ℕ × ℕ) × ℕ) (q : ℕ × ℕ) => q.2)
    hfind hv hbody).of_enc_eq fun p => ?_
  dsimp only [bfsParent_eq]
  cases p.1.find? (fun q => q.1 == p.2) <;> rfl

private lemma bfsPath_head (seen : List (ℕ × ℕ)) (s v : ℕ) :
    ∃ tail, bfsPath seen s v = v :: tail := by
  cases s with
  | zero => exact ⟨[], rfl⟩
  | succ s =>
    dsimp only [bfsPath_zero, bfsPath_succ]
    split_ifs
    · exact ⟨[], rfl⟩
    · exact ⟨bfsPath seen s (bfsParent seen v), rfl⟩

private lemma bfsPath_iter_eq (seen : List (ℕ × ℕ)) :
    ∀ s cur acc, ((fun st : ℕ × List ℕ =>
        let p := bfsParent seen st.1
        if p == st.1 then st else (p, p :: st.2))^[s] (cur, acc)).2.reverse =
      acc.reverse ++ (bfsPath seen s cur).tail := by
  intro s
  induction s with
  | zero => intro cur acc; simp [bfsPath_zero]
  | succ s ih =>
    intro cur acc
    rw [Function.iterate_succ_apply]
    dsimp only [bfsPath_zero, bfsPath_succ]
    set p := bfsParent seen cur
    by_cases hp : (p == cur) = true
    · have hfix : ∀ t, (fun st : ℕ × List ℕ =>
          let p := bfsParent seen st.1
          if p == st.1 then st else (p, p :: st.2))^[t] (cur, acc) = (cur, acc) := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply', iht]; simp [p, hp]
      simp only [p, hp, ↓reduceIte]
      rw [hfix s]
      simp
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
      rw [ih p (p :: acc), List.reverse_cons, List.append_assoc]
      obtain ⟨tail, htail⟩ := bfsPath_head seen s p
      rw [htail]
      simp

/-- Polynomial-time `bfsPath seen steps v` (with `steps` unary). -/
public theorem computableInPolyTime_bfsPath :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => bfsPath p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) encUnary) encNat) (encList encNat) := by
  let encSeen := encList (encPair encNat encNat)
  let encIn := encPair (encPair encSeen encUnary) encNat
  let encSt := encPair encNat (encList encNat)
  let step : List (ℕ × ℕ) → ℕ × List ℕ → ℕ × List ℕ := fun seen st =>
    let p := bfsParent seen st.1
    if p == st.1 then st else (p, p :: st.2)
  have hpar : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => p.1.1) encIn encSeen :=
    (ComputableInPolyTime.fst encSeen encUnary).comp (ComputableInPolyTime.fst _ _)
  have hcount : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd encSeen encUnary).comp (ComputableInPolyTime.fst _ _)
  have hv : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => p.2) encIn encNat :=
    ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => (p.2, [p.2]))
      encIn encSt :=
    hv.prod ((ComputableInPolyTime.cons encNat).comp
      (hv.prod (ComputableInPolyTime.const (encOut := encList encNat) [])))
  have hstep : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × (ℕ × List ℕ) => step q.1 q.2)
      (encPair encSeen encSt) encSt := by
    have hseen := ComputableInPolyTime.fst encSeen encSt
    have hst := ComputableInPolyTime.snd encSeen encSt
    have hcur := (ComputableInPolyTime.fst encNat (encList encNat)).comp hst
    have hacc := (ComputableInPolyTime.snd encNat (encList encNat)).comp hst
    have hp := computableInPolyTime_bfsParent.comp (hseen.prod hcur)
    exact (ComputableInPolyTime.ite' (poly_binary_beq hp hcur) hst
      (hp.prod ((ComputableInPolyTime.cons encNat).comp (hp.prod hacc)))).of_enc_eq fun q => rfl
  have hinv : ∀ (seen : List (ℕ × ℕ)) (v i : ℕ), ((step seen)^[i] (v, [v])).2.length ≤ i + 1 ∧
      (((step seen)^[i] (v, [v])).1 = v ∨ ∃ q ∈ seen, q.2 = ((step seen)^[i] (v, [v])).1) ∧
      (∀ x ∈ ((step seen)^[i] (v, [v])).2, x = v ∨ ∃ q ∈ seen, q.2 = x) := by
    intro seen v i
    induction i with
    | zero =>
      refine ⟨by simp, Or.inl rfl, fun x hx => Or.inl (List.mem_singleton.mp hx)⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      set st := (step seen)^[i] (v, [v])
      obtain ⟨h1, h2, h3⟩ := ih
      dsimp only [step]
      split_ifs with heq
      · exact ⟨by omega, h2, h3⟩
      · have hp_mem : bfsParent seen st.1 = v ∨ ∃ q ∈ seen, q.2 = bfsParent seen st.1 := by
          dsimp only [bfsParent_eq]
          cases hf : seen.find? fun q => q.1 == st.1 with
          | none => exact h2
          | some q => exact Or.inr ⟨q, List.mem_of_find?_eq_some hf, rfl⟩
        refine ⟨by simp; omega, hp_mem, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hp_mem
        · exact h3 x hx'
  let bound : (List (ℕ × ℕ) × ℕ) × ℕ → ℕ := fun p =>
    let M := (encSeen p.1.1).length + (encNat p.2).length
    2 * M + 1 + ((p.1.2 + 1) * (2 * M + 4) + 2)
  have hbound : PolyBounded (fun p => (encIn p).length) bound := by
    refine PolyBounded.of_forall_le 20 2 fun p => ?_
    have h1 : (encSeen p.1.1).length ≤ (encIn p).length :=
      (fst_length_le_encPair encSeen encUnary p.1).trans
        (fst_length_le_encPair (encPair encSeen encUnary) encNat p)
    have h2 : p.1.2 ≤ (encIn p).length := by
      have h2' := (snd_length_le_encPair encSeen encUnary p.1).trans
        (fst_length_le_encPair (encPair encSeen encUnary) encNat p)
      rwa [length_encUnary_eq] at h2'
    have h3 : (encNat p.2).length ≤ (encIn p).length :=
      snd_length_le_encPair (encPair encSeen encUnary) encNat p
    dsimp only [bound]
    nlinarith
  have hloop := ComputableInPolyTime.iterateWith (encPar := encSeen) (encState := encSt)
    hpar hcount hinit hstep hbound (fun p i hi => by
      obtain ⟨h1, h2, h3⟩ := hinv p.1.1 p.2 i
      set st := (step p.1.1)^[i] (p.2, [p.2])
      have hx_le : ∀ x, (x = p.2 ∨ ∃ q ∈ p.1.1, q.2 = x) →
          (encNat x).length ≤ (encSeen p.1.1).length + (encNat p.2).length := by
        intro x hx
        rcases hx with rfl | ⟨q, hq, rfl⟩
        · omega
        · have hq1 := snd_length_le_encPair encNat encNat q
          have hq2 : (encPair encNat encNat q).length ≤ (encSeen p.1.1).length :=
            mem_encList_length_le (encPair encNat encNat) hq
          omega
      change (encPair encNat (encList encNat) st).length ≤ bound p
      rw [length_encPair]
      have hcur_le := hx_le st.1 h2
      have hlist_le := length_encList_le_mul encNat st.2
        ((encSeen p.1.1).length + (encNat p.2).length) (fun x hx => hx_le x (h3 x hx))
      dsimp only [bound]
      nlinarith)
  have hrev := (ComputableInPolyTime.listReverse encNat).comp
    ((ComputableInPolyTime.snd encNat (encList encNat)).comp hloop)
  exact hrev.of_enc_eq fun p => congrArg (encList encNat) (by
    dsimp only [Function.comp_apply]
    rw [bfsPath_iter_eq]
    obtain ⟨tail, htail⟩ := bfsPath_head p.1.1 p.1.2 p.2
    rw [htail]
    simp)

/-- Polynomial-time `connectToRoot seen L W` (with `L` unary). -/
public theorem computableInPolyTime_connectToRoot :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × ℕ) × List ℕ => connectToRoot p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) encUnary) (encList encNat))
      (encList encNat) := by
  let encSeen := encList (encPair encNat encNat)
  let encSL := encPair encSeen encUnary
  let encIn := encPair encSL (encList encNat)
  have hbody : ComputableInPolyTime
      (fun q : ((List (ℕ × ℕ) × ℕ) × List ℕ) × ℕ => bfsPath q.1.1.1 q.1.1.2 q.2)
      (encPair encIn encNat) (encList encNat) :=
    computableInPolyTime_bfsPath.comp
      (((ComputableInPolyTime.fst encSL (encList encNat)).comp
        (ComputableInPolyTime.fst encIn encNat)).prod
        (ComputableInPolyTime.snd encIn encNat))
  have hflat : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × ℕ) × List ℕ => p.2.flatMap fun w => bfsPath p.1.1 p.1.2 w)
      encIn (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput
      (f := fun (p : (List (ℕ × ℕ) × ℕ) × List ℕ) (w : ℕ) => bfsPath p.1.1 p.1.2 w)
      (ComputableInPolyTime.snd encSL (encList encNat)) hbody
  exact computableInPolyTime_dedup_nat.comp hflat

private def mergeFatStep (_ : Unit) (acc T : FatElimData) : FatElimData :=
  let off := acc.length + 1
  acc ++ (List.range T.length).map fun i =>
    let e := T.getD i (0, [])
    (if i == 0 then 0 else off + e.1, e.2)

private lemma mergeFatStep_inv (L : List FatElimData) :
    let acc := L.foldl (mergeFatStep ()) []
    acc.length = (L.map List.length).sum ∧
    ∀ e ∈ acc, (encNat e.1).length ≤
        (encNat (acc.length + 1)).length + (encList encFatElimData L).length + 2 ∧
      (encList encNat e.2).length ≤ (encList encFatElimData L).length := by
  dsimp only
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L T ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    set acc := L.foldl (mergeFatStep ()) []
    obtain ⟨hlen, hent⟩ := ih
    have hLenc : (encList encFatElimData L).length ≤ (encList encFatElimData (L ++ [T])).length :=
      encList_sublist_length_le encFatElimData (List.sublist_append_left L [T])
    have hTenc : (encFatElimData T).length ≤ (encList encFatElimData (L ++ [T])).length :=
      mem_encList_length_le encFatElimData (by simp)
    have hnew_len : (mergeFatStep () acc T).length = acc.length + T.length := by
      simp [mergeFatStep]
    have hlen_le : acc.length + 1 ≤ (mergeFatStep () acc T).length + 1 := by
      rw [hnew_len]; omega
    have hnat_mono := length_encNat_le_of_le hlen_le
    refine ⟨by rw [hnew_len, hlen], fun e he => ?_⟩
    dsimp only [mergeFatStep] at he
    rcases List.mem_append.mp he with he1 | he2
    · obtain ⟨ha1, ha2⟩ := hent e he1
      exact ⟨by omega, ha2.trans hLenc⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he2
      have hi' : i < T.length := List.mem_range.mp hi
      have hmem_e : T.getD i (0, []) ∈ T := by
        rw [list_getD_eq _ _ hi']; exact List.getElem_mem hi'
      have he_enc : (encPair encNat (encList encNat) (T.getD i (0, []))).length ≤
          (encFatElimData T).length :=
        mem_encList_length_le (encPair encNat (encList encNat)) hmem_e
      have he1_len : (encNat (T.getD i (0, [])).1).length ≤ (encFatElimData T).length :=
        (fst_length_le_encPair encNat (encList encNat) _).trans he_enc
      have he2_len : (encList encNat (T.getD i (0, [])).2).length ≤ (encFatElimData T).length :=
        (snd_length_le_encPair encNat (encList encNat) _).trans he_enc
      refine ⟨?_, he2_len.trans hTenc⟩
      dsimp only
      split_ifs with hi0
      · simp
      · have hadd_le : (encNat (acc.length + 1 + (T.getD i (0, [])).1)).length ≤
            (encNat (acc.length + 1)).length + (encNat (T.getD i (0, [])).1).length + 2 := by
          rw [length_encNat_eq_size, length_encNat_eq_size, length_encNat_eq_size]
          have h1 : acc.length + 1 < 2 ^ (acc.length + 1).size := Nat.lt_size_self _
          have h2 : (T.getD i (0, [])).1 < 2 ^ (T.getD i (0, [])).1.size := Nat.lt_size_self _
          have hsum : acc.length + 1 + (T.getD i (0, [])).1 <
              2 ^ ((acc.length + 1).size + (T.getD i (0, [])).1.size + 1) := by
            have ha : 2 ^ (acc.length + 1).size ≤
                2 ^ ((acc.length + 1).size + (T.getD i (0, [])).1.size) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hb : 2 ^ (T.getD i (0, [])).1.size ≤
                2 ^ ((acc.length + 1).size + (T.getD i (0, [])).1.size) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            rw [pow_succ]
            omega
          have := (Nat.size_le).mpr hsum
          omega
        omega

private lemma sum_length_le_encList_fat (L : List FatElimData) :
    (L.map List.length).sum ≤ (encList encFatElimData L).length := by
  induction L with
  | nil => simp [encList_nil]
  | cons T rest ih =>
    simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame]
    have h1 : T.length ≤ (encFatElimData T).length :=
      length_encList_ge_length (encPair encNat (encList encNat)) T
    omega

/-- Polynomial-time `mergeFat U children`. -/
public theorem computableInPolyTime_mergeFat :
    ComputableInPolyTime (fun p : List ℕ × List FatElimData => mergeFat p.1 p.2)
      (encPair (encList encNat) (encList encFatElimData)) encFatElimData := by
  let encEntry := encPair encNat (encList encNat)
  let encIn := encPair (encList encNat) (encList encFatElimData)
  have hstep : ComputableInPolyTime
      (fun q : (Unit × FatElimData) × FatElimData => mergeFatStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnit encFatElimData) encFatElimData) encFatElimData := by
    let encQ := encPair (encPair encUnit encFatElimData) encFatElimData
    have hacc := (ComputableInPolyTime.snd encUnit encFatElimData).comp
      (ComputableInPolyTime.fst (encPair encUnit encFatElimData) encFatElimData)
    have hT := ComputableInPolyTime.snd (encPair encUnit encFatElimData) encFatElimData
    have hoff : ComputableInPolyTime
        (fun q : (Unit × FatElimData) × FatElimData => q.1.2.length + 1) encQ encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list encEntry).comp hacc))
        (ComputableInPolyTime.const (encOut := encNat) 1)
    have hrange := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encEntry).comp hT)
    have hmapBody : ComputableInPolyTime
        (fun z : ((Unit × FatElimData) × FatElimData) × ℕ =>
          let e := z.1.2.getD z.2 (0, [])
          (if z.2 == 0 then 0 else (z.1.1.2.length + 1) + e.1, e.2))
        (encPair encQ encUnary) encEntry := by
      have hq := ComputableInPolyTime.fst encQ encUnary
      have hi := ComputableInPolyTime.snd encQ encUnary
      have hi_bin := ComputableInPolyTime.unary_to_binary.comp hi
      have he := ComputableInPolyTime.listGetDWithInput (fallback := (0, [])) (hT.comp hq) hi
      have he1 := (ComputableInPolyTime.fst encNat (encList encNat)).comp he
      have he2 := (ComputableInPolyTime.snd encNat (encList encNat)).comp he
      have hidx := ComputableInPolyTime.ite'
        (poly_binary_beq hi_bin (ComputableInPolyTime.const (encOut := encNat) 0))
        (ComputableInPolyTime.const (encOut := encNat) 0)
        (ComputableInPolyTime.binary_add' (hoff.comp hq) he1)
      exact hidx.prod he2
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun (q : (Unit × FatElimData) × FatElimData) (i : ℕ) =>
        let e := q.2.getD i (0, [])
        (if i == 0 then 0 else (q.1.2.length + 1) + e.1, e.2))
      hrange hmapBody
    exact ((ComputableInPolyTime.listAppend encEntry).comp (hacc.prod hmap)).of_enc_eq fun _ => rfl
  let bound : List ℕ × List FatElimData → ℕ := fun p =>
    let N := (encList encFatElimData p.2).length
    N * (2 * (2 * (2 * N + 4) + 1 + N) + 4) + 2
  have hbound : PolyBounded (fun p => (encIn p).length) bound := by
    refine PolyBounded.of_forall_le 40 2 fun p => ?_
    have hN : (encList encFatElimData p.2).length ≤ (encIn p).length :=
      snd_length_le_encPair (encList encNat) (encList encFatElimData) p
    dsimp only [bound]
    nlinarith
  have hfold := ComputableInPolyTime.foldlWith (encP := encUnit) (encA := encFatElimData)
    (encB := encFatElimData) (encL := encList encFatElimData)
    (par := fun _ => ()) (list := Prod.snd) (init := fun _ => []) (step := mergeFatStep)
    (ComputableInPolyTime.const (encOut := encUnit) ())
    (ComputableInPolyTime.snd (encList encNat) (encList encFatElimData))
    (ComputableInPolyTime.const (encOut := encFatElimData) [])
    hstep hbound (fun p i _ => by
      set L := p.2.take i
      obtain ⟨hlen, hent⟩ := mergeFatStep_inv L
      have hLenc : (encList encFatElimData L).length ≤ (encList encFatElimData p.2).length :=
        encList_sublist_length_le encFatElimData (List.take_sublist i p.2)
      have hacc_le : (L.foldl (mergeFatStep ()) []).length ≤ (encList encFatElimData p.2).length :=
        hlen ▸ (sum_length_le_encList_fat L).trans hLenc
      have hnat_le : (encNat ((L.foldl (mergeFatStep ()) []).length + 1)).length ≤
          (encList encFatElimData p.2).length + 2 := by
        rw [length_encNat_eq_size]
        have hlt : (L.foldl (mergeFatStep ()) []).length + 1 <
            2 ^ ((encList encFatElimData p.2).length + 2) := by
          have := Nat.lt_two_pow_self (n := (encList encFatElimData p.2).length + 1)
          rw [pow_succ]; omega
        exact (Nat.size_le).mpr hlt
      have h1 : (encFatElimData (L.foldl (mergeFatStep ()) [])).length ≤
          (L.foldl (mergeFatStep ()) []).length *
            (2 * (2 * (2 * (encList encFatElimData p.2).length + 4) + 1 +
              (encList encFatElimData p.2).length) + 4) + 2 :=
        length_encList_le_mul encEntry (L.foldl (mergeFatStep ()) [])
          (2 * (2 * (encList encFatElimData p.2).length + 4) + 1 +
            (encList encFatElimData p.2).length)
          (fun e he => by
            obtain ⟨ha1, ha2⟩ := hent e he
            change (encPair encNat (encList encNat) e).length ≤ _
            rw [length_encPair]
            omega)
      dsimp only [bound]
      nlinarith)
  exact ((ComputableInPolyTime.cons encEntry).comp
    (((ComputableInPolyTime.const (encOut := encNat) 0).prod
      (ComputableInPolyTime.fst (encList encNat) (encList encFatElimData))).prod hfold)).of_enc_eq
    fun p => rfl

private def nearestNonemptyStep (T : FatElimData) (st : Option ℕ × ℕ) : Option ℕ × ℕ :=
  match st.1 with
  | some j => (some j, st.2)
  | none =>
    let bag := (T.getD st.2 (0, [])).2
    if !bag.isEmpty then (some st.2, st.2)
    else if st.2 == 0 then (none, 0)
    else (none, T.parentOf st.2)

private lemma nearestNonempty_iter (T : FatElimData) :
    ∀ fuel idx, ((nearestNonemptyStep T)^[fuel] (none, idx)).1 =
        FatElimData.toElimForestData.nearestNonempty T fuel idx := by
  intro fuel
  induction fuel with
  | zero => intro _; rfl
  | succ fuel ih =>
    intro idx
    rw [Function.iterate_succ_apply, FatElimData.toElimForestData.nearestNonempty_succ]
    dsimp only [nearestNonemptyStep]
    by_cases hne : (!(T.getD idx (0, [])).2.isEmpty) = true
    · simp only [hne, ↓reduceIte]
      have hfix : ∀ t j cur, ((nearestNonemptyStep T)^[t] (some j, cur)).1 = some j := by
        intro t
        induction t with
        | zero => intro _ _; rfl
        | succ t iht => intro j cur; rw [Function.iterate_succ_apply]; exact iht j cur
      exact hfix fuel idx idx
    · simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : (idx == 0) = true
      · simp only [h0, ↓reduceIte]
        have hidx0 : idx = 0 := beq_iff_eq.mp h0
        have hne0 : (!(T.getD 0 (0, [])).2.isEmpty) = false := by
          subst hidx0; exact Bool.eq_false_iff.mpr hne
        have hfix0 : ∀ t, ((nearestNonemptyStep T)^[t] (none, 0)).1 = none := by
          intro t
          induction t with
          | zero => rfl
          | succ t iht =>
            rw [Function.iterate_succ_apply]
            dsimp only [nearestNonemptyStep]
            simp only [hne0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
            exact iht
        exact hfix0 fuel
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        exact ih (T.parentOf idx)

private lemma nearestNonemptyStep_inv (T : FatElimData) (idx i : ℕ) :
    (encNat ((nearestNonemptyStep T)^[i] (none, idx)).2).length ≤
      (encFatElimData T).length + (encNat idx).length + 2 ∧
    ∀ j, ((nearestNonemptyStep T)^[i] (none, idx)).1 = some j →
      (encNat j).length ≤ (encFatElimData T).length + (encNat idx).length + 2 := by
  induction i with
  | zero =>
    refine ⟨by dsimp only [Function.iterate_zero, id_eq]; omega, fun _ h => nomatch h⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set st := (nearestNonemptyStep T)^[i] (none, idx)
    obtain ⟨hcur, hf⟩ := ih
    dsimp only [nearestNonemptyStep]
    cases hf1 : st.1 with
    | some j => exact ⟨hcur, fun j' hj => hf j' (by rw [hf1]; exact hj)⟩
    | none =>
      split_ifs
      · exact ⟨hcur, fun j' hj => by rcases Option.some.inj hj with rfl; exact hcur⟩
      · exact ⟨by simp, fun _ h => nomatch h⟩
      · refine ⟨?_, fun _ h => nomatch h⟩
        dsimp only [FatElimData.parentOf_unfold_eq]
        by_cases hlt : st.2 < T.length
        · rw [list_getD_eq _ _ hlt]
          have h1 := fst_length_le_encPair encNat (encList encNat) T[st.2]
          have h2 : (encPair encNat (encList encNat) T[st.2]).length ≤ (encFatElimData T).length :=
            mem_encList_length_le (encPair encNat (encList encNat)) (List.getElem_mem hlt)
          omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          simp

private theorem computableInPolyTime_fatGetD :
    ComputableInPolyTime (fun q : FatElimData × ℕ => q.1.getD q.2 (0, []))
      (encPair encFatElimData encNat) (encPair encNat (encList encNat)) := by
  let encEntry := encPair encNat (encList encNat)
  have hT := ComputableInPolyTime.fst encFatElimData encNat
  have hi := ComputableInPolyTime.snd encFatElimData encNat
  have hlen := (ComputableInPolyTime.length_list encEntry).comp hT
  have hlt := ComputableInPolyTime.binary_lt' hi
    (ComputableInPolyTime.unary_to_binary.comp hlen)
  have hi_u := ComputableInPolyTime.binary_min_unary' hlen hi
  have hres := ComputableInPolyTime.ite' hlt
    (ComputableInPolyTime.listGetDWithInput (fallback := (0, [])) hT hi_u)
    (ComputableInPolyTime.const (encOut := encEntry) (0, []))
  exact hres.of_enc_eq fun q => congrArg encEntry (by
    by_cases h : q.2 < q.1.length
    · simp only [Function.comp_apply, h, decide_true, ↓reduceIte, Nat.min_eq_right (le_of_lt h)]
    · simp only [Function.comp_apply, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)

private theorem computableInPolyTime_nearestNonempty :
    ComputableInPolyTime
      (fun q : FatElimData × ℕ =>
        FatElimData.toElimForestData.nearestNonempty q.1 q.1.length q.2)
      (encPair encFatElimData encNat) (encOption encNat) := by
  let encEntry := encPair encNat (encList encNat)
  let encQ := encPair encFatElimData encNat
  let encSt := encPair (encOption encNat) encNat
  have hpar := ComputableInPolyTime.fst encFatElimData encNat
  have hcount := (ComputableInPolyTime.length_list encEntry).comp hpar
  have hinit : ComputableInPolyTime (fun q : FatElimData × ℕ => ((none : Option ℕ), q.2))
      encQ encSt :=
    (ComputableInPolyTime.const (encOut := encOption encNat) none).prod
      (ComputableInPolyTime.snd encFatElimData encNat)
  have hstep : ComputableInPolyTime
      (fun z : FatElimData × (Option ℕ × ℕ) => nearestNonemptyStep z.1 z.2)
      (encPair encFatElimData encSt) encSt := by
    let encZ := encPair encFatElimData encSt
    have hT := ComputableInPolyTime.fst encFatElimData encSt
    have hst := ComputableInPolyTime.snd encFatElimData encSt
    have hf := (ComputableInPolyTime.fst (encOption encNat) encNat).comp hst
    have hcur := (ComputableInPolyTime.snd (encOption encNat) encNat).comp hst
    have hent := computableInPolyTime_fatGetD.comp (hT.prod hcur)
    have hbag := (ComputableInPolyTime.snd encNat (encList encNat)).comp hent
    have hpar_idx := (ComputableInPolyTime.fst encNat (encList encNat)).comp hent
    have hnoneBranch := ComputableInPolyTime.ite'
      (poly_bool_not ((ComputableInPolyTime.listIsEmpty' encNat).comp hbag))
      (((ComputableInPolyTime.optionSome encNat).comp hcur).prod hcur)
      (ComputableInPolyTime.ite'
        (poly_binary_beq hcur (ComputableInPolyTime.const (encOut := encNat) 0))
        (ComputableInPolyTime.const (encOut := encSt) (none, 0))
        ((ComputableInPolyTime.const (encOut := encOption encNat) none).prod hpar_idx))
    have hbody : ComputableInPolyTime
        (fun w : (FatElimData × (Option ℕ × ℕ)) × ℕ => (some w.2, w.1.2.2))
        (encPair encZ encNat) encSt :=
      ((ComputableInPolyTime.optionSome encNat).comp (ComputableInPolyTime.snd encZ encNat)).prod
        (hcur.comp (ComputableInPolyTime.fst encZ encNat))
    exact (ComputableInPolyTime.optionElimWithInput
      (body := fun (z : FatElimData × (Option ℕ × ℕ)) (j : ℕ) => (some j, z.2.2))
      hf hnoneBranch hbody).of_enc_eq fun z => by
      rcases z with ⟨T, o, cur⟩
      cases o <;> rfl
  let bound : FatElimData × ℕ → ℕ := fun q =>
    let M := (encFatElimData q.1).length + (encNat q.2).length + 2
    2 * (M + 1) + 1 + M
  have hbound : PolyBounded (fun q => (encQ q).length) bound := by
    refine PolyBounded.of_forall_le 12 1 fun q => ?_
    have h1 : (encFatElimData q.1).length ≤ (encQ q).length :=
      fst_length_le_encPair encFatElimData encNat q
    have h2 : (encNat q.2).length ≤ (encQ q).length :=
      snd_length_le_encPair encFatElimData encNat q
    dsimp only [bound]; simp only [pow_one]; omega
  have hloop := ComputableInPolyTime.iterateWith (encPar := encFatElimData) (encState := encSt)
    (step := nearestNonemptyStep)
    hpar hcount hinit hstep hbound (fun q i _ => by
      obtain ⟨hcur, hf⟩ := nearestNonemptyStep_inv q.1 q.2 i
      set st := (nearestNonemptyStep q.1)^[i] (none, q.2)
      have hf_len : (encOption encNat st.1).length ≤
          (encFatElimData q.1).length + (encNat q.2).length + 3 := by
        cases h : st.1 with
        | none => simp
        | some j =>
          have hjl := hf j h
          simp only [encOption_some, List.length_cons]
          omega
      change (encPair (encOption encNat) encNat st).length ≤ bound q
      rw [length_encPair]
      dsimp only [bound]
      omega)
  exact ((ComputableInPolyTime.fst (encOption encNat) encNat).comp hloop).of_enc_eq fun q =>
    congrArg (encOption encNat) (nearestNonempty_iter q.1 q.1.length q.2).symm

private theorem computableInPolyTime_listGetLast :
    ComputableInPolyTime (fun l : List ℕ => l.getLast?)
      (encList encNat) (encOption encNat) := by
  have hlen := ComputableInPolyTime.length_list encNat
  have hsub := ComputableInPolyTime.unary_sub' hlen
    (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hres := ComputableInPolyTime.ite'
    (ComputableInPolyTime.listIsEmpty' encNat)
    (ComputableInPolyTime.const (encOut := encOption encNat) none)
    ((ComputableInPolyTime.optionSome encNat).comp
      (ComputableInPolyTime.listGetDWithInput (fallback := 0) ComputableInPolyTime.id' hsub))
  exact hres.of_enc_eq fun l => congrArg (encOption encNat) (by
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
        List.length_cons, Nat.add_sub_cancel]
      rw [list_getD_eq (x :: xs) 0 (by simp), List.getLast?_eq_getElem?]
      simp)

private theorem computableInPolyTime_toElimForestParents :
    ComputableInPolyTime (fun T : FatElimData => (T.toElimForestData 0 0).parents)
      encFatElimData (encList (encPair encNat encNat)) := by
  let encEntry := encPair encNat (encList encNat)
  let encTI := encPair encFatElimData encUnary
  have hrangeT := ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list encEntry)
  have hT := ComputableInPolyTime.fst encFatElimData encUnary
  have hi := ComputableInPolyTime.snd encFatElimData encUnary
  have hi_bin := ComputableInPolyTime.unary_to_binary.comp hi
  have hent := ComputableInPolyTime.listGetDWithInput (fallback := (0, [])) hT hi
  have hbag := (ComputableInPolyTime.snd encNat (encList encNat)).comp hent
  have hpar_i := (ComputableInPolyTime.fst encNat (encList encNat)).comp hent
  have hancIdx : ComputableInPolyTime
      (fun z : FatElimData × ℕ =>
        if z.2 == 0 then none
        else FatElimData.toElimForestData.nearestNonempty z.1 z.1.length (z.1.parentOf z.2))
      encTI (encOption encNat) :=
    (ComputableInPolyTime.ite'
      (poly_binary_beq hi_bin (ComputableInPolyTime.const (encOut := encNat) 0))
      (ComputableInPolyTime.const (encOut := encOption encNat) none)
      (computableInPolyTime_nearestNonempty.comp (hT.prod hpar_i))).of_enc_eq fun z => by
        dsimp only [FatElimData.parentOf_unfold_eq]; rfl
  have hancRep : ComputableInPolyTime
      (fun z : FatElimData × ℕ =>
        (if z.2 == 0 then none
         else FatElimData.toElimForestData.nearestNonempty z.1 z.1.length
           (z.1.parentOf z.2)).bind fun j => (z.1.getD j (0, [])).2.getLast?)
      encTI (encOption encNat) := by
    have hbody : ComputableInPolyTime
        (fun w : (FatElimData × ℕ) × ℕ => (w.1.1.getD w.2 (0, [])).2.getLast?)
        (encPair encTI encNat) (encOption encNat) :=
      (computableInPolyTime_listGetLast.comp
        ((ComputableInPolyTime.snd encNat (encList encNat)).comp
          (computableInPolyTime_fatGetD.comp
            ((hT.comp (ComputableInPolyTime.fst encTI encNat)).prod
              (ComputableInPolyTime.snd encTI encNat))))).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.optionElimWithInput
      (body := fun (z : FatElimData × ℕ) (j : ℕ) => (z.1.getD j (0, [])).2.getLast?)
      hancIdx (ComputableInPolyTime.const (encOut := encOption encNat) none) hbody).of_enc_eq
      fun z => by
        cases (if z.2 == 0 then none
          else FatElimData.toElimForestData.nearestNonempty z.1 z.1.length (z.1.parentOf z.2)) <;>
        rfl
  have hrangeB := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encNat).comp hbag)
  have hinner : ComputableInPolyTime
      (fun w : (FatElimData × ℕ) × ℕ =>
        let bag := (w.1.1.getD w.1.2 (0, [])).2
        let ancIdx := if w.1.2 == 0 then none
          else FatElimData.toElimForestData.nearestNonempty w.1.1 w.1.1.length
            (w.1.1.parentOf w.1.2)
        let ancRep := ancIdx.bind fun j => (w.1.1.getD j (0, [])).2.getLast?
        let v := bag.getD w.2 0
        if w.2 == 0 then (v, ancRep.getD v) else (v, bag.getD (w.2 - 1) v))
      (encPair encTI encUnary) (encPair encNat encNat) := by
    have hz := ComputableInPolyTime.fst encTI encUnary
    have hpos := ComputableInPolyTime.snd encTI encUnary
    have hpos_bin := ComputableInPolyTime.unary_to_binary.comp hpos
    have hbag_z := hbag.comp hz
    have hv := ComputableInPolyTime.listGetDWithInput (fallback := 0) hbag_z hpos
    have hpos_sub := ComputableInPolyTime.unary_sub' hpos
      (ComputableInPolyTime.const (encOut := encUnary) 1)
    have hprev := ComputableInPolyTime.ite'
      (poly_binary_beq hpos_bin (ComputableInPolyTime.const (encOut := encNat) 0))
      (ComputableInPolyTime.optionGetDWithInput (hancRep.comp hz) hv)
      (ComputableInPolyTime.listGetDWithInput (fallback := 0) hbag_z hpos_sub)
    refine (hv.prod hprev).of_enc_eq fun w => congrArg (encPair encNat encNat) ?_
    by_cases h0 : (w.2 == 0) = true
    · simp [h0]
    · have hp : 0 < w.2 := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
      congr 1
      by_cases hlt : w.2 - 1 < (w.1.1.getD w.1.2 (0, [])).2.length
      · rw [list_getD_eq _ _ hlt, list_getD_eq _ _ hlt]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (z : FatElimData × ℕ) (pos : ℕ) =>
      let bag := (z.1.getD z.2 (0, [])).2
      let ancIdx := if z.2 == 0 then none
        else FatElimData.toElimForestData.nearestNonempty z.1 z.1.length (z.1.parentOf z.2)
      let ancRep := ancIdx.bind fun j => (z.1.getD j (0, [])).2.getLast?
      let v := bag.getD pos 0
      if pos == 0 then (v, ancRep.getD v) else (v, bag.getD (pos - 1) v))
    hrangeB hinner
  exact (ComputableInPolyTime.flatMapWithInput
    (f := fun (T : FatElimData) (i : ℕ) =>
      let bag := (T.getD i (0, [])).2
      let ancIdx := if i == 0 then none
        else FatElimData.toElimForestData.nearestNonempty T T.length (T.parentOf i)
      let ancRep := ancIdx.bind fun j => (T.getD j (0, [])).2.getLast?
      (List.range bag.length).map fun pos =>
        let v := bag.getD pos 0
        if pos == 0 then (v, ancRep.getD v) else (v, bag.getD (pos - 1) v))
    hrangeT hmap).of_enc_eq fun _ => rfl

/-- Polynomial-time conversion `FatElimData.toElimForestData`. -/
public theorem computableInPolyTime_toElimForestData :
    ComputableInPolyTime
      (fun p : (FatElimData × ℕ) × ℕ => p.1.1.toElimForestData p.1.2 p.2)
      (encPair (encPair encFatElimData encNat) encNat) encElimForestData := by
  have hT_in := (ComputableInPolyTime.fst encFatElimData encNat).comp
    (ComputableInPolyTime.fst (encPair encFatElimData encNat) encNat)
  have hd_in := (ComputableInPolyTime.snd encFatElimData encNat).comp
    (ComputableInPolyTime.fst (encPair encFatElimData encNat) encNat)
  have hk_in := ComputableInPolyTime.snd (encPair encFatElimData encNat) encNat
  have hparents := computableInPolyTime_toElimForestParents.comp hT_in
  have hdepth := ComputableInPolyTime.binary_mul.comp (hd_in.prod hk_in)
  exact (computableInPolyTime_elimForestMk hparents hdepth).of_enc_eq fun _ => rfl

end Papers.arxiv_2208_12543
