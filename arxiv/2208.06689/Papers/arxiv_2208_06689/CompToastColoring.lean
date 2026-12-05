module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06689.Defs
import Papers.arxiv_2208_06689.ToastColoring
import Papers.arxiv_2208_06689.CompToast

/-!
# Computable Toast Coloring for Full LCLs (`inHCOMP_of_isFull`)

This module proves that every full LCL on `Δ`-regular trees (`Δ ≥ 2`) belongs to `HCOMP`
(`[G+_trees]` Proposition 6.4): on any highly computable acyclic `Δ`-regular graph `G`, we
computably build finite piece descriptors from the computable `(2 * l)`-toast `G.compToastSet` and
evaluate the deterministic bottom-up solver `solvePiece` from `ToastColoring.lean`.
-/

public section

namespace Papers.arxiv_2208_06689

open Set SimpleGraph

/-! ### Computability of the Deterministic Toast Solver `solvePiece` -/

private lemma computable_nat_rec' {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → ℕ} {g : α → σ} {h : α → ℕ × σ → σ}
    (hf : Computable f) (hg : Computable g)
    (hh : Computable (fun q : α × ℕ × σ ↦ h q.1 q.2)) :
    Computable (fun a ↦ Nat.rec (motive := fun _ ↦ σ) (g a) (fun i s ↦ h a (i, s)) (f a)) :=
  Computable.nat_rec hf hg (show Computable₂ h from hh)

private lemma computable_option_casesOn' {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → Option β} {g : α → σ} {h : α → β → σ}
    (hf : Computable f) (hg : Computable g)
    (hh : Computable (fun q : α × β ↦ h q.1 q.2)) :
    Computable (fun a ↦ Option.casesOn (motive := fun _ ↦ σ) (f a) (g a) (h a)) :=
  Computable.option_casesOn hf hg (show Computable₂ h from hh)

private lemma computable_comp3 {α β₁ β₂ β₃ σ : Type*}
    [Primcodable α] [Primcodable β₁] [Primcodable β₂] [Primcodable β₃] [Primcodable σ]
    {f : β₁ → β₂ → β₃ → σ} {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃}
    (hf : Computable (fun q : β₁ × β₂ × β₃ ↦ f q.1 q.2.1 q.2.2))
    (hg₁ : Computable g₁) (hg₂ : Computable g₂) (hg₃ : Computable g₃) :
    Computable (fun a ↦ f (g₁ a) (g₂ a) (g₃ a)) :=
  hf.comp (Computable.pair hg₁ (Computable.pair hg₂ hg₃))

private lemma computable_nat_add : Computable₂ (· + · : ℕ → ℕ → ℕ) :=
  Primrec.nat_add.to_comp

private lemma computable_nat_mul : Computable₂ (· * · : ℕ → ℕ → ℕ) :=
  Primrec.nat_mul.to_comp

private lemma computable_getNat : Computable₂ getNat := by
  have heq : (fun q : List ℕ × ℕ ↦ getNat q.1 q.2) =
      fun q ↦ Option.casesOn (motive := fun _ ↦ ℕ) (q.1[q.2]?) 0 id := by
    funext q; exact getNat_def q.1 q.2
  rw [show Computable₂ getNat ↔ Computable (fun q : List ℕ × ℕ ↦ getNat q.1 q.2) from Iff.rfl, heq]
  exact computable_option_casesOn'
    (Computable.list_getElem?.comp Computable.fst Computable.snd)
    (Computable.const 0) Computable.snd

private lemma computable_getPort :
    Computable (fun q : List (List (Option (ℕ × ℕ))) × ℕ × ℕ ↦ getPort q.1 q.2.1 q.2.2) := by
  have heq : (fun q : List (List (Option (ℕ × ℕ))) × ℕ × ℕ ↦ getPort q.1 q.2.1 q.2.2) =
      fun q ↦ Option.casesOn (motive := fun _ ↦ Option (ℕ × ℕ)) (q.1[q.2.1]?) none fun row ↦
        Option.casesOn (motive := fun _ ↦ Option (ℕ × ℕ)) (row[q.2.2]?) none id := by
    funext q; exact getPort_def q.1 q.2.1 q.2.2
  exact heq ▸ computable_option_casesOn'
    (Computable.list_getElem?.comp Computable.fst (Computable.fst.comp Computable.snd))
    (Computable.const none)
    (computable_option_casesOn'
      (Computable.list_getElem?.comp Computable.snd
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))
      (Computable.const none) Computable.snd)

private lemma computable_allTuples (m : ℕ) : Computable (allTuples m) := by
  have hstep : Computable (fun q : ℕ × ℕ × List (List ℕ) ↦
      (List.range m).flatMap fun a ↦ q.2.2.map (a :: ·)) :=
    computable_list_flatMap (Computable.const (List.range m))
      (computable_list_map' (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (Computable.list_cons.comp (Computable.snd.comp Computable.fst) Computable.snd))
  have hrec := computable_nat_rec' (f := id) (g := fun _ ↦ ([[]] : List (List ℕ)))
    (h := fun _ p ↦ (List.range m).flatMap fun a ↦ p.2.map (a :: ·))
    Computable.id (Computable.const [[]]) hstep
  have heq : allTuples m = fun n ↦ Nat.rec (motive := fun _ ↦ List (List ℕ)) [[]]
      (fun _ prev ↦ (List.range m).flatMap fun a ↦ prev.map (a :: ·)) n := by
    funext n; induction n with
    | zero => exact allTuples_zero m
    | succ n ih => rw [allTuples_succ, ih]
  rwa [heq]

private lemma computable_vertsOk (Δ : ℕ) (vL : List (List ℕ)) :
    Computable₂ (vertsOk Δ vL) := by
  have heq : (fun q : ℕ × List ℕ ↦ vertsOk Δ vL q.1 q.2) = fun q ↦
      (List.range q.1).all fun i ↦ vL.any fun v ↦
        decide (v = (List.range Δ).map fun p ↦ getNat q.2 (i * Δ + p)) := by
    funext q; exact vertsOk_def Δ vL q.1 q.2
  rw [show Computable₂ (vertsOk Δ vL) ↔ Computable (fun q : ℕ × List ℕ ↦ vertsOk Δ vL q.1 q.2) from
    Iff.rfl, heq]
  refine computable_list_all (computable_list_range.comp Computable.fst) ?_
  refine computable_list_any (Computable.const vL) ?_
  have hrow : Computable (fun q : ((ℕ × List ℕ) × ℕ) × List ℕ ↦
      (List.range Δ).map fun p ↦ getNat q.1.1.2 (q.1.2 * Δ + p)) :=
    computable_list_map' (Computable.const (List.range Δ))
      (computable_getNat.comp
        (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        (computable_nat_add.comp
          (computable_nat_mul.comp
            (Computable.snd.comp (Computable.fst.comp Computable.fst)) (Computable.const Δ))
          Computable.snd))
  exact (computable_beq (α := List ℕ)).comp Computable.snd hrow

private def edgesOkInner (Δ : ℕ) (eL : List (ℕ × ℕ)) (vc : List ℕ × List ℕ)
    (ip vq : ℕ × ℕ) : Bool :=
  (List.range vc.1.length).all fun j ↦
    if getNat vc.1 j == vq.1 then
      eL.any fun e ↦
        (e.1 == getNat vc.2 (ip.1 * Δ + ip.2)) &&
        (e.2 == getNat vc.2 (j * Δ + vq.2))
    else true

private lemma computable_edgesOk_inner (Δ : ℕ) (eL : List (ℕ × ℕ)) :
    Computable (fun r : (List ℕ × List ℕ) × (ℕ × ℕ) × (ℕ × ℕ) ↦
      edgesOkInner Δ eL r.1 r.2.1 r.2.2) := by
  refine computable_list_all
    (computable_list_range.comp (Computable.list_length.comp (Computable.fst.comp Computable.fst)))
    ?_
  refine computable_ite
    (computable_nat_beq.comp
      (computable_getNat.comp
        (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))))
    ?_ (Computable.const true)
  refine computable_list_any (Computable.const eL) ?_
  have hcol : Computable (fun q : (((List ℕ × List ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ × ℕ ↦
      q.1.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hi : Computable (fun q : (((List ℕ × List ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ × ℕ ↦
      q.1.1.2.1.1) :=
    Computable.fst.comp
      (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
  have hp : Computable (fun q : (((List ℕ × List ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ × ℕ ↦
      q.1.1.2.1.2) :=
    Computable.snd.comp
      (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
  have hj : Computable (fun q : (((List ℕ × List ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ × ℕ ↦
      q.1.2) :=
    Computable.snd.comp Computable.fst
  have hq : Computable (fun q : (((List ℕ × List ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ × ℕ ↦
      q.1.1.2.2.2) :=
    Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
  exact computable_and
    (computable_nat_beq.comp (Computable.fst.comp Computable.snd)
      (computable_getNat.comp hcol
        (computable_nat_add.comp (computable_nat_mul.comp hi (Computable.const Δ)) hp)))
    (computable_nat_beq.comp (Computable.snd.comp Computable.snd)
      (computable_getNat.comp hcol
        (computable_nat_add.comp (computable_nat_mul.comp hj (Computable.const Δ)) hq)))

private lemma computable_edgesOk (Δ : ℕ) (eL : List (ℕ × ℕ)) :
    Computable (fun q : List (List (Option (ℕ × ℕ))) × List ℕ × List ℕ ↦
      edgesOk Δ eL q.1 q.2.1 q.2.2) := by
  have heq : (fun q : List (List (Option (ℕ × ℕ))) × List ℕ × List ℕ ↦
        edgesOk Δ eL q.1 q.2.1 q.2.2) = fun q ↦
      (List.range q.2.1.length).all fun i ↦ (List.range Δ).all fun p ↦
        Option.casesOn (motive := fun _ ↦ Bool) (getPort q.1 (getNat q.2.1 i) p) true fun vq ↦
          edgesOkInner Δ eL q.2 (i, p) vq := by
    funext q; exact edgesOk_def Δ eL q.1 q.2.1 q.2.2
  rw [heq]
  refine computable_list_all
    (computable_list_range.comp (Computable.list_length.comp (Computable.fst.comp Computable.snd)))
    ?_
  refine computable_list_all (Computable.const (List.range Δ)) ?_
  refine computable_option_casesOn' ?_ (Computable.const true) ?_
  · exact computable_comp3 computable_getPort
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (computable_getNat.comp
        (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.snd.comp Computable.fst))
      Computable.snd
  · exact computable_comp3 (computable_edgesOk_inner Δ eL)
      (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
      (Computable.pair
        (Computable.snd.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst))
      Computable.snd

private lemma computable_agreesTable (Δ : ℕ) :
    Computable (fun q : List (List ℕ × List ℕ) × List ℕ × List ℕ ↦
      agreesTable Δ q.1 q.2.1 q.2.2) := by
  have heq : (fun q : List (List ℕ × List ℕ) × List ℕ × List ℕ ↦
        agreesTable Δ q.1 q.2.1 q.2.2) = fun q ↦
      q.1.all fun entry ↦
        if decide (entry.1.length < q.2.1.length) && entry.1.all (fun u ↦ q.2.1.any (· == u)) then
          (List.range entry.1.length).all fun j ↦ (List.range q.2.1.length).all fun i ↦
            if getNat q.2.1 i == getNat entry.1 j then
              (List.range Δ).all fun p ↦
                getNat q.2.2 (i * Δ + p) == getNat entry.2 (j * Δ + p)
            else true
        else true := by
    funext q; exact agreesTable_def Δ q.1 q.2.1 q.2.2
  rw [heq]
  refine computable_list_all Computable.fst ?_
  have hcond : Computable (fun q : (List (List ℕ × List ℕ) × List ℕ × List ℕ) × List ℕ × List ℕ ↦
      decide (q.2.1.length < q.1.2.1.length) && q.2.1.all (fun u ↦ q.1.2.1.any (· == u))) :=
    computable_and
      (computable_nat_lt.comp (Computable.list_length.comp (Computable.fst.comp Computable.snd))
        (Computable.list_length.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))))
      (computable_list_all (Computable.fst.comp Computable.snd)
        (computable_list_mem_nat.comp
          (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
          Computable.snd))
  refine computable_ite hcond ?_ (Computable.const true)
  refine computable_list_all
    (computable_list_range.comp (Computable.list_length.comp (Computable.fst.comp Computable.snd)))
    ?_
  refine computable_list_all
    (computable_list_range.comp (Computable.list_length.comp
      (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))))) ?_
  refine computable_ite
    (computable_nat_beq.comp
      (computable_getNat.comp
        (Computable.fst.comp (Computable.snd.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst))))
        Computable.snd)
      (computable_getNat.comp
        (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.snd.comp Computable.fst))) ?_ (Computable.const true)
  refine computable_list_all (Computable.const (List.range Δ)) ?_
  exact computable_nat_beq.comp
    (computable_getNat.comp
      (Computable.snd.comp (Computable.snd.comp
        (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))))
      (computable_nat_add.comp
        (computable_nat_mul.comp (Computable.snd.comp Computable.fst) (Computable.const Δ))
        Computable.snd))
    (computable_getNat.comp
      (Computable.snd.comp (Computable.snd.comp
        (Computable.fst.comp (Computable.fst.comp Computable.fst))))
      (computable_nat_add.comp
        (computable_nat_mul.comp
          (Computable.snd.comp (Computable.fst.comp Computable.fst)) (Computable.const Δ))
        Computable.snd))

private lemma computable_solveSubset (Δ m : ℕ) (vL : List (List ℕ)) (eL : List (ℕ × ℕ)) :
    Computable (fun q : List (List (Option (ℕ × ℕ))) × List (List ℕ × List ℕ) × List ℕ ↦
      solveSubset Δ m vL eL q.1 q.2.1 q.2.2) := by
  have heq : (fun q : List (List (Option (ℕ × ℕ))) × List (List ℕ × List ℕ) × List ℕ ↦
        solveSubset Δ m vL eL q.1 q.2.1 q.2.2) = fun q ↦
      Option.casesOn (motive := fun _ ↦ List ℕ)
        ((allTuples m (q.2.2.length * Δ)).find? fun col ↦
          vertsOk Δ vL q.2.2.length col && edgesOk Δ eL q.1 q.2.2 col &&
          agreesTable Δ q.2.1 q.2.2 col)
        [] id := by
    funext q; exact solveSubset_def Δ m vL eL q.1 q.2.1 q.2.2
  rw [heq]
  refine computable_option_casesOn' ?_ (Computable.const []) Computable.snd
  refine computable_list_find?
    ((computable_allTuples m).comp
      (computable_nat_mul.comp
        (Computable.list_length.comp (Computable.snd.comp Computable.snd)) (Computable.const Δ)))
    ?_
  exact computable_and
    (computable_and
      ((computable_vertsOk Δ vL).comp
        (Computable.list_length.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
        Computable.snd)
      ((computable_edgesOk Δ eL).comp
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
            Computable.snd))))
    ((computable_agreesTable Δ).comp
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
          Computable.snd)))

private def buildPieceLayer (Δ m : ℕ) (vL : List (List ℕ)) (eL : List (ℕ × ℕ))
    (ports : List (List (Option (ℕ × ℕ)))) (Ds : List (List ℕ))
    (table : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  Ds.foldl (fun tbl D ↦ tbl ++ [(D, solveSubset Δ m vL eL ports tbl D)]) table

private lemma computable_buildPieceLayer (Δ m : ℕ) (vL : List (List ℕ)) (eL : List (ℕ × ℕ)) :
    Computable (fun q : List (List (Option (ℕ × ℕ))) × List (List ℕ) × List (List ℕ × List ℕ) ↦
      buildPieceLayer Δ m vL eL q.1 q.2.1 q.2.2) := by
  refine computable_list_foldl
    (f := fun q : List (List (Option (ℕ × ℕ))) × List (List ℕ) × List (List ℕ × List ℕ) ↦ q.2.1)
    (g := fun q ↦ q.2.2)
    (h := fun q p ↦ p.1 ++ [(p.2, solveSubset Δ m vL eL q.1 p.1 p.2)])
    (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd) ?_
  refine Computable.list_concat.comp (Computable.fst.comp Computable.snd)
    (Computable.pair (Computable.snd.comp Computable.snd) ?_)
  exact computable_comp3 (computable_solveSubset Δ m vL eL)
    (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
    (Computable.snd.comp Computable.snd)

private lemma computable_buildPieceTable (Δ m : ℕ) (vL : List (List ℕ)) (eL : List (ℕ × ℕ)) :
    Computable (buildPieceTable Δ m vL eL) := by
  have heq : buildPieceTable Δ m vL eL = fun desc ↦
      (List.range (desc.1 + 1)).foldl
        (fun table s ↦ buildPieceLayer Δ m vL eL desc.2.1
          ((desc.2.2 ++ [List.range desc.1]).filter fun D ↦ D.length == s) table) [] := by
    funext desc; exact buildPieceTable_def Δ m vL eL desc
  rw [heq]
  refine computable_list_foldl
    (f := fun desc : PieceDesc ↦ List.range (desc.1 + 1))
    (g := fun _ ↦ ([] : List (List ℕ × List ℕ)))
    (h := fun desc p ↦ buildPieceLayer Δ m vL eL desc.2.1
      ((desc.2.2 ++ [List.range desc.1]).filter fun D ↦ D.length == p.2) p.1)
    (computable_list_range.comp (Computable.succ.comp Computable.fst)) (Computable.const []) ?_
  refine computable_comp3 (computable_buildPieceLayer Δ m vL eL)
    (Computable.fst.comp (Computable.snd.comp Computable.fst))
    ?_
    (Computable.fst.comp Computable.snd)
  exact computable_list_filter
    (f := fun q : PieceDesc × List (List ℕ × List ℕ) × ℕ ↦ q.1.2.2 ++ [List.range q.1.1])
    (p := fun q D ↦ D.length == q.2.2)
    (Computable.list_concat.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (computable_list_range.comp (Computable.fst.comp Computable.fst)))
    (computable_nat_beq.comp (Computable.list_length.comp Computable.snd)
      (Computable.snd.comp (Computable.snd.comp Computable.fst)))

private lemma computable_solvePiece (Δ m : ℕ) (vL : List (List ℕ)) (eL : List (ℕ × ℕ)) :
    Computable (solvePiece Δ m vL eL) := by
  have heq : solvePiece Δ m vL eL = fun desc ↦
      Option.casesOn (motive := fun _ ↦ List ℕ)
        ((buildPieceTable Δ m vL eL desc).find? fun e ↦ decide (e.1 = List.range desc.1))
        [] Prod.snd := by
    funext desc; exact solvePiece_def Δ m vL eL desc
  rw [heq]
  exact computable_option_casesOn'
    (computable_list_find? (computable_buildPieceTable Δ m vL eL)
      ((computable_beq (α := List ℕ)).comp (Computable.fst.comp Computable.snd)
        (computable_list_range.comp (Computable.fst.comp Computable.fst))))
    (Computable.const []) (Computable.snd.comp Computable.snd)

/-! ### Computable `PieceDesc` Builder for `ComputableRegGraph` -/

private def allSublistsRange : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 =>
    let prev := allSublistsRange n
    prev ++ prev.map (· ++ [n])

private lemma mem_allSublistsRange {n : ℕ} {D : List ℕ} :
    D ∈ allSublistsRange n ↔ D.Pairwise (· < ·) ∧ ∀ i ∈ D, i < n := by
  induction n generalizing D with
  | zero =>
    simp only [allSublistsRange, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨List.Pairwise.nil, by simp⟩
    · rintro ⟨_, hlt⟩
      cases D with
      | nil => rfl
      | cons a t => exact False.elim (Nat.not_lt_zero a (hlt a (List.mem_cons_self ..)))
  | succ n ih =>
    simp only [allSublistsRange, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨hDs, hDlt⟩ | ⟨E, ⟨hEs, hElt⟩, rfl⟩)
      · exact ⟨hDs, fun i hi ↦ Nat.lt_succ_of_lt (hDlt i hi)⟩
      · refine ⟨List.pairwise_append.mpr ⟨hEs, List.pairwise_singleton _ _,
            fun a ha b hb ↦ (List.mem_singleton.mp hb) ▸ hElt a ha⟩,
          fun i hi ↦ (List.mem_append.mp hi).elim
            (fun h ↦ Nat.lt_succ_of_lt (hElt i h))
            (fun h ↦ (List.mem_singleton.mp h) ▸ Nat.lt_succ_self n)⟩
    · rintro ⟨hDs, hDlt⟩
      by_cases hn : n ∈ D
      · right
        have hne : D ≠ [] := fun h ↦ by simp [h] at hn
        have hsplit : D.dropLast ++ [D.getLast hne] = D := List.dropLast_append_getLast hne
        have hpw := List.pairwise_append.mp (hsplit.symm ▸ hDs)
        have hlast : D.getLast hne = n := by
          have hle : D.getLast hne ≤ n := Nat.lt_succ_iff.mp (hDlt _ (List.getLast_mem hne))
          have hmem : n ∈ D.dropLast ++ [D.getLast hne] := hsplit.symm ▸ hn
          rcases List.mem_append.mp hmem with hdrop | hsing
          · have hlt := hpw.2.2 n hdrop (D.getLast hne) (List.mem_singleton_self _)
            omega
          · exact (List.mem_singleton.mp hsing).symm
        refine ⟨D.dropLast, ⟨hpw.1, fun i hi ↦ hlast ▸ hpw.2.2 i hi _ (List.mem_singleton_self _)⟩,
          by rwa [← hlast]⟩
      · left
        exact ⟨hDs, fun i hi ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hDlt i hi))
          fun h ↦ hn (h ▸ hi)⟩

private lemma computable_allSublistsRange : Computable allSublistsRange := by
  have hstep : Computable (fun q : ℕ × ℕ × List (List ℕ) ↦
      q.2.2 ++ q.2.2.map (· ++ [q.2.1])) :=
    Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (computable_list_map' (Computable.snd.comp Computable.snd)
        (Computable.list_concat.comp Computable.snd
          (Computable.fst.comp (Computable.snd.comp Computable.fst))))
  have hrec := computable_nat_rec' (f := id) (g := fun _ ↦ ([[]] : List (List ℕ)))
    (h := fun _ p ↦ p.2 ++ p.2.map (· ++ [p.1]))
    Computable.id (Computable.const [[]]) hstep
  have heq : allSublistsRange = fun n ↦ Nat.rec (motive := fun _ ↦ List (List ℕ)) [[]]
      (fun k prev ↦ prev ++ prev.map (· ++ [k])) n := by
    funext n; induction n with
    | zero => rfl
    | succ n ih => simp [allSublistsRange, ih]
  rwa [heq]

private noncomputable def compPortEntry {Δ : ℕ} (G : ComputableRegGraph Δ) (L : List ℕ)
    (u p : ℕ) : Option (ℕ × ℕ) :=
  let e := getNat (G.incList (getNat L u)) p
  Option.casesOn ((List.range L.length).find? fun v ↦ (!(v == u)) && G.incBool (getNat L v) e)
    none fun v ↦
      Option.casesOn ((List.range Δ).find? fun q ↦ getNat (G.incList (getNat L v)) q == e)
        none fun q ↦ some (v, q)

private noncomputable def compPorts {Δ : ℕ} (G : ComputableRegGraph Δ) (L : List ℕ) :
    List (List (Option (ℕ × ℕ))) :=
  (List.range L.length).map fun u ↦ (List.range Δ).map fun p ↦ compPortEntry G L u p

private noncomputable def compSubs {Δ : ℕ} (G : ComputableRegGraph Δ) (l : ℕ) (L : List ℕ) :
    List (List ℕ) :=
  (allSublistsRange L.length).filter fun D ↦
    decide (0 < D.length) && decide (D.length < L.length) && G.compToastMemBool l (D.map (getNat L))

private noncomputable def compPieceDesc {Δ : ℕ} (G : ComputableRegGraph Δ) (l : ℕ) (L : List ℕ) :
    PieceDesc :=
  (L.length, compPorts G L, compSubs G l L)

private lemma computable_compPortEntry {Δ : ℕ} (G : ComputableRegGraph Δ) :
    Computable (fun q : List ℕ × ℕ × ℕ ↦ compPortEntry G q.1 q.2.1 q.2.2) := by
  have he : Computable (fun q : List ℕ × ℕ × ℕ ↦ getNat (G.incList (getNat q.1 q.2.1)) q.2.2) :=
    computable_getNat.comp
      (G.computable_incList.comp
        (computable_getNat.comp Computable.fst (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  have hfindV : Computable (fun q : List ℕ × ℕ × ℕ ↦
      (List.range q.1.length).find? fun v ↦
        (!(v == q.2.1)) &&
          G.incBool (getNat q.1 v) (getNat (G.incList (getNat q.1 q.2.1)) q.2.2)) :=
    computable_list_find? (computable_list_range.comp (Computable.list_length.comp Computable.fst))
      (computable_and
        (computable_not
          (computable_nat_beq.comp Computable.snd
            (Computable.fst.comp (Computable.snd.comp Computable.fst))))
        (G.computable_incBool.comp
          (computable_getNat.comp (Computable.fst.comp Computable.fst) Computable.snd)
          (he.comp Computable.fst)))
  refine computable_option_casesOn' hfindV (Computable.const none) ?_
  have hfindQ : Computable (fun r : (List ℕ × ℕ × ℕ) × ℕ ↦
      (List.range Δ).find? fun q ↦
        getNat (G.incList (getNat r.1.1 r.2)) q ==
          getNat (G.incList (getNat r.1.1 r.1.2.1)) r.1.2.2) :=
    computable_list_find? (Computable.const (List.range Δ))
      (computable_nat_beq.comp
        (computable_getNat.comp
          (G.computable_incList.comp
            (computable_getNat.comp
              (Computable.fst.comp (Computable.fst.comp Computable.fst))
              (Computable.snd.comp Computable.fst)))
          Computable.snd)
        (he.comp (Computable.fst.comp Computable.fst)))
  exact computable_option_casesOn' hfindQ (Computable.const none)
    (Computable.option_some.comp
      (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))

private lemma computable_compPieceDesc {Δ : ℕ} {G : ComputableRegGraph Δ}
    (hG : G.IsHighlyComputable) (l : ℕ) : Computable (compPieceDesc G l) := by
  have hports : Computable (compPorts G) :=
    computable_list_map' (computable_list_range.comp Computable.list_length)
      (computable_list_map' (Computable.const (List.range Δ))
        ((computable_compPortEntry G).comp
          (Computable.pair (Computable.fst.comp Computable.fst)
            (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd))))
  have hsubs : Computable (compSubs G l) :=
    computable_list_filter (computable_allSublistsRange.comp Computable.list_length)
      (computable_and
        (computable_and
          (computable_nat_lt.comp (Computable.const 0) (Computable.list_length.comp Computable.snd))
          (computable_nat_lt.comp (Computable.list_length.comp Computable.snd)
            (Computable.list_length.comp Computable.fst)))
        ((G.computable_compToastMemBool hG l).comp
          (computable_list_map' Computable.snd
            (computable_getNat.comp (Computable.fst.comp Computable.fst) Computable.snd))))
  exact Computable.pair Computable.list_length (Computable.pair hports hsubs)

/-! ### Graph Isomorphism, `ValidToastPiece`, and Nesting Consistency -/

private lemma length_incList {Δ : ℕ} (G : ComputableRegGraph Δ) {x : ℕ} (hx : x ∈ G.V) :
    (G.incList x).length = Δ := by
  rw [← List.toFinset_card_of_nodup (G.nodup_incList x)]
  refine Eq.trans ?_ (G.graph.card_incidentEdges ⟨x, hx⟩)
  refine Finset.card_bij (fun e he ↦ ⟨e, (G.mem_incList.mp (List.mem_toFinset.mp he)).2.1⟩)
    ?_ ?_ ?_
  · intro e he
    exact (G.graph.mem_incidentEdges).mpr (G.mem_incList.mp (List.mem_toFinset.mp he)).2.2
  · intro _ _ _ _ heq; exact congrArg Subtype.val heq
  · intro e he
    exact ⟨e.1, List.mem_toFinset.mpr
      (G.mem_incList.mpr ⟨hx, e.2, (G.graph.mem_incidentEdges).mp he⟩), Subtype.ext rfl⟩

private lemma getNat_strictMono_of_pairwise {L : List ℕ} (hL : L.Pairwise (· < ·)) {i j : ℕ}
    (hij : i < j) (hj : j < L.length) : getNat L i < getNat L j := by
  rw [getNat_eq_getElem (hij.trans hj), getNat_eq_getElem hj]
  exact List.pairwise_iff_getElem.mp hL i j (hij.trans hj) hj hij

private lemma getNat_inj_of_pairwise {L : List ℕ} (hL : L.Pairwise (· < ·)) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (heq : getNat L i = getNat L j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Nat.ne_of_lt (getNat_strictMono_of_pairwise hL h hj) heq
  · exact Nat.ne_of_gt (getNat_strictMono_of_pairwise hL h hi) heq

private lemma getPort_compPieceDesc_iff {Δ : ℕ} (G : ComputableRegGraph Δ) (l : ℕ) {L : List ℕ}
    (hL : L.Pairwise (· < ·)) (hLV : ∀ y ∈ L, y ∈ G.V) {u p v q : ℕ}
    (hu : u < L.length) (hp : p < Δ) :
    getPort (compPieceDesc G l L).2.1 u p = some (v, q) ↔
      ∃ (_ : v < L.length) (_ : q < Δ), v ≠ u ∧
        getNat (G.incList (getNat L u)) p = getNat (G.incList (getNat L v)) q := by
  have hget : getPort (compPieceDesc G l L).2.1 u p = compPortEntry G L u p := by
    rw [getPort_eq_getElem (by simp [compPieceDesc, compPorts, hu])
      (by simp [compPieceDesc, compPorts, hp])]
    simp [compPieceDesc, compPorts]
  rw [hget]
  set x := getNat L u
  have hx : x ∈ G.V := hLV x (getNat_mem_of_lt hu)
  have hxlen : (G.incList x).length = Δ := length_incList G hx
  set e := getNat (G.incList x) p
  have he_mem : e ∈ G.incList x := getNat_mem_of_lt (hxlen.symm ▸ hp)
  obtain ⟨_, heE, hxe⟩ := G.mem_incList.mp he_mem
  constructor
  · intro h
    simp only [compPortEntry] at h
    cases hfv : (List.range L.length).find? (fun v' ↦
        (!(v' == u)) && G.incBool (getNat L v') e) with
    | none => rw [hfv] at h; cases h
    | some v' =>
      rw [hfv] at h; dsimp only at h
      cases hfq : (List.range Δ).find? (fun q' ↦
          getNat (G.incList (getNat L v')) q' == e) with
      | none => rw [hfq] at h; cases h
      | some q' =>
        rw [hfq] at h; dsimp only at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have hv' : v' < L.length := List.mem_range.mp (List.mem_of_find?_eq_some hfv)
        have hq' : q' < Δ := List.mem_range.mp (List.mem_of_find?_eq_some hfq)
        have hvs := List.find?_some hfv
        have hqs := List.find?_some hfq
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hvs
        exact ⟨hv', hq', hvs.1, (beq_iff_eq.mp hqs).symm⟩
  · rintro ⟨hv, hq, hvu, heq⟩
    set y := getNat L v
    have hy : y ∈ G.V := hLV y (getNat_mem_of_lt hv)
    have hylen : (G.incList y).length = Δ := length_incList G hy
    have hye : G.graph.inc ⟨y, hy⟩ ⟨e, heE⟩ := by
      have hm : e ∈ G.incList y := heq ▸ getNat_mem_of_lt (hylen.symm ▸ hq)
      exact (G.mem_incList.mp hm).2.2
    have hxy : (⟨x, hx⟩ : {z // z ∈ G.V}) ≠ ⟨y, hy⟩ := fun h ↦
      hvu (getNat_inj_of_pairwise hL hv hu (congrArg Subtype.val h).symm)
    have hv_ok : ((!(v == u)) && G.incBool y e) = true := by
      simp [hvu, G.incBool_eq_true.mpr ⟨hy, heE, hye⟩]
    obtain ⟨v', hfv⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun v' ↦ (!(v' == u)) && G.incBool (getNat L v') e)).mpr
        ⟨v, List.mem_range.mpr hv, hv_ok⟩)
    have hv'_lt : v' < L.length := List.mem_range.mp (List.mem_of_find?_eq_some hfv)
    have hv'_s := List.find?_some hfv
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, G.incBool_eq_true] at hv'_s
    obtain ⟨hv'_ne, hv'V, _, hv'e⟩ := hv'_s
    have hv'_eq : v' = v := by
      rcases G.graph.eq_or_eq_of_inc_of_ne hxy hxe hye hv'e with h1 | h1
      · exact False.elim (hv'_ne (getNat_inj_of_pairwise hL hv'_lt hu (congrArg Subtype.val h1)))
      · exact getNat_inj_of_pairwise hL hv'_lt hv (congrArg Subtype.val h1)
    subst hv'_eq
    have hq_ok : (getNat (G.incList y) q == e) = true := beq_iff_eq.mpr heq.symm
    obtain ⟨q', hfq⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun q' ↦ getNat (G.incList (getNat L v')) q' == e)).mpr
        ⟨q, List.mem_range.mpr hq, hq_ok⟩)
    have hq'_lt : q' < Δ := List.mem_range.mp (List.mem_of_find?_eq_some hfq)
    have hfq_eq : getNat (G.incList y) q' = e :=
      beq_iff_eq.mp (List.find?_some (p := fun q' ↦ getNat (G.incList (getNat L v')) q' == e) hfq)
    have hq'_eq : q' = q := getNat_inj_of_pairwise (G.pairwise_lt_incList y)
      (by omega) (by omega) (hfq_eq.trans heq)
    subst hq'_eq
    dsimp only [compPortEntry]
    rw [show getNat (G.incList (getNat L u)) p = e from rfl, hfv]
    dsimp only
    rw [hfq]

private noncomputable def compPieceGraphIso {Δ : ℕ} (G : ComputableRegGraph Δ) (l : ℕ)
    {L : List ℕ} (hL : L.Pairwise (· < ·)) (hLV : ∀ y ∈ L, y ∈ G.V) :
    pieceGraph Δ (compPieceDesc G l L) ≃g
      G.graph.toSimpleGraph.induce (G.toVertexFinset L : Set {x // x ∈ G.V}) := by
  classical
  have hmem : ∀ z : ↥(G.toVertexFinset L : Set {x // x ∈ G.V}),
      ∃ i < L.length, getNat L i = z.1.1 := fun z ↦ by
    obtain ⟨i, hi, hzi⟩ :=
      List.mem_iff_getElem.mp ((G.mem_toVertexFinset).mp (Finset.mem_coe.mp z.2))
    exact ⟨i, hi, (getNat_eq_getElem hi).trans hzi⟩
  exact
    { toFun := fun u ↦ ⟨⟨getNat L u.1, hLV _ (getNat_mem_of_lt u.2)⟩,
        Finset.mem_coe.mpr ((G.mem_toVertexFinset).mpr (getNat_mem_of_lt u.2))⟩
      invFun := fun z ↦ ⟨Classical.choose (hmem z), (Classical.choose_spec (hmem z)).1⟩
      left_inv := fun u ↦ Fin.ext (getNat_inj_of_pairwise hL
        (Classical.choose_spec (hmem _)).1 u.2 (Classical.choose_spec (hmem _)).2)
      right_inv := fun z ↦ Subtype.ext (Subtype.ext (Classical.choose_spec (hmem z)).2)
      map_rel_iff' := by
        intro u v
        simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj, pieceGraph_adj_iff,
          RegGraph.toSimpleGraph_adj]
        constructor
        · rintro ⟨hne, e, hxe, hye⟩
          have huv : u ≠ v := fun h ↦ hne (Subtype.ext (by rw [h]))
          have hxm : e.1 ∈ G.incList (getNat L u.1) := G.mem_incList.mpr ⟨_, e.2, hxe⟩
          have hym : e.1 ∈ G.incList (getNat L v.1) := G.mem_incList.mpr ⟨_, e.2, hye⟩
          obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp hxm
          obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp hym
          have hpΔ : p < Δ := length_incList G (hLV _ (getNat_mem_of_lt u.2)) ▸ hp
          have hqΔ : q < Δ := length_incList G (hLV _ (getNat_mem_of_lt v.2)) ▸ hq
          have heq : getNat (G.incList (getNat L u.1)) p =
              getNat (G.incList (getNat L v.1)) q := by
            rw [getNat_eq_getElem hp, getNat_eq_getElem hq, hpe, hqe]
          exact ⟨huv, ⟨p, hpΔ⟩, ⟨q, hqΔ⟩,
            (getPort_compPieceDesc_iff G l hL hLV u.2 hpΔ).mpr
              ⟨v.2, hqΔ, Fin.val_ne_of_ne huv.symm, heq⟩,
            (getPort_compPieceDesc_iff G l hL hLV v.2 hqΔ).mpr
              ⟨u.2, hpΔ, Fin.val_ne_of_ne huv, heq.symm⟩⟩
        · rintro ⟨huv, p, q, hgp, _⟩
          obtain ⟨_, _, _, heq⟩ := (getPort_compPieceDesc_iff G l hL hLV u.2 p.2).mp hgp
          have hlenu := length_incList G (hLV _ (getNat_mem_of_lt u.2))
          have hlenv := length_incList G (hLV _ (getNat_mem_of_lt v.2))
          obtain ⟨_, heE, hxe⟩ :=
            G.mem_incList.mp (getNat_mem_of_lt (lt_of_lt_of_eq p.2 hlenu.symm))
          have hvm : getNat (G.incList (getNat L u.1)) p.1 ∈ G.incList (getNat L v.1) := by
            rw [heq]; exact getNat_mem_of_lt (lt_of_lt_of_eq q.2 hlenv.symm)
          have hye : G.graph.inc ⟨getNat L v.1, hLV _ (getNat_mem_of_lt v.2)⟩ ⟨_, heE⟩ :=
            (G.mem_incList.mp hvm).2.2
          exact ⟨fun h ↦ huv (Fin.ext (getNat_inj_of_pairwise hL u.2 v.2 (congrArg Subtype.val h))),
            ⟨_, heE⟩, hxe, hye⟩ }

private lemma mem_compSubs_iff {Δ : ℕ} (G : ComputableRegGraph Δ) (l : ℕ) {L : List ℕ}
    (hLV : ∀ y ∈ L, y ∈ G.V) {D : List ℕ} :
    D ∈ (compPieceDesc G l L).2.2 ↔
      D.Pairwise (· < ·) ∧ (∀ i ∈ D, i < L.length) ∧ 0 < D.length ∧ D.length < L.length ∧
      G.toVertexFinset (D.map (getNat L)) ∈ G.compToastSet l := by
  simp only [compPieceDesc, compSubs, List.mem_filter, mem_allSublistsRange, Bool.and_eq_true,
    decide_eq_true_eq, G.compToastMemBool_eq_true]
  constructor
  · rintro ⟨⟨hDs, hDlt⟩, ⟨hpos, hlt⟩, hs, hmem⟩
    rw [G.toVertexFinset_eq_of_subset hs] at hmem
    exact ⟨hDs, hDlt, hpos, hlt, hmem⟩
  · rintro ⟨hDs, hDlt, hpos, hlt, hmem⟩
    have hs : ∀ x ∈ (D.map (getNat L)).toFinset, x ∈ G.V := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact hLV _ (getNat_mem_of_lt (hDlt i hi))
    exact ⟨⟨hDs, hDlt⟩, ⟨hpos, hlt⟩, hs, by rwa [G.toVertexFinset_eq_of_subset hs]⟩

private lemma validToastPiece_compPieceDesc {Δ l : ℕ} {G : ComputableRegGraph Δ}
    (hG : G.IsHighlyComputable) (hacyc : G.graph.IsAcyclic) {L : List ℕ}
    (hL : L.Pairwise (· < ·)) (hLV : ∀ y ∈ L, y ∈ G.V)
    (hLC : G.toVertexFinset L ∈ G.compToastSet (2 * l)) :
    ValidToastPiece Δ l (compPieceDesc G (2 * l) L) := by
  have hT : G.graph.toSimpleGraph.IsToast (2 * l) (G.compToastSet (2 * l)) :=
    ((isComputableToast_iff G (2 * l) (G.compToastSet (2 * l))).mp
      (G.compToastSet_isComputableToast hG (2 * l))).1
  have hconnL : G.graph.toSimpleGraph.IsConnectedFinset (G.toVertexFinset L) := hT.1 _ hLC
  have hpos : 0 < L.length := by
    obtain ⟨z, hz⟩ := hconnL.nonempty
    exact List.length_pos_of_mem ((G.mem_toVertexFinset).mp hz)
  let iso := compPieceGraphIso G (2 * l) hL hLV
  have hiso_val : ∀ u : Fin L.length, (iso u).1.1 = getNat L u.1 := fun _ ↦ rfl
  have hport_bounds : ∀ u < L.length, ∀ p < Δ, ∀ v q,
      getPort (compPieceDesc G (2 * l) L).2.1 u p = some (v, q) →
        v < L.length ∧ q < Δ ∧ v ≠ u := fun u hu p hp v q hgp ↦ by
    obtain ⟨hv, hq, hvu, _⟩ := (getPort_compPieceDesc_iff G (2 * l) hL hLV hu hp).mp hgp
    exact ⟨hv, hq, hvu⟩
  have hport_symm : ∀ u < L.length, ∀ p < Δ, ∀ v q,
      getPort (compPieceDesc G (2 * l) L).2.1 u p = some (v, q) →
        getPort (compPieceDesc G (2 * l) L).2.1 v q = some (u, p) := fun u hu p hp v q hgp ↦ by
    obtain ⟨hv, hq, hvu, heq⟩ := (getPort_compPieceDesc_iff G (2 * l) hL hLV hu hp).mp hgp
    exact (getPort_compPieceDesc_iff G (2 * l) hL hLV hv hq).mpr ⟨hu, hp, hvu.symm, heq.symm⟩
  have hport_simple : ∀ u < L.length, ∀ p₁ < Δ, ∀ p₂ < Δ, ∀ v q₁ q₂,
      getPort (compPieceDesc G (2 * l) L).2.1 u p₁ = some (v, q₁) →
      getPort (compPieceDesc G (2 * l) L).2.1 u p₂ = some (v, q₂) → p₁ = p₂ := by
    intro u hu p₁ hp₁ p₂ hp₂ v q₁ q₂ h1 h2
    obtain ⟨hv, hq₁, hvu, heq₁⟩ := (getPort_compPieceDesc_iff G (2 * l) hL hLV hu hp₁).mp h1
    obtain ⟨_, hq₂, _, heq₂⟩ := (getPort_compPieceDesc_iff G (2 * l) hL hLV hu hp₂).mp h2
    have hxu := hLV _ (getNat_mem_of_lt hu); have hxv := hLV _ (getNat_mem_of_lt hv)
    have hlenu := length_incList G hxu; have hlenv := length_incList G hxv
    obtain ⟨_, he₁E, hxu₁⟩ := G.mem_incList.mp (getNat_mem_of_lt (hlenu.symm ▸ hp₁))
    obtain ⟨_, he₂E, hxu₂⟩ := G.mem_incList.mp (getNat_mem_of_lt (hlenu.symm ▸ hp₂))
    have hxv₁ : G.graph.inc ⟨getNat L v, hxv⟩ ⟨_, he₁E⟩ :=
      (G.mem_incList.mp (heq₁ ▸ getNat_mem_of_lt (hlenv.symm ▸ hq₁))).2.2
    have hxv₂ : G.graph.inc ⟨getNat L v, hxv⟩ ⟨_, he₂E⟩ :=
      (G.mem_incList.mp (heq₂ ▸ getNat_mem_of_lt (hlenv.symm ▸ hq₂))).2.2
    have hne : (⟨getNat L u, hxu⟩ : {z // z ∈ G.V}) ≠ ⟨getNat L v, hxv⟩ := fun h ↦
      hvu (getNat_inj_of_pairwise hL hv hu (congrArg Subtype.val h).symm)
    have he_eq : getNat (G.incList (getNat L u)) p₁ = getNat (G.incList (getNat L u)) p₂ :=
      congrArg Subtype.val (G.graph.unique_edge hne ⟨hxu₁, hxv₁⟩ ⟨hxu₂, hxv₂⟩)
    exact getNat_inj_of_pairwise (G.pairwise_lt_incList _) (hlenu.symm ▸ hp₁) (hlenu.symm ▸ hp₂)
      he_eq
  have hconn : (pieceGraph Δ (compPieceDesc G (2 * l) L)).Connected :=
    { preconnected := fun u v ↦ by
        obtain ⟨w⟩ := hconnL.preconnected (iso u) (iso v)
        exact ⟨w.map iso.symm.toHom |>.copy (iso.symm_apply_apply u) (iso.symm_apply_apply v)⟩
      nonempty := ⟨⟨0, hpos⟩⟩ }
  have hacyc' : (pieceGraph Δ (compPieceDesc G (2 * l) L)).IsAcyclic := by
    intro u w hw
    exact (G.graph.isAcyclic_iff.mp hacyc)
      ((w.map iso.toHom).map (SimpleGraph.Embedding.induce _).toHom)
      ((hw.map iso.injective).map Subtype.val_injective)
  have hD_finset : ∀ D ∈ (compPieceDesc G (2 * l) L).2.2,
      ∀ u : Fin L.length, u ∈ idxFinset L.length D ↔
        (iso u).1 ∈ G.toVertexFinset (D.map (getNat L)) := by
    intro D hD u
    obtain ⟨_, hDlt, _, _, _⟩ := (mem_compSubs_iff G (2 * l) hLV).mp hD
    simp only [mem_idxFinset, G.mem_toVertexFinset, List.mem_map, hiso_val]
    refine ⟨fun hu ↦ ⟨u.1, hu, rfl⟩, fun ⟨i, hi, heq⟩ ↦ ?_⟩
    exact (getNat_inj_of_pairwise hL (hDlt i hi) u.2 heq) ▸ hi
  refine ⟨hpos, hport_bounds, hport_symm, hport_simple, hconn, hacyc',
    fun D hD ↦ ((mem_compSubs_iff G (2 * l) hLV).mp hD).1,
    fun D hD ↦ ((mem_compSubs_iff G (2 * l) hLV).mp hD).2.1,
    fun D hD ↦ ((mem_compSubs_iff G (2 * l) hLV).mp hD).2.2.1,
    fun D hD ↦ ((mem_compSubs_iff G (2 * l) hLV).mp hD).2.2.2.1, ?_, ?_⟩
  · intro D hD
    obtain ⟨_, hDlt, hDpos, _, hDC⟩ := (mem_compSubs_iff G (2 * l) hLV).mp hD
    have hDconn := hT.1 _ hDC
    exact
      { preconnected := fun u v ↦ by
          have huD : (iso u.1).1 ∈ G.toVertexFinset (D.map (getNat L)) :=
            (hD_finset D hD u.1).mp (Finset.mem_coe.mp u.2)
          have hvD : (iso v.1).1 ∈ G.toVertexFinset (D.map (getNat L)) :=
            (hD_finset D hD v.1).mp (Finset.mem_coe.mp v.2)
          obtain ⟨w⟩ := hDconn.preconnected ⟨(iso u.1).1, huD⟩ ⟨(iso v.1).1, hvD⟩
          let f : ↥(G.toVertexFinset (D.map (getNat L)) : Set {x // x ∈ G.V}) →
              ↥(idxFinset L.length D : Set (Fin L.length)) := fun z ↦ by
            have hzL : z.1 ∈ G.toVertexFinset L := by
              obtain ⟨i, hi, heq⟩ :=
                List.mem_map.mp ((G.mem_toVertexFinset).mp (Finset.mem_coe.mp z.2))
              exact (G.mem_toVertexFinset).mpr (heq ▸ getNat_mem_of_lt (hDlt i hi))
            exact ⟨iso.symm ⟨z.1, Finset.mem_coe.mpr hzL⟩,
              Finset.mem_coe.mpr ((hD_finset D hD _).mpr (by simp [Finset.mem_coe.mp z.2]))⟩
          have hf_hom : ∀ a b, (G.graph.toSimpleGraph.induce _).Adj a b →
              ((pieceGraph Δ (compPieceDesc G (2 * l) L)).induce _).Adj (f a) (f b) := by
            intro a b hab
            exact iso.symm.map_rel_iff.mpr hab
          exact ⟨(w.map ⟨f, hf_hom _ _⟩).copy
            (Subtype.ext (iso.symm_apply_apply u.1)) (Subtype.ext (iso.symm_apply_apply v.1))⟩
        nonempty := ⟨⟨⟨getNat D 0, hDlt _ (getNat_mem_of_lt hDpos)⟩,
          Finset.mem_coe.mpr (mem_idxFinset.mpr (getNat_mem_of_lt hDpos))⟩⟩ }
  · intro D₁ hD₁ D₂ hD₂
    have h1C := ((mem_compSubs_iff G (2 * l) hLV).mp hD₁).2.2.2.2
    have h2C := ((mem_compSubs_iff G (2 * l) hLV).mp hD₂).2.2.2.2
    by_cases heq : G.toVertexFinset (D₁.map (getNat L)) = G.toVertexFinset (D₂.map (getNat L))
    · left; intro u hu
      have hu_lt := ((mem_compSubs_iff G (2 * l) hLV).mp hD₁).2.1 u hu
      exact mem_idxFinset.mp ((hD_finset D₂ hD₂ ⟨u, hu_lt⟩).mpr
        (heq ▸ (hD_finset D₁ hD₁ ⟨u, hu_lt⟩).mp (mem_idxFinset.mpr hu)))
    · rcases hT.2.1 h1C h2C heq with h12 | h21 | hsep
      · left; intro u hu
        have hu_lt := ((mem_compSubs_iff G (2 * l) hLV).mp hD₁).2.1 u hu
        exact mem_idxFinset.mp ((hD_finset D₂ hD₂ ⟨u, hu_lt⟩).mpr
          (h12 (G.graph.toSimpleGraph.self_subset_setBall _ (2 * l)
            ((hD_finset D₁ hD₁ ⟨u, hu_lt⟩).mp (mem_idxFinset.mpr hu)))))
      · right; left; intro u hu
        have hu_lt := ((mem_compSubs_iff G (2 * l) hLV).mp hD₂).2.1 u hu
        exact mem_idxFinset.mp ((hD_finset D₁ hD₁ ⟨u, hu_lt⟩).mpr
          (h21 (G.graph.toSimpleGraph.self_subset_setBall _ (2 * l)
            ((hD_finset D₂ hD₂ ⟨u, hu_lt⟩).mp (mem_idxFinset.mpr hu)))))
      · right; right; intro u v hu hv
        have hlt := hsep (iso u).1 ((hD_finset D₁ hD₁ u).mp (mem_idxFinset.mpr hu))
          (iso v).1 ((hD_finset D₂ hD₂ v).mp (mem_idxFinset.mpr hv))
        obtain ⟨w, hw⟩ := (hconn u v).exists_walk_length_eq_dist
        have hle : G.graph.toSimpleGraph.edist (iso u).1 (iso v).1 ≤
            ((pieceGraph Δ (compPieceDesc G (2 * l) L)).dist u v : ℕ∞) := by
          rw [← hw]
          exact ((w.map iso.toHom).map (SimpleGraph.Embedding.induce _).toHom).edist_le.trans
            (by rw [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_map])
        exact Nat.le_of_lt (ENat.natCast_lt_natCast.mp (hlt.trans_le hle))

private lemma solvePiece_comp_nesting_eq {Δ l : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Fintype Λ]
    {P : LCL Δ Λ} {V' : Set (Multiset Λ)} (hV'ne : V'.Nonempty) (hV' : IsLFullSet hΔ P l V')
    (eΛ : Λ ≃ Fin (Fintype.card Λ)) {G : ComputableRegGraph Δ} (hG : G.IsHighlyComputable)
    (hacyc : G.graph.IsAcyclic) {L_D L_C : List ℕ}
    (hLD : L_D.Pairwise (· < ·)) (hLC : L_C.Pairwise (· < ·))
    (hLDV : ∀ y ∈ L_D, y ∈ G.V) (hLCV : ∀ y ∈ L_C, y ∈ G.V)
    (hD_mem : G.toVertexFinset L_D ∈ G.compToastSet (2 * l))
    (hC_mem : G.toVertexFinset L_C ∈ G.compToastSet (2 * l))
    (hsub : G.toVertexFinset L_D ⊆ G.toVertexFinset L_C)
    {j u : ℕ} (hj : j < L_D.length) (hu : u < L_C.length)
    (heq : getNat L_D j = getNat L_C u) (p : Fin Δ) :
    getNat (solvePiece Δ (Fintype.card Λ) (validVertsList (Δ := Δ) eΛ V') (validEdgesList eΛ P)
      (compPieceDesc G (2 * l) L_C)) (u * Δ + p.1) =
    getNat (solvePiece Δ (Fintype.card Λ) (validVertsList (Δ := Δ) eΛ V') (validEdgesList eΛ P)
      (compPieceDesc G (2 * l) L_D)) (j * Δ + p.1) := by
  have hLD_sub : ∀ y ∈ L_D, y ∈ L_C := fun y hy ↦
    (G.mem_toVertexFinset).mp (hsub ((G.mem_toVertexFinset (v := ⟨y, hLDV y hy⟩)).mpr hy))
  by_cases hDC_eq : L_D = L_C
  · subst hDC_eq
    rw [getNat_inj_of_pairwise hLD hj hu heq]
  · let I_D : List ℕ := (List.range L_C.length).filter fun r ↦ L_D.any (· == getNat L_C r)
    have hID_s : I_D.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    have hID_lt : ∀ r ∈ I_D, r < L_C.length := fun r hr ↦
      List.mem_range.mp (List.mem_filter.mp hr).1
    have hID_map_s : (I_D.map (getNat L_C)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact hID_s.imp_of_mem fun {a b} ha hb hab ↦
        getNat_strictMono_of_pairwise hLC hab (hID_lt b hb)
    have hID_map_eq : I_D.map (getNat L_C) = L_D := by
      refine list_eq_of_pairwise_lt_of_mem_iff hID_map_s hLD fun y ↦ ?_
      simp only [List.mem_map, I_D, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨r, ⟨_, z, hzD, heqz⟩, rfl⟩; exact heqz ▸ hzD
      · intro hyD
        obtain ⟨r, hr, hry⟩ := List.mem_iff_getElem.mp (hLD_sub y hyD)
        exact ⟨r, ⟨hr, y, hyD, (getNat_eq_getElem hr).trans hry |>.symm⟩,
          (getNat_eq_getElem hr).trans hry⟩
    have hID_len : I_D.length = L_D.length := by rw [← hID_map_eq, List.length_map]
    have hID_elem : ∀ i (hi : i < L_D.length), getNat L_C (getNat I_D i) = getNat L_D i := by
      intro i hi
      have hi' : i < I_D.length := hID_len.symm ▸ hi
      have hget := congrArg (fun l ↦ getNat l i) hID_map_eq
      rw [getNat_eq_getElem (by simp [hi']), List.getElem_map, ← getNat_eq_getElem hi'] at hget
      exact hget
    have hID_pos : 0 < I_D.length := by
      rw [hID_len]; omega
    have hID_strict : I_D.length < L_C.length := by
      have hle : I_D.length ≤ L_C.length := by
        simpa [I_D] using List.length_filter_le (fun r ↦ L_D.any (· == getNat L_C r))
          (List.range L_C.length)
      refine lt_of_le_of_ne hle fun heq_len ↦ hDC_eq ?_
      refine list_eq_of_pairwise_lt_of_mem_iff hLD hLC fun y ↦ ⟨hLD_sub y, fun hyC ↦ ?_⟩
      obtain ⟨r, hr, hry⟩ := List.mem_iff_getElem.mp hyC
      have hrI : r ∈ I_D := by
        have hsubI : I_D.toFinset ⊆ (List.range L_C.length).toFinset := fun a ha ↦
          List.mem_toFinset.mpr (List.mem_range.mpr (hID_lt a (List.mem_toFinset.mp ha)))
        have hcardI : (List.range L_C.length).toFinset.card ≤ I_D.toFinset.card := by
          rw [List.toFinset_card_of_nodup List.nodup_range,
            List.toFinset_card_of_nodup hID_s.nodup, List.length_range, heq_len]
        have heqI := Finset.eq_of_subset_of_card_le hsubI hcardI
        exact List.mem_toFinset.mp (heqI ▸ List.mem_toFinset.mpr (List.mem_range.mpr hr))
      have hmem := (List.mem_filter.mp hrI).2
      obtain ⟨z, hzD, heqz⟩ := List.any_eq_true.mp hmem
      have hrz : z = getNat L_C r := beq_iff_eq.mp heqz
      rw [← hry, ← getNat_eq_getElem hr, ← hrz]; exact hzD
    have hID_mem : I_D ∈ (compPieceDesc G (2 * l) L_C).2.2 :=
      (mem_compSubs_iff G (2 * l) hLCV).mpr ⟨hID_s, hID_lt, hID_pos, hID_strict, by
        rwa [hID_map_eq]⟩
    have hvalidC := validToastPiece_compPieceDesc hG hacyc hLC hLCV hC_mem
    have hspecC := solvePiece_spec hΔ hV'ne hV' eΛ hvalidC
    have hrestr_eq :
        solvePiece Δ (Fintype.card Λ) (validVertsList (Δ := Δ) eΛ V') (validEdgesList eΛ P)
          (restrictDesc Δ (compPieceDesc G (2 * l) L_C) I_D) =
        solvePiece Δ (Fintype.card Λ) (validVertsList (Δ := Δ) eΛ V') (validEdgesList eΛ P)
          (compPieceDesc G (2 * l) L_D) := by
      apply solvePiece_congr_subs
      · rw [restrictDesc_fst, hID_len]; rfl
      · refine List.ext_getElem (by simp [compPieceDesc, compPorts, hID_len]) fun i hi₁ hi₂ ↦ ?_
        have hiI : i < I_D.length := by simpa using hi₁
        have hiD : i < L_D.length := hID_len ▸ hiI
        refine List.ext_getElem (by simp [compPieceDesc, compPorts]) fun r hr₁ hr₂ ↦ ?_
        have hrΔ : r < Δ := by simpa [restrictDesc_ports_row_length] using hr₁
        rw [← getPort_eq_getElem hi₁ hr₁, ← getPort_eq_getElem hi₂ hr₂]
        refine Option.ext fun ⟨k, q⟩ ↦ ?_
        rw [getPort_restrictDesc_iff hID_s hiI hrΔ,
          getPort_compPieceDesc_iff G (2 * l) hLC hLCV (hID_lt _ (getNat_mem_of_lt hiI)) hrΔ,
          getPort_compPieceDesc_iff G (2 * l) hLD hLDV hiD hrΔ]
        constructor
        · rintro ⟨hkI, _, hqΔ, hne, heq_e⟩
          have hkD : k < L_D.length := hID_len ▸ hkI
          refine ⟨hkD, hqΔ, fun h ↦ hne (by rw [h]), ?_⟩
          rwa [hID_elem i hiD, hID_elem k hkD] at heq_e
        · rintro ⟨hkD, hqΔ, hne, heq_e⟩
          have hkI : k < I_D.length := hID_len.symm ▸ hkD
          refine ⟨hkI, hID_lt _ (getNat_mem_of_lt hkI), hqΔ,
            fun h ↦ hne (getNat_inj_of_pairwise hID_s hkI hiI h), ?_⟩
          rwa [hID_elem i hiD, hID_elem k hkD]
      · intro S
        rw [mem_restrictDesc_subs, mem_compSubs_iff G (2 * l) hLDV]
        constructor
        · rintro ⟨E, hE, hElt, hED, rfl⟩
          obtain ⟨hEs, hEltC, hEpos, _, hE_toast⟩ := (mem_compSubs_iff G (2 * l) hLCV).mp hE
          have hSlen : (reindexSub I_D E).length = E.length := length_reindexSub hID_s hEs hED
          have hSmap : (reindexSub I_D E).map (getNat L_D) = E.map (getNat L_C) := by
            refine List.ext_getElem (by simp [hSlen]) fun r hr₁ hr₂ ↦ ?_
            have hrS : r < (reindexSub I_D E).length := by simpa using hr₁
            have hrE : r < E.length := by simpa using hr₂
            rw [List.getElem_map, List.getElem_map, ← getNat_eq_getElem hrS,
              ← getNat_eq_getElem hrE, ← hID_elem _ (hID_len ▸ (mem_reindexSub.mp
                (getNat_mem_of_lt hrS)).1), getNat_reindexSub hID_s hEs hED hrE]
          refine ⟨reindexSub_sorted, fun r hr ↦ hID_len ▸ (mem_reindexSub.mp hr).1,
            hSlen.symm ▸ hEpos, hID_len ▸ hSlen.symm ▸ hElt, hSmap.symm ▸ hE_toast⟩
        · rintro ⟨hSs, hSlt, hSpos, hSstrict, hS_toast⟩
          let E : List ℕ := S.map (getNat I_D)
          have hEs : E.Pairwise (· < ·) := by
            rw [List.pairwise_map]
            exact hSs.imp_of_mem fun {a b} _ hb hab ↦
              getNat_strictMono_of_pairwise hID_s hab (hID_len.symm ▸ hSlt b hb)
          have hEltC : ∀ a ∈ E, a < L_C.length := by
            intro a ha
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
            exact hID_lt _ (getNat_mem_of_lt (hID_len.symm ▸ hSlt r hr))
          have hED : ∀ a ∈ E, a ∈ I_D := by
            intro a ha
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
            exact getNat_mem_of_lt (hID_len.symm ▸ hSlt r hr)
          have hEmap : E.map (getNat L_C) = S.map (getNat L_D) := by
            refine List.ext_getElem (by simp [E]) fun r hr₁ hr₂ ↦ ?_
            have hrS : r < S.length := by simpa using hr₂
            rw [List.getElem_map, List.getElem_map, List.getElem_map, ← getNat_eq_getElem hrS]
            exact hID_elem _ (hSlt _ (getNat_mem_of_lt hrS))
          have hre_eq : reindexSub I_D E = S := by
            refine list_eq_of_pairwise_lt_of_mem_iff reindexSub_sorted hSs fun r ↦ ?_
            rw [mem_reindexSub]
            constructor
            · rintro ⟨hr, hmem⟩
              obtain ⟨r', hr', heq'⟩ := List.mem_map.mp hmem
              have hrr' : r' = r :=
                getNat_inj_of_pairwise hID_s (hID_len.symm ▸ hSlt r' hr') hr heq'
              exact hrr' ▸ hr'
            · intro hrS
              exact ⟨hID_len.symm ▸ hSlt r hrS, List.mem_map.mpr ⟨r, hrS, rfl⟩⟩
          exact ⟨E, (mem_compSubs_iff G (2 * l) hLCV).mpr ⟨hEs, hEltC, by simp [E, hSpos],
            by rw [List.length_map]; exact hSstrict.trans (hID_len ▸ hID_strict),
            hEmap.symm ▸ hS_toast⟩, by rw [List.length_map, hID_len]; exact hSstrict, hED, hre_eq⟩
    have hu_eq : getNat I_D j = u :=
      getNat_inj_of_pairwise hLC (hID_lt _ (getNat_mem_of_lt (hID_len.symm ▸ hj))) hu
        ((hID_elem j hj).trans heq)
    rw [← hu_eq, hspecC.2.2.2 I_D hID_mem j (hID_len.symm ▸ hj) p.1 p.2, hrestr_eq]

/-! ### Main Theorem: Full LCLs Belong to `HCOMP` -/

/-- Every full LCL on `Δ`-regular trees (`Δ ≥ 2`) belongs to `HCOMP` (`[G+_trees]`
Proposition 6.4): on any highly computable acyclic `Δ`-regular graph `G`, we evaluate the
deterministic bottom-up toast solver `solvePiece` on the minimal piece containing each vertex from
the computable `(2 * l)`-toast `G.compToastSet (2 * l)`. -/
theorem inHCOMP_of_isFull {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Finite Λ] {P : LCL Δ Λ}
    (h : IsFull hΔ P) : InHCOMP P := by
  classical
  have : Fintype Λ := Fintype.ofFinite Λ
  obtain ⟨l, V', hV'ne, hV'⟩ := (isFull_iff hΔ P).mp h
  have hV'sub : V' ⊆ P.V := ((isLFullSet_iff hΔ P l V').mp hV').2.1
  have hΛ_pos : 0 < Fintype.card Λ := by
    obtain ⟨M₀, hM₀⟩ := hV'ne
    have hcard := P.V_card M₀ (hV'sub hM₀)
    obtain ⟨c₀, _⟩ := Multiset.exists_mem_of_ne_zero (s := M₀)
      fun hemp ↦ by rw [hemp] at hcard; simp at hcard; omega
    exact Fintype.card_pos_iff.mpr ⟨c₀⟩
  let eΛ : Λ ≃ Fin (Fintype.card Λ) := Fintype.equivFin Λ
  let m := Fintype.card Λ
  let vL := validVertsList (Δ := Δ) eΛ V'
  let eL := validEdgesList eΛ P
  rw [inHCOMP_iff]
  intro G hG hacyc
  have hT : G.graph.toSimpleGraph.IsToast (2 * l) (G.compToastSet (2 * l)) :=
    ((isComputableToast_iff G (2 * l) (G.compToastSet (2 * l))).mp
      (G.compToastSet_isComputableToast hG (2 * l))).1
  let compColorNat : ℕ → ℕ → ℕ := fun x e ↦
    let L := G.compToastMinPieceList (2 * l) x
    let col := solvePiece Δ m vL eL (compPieceDesc G (2 * l) L)
    let u := Option.casesOn ((List.range L.length).find? fun i ↦ getNat L i == x) 0 id
    let p := Option.casesOn ((List.range Δ).find? fun q ↦ getNat (G.incList x) q == e) 0 id
    getNat col (u * Δ + p)
  have hcompColorNat : Computable₂ compColorNat := by
    have hL : Computable (fun q : ℕ × ℕ ↦ G.compToastMinPieceList (2 * l) q.1) :=
      (G.computable_compToastMinPieceList hG (2 * l)).comp Computable.fst
    have hcol : Computable (fun q : ℕ × ℕ ↦
        solvePiece Δ m vL eL (compPieceDesc G (2 * l) (G.compToastMinPieceList (2 * l) q.1))) :=
      (computable_solvePiece Δ m vL eL).comp ((computable_compPieceDesc hG (2 * l)).comp hL)
    have hu : Computable (fun q : ℕ × ℕ ↦
        Option.casesOn (motive := fun _ ↦ ℕ)
          ((List.range (G.compToastMinPieceList (2 * l) q.1).length).find? fun i ↦
            getNat (G.compToastMinPieceList (2 * l) q.1) i == q.1) 0 id) :=
      computable_option_casesOn'
        (computable_list_find? (computable_list_range.comp (Computable.list_length.comp hL))
          (computable_nat_beq.comp
            (computable_getNat.comp (hL.comp Computable.fst) Computable.snd)
            (Computable.fst.comp Computable.fst)))
        (Computable.const 0) Computable.snd
    have hp : Computable (fun q : ℕ × ℕ ↦
        Option.casesOn (motive := fun _ ↦ ℕ)
          ((List.range Δ).find? fun r ↦ getNat (G.incList q.1) r == q.2) 0 id) :=
      computable_option_casesOn'
        (computable_list_find? (Computable.const (List.range Δ))
          (computable_nat_beq.comp
            (computable_getNat.comp
              (G.computable_incList.comp (Computable.fst.comp Computable.fst)) Computable.snd)
            (Computable.snd.comp Computable.fst)))
        (Computable.const 0) Computable.snd
    exact computable_getNat.comp hcol
      (computable_nat_add.comp (computable_nat_mul.comp hu (Computable.const Δ)) hp)
  let c : G.graph.HalfEdge → Λ := fun he ↦
    let k := compColorNat he.1.1.1 he.1.2.1
    if hk : k < m then eΛ.symm ⟨k, hk⟩ else eΛ.symm ⟨0, hΛ_pos⟩
  have hcompColorNat_eq : ∀ {x e : ℕ} (hx : x ∈ G.V)
      {u : ℕ} (hu : u < (G.compToastMinPieceList (2 * l) x).length)
      (hxu : getNat (G.compToastMinPieceList (2 * l) x) u = x)
      {p : Fin Δ} (hpe : getNat (G.incList x) p.1 = e),
      compColorNat x e = getNat (solvePiece Δ m vL eL
        (compPieceDesc G (2 * l) (G.compToastMinPieceList (2 * l) x))) (u * Δ + p.1) := by
    intro x e hx u hu hxu p hpe
    set L := G.compToastMinPieceList (2 * l) x
    have hLs : L.Pairwise (· < ·) := G.pairwise_lt_compToastMinPieceList (2 * l) x
    obtain ⟨u', hfu⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun i ↦ getNat L i == x)).mpr
        ⟨u, List.mem_range.mpr hu, beq_iff_eq.mpr hxu⟩)
    have hu'_lt : u' < L.length := List.mem_range.mp (List.mem_of_find?_eq_some hfu)
    have hfu_eq : getNat L u' = x :=
      beq_iff_eq.mp (List.find?_some (p := fun i ↦ getNat L i == x) hfu)
    have hu'_eq : u' = u := getNat_inj_of_pairwise hLs hu'_lt hu (hfu_eq.trans hxu.symm)
    subst hu'_eq
    have hxlen : (G.incList x).length = Δ := length_incList G hx
    obtain ⟨p', hfp⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun r ↦ getNat (G.incList x) r == e)).mpr
        ⟨p.1, List.mem_range.mpr p.2, beq_iff_eq.mpr hpe⟩)
    have hp'_lt : p' < Δ := List.mem_range.mp (List.mem_of_find?_eq_some hfp)
    have hfp_eq : getNat (G.incList x) p' = e :=
      beq_iff_eq.mp (List.find?_some (p := fun r ↦ getNat (G.incList x) r == e) hfp)
    have hp'_eq : p' = p.1 := getNat_inj_of_pairwise (G.pairwise_lt_incList x)
      (by omega) (by omega) (hfp_eq.trans hpe.symm)
    subst hp'_eq
    dsimp only [compColorNat]
    rw [show G.compToastMinPieceList (2 * l) x = L from rfl, hfu, hfp]
    rfl
  have hcompColorNat_lt : ∀ {x e : ℕ} (hx : x ∈ G.V) (he : e ∈ G.E),
      G.graph.inc ⟨x, hx⟩ ⟨e, he⟩ → compColorNat x e < m := by
    intro x e hx he hxe
    have hspecM := G.compToastMinPieceList_spec hG (2 * l) hx
    obtain ⟨u, hu, hxu⟩ := List.mem_iff_getElem.mp ((G.mem_toVertexFinset).mp hspecM.2.2.1)
    obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp (G.mem_incList.mpr ⟨hx, he, hxe⟩)
    have hpΔ : p < Δ := length_incList G hx ▸ hp
    rw [hcompColorNat_eq hx hu ((getNat_eq_getElem hu).trans hxu)
      (p := ⟨p, hpΔ⟩) ((getNat_eq_getElem hp).trans hpe)]
    have hvalid := validToastPiece_compPieceDesc hG hacyc
      (G.pairwise_lt_compToastMinPieceList (2 * l) x) hspecM.1 hspecM.2.1
    exact (solvePiece_spec hΔ hV'ne hV' eΛ hvalid).2.2.1.1 ⟨u, hu⟩ ⟨p, hpΔ⟩
  refine ⟨c, ?_, ?_⟩
  · rw [isComputableColoring_iff]
    intro σ
    rw [computablePred_iff_computable_decide]
    have hbool : Computable (fun q : ℕ × ℕ ↦
        G.incBool q.1 q.2 && (compColorNat q.1 q.2 == (eΛ σ).1)) :=
      computable_and G.computable_incBool
        (computable_nat_beq.comp hcompColorNat (Computable.const (eΛ σ).1))
    have heq : (fun q : ℕ × ℕ ↦ decide (∃ (hx : q.1 ∈ G.V) (he : q.2 ∈ G.E)
        (h : G.graph.inc ⟨q.1, hx⟩ ⟨q.2, he⟩), c ⟨(⟨q.1, hx⟩, ⟨q.2, he⟩), h⟩ = σ)) =
        fun q ↦ G.incBool q.1 q.2 && (compColorNat q.1 q.2 == (eΛ σ).1) := by
      funext ⟨x, e⟩
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.and_eq_true, G.incBool_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hx, he, hxe, hcσ⟩
        refine ⟨⟨hx, he, hxe⟩, ?_⟩
        have hlt := hcompColorNat_lt hx he hxe
        dsimp only [c] at hcσ
        rw [dite_eq_left hlt] at hcσ
        exact congrArg Fin.val (eΛ.symm_apply_eq.mp hcσ)
      · rintro ⟨⟨hx, he, hxe⟩, hce⟩
        refine ⟨hx, he, hxe, ?_⟩
        have hlt := hcompColorNat_lt hx he hxe
        dsimp only [c]; rw [dite_eq_left hlt]
        exact eΛ.symm_apply_eq.mpr (Fin.ext hce)
    exact heq ▸ hbool
  · rw [LCL.isColoring_iff]
    refine ⟨fun x ↦ ?_, fun e x y hx hy hxy ↦ ?_⟩
    · have hspecM := G.compToastMinPieceList_spec hG (2 * l) x.2
      obtain ⟨u, hu, hxu⟩ := List.mem_iff_getElem.mp ((G.mem_toVertexFinset).mp hspecM.2.2.1)
      have hxlen : (G.incList x.1).length = Δ := length_incList G x.2
      let f : Fin Δ → {e // e ∈ G.E} := fun p ↦
        ⟨getNat (G.incList x.1) p.1,
          (G.mem_incList.mp (getNat_mem_of_lt (hxlen.symm ▸ p.2))).2.1⟩
      have hf_inc : ∀ p : Fin Δ, G.graph.inc x (f p) := fun p ↦
        (G.mem_incList.mp (getNat_mem_of_lt (hxlen.symm ▸ p.2))).2.2
      have hf_inj : Function.Injective f := fun p₁ p₂ h ↦ Fin.ext
        (getNat_inj_of_pairwise (G.pairwise_lt_incList x.1)
          (hxlen.symm ▸ p₁.2) (hxlen.symm ▸ p₂.2) (congrArg Subtype.val h))
      rw [LCL.vertexColors_eq_map_of_bij G.graph c x f hf_inc hf_inj (Fintype.card_fin Δ)]
      have hvalid := validToastPiece_compPieceDesc hG hacyc
        (G.pairwise_lt_compToastMinPieceList (2 * l) x.1) hspecM.1 hspecM.2.1
      obtain ⟨_, _, ⟨hlt, hV, _⟩, _⟩ := solvePiece_spec hΔ hV'ne hV' eΛ hvalid
      have hmap_eq : ((Finset.univ : Finset (Fin Δ)).val.map fun p ↦ c ⟨(x, f p), hf_inc p⟩) =
          ((Finset.univ : Finset (Fin Δ)).val.map fun p ↦
            eΛ.symm ⟨getNat (solvePiece Δ m vL eL
              (compPieceDesc G (2 * l) (G.compToastMinPieceList (2 * l) x.1))) (u * Δ + p.1),
              hlt ⟨u, hu⟩ p⟩) := by
        refine Multiset.map_congr rfl fun p _ ↦ ?_
        dsimp only [c, f]
        rw [hcompColorNat_eq x.2 hu ((getNat_eq_getElem hu).trans hxu) rfl]
        exact dite_eq_left (hlt ⟨u, hu⟩ p)
      rw [hmap_eq]; exact hV'sub (hV ⟨u, hu⟩)
    · have hadj : G.graph.toSimpleGraph.Adj x y := (G.graph.toSimpleGraph_adj).mpr ⟨hxy, e, hx, hy⟩
      obtain ⟨C, hC, hxC, hyC⟩ := hT.exists_mem_of_reachable hadj.reachable
      let L_C : List ℕ := sortDedupNat (C.toList.map Subtype.val)
      have hLC : L_C.Pairwise (· < ·) := pairwise_lt_sortDedupNat _
      have hLCV : ∀ z ∈ L_C, z ∈ G.V := by
        intro z hz
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp (mem_sortDedupNat.mp hz)
        exact v.2
      have hLC_finset : G.toVertexFinset L_C = C := by
        ext v
        simp only [G.mem_toVertexFinset, L_C, mem_sortDedupNat, List.mem_map, Finset.mem_toList]
        exact ⟨fun ⟨w, hw, heq⟩ ↦ (Subtype.ext heq) ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
      have hC_mem : G.toVertexFinset L_C ∈ G.compToastSet (2 * l) := hLC_finset.symm ▸ hC
      have hspecX := G.compToastMinPieceList_spec hG (2 * l) x.2
      have hspecY := G.compToastMinPieceList_spec hG (2 * l) y.2
      have hsubX : G.toVertexFinset (G.compToastMinPieceList (2 * l) x.1) ⊆ G.toVertexFinset L_C :=
        hLC_finset.symm ▸ hspecX.2.2.2 C hC hxC
      have hsubY : G.toVertexFinset (G.compToastMinPieceList (2 * l) y.1) ⊆ G.toVertexFinset L_C :=
        hLC_finset.symm ▸ hspecY.2.2.2 C hC hyC
      obtain ⟨jx, hjx, hxj⟩ := List.mem_iff_getElem.mp ((G.mem_toVertexFinset).mp hspecX.2.2.1)
      obtain ⟨jy, hjy, hyj⟩ := List.mem_iff_getElem.mp ((G.mem_toVertexFinset).mp hspecY.2.2.1)
      obtain ⟨ux, hux, hxu⟩ := List.mem_iff_getElem.mp
        ((G.mem_toVertexFinset).mp (hLC_finset.symm ▸ hxC))
      obtain ⟨uy, huy, hyu⟩ := List.mem_iff_getElem.mp
        ((G.mem_toVertexFinset).mp (hLC_finset.symm ▸ hyC))
      obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp (G.mem_incList.mpr ⟨x.2, e.2, hx⟩)
      obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp (G.mem_incList.mpr ⟨y.2, e.2, hy⟩)
      have hpΔ : p < Δ := length_incList G x.2 ▸ hp
      have hqΔ : q < Δ := length_incList G y.2 ▸ hq
      have hvalidC := validToastPiece_compPieceDesc hG hacyc hLC hLCV hC_mem
      obtain ⟨_, _, ⟨hltC, _, hEC⟩, _⟩ := solvePiece_spec hΔ hV'ne hV' eΛ hvalidC
      have hnestX := solvePiece_comp_nesting_eq hΔ hV'ne hV' eΛ hG hacyc
        (G.pairwise_lt_compToastMinPieceList (2 * l) x.1) hLC hspecX.1 hLCV hspecX.2.1 hC_mem hsubX
        hjx hux (((getNat_eq_getElem hjx).trans hxj).trans ((getNat_eq_getElem hux).trans hxu).symm)
        ⟨p, hpΔ⟩
      have hnestY := solvePiece_comp_nesting_eq hΔ hV'ne hV' eΛ hG hacyc
        (G.pairwise_lt_compToastMinPieceList (2 * l) y.1) hLC hspecY.1 hLCV hspecY.2.1 hC_mem hsubY
        hjy huy (((getNat_eq_getElem hjy).trans hyj).trans ((getNat_eq_getElem huy).trans hyu).symm)
        ⟨q, hqΔ⟩
      have hgp : getPort (compPieceDesc G (2 * l) L_C).2.1 ux p = some (uy, q) :=
        (getPort_compPieceDesc_iff G (2 * l) hLC hLCV hux hpΔ).mpr
          ⟨huy, hqΔ, fun h ↦ hxy (Subtype.ext (by
              rw [← hxu, ← getNat_eq_getElem hux, ← h, getNat_eq_getElem huy, hyu])),
            by rw [getNat_eq_getElem hux, hxu, getNat_eq_getElem huy, hyu,
              getNat_eq_getElem hp, hpe, getNat_eq_getElem hq, hqe]⟩
      have hcx : c ⟨(x, e), hx⟩ = eΛ.symm ⟨getNat (solvePiece Δ m vL eL
          (compPieceDesc G (2 * l) L_C)) (ux * Δ + p), hltC ⟨ux, hux⟩ ⟨p, hpΔ⟩⟩ := by
        dsimp only [c]
        rw [hcompColorNat_eq x.2 hjx ((getNat_eq_getElem hjx).trans hxj)
          (p := ⟨p, hpΔ⟩) ((getNat_eq_getElem hp).trans hpe), ← hnestX]
        exact dite_eq_left (hltC ⟨ux, hux⟩ ⟨p, hpΔ⟩)
      have hcy : c ⟨(y, e), hy⟩ = eΛ.symm ⟨getNat (solvePiece Δ m vL eL
          (compPieceDesc G (2 * l) L_C)) (uy * Δ + q), hltC ⟨uy, huy⟩ ⟨q, hqΔ⟩⟩ := by
        dsimp only [c]
        rw [hcompColorNat_eq y.2 hjy ((getNat_eq_getElem hjy).trans hyj)
          (p := ⟨q, hqΔ⟩) ((getNat_eq_getElem hq).trans hqe), ← hnestY]
        exact dite_eq_left (hltC ⟨uy, huy⟩ ⟨q, hqΔ⟩)
      rw [hcx, hcy]
      exact hEC ⟨ux, hux⟩ ⟨uy, huy⟩ ⟨p, hpΔ⟩ ⟨q, hqΔ⟩ hgp

end Papers.arxiv_2208_06689
