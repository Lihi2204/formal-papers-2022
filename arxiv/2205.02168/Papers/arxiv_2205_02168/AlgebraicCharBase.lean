module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.ProofSystems

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Pointer-Level Formulations and Multilinear Factoring Helpers (Section 6)

Shared foundations for the algebraic proof-system characterisations:
- Pointer-level formulations (`LinePtrFormulation`, `LonelyPtrFormulation`, `SoDPtrFormulation`)
  and bit-level `Formulation` bridges.
- Decision-tree leaf decomposition (`dtLeaves`), `unaryNormML`/`degML` bounds, and clause
  factoring (`factor_termML_by_clause`).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString

public section

/-- Pointer-level `EoL_L` / `SoL_L` formulation of a total search problem `R`: each node
`v : Fin L` has successor, predecessor, and solution decision trees (`main.tex:1002`). -/
public structure LinePtrFormulation {ι O : Type*} (R : TotalSearchProblem ι O)
    (L : ℕ) [NeZero L] (isEoL : Bool) where
  /-- Decision tree computing the successor pointer of each node. -/
  succ : Fin L → DecisionTree ι (Fin L)
  /-- Decision tree computing the predecessor pointer of each node. -/
  pred : Fin L → DecisionTree ι (Fin L)
  /-- Decision tree extracting a solution of `R` from a witness node. -/
  sol : Fin L → DecisionTree ι O
  /-- Soundness: every valid `EoL`/`SoL` solution maps to a valid `R`-solution. -/
  correct : ∀ (x : ι → Bool) (v : Fin L),
    let y : LineVar L → Bool := fun
      | (false, u, t) => bitOfNat (finBits L) ((succ u).eval x).val t
      | (true, u, t) => bitOfNat (finBits L) ((pred u).eval x).val t
    (if isEoL then eolRel y v else solRel y v) → R.rel x ((sol v).eval x)

/-- Depth of a pointer-level line formulation. -/
@[expose] public def LinePtrFormulation.HasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] {isEoL : Bool} (F : LinePtrFormulation R L isEoL) (d : ℕ) : Prop :=
  (∀ v, (F.succ v).depth ≤ d) ∧ (∀ v, (F.pred v).depth ≤ d) ∧ (∀ v, (F.sol v).depth ≤ d)

/-- Pointer-level `PPAD^{dt}(R)` complexity `min (⌈log₂ L⌉ + d)` (`main.tex:656, 981`). -/
@[expose] public noncomputable def ppadPtrComplexity {ι O : Type*}
    (R : TotalSearchProblem ι O) : ℕ :=
  sInf { c : ℕ | ∃ (L : ℕ) (_ : NeZero L) (d : ℕ) (F : LinePtrFormulation R L true),
    F.HasDepth d ∧ Nat.clog 2 L + d ≤ c }

/-- Pointer-level `PPADS^{dt}(R)` complexity `min (⌈log₂ L⌉ + d)` (`main.tex:656, 1103`). -/
@[expose] public noncomputable def ppadsPtrComplexity {ι O : Type*}
    (R : TotalSearchProblem ι O) : ℕ :=
  sInf { c : ℕ | ∃ (L : ℕ) (_ : NeZero L) (d : ℕ) (F : LinePtrFormulation R L false),
    F.HasDepth d ∧ Nat.clog 2 L + d ≤ c }

/-- Convert a pointer-level `EoL_L` formulation of depth `d` to a bit-level `Formulation` of the
same depth `d`. -/
public def LinePtrFormulation.toEoLFormulation {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] (F : LinePtrFormulation R L true) :
    Formulation R (eolProblem L) where
  f
    | (false, u, t) => (F.succ u).map fun w => bitOfNat (finBits L) w.val t
    | (true, u, t) => (F.pred u).map fun w => bitOfNat (finBits L) w.val t
  g := F.sol
  correct x v hv := by
    apply F.correct x v
    have hfun :
        (fun j : LineVar L =>
          (match j with
          | (false, u, t) =>
            (F.succ u).map fun (w : Fin L) => bitOfNat (finBits L) w.val t
          | (true, u, t) =>
            (F.pred u).map fun (w : Fin L) => bitOfNat (finBits L) w.val t).eval x) =
        fun
          | (false, u, t) => bitOfNat (finBits L) ((F.succ u).eval x).val t
          | (true, u, t) => bitOfNat (finBits L) ((F.pred u).eval x).val t := by
      funext ⟨isPred, u, t⟩
      cases isPred <;> simp [DecisionTree.eval_map]
    simp only [eolProblem_rel] at hv
    rw [hfun] at hv
    simpa using hv

public theorem LinePtrFormulation.toEoLFormulation_hasDepth {ι O : Type*}
    {R : TotalSearchProblem ι O} {L : ℕ} [NeZero L] {d : ℕ}
    (F : LinePtrFormulation R L true) (hd : F.HasDepth d) :
    F.toEoLFormulation.HasDepth d := by
  refine ⟨fun j => ?_, hd.2.2⟩
  rcases j with ⟨isPred, u, t⟩
  cases isPred <;> simp [LinePtrFormulation.toEoLFormulation, DecisionTree.depth_map, hd.1 u,
    hd.2.1 u]

/-- Convert a pointer-level `SoL_L` formulation of depth `d` to a bit-level `Formulation` of the
same depth `d`. -/
public def LinePtrFormulation.toSoLFormulation {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] (F : LinePtrFormulation R L false) :
    Formulation R (solProblem L) where
  f
    | (false, u, t) => (F.succ u).map fun w => bitOfNat (finBits L) w.val t
    | (true, u, t) => (F.pred u).map fun w => bitOfNat (finBits L) w.val t
  g := F.sol
  correct x v hv := by
    apply F.correct x v
    have hfun :
        (fun j : LineVar L =>
          (match j with
          | (false, u, t) =>
            (F.succ u).map fun (w : Fin L) => bitOfNat (finBits L) w.val t
          | (true, u, t) =>
            (F.pred u).map fun (w : Fin L) => bitOfNat (finBits L) w.val t).eval x) =
        fun
          | (false, u, t) => bitOfNat (finBits L) ((F.succ u).eval x).val t
          | (true, u, t) => bitOfNat (finBits L) ((F.pred u).eval x).val t := by
      funext ⟨isPred, u, t⟩
      cases isPred <;> simp [DecisionTree.eval_map]
    simp only [solProblem_rel] at hv
    rw [hfun] at hv
    simpa using hv

public theorem LinePtrFormulation.toSoLFormulation_hasDepth {ι O : Type*}
    {R : TotalSearchProblem ι O} {L : ℕ} [NeZero L] {d : ℕ}
    (F : LinePtrFormulation R L false) (hd : F.HasDepth d) :
    F.toSoLFormulation.HasDepth d := by
  refine ⟨fun j => ?_, hd.2.2⟩
  rcases j with ⟨isPred, u, t⟩
  cases isPred <;> simp [LinePtrFormulation.toSoLFormulation, DecisionTree.depth_map, hd.1 u,
    hd.2.1 u]

/-- Combine `k` Boolean decision trees into a single vector-valued decision tree of depth
`≤ ∑ depth`. -/
public def dtCombineBits {ι : Type*} :
    ∀ {k : ℕ}, (Fin k → DecisionTree ι Bool) → DecisionTree ι (Fin k → Bool)
  | 0, _ => DecisionTree.leaf Fin.elim0
  | _ + 1, ts =>
    (ts 0).bind fun b0 =>
      (dtCombineBits (fun i => ts i.succ)).map fun rest => Fin.cons b0 rest

public theorem eval_dtCombineBits {ι : Type*} :
    ∀ {k : ℕ} (ts : Fin k → DecisionTree ι Bool) (x : ι → Bool),
      (dtCombineBits ts).eval x = fun i => (ts i).eval x
  | 0, _, _ => funext fun i => Fin.elim0 i
  | _ + 1, ts, x => by
    simp only [dtCombineBits, DecisionTree.eval_bind, DecisionTree.eval_map]
    rw [eval_dtCombineBits]
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

public theorem depth_dtCombineBits_le {ι : Type*} :
    ∀ {k : ℕ} (ts : Fin k → DecisionTree ι Bool) {d : ℕ},
      (∀ i, (ts i).depth ≤ d) → (dtCombineBits ts).depth ≤ k * d
  | 0, _, _, _ => by simp [dtCombineBits, DecisionTree.depth_leaf]
  | k + 1, ts, d, hd => by
    simp only [dtCombineBits]
    refine le_trans (DecisionTree.depth_bind_le _ _ (d := k * d) fun _ => ?_) ?_
    · rw [DecisionTree.depth_map]
      exact depth_dtCombineBits_le (fun i => ts i.succ) (fun i => hd i.succ)
    · have h0 := hd 0
      have : (k + 1) * d = d + k * d := by ring
      omega

private theorem decodeFin_bitOfNat_decodeFin {L : ℕ} [NeZero L] (b : Fin (finBits L) → Bool) :
    decodeFin L (bitOfNat (finBits L) (decodeFin L b).val) = decodeFin L b := by
  set d := decodeFin L b
  have hlt : d.val < 2 ^ finBits L :=
    lt_of_lt_of_le d.isLt (le_two_pow_finBits L)
  have h1 : decodeNat (bitOfNat (finBits L) d.val) = d.val :=
    decodeNat_bitOfNat hlt
  have h2 : d.val < L := d.isLt
  change (if h : decodeNat (bitOfNat (finBits L) d.val) < L then
      ⟨decodeNat (bitOfNat (finBits L) d.val), h⟩ else 0) = d
  simp only [h1, h2, ↓reduceDIte, Fin.eta]

/-- Convert a bit-level `EoL_L` formulation of depth `d` into a pointer-level `EoL_L` formulation
of depth `≤ max d (d * finBits L)`. -/
public def ofEoLFormulation {ι O : Type*} {R : TotalSearchProblem ι O} {L : ℕ} [NeZero L]
    (F : Formulation R (eolProblem L)) : LinePtrFormulation R L true where
  succ u := (dtCombineBits fun t => F.f (false, u, t)).map (decodeFin L)
  pred u := (dtCombineBits fun t => F.f (true, u, t)).map (decodeFin L)
  sol := F.g
  correct x v hv := by
    apply F.correct x v
    have hsucc : ∀ u, lineSucc (fun j => (F.f j).eval x) u =
        lineSucc (fun
          | (false, w, t) =>
            bitOfNat (finBits L) (((dtCombineBits fun t => F.f (false, w, t)).map
              (decodeFin L)).eval x).val t
          | (true, w, t) =>
            bitOfNat (finBits L) (((dtCombineBits fun t => F.f (true, w, t)).map
              (decodeFin L)).eval x).val t) u := by
      intro u
      simp only [lineSucc_eq_decodeFin, DecisionTree.eval_map, eval_dtCombineBits]
      exact (decodeFin_bitOfNat_decodeFin _).symm
    have hpred : ∀ u, linePred (fun j => (F.f j).eval x) u =
        linePred (fun
          | (false, w, t) =>
            bitOfNat (finBits L) (((dtCombineBits fun t => F.f (false, w, t)).map
              (decodeFin L)).eval x).val t
          | (true, w, t) =>
            bitOfNat (finBits L) (((dtCombineBits fun t => F.f (true, w, t)).map
              (decodeFin L)).eval x).val t) u := by
      intro u
      simp only [linePred_eq_decodeFin, DecisionTree.eval_map, eval_dtCombineBits]
      exact (decodeFin_bitOfNat_decodeFin _).symm
    simpa [eolProblem_rel, eolRel_iff, solRel_iff, lineProperSink_iff, lineProperSource_iff,
      lineHasOut_iff, lineHasIn_iff,
      hsucc, hpred] using hv

public theorem ofEoLFormulation_hasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] {d : ℕ} (F : Formulation R (eolProblem L)) (hd : F.HasDepth d) :
    (ofEoLFormulation F).HasDepth (max d (finBits L * d)) := by
  refine ⟨fun u => ?_, fun u => ?_, fun v => le_trans (hd.2 v) (le_max_left _ _)⟩
  · rw [ofEoLFormulation, DecisionTree.depth_map]
    exact le_trans (depth_dtCombineBits_le _ fun t => hd.1 (false, u, t)) (le_max_right _ _)
  · rw [ofEoLFormulation, DecisionTree.depth_map]
    exact le_trans (depth_dtCombineBits_le _ fun t => hd.1 (true, u, t)) (le_max_right _ _)

/-- Convert a bit-level `SoL_L` formulation of depth `d` into a pointer-level `SoL_L` formulation
of depth `≤ max d (finBits L * d)`. -/
public def ofSoLFormulation {ι O : Type*} {R : TotalSearchProblem ι O} {L : ℕ} [NeZero L]
    (F : Formulation R (solProblem L)) : LinePtrFormulation R L false where
  succ u := (dtCombineBits fun t => F.f (false, u, t)).map (decodeFin L)
  pred u := (dtCombineBits fun t => F.f (true, u, t)).map (decodeFin L)
  sol := F.g
  correct x v hv := by
    apply F.correct x v
    have hsucc : ∀ u, lineSucc (fun j => (F.f j).eval x) u =
        lineSucc (fun
          | (false, w, t) =>
            bitOfNat (finBits L) (((dtCombineBits fun t => F.f (false, w, t)).map
              (decodeFin L)).eval x).val t
          | (true, w, t) =>
            bitOfNat (finBits L) (((dtCombineBits fun t => F.f (true, w, t)).map
              (decodeFin L)).eval x).val t) u := by
      intro u
      simp only [lineSucc_eq_decodeFin, DecisionTree.eval_map, eval_dtCombineBits]
      exact (decodeFin_bitOfNat_decodeFin _).symm
    have hpred : ∀ u, linePred (fun j => (F.f j).eval x) u =
        linePred (fun
          | (false, w, t) =>
            bitOfNat (finBits L) (((dtCombineBits fun t => F.f (false, w, t)).map
              (decodeFin L)).eval x).val t
          | (true, w, t) =>
            bitOfNat (finBits L) (((dtCombineBits fun t => F.f (true, w, t)).map
              (decodeFin L)).eval x).val t) u := by
      intro u
      simp only [linePred_eq_decodeFin, DecisionTree.eval_map, eval_dtCombineBits]
      exact (decodeFin_bitOfNat_decodeFin _).symm
    simpa [solProblem_rel, solRel_iff, lineProperSink_iff, lineHasOut_iff, lineHasIn_iff, hsucc,
      hpred] using hv

public theorem ofSoLFormulation_hasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] {d : ℕ} (F : Formulation R (solProblem L)) (hd : F.HasDepth d) :
    (ofSoLFormulation F).HasDepth (max d (finBits L * d)) := by
  refine ⟨fun u => ?_, fun u => ?_, fun v => le_trans (hd.2 v) (le_max_left _ _)⟩
  · rw [ofSoLFormulation, DecisionTree.depth_map]
    exact le_trans (depth_dtCombineBits_le _ fun t => hd.1 (false, u, t)) (le_max_right _ _)
  · rw [ofSoLFormulation, DecisionTree.depth_map]
    exact le_trans (depth_dtCombineBits_le _ fun t => hd.1 (true, u, t)) (le_max_right _ _)

/-- Pointer-level `Lonely_{2L}` formulation (`PPA^{dt}`). -/
public structure LonelyPtrFormulation {ι O : Type*} (R : TotalSearchProblem ι O)
    (L : ℕ) [NeZero L] where
  /-- Decision tree computing the partner pointer of each node. -/
  ptr : Fin (2 * L) → DecisionTree ι (Fin (2 * L))
  /-- Decision tree extracting a solution of `R` from a lonely node. -/
  sol : Fin (2 * L) → DecisionTree ι O
  /-- Soundness: every `Lonely` solution maps to a valid `R`-solution. -/
  correct : ∀ (x : ι → Bool) (v : Fin (2 * L)),
    let y : LonelyVar L → Bool := fun (u, t) =>
      bitOfNat (finBits (2 * L)) ((ptr u).eval x).val t
    lonelyRel y v → R.rel x ((sol v).eval x)

/-- Depth bound for a pointer-level `Lonely_{2L}` formulation. -/
@[expose] public def LonelyPtrFormulation.HasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] (F : LonelyPtrFormulation R L) (d : ℕ) : Prop :=
  (∀ v, (F.ptr v).depth ≤ d) ∧ (∀ v, (F.sol v).depth ≤ d)

/-- Convert a bit-level `Lonely_{2L}` formulation into a pointer-level one. -/
public def ofLonelyFormulation {ι O : Type*} {R : TotalSearchProblem ι O} {L : ℕ} [NeZero L]
    (F : Formulation R (lonelyProblem L)) : LonelyPtrFormulation R L :=
  have : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
  { ptr := fun u => (dtCombineBits fun t => F.f (u, t)).map (decodeFin (2 * L))
    sol := F.g
    correct := fun x v hv => by
      apply F.correct x v
      have hptr : ∀ u, lonelyPtr (fun j => (F.f j).eval x) u =
          lonelyPtr (fun (w, t) =>
            bitOfNat (finBits (2 * L)) (((dtCombineBits fun t => F.f (w, t)).map
              (decodeFin (2 * L))).eval x).val t) u := by
        intro u
        simp only [lonelyPtr_eq_decodeFin, DecisionTree.eval_map, eval_dtCombineBits]
        exact (decodeFin_bitOfNat_decodeFin _).symm
      simpa [lonelyProblem_rel, lonelyRel_iff, lonelyPaired_iff, hptr] using hv }

public theorem ofLonelyFormulation_hasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] {d : ℕ} (F : Formulation R (lonelyProblem L)) (hd : F.HasDepth d) :
    (ofLonelyFormulation F).HasDepth (max d (finBits (2 * L) * d)) := by
  refine ⟨fun u => ?_, fun v => le_trans (hd.2 v) (le_max_left _ _)⟩
  rw [ofLonelyFormulation, DecisionTree.depth_map]
  exact le_trans (depth_dtCombineBits_le _ fun t => hd.1 (u, t)) (le_max_right _ _)

/-- Pointer-level `SoD_L` formulation (`PLS^{dt}`). -/
public structure SoDPtrFormulation {ι O : Type*} (R : TotalSearchProblem ι O)
    (L : ℕ) [NeZero L] where
  /-- Decision tree computing the optional successor pointer of each grid node. -/
  succ : Fin L × Fin L → DecisionTree ι (Option (Fin L))
  /-- Decision tree extracting a solution of `R` from a sink node. -/
  sol : Fin L × Fin L → DecisionTree ι O
  /-- Soundness: every `SoD` sink maps to a valid `R`-solution. -/
  correct : ∀ (x : ι → Bool) (u : Fin L × Fin L),
    let y : SoDVar L → Bool := fun (w, t) => encodeOpt L (ptrBits L) ((succ w).eval x) t
    sodRel y u → R.rel x ((sol u).eval x)

/-- Depth bound for a pointer-level `SoD_L` formulation. -/
@[expose] public def SoDPtrFormulation.HasDepth {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] (F : SoDPtrFormulation R L) (d : ℕ) : Prop :=
  (∀ u, (F.succ u).depth ≤ d) ∧ (∀ u, (F.sol u).depth ≤ d)

/-- Convert a pointer-level `SoD_L` formulation of depth `d` into a bit-level `Formulation` of the
same depth `d`. -/
public def SoDPtrFormulation.toSoDFormulation {ι O : Type*} {R : TotalSearchProblem ι O}
    {L : ℕ} [NeZero L] (F : SoDPtrFormulation R L) :
    Formulation R (sodProblem L) where
  f := fun (u, t) => (F.succ u).map fun o => encodeOpt L (ptrBits L) o t
  g := F.sol
  correct x u hu := by
    apply F.correct x u
    simpa [sodProblem_rel, DecisionTree.eval_map] using hu

public theorem SoDPtrFormulation.toSoDFormulation_hasDepth {ι O : Type*}
    {R : TotalSearchProblem ι O} {L : ℕ} [NeZero L] {d : ℕ}
    (F : SoDPtrFormulation R L) (hd : F.HasDepth d) :
    F.toSoDFormulation.HasDepth d := by
  refine ⟨fun j => ?_, hd.2⟩
  rcases j with ⟨u, t⟩
  simp [SoDPtrFormulation.toSoDFormulation, DecisionTree.depth_map, hd.1 u]

/-! ## Decision-tree leaf decomposition and multilinear polynomial factoring -/

/-- List of `(path, leafValue)` pairs of a decision tree. -/
@[expose] public def dtLeaves {V α : Type*} : DecisionTree V α → List (List (Literal V) × α)
  | DecisionTree.leaf a => [([], a)]
  | DecisionTree.node v l r =>
    (dtLeaves l).map (fun p => ((v, false) :: p.1, p.2)) ++
    (dtLeaves r).map (fun p => ((v, true) :: p.1, p.2))

public theorem dtLeaves_leaf {V α : Type*} (a : α) :
    dtLeaves (V := V) (DecisionTree.leaf a) = [([], a)] := rfl

public theorem dtLeaves_node {V α : Type*} (v : V) (l r : DecisionTree V α) :
    dtLeaves (DecisionTree.node v l r) =
      (dtLeaves l).map (fun p => ((v, false) :: p.1, p.2)) ++
      (dtLeaves r).map (fun p => ((v, true) :: p.1, p.2)) := rfl

public theorem dtLeaves_length_le {V α : Type*} (T : DecisionTree V α) :
    (dtLeaves T).length ≤ 2 ^ T.depth := by
  induction T with
  | leaf a => simp [dtLeaves, DecisionTree.depth_leaf]
  | node v l r ihl ihr =>
    simp only [dtLeaves, List.length_append, List.length_map, DecisionTree.depth_node, pow_succ]
    have h1 : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have h2 : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega

public theorem dtLeaves_path_length_le {V α : Type*} (T : DecisionTree V α)
    {p : List (Literal V) × α} (hp : p ∈ dtLeaves T) :
    p.1.length ≤ T.depth := by
  induction T generalizing p with
  | leaf a =>
    simp only [dtLeaves, List.mem_singleton] at hp
    subst hp; simp [DecisionTree.depth_leaf]
  | node v l r ihl ihr =>
    simp only [dtLeaves, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have := ihl hq
      simp only [List.length_cons, DecisionTree.depth_node]
      omega
    · have := ihr hq
      simp only [List.length_cons, DecisionTree.depth_node]
      omega

public theorem dtLeaves_eval_eq_of_sat {V α : Type*} (T : DecisionTree V α)
    {p : List (Literal V) × α} (hp : p ∈ dtLeaves T) {x : V → Bool}
    (hsat : ∀ l ∈ p.1, Literal.eval x l = true) :
    T.eval x = p.2 := by
  induction T generalizing p with
  | leaf a =>
    simp only [dtLeaves, List.mem_singleton] at hp
    subst hp; rfl
  | node v l r ihl ihr =>
    simp only [dtLeaves, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · dsimp only at hsat ⊢
      have hv := hsat (v, false) List.mem_cons_self
      simp only [Literal.eval, beq_false, Bool.not_eq_true'] at hv
      rw [DecisionTree.eval_node, hv]
      exact ihl hq (fun lit hlit => hsat lit (List.mem_cons_of_mem _ hlit))
    · dsimp only at hsat ⊢
      have hv := hsat (v, true) List.mem_cons_self
      simp only [Literal.eval, beq_true] at hv
      rw [DecisionTree.eval_node, hv]
      exact ihr hq (fun lit hlit => hsat lit (List.mem_cons_of_mem _ hlit))

public theorem evalML_dtLeaves_sum {V α R : Type*} [DecidableEq V] [CommRing R]
    (T : DecisionTree V α) (w : α → R) (x : V → Bool) :
    evalML ((dtLeaves T).map fun p => (w p.2) • termML (R := R) p.1).sum x = w (T.eval x) := by
  have hsmul : ∀ (c : R) (p : MLPoly V R), evalML (c • p) x = c * evalML p x := by
    intro c p
    simp only [evalML_eq_sum]
    rw [Finsupp.sum_smul_index' (by intro _; simp)]
    simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  have hlist : ∀ L : List (MLPoly V R), evalML L.sum x = (L.map fun p => evalML p x).sum := by
    intro L
    induction L with
    | nil => simp [evalML_zero]
    | cons a tl ih => simp [evalML_add, ih]
  rw [hlist, List.map_map]
  induction T with
  | leaf a => simp [dtLeaves, hsmul, evalML_termML]
  | node v l r ihl ihr =>
    simp only [dtLeaves, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      hsmul, evalML_termML, List.mem_cons, forall_eq_or_imp, DecisionTree.eval_node] at ihl ihr ⊢
    cases hx : x v
    · have hfalse : ∀ (L : List (List (Literal V) × α)),
          (L.map fun p => w p.2 * if Literal.eval x (v, false) = true ∧
            ∀ a ∈ p.1, Literal.eval x a = true then (1 : R) else 0).sum =
          (L.map fun p => w p.2 * if ∀ a ∈ p.1, Literal.eval x a = true then 1 else 0).sum := by
        intro L; congr 1
        refine List.map_congr_left fun p _ => by
          simp only [Literal.eval, hx, beq_self_eq_true, true_and]
          rfl
      have htrue : ∀ (L : List (List (Literal V) × α)),
          (L.map fun p => w p.2 * if Literal.eval x (v, true) = true ∧
            ∀ a ∈ p.1, Literal.eval x a = true then (1 : R) else 0).sum = 0 := by
        intro L
        induction L with
        | nil => simp
        | cons a tl _ => simp [Literal.eval, hx]
      rw [hfalse, htrue, add_zero]
      exact ihl
    · have hfalse : ∀ (L : List (List (Literal V) × α)),
          (L.map fun p => w p.2 * if Literal.eval x (v, false) = true ∧
            ∀ a ∈ p.1, Literal.eval x a = true then (1 : R) else 0).sum = 0 := by
        intro L
        induction L with
        | nil => simp
        | cons a tl _ => simp [Literal.eval, hx]
      have htrue : ∀ (L : List (List (Literal V) × α)),
          (L.map fun p => w p.2 * if Literal.eval x (v, true) = true ∧
            ∀ a ∈ p.1, Literal.eval x a = true then (1 : R) else 0).sum =
          (L.map fun p => w p.2 * if ∀ a ∈ p.1, Literal.eval x a = true then 1 else 0).sum := by
        intro L; congr 1
        refine List.map_congr_left fun p _ => by
          simp only [Literal.eval, hx, beq_self_eq_true, true_and]
          rfl
      rw [hfalse, htrue, zero_add]
      exact ihr

/-- Basic `unaryNormML` properties (`0`, add, sub, neg, smul, `termML`, `mulML`). -/
public theorem unaryNormML_zero {V : Type*} : unaryNormML (0 : MLPoly V ℤ) = 0 := by
  simp [unaryNormML_eq_sum]

public theorem unaryNormML_single {V : Type*} (S : Finset V) (c : ℤ) :
    unaryNormML (Finsupp.single S c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [unaryNormML_eq_sum]
  · simp [unaryNormML_eq_sum, Finsupp.support_single, hc]

public theorem unaryNormML_add_le {V : Type*} (p q : MLPoly V ℤ) :
    unaryNormML (p + q) ≤ unaryNormML p + unaryNormML q := by
  classical
  simp only [unaryNormML_eq_sum]
  have hsub : (p + q).support ⊆ p.support ∪ q.support := Finsupp.support_add
  calc ∑ S ∈ (p + q).support, ((p + q) S).natAbs
      ≤ ∑ S ∈ p.support ∪ q.support, ((p + q) S).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ S ∈ p.support ∪ q.support, ((p S).natAbs + (q S).natAbs) :=
        Finset.sum_le_sum fun S _ => Int.natAbs_add_le (p S) (q S)
    _ = (∑ S ∈ p.support ∪ q.support, (p S).natAbs) +
        (∑ S ∈ p.support ∪ q.support, (q S).natAbs) := Finset.sum_add_distrib
    _ = (∑ S ∈ p.support, (p S).natAbs) + (∑ S ∈ q.support, (q S).natAbs) := by
        congr 1
        · symm; refine Finset.sum_subset Finset.subset_union_left fun S _ hnot => ?_
          simp [Finsupp.notMem_support_iff.mp hnot]
        · symm; refine Finset.sum_subset Finset.subset_union_right fun S _ hnot => ?_
          simp [Finsupp.notMem_support_iff.mp hnot]

public theorem unaryNormML_neg {V : Type*} (p : MLPoly V ℤ) :
    unaryNormML (-p) = unaryNormML p := by
  simp only [unaryNormML_eq_sum]
  rw [Finsupp.support_neg]
  refine Finset.sum_congr rfl fun S _ => by simp

public theorem unaryNormML_sub_le {V : Type*} (p q : MLPoly V ℤ) :
    unaryNormML (p - q) ≤ unaryNormML p + unaryNormML q := by
  rw [sub_eq_add_neg, ← unaryNormML_neg q]
  exact unaryNormML_add_le p (-q)

public theorem unaryNormML_smul {V : Type*} (c : ℤ) (p : MLPoly V ℤ) :
    unaryNormML (c • p) = c.natAbs * unaryNormML p := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [unaryNormML_eq_sum]
  · simp only [unaryNormML_eq_sum]
    rw [Finset.mul_sum]
    have hsupp : (c • p).support = p.support := by
      ext S; simp [Finsupp.mem_support_iff, hc]
    rw [hsupp]
    refine Finset.sum_congr rfl fun S _ => by simp [Int.natAbs_mul]

public theorem unaryNormML_finset_sum_le {V ι : Type*} (s : Finset ι) (f : ι → MLPoly V ℤ) :
    unaryNormML (∑ i ∈ s, f i) ≤ ∑ i ∈ s, unaryNormML (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unaryNormML_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (unaryNormML_add_le _ _) (Nat.add_le_add_left ih _)

public theorem unaryNormML_list_sum_le {V : Type*} (L : List (MLPoly V ℤ)) :
    unaryNormML L.sum ≤ (L.map unaryNormML).sum := by
  induction L with
  | nil => simp [unaryNormML_zero]
  | cons a tl ih =>
    simp only [List.sum_cons, List.map_cons]
    exact le_trans (unaryNormML_add_le _ _) (Nat.add_le_add_left ih _)

public theorem unaryNormML_mulML_single_le {V : Type*} [DecidableEq V]
    (U : Finset V) (p : MLPoly V ℤ) :
    unaryNormML (mulML (Finsupp.single U 1) p) ≤ unaryNormML p := by
  classical
  have heq : mulML (Finsupp.single U 1) p =
      ∑ T ∈ p.support, Finsupp.single (U ∪ T) (p T) := by
    simp only [mulML_eq_sum]
    rw [Finsupp.sum_single_index (by simp)]
    simp [Finsupp.sum]
  rw [heq]
  refine le_trans (unaryNormML_finset_sum_le _ _) ?_
  conv_rhs => rw [unaryNormML_eq_sum]
  refine Finset.sum_le_sum fun T _ => by rw [unaryNormML_single]

public theorem unaryNormML_termML_le {V : Type*} [DecidableEq V] (t : List (Literal V)) :
    unaryNormML (termML t) ≤ 2 ^ t.length := by
  induction t with
  | nil => simp [termML_nil, unaryNormML_single]
  | cons l ls ih =>
    simp only [termML_cons, List.length_cons, pow_succ, Nat.mul_comm _ 2]
    simp only [litML_eq_ite]
    split_ifs
    · have h1 := unaryNormML_mulML_single_le {l.1} (termML ls)
      omega
    · have hsub : mulML (Finsupp.single ∅ (1 : ℤ) - Finsupp.single {l.1} 1) (termML ls) =
          termML ls - mulML (Finsupp.single {l.1} 1) (termML ls) := by
        apply eq_of_evalML_eq; intro x
        rw [evalML_mulML, evalML_sub, evalML_sub, evalML_single, evalML_mulML, evalML_single]
        simp [sub_mul]
      rw [hsub]
      have h1 := unaryNormML_sub_le (termML ls) (mulML (Finsupp.single {l.1} 1) (termML ls))
      have h2 := unaryNormML_mulML_single_le {l.1} (termML ls)
      omega

public theorem mulML_add_left {V R : Type*} [DecidableEq V] [CommRing R]
    (p q r : MLPoly V R) :
    mulML (p + q) r = mulML p r + mulML q r := by
  apply eq_of_evalML_eq; intro x
  simp [evalML_mulML, evalML_add, add_mul]

public theorem mulML_sub_left {V R : Type*} [DecidableEq V] [CommRing R]
    (p q r : MLPoly V R) :
    mulML (p - q) r = mulML p r - mulML q r := by
  apply eq_of_evalML_eq; intro x
  simp [evalML_mulML, evalML_sub, sub_mul]

public theorem mulML_smul_left {V R : Type*} [DecidableEq V] [CommRing R]
    (c : R) (p q : MLPoly V R) :
    mulML (c • p) q = c • mulML p q := by
  apply eq_of_evalML_eq; intro x
  have hsmul : ∀ (a : R) (r : MLPoly V R), evalML (a • r) x = a * evalML r x := by
    intro a r; simp only [evalML_eq_sum]
    rw [Finsupp.sum_smul_index' (by intro _; simp)]
    simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [evalML_mulML, hsmul, hsmul, evalML_mulML, mul_assoc]

public theorem mulML_zero_left {V R : Type*} [DecidableEq V] [CommRing R]
    (q : MLPoly V R) : mulML (0 : MLPoly V R) q = 0 := by
  apply eq_of_evalML_eq; intro x; simp [evalML_mulML, evalML_zero]

public theorem mulML_finset_sum_left {V R ι : Type*} [DecidableEq V] [CommRing R]
    (s : Finset ι) (f : ι → MLPoly V R) (q : MLPoly V R) :
    mulML (∑ i ∈ s, f i) q = ∑ i ∈ s, mulML (f i) q := by
  apply eq_of_evalML_eq; intro x
  simp [evalML_mulML, evalML_sum, Finset.sum_mul]

public theorem mulML_list_sum_left {V R : Type*} [DecidableEq V] [CommRing R]
    (L : List (MLPoly V R)) (q : MLPoly V R) :
    mulML L.sum q = (L.map fun p => mulML p q).sum := by
  induction L with
  | nil => simp [mulML_zero_left]
  | cons a tl ih => simp [mulML_add_left, ih]

public theorem degML_add_le {V R : Type*} [AddCommMonoid R] (p q : MLPoly V R) :
    degML (p + q) ≤ max (degML p) (degML q) := by
  classical
  rw [degML_le_iff]
  intro S hS
  rcases Finset.mem_union.mp (Finsupp.support_add hS) with h | h
  · exact le_trans (degML_le_iff.mp le_rfl S h) (le_max_left _ _)
  · exact le_trans (degML_le_iff.mp le_rfl S h) (le_max_right _ _)

public theorem degML_smul_le {V R : Type*} [Semiring R] (c : R) (p : MLPoly V R) :
    degML (c • p) ≤ degML p := by
  rw [degML_le_iff]
  intro S hS
  exact degML_le_iff.mp le_rfl S (Finsupp.support_smul hS)

public theorem degML_finset_sum_le {V R ι : Type*} [AddCommMonoid R]
    (s : Finset ι) (f : ι → MLPoly V R) (d : ℕ) (h : ∀ i ∈ s, degML (f i) ≤ d) :
    degML (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degML_eq_sup]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (degML_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

public theorem degML_list_sum_le {V R : Type*} [AddCommMonoid R]
    (L : List (MLPoly V R)) (d : ℕ) (h : ∀ p ∈ L, degML p ≤ d) :
    degML L.sum ≤ d := by
  induction L with
  | nil => simp [degML_eq_sup]
  | cons a tl ih =>
    simp only [List.sum_cons]
    exact le_trans (degML_add_le _ _)
      (max_le (h a List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem a hq)))

/-- Factoring lemma (`main.tex:1022`): if every assignment satisfying `path` falsifies clause `c`
(with `c.Nodup`), then either `path` is unsatisfiable (`termML path = 0`) or there exists a
sublist `rem` of `path` with `mulML (termML rem) (clauseNegML c) = termML path` and
`rem.length + c.length ≤ path.length`. -/
public theorem factor_termML_by_clause {V R : Type*} [DecidableEq V] [CommRing R]
    (path : List (Literal V)) (c : Clause V) (hc_nd : c.Nodup)
    (himp : ∀ x : V → Bool, (∀ l ∈ path, Literal.eval x l = true) → c.eval x = false) :
    termML (R := R) path = 0 ∨
    ∃ rem : List (Literal V),
      mulML (termML (R := R) rem) (clauseNegML (R := R) c) = termML (R := R) path ∧
      rem.length + c.length ≤ path.length := by
  by_cases hcons : ∀ v : V, ¬ ((v, true) ∈ path ∧ (v, false) ∈ path)
  · right
    have hall_neg : ∀ l ∈ c, l.negate ∈ path := by
      intro l hl
      by_contra hnot
      let x : V → Bool := fun v => if v = l.1 then l.2 else decide ((v, true) ∈ path)
      have hsat_path : ∀ l' ∈ path, Literal.eval x l' = true := by
        intro l' hl'
        by_cases hv : l'.1 = l.1
        · rcases l with ⟨vl, bl⟩; rcases l' with ⟨vl', bl'⟩
          dsimp at hv; subst hv
          cases bl <;> cases bl'
          · simp [Literal.eval, x]
          · exfalso; exact hnot hl'
          · exfalso; exact hnot hl'
          · simp [Literal.eval, x]
        · rcases l' with ⟨vl', bl'⟩
          cases bl'
          · have hnt : (vl', true) ∉ path := fun ht => hcons vl' ⟨ht, hl'⟩
            simp [Literal.eval, x, hv, hnt]
          · simp [Literal.eval, x, hv, hl']
      have hcf := himp x hsat_path
      have hct : c.eval x = true :=
        (Clause.eval_eq_true_iff x c).mpr ⟨l, hl, by simp [x]⟩
      rw [hcf] at hct
      exact Bool.false_ne_true hct
    let pd := path.dedup
    let rem := pd.filter fun l => decide (l ∉ c.map Std.Sat.Literal.negate)
    refine ⟨rem, ?_, ?_⟩
    · apply eq_of_evalML_eq; intro x
      rw [evalML_mulML, evalML_termML, evalML_clauseNegML, evalML_termML]
      have hiff : ((∀ l ∈ rem, Literal.eval x l = true) ∧ c.eval x = false) ↔
          (∀ l ∈ path, Literal.eval x l = true) := by
        constructor
        · rintro ⟨hrem, hcf⟩ l hl
          by_cases hneg : l ∈ c.map Std.Sat.Literal.negate
          · rcases List.mem_map.mp hneg with ⟨l₀, hl₀, rfl⟩
            rw [Literal.eval_negate, Bool.not_eq_true']
            by_contra hlt; simp only [Bool.not_eq_false] at hlt
            have hct : c.eval x = true :=
              (Clause.eval_eq_true_iff x c).mpr ⟨l₀, hl₀, (Literal.eval_eq_true_iff x l₀).mp hlt⟩
            rw [hcf] at hct; exact Bool.false_ne_true hct
          · exact hrem l (List.mem_filter.mpr ⟨List.mem_dedup.mpr hl, decide_eq_true hneg⟩)
        · intro hsat
          refine ⟨fun l hl => hsat l (List.mem_dedup.mp (List.mem_filter.mp hl).1), himp x hsat⟩
      by_cases hsat : ∀ l ∈ path, Literal.eval x l = true
      · obtain ⟨h1, h2⟩ := hiff.mpr hsat
        rw [ite_eq_left_iff.mpr (fun h => (h h1).elim),
          ite_eq_left_iff.mpr (fun h => (h hsat).elim), h2]
        simp
      · by_cases h1 : ∀ l ∈ rem, Literal.eval x l = true
        · have hct : c.eval x = true := by
            by_contra hcf; simp only [Bool.not_eq_true] at hcf
            exact hsat (hiff.mp ⟨h1, hcf⟩)
          rw [hct, ite_eq_right_iff.mpr (fun h => (hsat h).elim)]
          simp
        · rw [ite_eq_right_iff.mpr (fun h => (h1 h).elim),
            ite_eq_right_iff.mpr (fun h => (hsat h).elim)]
          simp
    · have hc_neg_nd : (c.map Std.Sat.Literal.negate).Nodup := by
        refine hc_nd.map fun a b hab => ?_
        rcases a with ⟨va, ba⟩; rcases b with ⟨vb, bb⟩
        simp only [Std.Sat.Literal.negate, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, hb⟩
        cases ba <;> cases bb <;> simp_all
      have hsub : (c.map Std.Sat.Literal.negate).toFinset ⊆ pd.toFinset := by
        intro l hl
        rcases List.mem_map.mp (List.mem_toFinset.mp hl) with ⟨l₀, hl₀, rfl⟩
        exact List.mem_toFinset.mpr (List.mem_dedup.mpr (hall_neg l₀ hl₀))
      have hrem_fin : rem.toFinset = pd.toFinset \ (c.map Std.Sat.Literal.negate).toFinset := by
        ext l; simp [rem, Finset.mem_sdiff, List.mem_toFinset]
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      have hrem_card : rem.toFinset.card = rem.length :=
        List.toFinset_card_of_nodup ((List.nodup_dedup path).filter _)
      have hpd_card : pd.toFinset.card = path.dedup.length :=
        List.toFinset_card_of_nodup (List.nodup_dedup path)
      rw [← hrem_fin, hrem_card, List.toFinset_card_of_nodup hc_neg_nd, hpd_card,
        List.length_map] at hcard
      have hpd_le : path.dedup.length ≤ path.length :=
        List.Sublist.length_le (List.dedup_sublist path)
      omega
  · left
    push Not at hcons
    rcases hcons with ⟨v, hvt, hvf⟩
    apply eq_of_evalML_eq; intro x
    rw [evalML_termML, evalML_zero]
    have hnot : ¬ ∀ l ∈ path, Literal.eval x l = true := by
      intro hsat
      have h1 := hsat (v, true) hvt
      have h2 := hsat (v, false) hvf
      cases hx : x v <;> simp [Literal.eval, hx] at h1 h2
    simp only [hnot, ↓reduceIte]


end

end Papers.arxiv_2205_02168
