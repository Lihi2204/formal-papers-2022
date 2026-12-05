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

public import Papers.arxiv_2208_12543.XSLPMachineSim
public import Papers.arxiv_2208_12543.XSLPMachineConon
public import Papers.arxiv_2208_12543.ListColoringTD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward Direction Core: Logspace Step Function for the `BinCSPTD` AROSM

Defines the elimination-forest candidate lists, subtree weights, weighted-median splitters,
register carrier `FwdReg`, and the `ComputableInLogSpace` transition function `fwdStep` for the
unconditionally sound finite-state AROSM deciding `BinCSPTD`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### `ComputableInLogSpace` builders for `AROSMCmd` -/

theorem logSpace_optionIsSome {α : Type} (encA : α ↪ List Bool) :
    ComputableInLogSpace (fun o : Option α => o.isSome) (encOption encA) encBool := by
  have hid : ComputableInLogSpace (fun o : Option α => encOption encA o) (encOption encA) encBits :=
    (ComputableInLogSpace.id (encIn := encOption encA)).congr fun _ => rfl
  exact (ComputableInLogSpace.bitsGetD hid
    (ComputableInLogSpace.const (encMid := encUnary) 0)).congr_fun fun o => by
    cases o <;> rfl

theorem logSpace_encPush {α : Type} {encA : α ↪ List Bool} {f : α → Option Bool}
    (hf : ComputableInLogSpace f encA (encOption encBool)) :
    ComputableInLogSpace (fun a => encPush (f a)) encA encBits := by
  have his : ComputableInLogSpace (fun a => (f a).isSome) encA encBool :=
    (logSpace_optionIsSome encBool).comp hf
  have hval : ComputableInLogSpace (fun a => (f a).getD false) encA encBool :=
    (ComputableInLogSpace.optionGetD false).comp hf
  refine (ComputableInLogSpace.ite his
    (ComputableInLogSpace.ite hval (ComputableInLogSpace.const (encMid := encBits) [true, true])
      (ComputableInLogSpace.const (encMid := encBits) [true, false]))
    (ComputableInLogSpace.const (encMid := encBits) [false, false])).congr_fun fun a => ?_
  cases f a with
  | none => rfl
  | some b => cases b <;> rfl

theorem logSpace_cmdHalt {α ρ : Type} {encA : α ↪ List Bool} {encR : ρ ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInLogSpace f encA encNat) :
    ComputableInLogSpace (fun a => (AROSMCmd.halt (f a) : AROSMCmd ρ)) encA (encAROSMCmd encR) :=
  ComputableInLogSpace.append (ComputableInLogSpace.const (encMid := encBits) [false, false]) hf
    fun _ => rfl

theorem logSpace_cmdDet {α ρ : Type} {encA : α ↪ List Bool} {encR : ρ ↪ List Bool}
    {fp : α → Option Bool} {fr : α → ρ}
    (hfp : ComputableInLogSpace fp encA (encOption encBool))
    (hfr : ComputableInLogSpace fr encA encR) :
    ComputableInLogSpace (fun a => AROSMCmd.det (fp a) (fr a)) encA (encAROSMCmd encR) := by
  have h1 := ComputableInLogSpace.append
    (ComputableInLogSpace.const (encMid := encBits) [false, true]) (logSpace_encPush hfp)
    (encOut := encBits) (g := fun a => [false, true] ++ encPush (fp a)) fun _ => rfl
  exact ComputableInLogSpace.append h1 (ComputableInLogSpace.frame.comp hfr) fun _ => rfl

theorem logSpace_cmdExist {α ρ : Type} {encA : α ↪ List Bool} {encR : ρ ↪ List Bool}
    {fp0 fp1 : α → Option Bool} {fr0 fr1 : α → ρ}
    (hfp0 : ComputableInLogSpace fp0 encA (encOption encBool))
    (hfr0 : ComputableInLogSpace fr0 encA encR)
    (hfp1 : ComputableInLogSpace fp1 encA (encOption encBool))
    (hfr1 : ComputableInLogSpace fr1 encA encR) :
    ComputableInLogSpace (fun a => AROSMCmd.exist (fp0 a) (fr0 a) (fp1 a) (fr1 a))
      encA (encAROSMCmd encR) := by
  have h1 := ComputableInLogSpace.append
    (ComputableInLogSpace.const (encMid := encBits) [true, false]) (logSpace_encPush hfp0)
    (encOut := encBits) (g := fun a => [true, false] ++ encPush (fp0 a)) fun _ => rfl
  have h2 := ComputableInLogSpace.append h1 (ComputableInLogSpace.frame.comp hfr0)
    (encOut := encBits) (g := fun a => [true, false] ++ encPush (fp0 a) ++ frame (encR (fr0 a)))
    fun _ => rfl
  have h3 := ComputableInLogSpace.append h2 (logSpace_encPush hfp1)
    (encOut := encBits)
    (g := fun a => [true, false] ++ encPush (fp0 a) ++ frame (encR (fr0 a)) ++ encPush (fp1 a))
    fun _ => rfl
  exact ComputableInLogSpace.append h3 (ComputableInLogSpace.frame.comp hfr1) fun _ => rfl

theorem logSpace_cmdUniv {α ρ : Type} {encA : α ↪ List Bool} {encR : ρ ↪ List Bool}
    {fp0 fp1 : α → Option Bool} {fr0 fr1 : α → ρ}
    (hfp0 : ComputableInLogSpace fp0 encA (encOption encBool))
    (hfr0 : ComputableInLogSpace fr0 encA encR)
    (hfp1 : ComputableInLogSpace fp1 encA (encOption encBool))
    (hfr1 : ComputableInLogSpace fr1 encA encR) :
    ComputableInLogSpace (fun a => AROSMCmd.univ (fp0 a) (fr0 a) (fp1 a) (fr1 a))
      encA (encAROSMCmd encR) := by
  have h1 := ComputableInLogSpace.append
    (ComputableInLogSpace.const (encMid := encBits) [true, true]) (logSpace_encPush hfp0)
    (encOut := encBits) (g := fun a => [true, true] ++ encPush (fp0 a)) fun _ => rfl
  have h2 := ComputableInLogSpace.append h1 (ComputableInLogSpace.frame.comp hfr0)
    (encOut := encBits) (g := fun a => [true, true] ++ encPush (fp0 a) ++ frame (encR (fr0 a)))
    fun _ => rfl
  have h3 := ComputableInLogSpace.append h2 (logSpace_encPush hfp1)
    (encOut := encBits)
    (g := fun a => [true, true] ++ encPush (fp0 a) ++ frame (encR (fr0 a)) ++ encPush (fp1 a))
    fun _ => rfl
  exact ComputableInLogSpace.append h3 (ComputableInLogSpace.frame.comp hfr1) fun _ => rfl

/-! ### Elimination-forest candidate lists, subtree weights, and telescoping bounds -/

/-- First occurrence index of `u` in `V` (or `V.length` if absent). -/
@[expose] def fwdFirstIdx (V : List ℕ) (u : ℕ) : ℕ :=
  ((List.range V.length).filter fun j => decide ((V[j]?).getD 0 = u)).headD V.length

/-- Index `i` is the canonical (first) occurrence of its vertex in `I.csp.graph.vertices`. -/
@[expose] def fwdIsCanon (I : BinCSPTDInstance) (i : ℕ) : Bool :=
  let V := I.csp.graph.vertices
  decide (i < V.length) && decide (fwdFirstIdx V ((V[i]?).getD 0) = i)

theorem fwdIsCanon_eq (I : BinCSPTDInstance) (i : ℕ) :
    fwdIsCanon I i = (
  let V := I.csp.graph.vertices
  decide (i < V.length) && decide (fwdFirstIdx V ((V[i]?).getD 0) = i)
    ) := rfl

/-- Index `i` is a canonical root of `I.forest`. -/
@[expose] def fwdIsRoot (I : BinCSPTDInstance) (i : ℕ) : Bool :=
  let V := I.csp.graph.vertices
  fwdIsCanon I i && decide (I.forest.parentOf ((V[i]?).getD 0) = (V[i]?).getD 0)

theorem fwdIsRoot_eq (I : BinCSPTDInstance) (i : ℕ) :
    fwdIsRoot I i = (
  let V := I.csp.graph.vertices
  fwdIsCanon I i && decide (I.forest.parentOf ((V[i]?).getD 0) = (V[i]?).getD 0)
    ) := rfl

/-- Index `i` is a canonical child of vertex index `p` in `I.forest`. -/
@[expose] def fwdIsChild (I : BinCSPTDInstance) (p i : ℕ) : Bool :=
  let V := I.csp.graph.vertices
  fwdIsCanon I i &&
    !decide (I.forest.parentOf ((V[i]?).getD 0) = (V[i]?).getD 0) &&
    decide (parentIdxOf I.forest I.csp.graph i = p)

theorem fwdIsChild_eq (I : BinCSPTDInstance) (p i : ℕ) :
    fwdIsChild I p i = (
  let V := I.csp.graph.vertices
  fwdIsCanon I i &&
    !decide (I.forest.parentOf ((V[i]?).getD 0) = (V[i]?).getD 0) &&
    decide (parentIdxOf I.forest I.csp.graph i = p)
    ) := rfl

/-- Candidate list for weighted-median search: roots when `p = V.length`, children of `p`
otherwise. -/
@[expose] def fwdCandList (I : BinCSPTDInstance) (p : ℕ) : List ℕ :=
  let L := I.csp.graph.vertices.length
  if p = L then (List.range L).filter (fwdIsRoot I)
  else (List.range L).filter (fwdIsChild I p)

theorem fwdCandList_eq (I : BinCSPTDInstance) (p : ℕ) :
    fwdCandList I p = (
  let L := I.csp.graph.vertices.length
  if p = L then (List.range L).filter (fwdIsRoot I)
  else (List.range L).filter (fwdIsChild I p)
    ) := rfl

/-- Number of canonical descendants of vertex index `u` in `I.forest` (including `u` itself). -/
@[expose] def fwdSubWeight (I : BinCSPTDInstance) (u : ℕ) : ℕ :=
  let G := I.csp.graph
  let L := G.vertices.length
  ((List.range L).filter fun j =>
    fwdIsCanon I j && isAncInSteps I.forest G (min I.forest.depth L) u j).length

/-- Weight of the `idx`-th candidate in `fwdCandList I p`. -/
@[expose] def fwdCandWeight (I : BinCSPTDInstance) (p idx : ℕ) : ℕ :=
  fwdSubWeight I (((fwdCandList I p)[idx]?).getD 0)

theorem fwdCandWeight_eq (I : BinCSPTDInstance) (p idx : ℕ) :
    fwdCandWeight I p idx = (fwdSubWeight I (((fwdCandList I p)[idx]?).getD 0)) := rfl

/-- Bit-width of domain indices for `I` (`≥ 1`). -/
@[expose] def fwdBitWidth (I : BinCSPTDInstance) : ℕ :=
  Nat.size I.csp.domains.length + 1

theorem fwdBitWidth_eq (I : BinCSPTDInstance) :
    fwdBitWidth I = (Nat.size I.csp.domains.length + 1) := rfl

/-- Uniform unary cap bounding every field of every reachable `FwdReg` on instance `I`. -/
@[expose] def fwdCap (I : BinCSPTDInstance) : ℕ :=
  4 * (I.csp.graph.vertices.length + I.csp.domains.length + 4)

theorem fwdCap_eq (I : BinCSPTDInstance) :
    fwdCap I = (4 * (I.csp.graph.vertices.length + I.csp.domains.length + 4)) := rfl

theorem fwdFirstIdx_spec {V : List ℕ} {u : ℕ} (hu : u ∈ V) :
    fwdFirstIdx V u < V.length ∧ (V[fwdFirstIdx V u]?).getD 0 = u ∧
    ∀ j < fwdFirstIdx V u, (V[j]?).getD 0 ≠ u := by
  obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hu
  set flt := (List.range V.length).filter fun j => decide ((V[j]?).getD 0 = u)
  have hrm : r ∈ flt := by
    simp only [flt, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hr, by rw [List.getElem?_eq_getElem hr, Option.getD_some]; exact hget⟩
  cases hfl : flt with
  | nil => rw [hfl] at hrm; exact False.elim (List.not_mem_nil hrm)
  | cons hd tl =>
    have hhd : hd ∈ flt := by rw [hfl]; exact List.mem_cons_self
    simp only [flt, List.mem_filter, List.mem_range, decide_eq_true_eq] at hhd
    have heq : fwdFirstIdx V u = hd := by
      unfold fwdFirstIdx; change flt.headD V.length = hd; rw [hfl]; rfl
    rw [heq]
    refine ⟨hhd.1, hhd.2, fun j hj hju => ?_⟩
    have hjm : j ∈ flt := by
      simp only [flt, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hju⟩
    have hsort : flt.Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    rw [hfl, List.pairwise_cons] at hsort
    rw [hfl, List.mem_cons] at hjm
    rcases hjm with rfl | htl
    · omega
    · have := hsort.1 j htl; omega

theorem fwdFirstIdx_self {V : List ℕ} {i : ℕ} (hi : i < V.length) :
    fwdFirstIdx V ((V[i]?).getD 0) ≤ i := by
  have hm : (V[i]?).getD 0 ∈ V := by
    rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi
  have hsp := fwdFirstIdx_spec hm
  by_contra hlt
  exact hsp.2.2 i (by omega) rfl

theorem fwdIsCanon_eq_of_val_eq {I : BinCSPTDInstance} {i j : ℕ}
    (hi : fwdIsCanon I i = true) (hj : fwdIsCanon I j = true)
    (heq : (I.csp.graph.vertices[i]?).getD 0 = (I.csp.graph.vertices[j]?).getD 0) :
    i = j := by
  simp only [fwdIsCanon, Bool.and_eq_true, decide_eq_true_eq] at hi hj
  rw [← hi.2, ← hj.2, heq]

theorem fwdIsCanon_firstIdx {I : BinCSPTDInstance} {u : ℕ} (hu : u ∈ I.csp.graph.vertices) :
    fwdIsCanon I (fwdFirstIdx I.csp.graph.vertices u) = true := by
  obtain ⟨hlt, hval, _⟩ := fwdFirstIdx_spec hu
  simp only [fwdIsCanon, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hlt, by rw [hval]⟩

theorem iter_parentIdxOf_valid_fwd {F : ElimForestData} {G : Cslib.Complexity.Graph}
    (hF : F.IsValidFor G) {idx : ℕ} (hidx : idx < G.vertices.length) :
    ∀ m, (parentIdxOf F G)^[m] idx < G.vertices.length ∧
      (G.vertices[(parentIdxOf F G)^[m] idx]?).getD 0 =
        (F.parentOf)^[m] ((G.vertices[idx]?).getD 0) ∧
      (m > 0 → fwdFirstIdx G.vertices ((G.vertices[(parentIdxOf F G)^[m] idx]?).getD 0) =
        (parentIdxOf F G)^[m] idx) := by
  have hstep : ∀ {j : ℕ}, j < G.vertices.length →
      parentIdxOf F G j < G.vertices.length ∧
      (G.vertices[parentIdxOf F G j]?).getD 0 = F.parentOf ((G.vertices[j]?).getD 0) ∧
      fwdFirstIdx G.vertices (F.parentOf ((G.vertices[j]?).getD 0)) = parentIdxOf F G j := by
    intro j hj
    have hv : (G.vertices[j]?).getD 0 ∈ G.vertices := by
      rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact List.getElem_mem hj
    have hp := fwdFirstIdx_spec (hF.1 _ hv)
    have hdef : parentIdxOf F G j = fwdFirstIdx G.vertices (F.parentOf ((G.vertices[j]?).getD 0)) :=
      rfl
    rw [hdef]; exact ⟨hp.1, hp.2.1, rfl⟩
  intro m
  induction m with
  | zero => exact ⟨hidx, rfl, fun h => by omega⟩
  | succ m ih =>
    obtain ⟨h1, h2, _⟩ := ih
    obtain ⟨h3, h4, h5⟩ := hstep h1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h4, h2]
    refine ⟨h3, rfl, fun _ => ?_⟩
    rw [← h2]; exact h5

theorem isAncInSteps_iff_fwd {F : ElimForestData} {G : Cslib.Complexity.Graph}
    (hF : F.IsValidFor G) {uIdx vIdx : ℕ}
    (_hu : uIdx < G.vertices.length) (hv : vIdx < G.vertices.length) :
    isAncInSteps F G (min F.depth G.vertices.length) uIdx vIdx = true ↔
      F.IsAncestor ((G.vertices[uIdx]?).getD 0) ((G.vertices[vIdx]?).getD 0) := by
  set L := G.vertices.length
  set k' := min F.depth L
  have hv_mem : (G.vertices[vIdx]?).getD 0 ∈ G.vertices := by
    rw [List.getElem?_eq_getElem hv, Option.getD_some]; exact List.getElem_mem hv
  have hreach_min : ∃ m < k', F.parentOf ((F.parentOf)^[m] ((G.vertices[vIdx]?).getD 0)) =
      (F.parentOf)^[m] ((G.vertices[vIdx]?).getD 0) := by
    obtain ⟨m0, hm0_lt, hm0_fix⟩ := hF.2.1 _ hv_mem
    have hclosed := hF.1
    have hmem_iter : ∀ t, (F.parentOf)^[t] ((G.vertices[vIdx]?).getD 0) ∈ G.vertices := by
      intro t; induction t with
      | zero => exact hv_mem
      | succ t ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
    classical
    have hex : ∃ m, F.parentOf ((F.parentOf)^[m] ((G.vertices[vIdx]?).getD 0)) =
        (F.parentOf)^[m] ((G.vertices[vIdx]?).getD 0) := ⟨m0, hm0_fix⟩
    set r := Nat.find hex
    have hr_fix : F.parentOf ((F.parentOf)^[r] ((G.vertices[vIdx]?).getD 0)) =
        (F.parentOf)^[r] ((G.vertices[vIdx]?).getD 0) := Nat.find_spec hex
    have hr_le : r ≤ m0 := Nat.find_min' hex hm0_fix
    have hr_ltL : r < L := by
      by_contra hge
      have hsub : L + 1 ≤ r + 1 := by omega
      have hinj : Set.InjOn (fun t => (F.parentOf)^[t] ((G.vertices[vIdx]?).getD 0))
          (Finset.range (r + 1) : Set ℕ) := by
        intro a ha b hb hab
        by_contra hne
        have hlt_case : ∀ x y, x < y → y ≤ r →
            (F.parentOf)^[x] ((G.vertices[vIdx]?).getD 0) =
            (F.parentOf)^[y] ((G.vertices[vIdx]?).getD 0) → False := by
          intro x y hxy hyr hxy_eq
          have hper : ∀ q, (F.parentOf)^[x + q * (y - x)] ((G.vertices[vIdx]?).getD 0) =
              (F.parentOf)^[x] ((G.vertices[vIdx]?).getD 0) := by
            intro q; induction q with
            | zero => simp
            | succ q ihq =>
              rw [show x + (q + 1) * (y - x) = (y - x) + (x + q * (y - x)) by ring,
                Function.iterate_add_apply, ihq, ← Function.iterate_add_apply,
                show y - x + x = y by omega, ← hxy_eq]
          have hrem : (F.parentOf)^[r] ((G.vertices[vIdx]?).getD 0) =
              (F.parentOf)^[x + (r - x) % (y - x)] ((G.vertices[vIdx]?).getD 0) := by
            have hd : r - x = (r - x) % (y - x) + (r - x) / (y - x) * (y - x) := by
              have := Nat.mod_add_div (r - x) (y - x); linarith
            have hr_eq : r = (r - x) % (y - x) + (x + (r - x) / (y - x) * (y - x)) := by omega
            conv_lhs => rw [hr_eq, Function.iterate_add_apply, hper]
            rw [← Function.iterate_add_apply, Nat.add_comm]
          have hlt_r : x + (r - x) % (y - x) < r := by
            have := Nat.mod_lt (r - x) (by omega : 0 < y - x); omega
          exact Nat.find_min hex hlt_r (by rw [← hrem]; exact hr_fix)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt_case a b hlt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)) hab
        · exact hlt_case b a hgt (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) hab.symm
      have hcard : r + 1 ≤ L := by
        calc r + 1 = ((Finset.range (r + 1)).image
              fun t => (F.parentOf)^[t] ((G.vertices[vIdx]?).getD 0)).card := by
              rw [Finset.card_image_of_injOn hinj, Finset.card_range]
          _ ≤ G.vertices.toFinset.card := Finset.card_le_card fun x hx => by
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx; exact List.mem_toFinset.2 (hmem_iter t)
          _ ≤ L := List.toFinset_card_le _
      omega
    exact ⟨r, lt_min (lt_of_le_of_lt hr_le hm0_lt) hr_ltL, hr_fix⟩
  constructor
  · intro h
    simp only [isAncInSteps_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨m, hm, _, heq⟩ := h
    have hvmin : min vIdx L = vIdx := Nat.min_eq_left (by omega)
    rw [hvmin, (iter_parentIdxOf_valid_fwd hF hv _).2.1] at heq
    exact ⟨min m L, heq⟩
  · rintro ⟨m, hm⟩
    obtain ⟨r, hr_lt, hr_fix⟩ := hreach_min
    have hfix_ge : ∀ t ≥ r, (F.parentOf)^[t] ((G.vertices[vIdx]?).getD 0) =
        (F.parentOf)^[r] ((G.vertices[vIdx]?).getD 0) := by
      intro t ht
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show r + (d + 1) = (r + d) + 1 by omega, Function.iterate_succ_apply',
          ih (by omega), hr_fix]
    set m' := min m r
    have hm'_lt : m' < k' + 1 := by omega
    have hm'_eq : (F.parentOf)^[m'] ((G.vertices[vIdx]?).getD 0) = (G.vertices[uIdx]?).getD 0 := by
      by_cases hmr : m ≤ r
      · dsimp only [m']; rw [Nat.min_eq_left hmr]; exact hm
      · dsimp only [m']; rw [Nat.min_eq_right (by omega), ← hfix_ge m (by omega)]; exact hm
    simp only [isAncInSteps_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    have h1 : min m' L = m' := Nat.min_eq_left (by omega)
    have h2 : min vIdx L = vIdx := Nat.min_eq_left (by omega)
    refine ⟨m', hm'_lt, ?_, ?_⟩
    · rw [h1, h2]; exact (iter_parentIdxOf_valid_fwd hF hv m').1
    · rw [h1, h2, (iter_parentIdxOf_valid_fwd hF hv m').2.1]; exact hm'_eq

theorem no_nontrivial_cycle_fwd {F : ElimForestData} {G : Cslib.Complexity.Graph}
    (hF : F.IsValidFor G) {v : ℕ} (hv : v ∈ G.vertices) {d : ℕ} (hd : 0 < d)
    (hcyc : (F.parentOf)^[d] v = v) : F.parentOf v = v := by
  obtain ⟨m, _, hfix⟩ := hF.2.1 v hv
  have hper : ∀ q, (F.parentOf)^[q * d] v = v := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hcyc]
  have hfix_ge : ∀ t ≥ m, (F.parentOf)^[t] v = (F.parentOf)^[m] v := by
    intro t ht; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show m + (r + 1) = (m + r) + 1 by omega, Function.iterate_succ_apply',
        ih (by omega), hfix]
  have h1 := hfix_ge ((m + 1) * d) (by nlinarith)
  rw [hper (m + 1)] at h1
  have h2 := hfix_ge ((m + 1) * d + 1) (by nlinarith)
  rw [Function.iterate_succ_apply', hper (m + 1)] at h2
  rw [h2, ← h1]

theorem fwdSubWeight_pos {I : BinCSPTDInstance} (hF : I.forest.IsValidFor I.csp.graph)
    {u : ℕ} (hu : fwdIsCanon I u = true) : 1 ≤ fwdSubWeight I u := by
  have hult : u < I.csp.graph.vertices.length := by
    simp only [fwdIsCanon, Bool.and_eq_true, decide_eq_true_eq] at hu; exact hu.1
  have hmem : u ∈ (List.range I.csp.graph.vertices.length).filter fun j =>
      fwdIsCanon I j && isAncInSteps I.forest I.csp.graph
        (min I.forest.depth I.csp.graph.vertices.length) u j := by
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, hu, true_and]
    exact ⟨hult, (isAncInSteps_iff_fwd hF hult hult).2 ⟨0, rfl⟩⟩
  exact List.length_pos_of_mem hmem

theorem fwdSubWeight_le {I : BinCSPTDInstance} (u : ℕ) :
    fwdSubWeight I u ≤ I.csp.graph.vertices.length := by
  unfold fwdSubWeight
  exact (List.length_filter_le _ _).trans (by simp)

theorem fwdCandList_weight_sum_le {I : BinCSPTDInstance} (hF : I.forest.IsValidFor I.csp.graph)
    {p : ℕ} (hp : p = I.csp.graph.vertices.length ∨ fwdIsCanon I p = true) :
    ((fwdCandList I p).map (fwdSubWeight I)).sum ≤
      if p = I.csp.graph.vertices.length then I.csp.graph.vertices.length
      else fwdSubWeight I p := by
  set G := I.csp.graph; set V := G.vertices; set L := V.length; set F := I.forest
  set cs := fwdCandList I p
  have hnd : cs.Nodup := by
    dsimp only [cs, fwdCandList]; split_ifs <;> exact List.Nodup.filter _ List.nodup_range
  let S : ℕ → Finset ℕ := fun u =>
    (Finset.range L).filter fun j => fwdIsCanon I j && isAncInSteps F G (min F.depth L) u j
  have hScard : ∀ u, (S u).card = fwdSubWeight I u := by
    intro u
    rw [fwdSubWeight, ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
    congr 1; ext j; simp [S, F, G, L, V]
  have hdisj : (cs.toFinset : Set ℕ).PairwiseDisjoint S := by
    intro c1 hc1 c2 hc2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_coe, List.mem_toFinset] at hc1 hc2
    simp only [S, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true] at hj1 hj2
    have hlt1 : c1 < L := by
      dsimp only [cs, fwdCandList] at hc1; split_ifs at hc1 <;>
        exact List.mem_range.1 (List.mem_filter.1 hc1).1
    have hlt2 : c2 < L := by
      dsimp only [cs, fwdCandList] at hc2; split_ifs at hc2 <;>
        exact List.mem_range.1 (List.mem_filter.1 hc2).1
    obtain ⟨m1, hm1⟩ := (isAncInSteps_iff_fwd hF hlt1 hj1.1).1 hj1.2.2
    obtain ⟨m2, hm2⟩ := (isAncInSteps_iff_fwd hF hlt2 hj2.1).1 hj2.2.2
    have hcan1 : fwdIsCanon I c1 = true := by
      dsimp only [cs, fwdCandList] at hc1; split_ifs at hc1
      · exact (Bool.and_eq_true_iff.1 (List.mem_filter.1 hc1).2).1
      · exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (List.mem_filter.1 hc1).2).1).1
    have hcan2 : fwdIsCanon I c2 = true := by
      dsimp only [cs, fwdCandList] at hc2; split_ifs at hc2
      · exact (Bool.and_eq_true_iff.1 (List.mem_filter.1 hc2).2).1
      · exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (List.mem_filter.1 hc2).2).1).1
    have hAncEq : ∀ {a b : ℕ} {ma mb : ℕ}, a ∈ cs → b ∈ cs → fwdIsCanon I a = true →
        fwdIsCanon I b = true → a < L → b < L → ma ≤ mb →
        (F.parentOf)^[ma] ((V[j]?).getD 0) = (V[a]?).getD 0 →
        (F.parentOf)^[mb] ((V[j]?).getD 0) = (V[b]?).getD 0 → a = b := by
      intro a b ma mb ha hb hca hcb hal hbl hle hma hmb
      have hdiff : (F.parentOf)^[mb - ma] ((V[a]?).getD 0) = (V[b]?).getD 0 := by
        rw [← hma, ← Function.iterate_add_apply, show mb - ma + ma = mb by omega, hmb]
      by_cases h0 : mb - ma = 0
      · rw [h0] at hdiff; exact fwdIsCanon_eq_of_val_eq hca hcb hdiff
      · dsimp only [cs, fwdCandList] at ha hb
        split_ifs at ha hb with hpL
        · have hra : F.parentOf ((V[a]?).getD 0) = (V[a]?).getD 0 := by
            have := (Bool.and_eq_true_iff.1 (List.mem_filter.1 ha).2).2
            simpa using this
          have hfix : ∀ t, (F.parentOf)^[t] ((V[a]?).getD 0) = (V[a]?).getD 0 := by
            intro t; induction t with
            | zero => rfl
            | succ t ih => rw [Function.iterate_succ_apply', ih, hra]
          rw [hfix] at hdiff
          exact fwdIsCanon_eq_of_val_eq hca hcb hdiff
        · have ha_nrt : F.parentOf ((V[a]?).getD 0) ≠ (V[a]?).getD 0 := by
            have := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1
              (List.mem_filter.1 ha).2).1).2
            simpa using this
          have hb_nrt : F.parentOf ((V[b]?).getD 0) ≠ (V[b]?).getD 0 := by
            have := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1
              (List.mem_filter.1 hb).2).1).2
            simpa using this
          have ha_p : parentIdxOf F G a = p := by
            have := (Bool.and_eq_true_iff.1 (List.mem_filter.1 ha).2).2
            simpa using this
          have hb_p : parentIdxOf F G b = p := by
            have := (Bool.and_eq_true_iff.1 (List.mem_filter.1 hb).2).2
            simpa using this
          have hva : F.parentOf ((V[a]?).getD 0) = (V[p]?).getD 0 := by
            have := (iter_parentIdxOf_valid_fwd hF hal 1).2.1
            simpa [ha_p] using this.symm
          have hvb : F.parentOf ((V[b]?).getD 0) = (V[p]?).getD 0 := by
            have := (iter_parentIdxOf_valid_fwd hF hbl 1).2.1
            simpa [hb_p] using this.symm
          have hpos : 0 < mb - ma := by omega
          have hcyc : (F.parentOf)^[mb - ma] ((V[b]?).getD 0) = (V[b]?).getD 0 := by
            rw [show mb - ma = (mb - ma - 1) + 1 by omega, Function.iterate_succ_apply, hvb, ← hva,
              ← Function.iterate_succ_apply, show (mb - ma - 1).succ = mb - ma by omega, hdiff]
          have hbm : (V[b]?).getD 0 ∈ V := by
            rw [List.getElem?_eq_getElem hbl, Option.getD_some]; exact List.getElem_mem hbl
          exact False.elim (hb_nrt (no_nontrivial_cycle_fwd hF hbm hpos hcyc))
    rcases le_total m1 m2 with hle | hle
    · exact hne (hAncEq hc1 hc2 hcan1 hcan2 hlt1 hlt2 hle hm1 hm2)
    · exact hne (hAncEq hc2 hc1 hcan2 hcan1 hlt2 hlt1 hle hm2 hm1).symm
  have hsum_eq : (cs.map (fwdSubWeight I)).sum = (cs.toFinset.biUnion S).card := by
    rw [Finset.card_biUnion hdisj]
    have h1 : ∀ u, (S u).card = fwdSubWeight I u := hScard
    simp_rw [h1]
    rw [List.sum_toFinset _ hnd]
  rw [hsum_eq]
  split_ifs with hpL
  · calc (cs.toFinset.biUnion S).card ≤ (Finset.range L).card :=
        Finset.card_le_card fun j hj => by
          obtain ⟨u, _, hju⟩ := Finset.mem_biUnion.1 hj
          exact (Finset.mem_filter.1 hju).1
      _ = L := Finset.card_range L
  · rw [← hScard p]
    refine Finset.card_le_card fun j hj => ?_
    obtain ⟨c, hc, hcj⟩ := Finset.mem_biUnion.1 hj
    rw [List.mem_toFinset] at hc
    simp only [S, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true] at hcj ⊢
    refine ⟨hcj.1, hcj.2.1, ?_⟩
    have hplt : p < L := by
      rcases hp with rfl | hcp
      · exact absurd rfl hpL
      · simp only [fwdIsCanon, Bool.and_eq_true, decide_eq_true_eq] at hcp; exact hcp.1
    have hclt : c < L := by
      dsimp only [cs, fwdCandList] at hc
      have hpL' : p ≠ I.csp.graph.vertices.length := hpL
      simp only [hpL', ↓reduceIte] at hc
      exact List.mem_range.1 (List.mem_filter.1 hc).1
    have hcp : parentIdxOf F G c = p := by
      dsimp only [cs, fwdCandList] at hc
      have hpL' : p ≠ I.csp.graph.vertices.length := hpL
      simp only [hpL', ↓reduceIte] at hc
      have := (Bool.and_eq_true_iff.1 (List.mem_filter.1 hc).2).2
      simpa using this
    obtain ⟨m, hm⟩ := (isAncInSteps_iff_fwd hF hclt hcj.1).1 hcj.2.2
    have hvp : F.parentOf ((V[c]?).getD 0) = (V[p]?).getD 0 := by
      have := (iter_parentIdxOf_valid_fwd hF hclt 1).2.1
      simpa [hcp] using this.symm
    exact (isAncInSteps_iff_fwd hF hplt hcj.1).2 ⟨m + 1, by
      rw [Function.iterate_succ_apply', hm, hvp]⟩

/-! ### Register type and `fwdStep` for the `BinCSPTD` AROSM -/

/-- Payload of a `BinCSPTD` AROSM register: 7 small natural numbers `(tag, a, b, c, d, e, f)`. -/
abbrev FwdPayload := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))

/-- Register type for the `BinCSPTD` AROSM (`none` encodes to `[]`). -/
abbrev FwdReg := Option FwdPayload

/-- Binary encoding of `FwdPayload`. -/
@[expose] def encFwdPayload : FwdPayload ↪ List Bool :=
  encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
    (encPair (encPair encNat encNat) encNat)

theorem encFwdPayload_eq :
    encFwdPayload = (
  encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
    (encPair (encPair encNat encNat) encNat)
    ) := rfl

/-- Binary encoding of `FwdReg` with `encFwdReg none = []`. -/
@[expose] def encFwdReg : FwdReg ↪ List Bool := encOption encFwdPayload

theorem encFwdReg_eq :
    encFwdReg = (encOption encFwdPayload) := rfl

/-- Smart constructor for a `some` `FwdReg`. -/
@[expose] def mkFwdReg (tag a b c d e f : ℕ) : FwdReg :=
  some (((tag, a), (b, c)), ((d, e), f))

theorem mkFwdReg_eq (tag a b c d e f : ℕ) :
    mkFwdReg tag a b c d e f = (some (((tag, a), (b, c)), ((d, e), f))) := rfl

/-- One macro-step of the unconditionally sound `BinCSPTD` AROSM:
- `none`: check `checkValidForest`; reject on `[]` if invalid, else push sentinel bit `0 = true`.
- `tag = 0`: push sentinel bit `1 = false`; accept if `rootList` empty, else search `rootList`.
- `tag = 1` / `10`: weighted-median binary search over `fwdCandList I p1` in `[lo, hi]` at `dep`.
- `tag = 2` / `3`: existentially guess `B = fwdBitWidth I` bits of domain index `acc` MSB-first,
  pushing dual-rail `(bit, !bit)` pairs onto the stack; verify `(V[uIdx], D[acc].2) ∈ D`, then
  universally branch into Verify (`tag = 4`, or `tag = 8` if `dep = 0`) and Descend (`tag = 7`).
- `tag = 4`: balanced binary search over ancestor depth `s ∈ [lo, hi]`; if adjacent, go to `tag=5`.
- `tag = 5`: existentially guess `B` bits of ancestor domain index `jAcc` (no stack push), check
  validity & `allowsB`, then go to `tag = 6`.
- `tag = 6`: balanced binary search over bit index `pos ∈ [lo, hi]`, halting at stack index
  `2 + s * (2 * B) + 2 * pos + (if jAcc.testBit (B - 1 - pos) then 0 else 1)`.
- `tag = 7`: descend into children of `uIdx` (or `.halt 0` if leaf).
- `tag = 8`: `.halt 0` (accept). -/
@[expose] def fwdStep : FwdReg × BinCSPTDInstance → AROSMCmd FwdReg
  | (none, I) =>
    if checkValidForest I.forest I.csp.graph then
      .det (some true) (mkFwdReg 0 0 0 0 0 0 0)
    else .halt 0
  | (some (((tag0, a0), (b0, c0)), ((d0, e0), f0)), I) =>
    let G := I.csp.graph
    let V := G.vertices
    let D := I.csp.domains
    let L := V.length
    let cap := fwdCap I
    let B := fwdBitWidth I
    let tag := min tag0 16
    let a := min a0 cap
    let b := min b0 cap
    let c := min c0 cap
    let d := min d0 cap
    let e := min e0 cap
    let f := min f0 cap
    if tag = 0 then
      let rlen := (fwdCandList I L).length
      if rlen = 0 then .det (some false) (mkFwdReg 8 0 0 0 0 0 0)
      else .det (some false) (mkFwdReg 1 L 0 (rlen - 1) 0 0 0)
    else if tag = 1 then
      -- a = p1, b = lo, c = hi, d = dep
      if b < c then
        let m := weightedMid (fwdCandWeight I a) b c
        if m = b then
          .univ none (mkFwdReg 1 a b b d 0 0) none (mkFwdReg 1 a (b + 1) c d 0 0)
        else if m = c then
          .univ none (mkFwdReg 1 a c c d 0 0) none (mkFwdReg 1 a b (c - 1) d 0 0)
        else
          .univ none (mkFwdReg 1 a b (m - 1) d 0 0) none (mkFwdReg 10 a m c d 0 0)
      else
        let uIdx := ((fwdCandList I a)[b]?).getD 0
        .det none (mkFwdReg 2 uIdx d 0 0 0 0)
    else if tag = 10 then
      -- a = p1, b = m, c = hi, d = dep
      .univ none (mkFwdReg 1 a b b d 0 0) none (mkFwdReg 1 a (b + 1) c d 0 0)
    else if tag = 2 then
      -- a = uIdx, b = dep, c = r, d = acc
      if c < B then
        .exist (some false) (mkFwdReg 3 a b c (2 * d) 0 0)
          (some true) (mkFwdReg 3 a b c (2 * d + 1) 0 0)
      else
        let ok := decide (d < D.length) &&
          decide (((D[d]?).getD (0, 0)).1 = (V[a]?).getD 0)
        if ok then
          if b = 0 then
            .univ none (mkFwdReg 8 0 0 0 0 0 0) none (mkFwdReg 7 a b 0 0 0 0)
          else
            .univ none (mkFwdReg 4 a b d 0 (b - 1) 0) none (mkFwdReg 7 a b 0 0 0 0)
        else .halt 1
    else if tag = 3 then
      -- a = uIdx, b = dep, c = r, d = acc
      .det (some (decide (d % 2 = 0))) (mkFwdReg 2 a b (c + 1) d 0 0)
    else if tag = 4 then
      -- a = uIdx, b = dep, c = idx_u, d = lo, e = hi
      if d < e then
        let mid := (d + e) / 2
        .univ none (mkFwdReg 4 a b c d mid 0) none (mkFwdReg 4 a b c (mid + 1) e 0)
      else
        let ancIdx := (parentIdxOf I.forest G)^[min (b - d) L] (min a L)
        let u := (V[a]?).getD 0
        let anc := (V[ancIdx]?).getD 0
        if isAdjB G anc u then
          .det none (mkFwdReg 5 a b c d 0 0)
        else .halt 0
    else if tag = 5 then
      -- a = uIdx, b = dep, c = idx_u, d = s, e = r, f = jAcc
      if e < B then
        .exist none (mkFwdReg 5 a b c d (e + 1) (2 * f))
          none (mkFwdReg 5 a b c d (e + 1) (2 * f + 1))
      else
        let ancIdx := (parentIdxOf I.forest G)^[min (b - d) L] (min a L)
        let u := (V[a]?).getD 0
        let anc := (V[ancIdx]?).getD 0
        let du := (D[c]?).getD (0, 0)
        let da := (D[f]?).getD (0, 0)
        let ok := decide (f < D.length) && decide (da.1 = anc) &&
          allowsB I.csp anc u da.2 du.2
        if ok then
          .det none (mkFwdReg 6 d f 0 (B - 1) 0 0)
        else .halt 1
    else if tag = 6 then
      -- a = s, b = jAcc, c = lo, d = hi
      if c < d then
        let mid := (c + d) / 2
        .univ none (mkFwdReg 6 a b c mid 0 0) none (mkFwdReg 6 a b (mid + 1) d 0 0)
      else
        let bit := b.testBit (B - 1 - c)
        .halt (2 + a * (2 * B) + 2 * c + if bit then 0 else 1)
    else if tag = 7 then
      -- a = uIdx, b = dep
      let clen := (fwdCandList I a).length
      if clen = 0 then .halt 0
      else .det none (mkFwdReg 1 a 0 (clen - 1) (b + 1) 0 0)
    else if tag = 8 then
      .halt 0
    else
      .halt 1

theorem fwdStep_none (I : BinCSPTDInstance) :
    fwdStep (none, I) =
      (if checkValidForest I.forest I.csp.graph then
        .det (some true) (mkFwdReg 0 0 0 0 0 0 0) else .halt 0) := rfl

theorem fwdStep_some (tag0 a0 b0 c0 d0 e0 f0 : ℕ) (I : BinCSPTDInstance) :
    fwdStep (some (((tag0, a0), (b0, c0)), ((d0, e0), f0)), I) =
      (let G := I.csp.graph; let V := G.vertices; let D := I.csp.domains; let L := V.length
       let cap := fwdCap I; let B := fwdBitWidth I
       let tag := min tag0 16; let a := min a0 cap; let b := min b0 cap
       let c := min c0 cap; let d := min d0 cap; let e := min e0 cap; let f := min f0 cap
       if tag = 0 then
         let rlen := (fwdCandList I L).length
         if rlen = 0 then .det (some false) (mkFwdReg 8 0 0 0 0 0 0)
         else .det (some false) (mkFwdReg 1 L 0 (rlen - 1) 0 0 0)
       else if tag = 1 then
         if b < c then
           let m := weightedMid (fwdCandWeight I a) b c
           if m = b then
             .univ none (mkFwdReg 1 a b b d 0 0) none (mkFwdReg 1 a (b + 1) c d 0 0)
           else if m = c then
             .univ none (mkFwdReg 1 a c c d 0 0) none (mkFwdReg 1 a b (c - 1) d 0 0)
           else .univ none (mkFwdReg 1 a b (m - 1) d 0 0) none (mkFwdReg 10 a m c d 0 0)
         else
           let uIdx := ((fwdCandList I a)[b]?).getD 0
           .det none (mkFwdReg 2 uIdx d 0 0 0 0)
       else if tag = 10 then
         .univ none (mkFwdReg 1 a b b d 0 0) none (mkFwdReg 1 a (b + 1) c d 0 0)
       else if tag = 2 then
         if c < B then
           .exist (some false) (mkFwdReg 3 a b c (2 * d) 0 0)
             (some true) (mkFwdReg 3 a b c (2 * d + 1) 0 0)
         else
           let ok := decide (d < D.length) &&
             decide (((D[d]?).getD (0, 0)).1 = (V[a]?).getD 0)
           if ok then
             if b = 0 then .univ none (mkFwdReg 8 0 0 0 0 0 0) none (mkFwdReg 7 a b 0 0 0 0)
             else .univ none (mkFwdReg 4 a b d 0 (b - 1) 0) none (mkFwdReg 7 a b 0 0 0 0)
           else .halt 1
       else if tag = 3 then
         .det (some (decide (d % 2 = 0))) (mkFwdReg 2 a b (c + 1) d 0 0)
       else if tag = 4 then
         if d < e then
           let mid := (d + e) / 2
           .univ none (mkFwdReg 4 a b c d mid 0) none (mkFwdReg 4 a b c (mid + 1) e 0)
         else
           let ancIdx := (parentIdxOf I.forest G)^[min (b - d) L] (min a L)
           let u := (V[a]?).getD 0; let anc := (V[ancIdx]?).getD 0
           if isAdjB G anc u then .det none (mkFwdReg 5 a b c d 0 0) else .halt 0
       else if tag = 5 then
         if e < B then
           .exist none (mkFwdReg 5 a b c d (e + 1) (2 * f))
             none (mkFwdReg 5 a b c d (e + 1) (2 * f + 1))
         else
           let ancIdx := (parentIdxOf I.forest G)^[min (b - d) L] (min a L)
           let u := (V[a]?).getD 0; let anc := (V[ancIdx]?).getD 0
           let du := (D[c]?).getD (0, 0); let da := (D[f]?).getD (0, 0)
           let ok := decide (f < D.length) && decide (da.1 = anc) &&
             allowsB I.csp anc u da.2 du.2
           if ok then .det none (mkFwdReg 6 d f 0 (B - 1) 0 0) else .halt 1
       else if tag = 6 then
         if c < d then
           let mid := (c + d) / 2
           .univ none (mkFwdReg 6 a b c mid 0 0) none (mkFwdReg 6 a b (mid + 1) d 0 0)
         else
           let bit := b.testBit (B - 1 - c)
           .halt (2 + a * (2 * B) + 2 * c + if bit then 0 else 1)
       else if tag = 7 then
         let clen := (fwdCandList I a).length
         if clen = 0 then .halt 0 else .det none (mkFwdReg 1 a 0 (clen - 1) (b + 1) 0 0)
       else if tag = 8 then .halt 0 else .halt 1) := rfl

/-! ### `ComputableInLogSpace` proof for `fwdStep` -/

private theorem logSpace_cspOf :
    ComputableInLogSpace (fun I : BinCSPTDInstance => I.csp) encBinCSPTD encBinCSP := by
  obtain ⟨t, c, k, Q, hfin, tm, htm⟩ := ComputableInLogSpace.fst encBinCSP encElimForestData
  exact ⟨fun I => t (I.csp, I.forest), c, k, Q, hfin, tm, fun I => htm (I.csp, I.forest)⟩

private theorem logSpace_forestOf :
    ComputableInLogSpace (fun I : BinCSPTDInstance => I.forest) encBinCSPTD encElimForestData := by
  obtain ⟨t, c, k, Q, hfin, tm, htm⟩ := ComputableInLogSpace.snd encBinCSP encElimForestData
  exact ⟨fun I => t (I.csp, I.forest), c, k, Q, hfin, tm, fun I => htm (I.csp, I.forest)⟩

private theorem logSpace_fwdFirstIdx :
    ComputableInLogSpace (fun p : List ℕ × ℕ => fwdFirstIdx p.1 p.2)
      (encPair (encList encNat) encNat) encUnary := by
  let encA := encPair (encList encNat) encNat
  have hV := ComputableInLogSpace.fst (encList encNat) encNat
  have hu := ComputableInLogSpace.snd (encList encNat) encNat
  have hlen := ComputableInLogSpace.listLength.comp hV
  have hrange : ComputableInLogSpace (fun p : List ℕ × ℕ => List.range p.1.length)
      encA (encList encUnary) :=
    (ComputableInLogSpace.mapRangeUnary hlen (ComputableInLogSpace.fst encUnary encA)).congr_fun
      fun _ => (List.map_id _).symm
  have hpred : ComputableInLogSpace
      (fun q : (List ℕ × ℕ) × ℕ => decide (((q.1.1[q.2]?).getD 0) = q.1.2))
      (encPair encA encUnary) encBool := by
    have hqV := hV.comp (ComputableInLogSpace.fst encA encUnary)
    have hqu := hu.comp (ComputableInLogSpace.fst encA encUnary)
    have hqj := ComputableInLogSpace.snd encA encUnary
    have hget := (ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp (ComputableInLogSpace.pair hqV hqj))
    exact ComputableInLogSpace.equal hget hqu
  have hfilt := ComputableInLogSpace.listFilter hrange hpred
  refine (ComputableInLogSpace.ite (logSpace_listIsEmpty.comp hfilt) hlen
    ((ComputableInLogSpace.listHeadD (encOut := encUnary) 0).comp hfilt)).congr_fun fun ⟨V, u⟩ => by
    unfold fwdFirstIdx
    cases h : (List.range V.length).filter fun j => decide ((V[j]?).getD 0 = u) <;> simp [h]

private theorem logSpace_fwdIsCanon :
    ComputableInLogSpace (fun p : BinCSPTDInstance × ℕ => fwdIsCanon p.1 p.2)
      (encPair encBinCSPTD encUnary) encBool := by
  let encA := encPair encBinCSPTD encUnary
  have hI := ComputableInLogSpace.fst encBinCSPTD encUnary
  have hi := ComputableInLogSpace.snd encBinCSPTD encUnary
  have hV := logSpace_graphVertices.comp (logSpace_binCSPGraph.comp (logSpace_cspOf.comp hI))
  have hL := ComputableInLogSpace.listLength.comp hV
  have hvi := (ComputableInLogSpace.optionGetD 0).comp
    ((ComputableInLogSpace.getElem? encNat).comp (ComputableInLogSpace.pair hV hi))
  have hfi := logSpace_fwdFirstIdx.comp (ComputableInLogSpace.pair hV hvi)
  exact logSpace_boolAnd (ComputableInLogSpace.unaryLt hi hL)
    (ComputableInLogSpace.unaryEq hfi hi)

private theorem logSpace_fwdCandList :
    ComputableInLogSpace (fun p : BinCSPTDInstance × ℕ => fwdCandList p.1 p.2)
      (encPair encBinCSPTD encUnary) (encList encUnary) := by
  let encA := encPair encBinCSPTD encUnary
  have hI := ComputableInLogSpace.fst encBinCSPTD encUnary
  have hp := ComputableInLogSpace.snd encBinCSPTD encUnary
  have hG := logSpace_binCSPGraph.comp (logSpace_cspOf.comp hI)
  have hV := logSpace_graphVertices.comp hG
  have hL := ComputableInLogSpace.listLength.comp hV
  have hrange : ComputableInLogSpace
      (fun p : BinCSPTDInstance × ℕ => List.range p.1.csp.graph.vertices.length)
      encA (encList encUnary) :=
    (ComputableInLogSpace.mapRangeUnary hL (ComputableInLogSpace.fst encUnary encA)).congr_fun
      fun _ => (List.map_id _).symm
  have hpredRoot : ComputableInLogSpace
      (fun q : (BinCSPTDInstance × ℕ) × ℕ => fwdIsRoot q.1.1 q.2)
      (encPair encA encUnary) encBool := by
    have hqI := hI.comp (ComputableInLogSpace.fst encA encUnary)
    have hqi := ComputableInLogSpace.snd encA encUnary
    have hqF := logSpace_forestOf.comp hqI
    have hqV := logSpace_graphVertices.comp (logSpace_binCSPGraph.comp (logSpace_cspOf.comp hqI))
    have hvi := (ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp (ComputableInLogSpace.pair hqV hqi))
    have hpv := logSpace_parentOf.comp (ComputableInLogSpace.pair hqF hvi)
    exact logSpace_boolAnd (logSpace_fwdIsCanon.comp (ComputableInLogSpace.pair hqI hqi))
      (ComputableInLogSpace.equal hpv hvi)
  have hpredChild : ComputableInLogSpace
      (fun q : (BinCSPTDInstance × ℕ) × ℕ => fwdIsChild q.1.1 q.1.2 q.2)
      (encPair encA encUnary) encBool := by
    have hqA := ComputableInLogSpace.fst encA encUnary
    have hqI := hI.comp hqA
    have hqp := hp.comp hqA
    have hqi := ComputableInLogSpace.snd encA encUnary
    have hqF := logSpace_forestOf.comp hqI
    have hqG := logSpace_binCSPGraph.comp (logSpace_cspOf.comp hqI)
    have hqV := logSpace_graphVertices.comp hqG
    have hvi := (ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp (ComputableInLogSpace.pair hqV hqi))
    have hpv := logSpace_parentOf.comp (ComputableInLogSpace.pair hqF hvi)
    have hparIdx := logSpace_parentIdxOf.comp
      (ComputableInLogSpace.pair (ComputableInLogSpace.pair hqF hqG) hqi)
    exact logSpace_boolAnd
      (logSpace_boolAnd (logSpace_fwdIsCanon.comp (ComputableInLogSpace.pair hqI hqi))
        (logSpace_boolNot (ComputableInLogSpace.equal hpv hvi)))
      (ComputableInLogSpace.unaryEq hparIdx hqp)
  refine (ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq hp hL)
    (ComputableInLogSpace.listFilter hrange hpredRoot)
    (ComputableInLogSpace.listFilter hrange hpredChild)).congr_fun fun ⟨I, p⟩ => by
    unfold fwdCandList
    by_cases h : p = I.csp.graph.vertices.length <;> simp [h]

private theorem logSpace_fwdRangeWeight :
    ComputableInLogSpace
      (fun q : (BinCSPTDInstance × ℕ) × (ℕ × ℕ) =>
        rangeWeight (fwdCandWeight q.1.1 q.1.2) q.2.1 q.2.2)
      (encPair (encPair encBinCSPTD encUnary) (encPair encUnary encUnary)) encUnary := by
  let encIP := encPair encBinCSPTD encUnary
  let encQ := encPair encIP (encPair encUnary encUnary)
  have hIP := ComputableInLogSpace.fst encIP (encPair encUnary encUnary)
  have hI := (ComputableInLogSpace.fst encBinCSPTD encUnary).comp hIP
  have hLH := ComputableInLogSpace.snd encIP (encPair encUnary encUnary)
  have hlo := (ComputableInLogSpace.fst encUnary encUnary).comp hLH
  have hhi := (ComputableInLogSpace.snd encUnary encUnary).comp hLH
  have hcnt := ComputableInLogSpace.unarySub
    (ComputableInLogSpace.unaryAdd hhi (ComputableInLogSpace.const (encMid := encUnary) 1)) hlo
  have hbody : ComputableInLogSpace
      (fun r : ℕ × ((BinCSPTDInstance × ℕ) × (ℕ × ℕ)) =>
        let I := r.2.1.1
        let G := I.csp.graph
        let L := G.vertices.length
        let u := ((fwdCandList I r.2.1.2)[r.2.2.1 + r.1]?).getD 0
        (List.range L).filter fun j =>
          fwdIsCanon I j && isAncInSteps I.forest G (min I.forest.depth L) u j)
      (encPair encUnary encQ) (encList encUnary) := by
    let encR := encPair encUnary encQ
    have ht := ComputableInLogSpace.fst encUnary encQ
    have hq := ComputableInLogSpace.snd encUnary encQ
    have hrIP := hIP.comp hq
    have hrI := hI.comp hq
    have hrG := logSpace_binCSPGraph.comp (logSpace_cspOf.comp hrI)
    have hrV := logSpace_graphVertices.comp hrG
    have hrL := ComputableInLogSpace.listLength.comp hrV
    have hrange : ComputableInLogSpace
        (fun r : ℕ × ((BinCSPTDInstance × ℕ) × (ℕ × ℕ)) =>
          List.range r.2.1.1.csp.graph.vertices.length)
        encR (encList encUnary) :=
      (ComputableInLogSpace.mapRangeUnary hrL (ComputableInLogSpace.fst encUnary encR)).congr_fun
        fun _ => (List.map_id _).symm
    have hidx := ComputableInLogSpace.unaryAdd (hlo.comp hq) ht
    have hcand := logSpace_fwdCandList.comp hrIP
    have hu := (ComputableInLogSpace.optionGetD (encOut := encUnary) 0).comp
      ((ComputableInLogSpace.getElem? encUnary).comp (ComputableInLogSpace.pair hcand hidx))
    have hpred : ComputableInLogSpace
        (fun s : (ℕ × ((BinCSPTDInstance × ℕ) × (ℕ × ℕ))) × ℕ =>
          let I := s.1.2.1.1
          let G := I.csp.graph
          let L := G.vertices.length
          let u := ((fwdCandList I s.1.2.1.2)[s.1.2.2.1 + s.1.1]?).getD 0
          fwdIsCanon I s.2 && isAncInSteps I.forest G (min I.forest.depth L) u s.2)
        (encPair encR encUnary) encBool := by
      have hsR := ComputableInLogSpace.fst encR encUnary
      have hsj := ComputableInLogSpace.snd encR encUnary
      have hsI := hrI.comp hsR
      have hsF := logSpace_forestOf.comp hsI
      have hsG := hrG.comp hsR
      have hsL := hrL.comp hsR
      have hsk := logSpace_minDepthLen (logSpace_elimDepth.comp hsF) hsL
      have hsu := hu.comp hsR
      exact logSpace_boolAnd
        (logSpace_fwdIsCanon.comp (ComputableInLogSpace.pair hsI hsj))
        (logSpace_isAncInSteps.comp
          (ComputableInLogSpace.pair
            (ComputableInLogSpace.pair (ComputableInLogSpace.pair hsF hsG) hsk)
            (ComputableInLogSpace.pair hsu hsj)))
    exact ComputableInLogSpace.listFilter hrange hpred
  have hflat := ComputableInLogSpace.flatMapRangeUnary hcnt hbody
  refine (ComputableInLogSpace.listLength.comp hflat).congr_fun fun ⟨⟨I, p⟩, ⟨lo, hi⟩⟩ => ?_
  simp only [rangeWeight_eq, fwdCandWeight, fwdSubWeight, Function.comp_apply, List.length_flatMap]

private theorem logSpace_fwdWeightedMid :
    ComputableInLogSpace
      (fun q : (BinCSPTDInstance × ℕ) × (ℕ × ℕ) =>
        weightedMid (fwdCandWeight q.1.1 q.1.2) q.2.1 q.2.2)
      (encPair (encPair encBinCSPTD encUnary) (encPair encUnary encUnary)) encUnary := by
  let encIP := encPair encBinCSPTD encUnary
  let encQ := encPair encIP (encPair encUnary encUnary)
  have hIP := ComputableInLogSpace.fst encIP (encPair encUnary encUnary)
  have hLH := ComputableInLogSpace.snd encIP (encPair encUnary encUnary)
  have hlo := (ComputableInLogSpace.fst encUnary encUnary).comp hLH
  have hhi := (ComputableInLogSpace.snd encUnary encUnary).comp hLH
  have hcnt := ComputableInLogSpace.unarySub
    (ComputableInLogSpace.unaryAdd hhi (ComputableInLogSpace.const (encMid := encUnary) 1)) hlo
  have hrange : ComputableInLogSpace
      (fun q : (BinCSPTDInstance × ℕ) × (ℕ × ℕ) => List.range (q.2.2 + 1 - q.2.1))
      encQ (encList encUnary) :=
    (ComputableInLogSpace.mapRangeUnary hcnt (ComputableInLogSpace.fst encUnary encQ)).congr_fun
      fun _ => (List.map_id _).symm
  have hpred : ComputableInLogSpace
      (fun r : ((BinCSPTDInstance × ℕ) × (ℕ × ℕ)) × ℕ =>
        decide (2 * rangeWeight (fwdCandWeight r.1.1.1 r.1.1.2) r.1.2.1 (r.1.2.1 + r.2) <
          rangeWeight (fwdCandWeight r.1.1.1 r.1.1.2) r.1.2.1 r.1.2.2))
      (encPair encQ encUnary) encBool := by
    have hrQ := ComputableInLogSpace.fst encQ encUnary
    have hrt := ComputableInLogSpace.snd encQ encUnary
    have hrIP := hIP.comp hrQ
    have hrLo := hlo.comp hrQ
    have hrHi := hhi.comp hrQ
    have hW1 := logSpace_fwdRangeWeight.comp
      (ComputableInLogSpace.pair hrIP
        (ComputableInLogSpace.pair hrLo (ComputableInLogSpace.unaryAdd hrLo hrt)))
    have hW2 := logSpace_fwdRangeWeight.comp
      (ComputableInLogSpace.pair hrIP (ComputableInLogSpace.pair hrLo hrHi))
    exact (ComputableInLogSpace.unaryLt (ComputableInLogSpace.unaryMulConst 2 hW1) hW2).congr_fun
      fun _ => by simp only [Function.comp_apply, Nat.mul_comm _ 2]
  have hfilt := ComputableInLogSpace.listFilter hrange hpred
  exact ComputableInLogSpace.unaryAdd hlo (ComputableInLogSpace.listLength.comp hfilt)

private theorem logSpace_allowsB :
    ComputableInLogSpace
      (fun p : BinCSPInstance × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        allowsB p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair encBinCSP (encPair (encPair encNat encNat) (encPair encNat encNat))) encBool := by
  let encQ := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encA := encPair encBinCSP encQ
  have hC := logSpace_binCSPConstraints.comp (ComputableInLogSpace.fst encBinCSP encQ)
  have hq := ComputableInLogSpace.snd encBinCSP encQ
  have hu := (ComputableInLogSpace.fst encNat encNat).comp
    ((ComputableInLogSpace.fst _ _).comp hq)
  have hv := (ComputableInLogSpace.snd encNat encNat).comp
    ((ComputableInLogSpace.fst _ _).comp hq)
  have ha := (ComputableInLogSpace.fst encNat encNat).comp
    ((ComputableInLogSpace.snd _ _).comp hq)
  have hb := (ComputableInLogSpace.snd encNat encNat).comp
    ((ComputableInLogSpace.snd _ _).comp hq)
  have hpred : ComputableInLogSpace
      (fun r : (BinCSPInstance × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        let c := r.2
        ((c.1.1 == r.1.2.1.1 && c.1.2 == r.1.2.1.2) &&
          (c.2.1 == r.1.2.2.1 && c.2.2 == r.1.2.2.2)) ||
        ((c.1.1 == r.1.2.1.2 && c.1.2 == r.1.2.1.1) &&
          (c.2.1 == r.1.2.2.2 && c.2.2 == r.1.2.2.1)))
      (encPair encA encQ) encBool := by
    have hrA := ComputableInLogSpace.fst encA encQ
    have hrc := ComputableInLogSpace.snd encA encQ
    have hc11 := (ComputableInLogSpace.fst encNat encNat).comp
      ((ComputableInLogSpace.fst _ _).comp hrc)
    have hc12 := (ComputableInLogSpace.snd encNat encNat).comp
      ((ComputableInLogSpace.fst _ _).comp hrc)
    have hc21 := (ComputableInLogSpace.fst encNat encNat).comp
      ((ComputableInLogSpace.snd _ _).comp hrc)
    have hc22 := (ComputableInLogSpace.snd encNat encNat).comp
      ((ComputableInLogSpace.snd _ _).comp hrc)
    have hru := hu.comp hrA; have hrv := hv.comp hrA
    have hra := ha.comp hrA; have hrb := hb.comp hrA
    have h1 := logSpace_boolAnd
      (logSpace_boolAnd (ComputableInLogSpace.equal hc11 hru)
        (ComputableInLogSpace.equal hc12 hrv))
      (logSpace_boolAnd (ComputableInLogSpace.equal hc21 hra)
        (ComputableInLogSpace.equal hc22 hrb))
    have h2 := logSpace_boolAnd
      (logSpace_boolAnd (ComputableInLogSpace.equal hc11 hrv)
        (ComputableInLogSpace.equal hc12 hru))
      (logSpace_boolAnd (ComputableInLogSpace.equal hc21 hrb)
        (ComputableInLogSpace.equal hc22 hra))
    refine (logSpace_boolOr h1 h2).congr_fun fun r => Bool.eq_iff_iff.2 (by simp)
  exact ComputableInLogSpace.listAny hC hpred

private theorem logSpace_testBitUnary :
    ComputableInLogSpace (fun p : ℕ × ℕ => p.1.testBit p.2)
      (encPair encUnary encUnary) encBool :=
  ComputableInLogSpace.unaryTestBit (ComputableInLogSpace.fst encUnary encUnary)
    (ComputableInLogSpace.snd encUnary encUnary)

/-- `fwdStep` is computable in deterministic logarithmic space. -/
theorem logSpace_fwdStep :
    ComputableInLogSpace fwdStep (encPair encFwdReg encBinCSPTD) (encAROSMCmd encFwdReg) := by
  let encA := encPair encFwdReg encBinCSPTD
  let d0 : FwdPayload := (((0, 0), (0, 0)), ((0, 0), 0))
  have hR : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => p.1) encA encFwdReg :=
    ComputableInLogSpace.fst encFwdReg encBinCSPTD
  have hI : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => p.2) encA encBinCSPTD :=
    ComputableInLogSpace.snd encFwdReg encBinCSPTD
  have hC : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => p.2.csp) encA encBinCSP :=
    logSpace_cspOf.comp hI
  have hF : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => p.2.forest)
      encA encElimForestData := logSpace_forestOf.comp hI
  have hG : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => p.2.csp.graph)
      encA encGraph := logSpace_binCSPGraph.comp hC
  have hV : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => p.2.csp.graph.vertices)
      encA (encList encNat) := logSpace_graphVertices.comp hG
  have hD : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => p.2.csp.domains)
      encA (encList (encPair encNat encNat)) := logSpace_binCSPDomains.comp hC
  have hL : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      p.2.csp.graph.vertices.length) encA encUnary := ComputableInLogSpace.listLength.comp hV
  have hDL : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => p.2.csp.domains.length)
      encA encUnary := ComputableInLogSpace.listLength.comp hD
  have hB : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => fwdBitWidth p.2)
      encA encUnary :=
    ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unarySize hDL)
      (ComputableInLogSpace.const (encMid := encUnary) 1)
  have hCap : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => fwdCap p.2)
      encA encUnary :=
    (ComputableInLogSpace.unaryMulConst 4
      (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryAdd hL hDL)
        (ComputableInLogSpace.const (encMid := encUnary) 4))).congr_fun
      fun _ => by unfold fwdCap; ring
  have hisSome : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => p.1.isSome)
      encA encBool := (logSpace_optionIsSome encFwdPayload).comp hR
  have hpay : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => p.1.getD d0)
      encA encFwdPayload := (ComputableInLogSpace.optionGetD d0).comp hR
  have hpL := (ComputableInLogSpace.fst _ _).comp hpay
  have hpR := (ComputableInLogSpace.snd _ _).comp hpay
  have hpLL := (ComputableInLogSpace.fst _ _).comp hpL
  have hpLR := (ComputableInLogSpace.snd _ _).comp hpL
  have hpRL := (ComputableInLogSpace.fst _ _).comp hpR
  let fTag : FwdReg × BinCSPTDInstance → ℕ := fun p => min (p.1.getD d0).1.1.1 16
  let fA : FwdReg × BinCSPTDInstance → ℕ := fun p => min (p.1.getD d0).1.1.2 (fwdCap p.2)
  let fB : FwdReg × BinCSPTDInstance → ℕ := fun p => min (p.1.getD d0).1.2.1 (fwdCap p.2)
  let fC : FwdReg × BinCSPTDInstance → ℕ := fun p => min (p.1.getD d0).1.2.2 (fwdCap p.2)
  let fD : FwdReg × BinCSPTDInstance → ℕ := fun p => min (p.1.getD d0).2.1.1 (fwdCap p.2)
  let fE : FwdReg × BinCSPTDInstance → ℕ := fun p => min (p.1.getD d0).2.1.2 (fwdCap p.2)
  let fF : FwdReg × BinCSPTDInstance → ℕ := fun p => min (p.1.getD d0).2.2 (fwdCap p.2)
  have htag : ComputableInLogSpace fTag encA encUnary :=
    logSpace_minDepthLen ((ComputableInLogSpace.fst _ _).comp hpLL)
      (ComputableInLogSpace.const (encMid := encUnary) 16)
  have ha : ComputableInLogSpace fA encA encUnary :=
    logSpace_minDepthLen ((ComputableInLogSpace.snd _ _).comp hpLL) hCap
  have hb : ComputableInLogSpace fB encA encUnary :=
    logSpace_minDepthLen ((ComputableInLogSpace.fst _ _).comp hpLR) hCap
  have hc : ComputableInLogSpace fC encA encUnary :=
    logSpace_minDepthLen ((ComputableInLogSpace.snd _ _).comp hpLR) hCap
  have hd : ComputableInLogSpace fD encA encUnary :=
    logSpace_minDepthLen ((ComputableInLogSpace.fst _ _).comp hpRL) hCap
  have he : ComputableInLogSpace fE encA encUnary :=
    logSpace_minDepthLen ((ComputableInLogSpace.snd _ _).comp hpRL) hCap
  have hf : ComputableInLogSpace fF encA encUnary :=
    logSpace_minDepthLen ((ComputableInLogSpace.snd _ _).comp hpR) hCap
  have cU (n : ℕ) : ComputableInLogSpace (fun _ : FwdReg × BinCSPTDInstance => n) encA encUnary :=
    ComputableInLogSpace.const (encMid := encUnary) n
  have mkR {ft fa fb fc fd fe ff : FwdReg × BinCSPTDInstance → ℕ}
      (ht : ComputableInLogSpace ft encA encUnary) (ha' : ComputableInLogSpace fa encA encUnary)
      (hb' : ComputableInLogSpace fb encA encUnary) (hc' : ComputableInLogSpace fc encA encUnary)
      (hd' : ComputableInLogSpace fd encA encUnary) (he' : ComputableInLogSpace fe encA encUnary)
      (hf' : ComputableInLogSpace ff encA encUnary) :
      ComputableInLogSpace (fun p => mkFwdReg (ft p) (fa p) (fb p) (fc p) (fd p) (fe p) (ff p))
        encA encFwdReg :=
    ComputableInLogSpace.optionSome.comp
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair (ComputableInLogSpace.unaryToBinary ht)
            (ComputableInLogSpace.unaryToBinary ha'))
          (ComputableInLogSpace.pair (ComputableInLogSpace.unaryToBinary hb')
            (ComputableInLogSpace.unaryToBinary hc')))
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair (ComputableInLogSpace.unaryToBinary hd')
            (ComputableInLogSpace.unaryToBinary he'))
          (ComputableInLogSpace.unaryToBinary hf')))
  have cNone : ComputableInLogSpace (fun _ : FwdReg × BinCSPTDInstance => (none : Option Bool))
      encA (encOption encBool) := ComputableInLogSpace.const _
  have cSomeF : ComputableInLogSpace (fun _ : FwdReg × BinCSPTDInstance => some false)
      encA (encOption encBool) := ComputableInLogSpace.const _
  have cSomeT : ComputableInLogSpace (fun _ : FwdReg × BinCSPTDInstance => some true)
      encA (encOption encBool) := ComputableInLogSpace.const _
  have hHalt0 : ComputableInLogSpace (fun _ : FwdReg × BinCSPTDInstance => (AROSMCmd.halt 0 :
      AROSMCmd FwdReg)) encA (encAROSMCmd encFwdReg) :=
    logSpace_cmdHalt (ComputableInLogSpace.const (encMid := encNat) 0)
  have hHalt1 : ComputableInLogSpace (fun _ : FwdReg × BinCSPTDInstance => (AROSMCmd.halt 1 :
      AROSMCmd FwdReg)) encA (encAROSMCmd encFwdReg) :=
    logSpace_cmdHalt (ComputableInLogSpace.const (encMid := encNat) 1)
  -- Case none:
  have hCaseNone : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      if checkValidForest p.2.forest p.2.csp.graph = true then
        AROSMCmd.det (some true) (mkFwdReg 0 0 0 0 0 0 0)
      else AROSMCmd.halt 0) encA (encAROSMCmd encFwdReg) :=
    ComputableInLogSpace.ite
      (logSpace_checkValidForest.comp (ComputableInLogSpace.pair hF hG))
      (logSpace_cmdDet cSomeT (mkR (cU 0) (cU 0) (cU 0) (cU 0) (cU 0) (cU 0) (cU 0)))
      hHalt0
  -- Case tag = 0:
  have hrlen : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      (fwdCandList p.2 p.2.csp.graph.vertices.length).length) encA encUnary :=
    ComputableInLogSpace.listLength.comp
      (logSpace_fwdCandList.comp (ComputableInLogSpace.pair hI hL))
  have hCase0 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      if (fwdCandList p.2 p.2.csp.graph.vertices.length).length = 0 then
        AROSMCmd.det (some false) (mkFwdReg 8 0 0 0 0 0 0)
      else AROSMCmd.det (some false)
        (mkFwdReg 1 p.2.csp.graph.vertices.length 0
          ((fwdCandList p.2 p.2.csp.graph.vertices.length).length - 1) 0 0 0))
      encA (encAROSMCmd encFwdReg) :=
    (ComputableInLogSpace.ite
      (ComputableInLogSpace.unaryEq hrlen (cU 0))
      (logSpace_cmdDet cSomeF (mkR (cU 8) (cU 0) (cU 0) (cU 0) (cU 0) (cU 0) (cU 0)))
      (logSpace_cmdDet cSomeF
        (mkR (cU 1) hL (cU 0) (ComputableInLogSpace.unarySub hrlen (cU 1))
          (cU 0) (cU 0) (cU 0)))).congr_fun fun _ => by simp
  -- Case tag = 1:
  have hmidW : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      weightedMid (fwdCandWeight p.2 (fA p)) (fB p) (fC p)) encA encUnary :=
    logSpace_fwdWeightedMid.comp
      (ComputableInLogSpace.pair (ComputableInLogSpace.pair hI ha)
        (ComputableInLogSpace.pair hb hc))
  have huIdx1 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      ((fwdCandList p.2 (fA p))[fB p]?).getD 0) encA encUnary :=
    (ComputableInLogSpace.optionGetD (encOut := encUnary) 0).comp
      ((ComputableInLogSpace.getElem? encUnary).comp
        (ComputableInLogSpace.pair
          (logSpace_fwdCandList.comp (ComputableInLogSpace.pair hI ha)) hb))
  have hCase1 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      let a := fA p; let b := fB p; let c := fC p; let d := fD p
      if b < c then
        let m := weightedMid (fwdCandWeight p.2 a) b c
        if m = b then
          AROSMCmd.univ none (mkFwdReg 1 a b b d 0 0) none (mkFwdReg 1 a (b + 1) c d 0 0)
        else if m = c then
          AROSMCmd.univ none (mkFwdReg 1 a c c d 0 0) none (mkFwdReg 1 a b (c - 1) d 0 0)
        else
          AROSMCmd.univ none (mkFwdReg 1 a b (m - 1) d 0 0) none (mkFwdReg 10 a m c d 0 0)
      else AROSMCmd.det none (mkFwdReg 2 (((fwdCandList p.2 a)[b]?).getD 0) d 0 0 0 0))
      encA (encAROSMCmd encFwdReg) :=
    (ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt hb hc)
      (ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq hmidW hb)
        (logSpace_cmdUniv cNone (mkR (cU 1) ha hb hb hd (cU 0) (cU 0))
          cNone (mkR (cU 1) ha (ComputableInLogSpace.unaryAdd hb (cU 1)) hc hd (cU 0) (cU 0)))
        (ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq hmidW hc)
          (logSpace_cmdUniv cNone (mkR (cU 1) ha hc hc hd (cU 0) (cU 0))
            cNone (mkR (cU 1) ha hb (ComputableInLogSpace.unarySub hc (cU 1)) hd (cU 0) (cU 0)))
          (logSpace_cmdUniv cNone
            (mkR (cU 1) ha hb (ComputableInLogSpace.unarySub hmidW (cU 1)) hd (cU 0) (cU 0))
            cNone (mkR (cU 10) ha hmidW hc hd (cU 0) (cU 0)))))
      (logSpace_cmdDet cNone (mkR (cU 2) huIdx1 hd (cU 0) (cU 0) (cU 0) (cU 0)))).congr_fun
      fun _ => by simp
  -- Case tag = 10:
  have hCase10 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      AROSMCmd.univ none (mkFwdReg 1 (fA p) (fB p) (fB p) (fD p) 0 0)
        none (mkFwdReg 1 (fA p) (fB p + 1) (fC p) (fD p) 0 0)) encA (encAROSMCmd encFwdReg) :=
    logSpace_cmdUniv cNone (mkR (cU 1) ha hb hb hd (cU 0) (cU 0))
      cNone (mkR (cU 1) ha (ComputableInLogSpace.unaryAdd hb (cU 1)) hc hd (cU 0) (cU 0))
  -- Case tag = 2:
  have hDd : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      (p.2.csp.domains[fD p]?).getD (0, 0)) encA (encPair encNat encNat) :=
    (ComputableInLogSpace.optionGetD (encOut := encPair encNat encNat) (0, 0)).comp
      ((ComputableInLogSpace.getElem? (encPair encNat encNat)).comp
        (ComputableInLogSpace.pair hD hd))
  have hVa : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      (p.2.csp.graph.vertices[fA p]?).getD 0) encA encNat :=
    (ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp (ComputableInLogSpace.pair hV ha))
  have hok2 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      decide (fD p < p.2.csp.domains.length) &&
      decide (((p.2.csp.domains[fD p]?).getD (0, 0)).1 = (p.2.csp.graph.vertices[fA p]?).getD 0))
      encA encBool :=
    logSpace_boolAnd (ComputableInLogSpace.unaryLt hd hDL)
      (ComputableInLogSpace.equal ((ComputableInLogSpace.fst encNat encNat).comp hDd) hVa)
  have h2d : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => 2 * fD p) encA encUnary :=
    (ComputableInLogSpace.unaryMulConst 2 hd).congr_fun fun _ => Nat.mul_comm _ _
  have hCase2 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      let a := fA p; let b := fB p; let c := fC p; let d := fD p
      if c < fwdBitWidth p.2 then
        AROSMCmd.exist (some false) (mkFwdReg 3 a b c (2 * d) 0 0)
          (some true) (mkFwdReg 3 a b c (2 * d + 1) 0 0)
      else if (decide (d < p.2.csp.domains.length) &&
          decide (((p.2.csp.domains[d]?).getD (0, 0)).1 =
            (p.2.csp.graph.vertices[a]?).getD 0)) = true then
        if b = 0 then
          AROSMCmd.univ none (mkFwdReg 8 0 0 0 0 0 0) none (mkFwdReg 7 a b 0 0 0 0)
        else
          AROSMCmd.univ none (mkFwdReg 4 a b d 0 (b - 1) 0) none (mkFwdReg 7 a b 0 0 0 0)
      else AROSMCmd.halt 1) encA (encAROSMCmd encFwdReg) :=
    (ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt hc hB)
      (logSpace_cmdExist cSomeF (mkR (cU 3) ha hb hc h2d (cU 0) (cU 0))
        cSomeT (mkR (cU 3) ha hb hc (ComputableInLogSpace.unaryAdd h2d (cU 1)) (cU 0) (cU 0)))
      (ComputableInLogSpace.ite hok2
        (ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq hb (cU 0))
          (logSpace_cmdUniv cNone (mkR (cU 8) (cU 0) (cU 0) (cU 0) (cU 0) (cU 0) (cU 0))
            cNone (mkR (cU 7) ha hb (cU 0) (cU 0) (cU 0) (cU 0)))
          (logSpace_cmdUniv cNone
            (mkR (cU 4) ha hb hd (cU 0) (ComputableInLogSpace.unarySub hb (cU 1)) (cU 0))
            cNone (mkR (cU 7) ha hb (cU 0) (cU 0) (cU 0) (cU 0))))
        hHalt1)).congr_fun fun _ => by simp
  -- Case tag = 3:
  have hp3 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      some (decide (fD p % 2 = 0))) encA (encOption encBool) :=
    ComputableInLogSpace.optionSome.comp
      (ComputableInLogSpace.unaryEq (ComputableInLogSpace.unaryMod hd (cU 2)) (cU 0))
  have hCase3 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      AROSMCmd.det (some (decide (fD p % 2 = 0)))
        (mkFwdReg 2 (fA p) (fB p) (fC p + 1) (fD p) 0 0)) encA (encAROSMCmd encFwdReg) :=
    logSpace_cmdDet hp3
      (mkR (cU 2) ha hb (ComputableInLogSpace.unaryAdd hc (cU 1)) hd (cU 0) (cU 0))
  -- Case tag = 4:
  have hmid4 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => (fD p + fE p) / 2)
      encA encUnary := ComputableInLogSpace.unaryDiv (ComputableInLogSpace.unaryAdd hd he) (cU 2)
  let fAncIdx : FwdReg × BinCSPTDInstance → ℕ := fun p =>
    (parentIdxOf p.2.forest p.2.csp.graph)^[min (fB p - fD p) p.2.csp.graph.vertices.length]
      (min (fA p) p.2.csp.graph.vertices.length)
  have hancIdx : ComputableInLogSpace fAncIdx encA encUnary :=
    logSpace_iterParentIdx.comp
      (ComputableInLogSpace.pair (ComputableInLogSpace.pair hF hG)
        (ComputableInLogSpace.pair (ComputableInLogSpace.unarySub hb hd) ha))
  have hVanc : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      (p.2.csp.graph.vertices[fAncIdx p]?).getD 0) encA encNat :=
    (ComputableInLogSpace.optionGetD 0).comp
      ((ComputableInLogSpace.getElem? encNat).comp (ComputableInLogSpace.pair hV hancIdx))
  have hadj4 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      isAdjB p.2.csp.graph ((p.2.csp.graph.vertices[fAncIdx p]?).getD 0)
        ((p.2.csp.graph.vertices[fA p]?).getD 0)) encA encBool :=
    computableInLogSpace_isAdjB.comp
      (ComputableInLogSpace.pair (ComputableInLogSpace.pair hG hVanc) hVa)
  have hCase4 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      let a := fA p; let b := fB p; let c := fC p; let d := fD p; let e := fE p
      if d < e then
        let mid := (d + e) / 2
        AROSMCmd.univ none (mkFwdReg 4 a b c d mid 0) none (mkFwdReg 4 a b c (mid + 1) e 0)
      else if isAdjB p.2.csp.graph ((p.2.csp.graph.vertices[fAncIdx p]?).getD 0)
          ((p.2.csp.graph.vertices[a]?).getD 0) = true then
        AROSMCmd.det none (mkFwdReg 5 a b c d 0 0)
      else AROSMCmd.halt 0) encA (encAROSMCmd encFwdReg) :=
    (ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt hd he)
      (logSpace_cmdUniv cNone (mkR (cU 4) ha hb hc hd hmid4 (cU 0))
        cNone (mkR (cU 4) ha hb hc (ComputableInLogSpace.unaryAdd hmid4 (cU 1)) he (cU 0)))
      (ComputableInLogSpace.ite hadj4
        (logSpace_cmdDet cNone (mkR (cU 5) ha hb hc hd (cU 0) (cU 0)))
        hHalt0)).congr_fun fun _ => by simp
  -- Case tag = 5:
  have hDc : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      (p.2.csp.domains[fC p]?).getD (0, 0)) encA (encPair encNat encNat) :=
    (ComputableInLogSpace.optionGetD (encOut := encPair encNat encNat) (0, 0)).comp
      ((ComputableInLogSpace.getElem? (encPair encNat encNat)).comp
        (ComputableInLogSpace.pair hD hc))
  have hDf : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      (p.2.csp.domains[fF p]?).getD (0, 0)) encA (encPair encNat encNat) :=
    (ComputableInLogSpace.optionGetD (encOut := encPair encNat encNat) (0, 0)).comp
      ((ComputableInLogSpace.getElem? (encPair encNat encNat)).comp
        (ComputableInLogSpace.pair hD hf))
  have hallow5 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      allowsB p.2.csp ((p.2.csp.graph.vertices[fAncIdx p]?).getD 0)
        ((p.2.csp.graph.vertices[fA p]?).getD 0)
        ((p.2.csp.domains[fF p]?).getD (0, 0)).2
        ((p.2.csp.domains[fC p]?).getD (0, 0)).2) encA encBool :=
    logSpace_allowsB.comp
      (ComputableInLogSpace.pair hC
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair hVanc hVa)
          (ComputableInLogSpace.pair
            ((ComputableInLogSpace.snd encNat encNat).comp hDf)
            ((ComputableInLogSpace.snd encNat encNat).comp hDc))))
  have hok5 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      decide (fF p < p.2.csp.domains.length) &&
      decide (((p.2.csp.domains[fF p]?).getD (0, 0)).1 =
        (p.2.csp.graph.vertices[fAncIdx p]?).getD 0) &&
      allowsB p.2.csp ((p.2.csp.graph.vertices[fAncIdx p]?).getD 0)
        ((p.2.csp.graph.vertices[fA p]?).getD 0)
        ((p.2.csp.domains[fF p]?).getD (0, 0)).2
        ((p.2.csp.domains[fC p]?).getD (0, 0)).2) encA encBool :=
    logSpace_boolAnd
      (logSpace_boolAnd (ComputableInLogSpace.unaryLt hf hDL)
        (ComputableInLogSpace.equal ((ComputableInLogSpace.fst encNat encNat).comp hDf) hVanc))
      hallow5
  have h2f : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => 2 * fF p) encA encUnary :=
    (ComputableInLogSpace.unaryMulConst 2 hf).congr_fun fun _ => Nat.mul_comm _ _
  have hCase5 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      let a := fA p; let b := fB p; let c := fC p; let d := fD p; let e := fE p; let f := fF p
      if e < fwdBitWidth p.2 then
        AROSMCmd.exist none (mkFwdReg 5 a b c d (e + 1) (2 * f))
          none (mkFwdReg 5 a b c d (e + 1) (2 * f + 1))
      else if (decide (f < p.2.csp.domains.length) &&
          decide (((p.2.csp.domains[f]?).getD (0, 0)).1 =
            (p.2.csp.graph.vertices[fAncIdx p]?).getD 0) &&
          allowsB p.2.csp ((p.2.csp.graph.vertices[fAncIdx p]?).getD 0)
            ((p.2.csp.graph.vertices[a]?).getD 0)
            ((p.2.csp.domains[f]?).getD (0, 0)).2
            ((p.2.csp.domains[c]?).getD (0, 0)).2) = true then
        AROSMCmd.det none (mkFwdReg 6 d f 0 (fwdBitWidth p.2 - 1) 0 0)
      else AROSMCmd.halt 1) encA (encAROSMCmd encFwdReg) :=
    (ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt he hB)
      (logSpace_cmdExist cNone
        (mkR (cU 5) ha hb hc hd (ComputableInLogSpace.unaryAdd he (cU 1)) h2f)
        cNone (mkR (cU 5) ha hb hc hd (ComputableInLogSpace.unaryAdd he (cU 1))
          (ComputableInLogSpace.unaryAdd h2f (cU 1))))
      (ComputableInLogSpace.ite hok5
        (logSpace_cmdDet cNone
          (mkR (cU 6) hd hf (cU 0) (ComputableInLogSpace.unarySub hB (cU 1)) (cU 0) (cU 0)))
        hHalt1)).congr_fun fun _ => by simp
  -- Case tag = 6:
  have hmid6 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => (fC p + fD p) / 2)
      encA encUnary := ComputableInLogSpace.unaryDiv (ComputableInLogSpace.unaryAdd hc hd) (cU 2)
  have hbit6 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      (fB p).testBit (fwdBitWidth p.2 - 1 - fC p)) encA encBool :=
    logSpace_testBitUnary.comp
      (ComputableInLogSpace.pair hb
        (ComputableInLogSpace.unarySub (ComputableInLogSpace.unarySub hB (cU 1)) hc))
  have hbitOff := ComputableInLogSpace.ite hbit6 (cU 0) (cU 1)
  have h2B : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => 2 * fwdBitWidth p.2)
      encA encUnary :=
    (ComputableInLogSpace.unaryMulConst 2 hB).congr_fun fun _ => Nat.mul_comm _ _
  have h2c : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance => 2 * fC p) encA encUnary :=
    (ComputableInLogSpace.unaryMulConst 2 hc).congr_fun fun _ => Nat.mul_comm _ _
  have hidx6 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      2 + fA p * (2 * fwdBitWidth p.2) + 2 * fC p +
        if (fB p).testBit (fwdBitWidth p.2 - 1 - fC p) then 0 else 1) encA encNat :=
    ComputableInLogSpace.unaryToBinary
      (ComputableInLogSpace.unaryAdd
        (ComputableInLogSpace.unaryAdd
          (ComputableInLogSpace.unaryAdd (cU 2) (ComputableInLogSpace.unaryMul ha h2B))
          h2c)
        hbitOff)
  have hCase6 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      let a := fA p; let b := fB p; let c := fC p; let d := fD p
      if c < d then
        let mid := (c + d) / 2
        AROSMCmd.univ none (mkFwdReg 6 a b c mid 0 0) none (mkFwdReg 6 a b (mid + 1) d 0 0)
      else
        AROSMCmd.halt (2 + a * (2 * fwdBitWidth p.2) + 2 * c +
          if b.testBit (fwdBitWidth p.2 - 1 - c) then 0 else 1)) encA (encAROSMCmd encFwdReg) :=
    (ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt hc hd)
      (logSpace_cmdUniv cNone (mkR (cU 6) ha hb hc hmid6 (cU 0) (cU 0))
        cNone (mkR (cU 6) ha hb (ComputableInLogSpace.unaryAdd hmid6 (cU 1)) hd (cU 0) (cU 0)))
      (logSpace_cmdHalt hidx6)).congr_fun fun _ => by simp
  -- Case tag = 7:
  have hclen : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      (fwdCandList p.2 (fA p)).length) encA encUnary :=
    ComputableInLogSpace.listLength.comp
      (logSpace_fwdCandList.comp (ComputableInLogSpace.pair hI ha))
  have hCase7 : ComputableInLogSpace (fun p : FwdReg × BinCSPTDInstance =>
      let clen := (fwdCandList p.2 (fA p)).length
      if clen = 0 then AROSMCmd.halt 0
      else AROSMCmd.det none (mkFwdReg 1 (fA p) 0 (clen - 1) (fB p + 1) 0 0))
      encA (encAROSMCmd encFwdReg) :=
    (ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq hclen (cU 0))
      hHalt0
      (logSpace_cmdDet cNone
        (mkR (cU 1) ha (cU 0) (ComputableInLogSpace.unarySub hclen (cU 1))
          (ComputableInLogSpace.unaryAdd hb (cU 1)) (cU 0) (cU 0)))).congr_fun fun _ => by simp
  -- Combine all tags:
  have hSome :=
    ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq htag (cU 0)) hCase0 <|
    ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq htag (cU 1)) hCase1 <|
    ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq htag (cU 10)) hCase10 <|
    ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq htag (cU 2)) hCase2 <|
    ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq htag (cU 3)) hCase3 <|
    ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq htag (cU 4)) hCase4 <|
    ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq htag (cU 5)) hCase5 <|
    ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq htag (cU 6)) hCase6 <|
    ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq htag (cU 7)) hCase7 <|
    ComputableInLogSpace.ite (ComputableInLogSpace.unaryEq htag (cU 8)) hHalt0 hHalt1
  refine (ComputableInLogSpace.ite hisSome hSome hCaseNone).congr_fun fun ⟨r, I⟩ => ?_
  cases r with
  | none => rfl
  | some p =>
    rcases p with ⟨⟨⟨tag0, a0⟩, ⟨b0, c0⟩⟩, ⟨⟨d0, e0⟩, f0⟩⟩
    dsimp only [fwdStep, fTag, fA, fB, fC, fD, fE, fF, fAncIdx, Option.isSome_some,
      Option.getD_some]
    simp only [↓reduceIte, decide_eq_true_eq]

end

end Papers.arxiv_2208_12543
