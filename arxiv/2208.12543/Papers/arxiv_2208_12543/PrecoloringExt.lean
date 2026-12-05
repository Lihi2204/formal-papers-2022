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

public import Papers.arxiv_2208_12543.PrecoloringExtHard
public import Papers.arxiv_2208_12543.PrecoloringExtCore
public import Papers.arxiv_2208_12543.ListColoringMem
public import CslibFrontier.Computability.Complexity.Parameterized
import Papers.arxiv_2208_12543.PrecoloringExtPoly
import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Precoloring Extension Parameterized by Vertex Cover and Treedepth Modulator (Appendix C.2)

This module proves the full Appendix C.2 corollary of Bodlaender, Groenland, and Pilipczuk
(`arXiv:2208.12543`):

* `precoloring_vc_fpt`: `PrecoloringExtension` parameterized by `vertexCoverNum` belongs to `FPT`.
* `precoloring_mod_even_mem`: for every `d ≥ 2`, `PrecoloringExtension` parameterized by
  `graphModToTreedepth d` belongs to `W[2d - 2]`.
* `cor_precoloring_extension`: unified statement combining `precoloring_vc_fpt`,
  `precoloring_mod_odd_hard`, and `precoloring_mod_even_mem`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

/-! ### Part 3: Small-palette FPT solver and VC large-palette FPT solver -/

section Solvers

private theorem poly_any {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → List β} {p : α × β → Bool}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hp : ComputableInPolyTime p (encPair encA encB) encBool) :
    ComputableInPolyTime (fun a => (f a).any fun b => p (a, b)) encA encBool :=
  ComputableInPolyTime.anyWithInput (test := fun a b => p (a, b)) hf hp

private theorem poly_filter {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → List β} {p : α × β → Bool}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hp : ComputableInPolyTime p (encPair encA encB) encBool) :
    ComputableInPolyTime (fun a => (f a).filter fun b => p (a, b)) encA (encList encB) :=
  ComputableInPolyTime.filterWithInput (test := fun a b => p (a, b)) hf hp

private theorem poly_map {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : α → List β} {g : α × β → γ}
    (hf : ComputableInPolyTime f encA (encList encB))
    (hg : ComputableInPolyTime g (encPair encA encB) encC) :
    ComputableInPolyTime (fun a => (f a).map fun b => g (a, b)) encA (encList encC) :=
  ComputableInPolyTime.mapWithInput (f := fun a b => g (a, b)) hf hg

private lemma length_encList_ge_length {α : Type} (encA : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList encA l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    omega

private lemma encPrecol_graph_le (I : PrecoloringInstance) :
    (encGraph I.graph).length ≤ (encPrecoloring I).length := by
  change (encGraph I.graph).length ≤
    (encPair encGraph (encPair (encList encNat) (encList (encPair encNat encNat)))
      (I.graph, (I.colors, I.precoloring))).length
  rw [length_encPair]; dsimp only; omega

private lemma encPrecol_colors_le (I : PrecoloringInstance) :
    (encList encNat I.colors).length ≤ (encPrecoloring I).length := by
  change (encList encNat I.colors).length ≤
    (encPair encGraph (encPair (encList encNat) (encList (encPair encNat encNat)))
      (I.graph, (I.colors, I.precoloring))).length
  rw [length_encPair, length_encPair]; dsimp only; omega

private lemma precol_vertices_len_le (I : PrecoloringInstance) :
    I.graph.vertices.length ≤ (encPrecoloring I).length := by
  have h1 := length_encList_ge_length encNat I.graph.vertices
  have h2 : (encList encNat I.graph.vertices).length ≤ (encGraph I.graph).length := by
    change (encList encNat I.graph.vertices).length ≤
      (encPair (encList encNat) (encList (encPair encNat encNat))
        (I.graph.vertices, I.graph.edges)).length
    rw [length_encPair]; dsimp only; omega
  exact h1.trans (h2.trans (encPrecol_graph_le I))

private lemma precol_colors_len_le (I : PrecoloringInstance) :
    I.colors.length ≤ (encPrecoloring I).length :=
  (length_encList_ge_length encNat I.colors).trans (encPrecol_colors_le I)

private lemma list_dedup_length_le {α : Type*} [DecidableEq α] (l : List α) :
    l.dedup.length ≤ l.length := l.dedup_sublist.length_le

private lemma nodup_subset_length_le {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  calc l₁.length = l₁.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ l₂.toFinset.card := Finset.card_le_card fun x hx =>
        List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx))
    _ ≤ l₂.length := List.toFinset_card_le l₂

private lemma encListNat_replicate_le (n v : ℕ) :
    (encList encNat (List.replicate n v)).length ≤ n * (2 * (v + 1) + 1) :=
  (encListNat_length_le (B := v) (fun x hx => by
    rw [List.mem_replicate] at hx; exact le_of_eq hx.2)).trans (by simp)

/-- For any fixed `d ≥ 1`, deciding `I ∈ PrecoloringExtension` in the small-palette regime
`I.colors.dedup.length ≤ d + W.length` is in `ComputableInFPTTime` parameterized by
`graphModToTreedepth d`. -/
private theorem precolSmallPalette_fpt (d : ℕ) (hd : 1 ≤ d) :
    ∃ solve : PrecoloringInstance → Bool,
      ComputableInFPTTime solve encPrecoloring encBool (fun I => graphModToTreedepth d I.graph) ∧
      ∀ I, I.colors.dedup.length ≤ d + (approxModTreedepth d I.graph).1.length →
        (solve I = true ↔ I ∈ PrecoloringExtension) := by
  let bases : PrecoloringInstance → List ℕ := fun I =>
    let W := (approxModTreedepth d I.graph).1
    let C := I.colors.dedup
    if precolValidB I C && decide (C.length ≤ d + W.length) then List.replicate W.length C.length
    else [0]
  let check : PrecoloringInstance × List ℕ → Bool := fun p =>
    let I := p.1
    let xs := p.2
    let rem := approxModRem d I.graph
    let W := (approxModTreedepth d I.graph).1
    let P := (approxModTreedepth d I.graph).2
    let C := I.colors.dedup
    precolValidB I C &&
      extendForest d I rem P C
        ((List.range W.length).map fun i => (W.getD i 0, C.getD (xs.getD i 0) 0))
  have hbases_poly : ComputableInPolyTime bases encPrecoloring (encList encNat) := by
    have hb := ComputableInPolyTime.unary_to_binary
    have hW := (ComputableInPolyTime.fst _ _).comp
      ((computableInPolyTime_approxModTreedepth d).comp poly_precolGraph)
    have hC := poly_listNat_dedup poly_precolColors
    have hWlenU := (ComputableInPolyTime.length_list encNat).comp hW
    have hClenB := hb.comp ((ComputableInPolyTime.length_list encNat).comp hC)
    have hWlenB := hb.comp hWlenU
    have hValid := poly_precolValidB.comp (ComputableInPolyTime.id'.prod hC)
    have hLe := poly_binary_le hClenB
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const d) hWlenB)
    have hRep : ComputableInPolyTime
        (fun I : PrecoloringInstance =>
          List.replicate (approxModTreedepth d I.graph).1.length I.colors.dedup.length)
        encPrecoloring (encList encNat) :=
      (poly_map (ComputableInPolyTime.range.comp hWlenU)
        (hClenB.comp (ComputableInPolyTime.fst encPrecoloring encUnary))).of_enc_eq fun I =>
        congrArg (encList encNat) <| List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    exact (ComputableInPolyTime.ite (poly_bool_and hValid hLe) hRep
      (ComputableInPolyTime.const [0])).of_enc_eq fun I => congrArg (encList encNat) <| by
        dsimp only [bases, Function.comp_apply]
  have hcheck_poly : ComputableInPolyTime check
      (encPair encPrecoloring (encList encNat)) encBool := by
    let enc0 := encPair encPrecoloring (encList encNat)
    have hI : ComputableInPolyTime (fun p : PrecoloringInstance × List ℕ => p.1) enc0
        encPrecoloring := ComputableInPolyTime.fst _ _
    have hxs : ComputableInPolyTime (fun p : PrecoloringInstance × List ℕ => p.2) enc0
        (encList encNat) := ComputableInPolyTime.snd _ _
    have hG := poly_precolGraph.comp hI
    have hRem := (computableInPolyTime_approxModRem d).comp hG
    have hMod := (computableInPolyTime_approxModTreedepth d).comp hG
    have hW := (ComputableInPolyTime.fst _ _).comp hMod
    have hP := (ComputableInPolyTime.snd _ _).comp hMod
    have hC := poly_listNat_dedup (poly_precolColors.comp hI)
    have hValid := poly_precolValidB.comp (hI.prod hC)
    have hWlenU := (ComputableInPolyTime.length_list encNat).comp hW
    have hAssign : ComputableInPolyTime
        (fun p : PrecoloringInstance × List ℕ =>
          let W := (approxModTreedepth d p.1.graph).1
          let C := p.1.colors.dedup
          (List.range W.length).map fun i => (W.getD i 0, C.getD (p.2.getD i 0) 0))
        enc0 (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hWlenU) ?_
      have hp1 := ComputableInPolyTime.fst enc0 encUnary
      have hi1 := ComputableInPolyTime.snd enc0 encUnary
      have hw := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hW.comp hp1) hi1
      have hidxB := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hxs.comp hp1) hi1
      have hClenU := (ComputableInPolyTime.length_list encNat).comp (hC.comp hp1)
      have hc : ComputableInPolyTime
          (fun q : (PrecoloringInstance × List ℕ) × ℕ =>
            q.1.1.colors.dedup.getD (q.1.2.getD q.2 0) 0)
          (encPair enc0 encUnary) encNat := by
        have hfilt := poly_filter (ComputableInPolyTime.range.comp hClenU) (by
          have hq := ComputableInPolyTime.fst (encPair enc0 encUnary) encUnary
          have hj := ComputableInPolyTime.snd (encPair enc0 encUnary) encUnary
          exact poly_binary_beq (ComputableInPolyTime.unary_to_binary.comp hj) (hidxB.comp hq))
        have hjU := ComputableInPolyTime.listGetDWithInput (fallback := 0) hfilt
          (ComputableInPolyTime.const (encOut := encUnary) 0)
        have hval := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hC.comp hp1) hjU
        refine (ComputableInPolyTime.ite (poly_list_isEmpty hfilt)
          (ComputableInPolyTime.const 0) hval).of_enc_eq fun q => congrArg encNat <| by
            dsimp only [Function.comp_apply]
            set C := q.1.1.colors.dedup
            set idx := q.1.2.getD q.2 0
            change C.getD idx 0 =
              (if ((List.range C.length).filter fun b => b == idx).isEmpty then 0
              else C.getD (((List.range C.length).filter fun b => b == idx).getD 0 0) 0)
            by_cases hlt : idx < C.length
            · have hfilt_eq : (List.range C.length).filter (fun j => j == idx) = [idx] := by
                have hnd : ((List.range C.length).filter fun j => j == idx).Nodup :=
                  List.nodup_range.filter _
                have hmem : ∀ j, j ∈ (List.range C.length).filter (fun j => j == idx) ↔ j = idx :=
                  fun j => by simp only [List.mem_filter, List.mem_range, beq_iff_eq]; omega
                cases hf : (List.range C.length).filter (fun j => j == idx) with
                | nil => exfalso; exact List.not_mem_nil (hf ▸ (hmem idx).2 rfl)
                | cons a as =>
                  have ha : a = idx := (hmem a).1 (hf ▸ List.mem_cons_self)
                  subst ha
                  cases as with
                  | nil => rfl
                  | cons b bs =>
                    have hb : b = idx := (hmem b).1 (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                    rw [hf] at hnd; simp [hb] at hnd
              rw [hfilt_eq]; rfl
            · have hfilt_eq : (List.range C.length).filter (fun j => j == idx) = [] := by
                rw [List.filter_eq_nil_iff]
                intro j hj; simp only [List.mem_range] at hj
                simp only [beq_iff_eq]; omega
              rw [hfilt_eq, List.getD_eq_default C 0 (Nat.le_of_not_lt hlt)]; rfl
      exact hw.prod hc
    have hExt := (poly_extendForest d).comp (((hI.prod hRem).prod (hP.prod hC)).prod hAssign)
    exact (poly_bool_and hValid hExt).of_enc_eq fun _ => rfl
  obtain ⟨dec, hdec_fpt, hdec_iff⟩ := odomSearch_computableInFPTTime
    (κ := fun I => graphModToTreedepth d I.graph)
    (F_len := fun k => tdObstructionBound d * k + 1)
    (F_base := fun k => d + tdObstructionBound d * k)
    hbases_poly hcheck_poly
    (fun I => by
      obtain ⟨_, _, _, hWle, _⟩ := approxModTreedepth_spec d I.graph
      dsimp only [bases]; split_ifs <;> simp; omega)
    (fun I b hb => by
      obtain ⟨_, _, _, hWle, _⟩ := approxModTreedepth_spec d I.graph
      dsimp only [bases] at hb
      split_ifs at hb with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨_, rfl⟩ := List.mem_replicate.1 hb; omega
      · simp only [List.mem_singleton] at hb; subst hb; omega)
    (fun I => by
      obtain ⟨hWnd, hWV, _, _, _⟩ := approxModTreedepth_spec d I.graph
      have hWlen : (approxModTreedepth d I.graph).1.length ≤ (encPrecoloring I).length :=
        (nodup_subset_length_le hWnd hWV).trans (precol_vertices_len_le I)
      have hClen : I.colors.dedup.length ≤ (encPrecoloring I).length :=
        (list_dedup_length_le _).trans (precol_colors_len_le I)
      dsimp only [bases]
      split_ifs
      · have h1 := encListNat_replicate_le (approxModTreedepth d I.graph).1.length
          I.colors.dedup.length
        set M := (encPrecoloring I).length
        have h2 : (approxModTreedepth d I.graph).1.length * (2 * (I.colors.dedup.length + 1) + 1) ≤
            M * (2 * (M + 1) + 1) :=
          Nat.mul_le_mul hWlen (by omega)
        nlinarith
      · simp [encList_cons, encList_nil, encNat_apply]; nlinarith)
    (fun I => by
      obtain ⟨hWnd, hWV, _, _, _⟩ := approxModTreedepth_spec d I.graph
      have hWlen : (approxModTreedepth d I.graph).1.length ≤ (encPrecoloring I).length :=
        (nodup_subset_length_le hWnd hWV).trans (precol_vertices_len_le I)
      dsimp only [bases]; split_ifs <;> simp; omega)
    (fun I b hb => by
      have hClen : I.colors.dedup.length ≤ (encPrecoloring I).length :=
        (list_dedup_length_le _).trans (precol_colors_len_le I)
      dsimp only [bases] at hb
      split_ifs at hb
      · obtain ⟨_, rfl⟩ := List.mem_replicate.1 hb; omega
      · simp only [List.mem_singleton] at hb; subst hb; omega)
  refine ⟨dec, hdec_fpt, fun I hCle => ?_⟩
  rw [hdec_iff]
  obtain ⟨hWnd, hWV, hrem_iff, _, hval⟩ := approxModTreedepth_spec d I.graph
  set W := (approxModTreedepth d I.graph).1
  set rem := approxModRem d I.graph
  set P := (approxModTreedepth d I.graph).2
  set C := I.colors.dedup
  have hC_eq : ∀ c, c ∈ C ↔ c ∈ I.colors := fun c => List.mem_dedup
  by_cases hpre : precolValidB I C = true
  · have hbases_eq : bases I = List.replicate W.length C.length := by
      simp [bases, W, C, hpre, hCle]
    rw [hbases_eq]
    constructor
    · rintro ⟨xs, hxs_val, hchk⟩
      dsimp only [check] at hchk
      change precolValidB I C &&
        extendForest d I rem P C
          ((List.range W.length).map fun i => (W.getD i 0, C.getD (xs.getD i 0) 0)) = true at hchk
      rw [hpre, Bool.true_and] at hchk
      set assignW := (List.range W.length).map fun i => (W.getD i 0, C.getD (xs.getD i 0) 0)
      have hmap : assignW.map Prod.fst = W := by
        refine List.ext_getElem (by simp [assignW]) fun i hi1 hi2 => ?_
        simp only [assignW, List.getElem_map, List.getElem_range]
        exact List.getD_eq_getElem W 0 hi2
      obtain ⟨f, _, hfC, hfPre, hfProp⟩ :=
        (extendForest_eq_true_iff hval hpre hWnd hWV hrem_iff hmap).1 hchk
      exact ⟨f, fun v hv => (hC_eq _).1 (hfC v hv), hfPre, hfProp⟩
    · rintro ⟨f, hfC, hfPre, hfProp⟩
      have hidx : ∀ i < W.length, ∃ j < C.length, C.getD j 0 = f (W.getD i 0) := fun i hi => by
        have hwV : W.getD i 0 ∈ I.graph.vertices :=
          hWV _ (List.getD_eq_getElem W 0 hi ▸ List.getElem_mem hi)
        have hfc : f (W.getD i 0) ∈ C := (hC_eq _).2 (hfC _ hwV)
        obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hfc
        exact ⟨j, hj, by rw [List.getD_eq_getElem C 0 hj, hcj]⟩
      let xs : List ℕ := (List.range W.length).map fun i =>
        if h : i < W.length then (hidx i h).choose else 0
      have hxs_val : OdomValid (List.replicate W.length C.length) xs := by
        have haux : ∀ (n : ℕ) (g : ℕ → ℕ), (∀ i < n, g i < C.length) →
            OdomValid (List.replicate n C.length) ((List.range n).map g) := by
          intro n
          induction n with
          | zero => intro _ _; trivial
          | succ n ih =>
            intro g hg
            rw [List.replicate_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
            exact ⟨hg 0 (Nat.succ_pos n), ih (fun i => g (i + 1)) fun i hi =>
              hg (i + 1) (Nat.succ_lt_succ hi)⟩
        exact haux W.length _ fun i hi => by
          simp only [hi, ↓reduceDIte]; exact (hidx i hi).choose_spec.1
      refine ⟨xs, hxs_val, ?_⟩
      change precolValidB I C &&
        extendForest d I rem P C
          ((List.range W.length).map fun i => (W.getD i 0, C.getD (xs.getD i 0) 0)) = true
      rw [hpre, Bool.true_and]
      set assignW := (List.range W.length).map fun i => (W.getD i 0, C.getD (xs.getD i 0) 0)
      have hmap : assignW.map Prod.fst = W := by
        refine List.ext_getElem (by simp [assignW]) fun i hi1 hi2 => ?_
        simp only [assignW, List.getElem_map, List.getElem_range]
        exact List.getD_eq_getElem W 0 hi2
      refine (extendForest_eq_true_iff hval hpre hWnd hWV hrem_iff hmap).2
        ⟨f, ?_, fun v hv => (hC_eq _).2 (hfC v hv), hfPre, hfProp⟩
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      rw [List.mem_range] at hi
      dsimp only
      have hxget : xs.getD i 0 = (hidx i hi).choose := by
        rw [List.getD_eq_getElem xs 0 (by simp [xs, hi])]
        simp [xs, hi]
      rw [hxget, (hidx i hi).choose_spec.2]
  · have hbases_eq : bases I = [0] := by simp [bases, C, hpre]
    rw [hbases_eq]
    constructor
    · rintro ⟨xs, hxs_val, _⟩
      cases xs with
      | nil => exact False.elim hxs_val
      | cons x xs => exact absurd hxs_val.1 (Nat.not_lt_zero x)
    · rintro ⟨f, hfC, hfPre, hfProp⟩
      exfalso; apply hpre
      refine (precolValidB_eq_true_iff I C).2 ⟨?_, ?_, ?_⟩
      · intro p hp hpV; rw [← hfPre p hp hpV]; exact (hC_eq _).2 (hfC p.1 hpV)
      · intro p hp q hq hpV hqV heq; rw [← hfPre p hp hpV, ← hfPre q hq hqV, heq]
      · intro p hp q hq hpV hqV hadj; rw [← hfPre p hp hpV, ← hfPre q hq hqV]
        exact hfProp p.1 hpV q.1 hqV hadj

/-- Truncation lemma for `d = 1` (vertex cover) in the large-palette regime `1 + |W| < |C|`:
a proper list coloring on `keepV ⊆ W` with full lists `L(v)` exists iff one exists with lists
truncated to `.take W.length`. -/
private theorem vc_list_truncate_iff {I : PrecoloringInstance} {W : List ℕ} {C : List ℕ}
    (hWnd : W.Nodup) (hCnd : C.Nodup) :
    let keepV := W.filter fun v => !I.precoloring.any fun p => p.1 == v
    let avail : ℕ → List ℕ := fun v =>
      C.filter fun c => !I.precoloring.any fun p =>
        decide (p.1 ∈ I.graph.vertices) && isAdjB I.graph v p.1 && (p.2 == c)
    (∃ f : ℕ → ℕ, (∀ v ∈ keepV, f v ∈ avail v) ∧
      (∀ u ∈ keepV, ∀ v ∈ keepV, I.graph.toSimpleGraph.Adj u v → f u ≠ f v)) ↔
    (∃ f : ℕ → ℕ, (∀ v ∈ keepV, f v ∈ (avail v).take W.length) ∧
      (∀ u ∈ keepV, ∀ v ∈ keepV, I.graph.toSimpleGraph.Adj u v → f u ≠ f v)) := by
  classical
  dsimp only
  set keepV := W.filter fun v => !I.precoloring.any fun p => p.1 == v
  set avail : ℕ → List ℕ := fun v =>
    C.filter fun c => !I.precoloring.any fun p =>
      decide (p.1 ∈ I.graph.vertices) && isAdjB I.graph v p.1 && (p.2 == c)
  constructor
  · rintro ⟨f, hfL, hfP⟩
    set big := keepV.filter fun v => decide (W.length ≤ (avail v).length)
    have hkeep_nd : keepV.Nodup := hWnd.filter _
    have hkeep_len : keepV.length ≤ W.length := List.length_filter_le _ _
    -- Recolor `big` one vertex at a time into `(avail v).take W.length`.
    have hrec : ∀ S : List ℕ, (∀ v ∈ S, v ∈ big) →
        ∃ g : ℕ → ℕ,
          (∀ v ∈ keepV, v ∈ S → g v ∈ (avail v).take W.length) ∧
          (∀ v ∈ keepV, v ∉ S → g v = f v) ∧
          (∀ u ∈ keepV, ∀ v ∈ keepV, I.graph.toSimpleGraph.Adj u v → g u ≠ g v) := by
      intro S hS
      induction S with
      | nil => exact ⟨f, fun _ _ h => False.elim (List.not_mem_nil h), fun _ _ _ => rfl, hfP⟩
      | cons v vs ih =>
        obtain ⟨g, hgS, hgOut, hgP⟩ := ih fun w hw => hS w (List.mem_cons_of_mem _ hw)
        have hv_big : v ∈ big := hS v List.mem_cons_self
        obtain ⟨hv_keep, hv_len⟩ := List.mem_filter.1 hv_big
        rw [decide_eq_true_eq] at hv_len
        have htake_nd : ((avail v).take W.length).Nodup := (hCnd.filter _).take
        have htake_len : ((avail v).take W.length).length = W.length := by
          rw [List.length_take]; exact Nat.min_eq_left hv_len
        let forb : Finset ℕ := (keepV.erase v).toFinset.image g
        have hforb_lt : forb.card < ((avail v).take W.length).toFinset.card := by
          rw [List.toFinset_card_of_nodup htake_nd, htake_len]
          have herase_len : (keepV.erase v).length + 1 = keepV.length := by
            rw [List.length_erase_of_mem hv_keep]; have := List.length_pos_of_mem hv_keep; omega
          calc forb.card ≤ (keepV.erase v).toFinset.card := Finset.card_image_le
            _ ≤ (keepV.erase v).length := List.toFinset_card_le _
            _ < W.length := by omega
        obtain ⟨c, hc_mem, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_lt
        rw [List.mem_toFinset] at hc_mem
        let g' : ℕ → ℕ := Function.update g v c
        refine ⟨g', ?_, ?_, ?_⟩
        · intro w hw hmem
          by_cases hwv : w = v
          · subst hwv; simpa [g'] using hc_mem
          · simp only [g', Function.update_of_ne hwv]
            exact hgS w hw ((List.mem_cons.1 hmem).resolve_left hwv)
        · intro w hw hnot
          have hwv : w ≠ v := fun h => hnot (h ▸ List.mem_cons_self)
          simp only [g', Function.update_of_ne hwv]
          exact hgOut w hw fun h => hnot (List.mem_cons_of_mem _ h)
        · intro u hu w hw hadj
          by_cases huv : u = v
          · subst huv
            have hwv : w ≠ u := hadj.ne.symm
            simp only [g', Function.update_self, Function.update_of_ne hwv]
            intro heq; apply hc_not
            refine Finset.mem_image.2 ⟨w, List.mem_toFinset.2 ?_, heq.symm⟩
            exact (List.mem_erase_of_ne hwv).2 hw
          · by_cases hwv : w = v
            · subst hwv
              simp only [g', Function.update_self, Function.update_of_ne huv]
              intro heq; apply hc_not
              refine Finset.mem_image.2 ⟨u, List.mem_toFinset.2 ?_, heq⟩
              exact (List.mem_erase_of_ne huv).2 hu
            · simp only [g', Function.update_of_ne huv, Function.update_of_ne hwv]
              exact hgP u hu w hw hadj
    obtain ⟨g, hgBig, hgOut, hgP⟩ := hrec big fun _ h => h
    refine ⟨g, fun v hv => ?_, hgP⟩
    by_cases hbig : v ∈ big
    · exact hgBig v hv hbig
    · rw [hgOut v hv hbig]
      have hlt : (avail v).length < W.length := by
        by_contra hge
        exact hbig (List.mem_filter.2 ⟨hv, decide_eq_true (Nat.le_of_not_lt hge)⟩)
      rw [List.take_of_length_le (Nat.le_of_lt hlt)]
      exact hfL v hv
  · rintro ⟨f, hfL, hfP⟩
    exact ⟨f, fun v hv => List.mem_of_mem_take (hfL v hv), hfP⟩

/-- For `d = 1` (vertex cover), deciding `I ∈ PrecoloringExtension` in the large-palette regime
`1 + W.length < I.colors.dedup.length` is in `ComputableInFPTTime` parameterized by
`vertexCoverNum`. -/
private theorem precolVCLarge_fpt :
    ∃ solve : PrecoloringInstance → Bool,
      ComputableInFPTTime solve encPrecoloring encBool (fun I => I.graph.vertexCoverNum) ∧
      ∀ I, 1 + (approxModTreedepth 1 I.graph).1.length < I.colors.dedup.length →
        (solve I = true ↔ I ∈ PrecoloringExtension) := by
  let keepVFn : PrecoloringInstance → List ℕ := fun I =>
    (approxModTreedepth 1 I.graph).1.filter fun v => !I.precoloring.any fun p => p.1 == v
  let availFn : PrecoloringInstance → ℕ → List ℕ := fun I v =>
    (I.colors.dedup.filter fun c =>
      !I.precoloring.any fun p =>
        decide (p.1 ∈ I.graph.vertices) && isAdjB I.graph v p.1 && (p.2 == c)).take
      (approxModTreedepth 1 I.graph).1.length
  let bases : PrecoloringInstance → List ℕ := fun I =>
    let W := (approxModTreedepth 1 I.graph).1
    let C := I.colors.dedup
    if precolValidB I C && decide (1 + W.length < C.length) then
      (keepVFn I).map fun v => (availFn I v).length
    else [0]
  let check : PrecoloringInstance × List ℕ → Bool := fun p =>
    let I := p.1
    let xs := p.2
    let kv := keepVFn I
    precolValidB I I.colors.dedup &&
      (List.range kv.length).all fun i =>
        (List.range kv.length).all fun j =>
          let u := kv.getD i 0
          let v := kv.getD j 0
          let cu := (availFn I u).getD (xs.getD i 0) 0
          let cv := (availFn I v).getD (xs.getD j 0) 0
          !isAdjB I.graph u v || (cu != cv)
  have hkeepV_poly : ComputableInPolyTime keepVFn encPrecoloring (encList encNat) := by
    have hW := (ComputableInPolyTime.fst _ _).comp
      ((computableInPolyTime_approxModTreedepth 1).comp poly_precolGraph)
    let enc1 := encPair encPrecoloring encNat
    have hI1 := ComputableInPolyTime.fst encPrecoloring encNat
    have hv1 := ComputableInPolyTime.snd encPrecoloring encNat
    have hp := poly_bool_not (poly_any (poly_precolPrecoloring.comp hI1) (by
      have hb := ComputableInPolyTime.fst enc1 (encPair encNat encNat)
      have hp := ComputableInPolyTime.snd enc1 (encPair encNat encNat)
      exact poly_binary_beq ((ComputableInPolyTime.fst encNat encNat).comp hp) (hv1.comp hb)))
    exact (poly_filter hW hp).of_enc_eq fun _ => rfl
  have havail_poly : ComputableInPolyTime (fun p : PrecoloringInstance × ℕ => availFn p.1 p.2)
      (encPair encPrecoloring encNat) (encList encNat) := by
    let enc1 := encPair encPrecoloring encNat
    have hI1 := ComputableInPolyTime.fst encPrecoloring encNat
    have hv1 := ComputableInPolyTime.snd encPrecoloring encNat
    have hG1 := poly_precolGraph.comp hI1
    have hV1 := poly_graphVertices.comp hG1
    have hPre1 := poly_precolPrecoloring.comp hI1
    have hC1 := poly_listNat_dedup (poly_precolColors.comp hI1)
    have hW1 := (ComputableInPolyTime.fst _ _).comp
      ((computableInPolyTime_approxModTreedepth 1).comp hG1)
    have hFull := poly_filter hC1 (by
      let enc2 := encPair enc1 encNat
      have hb2 := ComputableInPolyTime.fst enc1 encNat
      have hc2 := ComputableInPolyTime.snd enc1 encNat
      exact poly_bool_not (poly_any (hPre1.comp hb2) (by
        have h3 := ComputableInPolyTime.fst enc2 (encPair encNat encNat)
        have hp3 := ComputableInPolyTime.snd enc2 (encPair encNat encNat)
        have hp31 := (ComputableInPolyTime.fst encNat encNat).comp hp3
        have hp32 := (ComputableInPolyTime.snd encNat encNat).comp hp3
        exact poly_bool_and
          (poly_bool_and (poly_nat_mem (hV1.comp (hb2.comp h3)) hp31)
            (poly_isAdjB_apply (hG1.comp (hb2.comp h3)) (hv1.comp (hb2.comp h3)) hp31))
          (poly_binary_beq hp32 (hc2.comp h3)))))
    have hb := ComputableInPolyTime.unary_to_binary
    have hFlenU := (ComputableInPolyTime.length_list encNat).comp hFull
    have hWlenB := hb.comp ((ComputableInPolyTime.length_list encNat).comp hW1)
    have hTakeIdx : ComputableInPolyTime
        (fun p : PrecoloringInstance × ℕ =>
          (List.range (p.1.colors.dedup.filter fun c =>
            !p.1.precoloring.any fun q =>
              decide (q.1 ∈ p.1.graph.vertices) &&
                isAdjB p.1.graph p.2 q.1 && (q.2 == c)).length).filter
            fun i => decide (i < (approxModTreedepth 1 p.1.graph).1.length))
        enc1 (encList encUnary) :=
      poly_filter (ComputableInPolyTime.range.comp hFlenU) (by
        have hp := ComputableInPolyTime.fst enc1 encUnary
        have hi := ComputableInPolyTime.snd enc1 encUnary
        exact ComputableInPolyTime.binary_lt' (hb.comp hi) (hWlenB.comp hp))
    refine (ComputableInPolyTime.mapWithInput hTakeIdx
      (ComputableInPolyTime.listGetDWithInput (fallback := 0)
        (hFull.comp (ComputableInPolyTime.fst enc1 encUnary))
        (ComputableInPolyTime.snd enc1 encUnary))).of_enc_eq fun p =>
      congrArg (encList encNat) <| by
        dsimp only [availFn, Function.comp_apply]
        set L := p.1.colors.dedup.filter fun c =>
          !p.1.precoloring.any fun q =>
            decide (q.1 ∈ p.1.graph.vertices) && isAdjB p.1.graph p.2 q.1 && (q.2 == c)
        set k := (approxModTreedepth 1 p.1.graph).1.length
        have hfilt_eq : ((List.range L.length).filter fun i => decide (i < k)) =
            List.range (min L.length k) := by
          have hgen : ∀ n m, (List.range n).filter (fun i => decide (i < m)) =
              List.range (min n m) := by
            intro n m
            induction n with
            | zero => simp
            | succ n ih =>
              rw [List.range_succ, List.filter_append, ih, List.filter_cons, List.filter_nil]
              by_cases h : n < m
              · have hm' : min n m = n := by omega
                simp [h, hm', List.range_succ]
              · have hm : min (n + 1) m = min n m := by omega
                simp [h, hm]
          exact hgen L.length k
        rw [hfilt_eq]
        refine List.ext_getElem (by simp [List.length_take]; omega) fun i hi1 hi2 => ?_
        simp only [List.getElem_map, List.getElem_range, List.getElem_take]
        have hiL : i < L.length := by
          simp only [List.length_take] at hi1; omega
        exact (List.getD_eq_getElem L 0 hiL).symm
  have hbases_poly : ComputableInPolyTime bases encPrecoloring (encList encNat) := by
    have hb := ComputableInPolyTime.unary_to_binary
    have hW := (ComputableInPolyTime.fst _ _).comp
      ((computableInPolyTime_approxModTreedepth 1).comp poly_precolGraph)
    have hC := poly_listNat_dedup poly_precolColors
    have hValid := poly_precolValidB.comp (ComputableInPolyTime.id'.prod hC)
    have hClenB := hb.comp ((ComputableInPolyTime.length_list encNat).comp hC)
    have hWlenB := hb.comp ((ComputableInPolyTime.length_list encNat).comp hW)
    have hGt : ComputableInPolyTime
        (fun I : PrecoloringInstance =>
          decide (1 + (approxModTreedepth 1 I.graph).1.length < I.colors.dedup.length))
        encPrecoloring encBool :=
      (poly_binary_le
        (ComputableInPolyTime.binary_add' hWlenB (ComputableInPolyTime.const 2)) hClenB).of_enc_eq
        fun I => congrArg encBool (Bool.eq_iff_iff.2 (by
          dsimp only [Function.comp_apply]; simp only [decide_eq_true_eq]; omega))
    have hLens := poly_map hkeepV_poly
      (hb.comp ((ComputableInPolyTime.length_list encNat).comp havail_poly))
    exact (ComputableInPolyTime.ite (poly_bool_and hValid hGt) hLens
      (ComputableInPolyTime.const [0])).of_enc_eq fun _ => rfl
  have hcheck_poly : ComputableInPolyTime check
      (encPair encPrecoloring (encList encNat)) encBool := by
    let enc0 := encPair encPrecoloring (encList encNat)
    have hI : ComputableInPolyTime (fun p : PrecoloringInstance × List ℕ => p.1) enc0
        encPrecoloring := ComputableInPolyTime.fst _ _
    have hxs : ComputableInPolyTime (fun p : PrecoloringInstance × List ℕ => p.2) enc0
        (encList encNat) := ComputableInPolyTime.snd _ _
    have hG := poly_precolGraph.comp hI
    have hC := poly_listNat_dedup (poly_precolColors.comp hI)
    have hValid := poly_precolValidB.comp (hI.prod hC)
    have hkv := hkeepV_poly.comp hI
    have hkvLenU := (ComputableInPolyTime.length_list encNat).comp hkv
    have hrange := ComputableInPolyTime.range.comp hkvLenU
    have hcolorAt : ComputableInPolyTime
        (fun q : (PrecoloringInstance × List ℕ) × ℕ =>
          (availFn q.1.1 ((keepVFn q.1.1).getD q.2 0)).getD (q.1.2.getD q.2 0) 0)
        (encPair enc0 encUnary) encNat := by
      let enc1 := encPair enc0 encUnary
      have hp1 := ComputableInPolyTime.fst enc0 encUnary
      have hi1 := ComputableInPolyTime.snd enc0 encUnary
      have hu1 := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hkv.comp hp1) hi1
      have hL1 := havail_poly.comp ((hI.comp hp1).prod hu1)
      have hLlenU := (ComputableInPolyTime.length_list encNat).comp hL1
      have hidxB := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hxs.comp hp1) hi1
      have hfilt := poly_filter (ComputableInPolyTime.range.comp hLlenU) (by
        have hq := ComputableInPolyTime.fst enc1 encUnary
        have hj := ComputableInPolyTime.snd enc1 encUnary
        exact poly_binary_beq (ComputableInPolyTime.unary_to_binary.comp hj) (hidxB.comp hq))
      have hjU := ComputableInPolyTime.listGetDWithInput (fallback := 0) hfilt
        (ComputableInPolyTime.const (encOut := encUnary) 0)
      have hval := ComputableInPolyTime.listGetDWithInput (fallback := 0) hL1 hjU
      refine (ComputableInPolyTime.ite (poly_list_isEmpty hfilt)
        (ComputableInPolyTime.const 0) hval).of_enc_eq fun q => congrArg encNat <| by
          dsimp only [Function.comp_apply]
          set L := availFn q.1.1 ((keepVFn q.1.1).getD q.2 0)
          set idx := q.1.2.getD q.2 0
          change L.getD idx 0 =
            (if ((List.range L.length).filter fun b => b == idx).isEmpty then 0
            else L.getD (((List.range L.length).filter fun b => b == idx).getD 0 0) 0)
          by_cases hlt : idx < L.length
          · have hfilt_eq : (List.range L.length).filter (fun j => j == idx) = [idx] := by
              have hnd : ((List.range L.length).filter fun j => j == idx).Nodup :=
                List.nodup_range.filter _
              have hmem : ∀ j, j ∈ (List.range L.length).filter (fun j => j == idx) ↔ j = idx :=
                fun j => by simp only [List.mem_filter, List.mem_range, beq_iff_eq]; omega
              cases hf : (List.range L.length).filter (fun j => j == idx) with
              | nil => exfalso; exact List.not_mem_nil (hf ▸ (hmem idx).2 rfl)
              | cons a as =>
                have ha : a = idx := (hmem a).1 (hf ▸ List.mem_cons_self)
                subst ha
                cases as with
                | nil => rfl
                | cons b bs =>
                  have hb : b = idx := (hmem b).1 (hf ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                  rw [hf] at hnd; simp [hb] at hnd
            rw [hfilt_eq]; rfl
          · have hfilt_eq : (List.range L.length).filter (fun j => j == idx) = [] := by
              rw [List.filter_eq_nil_iff]
              intro j hj; simp only [List.mem_range] at hj
              simp only [beq_iff_eq]; omega
            rw [hfilt_eq, List.getD_eq_default L 0 (Nat.le_of_not_lt hlt)]; rfl
    have hall : ComputableInPolyTime
        (fun p : PrecoloringInstance × List ℕ =>
          (List.range (keepVFn p.1).length).all fun i =>
            (List.range (keepVFn p.1).length).all fun j =>
              !isAdjB p.1.graph ((keepVFn p.1).getD i 0) ((keepVFn p.1).getD j 0) ||
                ((availFn p.1 ((keepVFn p.1).getD i 0)).getD (p.2.getD i 0) 0 !=
                 (availFn p.1 ((keepVFn p.1).getD j 0)).getD (p.2.getD j 0) 0))
        enc0 encBool := by
      refine ComputableInPolyTime.allWithInput hrange ?_
      let enc1 := encPair enc0 encUnary
      have hp1 := ComputableInPolyTime.fst enc0 encUnary
      have hi1 := ComputableInPolyTime.snd enc0 encUnary
      refine ComputableInPolyTime.allWithInput (hrange.comp hp1) ?_
      have hq2 := ComputableInPolyTime.fst enc1 encUnary
      have hj2 := ComputableInPolyTime.snd enc1 encUnary
      have hp2 := hp1.comp hq2
      have hi2 := hi1.comp hq2
      have hu := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hkv.comp hp2) hi2
      have hv := ComputableInPolyTime.listGetDWithInput (fallback := 0) (hkv.comp hp2) hj2
      have hcu := hcolorAt.comp (hp2.prod hi2)
      have hcv := hcolorAt.comp (hp2.prod hj2)
      exact poly_bool_or (poly_bool_not (poly_isAdjB_apply (hG.comp hp2) hu hv))
        (poly_bool_not (poly_binary_beq hcu hcv))
    exact (poly_bool_and hValid hall).of_enc_eq fun _ => rfl
  obtain ⟨dec, hdec_fpt, hdec_iff⟩ := odomSearch_computableInFPTTime
    (κ := fun I => I.graph.vertexCoverNum)
    (F_len := fun k => tdObstructionBound 1 * k + 1)
    (F_base := fun k => tdObstructionBound 1 * k)
    hbases_poly hcheck_poly
    (fun I => by
      obtain ⟨_, _, _, hWle, _⟩ := approxModTreedepth_spec 1 I.graph
      rw [graphModToTreedepth_one_eq_vertexCoverNum] at hWle
      dsimp only [bases, keepVFn]
      split_ifs
      · simp only [List.length_map]
        have := List.length_filter_le (fun v => !I.precoloring.any fun p => p.1 == v)
          (approxModTreedepth 1 I.graph).1
        omega
      · simp)
    (fun I b hb => by
      obtain ⟨_, _, _, hWle, _⟩ := approxModTreedepth_spec 1 I.graph
      rw [graphModToTreedepth_one_eq_vertexCoverNum] at hWle
      dsimp only [bases] at hb
      split_ifs at hb
      · obtain ⟨v, _, rfl⟩ := List.mem_map.1 hb
        dsimp only [availFn]
        rw [List.length_take]; exact (Nat.min_le_left _ _).trans hWle
      · simp only [List.mem_singleton] at hb; subst hb; omega)
    (fun I => by
      obtain ⟨hWnd, hWV, _, _, _⟩ := approxModTreedepth_spec 1 I.graph
      have hWlen : (approxModTreedepth 1 I.graph).1.length ≤ (encPrecoloring I).length :=
        (nodup_subset_length_le hWnd hWV).trans (precol_vertices_len_le I)
      dsimp only [bases]
      split_ifs
      · have h1 : (encList encNat ((keepVFn I).map fun v => (availFn I v).length)).length ≤
            ((keepVFn I).map fun v => (availFn I v).length).length *
              (2 * ((approxModTreedepth 1 I.graph).1.length + 1) + 1) :=
          encListNat_length_le fun b hb => by
            obtain ⟨v, _, rfl⟩ := List.mem_map.1 hb
            dsimp only [availFn]; rw [List.length_take]; exact Nat.min_le_left _ _
        have h2 : ((keepVFn I).map fun v => (availFn I v).length).length ≤
            (approxModTreedepth 1 I.graph).1.length := by
          rw [List.length_map]; exact List.length_filter_le _ _
        set M := (encPrecoloring I).length
        have h3 := Nat.mul_le_mul (h2.trans hWlen)
          (show 2 * ((approxModTreedepth 1 I.graph).1.length + 1) + 1 ≤ 2 * (M + 1) + 1 by omega)
        nlinarith
      · simp [encList_cons, encList_nil, encNat_apply]; nlinarith)
    (fun I => by
      obtain ⟨hWnd, hWV, _, _, _⟩ := approxModTreedepth_spec 1 I.graph
      have hWlen : (approxModTreedepth 1 I.graph).1.length ≤ (encPrecoloring I).length :=
        (nodup_subset_length_le hWnd hWV).trans (precol_vertices_len_le I)
      dsimp only [bases]
      split_ifs
      · rw [List.length_map]
        exact ((List.length_filter_le _ _).trans hWlen).trans (Nat.le_succ _)
      · simp)
    (fun I b hb => by
      obtain ⟨hWnd, hWV, _, _, _⟩ := approxModTreedepth_spec 1 I.graph
      have hWlen : (approxModTreedepth 1 I.graph).1.length ≤ (encPrecoloring I).length :=
        (nodup_subset_length_le hWnd hWV).trans (precol_vertices_len_le I)
      dsimp only [bases] at hb
      split_ifs at hb
      · obtain ⟨v, _, rfl⟩ := List.mem_map.1 hb
        dsimp only [availFn]; rw [List.length_take]
        exact ((Nat.min_le_left _ _).trans hWlen).trans (Nat.le_succ _)
      · simp only [List.mem_singleton] at hb; subst hb; omega)
  refine ⟨dec, hdec_fpt, fun I hCgt => ?_⟩
  rw [hdec_iff]
  obtain ⟨hWnd, hWV, hrem_iff, _, hval⟩ := approxModTreedepth_spec 1 I.graph
  set W := (approxModTreedepth 1 I.graph).1
  set rem := approxModRem 1 I.graph
  set P := (approxModTreedepth 1 I.graph).2
  set C := I.colors.dedup
  have hCnd : C.Nodup := List.nodup_dedup _
  have hC_eq : ∀ c, c ∈ C ↔ c ∈ I.colors := fun _ => List.mem_dedup
  rw [← precolPeelToListCol_mem_iff hval hCnd hC_eq hCgt hWV hrem_iff]
  by_cases hpre : precolValidB I C = true
  · have hbases_eq : bases I = (keepVFn I).map fun v => (availFn I v).length := by
      simp [bases, W, C, hpre, hCgt]
    rw [hbases_eq]
    have hpeel1 : peelUnprecolored 1 I P rem =
        rem.filter fun v => I.precoloring.any fun p => p.1 == v := by
      simp only [peelUnprecolored_eq, Function.iterate_one, peelUnprecoloredStep_eq]
      refine List.filter_congr fun v hv => ?_
      have hnoch :
          (rem.any fun w => w != v && (ElimForestData.mk P 0).parentOf w == v) = false := by
        rw [List.any_eq_false]
        intro w hw
        obtain ⟨m, hm, hfix⟩ := hval.2.2.2.1 w hw
        have hm0 : m = 0 := by omega
        subst hm0
        simp only [Function.iterate_zero_apply] at hfix
        have hpar : (ElimForestData.mk P 0).parentOf w = (ElimForestData.mk P 1).parentOf w := rfl
        rw [hpar, hfix]
        by_cases hwv : w = v <;> simp [hwv]
      rw [hnoch, Bool.or_false]
    have hkeepV_eq : ((W ++ peelUnprecolored 1 I P rem).filter
        fun v => !I.precoloring.any fun p => p.1 == v) = keepVFn I := by
      rw [hpeel1, List.filter_append]
      have hnil : ((rem.filter fun v => I.precoloring.any fun p => p.1 == v).filter
          fun v => !I.precoloring.any fun p => p.1 == v) = [] := by
        rw [List.filter_eq_nil_iff]
        intro v hv
        have h1 := (List.mem_filter.1 hv).2
        simp [h1]
      rw [hnil, List.append_nil]
    have hJ_iff : precolPeelToListCol 1 I W rem P C ∈ ListColoring ↔
        ∃ f : ℕ → ℕ, (∀ v ∈ keepVFn I, f v ∈ availFn I v) ∧
          (∀ u ∈ keepVFn I, ∀ v ∈ keepVFn I, I.graph.toSimpleGraph.Adj u v → f u ≠ f v) := by
      have htr := vc_list_truncate_iff (I := I) hWnd hCnd
      dsimp only at htr
      rw [← htr]
      simp only [precolPeelToListCol_eq]
      simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hkeepV_eq]
      constructor
      · rintro ⟨f, hfL, hfP⟩
        refine ⟨f, fun v hv => ?_, fun u hu v hv hadj => ?_⟩
        · have hmem := hfL v hv
          simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq] at hmem
          obtain ⟨v', _, c, ⟨hcC, hnot⟩, hv', hc⟩ := hmem
          subst hv'; subst hc
          exact List.mem_filter.2 ⟨hcC, hnot⟩
        · apply hfP u hu v hv
          rw [Graph.toSimpleGraph_adj] at hadj ⊢
          refine ⟨hadj.1, hadj.2.imp
            (fun h => List.mem_filter.2 ⟨h, by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hu, hv⟩⟩)
            (fun h => List.mem_filter.2 ⟨h, by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hv, hu⟩⟩)⟩
      · rintro ⟨f, hfL, hfP⟩
        refine ⟨f, fun v hv => ?_, fun u hu v hv hadj => ?_⟩
        · obtain ⟨hcC, hnot⟩ := List.mem_filter.1 (hfL v hv)
          exact List.mem_flatMap.2 ⟨v, hv, List.mem_map.2 ⟨f v, List.mem_filter.2 ⟨hcC, hnot⟩, rfl⟩⟩
        · apply hfP u hu v hv
          rw [Graph.toSimpleGraph_adj] at hadj ⊢
          exact ⟨hadj.1, hadj.2.imp (fun h => (List.mem_filter.1 h).1)
            (fun h => (List.mem_filter.1 h).1)⟩
    rw [hJ_iff]
    set kv := keepVFn I
    have hkv_nd : kv.Nodup := hWnd.filter _
    constructor
    · rintro ⟨xs, hxs_val, hchk⟩
      dsimp only [check] at hchk
      rw [show I.colors.dedup = C from rfl, hpre, Bool.true_and] at hchk
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isAdjB_eq_true_iff, bne_iff_ne] at hchk
      have hxs_lt : ∀ i (hi : i < kv.length), xs.getD i 0 < (availFn I (kv.getD i 0)).length := by
        have haux : ∀ (l xs' : List ℕ), OdomValid (l.map fun v => (availFn I v).length) xs' →
            ∀ i < l.length, xs'.getD i 0 < (availFn I (l.getD i 0)).length := by
          intro l
          induction l with
          | nil => intro _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
          | cons a as ih =>
            intro xs' hv i hi
            cases xs' with
            | nil => exact False.elim hv
            | cons x xs'' =>
              cases i with
              | zero => simpa using hv.1
              | succ i' => simpa using ih xs'' hv.2 i' (Nat.lt_of_succ_lt_succ hi)
        exact haux kv xs hxs_val
      let f : ℕ → ℕ := fun v => (availFn I v).getD (xs.getD (kv.idxOf v) 0) 0
      refine ⟨f, fun v hv => ?_, fun u hu v hv hadj => ?_⟩
      · have hi : kv.idxOf v < kv.length := List.idxOf_lt_length_iff.2 hv
        have hget : kv.getD (kv.idxOf v) 0 = v := by
          rw [List.getD_eq_getElem kv 0 hi]; exact List.getElem_idxOf hi
        have hlt := hxs_lt (kv.idxOf v) hi
        rw [hget] at hlt
        dsimp only [f]
        rw [List.getD_eq_getElem _ 0 hlt]
        exact List.getElem_mem hlt
      · have hi : kv.idxOf u < kv.length := List.idxOf_lt_length_iff.2 hu
        have hj : kv.idxOf v < kv.length := List.idxOf_lt_length_iff.2 hv
        have hgu : kv.getD (kv.idxOf u) 0 = u := by
          rw [List.getD_eq_getElem kv 0 hi]; exact List.getElem_idxOf hi
        have hgv : kv.getD (kv.idxOf v) 0 = v := by
          rw [List.getD_eq_getElem kv 0 hj]; exact List.getElem_idxOf hj
        have h := hchk (kv.idxOf u) hi (kv.idxOf v) hj
        rw [hgu, hgv] at h
        exact h.resolve_left (by simp [hadj])
    · rintro ⟨f, hfL, hfP⟩
      have hidx : ∀ i < kv.length, ∃ j < (availFn I (kv.getD i 0)).length,
          (availFn I (kv.getD i 0)).getD j 0 = f (kv.getD i 0) := fun i hi => by
        have hv : kv.getD i 0 ∈ kv := List.getD_eq_getElem kv 0 hi ▸ List.getElem_mem hi
        obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem (hfL _ hv)
        exact ⟨j, hj, by rw [List.getD_eq_getElem _ 0 hj, hcj]⟩
      let xs : List ℕ := (List.range kv.length).map fun i =>
        if h : i < kv.length then (hidx i h).choose else 0
      have hxs_val : OdomValid (kv.map fun v => (availFn I v).length) xs := by
        have haux : ∀ (l : List ℕ) (g : ℕ → ℕ),
            (∀ i < l.length, g i < (availFn I (l.getD i 0)).length) →
            OdomValid (l.map fun v => (availFn I v).length) ((List.range l.length).map g) := by
          intro l
          induction l with
          | nil => intro _ _; trivial
          | cons a as ih =>
            intro g hg
            rw [List.map_cons, List.length_cons, List.range_succ_eq_map, List.map_cons,
              List.map_map]
            exact ⟨by simpa using hg 0 (Nat.succ_pos _),
              ih (fun i => g (i + 1)) fun i hi => by simpa using hg (i + 1) (Nat.succ_lt_succ hi)⟩
        exact haux kv _ fun i hi => by simp only [hi, ↓reduceDIte]; exact (hidx i hi).choose_spec.1
      refine ⟨xs, hxs_val, ?_⟩
      dsimp only [check]
      rw [show I.colors.dedup = C from rfl, hpre, Bool.true_and]
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isAdjB_eq_true_iff, bne_iff_ne]
      intro i hi j hj
      change i < kv.length at hi
      change j < kv.length at hj
      by_cases hadj : I.graph.toSimpleGraph.Adj (kv.getD i 0) (kv.getD j 0)
      · right
        have hxi : xs.getD i 0 = (hidx i hi).choose := by
          rw [List.getD_eq_getElem xs 0 (by simp [xs, hi])]
          simp [xs, hi]
        have hxj : xs.getD j 0 = (hidx j hj).choose := by
          rw [List.getD_eq_getElem xs 0 (by simp [xs, hj])]
          simp [xs, hj]
        rw [hxi, hxj, (hidx i hi).choose_spec.2, (hidx j hj).choose_spec.2]
        exact hfP _ (List.getD_eq_getElem kv 0 hi ▸ List.getElem_mem hi)
          _ (List.getD_eq_getElem kv 0 hj ▸ List.getElem_mem hj) hadj
      · exact Or.inl hadj
  · have hbases_eq : bases I = [0] := by simp [bases, C, hpre]
    rw [hbases_eq]
    have hfalse : precolValidB I C = false := Bool.eq_false_iff.2 hpre
    simp only [precolPeelToListCol_eq]
    simp only [hfalse, Bool.not_false, ↓reduceIte]
    constructor
    · rintro ⟨xs, hxs_val, _⟩
      cases xs with
      | nil => exact False.elim hxs_val
      | cons x xs => exact absurd hxs_val.1 (Nat.not_lt_zero x)
    · exact fun h => absurd h trivialNoLC_not_mem

end Solvers

/-! ### Part 4: Headline Appendix C.2 Theorems -/

public section

/-- **Appendix C.2 (Vertex Cover FPT)**: `PrecoloringExtension` parameterized by `vertexCoverNum`
is fixed-parameter tractable (`∈ FPT`). -/
theorem precoloring_vc_fpt :
    PrecoloringExtension ∈ FPT encPrecoloring (fun I => I.graph.vertexCoverNum) := by
  obtain ⟨solveS, hS_fpt, hS_iff⟩ := precolSmallPalette_fpt 1 le_rfl
  obtain ⟨solveL, hL_fpt, hL_iff⟩ := precolVCLarge_fpt
  have hS_fpt' : ComputableInFPTTime solveS encPrecoloring encBool
      (fun I => I.graph.vertexCoverNum) := by
    simpa only [graphModToTreedepth_one_eq_vertexCoverNum] using hS_fpt
  have hcond_poly : ComputableInPolyTime
      (fun I : PrecoloringInstance =>
        decide (I.colors.dedup.length ≤ 1 + (approxModTreedepth 1 I.graph).1.length))
      encPrecoloring encBool := by
    have hb := ComputableInPolyTime.unary_to_binary
    have hC := poly_listNat_dedup poly_precolColors
    have hW := (ComputableInPolyTime.fst _ _).comp
      ((computableInPolyTime_approxModTreedepth 1).comp poly_precolGraph)
    exact poly_binary_le (hb.comp ((ComputableInPolyTime.length_list encNat).comp hC))
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1)
        (hb.comp ((ComputableInPolyTime.length_list encNat).comp hW)))
  let dec : PrecoloringInstance → Bool := fun I =>
    if decide (I.colors.dedup.length ≤ 1 + (approxModTreedepth 1 I.graph).1.length) then solveS I
    else solveL I
  have hdec_fpt : ComputableInFPTTime dec encPrecoloring encBool
      (fun I => I.graph.vertexCoverNum) :=
    ComputableInFPTTime.ite (hcond_poly.computableInFPTTime _) hS_fpt' hL_fpt
  rw [mem_FPT_iff_computableInFPTTime]
  refine ⟨dec, hdec_fpt, fun I => ?_⟩
  dsimp only [dec]
  by_cases hle : I.colors.dedup.length ≤ 1 + (approxModTreedepth 1 I.graph).1.length
  · simp only [hle, decide_true, ↓reduceIte]; exact (hS_iff I hle).symm
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact (hL_iff I (by omega)).symm

/-- **Appendix C.2 (`W[2d - 2]`-membership)**: for every `d ≥ 2`, `PrecoloringExtension`
parameterized by `graphModToTreedepth d` belongs to `W[2d - 2]`. -/
theorem precoloring_mod_even_mem (d : ℕ) (hd : 2 ≤ d) :
    PrecoloringExtension ∈ W (2 * d - 2) encPrecoloring
      (fun I => graphModToTreedepth d I.graph) := by
  obtain ⟨solveS, hS_fpt, hS_iff⟩ := precolSmallPalette_fpt d (by omega)
  have hcond_poly : ComputableInPolyTime
      (fun I : PrecoloringInstance =>
        decide (I.colors.dedup.length ≤ d + (approxModTreedepth d I.graph).1.length))
      encPrecoloring encBool := by
    have hb := ComputableInPolyTime.unary_to_binary
    have hC := poly_listNat_dedup poly_precolColors
    have hW := (ComputableInPolyTime.fst _ _).comp
      ((computableInPolyTime_approxModTreedepth d).comp poly_precolGraph)
    exact poly_binary_le (hb.comp ((ComputableInPolyTime.length_list encNat).comp hC))
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const d)
        (hb.comp ((ComputableInPolyTime.length_list encNat).comp hW)))
  let peelLC : PrecoloringInstance → ListColoringInstance := fun I =>
    let rem := approxModRem d I.graph
    let W := (approxModTreedepth d I.graph).1
    let P := (approxModTreedepth d I.graph).2
    precolPeelToListCol d I W rem P I.colors.dedup
  let f : PrecoloringInstance → ListColoringInstance := fun I =>
    if decide (I.colors.dedup.length ≤ d + (approxModTreedepth d I.graph).1.length) then
      if solveS I then trivialYesLC else trivialNoLC
    else peelLC I
  have hf_fpt : ComputableInFPTTime f encPrecoloring encListColoring
      (fun I => graphModToTreedepth d I.graph) :=
    ComputableInFPTTime.ite (hcond_poly.computableInFPTTime _)
      (ComputableInFPTTime.ite hS_fpt
        ((ComputableInPolyTime.const trivialYesLC).computableInFPTTime _)
        ((ComputableInPolyTime.const trivialNoLC).computableInFPTTime _))
      ((poly_precolPeelToListCol d).computableInFPTTime _)
  have hred : FPTReducible encPrecoloring encListColoring
      (fun I => graphModToTreedepth d I.graph)
      (fun J => graphModToTreedepth (d - 1) J.graph)
      PrecoloringExtension ListColoring := by
    refine ⟨f, ⟨hf_fpt, fun k => tdObstructionBound d * k, fun I => ?_⟩, fun I => ?_⟩
    · obtain ⟨_, _, hrem_iff, hWle, hval⟩ := approxModTreedepth_spec d I.graph
      dsimp only [f]
      by_cases hle : I.colors.dedup.length ≤ d + (approxModTreedepth d I.graph).1.length
      · simp only [hle, decide_true, ↓reduceIte]
        cases solveS I
        · have hd1 : 1 ≤ d - 1 := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, trivialNoLC_mod_zero hd1]
          exact Nat.zero_le _
        · simp only [↓reduceIte, trivialYesLC_mod_zero]; exact Nat.zero_le _
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (precolPeelToListCol_mod_le hd hval hrem_iff).trans hWle
    · obtain ⟨_, hWV, hrem_iff, _, hval⟩ := approxModTreedepth_spec d I.graph
      dsimp only [f]
      by_cases hle : I.colors.dedup.length ≤ d + (approxModTreedepth d I.graph).1.length
      · simp only [hle, decide_true, ↓reduceIte]
        rw [← hS_iff I hle]
        cases solveS I <;> simp [trivialYesLC_mem, trivialNoLC_not_mem]
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (precolPeelToListCol_mem_iff hval (List.nodup_dedup _)
          (fun _ => List.mem_dedup) (by omega) hWV hrem_iff).symm
  have hmem := cor_listcol_even_membership_treedepth (d - 1) (by omega)
  have heq : 2 * (d - 1) = 2 * d - 2 := by omega
  rw [heq] at hmem
  obtain ⟨t, ht⟩ := hmem
  exact ⟨t, hred.trans ht⟩

/-- **Corollary (Appendix C.2, `arXiv:2208.12543` lines 1434–1438)**:
`PrecoloringExtension` is fixed-parameter tractable parameterized by `vertexCoverNum`, and for every
`d ≥ 2`, it is `W[2d - 3]`-hard and in `W[2d - 2]` parameterized by `graphModToTreedepth d`. -/
theorem cor_precoloring_extension (d : ℕ) (hd : 2 ≤ d) :
    PrecoloringExtension ∈ FPT encPrecoloring (fun I => I.graph.vertexCoverNum) ∧
    WHard (2 * d - 3) encPrecoloring (fun I => graphModToTreedepth d I.graph)
      PrecoloringExtension ∧
    PrecoloringExtension ∈ W (2 * d - 2) encPrecoloring
      (fun I => graphModToTreedepth d I.graph) :=
  ⟨precoloring_vc_fpt, precoloring_mod_odd_hard d hd, precoloring_mod_even_mem d hd⟩

end

end Papers.arxiv_2208_12543
